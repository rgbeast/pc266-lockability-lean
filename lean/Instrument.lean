import Lockability

/- Finite binary public instruments with coherent local memories. -/
noncomputable section
open Finset
namespace Lockability
namespace Instrument
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A B C D : Type}
abbrev Op (A B : Type) := A → B → ℂ
def wire (A : Type) [DecidableEq A] : Op A A := identLoc
def chain [Fintype B] (K : Op A B) (J : Op B C) : Op A C :=
  fun a c => ∑ b, K a b * J b c
def gram [Fintype B] (K : Op A B) : Loc A :=
  fun a b => ∑ j, (starRingEnd ℂ) (K a j) * K b j
def back [Fintype B] (K : Op A B) (X : Loc B) : Loc A :=
  fun a b => ∑ i, ∑ j, (starRingEnd ℂ) (K a i) * K b j * X i j

theorem wire_gram [Fintype A] [DecidableEq A] :
    gram (wire A) = identLoc := by
  funext a b
  simp [gram,wire,identLoc,apply_ite,eq_comm]

theorem chain_gram [Fintype B] [Fintype C] (K : Op A B) (J : Op B C) :
    gram (chain K J) = back K (gram J) := by
  funext a b
  simp only [gram,chain,back,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem back_id [Fintype B] [DecidableEq B] (K : Op A B) :
    back K identLoc = gram K := by
  funext a b
  simp [back,identLoc,gram]

theorem split_gram [Fintype B] [DecidableEq B] [Fintype C] [Fintype D]
    (K : Op A B) (J : Op B C) (H : Op B D)
    (h : gram J + gram H = identLoc) :
    gram (chain K J) + gram (chain K H) = gram K := by
  rw [chain_gram,chain_gram]
  have add : back K (gram J) + back K (gram H) = back K (gram J + gram H) := by
    funext a b
    simp only [back,Pi.add_apply,mul_add,sum_add_distrib]
  rw [add,h,back_id]

variable {r m p q : ℕ}
abbrev Final (A : Type) (m p : ℕ) := Op A (Fin m × Fin p)
def rows (K : Final A m p) (i : Fin m) (j : Fin p) (a : A) : ℝ × ℝ :=
  ((K a (i,j)).re,-(K a (i,j)).im)

theorem row_eq (K : Final A m p) (i : Fin m) (j : Fin p) (a b : A) :
    outerLoc (rows K i j) a b = (starRingEnd ℂ) (K a (i,j)) * K b (i,j) := by
  apply Complex.ext <;> simp [outerLoc,rows]

theorem final_gram (K : Final A m p) : finishLoc (rows K) = gram K := by
  funext a b
  simp only [finishLoc,row_eq,gram,Fintype.sum_prod_type]

/-- Cumulative amplitude maps are updated at the sending laboratory.
A public outcome may retain a private environment of arbitrary finite size. -/
inductive Run (L : Fin r → Final A m p) (R : Fin r → Final B m q) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
      Op A X → Op B Y → Finset (Fin r) → Prop
  | finish {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op A X} {H : Op B Y} (t : Fin r) (U : Final X m p) (V : Final Y m q)
      (hu : gram U = identLoc) (hv : gram V = identLoc)
      (el : L t = chain K U) (er : R t = chain H V) : Run L R K H {t}
  | left {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      {K : Op A X} {H : Op B Y} {S T : Finset (Fin r)}
      (J : Op X U) (G : Op X V) (e : gram J + gram G = identLoc)
      (a : Run L R (chain K J) H S) (b : Run L R (chain K G) H T)
      (d : Disjoint S T) : Run L R K H (S ∪ T)
  | right {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      {K : Op A X} {H : Op B Y} {S T : Finset (Fin r)}
      (J : Op Y U) (G : Op Y V) (e : gram J + gram G = identLoc)
      (a : Run L R K (chain H J) S) (b : Run L R K (chain H G) T)
      (d : Disjoint S T) : Run L R K H (S ∪ T)

variable {k n : ℕ} {xs : List (Step (2*k))}
abbrev Alice (xs : List (Step (2*k))) (n : ℕ) := Fin n → AI xs
abbrev Bob (xs : List (Step (2*k))) (n : ℕ) := Fin n → BI xs

theorem compile {L : Fin r → Final (Alice xs n) m p} {R : Fin r → Final (Bob xs n) m q}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Finset (Fin r)}
    (h : Run L R K H S) :
    MessageTree (fun t => rows (L t)) (fun t => rows (R t)) (gram K) (gram H) S := by
  induction h with
  | finish t U V hu hv el er =>
    have e := MessageTree.done (L := fun t => rows (L t)) (B := fun t => rows (R t)) t
    rw [final_gram,final_gram,el,er,chain_gram,chain_gram,hu,hv,back_id,back_id] at e
    exact e
  | left J G e _ _ d a b =>
    have f := MessageTree.alice a b d
    rw [split_gram _ J G e] at f
    exact f
  | right J G e _ _ d a b =>
    have f := MessageTree.bob a b d
    rw [split_gram _ J G e] at f
    exact f

structure Protocol (xs : List (Step (2*k))) (n r m : ℕ) where
  p : ℕ
  q : ℕ
  L : Fin r → Final (Alice xs n) m p
  R : Fin r → Final (Bob xs n) m q
  run : Run L R (wire _) (wire _) univ

def transcript (P : Protocol xs n r m) : Transcript xs n r m where
  p := P.p
  q := P.q
  L := fun t => rows (P.L t)
  B := fun t => rows (P.R t)
  tree := by
    have e := compile P.run
    rw [wire_gram,wire_gram] at e
    exact e


def norm2 (z : ℂ) : ℝ := z.re^2 + z.im^2
abbrev Input (xs : List (Step (2*k))) (n : ℕ) := Alice xs n × Bob xs n
def atSlot (z : Many xs n) : Input xs n := (firstA z,firstB z)

/-- A pure state on A B E. The reduced input is specified by its
quadratic form on every complex vector of the full joint input. -/
structure Purification (xs : List (Step (2*k))) (n e : ℕ) where
  psi : Input xs n → Fin e → ℂ
  reduced : ∀ f : Input xs n → ℂ,
    ∑ a, norm2 (∑ u, psi u a * f u) =
      prob (fun z => ((starRingEnd ℂ) (f (atSlot z)) * f (atSlot (swapAll z))).re)

variable {e : ℕ}
def coeff (P : Protocol xs n r m) (o : Outcomes r m)
    (i : Fin P.p) (j : Fin P.q) (u : Input xs n) : ℂ :=
  P.L o.1 u.1 (o.2.1,i) * P.R o.1 u.2 (o.2.2,j)

def amp (P : Protocol xs n r m) (S : Purification xs n e)
    (o : Outcomes r m) (i : Fin P.p) (j : Fin P.q) (a : Fin e) : ℂ :=
  ∑ u, S.psi u a * coeff P o i j u

def born (P : Protocol xs n r m) (S : Purification xs n e)
    (o : Outcomes r m) : ℝ :=
  ∑ i, ∑ j, ∑ a, norm2 (amp P S o i j a)

theorem coeff_eq (P : Protocol xs n r m) (o : Outcomes r m)
    (i : Fin P.p) (j : Fin P.q) (z : Many xs n) :
    ((starRingEnd ℂ) (coeff P o i j (atSlot z)) *
      coeff P o i j (atSlot (swapAll z))).re =
    pureLeaf (rows (P.L o.1) o.2.1 i) (rows (P.R o.1) o.2.2 j) z := by
  rw [← together_outer]
  simp only [together,row_eq,coeff,atSlot,map_mul]
  congr 1
  ring

theorem born_eq (P : Protocol xs n r m) (S : Purification xs n e)
    (o : Outcomes r m) :
    born P S o = distribution (transcript P) o := by
  have h (i : Fin P.p) (j : Fin P.q) :
      ∑ a, norm2 (amp P S o i j a) =
      prob (pureLeaf (rows (P.L o.1) o.2.1 i) (rows (P.R o.1) o.2.2 j)) := by
    simpa only [amp,coeff_eq] using S.reduced (coeff P o i j)
  simp only [born,h,distribution,transcript,leafFamily,prob,contract,sum_mul]
  rw [sum_comm (s := (univ : Finset (Many xs n)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- A normalized pure output with transcript and private environments,
independent of the input used to produce it. -/
structure Output (r m p q e : ℕ) where
  F : Outcomes r m → Fin p → Fin q → Fin e → ℂ
  normalized : ∑ o, ∑ i, ∑ j, ∑ a, norm2 (F o i j a) = 1

def Output.law (W : Output r m p q e) (o : Outcomes r m) :=
  ∑ i, ∑ j, ∑ a, norm2 (W.F o i j a)

def result (P : Protocol xs n r m) (S : Purification xs n e) :
    Output r m P.p P.q e where
  F := amp P S
  normalized := by
    change ∑ o, born P S o = 1
    simp only [born_eq]
    exact (distribution_ok (transcript P)).2

theorem result_law (P : Protocol xs n r m) (S : Purification xs n e)
    (o : Outcomes r m) : (result P S).law o = distribution (transcript P) o :=
  born_eq P S o

/-- Eve's subnormalized state conditional on all three classical registers. -/
def eve (W : Output r m p q e)
    (o : Outcomes r m) : Loc (Fin e) :=
  fun a b => ∑ i, ∑ j, W.F o i j a * (starRingEnd ℂ) (W.F o i j b)

def traceR (M : Loc (Fin e)) : ℝ := ∑ a, (M a a).re

theorem eve_trace (W : Output r m p q e)
    (o : Outcomes r m) : traceR (eve W o) = W.law o := by
  simp only [traceR,eve,Complex.re_sum,Output.law]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [norm2,pow_two]

def positiveOp (M : Loc (Fin e)) : Prop :=
  ∃ (d : ℕ) (K : Op (Fin e) (Fin d)), M = gram K

theorem diag_pos {M : Loc (Fin e)} (h : positiveOp M) (i : Fin e) :
    0 ≤ (M i i).re := by
  obtain ⟨d,K,rfl⟩ := h
  rw [gram,Complex.re_sum]
  apply sum_nonneg
  intro j _
  simp
  nlinarith [sq_nonneg (K i j).re, sq_nonneg (K i j).im]

/-- A primal certificate of trace distance at most ε for block-diagonal
classical-quantum states. Both parts of the difference are positive. -/
def closeCQ {O : Type} [Fintype O] (U V : O → Loc (Fin e)) (ε : ℝ) : Prop :=
  ∃ H G : O → Loc (Fin e), (∀ o, positiveOp (H o)) ∧ (∀ o, positiveOp (G o)) ∧
    (∀ o, U o - V o = H o - G o) ∧
    (∑ o, traceR (H o)) + (∑ o, traceR (G o)) ≤ 2*ε

theorem trace_sub (U V : Loc (Fin e)) :
    traceR (U-V) = traceR U - traceR V := by
  simp [traceR,sum_sub_distrib]

theorem marginal {O : Type} [Fintype O] {U V : O → Loc (Fin e)} {ε : ℝ}
    (h : closeCQ U V ε) : ∑ o, |traceR (U o) - traceR (V o)| ≤ 2*ε := by
  obtain ⟨H,G,hH,hG,hE,hT⟩ := h
  refine le_trans ?_ hT
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro o _
  rw [← trace_sub,hE,trace_sub]
  have a : 0 ≤ traceR (H o) := sum_nonneg (fun i _ => diag_pos (hH o) i)
  have b : 0 ≤ traceR (G o) := sum_nonneg (fun i _ => diag_pos (hG o) i)
  rw [abs_le]
  constructor <;> linarith

def idealEve (V : Fin r → Loc (Fin e)) (o : Outcomes r m) : Loc (Fin e) :=
  fun a b => if o.2.1 = o.2.2 then V o.1 a b / (m:ℂ) else 0

theorem trace_ideal (V : Fin r → Loc (Fin e)) (o : Outcomes r m) :
    traceR (idealEve V o) = idealLaw (fun t => traceR (V t)) o := by
  by_cases h : o.2.1 = o.2.2
  · simp [traceR,idealEve,idealLaw,h,sum_div]
  · simp [traceR,idealEve,idealLaw,h]

def Secret (W : Output r m p q e) (ε : ℝ) : Prop :=
  ∃ V : Fin r → Loc (Fin e), (∀ t, positiveOp (V t)) ∧
    ∑ t, traceR (V t) = 1 ∧ closeCQ (eve W) (idealEve V) ε

theorem secrecy {P : Protocol xs n r m} {S : Purification xs n e} {ε : ℝ}
    (h : Secret (result P S) ε) (he : ε ≤ 1/8) : ClassicalClose (transcript P) := by
  obtain ⟨V,hv,ht,h⟩ := h
  refine ⟨fun t => traceR (V t),fun t => sum_nonneg (fun i _ => diag_pos (hv t) i),ht,?_⟩
  have H := marginal h
  simp only [eve_trace,result_law,trace_ideal] at H
  exact H.trans (by linarith)


/-- Squared overlap with the normalized Bell vector, after tracing out
the transcript, local garbage and Eve. -/
def fidelity (W : Output r m p q e) : ℝ :=
  ∑ t, ∑ i, ∑ j, ∑ a, norm2 (∑ x, W.F (t,x,x) i j a) / m

abbrev Env (p q e : ℕ) := Fin p × Fin q × Fin e × Bool

def coordinate (W : Output r m p q e)
    (o : Outcomes r m) (b : Env p q e) : ℝ :=
  let z := W.F o b.1 b.2.1 b.2.2.1
  if b.2.2.2 then z.im else z.re

def realAmp (W : Output r m p q e)
    (o : Outcomes r m) (i : Fin (Fintype.card (Env p q e))) :=
  coordinate W o ((Fintype.equivFin (Env p q e)).symm i)

theorem real_diagonal (W : Output r m p q e)
    (o : Outcomes r m) :
    W.law o = ∑ i, (realAmp W o i)^2 := by
  unfold realAmp
  rw [Equiv.sum_comp (Fintype.equivFin (Env p q e)).symm (fun u => coordinate W o u ^ 2)]
  simp [Env,Fintype.sum_prod_type,Fintype.sum_bool,coordinate,Output.law,norm2,add_comm]

theorem real_score (W : Output r m p q e)
    (hm : 0 < (m:ℝ)) : score (realAmp W) = fidelity W := by
  unfold score fidelity
  apply sum_congr rfl
  intro t _
  unfold bellWeight center realAmp
  rw [Equiv.sum_comp (Fintype.equivFin (Env p q e)).symm
    (fun u => ((∑ j, coordinate W (t,j,j) u) / m)^2)]
  simp only [Env,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  simp [coordinate,norm2,Complex.re_sum,Complex.im_sum]
  field_simp
  ring

/-- Vanishing errors along arbitrarily large blocks. The protocol can
depend on block size and tolerance. Existence for one purification suffices
for this upper bound. -/
def Achievable (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ r m e : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
    ∃ (P : Protocol xs n r m) (S : Purification xs n e),
      if bell then 1-ε ≤ fidelity (result P S) else Secret (result P S) ε

theorem reduction {R : ℝ} {bell : Bool} (h : Achievable xs bell R) : TreeRate xs bell R := by
  intro s hs N
  obtain ⟨l,hl,t,u,d,hu,hRate,P,S,pass⟩ := h s hs (1/256) (by norm_num) N
  refine ⟨l,hl,t,u,hu,hRate,transcript P,?_⟩
  unfold Pass
  split at pass <;> rename_i hB
  · rw [if_pos hB]
    refine ⟨_,realAmp (result P S),fun o => (result_law P S o).symm.trans (real_diagonal (result P S) o),?_⟩
    rw [real_score (result P S) hu]
    linarith
  · rw [if_neg hB]
    exact secrecy pass (by norm_num)

def capacity (xs : List (Step (2*k))) (bell : Bool) : ℝ :=
  sSup (insert 0 {R | Achievable xs bell R})

theorem capacity_le (bell : Bool) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ R, TreeRate xs bell R → R ≤ a) : capacity xs bell ≤ a := by
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  intro R hR
  rcases Set.mem_insert_iff.mp hR with rfl | hr
  · exact ha
  · exact h R (reduction hr)

theorem upper_nonneg (k : ℕ) (θ : ℝ) (ht : θ < 1) :
    0 ≤ U (qdim k) θ := by
  have h : 1 ≤ qdim k := by
    change (1:ℝ) ≤ 2^k
    exact one_le_pow_of_one_le (by norm_num) k
  have g1 : 1 ≤ g (qdim k) := by unfold g; nlinarith
  have d1 : 1 ≤ 1+(qdim k)⁻¹ := by exact le_add_of_nonneg_right (by positivity)
  exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg g1))
    (Real.log_nonneg d1)) (by linarith)

theorem capacity_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ bell, capacity xs bell ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,b⟩ := tree_converse k θ ht ht'
  exact ⟨ys,l,d,fun bell => capacity_le bell _ (upper_nonneg k θ ht') (b bell)⟩

theorem instrument_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ x y, circuitOut xs x y = phi x y) ∧
      (∀ a b x y i j, (∑ f, flagged xs f a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, C < k - capacity xs bell / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper (1/4) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*C)
  let k := K+m+1
  obtain ⟨ys,_,valid,b⟩ := capacity_bound k θ h (by linarith)
  refine ⟨k,ys,valid,circuit_exact ys,discard ys,?_⟩
  intro bell
  have le : capacity ys bell ≤ U ((2:ℝ)^k) θ := b bell
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hk : (m:ℝ) ≤ k := Nat.cast_le.mpr (by dsimp [k]; omega)
  have u := H k (by dsimp [k]; omega) _ le
  apply lt_of_mul_lt_mul_right _ hl.le
  rw [sub_mul,div_mul_cancel₀ _ hl.ne']
  linarith only [u,mul_lt_mul_of_pos_right (hm.trans_le hk) hl]


/- Non-vacuity of the purification condition for every block length. -/
def evalInput (f : Input xs n → ℂ) (z : Many xs n) : ℝ :=
  ((starRingEnd ℂ) (f (atSlot z)) * f (atSlot (swapAll z))).re

def ketInput (a : Fin n → Reg k) (x : Fin n → Ket xs) : Input xs n :=
  atSlot (packSlots xs n (a,x,x))

def ketWeight (v : Fin n → V xs) (a : Fin n → Reg k) (x : Fin n → Ket xs) : ℝ :=
  ∏ j, v j (a j).1 (a j).2 (x j).1 (x j).2

def liftKet (v : Fin n → V xs) (a : Fin n → Reg k) (u : Input xs n) : ℂ :=
  ∑ x, if ketInput a x = u then (ketWeight v a x : ℂ) else 0

theorem liftKet_sum (v : Fin n → V xs) (a : Fin n → Reg k) (f : Input xs n → ℂ) :
    ∑ u, liftKet v a u * f u =
      ∑ x, (ketWeight v a x : ℂ) * f (ketInput a x) := by
  simp only [liftKet,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem norm_expand {J : Type} [Fintype J] (w : J → ℝ) (f : J → ℂ) :
    norm2 (∑ i, (w i : ℂ) * f i) =
      ∑ i, ∑ j, ((starRingEnd ℂ) (f i) * f j).re * (w i * w j) := by
  have e (z : ℂ) : norm2 z = ((starRingEnd ℂ) z * z).re := by
    simp [norm2,pow_two]
  rw [e]
  simp only [map_sum,map_mul,sum_mul,mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp
  ring

theorem rank_purifies (v : Fin n → V xs) (f : Input xs n → ℂ) :
    ∑ a, norm2 (∑ u, liftKet v a u * f u) =
      contract (evalInput f) (fun j => rankOne (v j)) := by
  unfold contract
  rw [← Equiv.sum_comp (packSlots xs n)
    (fun z => evalInput f z * ∏ j, rankOne (v j) (z j)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [liftKet_sum,norm_expand (ketWeight v a) (fun x => f (ketInput a x)),
      Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [rankOne,prod_mul_distrib]
  rfl

theorem purification_exists (xs : List (Step (2*k))) (n : ℕ) :
    ∃ e, Nonempty (Purification xs n e) := by
  obtain ⟨v,hv⟩ := slot_gram (flat (rho xs)) (flat_pos (rho_valid xs))
  let T := (Fin n → Ket xs) × (Fin n → Reg k)
  let W : T → Input xs n → ℂ := fun b => liftKet (fun j => v (b.1 j)) b.2
  let d := Fintype.equivFin T
  refine ⟨Fintype.card T,⟨⟨fun u i => W (d.symm i) u,?_⟩⟩⟩
  intro f
  rw [Equiv.sum_comp d.symm (fun b => norm2 (∑ u, W b u * f u))]
  change _ = contract (evalInput f) (fun _ => flat (rho xs))
  have eq : (fun _ : Fin n => flat (rho xs)) =
      fun _ i => ∑ a, (1:ℝ)*rankOne (v a) i := by
    funext _ i
    simp only [one_mul,hv]
  rw [eq,expand_contract (evalInput f) (fun _ a i => rankOne (v a) i) (fun _ _ => 1)]
  rw [Fintype.sum_prod_type]
  simp only [W,rank_purifies,prod_const_one,one_mul]


/-- Keep the private Kraus label in coherent memory. -/
def stack {I : Type} (K : I → Op A B) : Op A (I × B) :=
  fun a u => K u.1 a u.2

theorem stack_gram {I : Type} [Fintype I] [Fintype B] (K : I → Op A B) :
    gram (stack K) = ∑ i, gram (K i) := by
  funext a b
  simp [gram,stack,Fintype.sum_prod_type,sum_apply]

theorem kraus_split {I J : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype C]
    [DecidableEq A] (K : I → Op A B) (H : J → Op A C)
    (h : (∑ i, gram (K i)) + (∑ j, gram (H j)) = identLoc) :
    gram (stack K) + gram (stack H) = identLoc := by
  rw [stack_gram,stack_gram,h]

/-- A later local operation that ignores the stored label. -/
def keep {I : Type} [DecidableEq I] (J : Op B C) : Op (I × B) (I × C) :=
  fun b c => if b.1 = c.1 then J b.2 c.2 else 0

theorem chain_keep {I : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (K : I → Op A B) (J : Op B C) :
    chain (stack K) (keep J) = stack (fun i => chain (K i) J) := by
  funext a u
  simp only [chain,stack,keep,Fintype.sum_prod_type]
  rw [sum_comm]
  simp [mul_ite]


theorem exact_coordinate {d : ℕ} (A : Outcomes r m → Fin d → ℝ)
    (hm : 0 < (m:ℝ)) (hn : ∑ o, ∑ i, (A o i)^2 = 1) (h : score A = 1)
    (o : Outcomes r m) (i : Fin d) : A o i = projectionAmp A o i := by
  have b := projection_error A hm hn
  rw [h,sub_self] at b
  have u : (A o i - projectionAmp A o i)^2 ≤ 0 := by
    rw [← b]
    exact le_trans (single_le_sum (s := univ)
      (f := fun j => (A o j - projectionAmp A o j)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
      (single_le_sum (f := fun t => ∑ j, (A t j - projectionAmp A t j)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ o))
  nlinarith [sq_nonneg (A o i - projectionAmp A o i)]

theorem exact_amp (W : Output r m p q e)
    (hm : 0 < (m:ℝ)) (h : fidelity W = 1)
    (o : Outcomes r m) (x : Fin m) (i : Fin p) (j : Fin q) (a : Fin e) :
    W.F o i j a = if o.2.1 = o.2.2 then W.F (o.1,x,x) i j a else 0 := by
  have hn : ∑ t, ∑ b, (realAmp W t b)^2 = 1 := by
    simp only [← real_diagonal]
    exact W.normalized
  have ha := exact_coordinate (realAmp W) hm hn ((real_score W hm).trans h)
  have step (c : Bool) :
      coordinate W o (i,j,a,c) =
      if o.2.1 = o.2.2 then coordinate W (o.1,x,x) (i,j,a,c) else 0 := by
    let b := Fintype.equivFin (Env p q e) (i,j,a,c)
    have g : realAmp W o b =
        if o.2.1 = o.2.2 then realAmp W (o.1,x,x) b else 0 := by
      rw [ha o b,ha (o.1,x,x) b]
      simp [projectionAmp]
    simpa only [realAmp,b,Equiv.symm_apply_apply] using g
  apply Complex.ext
  · simpa [coordinate,apply_ite] using step false
  · simpa [coordinate,apply_ite] using step true

theorem gram_positive {T : Type} [Fintype T] (K : Op (Fin e) T) :
    positiveOp (gram K) := by
  refine ⟨Fintype.card T,fun a b => K a ((Fintype.equivFin T).symm b),?_⟩
  funext a b
  unfold gram
  exact (Equiv.sum_comp (Fintype.equivFin T).symm
    (fun i => (starRingEnd ℂ) (K a i) * K b i)).symm

theorem close_self {O : Type} [Fintype O] (U : O → Loc (Fin e)) :
    closeCQ U U 0 := by
  have h : positiveOp (0 : Loc (Fin e)) := by
    refine ⟨0,fun _ _ => 0,?_⟩
    funext a b
    simp [gram]
  refine ⟨fun _ => 0,fun _ => 0,fun _ => h,fun _ => h,?_,?_⟩
  · simp
  · simp [traceR]

theorem perfect_factor (W : Output r m p q e)
    (hm : 0 < (m:ℝ)) (h : fidelity W = 1) : 
    ∃ V : Fin r → Loc (Fin e), (∀ t, positiveOp (V t)) ∧
      ∑ t, traceR (V t) = 1 ∧ eve W = idealEve V := by
  have hn : 0 < m := by exact_mod_cast hm
  let x : Fin m := ⟨0,hn⟩
  let V : Fin r → Loc (Fin e) := fun t a b => (m:ℂ) * eve W (t,x,x) a b
  have hp (t : Fin r) : positiveOp (V t) := by
    let K : Op (Fin e) (Fin m × Fin p × Fin q) :=
      fun a u => (starRingEnd ℂ) (W.F (t,x,x) u.2.1 u.2.2 a)
    have eq : V t = gram K := by
      funext a b
      simp [V,K,gram,Fintype.sum_prod_type,eve]
    rw [eq]
    exact gram_positive K
  have he : eve W = idealEve (m := m) V := by
    funext o a b
    have en : (m:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    by_cases ho : o.2.1 = o.2.2
    · simp only [idealEve,ho,if_true,V,mul_div_cancel_left₀ _ en,eve,
        exact_amp W hm h o x]
    · simp [idealEve,ho,eve,exact_amp W hm h o x]
  refine ⟨V,hp,?_,?_⟩
  · rw [← ideal_total (fun t => traceR (V t)) hm]
    simp only [← trace_ideal,← he,eve_trace]
    exact W.normalized
  · exact he

theorem perfect_secret (W : Output r m p q e)
    (hm : 0 < (m:ℝ)) (h : fidelity W = 1) : Secret W 0 := by
  obtain ⟨V,hv,ht,he⟩ := perfect_factor W hm h
  refine ⟨V,hv,ht,?_⟩
  rw [he]
  exact close_self _


abbrev Rest (r p q e : ℕ) := Fin r × Fin p × Fin q × Fin e

def diagonalAmp (W : Output r m p q e) (b : Rest r p q e) (x : Fin m) :=
  W.F (b.1,x,x) b.2.1 b.2.2.1 b.2.2.2

/-- Real part of the reduced output entry between |xx> and |yy>. -/
def coherence (W : Output r m p q e) (x y : Fin m) :=
  ∑ b, ((starRingEnd ℂ) (diagonalAmp W b x) * diagonalAmp W b y).re

theorem coherence_fidelity (W : Output r m p q e) (hm : 0 < (m:ℝ))
    (h : ∀ x y, coherence W x y = 1/m) : fidelity W = 1 := by
  have ex : fidelity W = (∑ b, norm2 (∑ x, diagonalAmp W b x)) / m := by
    simp only [fidelity,Rest,Fintype.sum_prod_type,diagonalAmp,sum_div]
  have ne (b : Rest r p q e) :
      norm2 (∑ x, diagonalAmp W b x) =
      ∑ x, ∑ y, ((starRingEnd ℂ) (diagonalAmp W b x) * diagonalAmp W b y).re := by
    simpa only [Complex.ofReal_one,one_mul,mul_one] using
      norm_expand (fun _ => 1) (diagonalAmp W b)
  rw [ex]
  simp only [ne]
  rw [sum_comm]
  have f (x : Fin m) :
      (∑ b, ∑ y, ((starRingEnd ℂ) (diagonalAmp W b x) * diagonalAmp W b y).re) = 1 := by
    rw [sum_comm]
    change ∑ y, coherence W x y = 1
    simp [h,hm.ne']
  simp only [f]
  simp [hm.ne']

theorem bell_secret (W : Output r m p q e) (hm : 0 < (m:ℝ))
    (h : ∀ x y, coherence W x y = 1/m) : Secret W 0 :=
  perfect_secret W hm (coherence_fidelity W hm h)



/- Parallel application of the explicit two-branch decoder. -/
abbrev Alphabet (k n : ℕ) := Fin n → Col k
def size (k n : ℕ) := Fintype.card (Alphabet k n)
def letters (k n : ℕ) : Fin (size k n) ≃ Alphabet k n :=
  (Fintype.equivFin (Alphabet k n)).symm

theorem size_eq (k n : ℕ) : size k n = (2^k)^n := by
  simp [size,Alphabet,Col,Fintype.card_fun]

theorem size_real (k n : ℕ) : (size k n : ℝ) = (qdim k)^n := by
  rw [size_eq,qdim]
  push_cast
  rfl

theorem size_pos (k n : ℕ) : 0 < (size k n : ℝ) := by
  rw [size_real]
  exact pow_pos (qpos k) n

theorem size_rate (k n : ℕ) : Real.log (size k n) = n*(k*Real.log 2) := by
  rw [size_real,Real.log_pow,qdim,Real.log_pow]

def branchEntry (xs : List (Step (2*k))) (x y : BellSpace k)
    (w : Bool × Col (2*k)) : ℝ :=
  pauliSign w.2 x.2 * pauliSign w.2 y.2 *
    ∑ i, ∑ a, ∑ b, ∑ j, circuitRead xs w.1 a b w.2 i j *
      flagged xs w.1 a b (x.1,pauliP w.2 x.2) (y.1,pauliP w.2 y.2) j i

theorem sum_branch (xs : List (Step (2*k))) (x y : BellSpace k) :
    ∑ w, branchEntry xs x y w = phi x y := by
  rw [Fintype.sum_prod_type,← circuit_exact xs x y]
  rfl

def parallelOut (xs : List (Step (2*k))) (n : ℕ)
    (x y u v : Fin (size k n)) : ℝ :=
  ∑ w : Fin n → Bool × Col (2*k), ∏ j,
    branchEntry xs (letters k n x j,letters k n y j)
      (letters k n u j,letters k n v j) (w j)

theorem parallel_exact (xs : List (Step (2*k))) (n : ℕ)
    (x y u v : Fin (size k n)) :
    parallelOut xs n x y u v =
      if x=y ∧ u=v then 1/(size k n : ℝ) else 0 := by
  unfold parallelOut
  rw [← Fintype.prod_sum (fun j w => branchEntry xs (letters k n x j,letters k n y j)
      (letters k n u j,letters k n v j) w)]
  simp only [sum_branch,phi]
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      simp [size_real,one_div]
  · next h =>
      have bad : ∃ j, ¬ (letters k n x j = letters k n y j ∧
          letters k n u j = letters k n v j) := by
        by_contra! H
        exact h ⟨(letters k n).injective (funext fun j => (H j).1),
          (letters k n).injective (funext fun j => (H j).2)⟩
      obtain ⟨j,hj⟩ := bad
      apply prod_eq_zero (mem_univ j)
      exact if_neg hj

def reducedEntry (W : Output r m p q e) (x y u v : Fin m) : ℂ :=
  ∑ b : Rest r p q e, W.F (b.1,x,y) b.2.1 b.2.2.1 b.2.2.2 *
    (starRingEnd ℂ) (W.F (b.1,u,v) b.2.1 b.2.2.1 b.2.2.2)

def ExtendsDecoder (xs : List (Step (2*k))) (n : ℕ)
    (W : Output r (size k n) p q e) : Prop :=
  ∀ x y u v, reducedEntry W x y u v = (parallelOut xs n x y u v : ℂ)

theorem decoder_secure {W : Output r (size k n) p q e} (h : ExtendsDecoder xs n W) :
    fidelity W = 1 ∧ Secret W 0 := by
  have f (x y : Fin (size k n)) : coherence W x y = 1/(size k n : ℝ) := by
    have H := congrArg Complex.re (h y y x x)
    simpa only [reducedEntry,parallel_exact,Complex.ofReal_re,Complex.re_sum,
      and_self,if_true,coherence,diagonalAmp,mul_comm] using H
  exact ⟨coherence_fidelity W (size_pos k n) f,bell_secret W (size_pos k n) f⟩

def uniformAmp (m : ℕ) (o : Outcomes 1 m) : ℂ :=
  if o.2.1 = o.2.2 then (Real.sqrt (1/(m:ℝ)) : ℂ) else 0

theorem uniform_norm (hm : 0 < (m:ℝ)) :
    ∑ o, norm2 (uniformAmp m o) = 1 := by
  have H (o : Outcomes 1 m) :
      norm2 (uniformAmp m o) = idealLaw (fun _ => 1) o := by
    by_cases h : o.2.1 = o.2.2
    · simp only [uniformAmp,h,if_true,norm2,idealLaw,Complex.ofReal_re,Complex.ofReal_im,Real.sq_sqrt (by positivity : 0 ≤ 1/(m:ℝ))]
      ring
    · simp [uniformAmp,h,norm2,idealLaw]
  simp only [H,ideal_total _ hm]
  simp

def uniformOutput (hm : 0 < (m:ℝ)) : Output 1 m 1 1 1 where
  F := fun o _ _ _ => uniformAmp m o
  normalized := by simpa using uniform_norm hm

theorem decoder_extension (xs : List (Step (2*k))) (n : ℕ) :
    ExtendsDecoder xs n (uniformOutput (size_pos k n)) := by
  intro x y u v
  rw [parallel_exact]
  have ht := Real.mul_self_sqrt (by positivity : 0 ≤ 1/(size k n : ℝ))
  by_cases a : x=y <;> by_cases b : u=v <;>
    simp [reducedEntry,Rest,Fintype.sum_prod_type,uniformOutput,uniformAmp,a,b,
      ← Complex.ofReal_mul,ht]
  simpa using congrArg Complex.ofReal ht


/-- Guaranteed rate of the explicit parallel circuit, tested against every
extension of its reduced output. No optimization over flagged protocols. -/
def DecoderRate (xs : List (Step (2*k))) (R : ℝ) : Prop :=
  ∀ n : ℕ, n * R ≤ Real.log (size k n) ∧
    (∃ (r p q e : ℕ) (W : Output r (size k n) p q e), ExtendsDecoder xs n W) ∧
    ∀ {r p q e : ℕ} (W : Output r (size k n) p q e),
      ExtendsDecoder xs n W → fidelity W = 1 ∧ Secret W 0

theorem decoder_rate (xs : List (Step (2*k))) : DecoderRate xs (k*Real.log 2) := by
  intro n
  refine ⟨(size_rate k n).ge,⟨1,1,1,1,_,decoder_extension xs n⟩,?_⟩
  intro _ _ _ _ W h
  exact decoder_secure h

theorem parallel_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      DecoderRate xs (k*Real.log 2) ∧
      (∀ a b x y i j, (∑ f, flagged xs f a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, C < (k*Real.log 2 - capacity xs bell) / Real.log 2 := by
  obtain ⟨d,ys,h,_,e,b⟩ := instrument_gap C
  refine ⟨d,ys,h,decoder_rate ys,e,?_⟩
  intro bell
  rw [sub_div,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  exact b bell


/- Trace-distance certificates in an explicit spectral basis. -/
def diagM (v : Fin e → ℝ) : Loc (Fin e) :=
  fun i j => if i=j then (v i : ℂ) else 0

def orthRows (K : Loc (Fin e)) : Prop :=
  ∀ i j, (∑ a, (starRingEnd ℂ) (K a i) * K a j) = if i=j then 1 else 0

theorem back_trace {K : Loc (Fin e)} (h : orthRows K) (X : Loc (Fin e)) :
    traceR (back K X) = traceR X := by
  have H : (∑ a, back K X a a) = ∑ a, X a a := by
    unfold back
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    unfold orthRows at h
    simp only [← sum_mul,h]
    simp [ite_mul]
  simpa only [traceR,Complex.re_sum] using congrArg Complex.re H

theorem back_positive (K : Loc (Fin e)) {X : Loc (Fin e)} (h : positiveOp X) :
    positiveOp (back K X) := by
  obtain ⟨d,J,rfl⟩ := h
  exact ⟨d,chain K J,(chain_gram K J).symm⟩

theorem back_sub (K X Y : Loc (Fin e)) : back K (X-Y) = back K X - back K Y := by
  funext a b
  simp [back,mul_sub,sum_sub_distrib]

theorem diag_positive (v : Fin e → ℝ) (hv : ∀ i, 0 ≤ v i) : positiveOp (diagM v) := by
  refine ⟨e,diagM (fun i => √(v i)),?_⟩
  funext a b
  by_cases h : a=b
  · subst b
    simp [gram,diagM,apply_ite,ite_mul,← Complex.ofReal_mul,Real.mul_self_sqrt (hv a)]
  · simp [gram,diagM,apply_ite,ite_mul,h,Ne.symm h]

theorem diag_trace (v : Fin e → ℝ) : traceR (diagM v) = ∑ i, v i := by
  simp [traceR,diagM]

def IsSpectrum (X : Loc (Fin e)) (v : Fin e → ℝ) : Prop :=
  ∃ U V : Loc (Fin e), orthRows U ∧ orthRows V ∧
    X = back U (diagM v) ∧ diagM v = back V X

theorem spectral_split {X : Loc (Fin e)} {v : Fin e → ℝ} (h : IsSpectrum X v) :
    ∃ H G, positiveOp H ∧ positiveOp G ∧ X = H-G ∧
      traceR H + traceR G = ∑ i, |v i| := by
  obtain ⟨K,_,hk,_,hx,_⟩ := h
  let a := fun i => max (v i) 0
  let b := fun i => max (-v i) 0
  have he : diagM v = diagM a - diagM b := by
    funext i j
    by_cases h : i=j
    · have hh : v i = a i - b i := by
        dsimp [a,b]
        rcases le_total 0 (v i) with hi | hi
        · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),sub_zero]
        · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi),zero_sub,neg_neg]
      simpa [diagM,h] using congrArg Complex.ofReal hh
    · simp [diagM,h]
  refine ⟨back K (diagM a),back K (diagM b),
    back_positive K (diag_positive a (fun i => le_max_right _ _)),
    back_positive K (diag_positive b (fun i => le_max_right _ _)),?_,?_⟩
  · rw [hx,he,back_sub]
  · rw [back_trace hk,back_trace hk,diag_trace,diag_trace,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [a,b]
    rcases le_total 0 (v i) with hi | hi
    · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),abs_of_nonneg hi,add_zero]
    · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi),abs_of_nonpos hi,zero_add]


theorem spectral_min {X : Loc (Fin e)} {v : Fin e → ℝ} (h : IsSpectrum X v)
    {H G : Loc (Fin e)} (hp : positiveOp H) (gp : positiveOp G) (he : X = H-G) :
    ∑ i, |v i| ≤ traceR H + traceR G := by
  obtain ⟨_,V,_,hv,_,hd⟩ := h
  rw [he,back_sub] at hd
  rw [← back_trace hv H,← back_trace hv G]
  unfold traceR
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have a := diag_pos (back_positive V hp) i
  have b := diag_pos (back_positive V gp) i
  have c := congrArg Complex.re (congrFun (congrFun hd i) i)
  simp only [diagM,if_true,Complex.ofReal_re,Pi.sub_apply,Complex.sub_re] at c
  rw [abs_le]
  constructor <;> linarith

theorem distance_iff {O : Type} [Fintype O] (X Y : O → Loc (Fin e)) (ε : ℝ)
    (v : O → Fin e → ℝ) (hv : ∀ o, IsSpectrum (X o - Y o) (v o)) :
    closeCQ X Y ε ↔ (∑ o, ∑ i, |v o i|) / 2 ≤ ε := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm ε]
  constructor
  · rintro ⟨H,G,hp,gp,h,t⟩
    rw [← sum_add_distrib] at t
    exact le_trans (sum_le_sum fun o _ => spectral_min (hv o) (hp o) (gp o) (h o)) t
  · intro t
    choose H G hp gp h a using fun o => spectral_split (hv o)
    refine ⟨H,G,hp,gp,h,?_⟩
    rw [← sum_add_distrib]
    simp only [a]
    exact t


theorem positive_add {H G : Loc (Fin e)} (h : positiveOp H) (g : positiveOp G) :
    positiveOp (H+G) := by
  obtain ⟨d,K,rfl⟩ := h
  obtain ⟨f,J,rfl⟩ := g
  let P : Op (Fin e) (Fin d ⊕ Fin f) := fun a => Sum.elim (K a) (J a)
  have E : gram K + gram J = gram P := by
    funext a b
    simp [P,gram,Fintype.sum_sum_type]
  rw [E]
  exact gram_positive P

theorem trace_add (H G : Loc (Fin e)) : traceR (H+G) = traceR H + traceR G := by
  simp [traceR,sum_add_distrib]

theorem close_triangle {O : Type} [Fintype O] {X Y Z : O → Loc (Fin e)}
    {a b : ℝ} (h : closeCQ X Y a) (g : closeCQ Y Z b) : closeCQ X Z (a+b) := by
  obtain ⟨H,G,hp,gp,he,ht⟩ := h
  obtain ⟨J,K,jp,kp,je,jt⟩ := g
  refine ⟨fun o => H o + J o,fun o => G o + K o,
    fun o => positive_add (hp o) (jp o),fun o => positive_add (gp o) (kp o),?_,?_⟩
  · intro o
    rw [add_sub_add_comm,← he,← je,sub_add_sub_cancel]
  · simp only [trace_add,sum_add_distrib]
    linarith

/-- Trace-distance error specified by finite spectral data, with the
eigenbasis equations checked in both directions. -/
def spectralClose {O : Type} [Fintype O] (X Y : O → Loc (Fin e)) (ε : ℝ) : Prop :=
  ∃ v : O → Fin e → ℝ, (∀ o, IsSpectrum (X o - Y o) (v o)) ∧
    (∑ o, ∑ i, |v o i|) / 2 ≤ ε

theorem spectral_close {O : Type} [Fintype O] {X Y : O → Loc (Fin e)} {ε : ℝ}
    (h : spectralClose X Y ε) : closeCQ X Y ε := by
  obtain ⟨v,hv,t⟩ := h
  exact (distance_iff X Y ε v hv).2 t

def spectralKey (W : Output r m p q e) (ε : ℝ) : Prop :=
  ∃ V : Fin r → Loc (Fin e), (∀ t, positiveOp (V t)) ∧
    ∑ t, traceR (V t) = 1 ∧ spectralClose (eve W) (idealEve V) ε

/-- A protocol may approximate a target output at the same public
alphabet. In the Bell case only the projection probability is needed. -/
def Approximates (bell : Bool) (W : Output r m p q e) (ε : ℝ) : Prop :=
  ∃ (a b : ℕ) (T : Output r m a b e),
    if bell then |fidelity W - fidelity T| ≤ ε ∧ 1-ε ≤ fidelity T
    else spectralClose (eve W) (eve T) ε ∧ spectralKey T ε

theorem approximate_pass (bell : Bool) (W : Output r m p q e) (ε : ℝ)
    (h : Approximates bell W (ε/2)) :
    if bell then 1-ε ≤ fidelity W else Secret W ε := by
  obtain ⟨_,_,T,h⟩ := h
  split at h <;> rename_i hb
  · rw [if_pos hb]
    linarith [(abs_le.mp h.1).1,h.2]
  · rw [if_neg hb]
    obtain ⟨hs,V,hv,ht,hk⟩ := h
    refine ⟨V,hv,ht,?_⟩
    simpa only [add_halves] using close_triangle (spectral_close hs) (spectral_close hk)

/-- All sufficiently large block lengths, a single protocol per block
and tolerance, tested against every finite purification. -/
def SecureRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ r m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ ∃ P : Protocol xs n r m,
      ∀ (e : ℕ) (S : Purification xs n e), Approximates bell (result P S) ε

theorem secure_reduction {bell : Bool} {R : ℝ} (h : SecureRate xs bell R) :
    Achievable xs bell R := by
  intro s hs ε he N
  obtain ⟨l,H⟩ := h s hs (ε/2) (by positivity)
  obtain ⟨t,u,hu,hR,P,b⟩ := H (max N l) (le_max_right _ _)
  obtain ⟨d,⟨S⟩⟩ := purification_exists xs (max N l)
  exact ⟨max N l,le_max_left _ _,t,u,d,hu,hR,P,S,approximate_pass bell _ ε (b d S)⟩

def secureCapacity (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | SecureRate xs bell R})

theorem secure_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ bell, secureCapacity xs bell ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,b⟩ := tree_converse k θ ht ht'
  refine ⟨ys,l,d,?_⟩
  intro bell
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  intro R hR
  rcases Set.mem_insert_iff.mp hR with rfl | hr
  · exact upper_nonneg k θ ht'
  · exact b bell R (reduction (secure_reduction hr))


theorem spectral_self {O : Type} [Fintype O] (X : O → Loc (Fin e))
    {ε : ℝ} (he : 0 ≤ ε) : spectralClose X X ε := by
  refine ⟨fun _ _ => 0,?_,by simpa using he⟩
  intro o
  have u : orthRows (identLoc (A := Fin e)) := by
    intro i j
    simp [identLoc,apply_ite,eq_comm]
  refine ⟨_,_,u,u,?_,?_⟩ <;> funext i j <;> simp [back,diagM]

theorem decoder_pass {W : Output r (size k n) p q e} (h : ExtendsDecoder xs n W)
    (bell : Bool) {ε : ℝ} (he : 0 ≤ ε) : Approximates bell W ε := by
  have hf := (decoder_secure h).1
  refine ⟨p,q,W,?_⟩
  split
  · simp only [sub_self,abs_zero,hf]
    exact ⟨he,by linarith⟩
  · obtain ⟨V,hv,ht,eq⟩ := perfect_factor W (size_pos k n) hf
    refine ⟨spectral_self _ he,V,hv,ht,?_⟩
    rw [eq]
    exact spectral_self _ he

theorem secure_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧ DecoderRate xs (k*Real.log 2) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, f*k < (k*Real.log 2 - secureCapacity xs bell) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  obtain ⟨ys,l,d,b⟩ := secure_bound k θ h (by linarith)
  refine ⟨ys,l,d,decoder_rate ys,discard ys,?_⟩
  intro bell
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ (b bell)

theorem secure_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      DecoderRate xs (k*Real.log 2) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, C < (k*Real.log 2 - secureCapacity xs bell) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := secure_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,a,b,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,a,b,?_⟩
  intro bell
  apply lt_trans _ (g bell)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]


end Instrument
end Lockability

namespace Lockability.Instrument
open Finset
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {A B X Y Z D I : Type} {r m p q : ℕ}
variable {L : Fin r → Final A m p} {R : Fin r → Final B m q}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {K : Op A X} {H : Op B Y} {S : Finset (Fin r)}

omit [DecidableEq X] in
theorem assoc_op [Fintype Z] (F : Op A X) (G : Op X Z) (J : Op Z D) :
    chain (chain F G) J = chain F (chain G J) := by
  funext x y
  simp only [chain,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem flip_run (h : Run L R K H S) : Run R L H K S := by
  induction h with
  | finish t U V hu hv el er => exact .finish t V U hv hu er el
  | left J G e _ _ d a b => exact .right J G e a b d
  | right J G e _ _ d a b => exact .left J G e a b d

theorem precompose (h : Run L R K H S) [Fintype Z] [DecidableEq Z]
    (F : Op A Z) (J : Op Z X) (hj : gram J = identLoc) (e : K = chain F J) :
    Run L R F H S := by
  induction h generalizing Z with
  | finish t U V hu hv el er =>
    refine .finish t (chain J U) V ?_ hv ?_ er
    · rw [chain_gram,hu,back_id,hj]
    · rw [el,e,assoc_op]
  | left U V hv a b d _ _ =>
    refine .left (chain J U) (chain J V) (by rw [split_gram _ _ _ hv,hj]) ?_ ?_ d
    · rwa [← assoc_op,← e]
    · rwa [← assoc_op,← e]
  | right U V hv _ _ d a b =>
    exact .right U V hv (a F J hj e) (b F J hj e) d


variable [DecidableEq I] [Fintype D] [DecidableEq D]

def groupOp (s : Finset I) (U : I → Op X D) : Op X (↥s × D) :=
  fun x z => U z.1 x z.2
def ungroup (s : Finset I) (D : Type) [DecidableEq D] (i : I) : Op (↥s × D) D :=
  fun x y => if x.1.val=i then identLoc x.2 y else 0

omit [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq D] in
theorem group_gram (s : Finset I) (U : I → Op X D) :
    gram (groupOp s U) = ∑ i ∈ s, gram (U i) := by
  funext a b
  simp only [gram,groupOp,Fintype.sum_prod_type,sum_apply]
  exact sum_attach s (fun i => ∑ j, (starRingEnd ℂ) (U i a j) * U i b j)

theorem ungroup_gram (s : Finset I) (D : Type) [Fintype D] [DecidableEq D] :
    ∑ i ∈ s, gram (ungroup s D i) = identLoc := by
  funext a b
  rcases a with ⟨⟨i,hi⟩,x⟩
  rcases b with ⟨⟨j,hj⟩,y⟩
  simp [sum_apply,gram,ungroup,identLoc,apply_ite,ite_mul,mul_ite,hi,hj,eq_comm,
    ite_and]
  split_ifs <;> simp_all

omit [Fintype X] [DecidableEq X] in
theorem recover_group (U : I → Op X D) (s : Finset I) (i : I) (hi : i ∈ s) :
    chain (groupOp s U) (ungroup s D i) = U i := by
  funext a b
  simp only [chain,Fintype.sum_prod_type,groupOp,ungroup,identLoc]
  have e (j : ↥s) : (j.val=i) = (j=⟨i,hi⟩) := by simp [Subtype.ext_iff]
  simp [e,mul_ite]


theorem announce_left (s : Finset I) (hs : s.Nonempty) (U : I → Op X D)
    (hu : ∑ i ∈ s, gram (U i) = identLoc) (T : I → Finset (Fin r))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j))
    (next : ∀ i ∈ s, Run L R (chain K (U i)) H (T i)) :
    Run L R K H (s.biUnion T) := by
  induction s using Finset.induction_on generalizing X with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [sum_insert hi] at hu
    rw [biUnion_insert]
    by_cases h : s.Nonempty
    · refine .left (U i) (groupOp s U) (by rw [group_gram,hu])
        (next i (mem_insert_self _ _)) ?_ ?_
      · refine ih h (ungroup s D) (ungroup_gram s D) ?_ ?_
        · exact fun j hj l hl => dis j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
        · intro j hj
          rw [assoc_op,recover_group U s j hj]
          exact next j (mem_insert_of_mem hj)
      · rw [disjoint_biUnion_right]
        intro j hj
        exact dis i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (fun e => hi (e.symm ▸ hj))
    · have se := not_nonempty_iff_eq_empty.mp h
      subst s
      simp only [sum_empty,add_zero] at hu
      simp only [biUnion_empty,union_empty]
      exact precompose (next i (mem_insert_self _ _)) K (U i) hu rfl

theorem announce_right (s : Finset I) (hs : s.Nonempty) (U : I → Op Y D)
    (hu : ∑ i ∈ s, gram (U i) = identLoc) (T : I → Finset (Fin r))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j))
    (next : ∀ i ∈ s, Run L R K (chain H (U i)) (T i)) :
    Run L R K H (s.biUnion T) :=
  flip_run (announce_left s hs U hu T dis (fun i hi => flip_run (next i hi)))


end Lockability.Instrument

namespace Lockability.Instrument
open Finset
variable {A B X Y Z I J D : Type} {m p q : ℕ}
variable [Fintype I] [Fintype J] [Fintype D] [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Three public messages. The outcome alphabets need not be binary.
Private workspace can include any finite Kraus index. -/
structure Exchange (A B X Y Z I J D : Type) (m p q : ℕ)
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] where
  first : I → Op A X
  reply : I → J → Op B Y
  last : I → J → D → Op X Z
  finishA : I → J → D → Final Z m p
  finishB : I → J → D → Final Y m q
  h1 : ∑ i, gram (first i) = identLoc
  h2 : ∀ i, ∑ j, gram (reply i j) = identLoc
  h3 : ∀ i j, ∑ d, gram (last i j d) = identLoc
  hA : ∀ i j d, gram (finishA i j d) = identLoc
  hB : ∀ i j d, gram (finishB i j d) = identLoc

variable (P : Exchange A B X Y Z I J D m p q)
def sender (t : Fin (Fintype.card (I × J × D))) : Final A m p :=
  let u := (Fintype.equivFin (I × J × D)).symm t
  chain (chain (P.first u.1) (P.last u.1 u.2.1 u.2.2)) (P.finishA u.1 u.2.1 u.2.2)
def receiver (t : Fin (Fintype.card (I × J × D))) : Final B m q :=
  let u := (Fintype.equivFin (I × J × D)).symm t
  chain (P.reply u.1 u.2.1) (P.finishB u.1 u.2.1 u.2.2)

omit [Fintype X] [DecidableEq X] in
theorem start_op (U : Op A X) : chain (wire A) U = U := by
  funext a x
  simp [chain,wire,identLoc,ite_mul]

theorem exchange_run [Nonempty I] [Nonempty J] [Nonempty D] :
    Run (sender P) (receiver P) (wire _) (wire _) univ := by
  classical
  let code := Fintype.equivFin (I × J × D)
  let T := fun (i : I) (j : J) (d : D) => ({code (i,j,d)} : Finset _)
  let M := fun i j => univ.biUnion (T i j)
  let N := fun i => univ.biUnion (M i)
  have all : univ.biUnion N = univ := by
    ext t
    obtain ⟨⟨i,j,d⟩,rfl⟩ := code.surjective t
    simp [N,M,T]
  rw [← all]
  refine announce_left univ univ_nonempty P.first P.h1 N ?_ ?_
  · intro i _ l _ ne
    simp [N,M,T,disjoint_biUnion_left,disjoint_biUnion_right,ne,Ne.symm ne]
  intro i _
  rw [start_op]
  refine announce_right univ univ_nonempty (P.reply i) (P.h2 i) (M i) ?_ ?_
  · intro j _ l _ ne
    simp [M,T,disjoint_biUnion_left,disjoint_biUnion_right,ne,Ne.symm ne]
  intro j _
  rw [start_op]
  refine announce_left univ univ_nonempty (P.last i j) (P.h3 i j) (T i j) ?_ ?_
  · intro d _ l _ ne
    simp [T,ne,Ne.symm ne]
  intro d _
  refine .finish (code (i,j,d)) (P.finishA i j d) (P.finishB i j d)
    (P.hA i j d) (P.hB i j d) ?_ ?_
  · simp [sender,code]
  · simp [receiver,code]


end Lockability.Instrument
namespace Lockability.Instrument
open Finset

variable {A B C D E F I J : Type}

def tensor (K : Op A B) (H : Op C D) : Op (A × C) (B × D) :=
  fun a b => K a.1 b.1 * H a.2 b.2

theorem tensor_gram [Fintype B] [Fintype D] (K : Op A B) (H : Op C D) :
    gram (tensor K H) = tensor (gram K) (gram H) := by
  funext x y
  simp only [gram,tensor,Fintype.sum_prod_type,map_mul,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem tensor_chain [Fintype B] [Fintype D] (K : Op A B) (H : Op C D)
    (J : Op B E) (G : Op D F) :
    chain (tensor K H) (tensor J G) = tensor (chain K J) (chain H G) := by
  funext x y
  simp only [chain,tensor,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem tensor_id (A B : Type) [DecidableEq A] [DecidableEq B] :
    tensor (wire A) (wire B) = wire (A × B) := by
  funext a b
  rcases a with ⟨a,c⟩
  rcases b with ⟨b,d⟩
  by_cases h : a=b <;> simp [tensor,wire,identLoc,h]

def Complete [Fintype I] [Fintype B] [DecidableEq A] (K : I → Op A B) :=
  ∑ i, gram (K i) = identLoc

theorem tensor_complete [Fintype I] [Fintype J] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq C] {K : I → Op A B} {H : I → J → Op C D}
    (hk : Complete K) (hh : ∀ i, Complete (H i)) :
    Complete (fun z : I × J => tensor (K z.1) (H z.1 z.2)) := by
  unfold Complete at *
  funext x y
  simp only [Fintype.sum_prod_type,sum_apply,tensor_gram,tensor,← mul_sum]
  have e (i : I) := congrFun (congrFun (hh i) x.2) y.2
  simp only [sum_apply] at e
  have g := congrFun (congrFun hk x.1) y.1
  simp only [sum_apply] at g
  simp only [e,← sum_mul,g]
  exact congrFun (congrFun (tensor_id A C) x) y

def parallel {ι : Type} [Fintype ι] (K : ι → Op A B) : Op (ι → A) (ι → B) :=
  fun a b => ∏ i, K i (a i) (b i)

variable {ι : Type} [Fintype ι]

theorem parallel_gram [DecidableEq ι] [Fintype B] (K : ι → Op A B) :
    gram (parallel K) = parallel (fun i => gram (K i)) := by
  classical
  funext x y
  simp only [gram,parallel,map_prod,← prod_mul_distrib,Fintype.prod_sum]

theorem parallel_chain [DecidableEq ι] [Fintype B] (K : ι → Op A B) (H : ι → Op B C) :
    chain (parallel K) (parallel H) = parallel (fun i => chain (K i) (H i)) := by
  classical
  funext x y
  simp only [chain,parallel,← prod_mul_distrib,Fintype.prod_sum]

theorem parallel_id [DecidableEq A] [DecidableEq ι] :
    parallel (fun _ : ι => wire A) = wire (ι → A) := by
  funext x y
  by_cases e : x=y
  · simp [wire,identLoc,parallel,e]
  · obtain ⟨i,h⟩ := Function.ne_iff.mp e
    simp only [parallel,wire,identLoc,if_neg e]
    exact prod_eq_zero (mem_univ i) (if_neg h)

theorem parallel_complete [DecidableEq ι] [Fintype B] [Fintype I] [DecidableEq A]
    {K : ι → I → Op A B} (h : ∀ i, Complete (K i)) :
    Complete (fun s : ι → I => parallel (fun i => K i (s i))) := by
  unfold Complete at *
  funext x y
  have g (i : ι) := congrFun (congrFun (h i) (x i)) (y i)
  simp only [sum_apply] at g
  simp only [sum_apply,parallel_gram,parallel]
  rw [← Fintype.prod_sum (fun i z => gram (K i z) (x i) (y i))]
  simp only [g]
  exact congrFun (congrFun (parallel_id (A := A) (ι := ι)) x) y


theorem fixed_tensor [Fintype I] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq C]
    {K : I → Op A B} (hk : Complete K) :
    Complete (fun i => tensor (K i) (wire C)) := by
  unfold Complete at *
  funext x y
  have e := congrFun (congrFun hk x.1) y.1
  simp only [sum_apply] at e
  simp only [sum_apply,tensor_gram,wire_gram,tensor,← sum_mul,e]
  exact congrFun (congrFun (tensor_id A C) x) y

theorem fixed_left [Fintype I] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq C]
    {K : I → Op A B} (hk : Complete K) :
    Complete (fun i => tensor (wire C) (K i)) := by
  unfold Complete at *
  funext x y
  have e := congrFun (congrFun hk x.2) y.2
  simp only [sum_apply] at e
  simp only [sum_apply,tensor_gram,wire_gram,tensor,← mul_sum,e]
  exact congrFun (congrFun (tensor_id C A) x) y

theorem stop_op [Fintype B] [DecidableEq B] (U : Op A B) : chain U (wire B) = U := by
  funext a b
  simp [chain,wire,identLoc,mul_ite]

def measureBit (u r t : Bool) : Op Bool Bool := fun a b => localP u r t b a

theorem bit_gram (u r t : Bool) : gram (measureBit u r t) = localP u r t := by
  funext a b
  simp only [gram,measureBit,localP_star,local_pvm,if_true]

theorem bit_complete (u r : Bool) : Complete (measureBit u r) := by
  unfold Complete
  funext a b
  simp only [sum_apply,bit_gram,local_complete,identLoc]

abbrev Dual := Bool × Bool
abbrev Lab := Dual × Bool
def orient (f : Bool) : Bits ≃ Lab where
  toFun x := if f then ((x.2.2,x.2.1),x.1) else ((x.1,x.2.2),x.2.1)
  invFun x := if f then (x.2,x.1.2,x.1.1) else (x.1.1,x.2,x.1.2)
  left_inv _ := by cases f <;> rfl
  right_inv _ := by cases f <;> rfl

def prep (f : Bool) (i : Dual) :=
  tensor (measureBit false true i.1) (measureBit (!f) false i.2)

def target (f : Bool) (i j : Dual) :=
  measureBit (xor i.1 j.1) (if f then false else xor i.2 j.2)

def sendSite (f : Bool) (i : Dual) := tensor (prep f i) (wire Bool)
def replySite (f : Bool) (i : Dual) (j : Lab) :=
  tensor (prep f j.1) (target f i j.1 j.2)
def lastSite (f : Bool) (i : Dual) (j : Lab) (d : Bool) :=
  tensor (wire Dual) (target f i j.1 d)

theorem prep_complete (f : Bool) : Complete (prep f) :=
  tensor_complete (K := measureBit false true) (H := fun _ => measureBit (!f) false)
    (bit_complete _ _) (fun _ => bit_complete _ _)

theorem send_complete (f : Bool) : Complete (sendSite f) :=
  fixed_tensor (prep_complete f)
theorem reply_complete (f : Bool) (i : Dual) : Complete (replySite f i) :=
  tensor_complete (K := prep f) (H := target f i) (prep_complete f)
    (fun _ => bit_complete _ _)
theorem last_complete (f : Bool) (i : Dual) (j : Lab) : Complete (lastSite f i j) :=
  fixed_left (bit_complete _ _)

theorem site_chain (f : Bool) (i : Dual) (j : Lab) (d : Bool) :
    chain (sendSite f i) (lastSite f i j d) = tensor (prep f i) (target f i j.1 d) := by
  rw [sendSite,lastSite,tensor_chain,stop_op,start_op]


abbrev Message := Dual × Lab × Bool
abbrev Path := Bool × Bool × Bool × Bool × Bool × Bool
def second (f r : Bool) := if f then false else r

/-- Reindex the three public messages by the decoded bit and five
remaining public bits. The sign compensates the imaginary Pauli. -/
def encodeSite (f : Bool) : Path ≃ Message where
  toFun w := match w with
    | (t,a,b,r,c,d) =>
      ((a,c),((b,xor c r),xor d (xor t ((xor a b) && second f r))),d)
  invFun z :=
    let a := z.1.1
    let b := z.2.1.1.1
    let r := xor z.1.2 z.2.1.1.2
    let d := z.2.2
    (xor (xor d z.2.1.2) ((xor a b) && second f r),a,b,r,z.1.2,d)
  left_inv w := by
    rcases w with ⟨t,a,b,r,c,d⟩
    simp [Bool.xor_assoc]
  right_inv z := by
    rcases z with ⟨⟨a,c⟩,⟨⟨b,g⟩,v⟩,d⟩
    simp [Bool.xor_assoc]

def siteEffect (f : Bool) (z : Message) (x y : Site) : ℂ :=
  gram (chain (sendSite f z.1) (lastSite f z.1 z.2.1 z.2.2))
    (orient f x.1) (orient f y.1) *
  gram (replySite f z.1 z.2.1) (orient f x.2) (orient f y.2)

theorem ctrl_eq (i x y : Bool) : localP false true i x y =
    if x=i then (bitEntry false x y : ℂ) else 0 := by
  cases i <;> cases x <;> cases y <;> norm_num [localP,localObs,bitEntry,signBit]

def factor (f : Bool) (x y : Site) (r c d t : Bool) : ℂ :=
  let a := orient f x.1
  let b := orient f x.2
  let g := orient f y.1
  let h := orient f y.2
  let u := xor a.1.1 b.1.1
  let v := second f r
  (pairBit false a.1.1 b.1.1 g.1.1 h.1.1 : ℂ) *
    (localP (!f) false c a.1.2 g.1.2 * localP (!f) false (xor c r) b.1.2 h.1.2) *
    (localP u v d a.2 g.2 * localP u v (xor d (xor t (u && v))) b.2 h.2)

theorem indexed_site (f : Bool) (x y : Site) (t a b r c d : Bool) :
    siteEffect f (encodeSite f (t,a,b,r,c,d)) x y =
      if (orient f x.1).1.1=a then
        (if (orient f x.2).1.1=b then factor f x y r c d t else 0) else 0 := by
  simp only [siteEffect,site_chain,encodeSite,Equiv.coe_fn_mk,replySite,prep,target,
    tensor_gram,tensor,bit_gram,ctrl_eq]
  by_cases h : (orient f x.1).1.1=a <;> by_cases g : (orient f x.2).1.1=b <;> simp [h,g]
  subst a
  subst b
  simp [factor,second,pairBit]
  ring

theorem sum_factor (f : Bool) (x y : Site) (t r : Bool) :
    ∑ c, ∑ d, factor f x y r c d t =
    let a := orient f x.1
    let b := orient f x.2
    let g := orient f y.1
    let h := orient f y.2
    (pairBit false a.1.1 b.1.1 g.1.1 h.1.1 : ℂ) *
    (pairP (!f) false r a.1.2 b.1.2 g.1.2 h.1.2 : ℂ) *
    (pairP (xor a.1.1 b.1.1) (second f r) t a.2 b.2 g.2 h.2 : ℂ) := by
  simp only [factor,← mul_sum,← sum_mul,pairP_local,Bool.and_false,Bool.xor_false]


theorem site_aggregate (f t : Bool) (x y : Site) :
    (∑ a, ∑ b, ∑ r, ∑ c, ∑ d,
      siteEffect f (encodeSite f (t,a,b,r,c,d)) x y) = (oneRead f t x y : ℂ) := by
  simp only [indexed_site,sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,
    if_true,sum_factor]
  cases f
  · simp only [orient,Equiv.coe_fn_mk,oneRead,second,Bool.false_eq_true,if_false,
      Bool.not_false,compareLocal_eq,Complex.ofReal_mul,Complex.ofReal_sum,mul_assoc,← mul_sum]
  · simp only [orient,Equiv.coe_fn_mk,oneRead,second,if_true,
      Bool.not_true,compareLocal_eq,Complex.ofReal_mul]
    rw [Fintype.sum_bool]
    simp only [pairP,signBit,if_true,Bool.false_eq_true,if_false,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    ring

def readBit (f : Bool) (z : Message) : Bool := ((encodeSite f).symm z).1

theorem site_weight (f : Bool) (x y : Site) (g : Bool → ℂ) :
    ∑ z, g (readBit f z) * siteEffect f z x y =
      ∑ t, g t * (oneRead f t x y : ℂ) := by
  rw [← Equiv.sum_comp (encodeSite f) (fun z => g (readBit f z) * siteEffect f z x y)]
  simp only [Path,Fintype.sum_prod_type,readBit,Equiv.symm_apply_apply,← mul_sum,site_aggregate]

theorem site_filter (f t : Bool) (x y : Site) :
    ∑ z, (if readBit f z = t then siteEffect f z x y else 0) =
      (oneRead f t x y : ℂ) := by
  simpa only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] using
    site_weight f x y (fun b => if b=t then 1 else 0)

variable {k : ℕ}
def publicLabel (xs : List (Step (2*k))) (f : Bool) (a b : Col (2*k))
    (s : Fin xs.length → Bool) : Col (2*k) :=
  fun j => decide (signBit ((if f then b else a) j) *
    codeSign xs (if f then Prod.snd else Prod.fst) s j = -1)

theorem label_iff (xs : List (Step (2*k))) (f : Bool) (a b h : Col (2*k))
    (s : Fin xs.length → Bool) :
    publicLabel xs f a b s = h ↔ ∀ j, condSign xs
      (if f then Prod.snd else Prod.fst) (if f then b else a) h s j = 1 := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  let w := signBit ((if f then b else a) j) *
    codeSign xs (if f then Prod.snd else Prod.fst) s j
  have e : |w| = 1 := by
    simpa [w,condSign,signBit] using code_abs xs (if f then Prod.snd else Prod.fst)
      (if f then b else a) (fun _ => false) s j
  change decide (w = -1) = h j ↔ _
  rw [condSign,mul_right_comm]
  change _ ↔ w * signBit (h j) = 1
  rcases eq_or_eq_neg_of_abs_eq (by simpa using e : |w| = |(1:ℝ)|) with q|q <;>
    cases h j <;> norm_num [q,signBit]


def classify (f : Bool) (z : ι → Message) : ι → Bool := fun j => readBit f (z j)

theorem filter_product [DecidableEq ι] (f : Bool) (x y : ι → Site) (s : ι → Bool) :
    (∑ z : ι → Message, if classify f z = s then
      ∏ j, siteEffect f (z j) (x j) (y j) else 0) =
    ∏ j, (oneRead f (s j) (x j) (y j) : ℂ) := by
  simp only [← site_filter,Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  split
  · next h =>
    apply prod_congr rfl
    intro j _
    rw [if_pos (show readBit f (z j) = s j from congrFun h j)]
  · next h =>
    obtain ⟨i,g⟩ := Function.ne_iff.mp h
    symm
    apply prod_eq_zero (mem_univ i)
    exact if_neg g

theorem transcript_effect (xs : List (Step (2*k))) (f : Bool)
    (a b h : Col (2*k)) (x y : Space xs) :
    (∑ z : Fin xs.length → Message,
      if publicLabel xs f a b (classify f z) = h then
        ∏ j, siteEffect f (z j) (x j) (y j) else 0) = (circuitRead xs f a b h x y : ℂ) := by
  simp only [circuitRead,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,
    ← label_iff,← filter_product]
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin xs.length → Bool)))]
  apply sum_congr rfl
  intro z _
  simp [mul_ite,apply_ite,ite_mul]
  split <;> simp_all


def pull (g : A ≃ B) (K : Op B C) : Op A C := fun a c => K (g a) c

theorem pull_gram [Fintype C] (g : A ≃ B) (K : Op B C) (a b : A) :
    gram (pull g K) a b = gram K (g a) (g b) := rfl

theorem pull_complete [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype C]
    (g : A ≃ B) {K : I → Op B C} (h : Complete K) :
    Complete (fun i => pull g (K i)) := by
  unfold Complete at *
  funext a b
  have e := congrFun (congrFun h (g a)) (g b)
  simpa only [sum_apply,pull_gram,identLoc,Equiv.apply_eq_iff_eq] using e

theorem pull_chain [Fintype C] (g : A ≃ B) (K : Op B C) (H : Op C D) :
    chain (pull g K) H = pull g (chain K H) := rfl

def readTag [DecidableEq A] (i : A) (K : Op B C) : Op (A × B) C :=
  fun a c => if a.1=i then K a.2 c else 0

theorem tag_complete [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype C]
    {K : A → I → Op B C} (h : ∀ a, Complete (K a)) :
    Complete (fun v : A × I => readTag v.1 (K v.1 v.2)) := by
  unfold Complete at *
  funext x y
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  have g := congrFun (congrFun (h a) x) y
  simp only [sum_apply] at g
  simp only [Fintype.sum_prod_type,sum_apply]
  rw [sum_eq_single a]
  · by_cases e : a=b
    · subst b
      simpa [gram,readTag,identLoc] using g
    · simp [gram,readTag,Ne.symm e,e,identLoc]
  · intro c _ hc
    simp [gram,readTag,Ne.symm hc]
  · simp

def signedOp [DecidableEq B] (g : A ≃ B) (s : B → ℝ) : Op A B :=
  fun a b => if g a=b then s b else 0

theorem signed_gram [Fintype B] [DecidableEq A] [DecidableEq B]
    (g : A ≃ B) (s : B → ℝ) (hs : ∀ b, |s b| = 1) :
    gram (signedOp g s) = identLoc := by
  funext a b
  have t : s (g a) * s (g a) = 1 := by
    rw [← sq,← sq_abs,hs,one_pow]
  by_cases e : a=b
  · subst b
    simp [signedOp,gram,apply_ite,ite_mul,identLoc,← Complex.ofReal_mul,t]
  · simp [signedOp,gram,apply_ite,ite_mul,identLoc,e,Ne.symm e]

abbrev Bank (ι : Type) := ι → Lab
abbrev Raw (ι : Type) := ι → Bits
abbrev Signals (ι : Type) := ι → Dual
def reorder (f : ι → Bool) : Raw ι ≃ Bank ι where
  toFun x i := orient (f i) (x i)
  invFun y i := (orient (f i)).symm (y i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

def joinMessages (i : Signals ι) (j : Bank ι) (d : ι → Bool) : ι → Message :=
  fun l => (i l,j l,d l)

variable {T : Type} [Fintype T] [DecidableEq T] [DecidableEq ι] {m : ℕ}

def initialLayer (f : ι → Bool) (i : Signals ι) :=
  pull (reorder f) (parallel (fun l => sendSite (f l) (i l)))
def replyLayer (f : ι → Bool) (i : Signals ι) (j : Bank ι) :=
  pull (reorder f) (parallel (fun l => replySite (f l) (i l) (j l)))
def lastLayer (f : ι → Bool) (i : Signals ι) (j : Bank ι) (d : ι → Bool) :=
  parallel (fun l => lastSite (f l) (i l) (j l) (d l))

def labCode (ι : Type) [Fintype ι] [DecidableEq ι] :=
  signedOp (Fintype.equivFin (Bank ι)) (fun _ => 1)

theorem labCode_gram (ι : Type) [Fintype ι] [DecidableEq ι] :
    gram (labCode ι) = identLoc :=
  signed_gram _ _ (fun _ => abs_one)

abbrev Tagged (T ι : Type) (m : ℕ) := T × Fin m × Raw ι
abbrev Local (ι : Type) (m : ℕ) := Fin m × Bank ι

def build (f : T → ι → Bool)
    (g : T → (ι → Message) → Fin m ≃ Fin m)
    (s : T → (ι → Message) → Fin m → ℝ) (hs : ∀ t z x, |s t z x| = 1) :
    Exchange (Tagged T ι m) (Fin m × Raw ι) (Local ι m) (Local ι m) (Local ι m)
      (T × Signals ι) (Bank ι) (ι → Bool) m
      (Fintype.card (Bank ι)) (Fintype.card (Bank ι)) where
  first := fun u => readTag u.1 (tensor (wire (Fin m)) (initialLayer (f u.1) u.2))
  reply := fun u j => tensor (wire (Fin m)) (replyLayer (f u.1) u.2 j)
  last := fun u j d => tensor (wire (Fin m)) (lastLayer (f u.1) u.2 j d)
  finishA := fun _ _ _ => tensor (wire (Fin m)) (labCode ι)
  finishB := fun u j d => tensor (signedOp (g u.1 (joinMessages u.2 j d))
    (s u.1 (joinMessages u.2 j d))) (labCode ι)
  h1 := by
    apply tag_complete (K := fun t i => tensor (wire (Fin m)) (initialLayer (f t) i))
    intro t
    apply fixed_left
    exact pull_complete (reorder (f t)) (parallel_complete (K := fun l => sendSite (f t l))
      (fun l => send_complete _))
  h2 := by
    intro u
    apply fixed_left
    exact pull_complete (reorder (f u.1)) (parallel_complete
      (K := fun l => replySite (f u.1 l) (u.2 l)) (fun l => reply_complete _ _))
  h3 := by
    intro u j
    apply fixed_left
    exact parallel_complete (K := fun l => lastSite (f u.1 l) (u.2 l) (j l))
      (fun l => last_complete _ _ _)
  hA := by
    intros
    rw [tensor_gram,wire_gram,labCode_gram]
    exact tensor_id _ _
  hB := by
    intro u j d
    rw [tensor_gram,signed_gram _ _ (hs _ _),labCode_gram]
    exact tensor_id _ _


variable (f : T → ι → Bool)
    (g : T → (ι → Message) → Fin m ≃ Fin m)
    (s : T → (ι → Message) → Fin m → ℝ) (hs : ∀ t z x, |s t z x| = 1)

abbrev LogType (T ι : Type) := (T × Signals ι) × Bank ι × (ι → Bool)
def transcriptIndex (t : T) (z : ι → Message) :=
  Fintype.equivFin (LogType T ι) ((t,fun l => (z l).1),fun l => (z l).2.1,fun l => (z l).2.2)

def leftAux (f : ι → Bool) (z : ι → Message) :=
  chain (initialLayer f (fun l => (z l).1))
    (lastLayer f (fun l => (z l).1) (fun l => (z l).2.1) (fun l => (z l).2.2))
def rightAux (f : ι → Bool) (z : ι → Message) :=
  replyLayer f (fun l => (z l).1) (fun l => (z l).2.1)

omit [Fintype T] in
theorem tag_chain (t : T) (K : Op A B) [Fintype B] (H : Op B C) :
    chain (readTag t K) H = readTag t (chain K H) := by
  funext a b
  simp [chain,readTag,ite_mul,sum_ite_irrel]

theorem sender_formula (t : T) (z : ι → Message) :
    sender (build f g s hs) (transcriptIndex t z) =
      readTag t (tensor (wire (Fin m)) (chain (leftAux (f t) z) (labCode ι))) := by
  simp only [sender,transcriptIndex,Equiv.symm_apply_apply,build,tag_chain,
    tensor_chain,start_op,leftAux]

theorem receiver_formula (t : T) (z : ι → Message) :
    receiver (build f g s hs) (transcriptIndex t z) =
      tensor (signedOp (g t z) (s t z)) (chain (rightAux (f t) z) (labCode ι)) := by
  simp only [receiver,transcriptIndex,Equiv.symm_apply_apply,build,tensor_chain,start_op]
  rfl

theorem aux_effect (z : ι → Message) (x y : ι → Site) (v : ι → Bool) :
    gram (chain (leftAux v z) (labCode ι)) (fun l => (x l).1) (fun l => (y l).1) *
    gram (chain (rightAux v z) (labCode ι)) (fun l => (x l).2) (fun l => (y l).2) =
    ∏ l, siteEffect (v l) (z l) (x l) (y l) := by
  rw [chain_gram,chain_gram,labCode_gram,back_id,back_id]
  simp only [leftAux,rightAux,initialLayer,lastLayer,replyLayer,pull_chain,
    parallel_chain,pull_gram,parallel_gram,parallel,← prod_mul_distrib]
  rfl

def cross {p : ℕ} (K : Final A m p) (a b : A) (x y : Fin m) : ℂ :=
  ∑ i, (starRingEnd ℂ) (K a (x,i)) * K b (y,i)

theorem cross_tensor (K : Op A (Fin m)) {p : ℕ} (J : Op B (Fin p))
    (a b : A) (c d : B) (x y : Fin m) :
    cross (tensor K J) (a,c) (b,d) x y =
      ((starRingEnd ℂ) (K a x) * K b y) * gram J c d := by
  simp only [cross,tensor,gram,map_mul,mul_sum]
  apply sum_congr rfl
  intros
  ring

def kernel (t : T) (z : ι → Message) (x y : ι → Site)
    (a b c d u v w l : Fin m) :=
  cross (sender (build f g s hs) (transcriptIndex t z))
    (t,a,fun j => (x j).1) (t,b,fun j => (y j).1) u v *
  cross (receiver (build f g s hs) (transcriptIndex t z))
    (c,fun j => (x j).2) (d,fun j => (y j).2) w l


omit [Fintype T] in
theorem cross_tag (t : T) {p : ℕ} (K : Final A m p) (a b : A) (u v : Fin m) :
    cross (readTag t K) (t,a) (t,b) u v = cross K a b u v := by
  simp [cross,readTag]

theorem kernel_eq (t : T) (z : ι → Message) (x y : ι → Site)
    (a b c d u v w l : Fin m) :
    kernel f g s hs t z x y a b c d u v w l =
    if a=u ∧ b=v ∧ g t z c=w ∧ g t z d=l then
      (s t z w : ℂ) * (s t z l : ℂ) * ∏ j, siteEffect (f t j) (z j) (x j) (y j)
    else 0 := by
  rw [kernel,sender_formula,receiver_formula,cross_tag,cross_tensor,cross_tensor,← aux_effect]
  by_cases a₁ : a=u <;> by_cases b₁ : b=v <;> by_cases c₁ : g t z c=w <;>
    by_cases d₁ : g t z d=l <;>
    simp [wire,identLoc,signedOp,a₁,b₁,c₁,d₁]
  ring

abbrev Tag (k : ℕ) := Bool × Col (2*k) × Col (2*k)
def symbol (k : ℕ) := Fintype.equivFin (Col k)
def label (xs : List (Step (2*k))) (t : Tag k) (z : Fin xs.length → Message) :=
  publicLabel xs t.1 t.2.1 t.2.2 (classify t.1 z)

def correction (k : ℕ) (h : Col (2*k)) :=
  ((symbol k).symm.trans (pauliP h).symm).trans (symbol k)

def phase (k : ℕ) (h : Col (2*k)) (x : Fin (Fintype.card (Col k))) :=
  pauliSign h ((symbol k).symm x)

def decoder (xs : List (Step (2*k))) :=
  build (fun (t : Tag k) (_ : Fin xs.length) => t.1)
    (fun t z => correction k (label xs t z))
    (fun t z => phase k (label xs t z))
    (fun _ _ _ => pauli_abs _ _)

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2000000
theorem decoder_run (xs : List (Step (2*k))) :
    Run (sender (decoder xs)) (receiver (decoder xs)) (wire _) (wire _) univ :=
  exchange_run (decoder xs)

def effectEntry (xs : List (Step (2*k))) (t : Tag k) (z : Fin xs.length → Message)
    (i j : Space xs) (a b c d : BellSpace k) :=
  kernel (fun (t : Tag k) (_ : Fin xs.length) => t.1)
    (fun t z => correction k (label xs t z))
    (fun t z => phase k (label xs t z))
    (fun _ _ _ => pauli_abs _ _) t z i j
    (symbol k a.1) (symbol k b.1) (symbol k a.2) (symbol k b.2)
    (symbol k c.1) (symbol k d.1) (symbol k c.2) (symbol k d.2)

theorem effect_eq (xs : List (Step (2*k))) (t : Tag k) (z : Fin xs.length → Message)
    (i j : Space xs) (a b c d : BellSpace k) :
    effectEntry xs t z i j a b c d =
      if a = (c.1,pauliP (label xs t z) c.2) ∧ b = (d.1,pauliP (label xs t z) d.2)
      then (pauliSign (label xs t z) c.2 : ℂ) * (pauliSign (label xs t z) d.2 : ℂ) *
        ∏ l, siteEffect t.1 (z l) (i l) (j l)
      else 0 := by
  rw [effectEntry,kernel_eq]
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  simp [phase,correction,Equiv.symm_apply_eq,and_assoc,and_left_comm,and_comm]


def evolved (xs : List (Step (2*k))) (t : Tag k) (i j : Space xs)
    (x y : BellSpace k) (z : Fin xs.length → Message) :=
  ∑ a, ∑ b, effectEntry xs t z i j a b y x *
    (flagged xs t.1 t.2.1 t.2.2 b a j i : ℂ)

def weighted (xs : List (Step (2*k))) (t : Tag k) (i j : Space xs)
    (x y : BellSpace k) (h : Col (2*k)) :=
  (pauliSign h x.2 : ℂ) * (pauliSign h y.2 : ℂ) *
    (flagged xs t.1 t.2.1 t.2.2 (x.1,pauliP h x.2) (y.1,pauliP h y.2) j i : ℂ)

theorem evolved_eq (xs : List (Step (2*k))) (t : Tag k) (i j : Space xs)
    (x y : BellSpace k) (z : Fin xs.length → Message) :
    evolved xs t i j x y z = weighted xs t i j x y (label xs t z) *
      ∏ l, siteEffect t.1 (z l) (i l) (j l) := by
  simp only [evolved,effect_eq,ite_and,ite_mul,zero_mul,sum_ite_irrel,
    sum_const_zero,sum_ite_eq',mem_univ,if_true,weighted]
  ring

theorem regroup (xs : List (Step (2*k))) (t : Tag k) (i j : Space xs)
    (x y : BellSpace k) :
    ∑ z, evolved xs t i j x y z =
      ∑ h, weighted xs t i j x y h * (circuitRead xs t.1 t.2.1 t.2.2 h i j : ℂ) := by
  simp only [← transcript_effect,mul_sum]
  rw [sum_comm (s := (univ : Finset (Col (2*k))))]
  apply sum_congr rfl
  intro z _
  simp [evolved_eq,label,mul_ite]

/-- Matrix evolution on the block-diagonal flagged input, tracing both
private workspaces. The public trajectory is summed at fixed input tag. -/
def runOut (xs : List (Step (2*k))) (x y : BellSpace k) :=
  ∑ f, ∑ i, ∑ a, ∑ b, ∑ j, ∑ z, evolved xs (f,a,b) i j x y z

theorem move_sum {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] (F : A → B → C → D → E → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
    ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e := by
  rw [sum_comm (s := (univ : Finset E))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := (univ : Finset E))]
  apply sum_congr rfl
  intro b _
  rw [sum_comm (s := (univ : Finset E))]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]

theorem runOut_eq (xs : List (Step (2*k))) (x y : BellSpace k) :
    runOut xs x y = (circuitOut xs x y : ℂ) := by
  simp only [runOut,regroup,circuitOut,Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl
  intro f _
  rw [move_sum]
  simp only [weighted,mul_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  ring

theorem run_exact (xs : List (Step (2*k))) (x y : BellSpace k) :
    runOut xs x y = (phi x y : ℂ) := by
  rw [runOut_eq,circuit_exact]


end Lockability.Instrument
namespace Lockability.Instrument
open Finset
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2000000
variable {A B C X Y Z I J D : Type} {n m p q M : ℕ}

def packed (e : Fin M ≃ (Fin n → Fin m)) (K : Fin n → Final A m p) :
    Final (Fin n → A) M (Fintype.card (Fin n → Fin p)) :=
  fun a b => ∏ j, K j (a j) (e b.1 j, (Fintype.equivFin (Fin n → Fin p)).symm b.2 j)

theorem packed_cross (e : Fin M ≃ (Fin n → Fin m)) (K : Fin n → Final A m p)
    (a b : Fin n → A) (u v : Fin M) :
    cross (packed e K) a b u v = ∏ j, cross (K j) (a j) (b j) (e u j) (e v j) := by
  unfold cross
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin n → Fin p))
    (fun l => (starRingEnd ℂ) (packed e K a (u,l)) * packed e K b (v,l))]
  simp only [packed,Equiv.symm_apply_apply,map_prod,← prod_mul_distrib,Fintype.prod_sum]

theorem packed_chain [Fintype B] (e : Fin M ≃ (Fin n → Fin m))
    (H : Fin n → Op A B) (K : Fin n → Final B m p) :
    chain (parallel H) (packed e K) = packed e (fun j => chain (H j) (K j)) := by
  funext a b
  simp only [chain,parallel,packed,← prod_mul_distrib,Fintype.prod_sum]

theorem packed_gram [DecidableEq A] (e : Fin M ≃ (Fin n → Fin m))
    (K : Fin n → Final A m p) (h : ∀ j, gram (K j) = identLoc) :
    gram (packed e K) = identLoc := by
  funext a b
  have f (G : Final (Fin n → A) M (Fintype.card (Fin n → Fin p))) :
      gram G a b = ∑ x, cross G a b x x := Fintype.sum_prod_type _
  rw [f]
  simp only [packed_cross]
  rw [Equiv.sum_comp e (fun x => ∏ j, cross (K j) (a j) (b j) (x j) (x j))]
  rw [← Fintype.prod_sum (fun j x => cross (K j) (a j) (b j) x x)]
  have eq (j : Fin n) : ∑ x, cross (K j) (a j) (b j) x x = identLoc (a j) (b j) := by
    rw [← h j]
    simp only [cross,gram,Fintype.sum_prod_type]
  simp only [eq]
  exact congrFun (congrFun (parallel_id (A := A) (ι := Fin n)) a) b

variable [Fintype I] [Fintype J] [Fintype D] [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq A] [DecidableEq B]
variable (P : Exchange A B X Y Z I J D m p q) (e : Fin M ≃ (Fin n → Fin m))

def batch : Exchange (Fin n → A) (Fin n → B) (Fin n → X) (Fin n → Y) (Fin n → Z)
    (Fin n → I) (Fin n → J) (Fin n → D) M (Fintype.card (Fin n → Fin p))
      (Fintype.card (Fin n → Fin q)) where
  first := fun i => parallel (fun l => P.first (i l))
  reply := fun i j => parallel (fun l => P.reply (i l) (j l))
  last := fun i j d => parallel (fun l => P.last (i l) (j l) (d l))
  finishA := fun i j d => packed e (fun l => P.finishA (i l) (j l) (d l))
  finishB := fun i j d => packed e (fun l => P.finishB (i l) (j l) (d l))
  h1 := parallel_complete (K := fun _ => P.first) (fun _ => P.h1)
  h2 := fun i => parallel_complete (K := fun l => P.reply (i l)) (fun _ => P.h2 _)
  h3 := fun i j => parallel_complete (K := fun l => P.last (i l) (j l)) (fun _ => P.h3 _ _)
  hA := fun _ _ _ => packed_gram _ _ (fun _ => P.hA _ _ _)
  hB := fun _ _ _ => packed_gram _ _ (fun _ => P.hB _ _ _)

def packLog (I J D : Type) [Fintype I] [Fintype J] [Fintype D] (n : ℕ) :
    (Fin n → Fin (Fintype.card (I × J × D))) ≃
      Fin (Fintype.card ((Fin n → I) × (Fin n → J) × (Fin n → D))) :=
  let base := Fintype.equivFin (I × J × D)
  let out := Fintype.equivFin ((Fin n → I) × (Fin n → J) × (Fin n → D))
  { toFun := fun t => out ((fun j => (base.symm (t j)).1),
      (fun j => (base.symm (t j)).2.1),fun j => (base.symm (t j)).2.2)
    invFun := fun t j => base ((out.symm t).1 j,(out.symm t).2.1 j,(out.symm t).2.2 j)
    left_inv := by intro t; funext j; simp
    right_inv := by intro t; simp }

theorem batch_sender (t : Fin n → Fin (Fintype.card (I × J × D))) :
    sender (batch P e) (packLog I J D n t) = packed e (fun l => sender P (t l)) := by
  simp only [sender,batch,packLog,Equiv.coe_fn_mk,Equiv.symm_apply_apply,parallel_chain,packed_chain]

theorem batch_receiver (t : Fin n → Fin (Fintype.card (I × J × D))) :
    receiver (batch P e) (packLog I J D n t) = packed e (fun l => receiver P (t l)) := by
  simp only [receiver,batch,packLog,Equiv.coe_fn_mk,Equiv.symm_apply_apply,packed_chain]


end Lockability.Instrument
namespace Lockability.Instrument
open Finset
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
variable {k n : ℕ}

def wordCode (k n : ℕ) : Fin (size k n) ≃ (Fin n → Fin (Fintype.card (Col k))) where
  toFun x l := symbol k (letters k n x l)
  invFun x := (letters k n).symm (fun l => (symbol k).symm (x l))
  left_inv x := by simp
  right_inv x := by funext l; simp

def repeated (xs : List (Step (2*k))) (n : ℕ) := batch (decoder xs) (wordCode k n)

theorem repeated_run (xs : List (Step (2*k))) (n : ℕ) :
    Run (sender (repeated xs n)) (receiver (repeated xs n)) (wire _) (wire _) univ :=
  exchange_run (repeated xs n)

abbrev Record (xs : List (Step (2*k))) :=
  Fin (Fintype.card (LogType (Tag k) (Fin xs.length)))

def identifyLog (xs : List (Step (2*k))) :
    (Fin xs.length → Message) × Tag k ≃ Record xs where
  toFun a := transcriptIndex a.2 a.1
  invFun t :=
    let u := (Fintype.equivFin (LogType (Tag k) (Fin xs.length))).symm t
    (joinMessages u.1.2 u.2.1 u.2.2,u.1.1)
  left_inv a := by simp [transcriptIndex,joinMessages]; rfl
  right_inv t := by simp [transcriptIndex,joinMessages]

abbrev Entry (xs : List (Step (2*k))) :=
  Bool × Space xs × Col (2*k) × Col (2*k) × Space xs × BellSpace k × BellSpace k

def actualTag {xs : List (Step (2*k))} (u : Entry xs) : Tag k :=
  (u.1,u.2.2.1,u.2.2.2.1)

def regA (t : Tag k) (x : BellSpace k) {xs : List (Step (2*k))} (i : Space xs) :
    Tagged (Tag k) (Fin xs.length) (Fintype.card (Col k)) :=
  (t,symbol k x.1,fun l => (i l).1)

def regB (x : BellSpace k) {xs : List (Step (2*k))} (i : Space xs) :=
  (symbol k x.2,fun l => (i l).2)

variable {xs : List (Step (2*k))}
def braA (u : Entry xs) := regA (actualTag u) u.2.2.2.2.2.1 u.2.1
def ketA (u : Entry xs) := regA (actualTag u) u.2.2.2.2.2.2 u.2.2.2.2.1
def braB (u : Entry xs) := regB u.2.2.2.2.2.1 u.2.1
def ketB (u : Entry xs) := regB u.2.2.2.2.2.2 u.2.2.2.2.1
def inputEntry (u : Entry xs) : ℂ :=
  flagged xs u.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.2.2 u.2.2.2.2.2.1 u.2.2.2.2.1 u.2.1

def transfer (u : Entry xs) (t : Record xs) (x y : BellSpace k) :=
  cross (sender (decoder xs) t) (braA u) (ketA u) (symbol k y.1) (symbol k x.1) *
  cross (receiver (decoder xs) t) (braB u) (ketB u) (symbol k y.2) (symbol k x.2) *
  inputEntry u

theorem sum_tags (u : Entry xs) (z : Fin xs.length → Message) (x y : BellSpace k) :
    ∑ t : Tag k, transfer u (transcriptIndex t z) x y =
    effectEntry xs (actualTag u) z u.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1 u.2.2.2.2.2.2 y x *
      inputEntry u := by
  rw [sum_eq_single (actualTag u)]
  · rfl
  · intro t _ h
    unfold transfer decoder
    rw [sender_formula]
    simp [cross,braA,ketA,regA,readTag,Ne.symm h]
  · simp

theorem sum_transfer (xs : List (Step (2*k))) (x y : BellSpace k) :
    (∑ u : Entry xs, ∑ t, transfer u t x y) = runOut xs x y := by
  have E (u : Entry xs) :
      ∑ t, transfer u t x y = ∑ z : Fin xs.length → Message,
        effectEntry xs (actualTag u) z u.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1 u.2.2.2.2.2.2 y x *
          inputEntry u := by
    rw [← Equiv.sum_comp (identifyLog xs) (fun t => transfer u t x y),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    exact sum_tags u z x y
  simp only [E,Entry,Fintype.sum_prod_type,runOut,evolved,actualTag,inputEntry]
  iterate 5
    apply sum_congr rfl
    intro _ _
  apply move_sum

def blockEntry (u : Fin n → Entry xs) (t : Fin n → Record xs)
    (x y a b : Fin (size k n)) :=
  let logIndex := packLog (Tag k × Signals (Fin xs.length)) (Bank (Fin xs.length))
    (Fin xs.length → Bool) n t
  cross (sender (repeated xs n) logIndex) (fun l => braA (u l)) (fun l => ketA (u l)) a x *
  cross (receiver (repeated xs n) logIndex) (fun l => braB (u l)) (fun l => ketB (u l)) b y *
  ∏ l, inputEntry (u l)

theorem block_factor (u : Fin n → Entry xs) (t : Fin n → Record xs)
    (x y a b : Fin (size k n)) :
    blockEntry u t x y a b =
      ∏ l, transfer (u l) (t l) (letters k n x l,letters k n y l)
        (letters k n a l,letters k n b l) := by
  simp only [blockEntry,repeated,batch_sender,batch_receiver,packed_cross,transfer,
    prod_mul_distrib]
  rfl

def instrumentOut (xs : List (Step (2*k))) (n : ℕ) (x y a b : Fin (size k n)) :=
  ∑ u : Fin n → Entry xs, ∑ t : Fin n → Record xs, blockEntry u t x y a b

theorem instrument_output (xs : List (Step (2*k))) (n : ℕ) (x y a b : Fin (size k n)) :
    instrumentOut xs n x y a b = (parallelOut xs n x y a b : ℂ) := by
  let F := fun l (u : Entry xs) t => transfer u t (letters k n x l, letters k n y l)
    (letters k n a l,letters k n b l)
  have eq (u : Fin n → Entry xs) :
      ∑ t : Fin n → Record xs, blockEntry u t x y a b =
      ∏ l, ∑ t, F l (u l) t := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl (fun t _ => block_factor u t x y a b)
  simp only [instrumentOut,eq]
  rw [← Fintype.prod_sum (fun l u => ∑ t, F l u t)]
  simp only [F,sum_transfer,run_exact,parallelOut]
  rw [← Fintype.prod_sum (fun j w => branchEntry xs (letters k n x j,letters k n y j)
      (letters k n a j,letters k n b j) w)]
  simp only [sum_branch,Complex.ofReal_prod]

def ExtendsRun (xs : List (Step (2*k))) (n : ℕ) {r p q e : ℕ}
    (W : Output r (size k n) p q e) :=
  ∀ x y a b, reducedEntry W x y a b = instrumentOut xs n x y a b

theorem run_extension_iff (xs : List (Step (2*k))) (n : ℕ) {r p q e : ℕ}
    (W : Output r (size k n) p q e) :
    ExtendsRun xs n W ↔ ExtendsDecoder xs n W := by
  simp only [ExtendsRun,ExtendsDecoder,instrument_output]

theorem run_pass {r p q e : ℕ} (W : Output r (size k n) p q e)
    (h : ExtendsRun xs n W) (bell : Bool) {ε : ℝ} (he : 0 ≤ ε) :
    Approximates bell W ε :=
  decoder_pass ((run_extension_iff xs n W).mp h) bell he


abbrev Full (xs : List (Step (2*k))) (n : ℕ) := (Fin n → Tag k) × (Fin n → Ket xs)
def dataEntry (xs : List (Step (2*k))) (t : Tag k) (x y : Ket xs) : ℂ :=
  flagged xs t.1 t.2.1 t.2.2 x.1 y.1 x.2 y.2

def fullMatrix (xs : List (Step (2*k))) (n : ℕ) (u v : Full xs n) : ℂ :=
  if u.1 = v.1 then ∏ l, dataEntry xs (u.1 l) (u.2 l) (v.2 l) else 0

structure FlagSource (xs : List (Step (2*k))) (n e : ℕ) where
  psi : Full xs n → Fin e → ℂ
  reduced : ∀ u v, ∑ z, psi u z * (starRingEnd ℂ) (psi v z) = fullMatrix xs n u v

theorem data_gram (xs : List (Step (2*k))) (t : Tag k) :
    ∃ V : Ket xs → Ket xs → ℂ, ∀ x y,
      ∑ i, V x i * (starRingEnd ℂ) (V y i) = dataEntry xs t x y := by
  obtain ⟨v,hv⟩ := slot_gram (flat (density xs (branchOf t.1)))
    (flat_pos (branches_valid xs _))
  let c := Real.sqrt (1/2:ℝ)
  have hc : (c:ℂ) * c = 1/2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  refine ⟨fun x i => (c:ℂ) * (v i t.2.1 t.2.2 x.1 x.2 : ℂ),?_⟩
  intro x y
  have h := hv (t.2.1,t.2.2,x.1,y.1,x.2,y.2)
  simp only [flat,rankOne,branchOf] at h
  simp only [dataEntry,flagged,h,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_ofNat,sum_div,map_mul,Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm,hc]
  ring

theorem flag_source_exists (xs : List (Step (2*k))) (n : ℕ) :
    ∃ e, Nonempty (FlagSource xs n e) := by
  choose V h using data_gram xs
  let W := fun (u a : Full xs n) => if u.1 = a.1 then
    ∏ l, V (u.1 l) (u.2 l) (a.2 l) else 0
  let d := Fintype.equivFin (Full xs n)
  refine ⟨_,⟨⟨fun u z => W u (d.symm z),?_⟩⟩⟩
  intro u v
  rw [Equiv.sum_comp d.symm (fun a => W u a * (starRingEnd ℂ) (W v a)),
    Fintype.sum_prod_type]
  rw [sum_eq_single u.1]
  · by_cases H : u.1 = v.1
    · simp only [W,fullMatrix,H,if_true,map_prod,← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun l i => V (v.1 l) (u.2 l) i *
        (starRingEnd ℂ) (V (v.1 l) (v.2 l) i))]
      simp only [h]
    · simp [W,fullMatrix,H,Ne.symm H]
  · intro a _ ha
    simp [W,Ne.symm ha]
  · simp

def enumerate (xs : List (Step (2*k))) (n : ℕ) :
    ((Fin n → Tag k) × (Fin n → Ket xs) × (Fin n → Ket xs)) ≃ (Fin n → Entry xs) where
  toFun w l := ((w.1 l).1,(w.2.2 l).2,(w.1 l).2.1,(w.1 l).2.2,
    (w.2.1 l).2,(w.2.2 l).1,(w.2.1 l).1)
  invFun u := ((fun l => actualTag (u l)),
    (fun l => ((u l).2.2.2.2.2.2,(u l).2.2.2.2.1)),
    fun l => ((u l).2.2.2.2.2.1,(u l).2.1))
  left_inv _ := rfl
  right_inv _ := rfl

variable {e : ℕ}
def superpose (S : FlagSource xs n e) (F : Full xs n → ℂ) (z : Fin e) :=
  ∑ u, S.psi u z * F u

theorem reduce_source (S : FlagSource xs n e) (F G : Full xs n → ℂ) :
    ∑ z, superpose S F z * (starRingEnd ℂ) (superpose S G z) =
    ∑ u : Fin n → Entry xs,
      let w := (enumerate xs n).symm u
      F (w.1,w.2.1) * (starRingEnd ℂ) (G (w.1,w.2.2)) * ∏ l, inputEntry (u l) := by
  have E : ∑ z, superpose S F z * (starRingEnd ℂ) (superpose S G z) =
      ∑ x, ∑ y, F x * (starRingEnd ℂ) (G y) * fullMatrix xs n x y := by
    simp only [superpose,map_sum,map_mul,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← S.reduced,mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [E,← Equiv.sum_comp (enumerate xs n)]
  simp only [Equiv.symm_apply_apply,Full,Fintype.sum_prod_type,fullMatrix,mul_ite,
    mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true]
  rfl


abbrev Private (xs : List (Step (2*k))) (n : ℕ) :=
  Fintype.card (Fin n → Fin (Fintype.card (Bank (Fin xs.length))))
def logEquiv (xs : List (Step (2*k))) (n : ℕ) :=
  packLog (Tag k × Signals (Fin xs.length)) (Bank (Fin xs.length))
    (Fin xs.length → Bool) n
abbrev Count (xs : List (Step (2*k))) (n : ℕ) :=
  Fintype.card ((Fin n → Tag k × Signals (Fin xs.length)) ×
    (Fin n → Bank (Fin xs.length)) × (Fin n → Fin xs.length → Bool))

def outRow (xs : List (Step (2*k))) (n : ℕ)
    (o : Outcomes (Count xs n) (size k n)) (i j : Fin (Private xs n)) (u : Full xs n) :=
  sender (repeated xs n) o.1 (fun l => regA (u.1 l) (u.2 l).1 (u.2 l).2) (o.2.1,i) *
  receiver (repeated xs n) o.1 (fun l => regB (u.2 l).1 (u.2 l).2) (o.2.2,j)

def outAmp (S : FlagSource xs n e) (o : Outcomes (Count xs n) (size k n))
    (i j : Fin (Private xs n)) := superpose S (outRow xs n o i j)

theorem private_sum (S : FlagSource xs n e) (t : Fin n → Record xs)
    (x y a b : Fin (size k n)) :
    (∑ i, ∑ j, ∑ z, outAmp S (logEquiv xs n t,x,y) i j z *
      (starRingEnd ℂ) (outAmp S (logEquiv xs n t,a,b) i j z)) =
    ∑ u, blockEntry u t x y a b := by
  simp only [outAmp,reduce_source]
  have swap {P Q V : Type} [Fintype P] [Fintype Q] [Fintype V] (D : P → Q → V → ℂ) :
      (∑ i, ∑ j, ∑ u, D i j u) = ∑ u, ∑ i, ∑ j, D i j u := by
    rw [sum_comm (s := (univ : Finset V))]
    apply sum_congr rfl
    intros
    rw [sum_comm]
  rw [swap]
  apply sum_congr rfl
  intro u _
  simp only [blockEntry,cross,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [outRow,map_mul,logEquiv,enumerate,Equiv.coe_fn_symm_mk,
    braA,ketA,braB,ketB]
  ring

theorem actual_matrix (S : FlagSource xs n e) (x y a b : Fin (size k n)) :
    (∑ t, ∑ i, ∑ j, ∑ z, outAmp S (t,x,y) i j z *
      (starRingEnd ℂ) (outAmp S (t,a,b) i j z)) =
    (parallelOut xs n x y a b : ℂ) := by
  rw [← Equiv.sum_comp (logEquiv xs n),← instrument_output]
  simp only [private_sum,instrumentOut]
  rw [sum_comm]

theorem norm_from_diag {r m p q : ℕ}
    (F : Outcomes r m → Fin p → Fin q → Fin e → ℂ) (hm : 0 < (m:ℝ))
    (h : ∀ x y, (∑ t, ∑ i, ∑ j, ∑ z,
      F (t,x,y) i j z * (starRingEnd ℂ) (F (t,x,y) i j z)) =
      if x=y then (1:ℂ)/m else 0) :
    ∑ o, ∑ i, ∑ j, ∑ z, norm2 (F o i j z) = 1 := by
  have g (x y : Fin m) :
      ∑ t, ∑ i, ∑ j, ∑ z, norm2 (F (t,x,y) i j z) =
        if x=y then (1:ℝ)/m else 0 := by
    have eq (v : ℂ) : (v * (starRingEnd ℂ) v).re = norm2 v := by simp [norm2,pow_two]
    simpa only [Complex.re_sum,eq,apply_ite,Complex.div_natCast_re,Complex.one_re,
      Complex.zero_re] using congrArg Complex.re (h x y)
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_prod_type,g]
  simp [hm.ne']

def runResult (S : FlagSource xs n e) :
    Output (Count xs n) (size k n) (Private xs n) (Private xs n) e where
  F := outAmp S
  normalized := by
    apply norm_from_diag _ (size_pos k n)
    intro x y
    rw [actual_matrix,parallel_exact]
    by_cases h : x=y <;> simp [h]

theorem run_reduced (S : FlagSource xs n e) : ExtendsRun xs n (runResult S) := by
  intro x y a b
  rw [instrument_output]
  simp only [reducedEntry,runResult,Rest,Fintype.sum_prod_type]
  exact actual_matrix S x y a b


abbrev FlagAlice (xs : List (Step (2*k))) (n : ℕ) :=
  Fin n → Tagged (Tag k) (Fin xs.length) (Fintype.card (Col k))
abbrev FlagBob (xs : List (Step (2*k))) (n : ℕ) :=
  Fin n → Fin (Fintype.card (Col k)) × Raw (Fin xs.length)

def Implements {r m p q : ℕ} (L : Fin r → Final (FlagAlice xs n) m p)
    (R : Fin r → Final (FlagBob xs n) m q) (S : FlagSource xs n e)
    (W : Output r m p q e) : Prop :=
  ∀ o i j z, W.F o i j z = ∑ u : Full xs n, S.psi u z *
    (L o.1 (fun l => regA (u.1 l) (u.2 l).1 (u.2 l).2) (o.2.1,i) *
     R o.1 (fun l => regB (u.2 l).1 (u.2 l).2) (o.2.2,j))

/-- Same binary instrument grammar and output test as SecureRate.
The input now includes Alice's classical flag. -/
def FlagRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (∃ e, Nonempty (FlagSource xs n e)) ∧
    ∃ r m p q : ℕ, 0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
      ∃ (L : Fin r → Final (FlagAlice xs n) m p) (B : Fin r → Final (FlagBob xs n) m q),
      Run L B (wire _) (wire _) univ ∧
      ∀ (e : ℕ) (S : FlagSource xs n e), ∃ W : Output r m p q e,
        Implements L B S W ∧ Approximates bell W ε

theorem flagged_exact (S : FlagSource xs n e) :
    Implements (sender (repeated xs n)) (receiver (repeated xs n)) S (runResult S) ∧
    fidelity (runResult S) = 1 ∧ Secret (runResult S) 0 :=
  ⟨fun _ _ _ _ => rfl,decoder_secure ((run_extension_iff xs n _).mp (run_reduced S))⟩

theorem flagged_achievable (xs : List (Step (2*k))) (bell : Bool) :
    FlagRate xs bell (k*Real.log 2) := by
  intro s hs ε he
  refine ⟨1,?_⟩
  intro n _
  refine ⟨flag_source_exists xs n,Count xs n,size k n,Private xs n,Private xs n,
    size_pos k n,?_,sender (repeated xs n),receiver (repeated xs n),repeated_run xs n,?_⟩
  · rw [size_rate]
    exact mul_le_mul_of_nonneg_left hs.le (by positivity)
  · intro e S
    exact ⟨runResult S,(flagged_exact S).1,run_pass _ (run_reduced S) bell he.le⟩

theorem operational_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        f*k < (k*Real.log 2 - secureCapacity xs bell) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := secure_fraction f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  obtain ⟨ys,l,d,_,a,b⟩ := H k hk
  exact ⟨ys,l,d,a,fun bell => ⟨flagged_achievable ys bell,b bell⟩⟩

theorem operational_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        C < (k*Real.log 2 - secureCapacity xs bell) / Real.log 2 := by
  obtain ⟨d,ys,h,_,a,b⟩ := secure_gap C
  exact ⟨d,ys,h,a,fun bell => ⟨flagged_achievable ys bell,b bell⟩⟩

end Lockability.Instrument

#print axioms Lockability.Instrument.wire_gram
#print axioms Lockability.Instrument.chain_gram
#print axioms Lockability.Instrument.back_id
#print axioms Lockability.Instrument.split_gram
#print axioms Lockability.Instrument.row_eq
#print axioms Lockability.Instrument.final_gram
#print axioms Lockability.Instrument.compile
#print axioms Lockability.Instrument.coeff_eq
#print axioms Lockability.Instrument.born_eq
#print axioms Lockability.Instrument.result_law
#print axioms Lockability.Instrument.eve_trace
#print axioms Lockability.Instrument.diag_pos
#print axioms Lockability.Instrument.trace_sub
#print axioms Lockability.Instrument.marginal
#print axioms Lockability.Instrument.trace_ideal
#print axioms Lockability.Instrument.secrecy
#print axioms Lockability.Instrument.real_diagonal
#print axioms Lockability.Instrument.real_score
#print axioms Lockability.Instrument.reduction
#print axioms Lockability.Instrument.capacity_le
#print axioms Lockability.Instrument.upper_nonneg
#print axioms Lockability.Instrument.capacity_bound
#print axioms Lockability.Instrument.instrument_gap
#print axioms Lockability.Instrument.liftKet_sum
#print axioms Lockability.Instrument.norm_expand
#print axioms Lockability.Instrument.rank_purifies
#print axioms Lockability.Instrument.purification_exists
#print axioms Lockability.Instrument.stack_gram
#print axioms Lockability.Instrument.kraus_split
#print axioms Lockability.Instrument.chain_keep
#print axioms Lockability.Instrument.exact_coordinate
#print axioms Lockability.Instrument.exact_amp
#print axioms Lockability.Instrument.gram_positive
#print axioms Lockability.Instrument.close_self
#print axioms Lockability.Instrument.perfect_factor
#print axioms Lockability.Instrument.perfect_secret
#print axioms Lockability.Instrument.coherence_fidelity
#print axioms Lockability.Instrument.bell_secret
#print axioms Lockability.Instrument.size_eq
#print axioms Lockability.Instrument.size_real
#print axioms Lockability.Instrument.size_pos
#print axioms Lockability.Instrument.size_rate
#print axioms Lockability.Instrument.sum_branch
#print axioms Lockability.Instrument.parallel_exact
#print axioms Lockability.Instrument.decoder_secure
#print axioms Lockability.Instrument.uniform_norm
#print axioms Lockability.Instrument.decoder_extension
#print axioms Lockability.Instrument.decoder_rate
#print axioms Lockability.Instrument.parallel_gap
#print axioms Lockability.Instrument.back_trace
#print axioms Lockability.Instrument.back_positive
#print axioms Lockability.Instrument.back_sub
#print axioms Lockability.Instrument.diag_positive
#print axioms Lockability.Instrument.diag_trace
#print axioms Lockability.Instrument.spectral_split
#print axioms Lockability.Instrument.spectral_min
#print axioms Lockability.Instrument.distance_iff
#print axioms Lockability.Instrument.positive_add
#print axioms Lockability.Instrument.trace_add
#print axioms Lockability.Instrument.close_triangle
#print axioms Lockability.Instrument.spectral_close
#print axioms Lockability.Instrument.approximate_pass
#print axioms Lockability.Instrument.secure_reduction
#print axioms Lockability.Instrument.secure_bound
#print axioms Lockability.Instrument.spectral_self
#print axioms Lockability.Instrument.decoder_pass
#print axioms Lockability.Instrument.secure_fraction
#print axioms Lockability.Instrument.secure_gap
#print axioms Lockability.Instrument.assoc_op
#print axioms Lockability.Instrument.flip_run
#print axioms Lockability.Instrument.precompose
#print axioms Lockability.Instrument.group_gram
#print axioms Lockability.Instrument.ungroup_gram
#print axioms Lockability.Instrument.recover_group
#print axioms Lockability.Instrument.announce_left
#print axioms Lockability.Instrument.announce_right
#print axioms Lockability.Instrument.start_op
#print axioms Lockability.Instrument.exchange_run
#print axioms Lockability.Instrument.tensor_gram
#print axioms Lockability.Instrument.tensor_chain
#print axioms Lockability.Instrument.tensor_id
#print axioms Lockability.Instrument.tensor_complete
#print axioms Lockability.Instrument.parallel_gram
#print axioms Lockability.Instrument.parallel_chain
#print axioms Lockability.Instrument.parallel_id
#print axioms Lockability.Instrument.parallel_complete
#print axioms Lockability.Instrument.fixed_tensor
#print axioms Lockability.Instrument.fixed_left
#print axioms Lockability.Instrument.stop_op
#print axioms Lockability.Instrument.bit_gram
#print axioms Lockability.Instrument.bit_complete
#print axioms Lockability.Instrument.prep_complete
#print axioms Lockability.Instrument.send_complete
#print axioms Lockability.Instrument.reply_complete
#print axioms Lockability.Instrument.last_complete
#print axioms Lockability.Instrument.site_chain
#print axioms Lockability.Instrument.ctrl_eq
#print axioms Lockability.Instrument.indexed_site
#print axioms Lockability.Instrument.sum_factor
#print axioms Lockability.Instrument.site_aggregate
#print axioms Lockability.Instrument.site_weight
#print axioms Lockability.Instrument.site_filter
#print axioms Lockability.Instrument.label_iff
#print axioms Lockability.Instrument.filter_product
#print axioms Lockability.Instrument.transcript_effect
#print axioms Lockability.Instrument.pull_gram
#print axioms Lockability.Instrument.pull_complete
#print axioms Lockability.Instrument.pull_chain
#print axioms Lockability.Instrument.tag_complete
#print axioms Lockability.Instrument.signed_gram
#print axioms Lockability.Instrument.labCode_gram
#print axioms Lockability.Instrument.tag_chain
#print axioms Lockability.Instrument.sender_formula
#print axioms Lockability.Instrument.receiver_formula
#print axioms Lockability.Instrument.aux_effect
#print axioms Lockability.Instrument.cross_tensor
#print axioms Lockability.Instrument.cross_tag
#print axioms Lockability.Instrument.kernel_eq
#print axioms Lockability.Instrument.decoder_run
#print axioms Lockability.Instrument.effect_eq
#print axioms Lockability.Instrument.evolved_eq
#print axioms Lockability.Instrument.regroup
#print axioms Lockability.Instrument.move_sum
#print axioms Lockability.Instrument.runOut_eq
#print axioms Lockability.Instrument.run_exact
#print axioms Lockability.Instrument.packed_cross
#print axioms Lockability.Instrument.packed_chain
#print axioms Lockability.Instrument.packed_gram
#print axioms Lockability.Instrument.batch_sender
#print axioms Lockability.Instrument.batch_receiver
#print axioms Lockability.Instrument.repeated_run
#print axioms Lockability.Instrument.sum_tags
#print axioms Lockability.Instrument.sum_transfer
#print axioms Lockability.Instrument.block_factor
#print axioms Lockability.Instrument.instrument_output
#print axioms Lockability.Instrument.run_extension_iff
#print axioms Lockability.Instrument.run_pass
#print axioms Lockability.Instrument.data_gram
#print axioms Lockability.Instrument.flag_source_exists
#print axioms Lockability.Instrument.reduce_source
#print axioms Lockability.Instrument.private_sum
#print axioms Lockability.Instrument.actual_matrix
#print axioms Lockability.Instrument.norm_from_diag
#print axioms Lockability.Instrument.run_reduced
#print axioms Lockability.Instrument.flagged_exact
#print axioms Lockability.Instrument.flagged_achievable
#print axioms Lockability.Instrument.operational_fraction
#print axioms Lockability.Instrument.operational_gap
