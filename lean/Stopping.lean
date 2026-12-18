import Optimality

/- Almost surely terminating binary instruments with public histories. -/
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

namespace Lockability.Instrument.Stopping
variable {r m p q e k n : ℕ} {xs : List (Step (2*k))} {T D : Type}

/- Histories may have different finite private dimensions. The local
fields carry their original weight, including on zero-mass histories. -/
def fidelity (W : FieldOut r m p q e) :=
  ∑ t, ∑ i, ∑ j, ∑ a, norm2 (∑ x, W (t,x,x) i j a) / m

def projected (W : FieldOut r m p q e) (s : ℝ) : FieldOut r m p q e :=
  fun o i j z => if o.2.1=o.2.2 then (∑ x, W (o.1,x,x) i j z) / ((m:ℂ)*s) else 0

theorem projected_mass (W : FieldOut r m p q e) (s : ℝ) (hm : 0 < (m:ℝ)) :
    massOut (projected W s) = fidelity W / s^2 := by
  rw [massOut,aggregate]
  have h (a : ℂ) : (m:ℝ) * norm2 (a / ((m:ℂ)*s)) = norm2 a / m / s^2 := by
    rw [norm2_sq,norm2_sq,map_div₀,map_mul,Complex.normSq_ofReal,
      Complex.normSq_natCast,div_mul_eq_div_div]
    by_cases h : s = 0
    · simp [h]
    field_simp
    ring
  have zero : norm2 0 = 0 := by simp [norm2]
  simp [atObs,projected,apply_ite norm2,zero,h]
  simp only [fidelity,sum_div]

theorem projected_overlap (W : FieldOut r m p q e) (s : ℝ) :
    overlapOut W (projected W s) = fidelity W / s := by
  rw [overlapOut,aggregate]
  have h (a : ℂ) : ((starRingEnd ℂ) a * (a / ((m:ℂ)*s))).re = norm2 a / m / s := by
    rw [← mul_div_assoc,← Complex.normSq_eq_conj_mul_self,norm2_sq,
      ← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_div,Complex.ofReal_re,
      div_mul_eq_div_div]
  simp only [atObs,projected,mul_ite,mul_zero,apply_ite Complex.re,Complex.zero_re,
    sum_ite_eq,mem_univ,if_true]
  have step (v : Fin m → ℂ) : (∑ x, ((starRingEnd ℂ) (v x) * ((∑ j, v j) / ((m:ℂ)*s))).re) = norm2 (∑ x, v x) / m / s := by
    rw [← Complex.re_sum,← sum_mul,← map_sum,h]
  simp only [step,fidelity]
  simp only [sum_div]

theorem mixed_diff (W V : FieldOut r m p q e) (a b : ℝ) (h : a^2-b^2=1)
    (o : Outcomes r m) :
    blocksOf W o - blocksOf V o = blocksOf (mixed W V a b) o -
      blocksOf (mixed W V b a) o := by
  have hc : (a:ℂ)^2-(b:ℂ)^2 = 1 := by exact_mod_cast h
  funext z w
  simp only [blocksOf,mixed,Pi.sub_apply,← sum_sub_distrib,map_add,map_mul,Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  conv_lhs => rw [← one_mul (_ - _),← hc]
  ring

theorem projected_ideal (W : FieldOut 1 m p q e) (s : ℝ) (hm : 0 < (m:ℝ)) :
    ∃ V : Loc (Fin e), positiveOp V ∧ traceR V = massOut (projected W s) ∧
      ∀ x y, blocksOf (projected W s) (0,x,y) =
        fun a b => if x=y then V a b / (m:ℂ) else 0 := by
  have hn : 0 < m := by exact_mod_cast hm
  let i : Fin m := ⟨0,hn⟩
  let V := fun a b => (m:ℂ) * blocksOf (projected W s) (0,i,i) a b
  have hp : positiveOp V := by
    let K : Op (Fin e) (Fin m × Fin p × Fin q) :=
      fun a u => (starRingEnd ℂ) (projected W s (0,i,i) u.2.1 u.2.2 a)
    have eq : V = gram K := by
      funext a b
      simp [V,K,gram,Fintype.sum_prod_type,blocksOf]
    rw [eq]
    exact gram_positive K
  have eq : blocksOf (projected W s) = idealEve (m := m) (fun _ : Fin 1 => V) := by
    funext o a b
    have en : (m:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have ht : o.1 = 0 := Subsingleton.elim _ _
    by_cases h : o.2.1=o.2.2
    · simp only [idealEve,h,if_true,V,mul_div_cancel_left₀ _ en,blocksOf,projected,ht]
    · simp [idealEve,blocksOf,projected,h]
  refine ⟨V,hp,?_,fun x y => congrFun eq (0,x,y)⟩
  rw [← blocks_trace,eq]
  simp only [trace_ideal,ideal_total _ hm,Fin.sum_univ_one]

abbrev Fields (T : Type) (m e : ℕ) (p q : T → ℕ) :=
  ∀ t, FieldOut 1 m (p t) (q t) e

variable {P Q : T → ℕ}

def blocks (W : Fields T m e P Q) : BlocksCQ T m e :=
  fun t x y => blocksOf (W t) (0,x,y)

def Pass (W : Fields T m e P Q) (bell : Bool) (δ : ℝ) : Prop :=
  if bell then ∃ w, HasSum (fun t => fidelity (W t)) w ∧ 1-δ ≤ w
  else ∃ V : T → Loc (Fin e), (∀ t, positiveOp (V t)) ∧
    HasSum (fun t => traceR (V t)) 1 ∧ nearBlocks (blocks W) (idealBlocks m V) δ

theorem mixed_series (W V : Fields T m e P Q) (a b s : ℝ)
    (hw : HasSum (fun t => massOut (W t)) 1)
    (hv : HasSum (fun t => massOut (V t)) 1)
    (ho : HasSum (fun t => overlapOut (W t) (V t)) s) :
    HasSum (fun t => massOut (mixed (W t) (V t) a b)) (a^2+b^2+2*a*b*s) := by
  simpa only [mixed_mass,mul_one] using
    ((hw.mul_left (a^2)).add (hv.mul_left (b^2))).add (ho.mul_left (2*a*b))

theorem partial_cost (W : Fields T m e P Q) {w : ℝ}
    (h : HasSum (fun t => massOut (W t)) w) (S : Finset T) :
    (∑ o, traceR (restrictBlocks (blocks W) S o)) ≤ w := by
  have H := sum_le_hasSum S (fun t _ => show 0 ≤ massOut (W t) from
    sum_nonneg (fun i _ => by unfold norm2; positivity)) h
  rw [← sum_attach S (fun t => massOut (W t))] at H
  simp only [restrictBlocks,blocks,Fintype.sum_prod_type]
  simpa only [← blocks_trace,Fintype.sum_prod_type,Fin.sum_univ_one] using H

/- A single normalization uses total Bell probability over all histories. -/
theorem convert (W : Fields T m e P Q) (hm : 0 < (m:ℝ))
    (hw : HasSum (fun t => massOut (W t)) 1)
    {δ ε : ℝ} (hd : 0 < δ) (hl : δ < 1) (he : δ ≤ ε)
    (h : Pass W true (δ^2)) : Pass W false ε := by
  simp only [Pass,if_true,Bool.false_eq_true,if_false] at h ⊢
  obtain ⟨f,hf,hb⟩ := h
  have hp : 0 < f := by nlinarith
  let s := Real.sqrt f
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have sqs : s^2 = f := Real.sq_sqrt hp.le
  let V : Fields T m e P Q := fun t => projected (W t) s
  have hv : HasSum (fun t => massOut (V t)) 1 := by
    simpa only [V,projected_mass _ _ hm,sqs,div_self hp.ne'] using hf.div_const f
  have ho : HasSum (fun t => overlapOut (W t) (V t)) s := by
    have eq : f/s = s := by rw [← sqs,sq,mul_div_cancel_right₀ _ hs.ne']
    simpa only [V,projected_overlap,eq] using hf.div_const s
  choose U hU hT hV using fun t => projected_ideal (W t) s hm
  refine ⟨U,hU,by simpa only [hT] using hv,?_⟩
  have E : idealBlocks m U = blocks V := by
    funext t x y
    exact (hV t x y).symm
  rw [E]
  obtain ⟨a,b,g,l⟩ := mix_params δ s hd hs.le (by rwa [sqs])
  intro S
  apply close_spectral
  let M := fun a b t => mixed (W t) (V t) a b
  refine ⟨restrictBlocks (blocks (M a b)) S,restrictBlocks (blocks (M b a)) S,
    fun o => blocks_positive _ _,fun o => blocks_positive _ _,?_,?_⟩
  · intro o
    exact mixed_diff (W o.1.val) (V o.1.val) a b g (0,o.2)
  · apply (add_le_add (partial_cost _ (mixed_series W V a b s hw hv ho) S)
      (partial_cost _ (mixed_series W V b a s hw hv ho) S)).trans
    linarith

theorem residual_order {R : ℝ} (h : UnboundedRate xs true R) :
    UnboundedRate xs false R := by
  intro s hs ε he
  let δ := min ε (1/2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,H⟩ := h s hs (δ^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,T,A,hm,hr,u,ht,g⟩ := H n hn
  refine ⟨m,T,A,hm,hr,u,ht,?_⟩
  intro e S
  let W : Fields T m e (fun t => (A t).p) (fun t => (A t).q) :=
    fun t => (A t).amp S
  have eq (t) : massOut (W t) = (A t).mass := by
    rw [← blocks_trace]
    simp only [Fintype.sum_prod_type,Fin.sum_univ_one]
    change (∑ x, ∑ y, traceR ((A t).block S x y)) = _
    simp only [Terminal.block_trace,Terminal.mass,prob,Terminal.eval_total]
  exact convert W hm (by simpa only [eq] using ht) hd
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (min_le_left _ _) (g e S)

variable [Fintype D]
def HasFactors (D : Type) [Fintype D] (W : FieldOut r m p q e) :=
  ∀ t z, ∃ (A : D → Fin m → Fin p → ℂ) (B : D → Fin m → Fin q → ℂ),
    ∀ x y i j, W (t,x,y) i j z = ∑ d, A d x i * B d y j

def probAt (W : FieldOut r m p q e) (t : Fin r) (z : Fin e) (x y : Fin m) :=
  ∑ i, ∑ j, norm2 (W (t,x,y) i j z)

def rightMass (W : FieldOut r m p q e) (t : Fin r) (z : Fin e) (y : Fin m) :=
  ∑ x, probAt W t z x y

theorem local_budget (W : FieldOut r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e) :
    ∃ g : Fin m → ℝ, (∀ x, 0 ≤ g x) ∧ (∑ x, g x) ≤ Fintype.card D ∧
    ∀ x, probAt W t z x x ≤ g x * rightMass W t z x := by
  obtain ⟨A,B,h⟩ := h t z
  obtain ⟨a,ha,hs,hb⟩ := leverage (fun d (u : Fin m × Fin p) => A d u.1 u.2)
  refine ⟨fun x => ∑ i, a (x,i),fun x => sum_nonneg (fun i _ => ha _),by rwa [Fintype.sum_prod_type] at hs,?_⟩
  intro x
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have H (j : Fin q) := hb (fun u => W (t,u.1,x) u.2 j z) (fun d => B d x j)
    (fun u => h u.1 x u.2 j) (x,i)
  apply (sum_le_sum (fun j _ => H j)).trans
  rw [← mul_sum]
  unfold rightMass probAt
  apply le_of_eq
  congr 1
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

def branchWeight (W : FieldOut r m p q e) (t : Fin r) (z : Fin e) :=
  ∑ y, rightMass W t z y

theorem branch_nonneg (W : FieldOut r m p q e) (t : Fin r) (z : Fin e) :
    0 ≤ branchWeight W t z := by
  unfold branchWeight rightMass probAt norm2
  repeat' apply sum_nonneg; intro _ _
  positivity

theorem root_budget (W : FieldOut r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e) :
    ∑ x, Real.sqrt (probAt W t z x x) ≤
      Real.sqrt (Fintype.card D) * Real.sqrt (branchWeight W t z) := by
  obtain ⟨g,hg,hs,hb⟩ := local_budget W h t z
  have hr (x : Fin m) : 0 ≤ rightMass W t z x := by
    unfold rightMass probAt norm2
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  refine le_trans (sum_le_sum (fun x _ => Real.sqrt_le_sqrt (hb x))) ?_
  simp only [Real.sqrt_mul (hg _)]
  exact (Real.sum_sqrt_mul_sqrt_le _ hg hr).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))

theorem bell_branch (W : FieldOut r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e) :
    (∑ i, ∑ j, norm2 (∑ x, W (t,x,x) i j z)) ≤
      Fintype.card D * branchWeight W t z := by
  let v : Fin m → EuclideanSpace ℂ (Fin p × Fin q) :=
    fun x => (WithLp.equiv 2 _).symm (fun u => W (t,x,x) u.1 u.2 z)
  have hv (x : Fin m) : ‖v x‖ = Real.sqrt (probAt W t z x x) := by
    rw [← Real.sqrt_sq (norm_nonneg (v x)),← pi_mass,Fintype.sum_prod_type]
    rfl
  have H := norm_sum_le univ v
  simp only [hv] at H
  have g := pow_le_pow_left (norm_nonneg _) (H.trans (root_budget W h t z)) 2
  rw [← pi_mass,Fintype.sum_prod_type,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (branch_nonneg W t z)] at g
  simp only [eval_sum] at g
  exact g

theorem key_branch (W : FieldOut r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ x, min (probAt W t z x x) (a/m)) ≤
      Real.sqrt (Fintype.card D / (m:ℝ)) * (Real.sqrt a * Real.sqrt (branchWeight W t z)) := by
  have g (x : Fin m) : min (probAt W t z x x) (a/m) ≤
      Real.sqrt (a/m) * Real.sqrt (probAt W t z x x) := by
    have hp : 0 ≤ probAt W t z x x := by
      unfold probAt norm2
      exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    rw [← Real.sqrt_mul (by positivity)]
    have hm := le_min hp (div_nonneg ha (Nat.cast_nonneg m))
    exact (le_of_eq (Real.sqrt_sq hm).symm).trans (Real.sqrt_le_sqrt (by
      rw [sq]
      exact mul_le_mul (min_le_right _ _) (min_le_left _ _) hm (by positivity)))
  apply (sum_le_sum (fun x _ => g x)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (root_budget W h t z) (Real.sqrt_nonneg _)).trans
  rw [Real.sqrt_div ha,Real.sqrt_div (Nat.cast_nonneg _)]
  exact le_of_eq (by ring)

theorem branch_sum (W : FieldOut 1 m p q e) :
    (∑ z, branchWeight W 0 z) = massOut W := by
  rw [← blocks_trace]
  simp only [branchWeight,rightMass,probAt,Outcomes,Fintype.sum_prod_type,Fin.sum_univ_one]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [traceR,blocksOf,Complex.re_sum,norm2,sq]

theorem mass_nonneg (W : FieldOut 1 m p q e) : 0 ≤ massOut W :=
  sum_nonneg fun _ _ => by unfold norm2; positivity

theorem bell_bound (W : Fields T m e P Q) (h : ∀ t, HasFactors D (W t))
    (hw : HasSum (fun t => massOut (W t)) 1) (hm : 0 < (m:ℝ))
    {δ : ℝ} (hp : Pass W true δ) : 1-δ ≤ Fintype.card D / (m:ℝ) := by
  simp only [Pass,if_true] at hp
  obtain ⟨f,hf,b⟩ := hp
  apply b.trans
  have g : HasSum (fun t => (Fintype.card D / (m:ℝ)) * massOut (W t))
      (Fintype.card D / (m:ℝ)) := by
    simpa using hw.mul_left (Fintype.card D / (m:ℝ))
  refine hasSum_le (fun t => ?_) hf g
  have u := sum_le_sum (s := univ) (fun z _ => bell_branch (W t) (h t) 0 z)
  rw [← mul_sum,branch_sum] at u
  simp only [fidelity,Fin.sum_univ_one,← sum_div]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm.le
  apply le_trans _ u
  apply le_of_eq
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def common (W : FieldOut 1 m p q e) (V : Loc (Fin e)) :=
  ∑ z, ∑ x, min (probAt W 0 z x x) ((V z z).re / m)

theorem common_upper (W : FieldOut 1 m p q e) (h : HasFactors D W)
    (V : Loc (Fin e)) (hv : positiveOp V) :
    2*common W V ≤ Real.sqrt (Fintype.card D / (m:ℝ)) * (traceR V + massOut W) := by
  have b := sum_le_sum (s := univ) (fun z _ => key_branch W h 0 z _ (diag_pos hv z))
  rw [← mul_sum] at b
  apply (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_left_comm,← branch_sum,traceR,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  nlinarith [sq_nonneg (Real.sqrt (V z z).re - Real.sqrt (branchWeight W 0 z)),
    Real.sq_sqrt (diag_pos hv z),Real.sq_sqrt (branch_nonneg W 0 z)]

/- On a finite subset, the two positive traces may differ. Retain their difference. -/
theorem common_lower (W : Fields T m e P Q) (V : T → Loc (Fin e))
    (hm : 0 < (m:ℝ)) {δ : ℝ} (h : nearBlocks (blocks W) (idealBlocks m V) δ)
    (S : Finset T) :
    (∑ t ∈ S, (traceR (V t) + massOut (W t) - 2*common (W t) (V t))) ≤ 2*δ := by
  obtain ⟨H,G,hH,hG,eq,b⟩ := spectral_close (h S)
  rw [← sum_add_distrib,Fintype.sum_prod_type] at b
  rw [← sum_attach S (fun t => traceR (V t) + massOut (W t) - 2*common (W t) (V t))]
  apply le_trans _ b
  apply sum_le_sum
  intro u _
  let t := u.val
  have bal := sum_congr (s₁ := (univ : Finset (Fin m × Fin m))) rfl
    (fun o _ => congrArg traceR (eq (u,o)))
  have M : (∑ o : Fin m × Fin m, traceR (blocks W t o.1 o.2)) = massOut (W t) := by
    rw [← blocks_trace]
    simp only [Outcomes,Fintype.sum_prod_type,Fin.sum_univ_one,blocks]
  have N : (∑ o : Fin m × Fin m, traceR (idealBlocks m V t o.1 o.2)) = traceR (V t) := by
    simp [Fintype.sum_prod_type,trace_block,mul_div_cancel₀ _ hm.ne']
  simp only [trace_sub,sum_sub_distrib,restrictBlocks] at bal
  rw [M,N] at bal
  have low : traceR (V t) - common (W t) (V t) ≤
      ∑ o : Fin m × Fin m, traceR (G (u,o)) := by
    unfold common traceR
    rw [← sum_sub_distrib,Fintype.sum_prod_type]
    have E (z : Fin e) : (V t z z).re = ∑ _ : Fin m, (V t z z).re / m := by
      simp [mul_div_cancel₀ _ hm.ne']
    conv_lhs =>
      arg 2; ext z
      lhs
      rw [E z]
    simp only [← sum_sub_distrib]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    apply le_trans _ (single_le_sum (f := fun y => traceR (G (u,x,y)))
      (fun y _ => sum_nonneg (fun z _ => diag_pos (hG _) z)) (mem_univ x))
    apply sum_le_sum
    intro z _
    have e1 := congrArg (fun M : Loc (Fin e) => (M z z).re) (eq (u,x,x))
    have f : (blocks W t x x z z).re = probAt (W t) 0 z x x := by
      simp [blocks,blocksOf,Complex.re_sum,probAt,norm2,sq]
    simp only [Pi.sub_apply,Complex.sub_re,restrictBlocks,idealBlocks,if_true,
      ← Complex.ofReal_natCast,Complex.div_ofReal_re] at e1
    rw [f] at e1
    rcases min_choice (probAt (W t) 0 z x x) ((V t z z).re / m) with a|a <;>
      rw [a] <;> linarith [diag_pos (hH (u,x,x)) z,diag_pos (hG (u,x,x)) z]
  rw [sum_add_distrib]
  change traceR (V t) + massOut (W t) - 2*common (W t) (V t) ≤ _
  linarith

theorem key_bound (W : Fields T m e P Q) (h : ∀ t, HasFactors D (W t))
    (hw : HasSum (fun t => massOut (W t)) 1) (hm : 0 < (m:ℝ))
    {δ : ℝ} (hp : Pass W false δ) :
    1-δ ≤ Real.sqrt (Fintype.card D / (m:ℝ)) := by
  simp only [Pass,Bool.false_eq_true,if_false] at hp
  obtain ⟨V,hV,ht,c⟩ := hp
  let a := Real.sqrt (Fintype.card D / (m:ℝ))
  by_contra! fail
  have g := (ht.add hw).mul_left (1-a)
  obtain ⟨S,hS⟩ := select_finite g (show 2*δ < (1-a)*(1+1) by dsimp [a]; linarith)
  apply (not_le.mpr hS)
  apply le_trans _ (common_lower W V hm c S)
  apply sum_le_sum
  intro t _
  dsimp [a]
  linarith [common_upper (W t) (h t) (V t) (hV t)]


/- Identical binary rules for an input carrying the extra flag. -/
structure FlagLeaf (xs : List (Step (2*k))) (n m : ℕ) where
  p : ℕ
  q : ℕ
  L : Final (FlagAlice xs n) m p
  R : Final (FlagBob xs n) m q
abbrev FlagNodes (xs : List (Step (2*k))) (n : ℕ) (T : Type) :=
  ℕ → {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
    Op (FlagAlice xs n) X → Op (FlagBob xs n) Y → Set T → Prop

inductive FlagNext (P : T → FlagLeaf xs n m) (N : FlagNodes xs n T)
    (len : T → ℕ) (d : ℕ) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
    Op (FlagAlice xs n) X → Op (FlagBob xs n) Y → Set T → Prop
  | done {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op (FlagAlice xs n) X} {H : Op (FlagBob xs n) Y} (t : T)
      (U : Final X m (P t).p) (V : Final Y m (P t).q)
      (hu : gram U = identLoc) (hv : gram V = identLoc)
      (el : (P t).L = chain K U) (er : (P t).R = chain H V) :
      FlagNext P N len d K H {t}
  | left {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      {K : Op (FlagAlice xs n) X} {H : Op (FlagBob xs n) Y} {S G : Set T}
      (J : Op X U) (F : Op X V) (h : gram J + gram F = identLoc)
      (a : N (d+1) (chain K J) H S) (b : N (d+1) (chain K F) H G)
      (sep : Disjoint S G) (long : ∀ t ∈ S ∪ G, d < len t) :
      FlagNext P N len d K H (S ∪ G)
  | right {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      {K : Op (FlagAlice xs n) X} {H : Op (FlagBob xs n) Y} {S G : Set T}
      (J : Op Y U) (F : Op Y V) (h : gram J + gram F = identLoc)
      (a : N (d+1) K (chain H J) S) (b : N (d+1) K (chain H F) G)
      (sep : Disjoint S G) (long : ∀ t ∈ S ∪ G, d < len t) :
      FlagNext P N len d K H (S ∪ G)

/-- No common finite upper bound on the lengths is required. -/
structure FlagTree (P : T → FlagLeaf xs n m) where
  N : FlagNodes xs n T
  len : T → ℕ
  start : N 0 (wire _) (wire _) Set.univ
  step : ∀ {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op (FlagAlice xs n) X} {H : Op (FlagBob xs n) Y} {S : Set T},
    N d K H S → FlagNext P N len d K H S

/- Both children have completed histories in a finite Run. Their cardinalities bound depth. -/
theorem run_nonempty {A B X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {K : Op A X} {H : Op B Y}
    {L : Fin r → Final A m p} {R : Fin r → Final B m q} {S : Finset (Fin r)}
    (h : Run L R K H S) : 0 < S.card := by
  induction h with
  | finish => simp
  | left _ _ _ _ _ d a b => rw [card_union_of_disjoint d]; omega
  | right _ _ _ _ _ d a b => rw [card_union_of_disjoint d]; omega

theorem flag_tree {L : Fin r → Final (FlagAlice xs n) m p}
    {R : Fin r → Final (FlagBob xs n) m q}
    (h : Run L R (wire _) (wire _) univ) :
    Nonempty (FlagTree (xs := xs) (n := n) (m := m) (fun t => ⟨p,q,L t,R t⟩)) := by
  let N : FlagNodes xs n (Fin r) := fun d {_ _} _ _ _ _ K H U =>
    ∃ S : Finset (Fin r), U = ↑S ∧ d + S.card ≤ r ∧ Run L R K H S
  refine ⟨N,fun _ => r,⟨univ,by simp,by simp,h⟩,?_⟩
  intro d X Y _ _ _ _ K H U a
  obtain ⟨S,rfl,hs,b⟩ := a
  cases b with
  | finish t V W hv hw el er =>
    rw [coe_singleton]
    exact .done t V W hv hw el er
  | left J F e a b sep =>
    have ha := run_nonempty a
    have hb := run_nonempty b
    rw [card_union_of_disjoint sep] at hs
    rw [coe_union]
    exact .left J F e ⟨_,rfl,by omega,a⟩ ⟨_,rfl,by omega,b⟩
      (Finset.disjoint_coe.mpr sep) (fun _ _ => by omega)
  | right J F e a b sep =>
    have ha := run_nonempty a
    have hb := run_nonempty b
    rw [card_union_of_disjoint sep] at hs
    rw [coe_union]
    exact .right J F e ⟨_,rfl,by omega,a⟩ ⟨_,rfl,by omega,b⟩
      (Finset.disjoint_coe.mpr sep) (fun _ _ => by omega)

theorem residual_tree {L : Fin r → Final (Alice xs n) m p}
    {R : Fin r → Final (Bob xs n) m q}
    (h : Run L R (wire _) (wire _) univ) :
    Nonempty (Unbounded (xs := xs) (n := n) (m := m) (fun t => ⟨p,q,L t,R t⟩)) := by
  let N : Nodes xs n (Fin r) := fun d {_ _} _ _ _ _ K H U =>
    ∃ S : Finset (Fin r), U = ↑S ∧ d + S.card ≤ r ∧ Run L R K H S
  refine ⟨N,fun _ => r,⟨univ,by simp,by simp,h⟩,?_⟩
  intro d X Y _ _ _ _ K H U a
  obtain ⟨S,rfl,hs,b⟩ := a
  cases b with
  | finish t V W hv hw el er =>
    rw [coe_singleton]
    exact .done t V W hv hw el er
  | left J F e a b sep =>
    have ha := run_nonempty a
    have hb := run_nonempty b
    rw [card_union_of_disjoint sep] at hs
    rw [coe_union]
    exact .left J F e ⟨_,rfl,by omega,a⟩ ⟨_,rfl,by omega,b⟩
      (Finset.disjoint_coe.mpr sep) (fun _ _ => by omega)
  | right J F e a b sep =>
    have ha := run_nonempty a
    have hb := run_nonempty b
    rw [card_union_of_disjoint sep] at hs
    rw [coe_union]
    exact .right J F e ⟨_,rfl,by omega,a⟩ ⟨_,rfl,by omega,b⟩
      (Finset.disjoint_coe.mpr sep) (fun _ _ => by omega)

def slice (W : Output r m p q e) (t : Fin r) : FieldOut 1 m p q e :=
  fun o => W.F (t,o.2)

theorem slice_sum (W : Output r m p q e) :
    HasSum (fun t => massOut (slice W t)) 1 := by
  have h : (∑ t, massOut (slice W t)) = 1 := by
    simpa only [massOut,atObs,Obs,Outcomes,Fintype.sum_prod_type,Fin.sum_univ_one,slice]
      using W.normalized
  exact h ▸ hasSum_fintype _

theorem slice_pass (W : Output r m p q e) {bell : Bool} {δ : ℝ}
    (h : Approximates bell W (δ/2)) : Pass (slice W) bell δ := by
  have g := approximate_pass bell W δ h
  unfold Pass
  split at g <;> rename_i b
  · rw [if_pos b]
    refine ⟨_,hasSum_fintype _,?_⟩
    simpa only [fidelity,Instrument.fidelity,slice,Fin.sum_univ_one] using g
  · rw [if_neg b]
    obtain ⟨V,hv,ht,hc⟩ := g
    refine ⟨V,hv,?_,restrict_near hc⟩
    rw [← ht]
    exact hasSum_fintype _

theorem finite_residual {bell : Bool} {R : ℝ} (h : SecureRate xs bell R) :
    UnboundedRate xs bell R := by
  intro s hs ε he
  obtain ⟨N,H⟩ := h s hs (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨r,m,hm,hr,B,g⟩ := H n hn
  let A : Fin r → Terminal xs n m := fun t => ⟨B.p,B.q,B.L t,B.R t⟩
  refine ⟨m,Fin r,A,hm,hr,residual_tree B.run,?_,fun e S => slice_pass (result B S) (g e S)⟩
  obtain ⟨e,⟨S⟩⟩ := purification_exists xs n
  have eq (t) : massOut (slice (result B S) t) = (A t).mass := by
    rw [← blocks_trace]
    simp only [Fintype.sum_prod_type,Fin.sum_univ_one]
    change (∑ x, ∑ y, traceR ((A t).block S x y)) = _
    simp only [Terminal.block_trace,Terminal.mass,prob,Terminal.eval_total]
  simpa only [eq] using slice_sum (result B S)

def generate (A : T → FlagLeaf xs n m) (S : FlagSource xs n e) :
    Fields T m e (fun t => (A t).p) (fun t => (A t).q) :=
  fun t o i j z => ∑ u : Full xs n, S.psi u z *
    ((A t).L (fun l => regA (u.1 l) (u.2 l).1 (u.2 l).2) (o.2.1,i) *
     (A t).R (fun l => regB (u.2 l).1 (u.2 l).2) (o.2.2,j))

/- One tree per block works for every finite purification of the flagged input. -/
def FlagStopRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (T : Type) (A : T → FlagLeaf xs n m),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ Nonempty (FlagTree A) ∧
      ∀ (e : ℕ) (S : FlagSource xs n e),
        HasSum (fun t => massOut (generate A S t)) 1 ∧ Pass (generate A S) bell δ

theorem finite_flag {bell : Bool} {R : ℝ} (h : FlagRate xs bell R) :
    FlagStopRate xs bell R := by
  intro s hs ε he
  obtain ⟨N,H⟩ := h s hs (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨_,r,m,p,q,hm,hr,L,B,u,g⟩ := H n hn
  let A : Fin r → FlagLeaf xs n m := fun t => ⟨p,q,L t,B t⟩
  refine ⟨m,Fin r,A,hm,hr,flag_tree u,?_⟩
  intro e S
  obtain ⟨W,hw,f⟩ := g e S
  have E : generate A S = slice W := by
    funext t o i j z
    exact (hw (t,o.2) i j z).symm
  rw [E]
  exact ⟨slice_sum W,slice_pass W f⟩

theorem stopped_order {R : ℝ} (h : FlagStopRate xs true R) : FlagStopRate xs false R := by
  intro s hs ε he
  let δ := min ε (1/2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,H⟩ := h s hs (δ^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,T,A,hm,hr,u,g⟩ := H n hn
  refine ⟨m,T,A,hm,hr,u,?_⟩
  intro e S
  obtain ⟨a,b⟩ := g e S
  exact ⟨a,convert _ hm a hd (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    (min_le_left _ _) b⟩

theorem generated_rank (A : T → FlagLeaf xs n m) (t : T) :
    HasFactors (Words k n) (generate A (seedSource xs n) t) := by
  intro u z
  let w := (Fintype.equivFin (Fin n → Seed xs)).symm z
  refine ⟨fun d x i => ∑ a : SideA xs n, factorA (xs := xs) w a *
    (A t).L (fun l => ((a l).1,symbol k (d l),(a l).2)) (x,i),
    fun d y j => ∑ b : SideB xs n, factorB (xs := xs) w d b *
    (A t).R (fun l => (symbol k (b l).1,(b l).2)) (y,j),?_⟩
  intro x y i j
  rw [generate,← Equiv.sum_comp (regroupInput xs n),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [seedSource,source_split]
  exact mul_mul_mul_comm _ _ _ _

theorem flag_key_upper {R : ℝ} (h : FlagStopRate xs false R) : R ≤ k * Real.log 2 := by
  by_contra! hR
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  obtain ⟨N,H⟩ := h s hsR (1/2) (by norm_num)
  obtain ⟨l,hl⟩ := exists_nat_gt (Real.log 4 / (s-k*Real.log 2))
  let n := max l N
  have big : Real.log 4 < n * (s-k*Real.log 2) :=
    (div_lt_iff (sub_pos.mpr hs)).mp
      (hl.trans_le (by exact_mod_cast (show l ≤ n from le_max_left _ _)))
  obtain ⟨m,T,A,hm,hR,_,P⟩ := H n (le_max_right _ _)
  obtain ⟨hw,hp⟩ := P _ (seedSource xs n)
  have G := key_bound _ (generated_rank A) hw hm hp
  have bigm := pow_le_pow_left (by norm_num) G 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ hm] at bigm
  have bound := Real.log_le_log hm
    (show (m:ℝ) ≤ 4 * Fintype.card (Words k n) by linarith)
  have card : (Fintype.card (Words k n) : ℝ) = (2^k : ℝ)^n := by
    simp [Words,Fintype.card_fun,col_card,qdim]
  rw [card,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at bound
  nlinarith

def residual (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | UnboundedRate xs bell R})

def initial (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | FlagStopRate xs bell R})

theorem flag_upper {R : ℝ} {bell : Bool} (h : FlagStopRate xs bell R) :
    R ≤ k * Real.log 2 := by
  cases bell
  · exact flag_key_upper h
  · exact flag_key_upper (stopped_order h)

theorem flag_capacity (xs : List (Step (2*k))) (bell : Bool) :
    initial xs bell = k * Real.log 2 := by
  have H : ∀ x ∈ insert (0:ℝ) {R | FlagStopRate xs bell R}, x ≤ k * Real.log 2 := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    · exact flag_upper (show FlagStopRate xs bell x from h)
  exact le_antisymm (csSup_le (Set.insert_nonempty _ _) H)
    (le_csSup ⟨_,H⟩ (Set.mem_insert_of_mem _ (finite_flag (flagged_achievable xs bell))))

/- The residual relaxation dominates both stopping rates for this same code. -/
theorem stopping_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      residual xs true ≤ residual xs false ∧
      ∀ bell, initial xs bell = k*Real.log 2 ∧
        residual xs bell ≤ generalCapacity xs bell ∧
        f*k < (initial xs bell - generalCapacity xs bell) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  have ht : θ < 1 := by linarith
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ h ht
  have ub (bell : Bool) : ∀ x ∈ insert 0 {R | GeneralRate ys bell R}, x ≤ U (qdim k) θ := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hr
    · exact upper_nonneg k θ ht
    · exact b x (general_reduction hr)
  have inc (bell : Bool) : insert 0 {R | UnboundedRate ys bell R} ⊆ insert 0 {R | GeneralRate ys bell R} :=
    Set.insert_subset_insert (fun _ h => includes_unbounded h)
  refine ⟨ys,l,d,discard ys,?_,?_⟩
  · apply csSup_le (Set.insert_nonempty _ _)
    intro x hx
    apply le_csSup (show BddAbove (insert 0 {R | UnboundedRate ys false R}) from
      ⟨_,fun r hr => ub false r (inc false hr)⟩)
    exact Set.insert_subset_insert (fun _ h => residual_order h) hx
  intro bell
  refine ⟨flag_capacity _ _,csSup_le (Set.insert_nonempty _ _)
    (fun x hx => le_csSup ⟨_,ub bell⟩ (inc bell hx)),?_⟩
  rw [flag_capacity]
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ (csSup_le (Set.insert_nonempty _ _) (ub bell))


theorem stopping_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      residual xs true ≤ residual xs false ∧
      ∀ bell, initial xs bell = k*Real.log 2 ∧
        C < (initial xs bell - residual xs bell) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := stopping_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,u,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,u,?_⟩
  intro bell
  obtain ⟨a,h,l⟩ := g bell
  refine ⟨a,lt_of_lt_of_le (lt_trans ?_ l)
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) (Real.log_nonneg (by norm_num)))⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]


/- The row, column and cell traces on the full classical block sum.
The two local classical registers contribute the two sums over a,b. -/
theorem array_traces (ys : List (Step (2*k))) (h l : Col (2*k)) :
    (∑ i, ∑ a, ∑ _ : Col (2*k), rowP ys a h i i) = dimD ys / qdim (2*k) ∧
    (∑ i, ∑ _ : Col (2*k), ∑ b, colP ys b l i i) = dimD ys / qdim (2*k) ∧
    (∑ i, ∑ a, ∑ b, mm (rowP ys a h) (colP ys b l) i i) =
      dimD ys / qdim (2*k)^2 := by
  have row := sum_congr (s₁ := (univ : Finset (Space ys))) rfl (fun i _ => shield_sum ys .row h i)
  have col := sum_congr (s₁ := (univ : Finset (Space ys))) rfl (fun i _ => shield_sum ys .column l i)
  simp only [shield,sum_const,card_univ,nsmul_eq_mul,space_card] at row col
  have eq : (64:ℝ)^ys.length * qdim (2*k) = dimD ys / qdim (2*k) := by
    rw [eq_div_iff (qpos _).ne',dimD]
    ring
  refine ⟨?_,?_,?_⟩
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact row.trans eq
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact col.trans eq
  · rw [cell_trace,eq_div_iff (pow_ne_zero 2 (qpos _).ne'),dimD]
    exact mul_comm _ _

/- Fixed block-construction parameter, natural log units. -/
theorem stopping_bounds (k : ℕ) (θ : ℝ) (h : 0 < θ) (ht : θ < 1/3) :
    ∃ ys : List (Step (2*k)), ys.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := ys) (rho ys) ∧
      (∀ a b x y i j, (∑ c, flagged ys c a b x y i j) = rho ys a b x y i j) ∧
      (∀ bell, initial ys bell = k * Real.log 2) ∧
      residual ys true ≤ residual ys false ∧
      residual ys false ≤ U (qdim k) θ := by
  have h1 : θ < 1 := by linarith
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ h h1
  have ub : ∀ x ∈ insert 0 {R | UnboundedRate ys false R}, x ≤ U (qdim k) θ := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hr
    · exact upper_nonneg k θ h1
    · exact b x (general_reduction (includes_unbounded (show UnboundedRate ys false x from hr)))
  refine ⟨ys,l,d,discard ys,flag_capacity ys,?_,csSup_le (Set.insert_nonempty _ _) ub⟩
  apply csSup_le (Set.insert_nonempty _ _)
  intro x hx
  apply le_csSup (show BddAbove (insert 0 {R | UnboundedRate ys false R}) from ⟨_,ub⟩)
  exact Set.insert_subset_insert (fun _ f => residual_order f) hx

end Lockability.Instrument.Stopping

#print axioms Lockability.Instrument.Stopping.projected_mass
#print axioms Lockability.Instrument.Stopping.projected_overlap
#print axioms Lockability.Instrument.Stopping.mixed_diff
#print axioms Lockability.Instrument.Stopping.projected_ideal
#print axioms Lockability.Instrument.Stopping.mixed_series
#print axioms Lockability.Instrument.Stopping.partial_cost
#print axioms Lockability.Instrument.Stopping.convert
#print axioms Lockability.Instrument.Stopping.residual_order
#print axioms Lockability.Instrument.Stopping.local_budget
#print axioms Lockability.Instrument.Stopping.branch_nonneg
#print axioms Lockability.Instrument.Stopping.root_budget
#print axioms Lockability.Instrument.Stopping.bell_branch
#print axioms Lockability.Instrument.Stopping.key_branch
#print axioms Lockability.Instrument.Stopping.branch_sum
#print axioms Lockability.Instrument.Stopping.mass_nonneg
#print axioms Lockability.Instrument.Stopping.bell_bound
#print axioms Lockability.Instrument.Stopping.common_upper
#print axioms Lockability.Instrument.Stopping.common_lower
#print axioms Lockability.Instrument.Stopping.key_bound
#print axioms Lockability.Instrument.Stopping.run_nonempty
#print axioms Lockability.Instrument.Stopping.flag_tree
#print axioms Lockability.Instrument.Stopping.residual_tree
#print axioms Lockability.Instrument.Stopping.slice_sum
#print axioms Lockability.Instrument.Stopping.slice_pass
#print axioms Lockability.Instrument.Stopping.finite_residual
#print axioms Lockability.Instrument.Stopping.finite_flag
#print axioms Lockability.Instrument.Stopping.stopped_order
#print axioms Lockability.Instrument.Stopping.generated_rank
#print axioms Lockability.Instrument.Stopping.flag_key_upper
#print axioms Lockability.Instrument.Stopping.flag_upper
#print axioms Lockability.Instrument.Stopping.flag_capacity
#print axioms Lockability.Instrument.Stopping.stopping_fraction
#print axioms Lockability.Instrument.Stopping.stopping_gap
#print axioms Lockability.Instrument.Stopping.array_traces
#print axioms Lockability.Instrument.Stopping.stopping_bounds
