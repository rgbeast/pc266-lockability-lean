import Closure

/- Discrete public messages of arbitrary arity, with outcome-dependent
finite coherent memory. No uniform depth or alphabet bound. -/
noncomputable section
open Finset
namespace Lockability.Instrument
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {I A X : Type} [Fintype X] [DecidableEq X]
  {k n m e : ℕ} {xs : List (Step (2*k))} {T : Type}

structure PublicStep (X I : Type) [Fintype X] [DecidableEq X] where
  space : I → Type
  fin : ∀ i, Fintype (space i)
  dec : ∀ i, DecidableEq (space i)
  map : ∀ i, Op X (space i)
  complete : ∀ a b, HasSum (fun i => @gram _ _ (fin i) (map i) a b) (identLoc a b)

attribute [instance] PublicStep.fin PublicStep.dec

theorem message_gram (K : Op A X) (J : PublicStep X I) (a b : A) :
    HasSum (fun i => gram (chain K (J.map i)) a b) (gram K a b) := by
  simp only [chain_gram]
  conv_rhs => rw [← back_id K]
  unfold back
  apply hasSum_sum
  intro x _
  apply hasSum_sum
  intro y _
  exact (J.complete x y).mul_left _

inductive MessageNext (P : T → Terminal xs n m) (N : Nodes xs n T)
    (len : T → ℕ) (d : ℕ) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
    Op (Alice xs n) X → Op (Bob xs n) Y → Set T → Prop
  | done {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} (t : T)
      (U : Final X m (P t).p) (V : Final Y m (P t).q)
      (hu : gram U = identLoc) (hv : gram V = identLoc)
      (el : (P t).L = chain K U) (er : (P t).R = chain H V) :
      MessageNext P N len d K H {t}
  | left {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Set T}
      (J : PublicStep X I) (label : T → I)
      (child : ∀ i, N (d+1) (chain K (J.map i)) H {t | t ∈ S ∧ label t = i})
      (long : ∀ t ∈ S, d < len t) : MessageNext P N len d K H S
  | right {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Set T}
      (J : PublicStep Y I) (label : T → I)
      (child : ∀ i, N (d+1) K (chain H (J.map i)) {t | t ∈ S ∧ label t = i})
      (long : ∀ t ∈ S, d < len t) : MessageNext P N len d K H S

structure MessageTree (P : T → Terminal xs n m) where
  N : Nodes xs n T
  len : T → ℕ
  start : N 0 (wire _) (wire _) Set.univ
  step : ∀ {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Set T},
    N d K H S → MessageNext P N len d K H S

theorem message_fibres (S : Finset T) (label : T → I) (w : T → ℝ)
    (v : I → ℝ) {a : ℝ} (hv : HasSum v a) (pos : ∀ i, 0 ≤ v i)
    (bound : ∀ i (B : Finset T), (∀ t ∈ B, t ∈ S ∧ label t = i) →
      ∑ t ∈ B, w t ≤ v i) : ∑ t ∈ S, w t ≤ a := by
  classical
  rw [← sum_fiberwise_of_maps_to (fun _ ht => mem_image_of_mem label ht) w]
  exact (sum_le_sum (fun i _ => bound i _ (fun _ h => mem_filter.mp h))).trans
    (sum_le_hasSum _ (fun i _ => pos i) hv)

theorem message_bound {P : T → Terminal xs n m} (U : MessageTree P)
    (M : Fin n → Slot xs → ℝ) (F : Slot xs → Slot xs)
    (hf : F = id ∨ F = bob) (hp : ∀ j, positive (M j))
    (fuel : ℕ) {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Set T}
    (node : U.N d K H S) (B : Finset T) (sub : ∀ t ∈ B, t ∈ S)
    (depth : ∀ t ∈ B, U.len t < d + fuel) :
    ∑ t ∈ B, contract (P t).total (transList F M) ≤
      contract (together (gram K) (gram H)) (transList F M) := by
  classical
  induction fuel generalizing d X Y S B with
  | zero =>
    -- A leaf may occur before its assigned length bound, so handle it directly.
    cases U.step node with
    | done t A C ha hc el er =>
      refine (sum_le_sum_of_subset_of_nonneg (show B ⊆ {t} from fun u hu => mem_singleton.mpr (sub u hu))
        (fun u _ _ => total_pos (P u) M F hf hp)).trans_eq ?_
      rw [sum_singleton,funext (P t).total_eq,el,er,chain_gram,chain_gram,ha,hc,back_id,back_id]
    | left J lab child long | right J lab child long =>
      have empty : B = ∅ := eq_empty_iff_forall_not_mem.mpr fun t ht =>
        (Nat.not_lt_of_ge (long t (sub t ht)).le) (depth t ht)
      rw [empty,sum_empty]
      exact live_pos K H M F hf hp
  | succ r ih =>
    cases U.step node with
    | done t A C ha hc el er =>
      refine (sum_le_sum_of_subset_of_nonneg (show B ⊆ {t} from fun u hu => mem_singleton.mpr (sub u hu))
        (fun u _ _ => total_pos (P u) M F hf hp)).trans_eq ?_
      rw [sum_singleton,funext (P t).total_eq,el,er,chain_gram,chain_gram,ha,hc,back_id,back_id]
    | left J lab child long =>
      refine message_fibres B lab _ (fun i =>
        contract (together (gram (chain K (J.map i))) (gram H)) (transList F M))
        ?_ (fun i => live_pos _ _ M F hf hp) ?_
      · apply hasSum_sum
        intro z _
        exact (Complex.hasSum_re ((message_gram K J _ _).mul_right _)).mul_right _
      · intro i C h
        exact ih (child i) C (fun t ht => ⟨sub t (h t ht).1,(h t ht).2⟩)
          (fun t ht => by have := depth t (h t ht).1; omega)
    | right J lab child long =>
      refine message_fibres B lab _ (fun i =>
        contract (together (gram K) (gram (chain H (J.map i)))) (transList F M))
        ?_ (fun i => live_pos _ _ M F hf hp) ?_
      · apply hasSum_sum
        intro z _
        exact (Complex.hasSum_re ((message_gram H J _ _).mul_left _)).mul_right _
      · intro i C h
        exact ih (child i) C (fun t ht => ⟨sub t (h t ht).1,(h t ht).2⟩)
          (fun t ht => by have := depth t (h t ht).1; omega)

theorem message_budget {P : T → Terminal xs n m} (U : MessageTree P) : Budget P := by
  intro B M F hf hp
  refine (message_bound U M F hf hp (B.sup U.len + 1) U.start B
    (fun _ _ => Set.mem_univ _) (fun t ht => ?_)).trans_eq ?_
  · rw [zero_add]
    exact Nat.lt_succ_of_le (le_sup ht)
  · rw [wire_gram,wire_gram]
    simp only [contract,together_identity,← prod_mul_distrib,transList]
    rw [← Fintype.prod_sum (fun j z => diagEntry z * M j (F z))]
    apply prod_congr rfl
    intro j _
    rw [diag_sum_slots]
    rcases hf with rfl|rfl <;> rfl

theorem message_test {P : T → Terminal xs n m} (U : MessageTree P)
    {bell : Bool} {δ : ℝ} (S : Purification xs n e) (hm : 0 < (m:ℝ))
    (h : TreeSuccess P S bell δ) (he : δ ≤ 1/256) :
    ∃ Q : Many xs n → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/m := by
  have b := message_budget U
  have pass : SeriesPass P bell δ := by
    cases bell
    · simp only [TreeSuccess,Bool.false_eq_true,if_false] at h
      obtain ⟨V,hv,ht,c⟩ := h
      simpa only [zero_add] using block_pass (P := P) (X := fun t => (P t).block S)
        (a := 0) (fun _ => spectral_self _ le_rfl) c hv ht (fun t => (P t).block_trace S)
    · simp only [TreeSuccess,if_true] at h
      obtain ⟨w,hw,hw'⟩ := h
      exact ⟨_,w,fun t => (P t).overlap_ok S hm,hw,hw'⟩
  obtain ⟨B,hB⟩ := budget_select b hm pass he
  obtain ⟨ppt,noise⟩ := budget_test b B hm
  exact ⟨_,ppt,hB,noise⟩

def MessageRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (T : Type) (P : T → Terminal xs n m),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ Nonempty (MessageTree P) ∧
      HasSum (fun t => (P t).mass) 1 ∧
      ∀ (e : ℕ) (S : Purification xs n e), TreeSuccess P S bell δ

theorem message_reduction {bell : Bool} {R : ℝ} (h : MessageRate xs bell R) :
    TestRate xs R := by
  intro s hs N
  obtain ⟨l,H⟩ := h s hs (1/256) (by norm_num)
  obtain ⟨u,T,P,hu,hR,⟨U⟩,_,g⟩ := H (max N l) (le_max_right _ _)
  obtain ⟨d,⟨S⟩⟩ := purification_exists xs (max N l)
  obtain ⟨Q,ppt,lo,hi⟩ := message_test U S hu (g d S) le_rfl
  exact ⟨_,le_max_left _ _,u,Q,hu,ppt,hR,lo,hi⟩

theorem message_converse {θ R : ℝ} {bell : Bool} (D : Ready xs θ)
    (ht : 0 < θ) (ht' : θ < 1) (h : MessageRate xs bell R) :
    R ≤ U (qdim k) θ := rate_tests D ht ht' (message_reduction h)

/- The binary model embeds without changing any terminal, including
the label seen by Eve and the private registers at that label. -/
def pairStep {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (J : Op X B) (G : Op X C) (h : gram J + gram G = identLoc) :
    PublicStep X Bool where
  space := fun i => match i with | false => B | true => C
  fin := by intro i; cases i <;> exact inferInstance
  dec := by intro i; cases i <;> exact inferInstance
  map := by intro i; cases i; exact J; exact G
  complete := by
    intro a b
    convert hasSum_fintype _ using 1
    rw [Fintype.sum_bool,add_comm]
    exact (congrFun (congrFun h a) b).symm

theorem pair_partition {S G : Set T} (sep : Disjoint S G) :
    ∃ f : T → Bool, {t | t ∈ S ∪ G ∧ f t = false} = S ∧
      {t | t ∈ S ∪ G ∧ f t = true} = G := by
  classical
  refine ⟨fun t => decide (t ∈ G),?_,?_⟩
  · ext t
    simp only [Set.mem_setOf_eq,Set.mem_union,decide_eq_false_iff_not]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,Set.disjoint_left.mp sep h⟩⟩
  · ext t
    simp only [Set.mem_setOf_eq,Set.mem_union,decide_eq_true_eq]
    tauto

def fromBinary {P : T → Terminal xs n m} (U : Unbounded P) : MessageTree P where
  N := U.N
  len := U.len
  start := U.start
  step := by
    intro d X Y _ _ _ _ K H S node
    cases U.step node with
    | done t V W hv hw el er => exact .done t V W hv hw el er
    | left J G h a b sep long =>
      obtain ⟨f,hf,hg⟩ := pair_partition sep
      refine .left (pairStep J G h) f ?_ long
      intro i
      cases i
      · rw [hf]; exact a
      · rw [hg]; exact b
    | right J G h a b sep long =>
      obtain ⟨f,hf,hg⟩ := pair_partition sep
      refine .right (pairStep J G h) f ?_ long
      intro i
      cases i
      · rw [hf]; exact a
      · rw [hg]; exact b

theorem message_inclusion {R : ℝ} {bell : Bool} (h : UnboundedRate xs bell R) :
    MessageRate xs bell R := by
  intro s hs δ hd
  obtain ⟨l,H⟩ := h s hs δ hd
  refine ⟨l,fun n hn => ?_⟩
  obtain ⟨u,T,P,hu,hR,⟨U⟩,hm,g⟩ := H n hn
  exact ⟨u,T,P,hu,hR,⟨fromBinary U⟩,hm,g⟩

/- An instrument is given by finite Kraus families, separately for
each public outcome. A history of discarded indices is never an input
to the next instrument. -/
structure KrausStep (X I : Type) [Fintype X] [DecidableEq X] where
  dim : I → ℕ
  rank : I → ℕ
  op : ∀ i, Fin (rank i) → Op X (Fin (dim i))
  complete : ∀ a b, HasSum (fun i => (∑ j, gram (op i j)) a b) (identLoc a b)

structure LocalFamily (A : Type) where
  sys : Type
  env : Type
  fs : Fintype sys
  fe : Fintype env
  ds : DecidableEq sys
  de : DecidableEq env
  op : env → Op A sys

attribute [instance] LocalFamily.fs LocalFamily.fe LocalFamily.ds LocalFamily.de

def fresh (A : Type) [Fintype A] [DecidableEq A] : LocalFamily A :=
  ⟨A,Unit,inferInstance,inferInstance,inferInstance,inferInstance,fun _ => wire A⟩

def advance (L : LocalFamily A) (J : KrausStep L.sys I) (i : I) : LocalFamily A :=
  ⟨Fin (J.dim i),L.env × Fin (J.rank i),inferInstance,inferInstance,inferInstance,
    inferInstance,fun z => chain (L.op z.1) (J.op i z.2)⟩

def Represents (L : LocalFamily A) (K : Op A X) :=
  ∃ e : X ≃ L.env × L.sys, ∀ a x, K a x = stack L.op a (e x)

theorem fresh_rep (A : Type) [Fintype A] [DecidableEq A] :
    Represents (fresh A) (wire A) :=
  ⟨(Equiv.punitProd A).symm,fun _ _ => rfl⟩

variable {B C D : Type}

omit [Fintype X] [DecidableEq X] in
theorem kept_gram [Fintype B] [DecidableEq B] [Fintype C]
    (e : X ≃ B × D) (J : Op D C) (x y : X) :
    gram (fun a => keep J (e a)) x y =
      if (e x).1 = (e y).1 then gram J (e x).2 (e y).2 else 0 := by
  simp only [gram,keep,Fintype.sum_prod_type]
  by_cases h : (e x).1 = (e y).1
  · simp [h,apply_ite]
  · simp [h,Ne.symm h,apply_ite,ite_mul,mul_ite]

omit [DecidableEq X] in
theorem kept_chain [Fintype B] [DecidableEq B] [Fintype D]
    (e : X ≃ B × D) (K : Op A X) (L : B → Op A D)
    (h : ∀ a x, K a x = stack L a (e x)) (J : Op D C) (a : A) (z : B × C) :
    chain K (fun x => keep J (e x)) a z = chain (L z.1) J a z.2 := by
  have c := congrFun (congrFun (chain_keep L J) a) z
  refine Eq.trans ?_ c
  unfold chain
  simp only [h]
  exact e.sum_comp (fun p => stack L a p * keep J p z)

theorem dilate_step (L : LocalFamily A) (K : Op A X) (h : Represents L K)
    (J : KrausStep L.sys I) :
    ∃ W : PublicStep X I, ∀ i, Represents (advance L J i) (chain K (W.map i)) := by
  obtain ⟨e,he⟩ := h
  let W : PublicStep X I := {
    space := fun i => L.env × Fin (J.rank i) × Fin (J.dim i)
    fin := fun _ => inferInstance
    dec := fun _ => inferInstance
    map := fun i x => keep (stack (J.op i)) (e x)
    complete := by
      intro x y
      simp only [kept_gram,stack_gram]
      by_cases b : (e x).1 = (e y).1
      · simp only [if_pos b]
        have eq : (e x).2 = (e y).2 ↔ x = y :=
          ⟨fun s => e.injective (Prod.ext b s),fun s => by rw [s]⟩
        simpa only [identLoc,eq] using J.complete (e x).2 (e y).2
      · have ne : x ≠ y := fun h => b (by rw [h])
        simp only [if_neg b,identLoc,if_neg ne]
        exact hasSum_zero }
  refine ⟨W,fun i => ⟨(Equiv.prodAssoc _ _ _).symm,?_⟩⟩
  intro a z
  exact kept_chain e K L.op he (stack (J.op i)) a z

/- A terminal channel emits a key register and discards its last
Kraus index together with the earlier private indices. -/
structure Finish (L : LocalFamily A) (m p : ℕ) where
  rank : ℕ
  op : Fin rank → Op L.sys (Fin m)
  complete : ∑ j, gram (op j) = identLoc
  index : Fin p ≃ L.env × Fin rank

def finished (L : LocalFamily A) {p : ℕ} (J : Finish L m p) : Final A m p :=
  fun a z => chain (L.op (J.index z.2).1) (J.op (J.index z.2).2) a z.1

theorem dilate_finish (L : LocalFamily A) (K : Op A X) (h : Represents L K)
    {p : ℕ} (J : Finish L m p) :
    ∃ V : Final X m p, gram V = identLoc ∧ finished L J = chain K V := by
  obtain ⟨e,he⟩ := h
  let f : Fin m × Fin p ≃ L.env × Fin J.rank × Fin m :=
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr J.index (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)
  let V : Final X m p := fun x z => keep (stack J.op) (e x) (f z)
  refine ⟨V,?_,?_⟩
  · funext x y
    have a : gram V x y = gram (fun x => keep (stack J.op) (e x)) x y :=
      f.sum_comp (fun z => (starRingEnd ℂ) (keep (stack J.op) (e x) z) *
        keep (stack J.op) (e y) z)
    rw [a,kept_gram,stack_gram,J.complete]
    have eq : x = y ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 :=
      ⟨fun h => by rw [h]; simp,fun h => e.injective (Prod.ext h.1 h.2)⟩
    simp only [identLoc,eq,ite_and]
  · funext a z
    exact (kept_chain e K L.op he (stack J.op) a (f z)).symm

abbrev KrausNodes (xs : List (Step (2*k))) (n : ℕ) (T : Type) :=
  ℕ → LocalFamily (Alice xs n) → LocalFamily (Bob xs n) → Set T → Prop

inductive KrausNext (P : T → Terminal xs n m) (N : KrausNodes xs n T)
    (len : T → ℕ) (d : ℕ) (L : LocalFamily (Alice xs n))
    (R : LocalFamily (Bob xs n)) : Set T → Prop
  | done (t : T) (U : Finish L m (P t).p) (V : Finish R m (P t).q)
      (el : (P t).L = finished L U) (er : (P t).R = finished R V) :
      KrausNext P N len d L R {t}
  | left {I : Type} {S : Set T} (J : KrausStep L.sys I) (label : T → I)
      (child : ∀ i, N (d+1) (advance L J i) R {t | t ∈ S ∧ label t = i})
      (long : ∀ t ∈ S, d < len t) : KrausNext P N len d L R S
  | right {I : Type} {S : Set T} (J : KrausStep R.sys I) (label : T → I)
      (child : ∀ i, N (d+1) L (advance R J i) {t | t ∈ S ∧ label t = i})
      (long : ∀ t ∈ S, d < len t) : KrausNext P N len d L R S

structure KrausTree (P : T → Terminal xs n m) where
  N : KrausNodes xs n T
  len : T → ℕ
  start : N 0 (fresh _) (fresh _) Set.univ
  step : ∀ {d L R S}, N d L R S → KrausNext P N len d L R S

theorem kraus_compile {P : T → Terminal xs n m} (U : KrausTree P) :
    Nonempty (MessageTree P) := by
  let N : Nodes xs n T := fun d {_ _} _ _ _ _ K H S =>
    ∃ L R, U.N d L R S ∧ Represents L K ∧ Represents R H
  refine ⟨⟨N,U.len,⟨_,_,U.start,fresh_rep _,fresh_rep _⟩,?_⟩⟩
  intro d X Y _ _ _ _ K H S node
  obtain ⟨L,R,h,hl,hr⟩ := node
  cases U.step h with
  | done t A B el er =>
    obtain ⟨V,hv,ev⟩ := dilate_finish L K hl A
    obtain ⟨W,hw,ew⟩ := dilate_finish R H hr B
    exact .done t V W hv hw (el.trans ev) (er.trans ew)
  | left J label child long =>
    obtain ⟨W,w⟩ := dilate_step L K hl J
    exact .left W label (fun i => ⟨_,_,child i,w i,hr⟩) long
  | right J label child long =>
    obtain ⟨W,w⟩ := dilate_step R H hr J
    exact .right W label (fun i => ⟨_,_,child i,hl,w i⟩) long

def KrausRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (T : Type) (P : T → Terminal xs n m),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ Nonempty (KrausTree P) ∧
      HasSum (fun t => (P t).mass) 1 ∧
      ∀ (e : ℕ) (S : Purification xs n e), TreeSuccess P S bell δ

theorem kraus_inclusion {R : ℝ} {bell : Bool} (h : KrausRate xs bell R) :
    MessageRate xs bell R := by
  intro s hs δ hd
  obtain ⟨l,H⟩ := h s hs δ hd
  refine ⟨l,fun n hn => ?_⟩
  obtain ⟨u,T,P,hu,hR,⟨U⟩,hm,g⟩ := H n hn
  exact ⟨u,T,P,hu,hR,kraus_compile U,hm,g⟩

theorem kraus_converse {θ R : ℝ} {bell : Bool} (D : Ready xs θ)
    (ht : 0 < θ) (ht' : θ < 1) (h : KrausRate xs bell R) :
    R ≤ U (qdim k) θ := message_converse D ht ht' (kraus_inclusion h)

/- Pointwise reduced density matrices. The reference type D may
include the other party, Eve and a purifying register. -/
def privateTrace [Fintype I] (ψ : I → B → D → ℂ) (x y : B) (a b : D) :=
  ∑ i, ψ i x a * (starRingEnd ℂ) (ψ i y b)

def cpAction [Fintype B] [Fintype I] (J : I → Op B C)
    (ρ : B → B → D → D → ℂ) (x y : C) (a b : D) :=
  ∑ j, ∑ u, ∑ v, J j u x * (starRingEnd ℂ) (J j v y) * ρ u v a b

def evolve [Fintype B] (K : Op B C) (ψ : B → D → ℂ) (x : C) (a : D) :=
  ∑ u, K u x * ψ u a

theorem private_trace_step [Fintype B] [Fintype I] {E : Type} [Fintype E]
    (J : I → Op B C) (ψ : E → B → D → ℂ) :
    privateTrace (fun z : E × I => evolve (J z.2) (ψ z.1)) =
      cpAction J (privateTrace ψ) := by
  funext x y a b
  simp only [privateTrace,Fintype.sum_prod_type,evolve,map_sum,map_mul,cpAction]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  ring

theorem evolve_chain [Fintype A] [Fintype B] (K : Op A B) (J : Op B C)
    (ψ : A → D → ℂ) : evolve (chain K J) ψ = evolve J (evolve K ψ) := by
  funext x a
  simp only [evolve,chain,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

def reducedFamily [Fintype A] (L : LocalFamily A) (ψ : A → D → ℂ) :=
  privateTrace (fun i => evolve (L.op i) ψ)

theorem reduced_fresh [Fintype A] [DecidableEq A] (ψ : A → D → ℂ) :
    reducedFamily (fresh A) ψ = fun x y a b => ψ x a * (starRingEnd ℂ) (ψ y b) := by
  funext x y a b
  simp [reducedFamily,fresh,privateTrace,evolve,wire,identLoc]

theorem reduced_advance [Fintype A] (L : LocalFamily A) (J : KrausStep L.sys I)
    (i : I) (ψ : A → D → ℂ) :
    reducedFamily (advance L J i) ψ = cpAction (J.op i) (reducedFamily L ψ) := by
  unfold reducedFamily
  rw [← private_trace_step]
  exact congrArg privateTrace (funext fun z : L.env × Fin (J.rank i) =>
    evolve_chain (L.op z.1) (J.op i z.2) ψ)

theorem reduced_finish [Fintype A] (L : LocalFamily A) {p : ℕ}
    (J : Finish L m p) (ψ : A → D → ℂ) :
    privateTrace (fun i : Fin p => evolve (fun a x => finished L J a (x,i)) ψ) =
      cpAction J.op (reducedFamily L ψ) := by
  unfold reducedFamily
  rw [← private_trace_step]
  funext x y a b
  unfold privateTrace
  rw [← J.index.sum_comp]
  apply sum_congr rfl
  intro i _
  have h : evolve (fun a x => finished L J a (x,i)) ψ =
      evolve (J.op (J.index i).2) (evolve (L.op (J.index i).1) ψ) :=
    evolve_chain (L.op (J.index i).1) (J.op (J.index i).2) ψ
  exact congrArg (fun f : Fin m → D → ℂ => f x a * (starRingEnd ℂ) (f y b)) h

/- A finite matrix is positive when it admits a finite Gram factor,
as in positiveOp. The input to the following construction consists
only of superoperator coefficients and positivity under extension. -/
def gramPositive (M : Loc A) : Prop :=
  ∃ d : ℕ, ∃ K : Op A (Fin d), M = gram K

abbrev CoeffMap (X B : Type) := X → X → B → B → ℂ

def ampli (C : CoeffMap X B) (ρ : Loc (D × X)) : Loc (D × B) :=
  fun x y => ∑ u, ∑ v, C u v x.2 y.2 * ρ (x.1,u) (y.1,v)

def completelyPositive (C : CoeffMap X B) : Prop :=
  ∀ (D : Type) [Fintype D] (ρ : Loc (D × X)), gramPositive ρ → gramPositive (ampli C ρ)

theorem choi_factor (C : CoeffMap X B) (h : completelyPositive C) :
    ∃ d : ℕ, ∃ J : Fin d → Op X B, ∀ u v x y,
      C u v x y = ∑ j, J j u x * (starRingEnd ℂ) (J j v y) := by
  let w : Op (X × X) (Fin 1) := fun z _ => if z.1 = z.2 then 1 else 0
  obtain ⟨d,K,hk⟩ := h X (gram w) ⟨1,w,rfl⟩
  refine ⟨d,fun j u x => (starRingEnd ℂ) (K (u,x) j),?_⟩
  intro u v x y
  have he := congrFun (congrFun hk (u,x)) (v,y)
  simpa [ampli,gram,w,apply_ite,mul_ite,ite_mul] using he

omit [DecidableEq X] in
theorem choi_action [Fintype I] (C : CoeffMap X B) (J : I → Op X B)
    (h : ∀ u v x y, C u v x y = ∑ j, J j u x * (starRingEnd ℂ) (J j v y))
    (ρ : Loc (D × X)) (a b : D) (x y : B) :
    ampli C ρ (a,x) (b,y) =
      cpAction J (fun u v r s => ρ (r,u) (s,v)) x y a b := by
  simp only [ampli,h,sum_mul,cpAction]
  rw [sum_comm (f := fun j u => ∑ v, J j u x * (starRingEnd ℂ) (J j v y) * ρ (a,u) (b,v))]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem cp_instrument (dim : I → ℕ) (C : ∀ i, CoeffMap X (Fin (dim i)))
    (hp : ∀ i, completelyPositive (C i))
    (ht : ∀ u v, HasSum (fun i => ∑ x, C i u v x x) (identLoc u v)) :
    ∃ J : KrausStep X I, ∃ e : ∀ i, Fin (dim i) ≃ Fin (J.dim i),
      ∀ i u v x y, C i u v x y =
        ∑ j, J.op i j u (e i x) * (starRingEnd ℂ) (J.op i j v (e i y)) := by
  choose d K h using fun i => choi_factor (C i) (hp i)
  have full : ∀ a b, HasSum (fun i => (∑ j, gram (K i j)) a b) (identLoc a b) := by
    intro a b
    have eq (i : I) : (∑ j, gram (K i j)) a b = ∑ x, C i b a x x := by
      simp only [sum_apply,gram,h]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    simp only [eq]
    simpa only [identLoc,eq_comm] using ht b a
  exact ⟨⟨dim,d,K,full⟩,fun _ => Equiv.refl _,h⟩

/- Protocols specified by CP coefficients. Only the selected CP map
is recorded on a path. The instrument at a node includes all outcomes. -/
structure CPBranch (X : Type) [Fintype X] (d : ℕ) where
  coeff : CoeffMap X (Fin d)
  pos : completelyPositive coeff

def branchRank (J : CPBranch X m) := (choi_factor J.coeff J.pos).choose

def branchOp (J : CPBranch X m) : Fin (branchRank J) → Op X (Fin m) :=
  (choi_factor J.coeff J.pos).choose_spec.choose

theorem branch_factor (J : CPBranch X m) (u v : X) (x y : Fin m) :
    J.coeff u v x y = ∑ j, branchOp J j u x * (starRingEnd ℂ) (branchOp J j v y) :=
  (choi_factor J.coeff J.pos).choose_spec.choose_spec u v x y

theorem branch_gram (J : CPBranch X m) (a b : X) :
    (∑ j, gram (branchOp J j)) a b = ∑ x, J.coeff b a x x := by
  simp only [sum_apply,gram,branch_factor]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

structure CPChoice (X I : Type) [Fintype X] [DecidableEq X] where
  dim : I → ℕ
  out : ∀ i, CPBranch X (dim i)
  total : ∀ u v, HasSum (fun i => ∑ x, (out i).coeff u v x x) (identLoc u v)

def compileChoice (J : CPChoice X I) : KrausStep X I where
  dim := J.dim
  rank := fun i => branchRank (J.out i)
  op := fun i => branchOp (J.out i)
  complete := by
    intro a b
    simp only [branch_gram]
    simpa only [identLoc,eq_comm] using J.total b a

inductive CPRoute (A : Type) : Type → Type 1
  | start : CPRoute A A
  | next {B : Type} [Fintype B] [DecidableEq B] {d : ℕ} (r : CPRoute A B)
      (J : CPBranch B d) : CPRoute A (Fin d)

structure RouteOps (A B : Type) where
  env : Type
  fe : Fintype env
  de : DecidableEq env
  op : env → Op A B

attribute [instance] RouteOps.fe RouteOps.de

variable [DecidableEq A]

def routeOps : {B : Type} → CPRoute A B → RouteOps A B
  | _, .start => ⟨Unit,inferInstance,inferInstance,fun _ => wire A⟩
  | _, @CPRoute.next _ _B _fb _db _d r J =>
    let W := routeOps r
    ⟨W.env × Fin (branchRank J),inferInstance,inferInstance,
      fun z => chain (W.op z.1) (branchOp J z.2)⟩

def routeCoeff : {B : Type} → CPRoute A B → CoeffMap A B
  | _, .start => fun a b x y => wire A a x * (starRingEnd ℂ) (wire A b y)
  | _, @CPRoute.next _ _B _fb _db _d r J => fun a b x y =>
    ∑ u, ∑ v, routeCoeff r a b u v * J.coeff u v x y

theorem exchange_pairs {V W Y Z : Type} [Fintype V] [Fintype W] [Fintype Y] [Fintype Z]
    (f : V → W → Y → Z → ℂ) :
    (∑ u, ∑ v, ∑ i, ∑ j, f u v i j) = ∑ i, ∑ j, ∑ u, ∑ v, f u v i j := by
  have h := sum_comm (s := (univ : Finset (V × W))) (t := (univ : Finset (Y × Z)))
    (f := fun p q => f p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using h

theorem product_expand {V W : Type} [Fintype V] [Fintype W] (f : V → ℂ) (g : W → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [sum_mul]
  simp only [mul_sum]

theorem route_factor {B : Type} (r : CPRoute A B) (a b : A) (x y : B) :
    routeCoeff r a b x y =
      ∑ i, (routeOps r).op i a x * (starRingEnd ℂ) ((routeOps r).op i b y) := by
  induction r with
  | start => simp [routeCoeff,routeOps]
  | next r J ih =>
    simp only [routeCoeff,routeOps,ih,branch_factor,Fintype.sum_prod_type,
      chain,map_sum,map_mul]
    simp only [product_expand]
    rw [exchange_pairs]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring

structure CPState (A : Type) where
  sys : Type
  fs : Fintype sys
  ds : DecidableEq sys
  route : CPRoute A sys

attribute [instance] CPState.fs CPState.ds

def cpStart (A : Type) [Fintype A] [DecidableEq A] : CPState A :=
  ⟨A,inferInstance,inferInstance,.start⟩

def cpAdvance (L : CPState A) (J : CPChoice L.sys I) (i : I) : CPState A :=
  ⟨Fin (J.dim i),inferInstance,inferInstance,.next L.route (J.out i)⟩

def cpLocal (L : CPState A) : LocalFamily A :=
  ⟨L.sys,(routeOps L.route).env,L.fs,inferInstance,L.ds,inferInstance,(routeOps L.route).op⟩

theorem cp_advance (L : CPState A) (J : CPChoice L.sys I) (i : I) :
    cpLocal (cpAdvance L J i) = advance (cpLocal L) (compileChoice J) i := by
  simp only [cpLocal,cpAdvance,routeOps,advance,compileChoice]

structure CPEnd (L : CPState A) (m : ℕ) where
  out : CPBranch L.sys m
  tp : ∀ a b, ∑ x, out.coeff a b x x = identLoc a b

def endSize {L : CPState A} (J : CPEnd L m) :=
  Fintype.card ((cpLocal L).env × Fin (branchRank J.out))

def cpFinish {L : CPState A} (J : CPEnd L m) : Finish (cpLocal L) m (endSize J) where
  rank := branchRank J.out
  op := branchOp J.out
  complete := by
    funext a b
    rw [branch_gram,J.tp]
    simp [identLoc,eq_comm]
  index := (Fintype.equivFin _).symm

structure CPLeaf (A : Type) (m : ℕ) where
  path : CPState A
  last : CPEnd path m

def cpFinal (F : CPLeaf A m) := finished (cpLocal F.path) (cpFinish F.last)

def finalCoeff (F : CPLeaf A m) : CoeffMap A (Fin m) :=
  routeCoeff (.next F.path.route F.last.out)

theorem final_factor (F : CPLeaf A m) (a b : A) (x y : Fin m) :
    finalCoeff F a b x y =
      ∑ i, cpFinal F a (x,i) * (starRingEnd ℂ) (cpFinal F b (y,i)) := by
  rw [finalCoeff,route_factor]
  simp only [routeOps]
  symm
  exact (cpFinish F.last).index.sum_comp (fun z =>
    chain ((cpLocal F.path).op z.1) ((cpFinish F.last).op z.2) a x *
    (starRingEnd ℂ) (chain ((cpLocal F.path).op z.1) ((cpFinish F.last).op z.2) b y))

abbrev CPOutput (xs : List (Step (2*k))) (n m : ℕ) :=
  CPLeaf (Alice xs n) m × CPLeaf (Bob xs n) m

def asTerminal (P : CPOutput xs n m) : Terminal xs n m :=
  ⟨_,_,cpFinal P.1,cpFinal P.2⟩

abbrev CPNodes (A B T : Type) :=
  ℕ → CPState A → CPState B → Set T → Prop

inductive CPNext (P : T → CPLeaf A m × CPLeaf B m) (N : CPNodes A B T)
    (len : T → ℕ) (d : ℕ) (L : CPState A)
    (R : CPState B) : Set T → Prop
  | done (t : T) (U : CPEnd L m) (V : CPEnd R m)
      (leaf : P t = (⟨L,U⟩,⟨R,V⟩)) : CPNext P N len d L R {t}
  | left {I : Type} {S : Set T} (J : CPChoice L.sys I) (label : T → I)
      (child : ∀ i, N (d+1) (cpAdvance L J i) R {t | t ∈ S ∧ label t = i})
      (long : ∀ t ∈ S, d < len t) : CPNext P N len d L R S
  | right {I : Type} {S : Set T} (J : CPChoice R.sys I) (label : T → I)
      (child : ∀ i, N (d+1) L (cpAdvance R J i) {t | t ∈ S ∧ label t = i})
      (long : ∀ t ∈ S, d < len t) : CPNext P N len d L R S

structure CPTree [Fintype A] [Fintype B] [DecidableEq B] (P : T → CPLeaf A m × CPLeaf B m) where
  N : CPNodes A B T
  len : T → ℕ
  start : N 0 (cpStart _) (cpStart _) Set.univ
  step : ∀ {d L R S}, N d L R S → CPNext P N len d L R S

theorem cp_compile {P : T → CPOutput xs n m} (U : CPTree P) :
    Nonempty (KrausTree (fun t => asTerminal (P t))) := by
  let N : KrausNodes xs n T := fun d K H S =>
    ∃ L R, U.N d L R S ∧ K = cpLocal L ∧ H = cpLocal R
  refine ⟨⟨N,U.len,⟨_,_,U.start,?_,?_⟩,?_⟩⟩
  · simp only [cpLocal,cpStart,routeOps,fresh]
  · simp only [cpLocal,cpStart,routeOps,fresh]
  intro d K H S node
  obtain ⟨L,R,h,rfl,rfl⟩ := node
  cases U.step h with
  | done t A B leaf =>
    have go : ∀ Z : CPOutput xs n m, Z = (⟨L,A⟩,⟨R,B⟩) →
        ∃ (F : Finish (cpLocal L) m (asTerminal Z).p)
          (G : Finish (cpLocal R) m (asTerminal Z).q),
          (asTerminal Z).L = finished (cpLocal L) F ∧
          (asTerminal Z).R = finished (cpLocal R) G := by
      rintro _ rfl
      exact ⟨cpFinish A,cpFinish B,rfl,rfl⟩
    obtain ⟨F,G,hf,hg⟩ := go (P t) leaf
    exact .done t F G hf hg
  | left J label child long =>
    exact .left (compileChoice J) label
      (fun i => ⟨_,_,child i,(cp_advance L J i).symm,rfl⟩) long
  | right J label child long =>
    exact .right (compileChoice J) label
      (fun i => ⟨_,_,child i,rfl,(cp_advance R J i).symm⟩) long

/- The success criterion below uses the density matrix computed from
the public paths alone. There are no chosen Kraus operators in it. -/
def cpDensity (P : CPOutput xs n m) (S : Purification xs n e)
    (x y z w : Fin m) (a b : Fin e) : ℂ :=
  ∑ u : Input xs n, ∑ v : Input xs n,
    (finalCoeff P.1 u.1 v.1 x z * finalCoeff P.2 u.2 v.2 y w) *
      (S.psi u a * (starRingEnd ℂ) (S.psi v b))

theorem cp_density (P : CPOutput xs n m) (S : Purification xs n e)
    (x y z w : Fin m) (a b : Fin e) :
    cpDensity P S x y z w a b =
      ∑ i, ∑ j, (asTerminal P).amp S (0,x,y) i j a *
        (starRingEnd ℂ) ((asTerminal P).amp S (0,z,w) i j b) := by
  simp only [cpDensity,final_factor,Terminal.amp,Terminal.coeff,map_sum,map_mul,
    asTerminal,product_expand]
  simp only [sum_mul]
  rw [exchange_pairs]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

def cpMass (P : CPOutput xs n m) (S : Purification xs n e) :=
  ∑ x, ∑ y, traceR (cpDensity P S x y x y)

theorem cp_block (P : CPOutput xs n m) (S : Purification xs n e) (x y : Fin m) :
    cpDensity P S x y x y = (asTerminal P).block S x y :=
  funext fun a => funext fun b => cp_density P S x y x y a b

theorem cp_mass (P : CPOutput xs n m) (S : Purification xs n e) :
    cpMass P S = (asTerminal P).mass := by
  simp only [cpMass,cp_block,Terminal.block_trace,Terminal.mass,prob,Terminal.eval_total]

def cpBell (P : CPOutput xs n m) (S : Purification xs n e) :=
  (∑ a, ∑ x, ∑ y, (cpDensity P S x x y y a a).re) / m

theorem cp_overlap (P : CPOutput xs n m) (S : Purification xs n e) :
    cpBell P S = (asTerminal P).overlap S := by
  let W := asTerminal P
  have h (a : Fin e) :
      (∑ x, ∑ y, (cpDensity P S x x y y a a).re) =
      ∑ i, ∑ j, norm2 (∑ x, W.amp S (0,x,x) i j a) := by
    simp only [cp_density,← Complex.re_sum]
    rw [exchange_pairs,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro j _
    have sq (z : ℂ) : (z * (starRingEnd ℂ) z).re = norm2 z := by
      simp [norm2,pow_two]
    rw [← sq,map_sum,product_expand]
  simp only [cpBell,h,Terminal.overlap,Fin.sum_univ_one, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def CPSuccess (P : T → CPOutput xs n m) (S : Purification xs n e)
    (bell : Bool) (δ : ℝ) : Prop :=
  if bell then ∃ w, HasSum (fun t => cpBell (P t) S) w ∧ 1-δ ≤ w
  else ∃ V : T → Loc (Fin e), (∀ t, positiveOp (V t)) ∧
    HasSum (fun t => traceR (V t)) 1 ∧
    nearBlocks (fun t x y => cpDensity (P t) S x y x y) (idealBlocks m V) δ

theorem cp_success (P : T → CPOutput xs n m) (S : Purification xs n e)
    (bell : Bool) (δ : ℝ) :
    CPSuccess P S bell δ ↔ TreeSuccess (fun t => asTerminal (P t)) S bell δ := by
  simp only [CPSuccess,TreeSuccess,cp_overlap,cp_block]

def CPRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (T : Type) (P : T → CPOutput xs n m),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ Nonempty (CPTree P) ∧
      ∀ (e : ℕ) (S : Purification xs n e),
        HasSum (fun t => cpMass (P t) S) 1 ∧ CPSuccess P S bell δ

theorem cp_inclusion {R : ℝ} {bell : Bool} (h : CPRate xs bell R) :
    KrausRate xs bell R := by
  intro s hs δ hd
  obtain ⟨l,H⟩ := h s hs δ hd
  refine ⟨l,fun n hn => ?_⟩
  obtain ⟨u,T,P,hu,hR,⟨U⟩,g⟩ := H n hn
  obtain ⟨d,⟨S⟩⟩ := purification_exists xs n
  refine ⟨u,T,fun t => asTerminal (P t),hu,hR,cp_compile U,?_,?_⟩
  · simpa only [cp_mass] using (g d S).1
  · exact fun e Z => (cp_success P Z bell δ).mp (g e Z).2

theorem cp_converse {θ R : ℝ} {bell : Bool} (D : Ready xs θ)
    (ht : 0 < θ) (ht' : θ < 1) (h : CPRate xs bell R) :
    R ≤ U (qdim k) θ := kraus_converse D ht ht' (cp_inclusion h)
def cpCapacity (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | CPRate xs bell R})

theorem cp_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ bell, cpCapacity xs bell ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ ht ht'
  refine ⟨ys,l,d,?_⟩
  intro bell
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  intro R hR
  rcases Set.mem_insert_iff.mp hR with rfl | hr
  · exact upper_nonneg k θ ht'
  · exact b R (message_reduction (kraus_inclusion (cp_inclusion hr)))

theorem cp_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        f*k < (k*Real.log 2 - cpCapacity xs bell) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  obtain ⟨ys,l,d,b⟩ := cp_bound k θ h (by linarith)
  refine ⟨ys,l,d,discard ys,?_⟩
  intro bell
  refine ⟨flagged_achievable ys bell,?_⟩
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ (b bell)

theorem cp_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        C < (k*Real.log 2 - cpCapacity xs bell) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := cp_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,?_⟩
  intro bell
  refine ⟨(g bell).1,lt_trans ?_ (g bell).2⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]



open Stopping

theorem cp_order {R : ℝ} (h : CPRate xs true R) : CPRate xs false R := by
  intro s hs ε he
  let δ := min ε (1/2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,H⟩ := h s hs (δ^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,T,P,hm,hr,u,g⟩ := H n hn
  refine ⟨m,T,P,hm,hr,u,?_⟩
  intro e S
  obtain ⟨hw,hb⟩ := g e S
  refine ⟨hw,(cp_success P S false ε).mpr ?_⟩
  let A := fun t => asTerminal (P t)
  let W : Fields T m e (fun t => (A t).p) (fun t => (A t).q) :=
    fun t => (A t).amp S
  have eq (t) : massOut (W t) = cpMass (P t) S := by
    rw [← blocks_trace,cpMass]
    simp only [Fintype.sum_prod_type,Fin.sum_univ_one,cp_block]
    rfl
  exact Stopping.convert W hm (by simpa only [eq] using hw) hd
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (min_le_left _ _)
    ((cp_success P S true _).mp hb)

/- Matrix-unit coefficients associated to a channel with finite
private output. This direction takes no Choi factor as input. -/
variable {p q r : ℕ}
def channelCoeff (K : Final X m p) : CoeffMap X (Fin m) :=
  fun u v x y => ∑ i, K u (x,i) * (starRingEnd ℂ) (K v (y,i))

omit [DecidableEq X] in
theorem channel_positive (K : Final X m p) : completelyPositive (channelCoeff K) := by
  intro D _ ρ h
  obtain ⟨d,V,rfl⟩ := h
  let ψ := fun j u a => (starRingEnd ℂ) (V (a,u) j)
  let J := fun i u x => K u (x,i)
  let W := fun z : Fin d × Fin p => evolve (J z.2) (ψ z.1)
  let f := Fintype.equivFin (Fin d × Fin p)
  refine ⟨_,fun z j => (starRingEnd ℂ) (W (f.symm j) z.2 z.1),?_⟩
  funext a b
  rw [choi_action (channelCoeff K) J (fun _ _ _ _ => rfl) (gram V) a.1 b.1 a.2 b.2]
  have eq : (fun u v r s => gram V (r,u) (s,v)) = privateTrace ψ := by
    funext u v r s
    simp [privateTrace,ψ,gram]
  rw [eq,← private_trace_step]
  unfold gram
  simp only [starRingEnd_self_apply]
  exact (f.symm.sum_comp (fun z => W z a.2 a.1 * (starRingEnd ℂ) (W z b.2 b.1))).symm

omit [Fintype X] [DecidableEq X] in
theorem channel_trace (K : Final X m p) (u v : X) :
    (∑ x, channelCoeff K u v x x) = gram K v u := by
  simp only [channelCoeff,gram,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

variable {Y Z J : Type} [Fintype Y] [Fintype Z]

def codedOp (L : CPState A) (f : L.sys ≃ X) (K : Op X Y) :
    Final L.sys (Fintype.card Y) 1 :=
  fun a z => K (f a) ((Fintype.equivFin Y).symm z.1)

def codedChoice (L : CPState A) (f : L.sys ≃ X) [Fintype I]
    (K : I → Op X Y) (hk : ∑ i, gram (K i) = identLoc) : CPChoice L.sys I where
  dim := fun _ => Fintype.card Y
  out := fun i => ⟨_,channel_positive (codedOp L f (K i))⟩
  total := by
    intro a b
    have eq (i : I) : gram (codedOp L f (K i)) b a = gram (K i) (f b) (f a) := by
      simp only [codedOp,gram,Fintype.sum_prod_type,Fin.sum_univ_one]
      exact (Fintype.equivFin Y).symm.sum_comp
        (fun y => (starRingEnd ℂ) (K i (f b) y) * K i (f a) y)
    convert hasSum_fintype (fun i => ∑ x, channelCoeff (codedOp L f (K i)) a b x x) using 1
    simp only [channel_trace,eq,← sum_apply,hk,identLoc,Equiv.apply_eq_iff_eq,eq_comm]

def follows (L : CPState A) (f : L.sys ≃ X) (K : Op A X) :=
  ∀ a b u v, routeCoeff L.route a b u v =
    K a (f u) * (starRingEnd ℂ) (K b (f v))

omit [DecidableEq X] in
theorem follows_chain (L : CPState A) (f : L.sys ≃ X) (K : Op A X) (h : follows L f K)
    (V : Final X m p) (a b : A) (x y : Fin m) :
    (∑ u, ∑ v, routeCoeff L.route a b u v *
      channelCoeff (fun i => V (f i)) u v x y) =
    channelCoeff (chain K V) a b x y := by
  simp only [h a b,channelCoeff,chain,map_sum,map_mul,product_expand]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply Fintype.sum_equiv f
  intro u
  conv_rhs => rw [sum_comm]
  apply Fintype.sum_equiv f
  intro v
  apply sum_congr rfl
  intro j _
  ring

theorem follows_step (L : CPState A) (f : L.sys ≃ X) (K : Op A X) (h : follows L f K)
    [Fintype I] (V : I → Op X Y) (hv : ∑ i, gram (V i) = identLoc) (i : I) :
    follows (cpAdvance L (codedChoice L f V hv) i) (Fintype.equivFin Y).symm
      (chain K (V i)) := by
  intro a b x y
  let G : Final X (Fintype.card Y) 1 := fun u z => V i u ((Fintype.equivFin Y).symm z.1)
  have e := follows_chain L f K h G a b x y
  refine e.trans ?_
  rw [channelCoeff,Fin.sum_univ_one]
  rfl

def codedEnd (L : CPState A) (f : L.sys ≃ X)
    (V : Final X m p) (hv : gram V = identLoc) : CPEnd L m where
  out := ⟨_,channel_positive (fun u => V (f u))⟩
  tp := by
    intro a b
    rw [channel_trace]
    change gram V (f b) (f a) = _
    rw [hv]
    simp [identLoc,eq_comm]

theorem follows_end (L : CPState A) (f : L.sys ≃ X) (K : Op A X) (h : follows L f K)
    (V : Final X m p) (hv : gram V = identLoc) :
    finalCoeff (⟨L,codedEnd L f V hv⟩ : CPLeaf A m) = channelCoeff (chain K V) := by
  funext a b x y
  exact follows_chain L f K h V a b x y

section Three
variable [Fintype A] [Fintype B] [DecidableEq B]

theorem three_tree (f : T ≃ I × J × D)
    (U : CPChoice (cpStart A).sys I) (V : I → CPChoice (cpStart B).sys J)
    (W : ∀ i, J → CPChoice (cpAdvance (cpStart A) U i).sys D)
    (L : ∀ i j d, CPEnd (cpAdvance (cpAdvance (cpStart A) U i) (W i j) d) m)
    (R : ∀ i j, D → CPEnd (cpAdvance (cpStart B) (V i) j) m) :
    Nonempty (CPTree (fun t => (⟨_,L (f t).1 (f t).2.1 (f t).2.2⟩,
      ⟨_,R (f t).1 (f t).2.1 (f t).2.2⟩) : T → CPLeaf A m × CPLeaf B m)) := by
  let a := fun i => cpAdvance (cpStart A) U i
  let b := fun i j => cpAdvance (cpStart B) (V i) j
  let c := fun i j d => cpAdvance (a i) (W i j) d
  let N : CPNodes A B T := fun l X Y S =>
    (l = 0 ∧ X = cpStart A ∧ Y = cpStart B ∧ S = Set.univ) ∨
    (∃ i, l = 1 ∧ X = a i ∧ Y = cpStart B ∧ S = {t | (f t).1 = i}) ∨
    (∃ i j, l = 2 ∧ X = a i ∧ Y = b i j ∧ S = {t | (f t).1 = i ∧ (f t).2.1 = j}) ∨
    (∃ t, l = 3 ∧ X = c (f t).1 (f t).2.1 (f t).2.2 ∧
      Y = b (f t).1 (f t).2.1 ∧ S = {t})
  refine ⟨⟨N,fun _ => 3,.inl ⟨rfl,rfl,rfl,rfl⟩,?_⟩⟩
  intro l X Y S node
  rcases node with ⟨rfl,rfl,rfl,rfl⟩|⟨i,rfl,rfl,rfl,rfl⟩|⟨i,j,rfl,rfl,rfl,rfl⟩|⟨t,rfl,rfl,rfl,rfl⟩
  · exact .left U (fun t => (f t).1)
      (fun i => .inr (.inl ⟨i,rfl,rfl,rfl,by ext; simp⟩)) (by intros; decide)
  · exact .right (V i) (fun t => (f t).2.1)
      (fun j => .inr (.inr (.inl ⟨i,j,rfl,rfl,rfl,rfl⟩))) (by intros; decide)
  · refine .left (W i j) (fun t => (f t).2.2) ?_ (by intros; decide)
    intro d
    refine .inr (.inr (.inr ⟨f.symm (i,j,d),rfl,?_,?_,?_⟩))
    · rw [f.apply_symm_apply]
    · rw [f.apply_symm_apply]
    · ext t
      simp only [Set.mem_setOf_eq,Set.mem_singleton_iff,← f.apply_eq_iff_eq_symm_apply,
        Prod.ext_iff,and_assoc]
  · exact .done t (L _ _ _) (R _ _ _) rfl

variable [Fintype I] [Fintype J] [Fintype D] [DecidableEq Y] [DecidableEq Z]

theorem exchange_cp (P : Exchange A B X Y Z I J D m p q) :
    ∃ F : Fin (Fintype.card (I × J × D)) → CPLeaf A m × CPLeaf B m,
      Nonempty (CPTree F) ∧ ∀ t, finalCoeff (F t).1 = channelCoeff (sender P t) ∧
        finalCoeff (F t).2 = channelCoeff (receiver P t) := by
  let f := (Fintype.equivFin (I × J × D)).symm
  let U := codedChoice (cpStart A) (Equiv.refl A) P.first P.h1
  let V := fun i => codedChoice (cpStart B) (Equiv.refl B) (P.reply i) (P.h2 i)
  let a := fun i => cpAdvance (cpStart A) U i
  let b := fun i j => cpAdvance (cpStart B) (V i) j
  let W := fun i j => codedChoice (a i) (Fintype.equivFin X).symm (P.last i j) (P.h3 i j)
  let c := fun i j d => cpAdvance (a i) (W i j) d
  let L := fun i j d => codedEnd (c i j d) (Fintype.equivFin Z).symm
    (P.finishA i j d) (P.hA i j d)
  let R := fun i j d => codedEnd (b i j) (Fintype.equivFin Y).symm
    (P.finishB i j d) (P.hB i j d)
  refine ⟨_,three_tree f U V W L R,?_⟩
  intro t
  let i := (f t).1
  let j := (f t).2.1
  let d := (f t).2.2
  have ha : follows (a i) (Fintype.equivFin X).symm (P.first i) := by
    simpa only [start_op] using follows_step (cpStart A) (Equiv.refl A) (wire A)
      (fun _ _ _ _ => rfl) P.first P.h1 i
  have hb : follows (b i j) (Fintype.equivFin Y).symm (P.reply i j) := by
    simpa only [start_op] using follows_step (cpStart B) (Equiv.refl B) (wire B)
      (fun _ _ _ _ => rfl) (P.reply i) (P.h2 i) j
  have hc := follows_step _ _ _ ha (P.last i j) (P.h3 i j) d
  exact ⟨follows_end _ _ _ hc (P.finishA i j d) (P.hA i j d),
    follows_end _ _ _ hb (P.finishB i j d) (P.hB i j d)⟩
end Three

abbrev FlagCPOutput (xs : List (Step (2*k))) (n m : ℕ) :=
  CPLeaf (FlagAlice xs n) m × CPLeaf (FlagBob xs n) m

def asFlag (P : FlagCPOutput xs n m) : FlagLeaf xs n m :=
  ⟨_,_,cpFinal P.1,cpFinal P.2⟩

def flagDensity (P : FlagCPOutput xs n m) (S : FlagSource xs n e)
    (x y z w : Fin m) (a b : Fin e) : ℂ :=
  let A := fun u : Full xs n => fun l => regA (u.1 l) (u.2 l).1 (u.2 l).2
  let B := fun u : Full xs n => fun l => regB (u.2 l).1 (u.2 l).2
  ∑ u : Full xs n, ∑ v : Full xs n,
    (finalCoeff P.1 (A u) (A v) x z * finalCoeff P.2 (B u) (B v) y w) *
      (S.psi u a * (starRingEnd ℂ) (S.psi v b))

def FlagMatch (P : T → FlagCPOutput xs n m) (F : T → FlagLeaf xs n m) :=
  ∀ t, finalCoeff (P t).1 = channelCoeff (F t).L ∧
       finalCoeff (P t).2 = channelCoeff (F t).R

theorem flag_match (P : T → FlagCPOutput xs n m) :
    FlagMatch P (fun t => asFlag (P t)) := by
  intro t
  exact ⟨funext fun a => funext fun b => funext fun x => funext fun y =>
    final_factor (P t).1 a b x y,funext fun a => funext fun b =>
    funext fun x => funext fun y => final_factor (P t).2 a b x y⟩

section Flagged
variable {P : T → FlagCPOutput xs n m} {F : T → FlagLeaf xs n m}

theorem flag_density (h : FlagMatch P F) (S : FlagSource xs n e)
    (t : T) (x y z w : Fin m) (a b : Fin e) :
    flagDensity (P t) S x y z w a b =
      ∑ i, ∑ j, generate F S t (0,x,y) i j a *
        (starRingEnd ℂ) (generate F S t (0,z,w) i j b) := by
  simp only [flagDensity,(h t).1,(h t).2,channelCoeff,generate,map_sum,map_mul,product_expand]
  simp only [sum_mul]
  rw [exchange_pairs]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

def flagMassCP (P : FlagCPOutput xs n m) (S : FlagSource xs n e) :=
  ∑ x, ∑ y, traceR (flagDensity P S x y x y)

def flagBellCP (P : FlagCPOutput xs n m) (S : FlagSource xs n e) :=
  (∑ a, ∑ x, ∑ y, (flagDensity P S x x y y a a).re) / m

theorem flag_block (h : FlagMatch P F) (S : FlagSource xs n e) (t : T) (x y : Fin m) :
    flagDensity (P t) S x y x y = blocks (generate F S) t x y :=
  funext fun a => funext fun b => flag_density h S t x y x y a b

theorem flag_mass_cp (h : FlagMatch P F) (S : FlagSource xs n e) (t : T) :
    flagMassCP (P t) S = massOut (generate F S t) := by
  rw [← blocks_trace]
  simp only [flagMassCP,flag_block h,blocks,Fintype.sum_prod_type,Fin.sum_univ_one]

theorem flag_overlap_cp (h : FlagMatch P F) (S : FlagSource xs n e) (t : T) :
    flagBellCP (P t) S = Stopping.fidelity (generate F S t) := by
  have g (a : Fin e) :
      (∑ x, ∑ y, (flagDensity (P t) S x x y y a a).re) =
      ∑ i, ∑ j, norm2 (∑ x, generate F S t (0,x,x) i j a) := by
    simp only [flag_density h,← Complex.re_sum]
    rw [exchange_pairs,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro j _
    have sq (z : ℂ) : (z * (starRingEnd ℂ) z).re = norm2 z := by
      simp [norm2,pow_two]
    rw [← sq,map_sum,product_expand]
  simp only [flagBellCP,g,Stopping.fidelity,Fin.sum_univ_one,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def FlagCPSuccess (P : T → FlagCPOutput xs n m) (S : FlagSource xs n e)
    (bell : Bool) (δ : ℝ) : Prop :=
  if bell then ∃ w, HasSum (fun t => flagBellCP (P t) S) w ∧ 1-δ ≤ w
  else ∃ V : T → Loc (Fin e), (∀ t, positiveOp (V t)) ∧
    HasSum (fun t => traceR (V t)) 1 ∧
    nearBlocks (fun t x y => flagDensity (P t) S x y x y) (idealBlocks m V) δ

theorem flag_transfer (h : FlagMatch P F) (S : FlagSource xs n e) (bell : Bool) (δ : ℝ) :
    (HasSum (fun t => flagMassCP (P t) S) 1 ∧ FlagCPSuccess P S bell δ) ↔
    (HasSum (fun t => massOut (generate F S t)) 1 ∧ Stopping.Pass (generate F S) bell δ) := by
  simp only [FlagCPSuccess,Stopping.Pass,flag_mass_cp h,flag_overlap_cp h,flag_block h]

end Flagged

def FlagCPRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (T : Type) (P : T → FlagCPOutput xs n m),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ Nonempty (CPTree P) ∧
      ∀ (e : ℕ) (S : FlagSource xs n e),
        HasSum (fun t => flagMassCP (P t) S) 1 ∧ FlagCPSuccess P S bell δ

theorem flag_cp_lower (xs : List (Step (2*k))) (bell : Bool) :
    FlagCPRate xs bell (k*Real.log 2) := by
  intro s hs ε he
  refine ⟨1,?_⟩
  intro n _
  obtain ⟨P,tree,g⟩ := exchange_cp (repeated xs n)
  refine ⟨size k n,Fin (Count xs n),P,size_pos k n,?_,tree,?_⟩
  · rw [size_rate]
    exact mul_le_mul_of_nonneg_left hs.le (by positivity)
  · intro e S
    let F : Fin (Count xs n) → FlagLeaf xs n (size k n) :=
      fun t => ⟨_,_,sender (repeated xs n) t,receiver (repeated xs n) t⟩
    have h : FlagMatch P F := g
    apply (flag_transfer h S bell ε).mpr
    have E : generate F S = slice (runResult S) := by
      funext t o i j z
      exact ((flagged_exact S).1 (t,o.2) i j z).symm
    rw [E]
    exact ⟨slice_sum _,slice_pass (δ := ε) _ (run_pass _ (run_reduced S) bell (by positivity : 0 ≤ ε/2))⟩

theorem flag_cp_order {R : ℝ} (h : FlagCPRate xs true R) : FlagCPRate xs false R := by
  intro s hs ε he
  let δ := min ε (1/2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,H⟩ := h s hs (δ^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨m,T,P,hm,hr,u,g⟩ := H n hn
  refine ⟨m,T,P,hm,hr,u,?_⟩
  intro e S
  obtain ⟨a,b⟩ := (flag_transfer (flag_match P) S true _).mp (g e S)
  exact (flag_transfer (flag_match P) S false ε).mpr
    ⟨a,Stopping.convert _ hm a hd (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      (min_le_left _ _) b⟩

theorem flag_cp_key_upper {R : ℝ} (h : FlagCPRate xs false R) : R ≤ k * Real.log 2 := by
  by_contra! hR
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  obtain ⟨N,H⟩ := h s hsR (1/2) (by norm_num)
  obtain ⟨l,hl⟩ := exists_nat_gt (Real.log 4 / (s-k*Real.log 2))
  let n := max l N
  have big : Real.log 4 < n * (s-k*Real.log 2) :=
    (div_lt_iff (sub_pos.mpr hs)).mp
      (hl.trans_le (by exact_mod_cast (show l ≤ n from le_max_left _ _)))
  obtain ⟨m,T,F,hm,hR,_,P⟩ := H n (le_max_right _ _)
  let A := fun t => asFlag (F t)
  obtain ⟨hw,hp⟩ := (flag_transfer (flag_match F) (seedSource xs n) false _).mp (P _ (seedSource xs n))
  have G := Stopping.key_bound _ (generated_rank A) hw hm hp
  have bigm := pow_le_pow_left (by norm_num) G 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ hm] at bigm
  have bound := Real.log_le_log hm
    (show (m:ℝ) ≤ 4 * Fintype.card (Words k n) by linarith)
  have card : (Fintype.card (Words k n) : ℝ) = (2^k : ℝ)^n := by
    simp [Words,Fintype.card_fun,col_card,qdim]
  rw [card,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at bound
  nlinarith

def cpInitial (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | FlagCPRate xs bell R})

theorem flag_cp_upper {R : ℝ} {bell : Bool} (h : FlagCPRate xs bell R) :
    R ≤ k * Real.log 2 := by
  cases bell
  · exact flag_cp_key_upper h
  · exact flag_cp_key_upper (flag_cp_order h)

theorem flag_cp_capacity (xs : List (Step (2*k))) (bell : Bool) :
    cpInitial xs bell = k * Real.log 2 := by
  have H : ∀ x ∈ insert (0:ℝ) {R | FlagCPRate xs bell R}, x ≤ k * Real.log 2 := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    · exact flag_cp_upper (show FlagCPRate xs bell x from h)
  exact le_antisymm (csSup_le (Set.insert_nonempty _ _) H)
    (le_csSup ⟨_,H⟩ (Set.mem_insert_of_mem _ (flag_cp_lower xs bell)))

/- One and the same CP tree grammar on both inputs. Rates are in nats. -/
theorem cp_lockability (k : ℕ) (θ : ℝ) (h : 0 < θ) (ht : θ < 1/3) :
    ∃ ys : List (Step (2*k)), ys.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := ys) (rho ys) ∧
      (∀ a b x y i j, (∑ c, flagged ys c a b x y i j) = rho ys a b x y i j) ∧
      (∀ bell, cpInitial ys bell = k * Real.log 2) ∧
      cpCapacity ys true ≤ cpCapacity ys false ∧
      cpCapacity ys false ≤ U (qdim k) θ := by
  have h1 : θ < 1 := by linarith
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ h h1
  have ub : ∀ x ∈ insert 0 {R | CPRate ys false R}, x ≤ U (qdim k) θ := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hr
    · exact upper_nonneg k θ h1
    · exact b x (message_reduction (kraus_inclusion (cp_inclusion hr)))
  refine ⟨ys,l,d,discard ys,flag_cp_capacity ys,?_,csSup_le (Set.insert_nonempty _ _) ub⟩
  apply csSup_le (Set.insert_nonempty _ _)
  intro x hx
  apply le_csSup (show BddAbove (insert 0 {R | CPRate ys false R}) from ⟨_,ub⟩)
  exact Set.insert_subset_insert (fun _ f => cp_order f) hx

theorem cp_loss (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, cpInitial xs bell = k * Real.log 2 ∧
        f*k < (cpInitial xs bell - cpCapacity xs bell) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  obtain ⟨ys,l,d,t,a,ord,b⟩ := cp_lockability k θ h h'
  refine ⟨ys,l,d,t,fun bell => ⟨a bell,?_⟩⟩
  have ub : cpCapacity ys bell ≤ U (qdim k) θ := by
    cases bell
    · exact b
    · exact ord.trans b
  rw [a bell,lt_div_iff (Real.log_pos (by norm_num : (1:ℝ)<2)),mul_assoc]
  exact H k hk _ ub

theorem cp_unbounded_loss (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, cpInitial xs bell = k*Real.log 2 ∧
        C < (cpInitial xs bell - cpCapacity xs bell) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := cp_loss (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,?_⟩
  intro bell
  refine ⟨(g bell).1,lt_trans ?_ (g bell).2⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]



/- Approximation with a common public simulator for every purification.
This is an equality of rate sets for each input, separately. -/
open Closure

def flagSimRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (C : Type) (Y : ∀ e, FlagSource xs n e → Target C m e),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ (∀ e S, Good (Y e S) bell δ) ∧
      ∀ η : ℝ, 0 < η → ∃ (T : Type) (A : T → FlagCPOutput xs n m) (L : Closure.Kernel C T),
        Nonempty (CPTree A) ∧
        ∀ e (S : FlagSource xs n e), HasSum (fun t => flagMassCP (A t) S) 1 ∧
          Tracks (Y e S) L bell η (fun t => flagBellCP (A t) S) (fun t x y => flagDensity (A t) S x y x y)

theorem flagSim_iff (bell : Bool) (R : ℝ) :
    flagSimRate xs bell R ↔ FlagCPRate xs bell R := by
  constructor
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs (δ/2) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,C,Y,hm,hr,g,d⟩ := H n hn
    obtain ⟨T,A,L,u,w⟩ := d (δ/2) (by positivity)
    refine ⟨m,T,A,hm,hr,u,?_⟩
    intro e S
    have E := pass_limit (Y e S) L bell (fun t => flagBellCP (A t) S) (fun t x y => flagDensity (A t) S x y x y) (g e S)
      ((w e S).2)
    refine ⟨(w e S).1,?_⟩
    unfold FlagCPSuccess
    simpa only [Key] using E
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs δ hd
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,T,A,hm,hr,u,g⟩ := H n hn
    have G (e) (S : FlagSource xs n e) :=
      constant_target bell (δ := δ) (fun t => flagBellCP (A t) S) (fun t x y => flagDensity (A t) S x y x y)
        (by simpa only [FlagCPSuccess,Key] using (g e S).2)
    choose Y hY hT using G
    refine ⟨m,T,Y,hm,hr,hY,?_⟩
    intro η hη
    exact ⟨T,A,Closure.identity T,u,fun e S => ⟨(g e S).1,hT e S η hη⟩⟩

def flagSim (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | flagSimRate xs bell R})

theorem flagSim_eq (xs : List (Step (2*k))) (bell : Bool) :
    flagSim xs bell = cpInitial xs bell := by
  simp only [flagSim,cpInitial,flagSim_iff]


def residualSimRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (C : Type) (Y : ∀ e, Purification xs n e → Target C m e),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ (∀ e S, Good (Y e S) bell δ) ∧
      ∀ η : ℝ, 0 < η → ∃ (T : Type) (A : T → CPOutput xs n m) (L : Closure.Kernel C T),
        Nonempty (CPTree A) ∧
        ∀ e (S : Purification xs n e), HasSum (fun t => cpMass (A t) S) 1 ∧
          Tracks (Y e S) L bell η (fun t => cpBell (A t) S) (fun t x y => cpDensity (A t) S x y x y)

theorem residualSim_iff (bell : Bool) (R : ℝ) :
    residualSimRate xs bell R ↔ CPRate xs bell R := by
  constructor
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs (δ/2) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,C,Y,hm,hr,g,d⟩ := H n hn
    obtain ⟨T,A,L,u,w⟩ := d (δ/2) (by positivity)
    refine ⟨m,T,A,hm,hr,u,?_⟩
    intro e S
    have E := pass_limit (Y e S) L bell (fun t => cpBell (A t) S) (fun t x y => cpDensity (A t) S x y x y) (g e S)
      ((w e S).2)
    refine ⟨(w e S).1,?_⟩
    unfold CPSuccess
    simpa only [Key] using E
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs δ hd
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,T,A,hm,hr,u,g⟩ := H n hn
    have G (e) (S : Purification xs n e) :=
      constant_target bell (δ := δ) (fun t => cpBell (A t) S) (fun t x y => cpDensity (A t) S x y x y)
        (by simpa only [CPSuccess,Key] using (g e S).2)
    choose Y hY hT using G
    refine ⟨m,T,Y,hm,hr,hY,?_⟩
    intro η hη
    exact ⟨T,A,Closure.identity T,u,fun e S => ⟨(g e S).1,hT e S η hη⟩⟩

def residualSim (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | residualSimRate xs bell R})

theorem residualSim_eq (xs : List (Step (2*k))) (bell : Bool) :
    residualSim xs bell = cpCapacity xs bell := by
  simp only [residualSim,cpCapacity,residualSim_iff]


end Lockability.Instrument

#print axioms Lockability.Instrument.message_gram
#print axioms Lockability.Instrument.message_fibres
#print axioms Lockability.Instrument.message_bound
#print axioms Lockability.Instrument.message_budget
#print axioms Lockability.Instrument.message_test
#print axioms Lockability.Instrument.message_reduction
#print axioms Lockability.Instrument.message_converse
#print axioms Lockability.Instrument.pair_partition
#print axioms Lockability.Instrument.message_inclusion
#print axioms Lockability.Instrument.fresh_rep
#print axioms Lockability.Instrument.kept_gram
#print axioms Lockability.Instrument.kept_chain
#print axioms Lockability.Instrument.dilate_step
#print axioms Lockability.Instrument.dilate_finish
#print axioms Lockability.Instrument.kraus_compile
#print axioms Lockability.Instrument.kraus_inclusion
#print axioms Lockability.Instrument.kraus_converse
#print axioms Lockability.Instrument.private_trace_step
#print axioms Lockability.Instrument.evolve_chain
#print axioms Lockability.Instrument.reduced_fresh
#print axioms Lockability.Instrument.reduced_advance
#print axioms Lockability.Instrument.reduced_finish
#print axioms Lockability.Instrument.choi_factor
#print axioms Lockability.Instrument.choi_action
#print axioms Lockability.Instrument.cp_instrument
#print axioms Lockability.Instrument.branch_factor
#print axioms Lockability.Instrument.branch_gram
#print axioms Lockability.Instrument.exchange_pairs
#print axioms Lockability.Instrument.product_expand
#print axioms Lockability.Instrument.route_factor
#print axioms Lockability.Instrument.cp_advance
#print axioms Lockability.Instrument.final_factor
#print axioms Lockability.Instrument.cp_compile
#print axioms Lockability.Instrument.cp_density
#print axioms Lockability.Instrument.cp_block
#print axioms Lockability.Instrument.cp_mass
#print axioms Lockability.Instrument.cp_overlap
#print axioms Lockability.Instrument.cp_success
#print axioms Lockability.Instrument.cp_inclusion
#print axioms Lockability.Instrument.cp_converse
#print axioms Lockability.Instrument.cp_bound
#print axioms Lockability.Instrument.cp_fraction
#print axioms Lockability.Instrument.cp_gap
#print axioms Lockability.Instrument.cp_order
#print axioms Lockability.Instrument.channel_positive
#print axioms Lockability.Instrument.channel_trace
#print axioms Lockability.Instrument.follows_chain
#print axioms Lockability.Instrument.follows_step
#print axioms Lockability.Instrument.follows_end
#print axioms Lockability.Instrument.three_tree
#print axioms Lockability.Instrument.exchange_cp
#print axioms Lockability.Instrument.flag_match
#print axioms Lockability.Instrument.flag_density
#print axioms Lockability.Instrument.flag_block
#print axioms Lockability.Instrument.flag_mass_cp
#print axioms Lockability.Instrument.flag_overlap_cp
#print axioms Lockability.Instrument.flag_transfer
#print axioms Lockability.Instrument.flag_cp_lower
#print axioms Lockability.Instrument.flag_cp_order
#print axioms Lockability.Instrument.flag_cp_key_upper
#print axioms Lockability.Instrument.flag_cp_upper
#print axioms Lockability.Instrument.flag_cp_capacity
#print axioms Lockability.Instrument.cp_lockability
#print axioms Lockability.Instrument.cp_loss
#print axioms Lockability.Instrument.cp_unbounded_loss
#print axioms Lockability.Instrument.flagSim_iff
#print axioms Lockability.Instrument.flagSim_eq
#print axioms Lockability.Instrument.residualSim_iff
#print axioms Lockability.Instrument.residualSim_eq
