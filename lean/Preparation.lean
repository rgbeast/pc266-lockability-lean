import Instrument

/- Reverse preparation of the flagged input. -/
noncomputable section
open Finset
namespace Lockability.Instrument
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {k : ℕ} {xs : List (Step (2*k))}

abbrev Aux (xs : List (Step (2*k))) := Raw (Fin xs.length)
abbrev Index (xs : List (Step (2*k))) := Fin (Fintype.card (Bank (Fin xs.length)))
abbrev Draw (xs : List (Step (2*k))) :=
  (Fin xs.length → Message) × Index xs × Index xs

def localA (t : Tag k) (w : Draw xs) (a : Aux xs) :=
  (starRingEnd ℂ) (chain (leftAux (fun _ => t.1) w.1) (labCode _) a w.2.1)
def localB (t : Tag k) (w : Draw xs) (a : Aux xs) :=
  (starRingEnd ℂ) (chain (rightAux (fun _ => t.1) w.1) (labCode _) a w.2.2)
def productAux (t : Tag k) (w : Draw xs) (i : Space xs) :=
  localA (xs := xs) t w (fun l => (i l).1) * localB (xs := xs) t w (fun l => (i l).2)

theorem aux_split (t : Tag k) (z : Fin xs.length → Message) (i j : Space xs) :
    (∑ a : Index xs, ∑ b : Index xs, productAux (xs := xs) t (z,a,b) i *
      (starRingEnd ℂ) (productAux (xs := xs) t (z,a,b) j)) =
    ∏ l, siteEffect t.1 (z l) (i l) (j l) := by
  rw [← aux_effect z i j (fun _ => t.1)]
  simp only [gram,mul_sum,sum_mul,productAux,localA,localB,map_mul,Complex.conj_conj]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

def resource (t : Tag k) (w : Draw xs) (x : Ket xs) : ℂ :=
  (Lockability.amp (label xs t w.1) x.1 : ℂ) * productAux (xs := xs) t w x.2

theorem raw_mix (t : Tag k) (x y : Ket xs) :
    (∑ w : Draw xs, resource (xs := xs) t w x * (starRingEnd ℂ) (resource (xs := xs) t w y)) =
    ∑ h : Col (2*k), (Lockability.amp h x.1 : ℂ) * Lockability.amp h y.1 *
      (shield xs (branchOf t.1) t.2.1 t.2.2 h x.2 y.2 : ℂ) := by
  have hz (z : Fin xs.length → Message) :
      (∑ a : Index xs, ∑ b : Index xs, resource (xs := xs) t (z,a,b) x *
        (starRingEnd ℂ) (resource (xs := xs) t (z,a,b) y)) =
      (Lockability.amp (label xs t z) x.1 : ℂ) * Lockability.amp (label xs t z) y.1 *
        ∏ l, siteEffect t.1 (z l) (x.2 l) (y.2 l) := by
    rw [← aux_split t z x.2 y.2]
    simp only [resource,map_mul,Complex.conj_ofReal,mul_sum]
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => mul_mul_mul_comm _ _ _ _))
  simp only [Draw,Fintype.sum_prod_type,hz,← circuitRead_eq,← transcript_effect,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp [label,mul_ite]

def scaleIn (xs : List (Step (2*k))) := Real.sqrt (1 / (qdim k * dimD xs * 2))
def sample (t : Tag k) (w : Draw xs) (x : Ket xs) :=
  (scaleIn xs : ℂ) * resource (xs := xs) t w x

theorem sample_mix (t : Tag k) (x y : Ket xs) :
    (∑ w : Draw xs, sample (xs := xs) t w x * (starRingEnd ℂ) (sample (xs := xs) t w y)) =
    dataEntry xs t x y := by
  have h : scaleIn xs * scaleIn xs = 1 / (qdim k * dimD xs * 2) :=
    Real.mul_self_sqrt (by have := qpos k; have := dimD_pos xs; positivity)
  simp only [sample,map_mul,Complex.conj_ofReal,
    mul_mul_mul_comm (scaleIn xs : ℂ) _ (scaleIn xs : ℂ),← mul_sum,
    ← Complex.ofReal_mul,h,raw_mix]
  simp only [dataEntry,flagged,density,branchOf,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

abbrev Seed (xs : List (Step (2*k))) := Tag k × Draw xs
def emitted (w : Seed xs) (x : Tag k × Ket xs) : ℂ :=
  if x.1 = w.1 then sample (xs := xs) w.1 w.2 x.2 else 0

theorem emitted_mix (x y : Tag k × Ket xs) :
    (∑ w : Seed xs, emitted (xs := xs) w x * (starRingEnd ℂ) (emitted (xs := xs) w y)) =
    if x.1 = y.1 then dataEntry xs x.1 x.2 y.2 else 0 := by
  rw [Fintype.sum_prod_type,sum_eq_single x.1]
  · by_cases h : x.1 = y.1
    · simp only [emitted,h,if_true,sample_mix]
    · simp [emitted,h,Ne.symm h]
  · intro a _ ha
    simp [emitted,Ne.symm ha]
  · simp

def tensorSample {n : ℕ} (w : Fin n → Seed xs) (x : Full xs n) :=
  ∏ i, emitted (xs := xs) (w i) (x.1 i,x.2 i)

theorem prepare_exact {n : ℕ} (x y : Full xs n) :
    (∑ w : Fin n → Seed xs, tensorSample (xs := xs) w x *
      (starRingEnd ℂ) (tensorSample (xs := xs) w y)) = fullMatrix xs n x y := by
  simp only [tensorSample,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i w => emitted (xs := xs) w (x.1 i,x.2 i) *
    (starRingEnd ℂ) (emitted (xs := xs) w (y.1 i,y.2 i)))]
  simp only [emitted_mix,fullMatrix]
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem input_trace (xs : List (Step (2*k))) :
    ∑ t : Tag k, ∑ x : Ket xs, dataEntry xs t x x = 1 := by
  have h : ((∑ f, traceB (xs := xs) (flagged xs f) : ℝ) : ℂ) = 1 := by rw [flag_trace,Complex.ofReal_one]
  simp only [traceB,Complex.ofReal_sum,Complex.ofReal_one] at h
  rw [← h,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  rw [sum_comm]
  rw [Fintype.sum_prod_type]
  simp only [dataEntry]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type]

def weight {A : Type} [Fintype A] (u : A → ℂ) := ∑ a, Complex.normSq (u a)

theorem weight_pos {A : Type} [Fintype A] (u : A → ℂ) : 0 ≤ weight u :=
  sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

def drawProb (w : Seed xs) := weight (sample (xs := xs) w.1 w.2)

theorem distribution (xs : List (Step (2*k))) :
    ∑ w : Seed xs, drawProb (xs := xs) w = 1 := by
  apply Complex.ofReal_injective
  simp only [ drawProb,weight,Complex.ofReal_sum,
    Complex.ofReal_one,← Complex.mul_conj]
  rw [← input_trace xs,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sample_mix t x x)

def separate (xs : List (Step (2*k))) : (Aux xs × Aux xs) ≃ Space xs where
  toFun u l := (u.1 l,u.2 l)
  invFun i := (fun l => (i l).1,fun l => (i l).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem weight_factor (t : Tag k) (w : Draw xs) :
    weight (productAux (xs := xs) t w) =
    weight (localA (xs := xs) t w) * weight (localB (xs := xs) t w) := by
  unfold weight
  rw [← Equiv.sum_comp (separate xs),Fintype.sum_prod_type]
  simp only [separate,Equiv.coe_fn_mk,productAux,Complex.normSq_mul,sum_mul,mul_sum]
  rw [sum_comm]

theorem prob_formula (t : Tag k) (w : Draw xs) :
    drawProb (xs := xs) (t,w) =
    scaleIn xs ^ 2 * qdim k * (weight (localA (xs := xs) t w) *
      weight (localB (xs := xs) t w)) := by
  rw [← weight_factor,← amp_norm (k := k) (label xs t w.1)]
  unfold drawProb weight
  rw [Fintype.sum_prod_type]
  simp only [sample,resource,Complex.normSq_mul,Complex.normSq_ofReal,sq,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_congr rfl (fun b _ => by ring)

def unitVec {A : Type} [Fintype A] (u : A → ℂ) (a : A) :=
  u a / (Real.sqrt (weight u) : ℂ)

theorem unit_weight {A : Type} [Fintype A] (u : A → ℂ) (h : 0 < weight u) :
    weight (unitVec u) = 1 := by
  unfold weight unitVec
  simp only [map_div₀,Complex.normSq_ofReal,Real.mul_self_sqrt h.le,← sum_div]
  exact div_self h.ne'

theorem scaled_unit {A : Type} [Fintype A] (u : A → ℂ) (a : A) :
    (Real.sqrt (weight u) : ℂ) * unitVec u a = u a := by
  by_cases h : 0 < weight u
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 h).ne')
  · have z : Complex.normSq (u a) ≤ weight u :=
      single_le_sum (f := fun b => Complex.normSq (u b))
        (fun _ _ => Complex.normSq_nonneg _) (mem_univ a)
    have e := Complex.normSq_eq_zero.mp (le_antisymm (z.trans (le_of_not_gt h))
      (Complex.normSq_nonneg _))
    simp [unitVec,e]

def bellVector (h : Col (2*k)) (x : BellSpace k) : ℂ :=
  (Lockability.amp h x : ℂ) / (Real.sqrt (qdim k) : ℂ)

theorem encode_bell (h : Col (2*k)) (a b : Col k) :
    bellVector h (a,b) = (∑ j : Col k, wire (Col k) j a *
      signedOp (pauliP h) (fun i => pauliSign h ((pauliP h).symm i)) j b) /
      (Real.sqrt (qdim k) : ℂ) := by
  conv_rhs => rw [sum_eq_single a (by intro b _ h; simp [wire,identLoc,h]) (by simp)]
  by_cases e : pauliP h a = b
  · subst b
    simp [wire,identLoc,signedOp,bellVector,Lockability.amp,bellAmp]
  · simp [wire,identLoc,signedOp,bellVector,Lockability.amp,bellAmp,e]

theorem encode_unitary (h : Col (2*k)) :
    gram (signedOp (pauliP h) (fun i => pauliSign h ((pauliP h).symm i))) = identLoc :=
  signed_gram _ _ (fun _ => pauli_abs _ _)

theorem sample_factor (t : Tag k) (w : Draw xs) (x : Ket xs) :
    sample (xs := xs) t w x =
    (Real.sqrt (drawProb (xs := xs) (t,w)) : ℂ) * bellVector (label xs t w.1) x.1 *
      unitVec (localA (xs := xs) t w) (fun i => (x.2 i).1) *
      unitVec (localB (xs := xs) t w) (fun i => (x.2 i).2) := by
  have hs : 0 ≤ scaleIn xs := Real.sqrt_nonneg _
  have hp := qpos k
  have hn : (Real.sqrt (qdim k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
  rw [prob_formula,Real.sqrt_mul (mul_nonneg (sq_nonneg _) hp.le),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs,Real.sqrt_mul (weight_pos _)]
  simp only [sample,resource,productAux,bellVector,Complex.ofReal_mul]
  conv_lhs =>
    rw [← scaled_unit (localA (xs := xs) t w),← scaled_unit (localB (xs := xs) t w)]
  field_simp
  ring

theorem normalized_locals (t : Tag k) (w : Draw xs)
    (h : 0 < drawProb (xs := xs) (t,w)) :
    weight (unitVec (localA (xs := xs) t w)) = 1 ∧
    weight (unitVec (localB (xs := xs) t w)) = 1 := by
  rw [prob_formula] at h
  constructor
  · apply unit_weight
    by_contra! a
    rw [le_antisymm a (weight_pos _),zero_mul,mul_zero] at h
    exact (lt_irrefl _) h
  · apply unit_weight
    by_contra! b
    rw [le_antisymm b (weight_pos _),mul_zero,mul_zero] at h
    exact (lt_irrefl _) h

theorem seed_distribution (xs : List (Step (2*k))) (n : ℕ) :
    (∀ w : Fin n → Seed xs, 0 ≤ ∏ i, drawProb (xs := xs) (w i)) ∧
    (∑ w : Fin n → Seed xs, ∏ i, drawProb (xs := xs) (w i)) = 1 := by
  constructor
  · intro w
    exact prod_nonneg (fun i _ => weight_pos _)
  · rw [← Fintype.prod_sum (fun (_ : Fin n) w => drawProb (xs := xs) w)]
    simp [distribution]

def seedSource (xs : List (Step (2*k))) (n : ℕ) :
    FlagSource xs n (Fintype.card (Fin n → Seed xs)) where
  psi x z := tensorSample (xs := xs) ((Fintype.equivFin _).symm z) x
  reduced := by
    intro x y
    rw [Equiv.sum_comp (Fintype.equivFin (Fin n → Seed xs)).symm
      (fun w => tensorSample (xs := xs) w x * (starRingEnd ℂ) (tensorSample (xs := xs) w y))]
    exact prepare_exact x y

end Lockability.Instrument
#print axioms Lockability.Instrument.aux_split
#print axioms Lockability.Instrument.raw_mix
#print axioms Lockability.Instrument.sample_mix
#print axioms Lockability.Instrument.emitted_mix
#print axioms Lockability.Instrument.prepare_exact
#print axioms Lockability.Instrument.input_trace
#print axioms Lockability.Instrument.weight_pos
#print axioms Lockability.Instrument.distribution
#print axioms Lockability.Instrument.weight_factor
#print axioms Lockability.Instrument.prob_formula
#print axioms Lockability.Instrument.unit_weight
#print axioms Lockability.Instrument.scaled_unit
#print axioms Lockability.Instrument.encode_bell
#print axioms Lockability.Instrument.encode_unitary
#print axioms Lockability.Instrument.sample_factor
#print axioms Lockability.Instrument.normalized_locals
#print axioms Lockability.Instrument.seed_distribution
