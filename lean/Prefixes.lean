import Stopping
import Sharpness
noncomputable section
open Finset Filter
open scoped Topology
namespace Lockability.Instrument.Prefix
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {k n m : ℕ} {xs : List (Step (2*k))} {T : Type}
variable (P : Terminal xs n m) (r : Fin m → ℝ)
def mask (i : Fin m) := accept 3 m (r i)
def chosen (z : Many xs n) := ∑ i, mask r i * P.effect i i z

theorem bit (i : Fin m) : mask r i = 0 ∨ mask r i = 1 := by
  unfold mask accept
  split <;> simp

theorem eval_test (M : Fin n → Slot xs → ℝ) :
    contract (chosen P r) M = ∑ i, mask r i * contract (P.effect i i) M := by
  simp only [contract,chosen,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem dominated (M : Fin n → Slot xs → ℝ)
    (h : ∀ i j, 0 ≤ contract (P.effect i j) M) :
    0 ≤ contract (chosen P r) M ∧ contract (chosen P r) M ≤ contract P.total M := by
  rw [eval_test,P.eval_total]
  constructor
  · apply sum_nonneg
    intro i _
    rcases bit r i with t|t <;> simp [t,h]
  · apply sum_le_sum
    intro i _
    apply le_trans _ (single_le_sum (f := fun j => contract (P.effect i j) M)
      (fun j _ => h i j) (mem_univ i))
    rcases bit r i with t|t <;> simp [t,h]

theorem keep (hx : ∀ i, 0 ≤ r i) (sx : ∑ i, r i = 1) (hm : 0 < (m:ℝ)) : 2/3 ≤ ∑ i, mask r i / m := by
  calc
    _ = ∑ i, (1/(m:ℝ)-r i/3) := by
      rw [sum_sub_distrib,← sum_div (f := r),sx,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_self hm.ne']
      norm_num
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold mask accept
      split
      · exact sub_le_self _ (by have := hx i; positivity)
      · next h =>
        rw [zero_div,sub_nonpos,div_le_div_iff hm (by norm_num : (0:ℝ)<3),one_mul]
        exact ((div_lt_iff hm).mp (lt_of_not_ge h)).le

def decision (P : T → Terminal xs n m) (R : T → Fin m → ℝ) (S : Finset T) (z : Many xs n) :=
  ∑ t ∈ S, chosen (P t) (R t) z

theorem eval_decision (P : T → Terminal xs n m) (R : T → Fin m → ℝ) (S : Finset T) (M : Fin n → Slot xs → ℝ) :
    contract (decision P R S) M = ∑ t ∈ S, contract (chosen (P t) (R t)) M := by
  simp only [contract,decision,sum_mul]
  rw [sum_comm]

theorem decision_effect {P : T → Terminal xs n m} (h : CompleteSeries P)
    (R : T → Fin m → ℝ) (S : Finset T) (F : Slot xs → Slot xs) (hd : ∀ M, trSlot (fun i => M (F i)) = trSlot M)
    (hp : ∀ t i j M, (∀ l, positive (M l)) →
      0 ≤ contract ((P t).effect i j) (transList F M)) :
    ProductEffect (decision P R S) positive trSlot F := by
  intro M hm
  have b (t : T) := dominated (P t) (R t) (transList F M) (fun i j => hp t i j M hm)
  rw [eval_decision]
  refine ⟨sum_nonneg (fun t _ => (b t).1),?_⟩
  have H := total_series h (transList F M)
  have E : (∏ i, trSlot (transList F M i)) = ∏ i, trSlot (M i) :=
    prod_congr rfl (fun i _ => hd (M i))
  rw [E] at H
  exact (sum_le_sum (fun t _ => (b t).2)).trans
    (sum_le_hasSum S (fun t _ => (b t).1.trans (b t).2) H)

theorem decision_ppt {P : T → Terminal xs n m} (h : CompleteSeries P) (R : T → Fin m → ℝ) (S : Finset T) :
    PPT (decision P R S) :=
  ⟨decision_effect h R S id (fun _ => rfl) (fun t i j => (P t).direct i j),
   decision_effect h R S bob diag_invariant (fun t i j => (P t).transposed i j)⟩

def pred (i : Fin m) := law P.leftWeight i
def b (i : Fin m) := (∑ j, P.leftWeight j) * P.rightWeight i
def w := ∑ i, b P i

theorem bp (i : Fin m) : 0 ≤ b P i :=
  mul_nonneg (sum_nonneg fun j _ => P.left_pos j) (P.right_pos i)

theorem wp : 0 ≤ w P := sum_nonneg fun i _ => bp P i

theorem white_mass : w P = noiseProb P.total := by
  unfold noiseProb
  rw [P.eval_total]
  change w P = ∑ i, ∑ j, noiseProb (P.effect i j)
  simp only [w,b,P.weights,← mul_sum,← sum_mul]

theorem scalar {M p a : ℝ} (hm : 0 < M) :
    accept 3 M a * p ≤ 7/2/M + M*(p-a)^2 := by
  unfold accept
  split
  · next h =>
    rw [one_mul]
    have e : (7:ℝ)/2/M*M = 7/2 := div_mul_cancel₀ _ hm.ne'
    apply le_of_mul_le_mul_right _ hm
    rw [add_mul,e]
    nlinarith only [(le_div_iff₀ hm).mp h,sq_nonneg (M*(p-a)-1/2)]
  · rw [zero_mul]; positivity

def loss := w P * ∑ i, (pred P i - r i)^2

theorem local_noise (hm : 0 < (m:ℝ)) :
    noiseProb (chosen P r) ≤ 7/2/m*w P + m*loss P r := by
  obtain ⟨_,_,he⟩ := normalize_law P.leftWeight hm P.left_pos
  have e (i : Fin m) : noiseProb (P.effect i i) = pred P i * b P i := by
    rw [P.weights,pred,b,← mul_assoc,mul_comm (law _ i),he]
  unfold noiseProb
  rw [eval_test]
  change (∑ i, mask r i * noiseProb (P.effect i i)) ≤ _
  unfold loss
  rw [show 7/2/m*w P = ∑ i, 7/2/m*b P i by rw [← mul_sum]; rfl,
      mul_sum univ _ (w P),mul_sum univ _ (m:ℝ),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [e,← mul_assoc]
  have h := mul_le_mul_of_nonneg_right (scalar (p := pred P i) (a := r i) hm) (bp P i)
  rw [add_mul,mul_right_comm (m:ℝ),mul_assoc (m:ℝ)] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (single_le_sum (f := b P) (fun j _ => bp P j)
      (mem_univ i)) (sq_nonneg _)) hm.le))

structure Stage (xs : List (Step (2*k))) (n m : ℕ) where
  T : Type
  finite : Fintype T
  leaf : T → Terminal xs n m
  complete : CompleteSeries leaf

attribute [instance] Stage.finite
variable (A : Stage xs n m)

theorem mass_one : ∑ t, w (A.leaf t) = 1 := by
  have H := total_series A.complete (fun _ => white)
  simp only [white_trace,prod_const_one] at H
  simp only [white_mass]
  exact (hasSum_fintype _).unique H

def energy := ∑ t, w (A.leaf t) * ∑ x, (pred (A.leaf t) x)^2

theorem energy_le (hm : 0 < (m:ℝ)) : energy A ≤ 1 := by
  refine le_trans ?_ (mass_one A).le
  apply sum_le_sum
  intro t _
  obtain ⟨hp,hs,_⟩ := normalize_law _ hm (A.leaf t).left_pos
  apply mul_le_of_le_one_right (wp _)
  refine le_trans ?_ hs.le
  apply sum_le_sum
  intro x _
  rw [sq]
  exact mul_le_of_le_one_right (hp x) ((single_le_sum (f := pred (A.leaf t))
    (fun i _ => hp i) (mem_univ x)).trans hs.le)

variable (R : A.T → Fin m → ℝ)
def risk := ∑ t, loss (A.leaf t) (R t)
def gain := ∑ t, w (A.leaf t) *
  ∑ x, (2*pred (A.leaf t) x * R t x - (R t x)^2)

theorem decomposition : risk A R = energy A - gain A R := by
  unfold risk energy gain loss
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

theorem test_noise (hm : 0 < (m:ℝ)) (h : risk A R ≤ 1/2/m/m) :
    noiseProb (decision A.leaf R univ) ≤ 4/m := by
  unfold noiseProb
  rw [eval_decision]
  refine (sum_le_sum (s := univ) (fun t _ => local_noise (A.leaf t) (R t) hm)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass_one,mul_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hm.le)).trans ?_
  rw [mul_div_cancel₀ _ hm.ne',← add_div]
  norm_num

variable (D : ℕ → Stage xs n m)
def Tight {J : Type} (r : J → (i : ℕ) → (D i).T → Fin m → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ i in atTop, risk (D i) (r j i) ≤ ε

theorem tight_of_gain {J : Type} (r : J → (i : ℕ) → (D i).T → Fin m → ℝ)
    (E : J → ℝ) (hc : ∀ j, Tendsto (fun i => gain (D i) (r j i)) atTop (𝓝 (E j)))
    (he : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ i in atTop, energy (D i) ≤ E j + ε) :
    Tight D r := by
  intro ε hε
  obtain ⟨j,hj⟩ := he (ε/2) (by positivity)
  refine ⟨j,?_⟩
  filter_upwards [hj,(hc j).eventually (lt_mem_nhds (show E j - ε/2 < E j by linarith))]
    with i hi hg
  rw [decomposition]
  change E j - ε/2 < gain (D i) (r j i) at hg
  linarith

variable (π : (j i : ℕ) → (D i).T → (D j).T)
def forecast (j i : ℕ) (t : (D i).T) := pred ((D j).leaf (π j i t))

/-- Equality of the white prefix and Alice-symbol laws, tested against all functions. -/
def Coherent := ∀ j i, j ≤ i → ∀ f : (D j).T → Fin m → ℝ,
  (∑ t, w ((D i).leaf t) * ∑ x, pred ((D i).leaf t) x * f (π j i t) x) =
  ∑ u, w ((D j).leaf u) * ∑ x, pred ((D j).leaf u) x * f u x

theorem affine (hm : 0 < (m:ℝ)) :
    (∑ x, pred P x * (2*r x - ∑ y, (r y)^2)) =
    ∑ x, (2*pred P x*r x - (r x)^2) := by
  have hs : ∑ x, pred P x = 1 := (normalize_law _ hm P.left_pos).2.1
  simp only [mul_sub,sum_sub_distrib]
  rw [← sum_mul,hs,one_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

theorem coherent_gain (hm : 0 < (m:ℝ)) (h : Coherent D π) (j i : ℕ) (hi : j ≤ i) :
    gain (D i) (forecast D π j i) = energy (D j) := by
  have H := h j i hi (fun u x => 2*pred ((D j).leaf u) x -
    ∑ y, (pred ((D j).leaf u) y)^2)
  simp only [affine _ _ hm] at H
  refine H.trans ?_
  unfold energy
  apply sum_congr rfl
  intro u _
  congr 1
  apply sum_congr rfl
  intro x _
  ring

theorem coherent_tight (hm : 0 < (m:ℝ)) (h : Coherent D π) :
    Tight D (forecast D π) := by
  apply tight_of_gain D _ (fun j => energy (D j))
  · intro j
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop j).mono fun i hi =>
      (coherent_gain D π hm h j i hi).symm)
  intro ε hε
  let S := Set.range (fun i => energy (D i))
  have hb : BddAbove S := ⟨1,by rintro _ ⟨i,rfl⟩; exact energy_le _ hm⟩
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_lt_csSup (s := S) (Set.range_nonempty _)
    (sub_lt_self (sSup S) hε)
  refine ⟨j,Eventually.of_forall fun i => ?_⟩
  exact (le_csSup hb (show energy (D i) ∈ S from ⟨i,rfl⟩)).trans
    (sub_lt_iff_lt_add.mp hj).le

variable {B : Type} [Fintype B] (g : A.T → B)
open Classical in
def diagonal (u : B) (x : Fin m) :=
  ∑ t, if g t = u then prob ((A.leaf t).effect x x) else 0

theorem observed (a : B → Fin m → ℝ) :
    prob (decision A.leaf (fun t => a (g t)) univ) =
      ∑ u, ∑ x, mask (a u) x * diagonal A g u x := by
  classical
  unfold prob diagonal
  rw [eval_decision]
  simp only [eval_test,mul_sum,mul_ite,mul_zero]
  symm
  calc
    _ = ∑ u, ∑ t, ∑ x, if g t = u then
        mask (a u) x * contract ((A.leaf t).effect x x) (fun _ => flat (rho xs)) else 0 := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_comm]
      simp

def Secure (δ : ℝ) (d : B → Fin m → ℝ) :=
  ∃ v : B → ℝ, (∀ u, 0 ≤ v u) ∧ (∑ u, v u) = 1 ∧
    (∑ u, ∑ x, |d u x - v u/m|) ≤ δ

theorem retained {δ : ℝ} {d : B → Fin m → ℝ} (hm : 0 < (m:ℝ))
    (a : B → Fin m → ℝ) (ha : ∀ u, (∀ x, 0 ≤ a u x) ∧ ∑ x, a u x = 1)
    (hd : Secure δ d) :
    2/3 - δ ≤ ∑ u, ∑ x, mask (a u) x * d u x := by
  obtain ⟨v,hv,hs,he⟩ := hd
  refine (sub_le_sub_left he (2/3)).trans ?_
  rw [show (2:ℝ)/3 = ∑ u, 2/3*v u by rw [← mul_sum,hs,mul_one],← sum_sub_distrib]
  apply sum_le_sum
  intro u _
  have h := mul_le_mul_of_nonneg_right (keep (a u) (ha u).1 (ha u).2 hm) (hv u)
  refine (sub_le_sub_right h _).trans ?_
  rw [sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rcases bit (a u) x with e|e
  · rw [e,zero_div,zero_mul,zero_mul]
    exact sub_le_self _ (abs_nonneg _)
  · rw [e,one_mul,div_mul_eq_mul_div,one_mul]
    linarith only [neg_le_abs (d u x - v u/m)]

def Approx (δ : ℝ) (g : (i : ℕ) → (D i).T → B) :=
  ∃ d : B → Fin m → ℝ, Secure δ d ∧
    ∀ u x, Tendsto (fun i => diagonal (D i) (g i) u x) atTop (𝓝 (d u x))

theorem actual {δ : ℝ} (hm : 0 < (m:ℝ)) (hδ : δ < 1/24)
    (g : (i : ℕ) → (D i).T → B) (a : B → Fin m → ℝ)
    (ha : ∀ u, (∀ x, 0 ≤ a u x) ∧ ∑ x, a u x = 1)
    (h : Approx D δ g) :
    ∀ᶠ i in atTop, 5/8 ≤ prob (decision (D i).leaf (fun t => a (g i t)) univ) := by
  obtain ⟨d,hd,hc⟩ := h
  have H : Tendsto (fun i => ∑ u, ∑ x, mask (a u) x * diagonal (D i) (g i) u x)
      atTop (𝓝 (∑ u, ∑ x, mask (a u) x * d u x)) :=
    tendsto_finset_sum _ fun u _ => tendsto_finset_sum _ fun x _ =>
      (hc u x).const_mul _
  have z := lt_of_lt_of_le (show (5:ℝ)/8 < 2/3 - δ by linarith) (retained hm a ha hd)
  filter_upwards [H.eventually (lt_mem_nhds z)] with i hi
  rw [observed]
  exact le_of_lt hi

def PrefixKey (xs : List (Step (2*k))) (n m : ℕ) (δ : ℝ) :=
  ∃ (D : ℕ → Stage xs n m) (B : ℕ → Type) (_inst : ∀ j, Fintype (B j))
    (g : (j i : ℕ) → (D i).T → B j) (a : (j : ℕ) → B j → Fin m → ℝ),
    (∀ j u, (∀ x, 0 ≤ a j u x) ∧ ∑ x, a j u x = 1) ∧
    Tight D (fun j i t => a j (g j i t)) ∧
    ∀ j, @Approx k n m xs D (B j) (_inst j) δ (g j)

theorem from_coherent {δ : ℝ} (hm : 0 < (m:ℝ)) (h : Coherent D π)
    (hd : ∀ j, Approx D δ (π j)) : PrefixKey xs n m δ := by
  refine ⟨D,fun j => (D j).T,fun j => (D j).finite,π,
    fun j u => pred ((D j).leaf u),?_,coherent_tight D π hm h,hd⟩
  intro j u
  obtain ⟨a,b,_⟩ := normalize_law _ hm ((D j).leaf u).left_pos
  exact ⟨a,b⟩

theorem extract {δ : ℝ} (hm : 0 < (m:ℝ)) (hδ : δ < 1/24)
    (h : PrefixKey xs n m δ) :
    ∃ Q : Many xs n → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/m := by
  obtain ⟨F,C,inst,g,a,ha,ht,hd⟩ := h
  letI : ∀ j, Fintype (C j) := inst
  obtain ⟨j,hj⟩ := ht (1/2/m/m) (by positivity)
  obtain ⟨i,hi,hi'⟩ := (hj.and (actual F hm hδ (g j) (a j) (ha j) (hd j))).exists
  exact ⟨_,decision_ppt (F i).complete _ univ,hi',test_noise (F i) _ hm hi⟩

def PrefixRate (xs : List (Step (2*k))) (R : ℝ) :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ PrefixKey xs n m δ

theorem reduction {R : ℝ} (h : PrefixRate xs R) : TestRate xs R := by
  intro s hs N
  obtain ⟨n,hn,m,hm,hlog,H⟩ := h s hs (1/48) (by norm_num) N
  obtain ⟨Q,p,a,b⟩ := extract hm (by norm_num : (1:ℝ)/48 < 1/24) H
  exact ⟨n,hn,m,Q,hm,p,hlog,a,b⟩

/-- Convergence tested on all functions of the finite prefix and Alice's key. -/
def Calibrated (g : (i : ℕ) → (D i).T → B) (v : B → ℝ) (a : B → Fin m → ℝ) :=
  ∀ f : B → Fin m → ℝ, Tendsto (fun i =>
    ∑ t, w ((D i).leaf t) * ∑ x, pred ((D i).leaf t) x * f (g i t) x)
    atTop (𝓝 (∑ u, v u * ∑ x, a u x * f u x))

def potential (v : B → ℝ) (a : B → Fin m → ℝ) :=
  ∑ u, v u * ∑ x, (a u x)^2

theorem calibrated_gain (hm : 0 < (m:ℝ)) (g : (i : ℕ) → (D i).T → B)
    (v : B → ℝ) (a : B → Fin m → ℝ) (ha : ∀ u, ∑ x, a u x = 1)
    (hc : Calibrated D g v a) :
    Tendsto (fun i => gain (D i) (fun t => a (g i t))) atTop (𝓝 (potential v a)) := by
  have H := hc (fun u x => 2*a u x - ∑ y, (a u y)^2)
  have e (u : B) : (∑ x, a u x * (2*a u x - ∑ y, (a u y)^2)) = ∑ x, (a u x)^2 := by
    simp only [mul_sub,sum_sub_distrib]
    rw [← sum_mul,ha,one_mul,sub_eq_iff_eq_add,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  simp only [affine _ _ hm,e] at H
  exact H

theorem no_escape {δ : ℝ} (hm : 0 < (m:ℝ)) (C : ℕ → Type) [inst : ∀ j, Fintype (C j)]
    (g : (j i : ℕ) → (D i).T → C j)
    (v : (j : ℕ) → C j → ℝ) (a : (j : ℕ) → C j → Fin m → ℝ)
    (ha : ∀ j u, (∀ x, 0 ≤ a j u x) ∧ ∑ x, a j u x = 1)
    (hc : ∀ j, Calibrated D (g j) (v j) (a j))
    (he : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ i in atTop, energy (D i) ≤ potential (v j) (a j) + ε)
    (hd : ∀ j, Approx D δ (g j)) : PrefixKey xs n m δ :=
  ⟨D,C,inst,g,a,ha,tight_of_gain D _ _ (fun j =>
    calibrated_gain D hm (g j) (v j) (a j) (fun u => (ha j u).2) (hc j)) he,hd⟩

open Stopping
def envelope (xs : List (Step (2*k))) :=
  sSup (insert 0 {R | GeneralRate xs false R ∨ PrefixRate xs R})

theorem fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      generalCapacity xs false ≤ envelope xs ∧ envelope xs ≤ U (qdim k) θ ∧
      ∀ bell, Stopping.initial xs bell = k*Real.log 2 ∧
        f*k < (Stopping.initial xs bell - envelope xs) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  have ht : θ < 1 := by linarith
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ h ht
  let S := insert 0 {R | GeneralRate ys false R ∨ PrefixRate ys R}
  have ub : ∀ x ∈ S, x ≤ U (qdim k) θ := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hr
    · exact upper_nonneg k θ ht
    exact b x (Or.elim hr general_reduction reduction)
  have hu : envelope ys ≤ U (qdim k) θ := csSup_le (Set.insert_nonempty _ _) ub
  refine ⟨ys,l,d,discard ys,?_,hu,?_⟩
  · apply csSup_le (Set.insert_nonempty _ _)
    intro x hx
    exact le_csSup (show BddAbove S from ⟨_,ub⟩)
      (Set.insert_subset_insert (fun _ r => Or.inl r) hx)
  intro bell
  refine ⟨Stopping.flag_capacity _ _,?_⟩
  rw [Stopping.flag_capacity]
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ hu

theorem gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      generalCapacity xs false ≤ envelope xs ∧
      ∀ bell, Stopping.initial xs bell = k*Real.log 2 ∧
        C < (Stopping.initial xs bell - envelope xs) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,u,_,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,u,?_⟩
  intro bell
  obtain ⟨a,l⟩ := g bell
  refine ⟨a,lt_trans ?_ l⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]

end Lockability.Instrument.Prefix

namespace Lockability.Instrument.Sequential
open Prefix
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {k n m : ℕ} {xs : List (Step (2*k))}
variable (A : Stage xs n m)

def mean (f : A.T → Fin m → ℝ) :=
  ∑ t, w (A.leaf t) * ∑ x, pred (A.leaf t) x * f t x

def scoreFn (r : Fin m → ℝ) (x : Fin m) := 2*r x - ∑ y, (r y)^2

theorem mean_score (hm : 0 < (m:ℝ)) (R : A.T → Fin m → ℝ) :
    mean A (fun t => scoreFn (R t)) = gain A R := by
  simp only [mean,scoreFn,Prefix.affine _ _ hm,gain]

theorem own_score (hm : 0 < (m:ℝ)) :
    mean A (fun t => scoreFn (pred (A.leaf t))) = energy A := by
  rw [mean_score A hm]
  have H := decomposition A (fun t => pred (A.leaf t))
  simp only [risk,loss,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero,mul_zero] at H
  exact (sub_eq_zero.mp H.symm).symm

theorem score_bound (hm : 0 < (m:ℝ)) (t : A.T) (x : Fin m) :
    |scoreFn (pred (A.leaf t)) x| ≤ 2 := by
  obtain ⟨hp,hs,_⟩ := normalize_law _ hm (A.leaf t).left_pos
  have hu (y : Fin m) : pred (A.leaf t) y ≤ 1 :=
    (single_le_sum (f := pred (A.leaf t)) (fun i _ => hp i) (mem_univ y)).trans hs.le
  have h : ∑ y, (pred (A.leaf t) y)^2 ≤ 1 := by
    refine le_trans ?_ hs.le
    apply sum_le_sum
    intro y _
    rw [sq]
    exact mul_le_of_le_one_right (hp y) (hu y)
  have z : 0 ≤ ∑ y, (pred (A.leaf t) y)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ pred (A.leaf t) x := hp x
  unfold scoreFn
  rw [abs_le]
  constructor <;> linarith [hu x]

variable (D : ℕ → Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T)

/-- Uniform stability on late intervals, tested on the older record. -/
def Stable := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ i ≥ j,
  ∀ f : (D j).T → Fin m → ℝ, (∀ u x, |f u x| ≤ 2) →
    mean (D j) f ≤ mean (D i) (fun t => f (π j i t)) + ε

theorem stable_tight (hm : 0 < (m:ℝ)) (h : Stable D π) :
    Tight D (forecast D π) := by
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/2) (by positivity)
  let S := (fun i => energy (D i)) '' Set.Ici N
  have hb : BddAbove S := ⟨1,by rintro _ ⟨i,_,rfl⟩; exact energy_le _ hm⟩
  have hn : S.Nonempty := ⟨_,N,Set.mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨_,⟨j,hj,rfl⟩,hE⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup S) (show 0 < ε/2 by positivity))
  refine ⟨j,?_⟩
  filter_upwards [eventually_ge_atTop j] with i hi
  have hu := le_csSup hb (show energy (D i) ∈ S from ⟨i,le_trans hj hi,rfl⟩)
  have ht := hN j hj i hi _ (score_bound (D j) hm)
  rw [own_score _ hm] at ht
  change energy (D j) ≤ mean (D i) (fun t => scoreFn (forecast D π j i t)) + _ at ht
  rw [mean_score _ hm] at ht
  rw [decomposition]
  linarith

theorem stable_key {δ : ℝ} (hm : 0 < (m:ℝ)) (h : Stable D π)
    (hd : ∀ j, Approx D δ (π j)) : PrefixKey xs n m δ := by
  refine ⟨D,fun j => (D j).T,fun j => (D j).finite,π,
    fun j u => pred ((D j).leaf u),?_,stable_tight D π hm h,hd⟩
  intro j u
  obtain ⟨a,b,_⟩ := normalize_law _ hm ((D j).leaf u).left_pos
  exact ⟨a,b⟩

def joint (P : Terminal xs n m) (x : Fin m) :=
  P.leftWeight x * ∑ y, P.rightWeight y

theorem white_joint (hm : 0 < (m:ℝ)) (P : Terminal xs n m) (x : Fin m) :
    w P * pred P x = joint P x := by
  obtain ⟨_,_,he⟩ := normalize_law _ hm P.left_pos
  unfold w b pred joint
  rw [← mul_sum,mul_right_comm,he]

variable (B : Stage xs n m) (g : B.T → A.T)
open Classical in
def pushed (u : A.T) (x : Fin m) :=
  ∑ t, if g t = u then joint (B.leaf t) x else 0

def drift := ∑ u, ∑ x, |joint (A.leaf u) x - pushed A B g u x|

theorem mean_push (hm : 0 < (m:ℝ)) (f : A.T → Fin m → ℝ) :
    mean B (fun t => f (g t)) = ∑ u, ∑ x, pushed A B g u x * f u x := by
  classical
  unfold mean pushed
  simp only [mul_sum,← mul_assoc,white_joint hm,sum_mul,ite_mul,zero_mul]
  symm
  calc
    _ = ∑ u, ∑ t, ∑ x, if g t = u then joint (B.leaf t) x * f u x else 0 := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_comm]
      simp

theorem one_step (hm : 0 < (m:ℝ)) (f : A.T → Fin m → ℝ)
    (hf : ∀ u x, |f u x| ≤ 2) :
    mean A f ≤ mean B (fun t => f (g t)) + 2*drift A B g := by
  rw [mean_push A B g hm,add_comm,← sub_le_iff_le_add]
  unfold mean drift
  simp only [mul_sum,← mul_assoc,white_joint hm,← sum_sub_distrib]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro x _
  rw [← sub_mul,mul_comm (2:ℝ)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf u x) (abs_nonneg _)

def Linked := (∀ j t, π j j t = t) ∧
  ∀ j i, j ≤ i → ∀ t, π j (i+1) t = π j i (π i (i+1) t)

def cost (i : ℕ) := 2*drift (D i) (D (i+1)) (π i (i+1))
def spent (i : ℕ) := ∑ l ∈ range i, cost D π l

theorem telescoping (hm : 0 < (m:ℝ)) (h : Linked D π)
    (j i : ℕ) (hi : j ≤ i) (f : (D j).T → Fin m → ℝ)
    (hf : ∀ u x, |f u x| ≤ 2) :
    mean (D j) f + spent D π j ≤ mean (D i) (fun t => f (π j i t)) + spent D π i := by
  induction i, hi using Nat.le_induction with
  | base => simp only [h.1,le_refl]
  | succ i hi ih =>
    have b := one_step (D i) (D (i+1)) (π i (i+1)) hm
      (fun t => f (π j i t)) (fun t => hf _)
    have e : spent D π (i+1) = spent D π i + cost D π i := sum_range_succ _ _
    rw [e]
    simp only [h.2 j i hi]
    unfold cost
    linarith only [ih,b]

theorem summable_stable (hm : 0 < (m:ℝ)) (h : Linked D π)
    (hs : Summable (cost D π)) : Stable D π := by
  intro ε hε
  have H : Tendsto (spent D π) atTop (𝓝 (∑' i, cost D π i)) :=
    hs.hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp H.cauchySeq ε hε
  refine ⟨N,?_⟩
  intro j hj i hi f hf
  have b := hN j hj i (hj.trans hi)
  rw [Real.dist_eq] at b
  linarith [telescoping D π hm h j i hi f hf,(abs_lt.mp b).1,(abs_lt.mp b).2]

theorem sequential_test {δ : ℝ} (hm : 0 < (m:ℝ)) (hδ : δ < 1/24)
    (h : Linked D π) (hs : Summable (cost D π))
    (hd : ∀ j, Approx D δ (π j)) :
    ∃ Q : Many xs n → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/m :=
  Prefix.extract hm hδ (stable_key D π hm (summable_stable D π hm h hs) hd)

open Classical in
def AliceStep (u : A.T) :=
  (∀ t, g t = u → (∑ y, (B.leaf t).rightWeight y) = ∑ y, (A.leaf u).rightWeight y) ∧
  ∀ x, (∑ t, if g t = u then (B.leaf t).leftWeight x else 0) = (A.leaf u).leftWeight x

open Classical in
def BobStep (u : A.T) :=
  (∀ t, g t = u → ∀ x, (B.leaf t).leftWeight x = (A.leaf u).leftWeight x) ∧
  (∑ t, if g t = u then ∑ y, (B.leaf t).rightWeight y else 0) =
    ∑ y, (A.leaf u).rightWeight y

theorem conserved (u : A.T) (h : AliceStep A B g u ∨ BobStep A B g u) (x : Fin m) :
    pushed A B g u x = joint (A.leaf u) x := by
  classical
  unfold pushed joint
  rcases h with ⟨hr,hl⟩ | ⟨hl,hr⟩
  · rw [← hl x,sum_mul]
    apply sum_congr rfl
    intro t _
    by_cases e : g t = u
    · simp only [e,if_true,hr t e]
    · simp [e]
  · rw [← hr,mul_sum]
    apply sum_congr rfl
    intro t _
    by_cases e : g t = u
    · simp only [e,if_true,hl t e x]
    · simp [e]

theorem zero_drift (h : ∀ u, AliceStep A B g u ∨ BobStep A B g u) :
    drift A B g = 0 := by
  have e (u : A.T) := conserved A B g u (h u)
  simp only [drift,e,sub_self,abs_zero,sum_const_zero]

theorem local_test {δ : ℝ} (hm : 0 < (m:ℝ)) (hδ : δ < 1/24)
    (h : Linked D π)
    (hl : ∀ i u, AliceStep (D i) (D (i+1)) (π i (i+1)) u ∨
      BobStep (D i) (D (i+1)) (π i (i+1)) u)
    (hd : ∀ j, Approx D δ (π j)) :
    ∃ Q : Many xs n → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/m := by
  apply sequential_test D π hm hδ h _ hd
  have e (i : ℕ) : cost D π i = 0 := by
    rw [cost,zero_drift _ _ _ (hl i),mul_zero]
  rw [show cost D π = fun _ => 0 from funext e]
  exact summable_zero

/-- A coupling on the old record, older key and later key.
No one-step summability or common infinite probability space is required. -/
def Coupled (ε : ℝ) :=
  ∃ c : A.T → Fin m → Fin m → ℝ, (∀ u x y, 0 ≤ c u x y) ∧
    (∀ f : A.T → Fin m → ℝ, mean A f = ∑ u, ∑ x, ∑ y, c u x y * f u x) ∧
    (∀ f : A.T → Fin m → ℝ, mean B (fun t => f (g t)) =
      ∑ u, ∑ x, ∑ y, c u x y * f u y) ∧
    (∑ u, ∑ x, ∑ y, if x = y then 0 else c u x y) ≤ ε

theorem coupling_bound {ε : ℝ} (h : Coupled A B g ε) (f : A.T → Fin m → ℝ)
    (hf : ∀ u x, |f u x| ≤ 2) :
    mean A f ≤ mean B (fun t => f (g t)) + 4*ε := by
  obtain ⟨c,hc,ha,hb,he⟩ := h
  rw [ha f,hb f,add_comm,← sub_le_iff_le_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases h : x = y
  · simp [h]
  rw [if_neg h,← mul_sub,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hc u x y)
  linarith [(abs_le.mp (hf u x)).2,(abs_le.mp (hf u y)).1]

def CauchyKeys := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ i ≥ j,
  Coupled (D j) (D i) (π j i) ε

theorem coupling_stable (h : CauchyKeys D π) : Stable D π := by
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/4) (by positivity)
  refine ⟨N,?_⟩
  intro j hj i hi f hf
  linarith only [coupling_bound _ _ _ (hN j hj i hi) f hf]

theorem coupling_test {δ : ℝ} (hm : 0 < (m:ℝ)) (hδ : δ < 1/24)
    (h : CauchyKeys D π) (hd : ∀ j, Approx D δ (π j)) :
    ∃ Q : Many xs n → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/m :=
  Prefix.extract hm hδ (stable_key D π hm (coupling_stable D π h) hd)

section Operations
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  {F : I → Type} [∀ i, Fintype (F i)] {p : ℕ}

def tr (L : Loc X) := ∑ a, (L a a).re

theorem tr_sum (S : Finset I) (L : I → Loc X) :
    tr (∑ i ∈ S, L i) = ∑ i ∈ S, tr (L i) := by
  simp only [tr,sum_apply,Complex.re_sum]
  rw [sum_comm]

def part (K : Final X m p) (x : Fin m) : Op X (Fin p) := fun a j => K a (x,j)

theorem tr_part (K : Final X m p) (x : Fin m) :
    tr (gram (part K x)) = ∑ a, ∑ j, mag2 (rows K x j a) := by
  simp only [tr,gram,Complex.re_sum,part,mag2,rows]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re,sq]

theorem tr_full (K : Final X m p) :
    tr (gram K) = ∑ x, ∑ a, ∑ j, mag2 (rows K x j a) := by
  simp_rw [← tr_part K]
  simp only [tr,gram,Complex.re_sum,part,Fintype.sum_prod_type]
  rw [sum_comm]

/-- A complete instrument on a finite fibre, allowing outcome-dependent
private dimensions. The readout of the parent map is refined by composition. -/
def Refines (K : Op X Y) (S : Finset I) (H : (i : I) → Op X (F i)) :=
  ∃ J : (i : I) → Op Y (F i), (∑ i ∈ S, gram (J i)) = identLoc ∧
    ∀ i ∈ S, H i = chain K (J i)

omit [Fintype X] in
theorem gram_refines {K : Op X Y} {S : Finset I} {H : (i : I) → Op X (F i)}
    (h : Refines K S H) : (∑ i ∈ S, gram (H i)) = gram K := by
  obtain ⟨J,he,hJ⟩ := h
  calc
    _ = ∑ i ∈ S, back K (gram (J i)) := by
      apply sum_congr rfl
      intro i hi
      rw [hJ i hi,chain_gram]
    _ = back K (∑ i ∈ S, gram (J i)) := by
      funext a b
      simp only [back,sum_apply,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = _ := by rw [he,back_id]

theorem tr_refines {K : Op X Y} {S : Finset I} {H : (i : I) → Op X (F i)}
    (h : Refines K S H) : (∑ i ∈ S, tr (gram (H i))) = tr (gram K) := by
  rw [← tr_sum,gram_refines h]
end Operations

theorem tr_left (P : Terminal xs n m) (x : Fin m) :
    P.leftWeight x = (1/dimN xs)^n * tr (gram (part P.L x)) := by
  rw [tr_part]; rfl

theorem tr_right (P : Terminal xs n m) :
    (∑ y, P.rightWeight y) = tr (gram P.R) := by
  rw [tr_full]; rfl

open Classical in
def children (u : A.T) := univ.filter (fun t => g t = u)

/-- A public sender may depend on the old history. Alice can condition
her instrument on the retained symbol. Bob may replace his whole output. -/
def Local (u : A.T) :=
  ((∀ t, g t = u → gram (B.leaf t).R = gram (A.leaf u).R) ∧
    ∀ x, Refines (part (A.leaf u).L x) (children A B g u)
      (fun t => part (B.leaf t).L x)) ∨
  ((∀ t, g t = u → ∀ x, gram (part (B.leaf t).L x) = gram (part (A.leaf u).L x)) ∧
    Refines (A.leaf u).R (children A B g u) (fun t => (B.leaf t).R))

theorem local_step (u : A.T) (h : Local A B g u) :
    AliceStep A B g u ∨ BobStep A B g u := by
  classical
  rcases h with ⟨hr,hl⟩|⟨hl,hr⟩
  · left
    constructor
    · intro t ht
      rw [tr_right,tr_right,hr t ht]
    intro x
    rw [← sum_filter]
    simp only [tr_left,← mul_sum]
    exact congrArg (fun z => (1/dimN xs)^n * z) (tr_refines (hl x))
  · right
    constructor
    · intro t ht x
      rw [tr_left,tr_left,hl t ht x]
    rw [← sum_filter]
    simp only [tr_right]
    exact tr_refines hr

theorem instrument_test {δ : ℝ} (hm : 0 < (m:ℝ)) (hδ : δ < 1/24)
    (h : Linked D π)
    (hl : ∀ i u, Local (D i) (D (i+1)) (π i (i+1)) u)
    (hd : ∀ j, Approx D δ (π j)) :
    ∃ Q : Many xs n → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/m :=
  local_test D π hm hδ h (fun i u => local_step _ _ _ u (hl i u)) hd

end Lockability.Instrument.Sequential

namespace Lockability.Instrument.Readout
open Prefix
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {k n m : ℕ} {xs : List (Step (2*k))}

/-- Only the indicated events need exact probabilities. An outer probability
on all sets gives the two inequalities below. -/
structure Events (Ω : Type) where
  p : Set Ω → ℝ
  mono : ∀ {A B}, A ⊆ B → p A ≤ p B
  union : ∀ A B, p (A ∪ B) ≤ p A + p B

variable {Ω : Type} (μ : Events Ω)
variable (D : ℕ → Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T)

def hit {B : Type} (U : Ω → B) (X Y : Ω → Fin m) (f : B → Fin m → ℝ) :=
  {ω | X ω = Y ω ∧ f (U ω) (X ω) = 1}

/-- Joint realization on the actual input only. R is the full public
record of the given stage. The diagonal event law covers all binary masks. -/
structure Paths where
  R : (i : ℕ) → Ω → (D i).T
  X : ℕ → Ω → Fin m
  Y : ℕ → Ω → Fin m
  link : ∀ j i, j ≤ i → ∀ ω, π j i (R i ω) = R j ω
  law : ∀ i (f : (D i).T → Fin m → ℝ), (∀ t x, f t x = 0 ∨ f t x = 1) →
    μ.p (hit (R i) (X i) (Y i) f) =
      ∑ t, ∑ x, f t x * prob (((D i).leaf t).effect x x)
  complement : ∀ i, μ.p {ω | X i ω ≠ Y i ω} = 1 - μ.p {ω | X i ω = Y i ω}

variable (W : Paths μ D π)

theorem grouped (j i : ℕ) (hi : j ≤ i) (f : (D j).T → Fin m → ℝ)
    (hf : ∀ t x, f t x = 0 ∨ f t x = 1) :
    μ.p (hit (W.R j) (W.X i) (W.Y i) f) =
      ∑ u, ∑ x, f u x * Prefix.diagonal (D i) (π j i) u x := by
  classical
  have h := W.law i (fun t => f (π j i t)) (fun t => hf _)
  have e : hit (W.R i) (W.X i) (W.Y i) (fun t => f (π j i t)) =
      hit (W.R j) (W.X i) (W.Y i) f := by
    ext ω
    simp only [hit,Set.mem_setOf_eq,W.link j i hi]
  rw [e] at h
  refine h.trans ?_
  simp only [Prefix.diagonal,mul_sum,mul_ite,mul_zero]
  symm
  calc
    _ = ∑ u, ∑ t, ∑ x, if π j i t = u then
        f u x * prob (((D i).leaf t).effect x x) else 0 := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_comm]
      simp

theorem limit_hit {δ a : ℝ} (j : ℕ) (h : Approx D δ (π j))
    (f : (D j).T → Fin m → ℝ) (hf : ∀ t x, f t x = 0 ∨ f t x = 1)
    (hk : ∀ t, a ≤ ∑ x, f t x / m)
    {b : ℝ} (hb : b < a - δ) :
    ∀ᶠ i in atTop, b ≤ μ.p (hit (W.R j) (W.X i) (W.Y i) f) := by
  obtain ⟨d,⟨v,hv,hs,he⟩,hc⟩ := h
  have H : Tendsto (fun i => ∑ u, ∑ x, f u x * Prefix.diagonal (D i) (π j i) u x)
      atTop (𝓝 (∑ u, ∑ x, f u x * d u x)) :=
    tendsto_finset_sum _ fun u _ => tendsto_finset_sum _ fun x _ =>
      (hc u x).const_mul _
  have z : a - δ ≤ ∑ u, ∑ x, f u x * d u x := by
    refine (sub_le_sub_left he a).trans ?_
    rw [show a = ∑ u, a*v u by rw [← mul_sum,hs,mul_one],← sum_sub_distrib]
    apply sum_le_sum
    intro u _
    refine (sub_le_sub_right (mul_le_mul_of_nonneg_right (hk u) (hv u)) _).trans ?_
    rw [sum_mul,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    rcases hf u x with e|e
    · rw [e,zero_div,zero_mul,zero_mul]
      exact sub_le_self _ (abs_nonneg _)
    · rw [e,one_mul,div_mul_eq_mul_div,one_mul]
      linarith only [neg_le_abs (d u x - v u/m)]
  filter_upwards [H.eventually (lt_mem_nhds (hb.trans_le z)),eventually_ge_atTop j] with i h' hi
  rw [grouped μ D π W j i hi f hf]
  exact le_of_lt h'

theorem eventually_correct {δ ε : ℝ} (hm : 0 < (m:ℝ)) (h : Approx D δ (π 0))
    (he : 0 < ε) :
    ∀ᶠ j in atTop, μ.p {ω | W.X j ω ≠ W.Y j ω} ≤ δ + ε := by
  have hk (_t : (D 0).T) : (1:ℝ) ≤ ∑ _x : Fin m, (1:ℝ) / m := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_self hm.ne']
  filter_upwards [limit_hit μ D π W 0 h (fun _ _ => 1) (fun _ _ => Or.inr rfl)
    hk (show 1-δ-ε < 1-δ by linarith)] with i hi
  simp only [hit,and_true] at hi
  rw [W.complement]
  linarith

theorem compare (j i : ℕ) (f : (D j).T → Fin m → ℝ) :
    μ.p (hit (W.R j) (W.X i) (W.Y i) f) ≤
    μ.p (hit (W.R j) (W.X j) (W.Y j) f) +
    (μ.p {ω | W.X j ω ≠ W.X i ω} + μ.p {ω | W.X j ω ≠ W.Y j ω}) := by
  refine le_trans (μ.mono ?_) ((μ.union _ _).trans (add_le_add le_rfl (μ.union _ _)))
  intro ω h
  rcases h with ⟨_,hf⟩
  by_cases e : W.X j ω = W.X i ω
  · by_cases c : W.X j ω = W.Y j ω
    · exact Or.inl ⟨c,by rw [e]; exact hf⟩
    · exact Or.inr (Or.inr c)
  · exact Or.inr (Or.inl e)

def gate (j : ℕ) (t : (D j).T) := ((D j).leaf t).pass

theorem test_hit (j : ℕ) :
    μ.p (hit (W.R j) (W.X j) (W.Y j) (gate D j)) =
      prob (prefixTest (D j).leaf univ) := by
  rw [W.law j (gate D j) (fun t => ((D j).leaf t).pass_bit)]
  unfold prob
  rw [eval_prefix]
  simp only [Terminal.eval_test,gate]

/-- A key defined on the same actual-input paths, in probability. -/
def Converges (X : ℕ → Ω → Fin m) (Z : Ω → Fin m) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, μ.p {ω | X i ω ≠ Z ω} ≤ ε

def Cauchy (X : ℕ → Ω → Fin m) :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ i ≥ j, μ.p {ω | X j ω ≠ X i ω} ≤ ε

theorem cauchy_of_limit {X : ℕ → Ω → Fin m} {Z : Ω → Fin m}
    (h : Converges μ X Z) : Cauchy μ X := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (ε/2) (by positivity))
  refine ⟨N,?_⟩
  intro j hj i hi
  have b := (μ.union _ _).trans (add_le_add (hN j hj) (hN i (hj.trans hi)))
  refine (μ.mono ?_).trans (b.trans (by linarith))
  intro ω hω
  by_cases e : X j ω = Z ω
  · exact Or.inr (fun g => hω (e.trans (Eq.symm g)))
  · exact Or.inl e

include W in
theorem actual_bound {δ ε : ℝ} (hm : 0 < (m:ℝ)) (he : 0 < ε)
    (hd : ∀ j, Approx D δ (π j)) (hx : Cauchy μ W.X) :
    ∀ᶠ j in atTop, 3/4 - 2*δ - ε ≤ prob (prefixTest (D j).leaf univ) := by
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨N,hN⟩ := hx (ε/3) h3
  filter_upwards [eventually_ge_atTop N,eventually_correct μ D π W hm (hd 0) h3] with j hj hj'
  have g := limit_hit μ D π W j (hd j) (gate D j)
    (fun t => ((D j).leaf t).pass_bit) (fun t => ((D j).leaf t).keep hm)
    (show 3/4-δ-ε/3 < 3/4-δ by linarith)
  obtain ⟨i,hg,hi⟩ := (g.and (eventually_ge_atTop j)).exists
  have c := compare μ D π W j i (gate D j)
  rw [test_hit μ D π W j] at c
  linarith only [c,hg,hN j hj i hi,hj']

theorem limit_test {δ : ℝ} (hm : 0 < (m:ℝ)) (hδ : δ < 1/16)
    (hd : ∀ j, Approx D δ (π j)) {Z : Ω → Fin m} (hx : Converges μ W.X Z) :
    ∃ Q : Many xs n → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/m := by
  obtain ⟨j,hj⟩ := (actual_bound μ D π W hm (show 0 < 1/8-2*δ by linarith) hd
    (cauchy_of_limit μ hx)).exists
  exact ⟨_,prefix_ppt (D j).complete univ,by linarith only [hj],
    prefix_noise (D j).complete univ hm⟩

/-- The two properties of a finite measure needed for the almost-sure route.
The event class may be a sigma algebra, with outer probability elsewhere. -/
structure Regular (meas : Set Ω → Prop) : Prop where
  unions : ∀ E : ℕ → Set Ω, (∀ i, meas (E i)) → meas (⋃ i, E i)
  above : ∀ E : ℕ → Set Ω, (∀ i, meas (E i)) → Antitone E →
    Tendsto (fun i => μ.p (E i)) atTop (𝓝 (μ.p (⋂ i, E i)))

def errors (X : ℕ → Ω → Fin m) (Z : Ω → Fin m) (j : ℕ) :=
  ⋃ i : ℕ, {ω | X (j+i) ω ≠ Z ω}

theorem limit_of_as {meas : Set Ω → Prop} (h : Regular μ meas)
    {X : ℕ → Ω → Fin m} {Z : Ω → Fin m}
    (he : ∀ i, meas {ω | X i ω ≠ Z ω})
    (ha : μ.p {ω | ¬ ∀ᶠ i in atTop, X i ω = Z ω} = 0) :
    Converges μ X Z := by
  have hm (j : ℕ) : meas (errors X Z j) := h.unions _ (fun i => he (j+i))
  have hd : Antitone (errors X Z) := by
    intro j i hji ω hw
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hw
    apply Set.mem_iUnion.mpr
    exact ⟨i+l-j,by rw [Nat.add_sub_of_le (by omega : j ≤ i+l)]; exact hl⟩
  have hn : μ.p (⋂ i, errors X Z i) ≤ 0 := by
    refine le_trans (μ.mono ?_) ha.le
    intro ω hw heq
    obtain ⟨j,hj⟩ := eventually_atTop.mp heq
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hw j)
    exact hl (hj (j+l) (by omega))
  intro ε hε
  filter_upwards [(h.above _ hm hd).eventually (gt_mem_nhds (hn.trans_lt hε))] with i hi
  refine le_trans (μ.mono ?_) (le_of_lt hi)
  intro ω hw
  exact Set.mem_iUnion.mpr ⟨0,hw⟩

def PathKey (xs : List (Step (2*k))) (n m : ℕ) (δ : ℝ) :=
  ∃ (Ω : Type) (μ : Events Ω) (D : ℕ → Stage xs n m)
    (π : (j i : ℕ) → (D i).T → (D j).T) (W : Paths μ D π),
    (∀ j, Approx D δ (π j)) ∧ Cauchy μ W.X

def PathRate (xs : List (Step (2*k))) (R : ℝ) :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ PathKey xs n m δ

theorem path_reduction {R : ℝ} (h : PathRate xs R) : TestRate xs R := by
  intro s hs N
  obtain ⟨n,hn,m,hm,hlog,Ω,P,F,g,V,hd,hx⟩ := h s hs (1/32) (by norm_num) N
  obtain ⟨j,hj⟩ := (actual_bound P F g V hm (show (0:ℝ) < 1/16 by norm_num) hd hx).exists
  exact ⟨n,hn,m,prefixTest (F j).leaf univ,hm,prefix_ppt (F j).complete univ,
    hlog,by linarith only [hj],prefix_noise (F j).complete univ hm⟩

open Stopping
def expanded (xs : List (Step (2*k))) :=
  sSup (insert 0 {R | (GeneralRate xs false R ∨ PrefixRate xs R) ∨ PathRate xs R})

theorem path_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      Prefix.envelope xs ≤ expanded xs ∧ expanded xs ≤ U (qdim k) θ ∧
      ∀ bell, Stopping.initial xs bell = k*Real.log 2 ∧
        f*k < (Stopping.initial xs bell - expanded xs) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  have ht : θ < 1 := by linarith
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ h ht
  let S := insert 0 {R | (GeneralRate ys false R ∨ PrefixRate ys R) ∨ PathRate ys R}
  have ub : ∀ x ∈ S, x ≤ U (qdim k) θ := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hr
    · exact upper_nonneg k θ ht
    exact b x (Or.elim hr (fun r => Or.elim r general_reduction Prefix.reduction) path_reduction)
  have hu : expanded ys ≤ U (qdim k) θ := csSup_le (Set.insert_nonempty _ _) ub
  refine ⟨ys,l,d,discard ys,?_,hu,?_⟩
  · apply csSup_le (Set.insert_nonempty _ _)
    intro x hx
    exact le_csSup (show BddAbove S from ⟨_,ub⟩)
      (Set.insert_subset_insert (fun _ r => Or.inl r) hx)
  intro bell
  refine ⟨Stopping.flag_capacity _ _,?_⟩
  rw [Stopping.flag_capacity]
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ hu

theorem path_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      Prefix.envelope xs ≤ expanded xs ∧
      ∀ bell, Stopping.initial xs bell = k*Real.log 2 ∧
        C < (Stopping.initial xs bell - expanded xs) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := path_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,u,_,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,u,?_⟩
  intro bell
  obtain ⟨a,l⟩ := g bell
  refine ⟨a,lt_trans ?_ l⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]

end Lockability.Instrument.Readout

namespace Lockability.Instrument.Effects
open Prefix
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {k n m : ℕ} {xs : List (Step (2*k))}
variable (A : Stage xs n m)

def Bit (f : A.T → Fin m → ℝ) := ∀ t x, f t x = 0 ∨ f t x = 1

def hit (f : A.T → Fin m → ℝ) :=
  ∑ t, ∑ x, f t x * prob ((A.leaf t).effect x x)

def target (v : A.T → ℝ) (f : A.T → Fin m → ℝ) :=
  ∑ t, ∑ x, f t x * (v t / m)

def deficit (v : A.T → ℝ) (t : A.T) (x : Fin m) : ℝ :=
  if prob ((A.leaf t).effect x x) < v t/m then 1 else 0

theorem deficit_bit (v : A.T → ℝ) : Bit A (deficit A v) := by
  intro t x
  unfold deficit
  split <;> simp

theorem pos (P : Terminal xs n m) (x y : Fin m) : 0 ≤ prob (P.effect x y) :=
  P.direct x y _ (fun _ => flat_pos (rho_valid xs))

theorem row_dist (v : A.T → ℝ) (t : A.T) (x : Fin m) :
    (∑ y, |prob ((A.leaf t).effect x y) - (if x=y then v t/m else 0)|) =
      (∑ y, prob ((A.leaf t).effect x y)) - v t/m +
      2*(deficit A v t x * (v t/m) - deficit A v t x * prob ((A.leaf t).effect x x)) := by
  let p := fun y => prob ((A.leaf t).effect x y)
  let c := -(v t/m) + 2*(deficit A v t x * (v t/m) - deficit A v t x * p x)
  have e (y : Fin m) : |p y - (if x=y then v t/m else 0)| = p y + if x=y then c else 0 := by
    by_cases h : x = y
    · subst y
      simp only [if_true,c,p,deficit]
      split
      · next h => rw [abs_of_neg (sub_neg.mpr h)]; ring
      · next h => rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]; ring
    · simp [h,p,abs_of_nonneg (pos _ _ _)]
  change (∑ y, |p y - (if x=y then v t/m else 0)|) = _
  simp only [e,sum_add_distrib,Finset.sum_ite_eq,mem_univ,if_true,c,p]
  ring

theorem total_dist (hm : 0 < (m:ℝ)) (v : A.T → ℝ) (hs : ∑ t, v t = 1) :
    (∑ t, (A.leaf t).dist (v t)) = 2*(target A v (deficit A v) - hit A (deficit A v)) := by
  have h (t : A.T) : (∑ x, ∑ y, prob ((A.leaf t).effect x y)) = (A.leaf t).mass := by
    unfold Terminal.mass prob
    rw [Terminal.eval_total]
  have z (t : A.T) : (∑ _ : Fin m, v t / m) = v t := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm.ne']
  have H : ∑ t, (A.leaf t).mass = 1 := (hasSum_fintype _).unique (series_mass A.complete)
  simp only [Terminal.dist,row_dist,sum_add_distrib,sum_sub_distrib,← mul_sum,h,z,H,hs,
    sub_self,zero_add,target,hit]

theorem pass (hm : 0 < (m:ℝ)) (v : A.T → ℝ) (hv : ∀ t, 0 ≤ v t)
    (hs : ∑ t, v t = 1) {b : ℝ}
    (hd : target A v (deficit A v) ≤ hit A (deficit A v) + b) :
    SeriesPass A.leaf false b := by
  refine ⟨v,hv,?_,?_⟩
  · rw [← hs]; exact hasSum_fintype _
  intro S
  have h : (∑ t ∈ S, (A.leaf t).dist (v t)) ≤ ∑ t, (A.leaf t).dist (v t) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  rw [total_dist A hm v hs] at h
  linarith

variable (D : ℕ → Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T)

theorem grouped (j i : ℕ) (f : (D j).T → Fin m → ℝ) :
    hit (D i) (fun t => f (π j i t)) =
      ∑ u, ∑ x, f u x * Prefix.diagonal (D i) (π j i) u x := by
  classical
  simp only [hit,Prefix.diagonal,mul_sum,mul_ite,mul_zero]
  symm
  calc
    _ = ∑ u, ∑ t, ∑ x, if π j i t = u then
        f u x * prob (((D i).leaf t).effect x x) else 0 := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_comm]
      simp

theorem lower {δ ε : ℝ} (j : ℕ) (h : Approx D δ (π j)) (he : 0 < ε) :
    ∃ v : (D j).T → ℝ, (∀ t, 0 ≤ v t) ∧ (∑ t, v t) = 1 ∧
    ∀ f, Bit (D j) f → ∀ᶠ i in atTop,
    target (D j) v f ≤ hit (D i) (fun t => f (π j i t)) + δ + ε := by
  obtain ⟨d,⟨v,hv,hs,hd⟩,hc⟩ := h
  refine ⟨v,hv,hs,?_⟩
  intro f hf
  have H : Tendsto (fun i => ∑ u, ∑ x, f u x * Prefix.diagonal (D i) (π j i) u x)
      atTop (𝓝 (∑ u, ∑ x, f u x * d u x)) :=
    tendsto_finset_sum _ fun u _ => tendsto_finset_sum _ fun x _ =>
      (hc u x).const_mul _
  have b : target (D j) v f - (∑ u, ∑ x, f u x * d u x) ≤ δ := by
    refine le_trans ?_ hd
    simp only [target,← sum_sub_distrib]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro x _
    rcases hf u x with e|e
    · simp [e]
    · rw [e,one_mul,one_mul]; linarith only [neg_le_abs (d u x - v u/m)]
  have z : target (D j) v f - δ - ε < ∑ u, ∑ x, f u x * d u x := by linarith
  filter_upwards [H.eventually (lt_mem_nhds z)] with i hi
  rw [grouped D π j i f]
  linarith only [show target (D j) v f - δ - ε <
    ∑ u, ∑ x, f u x * Prefix.diagonal (D i) (π j i) u x from hi]

def Transfer (δ : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
  ∀ f, Bit (D j) f → ∀ᶠ i in atTop,
  hit (D i) (fun t => f (π j i t)) ≤ hit (D j) f + δ + ε

theorem series {δ ε : ℝ} (hm : 0 < (m:ℝ)) (he : 0 < ε)
    (hd : ∀ j, Approx D δ (π j)) (ht : Transfer D π δ) :
    ∀ᶠ j in atTop, SeriesPass (D j).leaf false (2*δ+ε) := by
  filter_upwards [ht (ε/2) (by positivity)] with j hj
  obtain ⟨v,hv,hs,h⟩ := lower D π j (hd j) (show 0 < ε/2 by positivity)
  apply pass (D j) hm v hv hs
  have b := deficit_bit (D j) v
  obtain ⟨i,hi,hi'⟩ := ((h _ b).and (hj _ b)).exists
  linarith only [hi,hi']

theorem path_transfer {δ : ℝ} (hm : 0 < (m:ℝ)) (hd : ∀ j, Approx D δ (π j))
    {Ω : Type} (μ : Readout.Events Ω) (W : Readout.Paths μ D π) (hx : Readout.Cauchy μ W.X) :
    Transfer D π δ := by
  intro ε he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := hx _ he'
  filter_upwards [eventually_ge_atTop N,Readout.eventually_correct μ D π W hm (hd 0) he']
    with j hj hc
  intro f hf
  filter_upwards [eventually_ge_atTop j] with i hi
  have b := Readout.compare μ D π W j i f
  rw [Readout.grouped μ D π W j i hi f hf,W.law j f hf] at b
  rw [grouped D π j i f]
  unfold hit
  linarith only [b,hN j hj i hi,hc]

/-- Pull back the event that a classical mask accepts Alice's key.
All of Bob's outcomes are retained. -/
def selected (f : A.T → Fin m → ℝ) (z : Many xs n) :=
  ∑ t, ∑ x, f t x * ∑ y, (A.leaf t).effect x y z

theorem selected_prob (f : A.T → Fin m → ℝ) :
    prob (selected A f) = ∑ t, ∑ x, f t x * ∑ y, prob ((A.leaf t).effect x y) := by
  simp only [prob,contract,selected,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem sandwich (f : A.T → Fin m → ℝ) (hf : Bit A f) :
    hit A f ≤ prob (selected A f) ∧
    prob (selected A f) - hit A f ≤ 1 - hit A (fun _ _ => 1) := by
  rw [selected_prob]
  have H : (∑ t, ∑ x, ∑ y, prob ((A.leaf t).effect x y)) = 1 := by
    have e : ∑ t, (A.leaf t).mass = 1 := (hasSum_fintype _).unique (series_mass A.complete)
    simpa only [Terminal.mass,prob,Terminal.eval_total] using e
  have h (t : A.T) (x : Fin m) : prob ((A.leaf t).effect x x) ≤ ∑ y, prob ((A.leaf t).effect x y) :=
    single_le_sum (f := fun y => prob ((A.leaf t).effect x y))
      (fun y _ => pos _ _ _) (mem_univ x)
  constructor
  · apply sum_le_sum
    intro t _
    apply sum_le_sum
    intro x _
    rcases hf t x with e|e <;> simp [e,h t x]
  · refine le_trans ?_ (sub_le_sub_right H.le _)
    simp only [hit,one_mul,← sum_sub_distrib]
    apply sum_le_sum
    intro t _
    apply sum_le_sum
    intro x _
    rcases hf t x with e|e
    · simp [e,h t x]
    · simp [e]

theorem agreement {δ ε : ℝ} (hm : 0 < (m:ℝ)) (he : 0 < ε) (hd : Approx D δ (π 0)) :
    ∀ᶠ i in atTop, 1 - hit (D i) (fun _ _ => 1) ≤ δ + ε := by
  obtain ⟨v,_,hs,h⟩ := lower D π 0 hd he
  have e : target (D 0) v (fun _ _ => 1) = 1 := by
    unfold target
    simp only [one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hm.ne',hs]
  filter_upwards [h (fun _ _ => 1) (fun _ _ => Or.inr rfl)] with i hi
  rw [e] at hi
  linarith

def Stable := ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ f, Bit (D j) f → ∀ᶠ i in atTop,
  prob (selected (D i) (fun t => f (π j i t))) ≤ prob (selected (D j) f) + ε

theorem operator_transfer {δ : ℝ} (hm : 0 < (m:ℝ)) (hd : ∀ j, Approx D δ (π j))
    (h : Stable D π) : Transfer D π δ := by
  intro ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [agreement D π hm he' (hd 0),h _ he'] with j hj hb
  intro f hf
  filter_upwards [hb f hf] with i hi
  have a := (sandwich (D i) (fun t => f (π j i t)) (fun t => hf _)).1
  have b := (sandwich (D j) f hf).2
  linarith only [a,b,hj,hi]

def size (xs : List (Step (2*k))) (n : ℕ) :=
  ∑ z : Many xs n, |∏ j, flat (rho xs) (z j)|

theorem continuous {E F : Many xs n → ℝ} {η : ℝ}
    (h : ∀ z, |E z - F z| ≤ η) : |prob E - prob F| ≤ η * size xs n := by
  unfold prob contract size
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro z _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (h z) (abs_nonneg _)

/-- A consistent table of limiting Alice effects on cylinders. No joint
law of readouts at different depths is used. -/
def HasLimit :=
  ∃ L : (j : ℕ) → (D j).T → Fin m → Many xs n → ℝ,
    (∀ j i, j ≤ i → ∀ f, Bit (D j) f → ∀ z,
      (∑ t, ∑ x, f (π j i t) x * L i t x z) = ∑ u, ∑ x, f u x * L j u x z) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ z,
      (∑ t, ∑ x, |(∑ y, ((D j).leaf t).effect x y z) - L j t x z|) ≤ η

theorem mask_error (f : A.T → Fin m → ℝ) (hf : Bit A f)
    (L : A.T → Fin m → Many xs n → ℝ) (z : Many xs n) :
    |selected A f z - ∑ t, ∑ x, f t x * L t x z| ≤
      ∑ t, ∑ x, |(∑ y, (A.leaf t).effect x y z) - L t x z| := by
  simp only [selected,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rcases hf t x with e|e <;> simp [e]

theorem stable_limit (h : HasLimit D π) : Stable D π := by
  obtain ⟨L,hc,hl⟩ := h
  intro ε he
  have hn : 0 ≤ size xs n := sum_nonneg fun _ _ => abs_nonneg _
  let η := ε / (2*size xs n + 1)
  have hp : 0 < η := div_pos he (by positivity)
  have hb : 2*η*size xs n ≤ ε := by
    have e : η * (2*size xs n + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [hl η hp] with j hj
  intro f hf
  filter_upwards [eventually_ge_atTop j,hl η hp] with i hi hi'
  have b (z : Many xs n) :
      |selected (D i) (fun t => f (π j i t)) z - selected (D j) f z| ≤ 2*η := by
    have a := (mask_error (D i) (fun t => f (π j i t)) (fun t => hf _) (L i) z).trans (hi' z)
    rw [hc j i hi f hf z] at a
    have c := (mask_error (D j) f hf (L j) z).trans (hj z)
    rw [abs_le] at a c ⊢
    constructor <;> linarith only [a,c]
  linarith only [(abs_le.mp ((continuous b).trans hb)).2]

theorem operator_series {δ ε : ℝ} (hm : 0 < (m:ℝ)) (he : 0 < ε)
    (hd : ∀ j, Approx D δ (π j)) (h : HasLimit D π) :
    ∀ᶠ j in atTop, SeriesPass (D j).leaf false (2*δ+ε) :=
  series D π hm he hd (operator_transfer D π hm hd (stable_limit D π h))

def OperatorRate (xs : List (Step (2*k))) (R : ℝ) :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
    ∃ (D : ℕ → Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T),
       (∀ j, Approx D δ (π j)) ∧ HasLimit D π

theorem operator_inclusion {R : ℝ} (h : OperatorRate xs R) : SeriesRate xs false R := by
  intro s hs δ hd N
  obtain ⟨n,hn,m,hm,hlog,F,g,ha,hb⟩ := h s hs (δ/4) (by positivity) N
  obtain ⟨j,hj⟩ := (operator_series F g hm (show 0 < δ/2 by positivity) ha hb).exists
  rw [show 2*(δ/4)+δ/2=δ by ring] at hj
  exact ⟨n,hn,m,hm,hlog,_,_,(F j).complete,hj⟩

theorem path_inclusion {R : ℝ} (h : Readout.PathRate xs R) : SeriesRate xs false R := by
  intro s hs δ hd N
  obtain ⟨n,hn,m,hm,hlog,Ω,P,F,g,W,ha,hb⟩ := h s hs (δ/4) (by positivity) N
  obtain ⟨j,hj⟩ := (series F g hm (show 0 < δ/2 by positivity) ha
    (path_transfer F g hm ha P W hb)).exists
  rw [show 2*(δ/4)+δ/2=δ by ring] at hj
  exact ⟨n,hn,m,hm,hlog,_,_,(F j).complete,hj⟩

theorem series_general {R : ℝ} (h : SeriesRate xs false R) : GeneralRate xs false R := by
  intro s hs δ hd N
  obtain ⟨n,hn,m,hm,hlog,T,P,hc,hp⟩ := h s hs δ hd N
  exact ⟨n,hn,m,hm,hlog,.inr (.inl ⟨T,P,.inl hc,hp⟩)⟩

theorem restored (xs : List (Step (2*k))) : Readout.expanded xs = Prefix.envelope xs := by
  unfold Readout.expanded Prefix.envelope
  congr 2
  ext R
  change ((GeneralRate xs false R ∨ PrefixRate xs R) ∨ Readout.PathRate xs R) ↔ _
  exact ⟨fun h => h.elim id (fun p => Or.inl (series_general (path_inclusion p))),Or.inl⟩

theorem unchanged (xs : List (Step (2*k))) :
    sSup (insert 0 {R | GeneralRate xs false R ∨ OperatorRate xs R ∨ Readout.PathRate xs R}) =
    generalCapacity xs false := by
  unfold generalCapacity
  congr 2
  ext R
  change (GeneralRate xs false R ∨ OperatorRate xs R ∨ Readout.PathRate xs R) ↔ _
  exact ⟨fun h => h.elim id (fun r => series_general
    (r.elim operator_inclusion path_inclusion)),Or.inl⟩

end Lockability.Instrument.Effects

namespace Lockability.Instrument.Cylinder
open Prefix
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192

variable {k n m : ℕ} {xs : List (Step (2*k))}

def dot (a b : Many xs n → ℝ) := ∑ z, a z * b z

theorem dot_add_left (a b c : Many xs n → ℝ) :
    dot (a+b) c = dot a c + dot b c := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

theorem dot_add_right (a b c : Many xs n → ℝ) :
    dot a (b+c) = dot a b + dot a c := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem dot_square (f g : (Fin n → AI xs) → (Fin n → BI xs) → ℝ) :
    0 ≤ dot (realSquare f) (realSquare g) := by
  unfold dot
  rw [← Equiv.sum_comp (packSlots xs n) (fun z => realSquare f z * realSquare g z)]
  let v (r : Fin n → Reg k) (a : Fin n → Ket xs) :=
    let z := packSlots xs n (r,a,a)
    f (firstA z) (firstB z) * g (firstA z) (firstB z)
  simp only [Bundle,Fintype.sum_prod_type]
  apply sum_nonneg
  intro r _
  refine le_trans (sq_nonneg (∑ a, v r a)) ?_
  rw [sq,sum_mul]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  exact le_of_eq (mul_mul_mul_comm _ _ _ _)

theorem dot_leaf (a c : AVec xs n) (b d : BVec xs n) :
    0 ≤ dot (pureLeaf a b) (pureLeaf c d) := by
  unfold pureLeaf
  change 0 ≤ dot (realSquare _ + realSquare _) (realSquare _ + realSquare _)
  rw [dot_add_left,dot_add_right,dot_add_right]
  exact add_nonneg (add_nonneg (dot_square _ _) (dot_square _ _))
    (add_nonneg (dot_square _ _) (dot_square _ _))

theorem dot_sums {I J : Type} [Fintype I] [Fintype J]
    (a : I → Many xs n → ℝ) (b : J → Many xs n → ℝ)
    (h : ∀ i j, 0 ≤ dot (a i) (b j)) :
    0 ≤ dot (fun z => ∑ i, a i z) (fun z => ∑ j, b j z) := by
  simp only [dot,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro i _
  rw [sum_comm]
  exact sum_nonneg fun j _ => h i j

def effect (P : Terminal xs n m) (x : Fin m) (z : Many xs n) :=
  ∑ y, P.effect x y z

theorem overlap (P : Terminal xs n m) (x y : Fin m) :
    0 ≤ dot (effect P x) (effect P y) := by
  unfold effect Terminal.effect leafFamily
  apply dot_sums
  intro i j
  apply dot_sums
  intro a b
  apply dot_sums
  intro c d
  exact dot_leaf _ _ _ _

variable (A : Stage xs n m)
abbrev Table := A.T → Fin m → Many xs n → ℝ

def energy (w : A.T → ℝ) (a : Table A) :=
  ∑ t, w t * ∑ x, dot (a t x) (a t x)

def budget (w : A.T → ℝ) (a : Table A) :=
  ∑ t, w t * dot (fun z => ∑ x, a t x z) (fun z => ∑ x, a t x z)

theorem ceiling (w : A.T → ℝ) (a : Table A) (hw : ∀ t, 0 ≤ w t)
    (ha : ∀ t x z, w t * a t x z = effect (A.leaf t) x z) :
    energy A w a ≤ budget A w a := by
  apply sum_le_sum
  intro t _
  rcases (hw t).eq_or_lt with h|h
  · simp [← h]
  have b (x y : Fin m) : 0 ≤ dot (a t x) (a t y) := by
    have g := overlap (A.leaf t) x y
    unfold dot at g ⊢
    simp only [← ha] at g
    apply nonneg_of_mul_nonneg_right _ (show 0 < w t * w t by positivity)
    rw [mul_sum]
    refine le_trans g ?_
    apply sum_le_sum
    intro z _
    exact le_of_eq (mul_mul_mul_comm _ _ _ _)
  apply mul_le_mul_of_nonneg_left _ h.le
  have e : dot (fun z => ∑ x, a t x z) (fun z => ∑ x, a t x z) =
      ∑ x, ∑ y, dot (a t x) (a t y) := by
    simp only [dot,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [e]
  exact sum_le_sum fun x _ => single_le_sum (f := fun y => dot (a t x) (a t y))
    (fun y _ => b x y) (mem_univ x)

def gain (w : A.T → ℝ) (a r : Table A) :=
  ∑ t, w t * ∑ x, ∑ z, (2*a t x z*r t x z - (r t x z)^2)

def loss (w : A.T → ℝ) (a r : Table A) :=
  ∑ t, w t * ∑ x, ∑ z, (a t x z-r t x z)^2

theorem identity (w : A.T → ℝ) (a r : Table A) :
    loss A w a r = energy A w a - gain A w a r := by
  simp only [loss,energy,dot,gain,← sum_sub_distrib,← mul_sub]
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  ring

theorem scalar (a b r c : ℝ) :
    c * |a-b| ≤ (a-r)^2 + (b-r)^2 + c^2 := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [sq_nonneg (a-r+c/2),sq_nonneg (b-r-c/2),sq_nonneg c]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg (a-r-c/2),sq_nonneg (b-r+c/2),sq_nonneg c]

theorem variation (w : A.T → ℝ) (hw : ∀ t, 0 ≤ w t) (hs : ∑ t, w t = 1)
    (a b r : Table A) (c : ℝ) (z : Many xs n) :
    c * (∑ t, ∑ x, |w t * a t x z - w t * b t x z|) ≤
      loss A w a r + loss A w b r + m*c^2 := by
  have e : (m:ℝ)*c^2 = ∑ t, w t * ∑ _ : Fin m, c^2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,hs,one_mul]
  rw [e]
  simp only [loss,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro x _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw t),mul_left_comm,sum_add_distrib,← mul_sum,← mul_sum,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw t)
  exact (scalar _ _ (r t x z) _).trans (add_le_add (add_le_add
    (single_le_sum (f := fun y => (a t x y - r t x y)^2) (fun y _ => sq_nonneg _) (mem_univ z))
    (single_le_sum (f := fun y => (b t x y - r t x y)^2) (fun y _ => sq_nonneg _) (mem_univ z))) le_rfl)

variable (D : ℕ → Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T)
structure Data where
  w : (i : ℕ) → (D i).T → ℝ
  a : (i : ℕ) → Table (D i)
  l : (i : ℕ) → Table (D i)
  nonneg : ∀ i t, 0 ≤ w i t
  mass : ∀ i, ∑ t, w i t = 1
  finite : ∀ i t x z, w i t * a i t x z = effect ((D i).leaf t) x z
  weights : ∀ j i, j ≤ i → ∀ f : (D j).T → ℝ,
    (∑ t, w i t * f (π j i t)) = ∑ u, w j u * f u
  consistent : ∀ j i, j ≤ i → ∀ f : (D j).T → ℝ, ∀ x z,
    (∑ t, w i t * l i t x z * f (π j i t)) = ∑ u, w j u * l j u x z * f u
  weak : ∀ j, ∀ f : (D j).T → ℝ, ∀ x z,
    Tendsto (fun i => ∑ t, w i t * a i t x z * f (π j i t)) atTop
      (𝓝 (∑ u, w j u * l j u x z * f u))

variable (P : Data D π)

def lift (j i : ℕ) : Table (D i) := fun t => P.l j (π j i t)

theorem gain_form (w : A.T → ℝ) (a r : Table A) :
    gain A w a r = 2*(∑ x, ∑ z, ∑ t, w t * a t x z * r t x z) - energy A w r := by
  have e : (∑ x, ∑ z, ∑ t, w t * a t x z * r t x z) =
      ∑ t, ∑ x, ∑ z, w t * a t x z * r t x z := by
    rw [sum_comm (s := (univ : Finset A.T))]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [e]
  simp only [gain,energy,dot,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  ring

theorem lift_energy (j i : ℕ) (h : j ≤ i) :
    energy (D i) (P.w i) (lift D π P j i) = energy (D j) (P.w j) (P.l j) :=
  P.weights j i h (fun u => ∑ x, dot (P.l j u x) (P.l j u x))

theorem gain_limit (j : ℕ) (b : (i : ℕ) → Table (D i))
    (hb : ∀ f : (D j).T → ℝ, ∀ x z,
      Tendsto (fun i => ∑ t, P.w i t * b i t x z * f (π j i t)) atTop
        (𝓝 (∑ u, P.w j u * P.l j u x z * f u))) :
    Tendsto (fun i => gain (D i) (P.w i) (b i) (lift D π P j i)) atTop
      (𝓝 (energy (D j) (P.w j) (P.l j))) := by
  have H := tendsto_finset_sum (univ : Finset (Fin m)) (fun x _ =>
    tendsto_finset_sum (univ : Finset (Many xs n)) (fun z _ =>
      hb (fun u => P.l j u x z) x z))
  have e : energy (D j) (P.w j) (P.l j) = gain (D j) (P.w j) (P.l j) (P.l j) := by
    apply sub_eq_zero.mp
    rw [← identity]
    simp [loss]
  rw [e,gain_form]
  apply ((H.const_mul 2).sub_const (energy (D j) (P.w j) (P.l j))).congr'
  filter_upwards [eventually_ge_atTop j] with i hi
  rw [gain_form,lift_energy D π P j i hi]
  rfl

theorem energy_cap (i : ℕ) :
    energy (D i) (P.w i) (P.a i) ≤ budget (D i) (P.w i) (P.a i) :=
  ceiling _ _ _ (P.nonneg i) (P.finite i)

theorem limit_cap {B : ℝ} (h : ∀ᶠ i in atTop, budget (D i) (P.w i) (P.a i) ≤ B)
    (j : ℕ) : energy (D j) (P.w j) (P.l j) ≤ B := by
  apply le_of_tendsto (gain_limit D π P j P.a (P.weak j))
  filter_upwards [h] with i hi
  have g : 0 ≤ loss (D i) (P.w i) (P.a i) (lift D π P j i) :=
    sum_nonneg fun t _ => mul_nonneg (P.nonneg i t)
      (sum_nonneg fun x _ => sum_nonneg fun z _ => sq_nonneg _)
  rw [identity] at g
  exact (sub_nonneg.mp g).trans ((energy_cap D π P i).trans hi)

def Saturated := ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ i in atTop,
  budget (D i) (P.w i) (P.a i) ≤ energy (D j) (P.w j) (P.l j) + ε

theorem close (h : Saturated D π P) {δ : ℝ} (hd : 0 < δ) :
    ∃ j, ∀ᶠ i in atTop,
    loss (D i) (P.w i) (P.a i) (lift D π P j i) +
    loss (D i) (P.w i) (P.l i) (lift D π P j i) ≤ δ := by
  obtain ⟨j,hj⟩ := h (δ/4) (by positivity)
  have h1 := gain_limit D π P j P.a (P.weak j)
  have h2 := gain_limit D π P j P.l (fun f x z =>
    tendsto_const_nhds.congr' ((eventually_ge_atTop j).mono fun i hi =>
      (P.consistent j i hi f x z).symm))
  have b := sub_lt_self (energy (D j) (P.w j) (P.l j)) (show 0 < δ/4 by positivity)
  refine ⟨j,?_⟩
  filter_upwards [hj,h1.eventually (lt_mem_nhds b),h2.eventually (lt_mem_nhds b)]
    with i hi ha hl
  rw [identity,identity]
  linarith only [hi,ha,hl,energy_cap D π P i,limit_cap D π P hj i]

theorem strong (h : Saturated D π P) : Effects.HasLimit D π := by
  refine ⟨fun i t x z => P.w i t * P.l i t x z,?_,?_⟩
  · intro j i hi f _ z
    rw [sum_comm,sum_comm (s := (univ : Finset (D j).T))]
    apply sum_congr rfl
    intro x _
    simpa only [mul_comm (f _ x)] using P.consistent j i hi (fun t => f t x) x z
  intro ε he
  let c := ε / (2*((m:ℝ)+1))
  have hc : 0 < c := div_pos he (by positivity)
  have ec : c * (2*((m:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j,hj⟩ := close D π P h (show 0 < c^2 by positivity)
  filter_upwards [hj] with i hi
  intro z
  have b := variation (D i) (P.w i) (P.nonneg i) (P.mass i) (P.a i) (P.l i)
    (lift D π P j i) c z
  simp only [P.finite,effect] at b
  apply le_of_mul_le_mul_left _ hc
  refine b.trans ((add_le_add hi le_rfl).trans ?_)
  rw [← ec]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg c)]

theorem saturation {B : ℝ} (hb : ∀ i, budget (D i) (P.w i) (P.a i) ≤ B)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      budget (D i) (P.w i) (P.a i) ≤ energy (D i) (P.w i) (P.l i) + ε) :
    Saturated D π P := by
  let S := Set.range (fun i => energy (D i) (P.w i) (P.l i))
  have b : BddAbove S := by
    refine ⟨B,?_⟩
    rintro _ ⟨i,rfl⟩
    exact limit_cap D π P (Eventually.of_forall hb) i
  intro ε he
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_lt_csSup (s := S) (Set.range_nonempty _)
    (sub_lt_self (sSup S) (show 0 < ε/2 by positivity))
  refine ⟨j,?_⟩
  filter_upwards [hs (ε/2) (by positivity)] with i hi
  have hu := le_csSup b (show energy (D i) (P.w i) (P.l i) ∈ S from ⟨i,rfl⟩)
  linarith

def cross (w : A.T → ℝ) (a : Table A) :=
  ∑ t, w t * ∑ x, ∑ y, if x = y then 0 else dot (a t x) (a t y)

theorem split_budget (w : A.T → ℝ) (a : Table A) :
    budget A w a = energy A w a + cross A w a := by
  unfold budget energy cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [← mul_add,← sum_add_distrib]
  congr 1
  have e : dot (fun z => ∑ x, a t x z) (fun z => ∑ x, a t x z) =
      ∑ x, ∑ y, dot (a t x) (a t y) := by
    simp only [dot,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [e]
  apply sum_congr rfl
  intro x _
  conv_rhs =>
    lhs
    rw [show dot (a t x) (a t x) =
      ∑ y, if x=y then dot (a t x) (a t y) else 0 by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split <;> simp

def Resolves :=
  (∀ i t z, (∑ x, P.a i t x z) = ∑ x, P.l i t x z) ∧
  (∃ C : ℝ, ∀ i t z, |∑ x, P.a i t x z| ≤ C) ∧
  Tendsto (fun i => cross (D i) (P.w i) (P.l i)) atTop (𝓝 0)

theorem resolved_limit (h : Resolves D π P) : Effects.HasLimit D π := by
  obtain ⟨ht,⟨C,hC⟩,hc⟩ := h
  apply strong D π P
  apply saturation D π P (B := ∑ _ : Many xs n, C^2)
  · intro i
    let M := ∑ _ : Many xs n, C^2
    have e : (∑ t, P.w i t * M) = M := by rw [← sum_mul,P.mass i,one_mul]
    refine le_trans ?_ e.le
    apply sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg i t)
    apply sum_le_sum
    intro z _
    rw [← sq]
    exact sq_le_sq.mpr ((hC i t z).trans (le_abs_self C))
  intro ε he
  filter_upwards [hc.eventually (gt_mem_nhds he)] with i hi
  have e : budget (D i) (P.w i) (P.a i) = budget (D i) (P.w i) (P.l i) := by
    simp only [budget,ht]
  rw [e,split_budget]
  exact add_le_add le_rfl (le_of_lt hi)

theorem resolved_series {δ ε : ℝ} (hm : 0 < (m:ℝ)) (he : 0 < ε)
    (hd : ∀ j, Approx D δ (π j)) (h : Resolves D π P) :
    ∀ᶠ j in atTop, SeriesPass (D j).leaf false (2*δ+ε) :=
  Effects.operator_series D π hm he hd (resolved_limit D π P h)

def CylinderRate (xs : List (Step (2*k))) (R : ℝ) :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
    ∃ (D : ℕ → Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T)
      (P : Data D π), (∀ j, Approx D δ (π j)) ∧ Resolves D π P

theorem rate_inclusion {R : ℝ} (h : CylinderRate xs R) : Effects.OperatorRate xs R := by
  intro s hs δ hd N
  obtain ⟨n,hn,m,hm,hlog,F,g,Q,ha,hb⟩ := h s hs δ hd N
  exact ⟨n,hn,m,hm,hlog,F,g,ha,resolved_limit F g Q hb⟩

theorem general {R : ℝ} (h : CylinderRate xs R) : GeneralRate xs false R :=
  Effects.series_general (Effects.operator_inclusion (rate_inclusion h))

/- The fresh public bit example on any finite earlier record H.
These are scalar multiples of the identity, at one diagonal coordinate. -/
variable {H : Type} [Fintype H] (p : H → ℝ)
def fresh (u : H × Fin 2) (x : Fin 2) : ℝ :=
  if u.2 = x then p u.1/2 else 0
def fair (u : H × Fin 2) (_x : Fin 2) : ℝ := p u.1/4

theorem previous (f : H → ℝ) (x : Fin 2) :
    (∑ u : H × Fin 2, fresh p u x * f u.1) =
    ∑ u : H × Fin 2, fair p u x * f u.1 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  fin_cases x <;> simp [Fin.sum_univ_two,fresh,fair] <;> ring

theorem fresh_distance (hp : ∀ t, 0 ≤ p t) (hs : ∑ t, p t = 1) :
    (∑ u : H × Fin 2, ∑ x, |fresh p u x - fair p u x|) = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro t _
  have h₁ : 0 ≤ p t/2 - p t/4 := by linarith [hp t]
  have h₂ : 0 ≤ p t/4 := by linarith [hp t]
  simp [Fin.sum_univ_two,fresh,fair,abs_of_nonneg h₁,abs_of_nonneg h₂]

end Lockability.Instrument.Cylinder
#print axioms Lockability.Instrument.Prefix.bit
#print axioms Lockability.Instrument.Prefix.eval_test
#print axioms Lockability.Instrument.Prefix.dominated
#print axioms Lockability.Instrument.Prefix.keep
#print axioms Lockability.Instrument.Prefix.eval_decision
#print axioms Lockability.Instrument.Prefix.decision_effect
#print axioms Lockability.Instrument.Prefix.decision_ppt
#print axioms Lockability.Instrument.Prefix.bp
#print axioms Lockability.Instrument.Prefix.wp
#print axioms Lockability.Instrument.Prefix.white_mass
#print axioms Lockability.Instrument.Prefix.scalar
#print axioms Lockability.Instrument.Prefix.local_noise
#print axioms Lockability.Instrument.Prefix.mass_one
#print axioms Lockability.Instrument.Prefix.energy_le
#print axioms Lockability.Instrument.Prefix.decomposition
#print axioms Lockability.Instrument.Prefix.test_noise
#print axioms Lockability.Instrument.Prefix.tight_of_gain
#print axioms Lockability.Instrument.Prefix.affine
#print axioms Lockability.Instrument.Prefix.coherent_gain
#print axioms Lockability.Instrument.Prefix.coherent_tight
#print axioms Lockability.Instrument.Prefix.observed
#print axioms Lockability.Instrument.Prefix.retained
#print axioms Lockability.Instrument.Prefix.actual
#print axioms Lockability.Instrument.Prefix.from_coherent
#print axioms Lockability.Instrument.Prefix.extract
#print axioms Lockability.Instrument.Prefix.reduction
#print axioms Lockability.Instrument.Prefix.calibrated_gain
#print axioms Lockability.Instrument.Prefix.no_escape
#print axioms Lockability.Instrument.Prefix.fraction
#print axioms Lockability.Instrument.Prefix.gap
#print axioms Lockability.Instrument.Sequential.mean_score
#print axioms Lockability.Instrument.Sequential.own_score
#print axioms Lockability.Instrument.Sequential.score_bound
#print axioms Lockability.Instrument.Sequential.stable_tight
#print axioms Lockability.Instrument.Sequential.stable_key
#print axioms Lockability.Instrument.Sequential.white_joint
#print axioms Lockability.Instrument.Sequential.mean_push
#print axioms Lockability.Instrument.Sequential.one_step
#print axioms Lockability.Instrument.Sequential.telescoping
#print axioms Lockability.Instrument.Sequential.summable_stable
#print axioms Lockability.Instrument.Sequential.sequential_test
#print axioms Lockability.Instrument.Sequential.conserved
#print axioms Lockability.Instrument.Sequential.zero_drift
#print axioms Lockability.Instrument.Sequential.local_test
#print axioms Lockability.Instrument.Sequential.coupling_bound
#print axioms Lockability.Instrument.Sequential.coupling_stable
#print axioms Lockability.Instrument.Sequential.coupling_test
#print axioms Lockability.Instrument.Sequential.tr_sum
#print axioms Lockability.Instrument.Sequential.tr_part
#print axioms Lockability.Instrument.Sequential.tr_full
#print axioms Lockability.Instrument.Sequential.gram_refines
#print axioms Lockability.Instrument.Sequential.tr_refines
#print axioms Lockability.Instrument.Sequential.tr_left
#print axioms Lockability.Instrument.Sequential.tr_right
#print axioms Lockability.Instrument.Sequential.local_step
#print axioms Lockability.Instrument.Sequential.instrument_test
#print axioms Lockability.Instrument.Readout.grouped
#print axioms Lockability.Instrument.Readout.limit_hit
#print axioms Lockability.Instrument.Readout.eventually_correct
#print axioms Lockability.Instrument.Readout.compare
#print axioms Lockability.Instrument.Readout.test_hit
#print axioms Lockability.Instrument.Readout.cauchy_of_limit
#print axioms Lockability.Instrument.Readout.actual_bound
#print axioms Lockability.Instrument.Readout.limit_test
#print axioms Lockability.Instrument.Readout.limit_of_as
#print axioms Lockability.Instrument.Readout.path_reduction
#print axioms Lockability.Instrument.Readout.path_fraction
#print axioms Lockability.Instrument.Readout.path_gap
#print axioms Lockability.Instrument.Effects.deficit_bit
#print axioms Lockability.Instrument.Effects.pos
#print axioms Lockability.Instrument.Effects.row_dist
#print axioms Lockability.Instrument.Effects.total_dist
#print axioms Lockability.Instrument.Effects.pass
#print axioms Lockability.Instrument.Effects.grouped
#print axioms Lockability.Instrument.Effects.lower
#print axioms Lockability.Instrument.Effects.series
#print axioms Lockability.Instrument.Effects.path_transfer
#print axioms Lockability.Instrument.Effects.selected_prob
#print axioms Lockability.Instrument.Effects.sandwich
#print axioms Lockability.Instrument.Effects.agreement
#print axioms Lockability.Instrument.Effects.operator_transfer
#print axioms Lockability.Instrument.Effects.continuous
#print axioms Lockability.Instrument.Effects.mask_error
#print axioms Lockability.Instrument.Effects.stable_limit
#print axioms Lockability.Instrument.Effects.operator_series
#print axioms Lockability.Instrument.Effects.operator_inclusion
#print axioms Lockability.Instrument.Effects.path_inclusion
#print axioms Lockability.Instrument.Effects.series_general
#print axioms Lockability.Instrument.Effects.restored
#print axioms Lockability.Instrument.Effects.unchanged
#print axioms Lockability.Instrument.Cylinder.dot_add_left
#print axioms Lockability.Instrument.Cylinder.dot_add_right
#print axioms Lockability.Instrument.Cylinder.dot_square
#print axioms Lockability.Instrument.Cylinder.dot_leaf
#print axioms Lockability.Instrument.Cylinder.dot_sums
#print axioms Lockability.Instrument.Cylinder.overlap
#print axioms Lockability.Instrument.Cylinder.ceiling
#print axioms Lockability.Instrument.Cylinder.identity
#print axioms Lockability.Instrument.Cylinder.scalar
#print axioms Lockability.Instrument.Cylinder.variation
#print axioms Lockability.Instrument.Cylinder.gain_form
#print axioms Lockability.Instrument.Cylinder.lift_energy
#print axioms Lockability.Instrument.Cylinder.gain_limit
#print axioms Lockability.Instrument.Cylinder.energy_cap
#print axioms Lockability.Instrument.Cylinder.limit_cap
#print axioms Lockability.Instrument.Cylinder.close
#print axioms Lockability.Instrument.Cylinder.strong
#print axioms Lockability.Instrument.Cylinder.saturation
#print axioms Lockability.Instrument.Cylinder.split_budget
#print axioms Lockability.Instrument.Cylinder.resolved_limit
#print axioms Lockability.Instrument.Cylinder.resolved_series
#print axioms Lockability.Instrument.Cylinder.rate_inclusion
#print axioms Lockability.Instrument.Cylinder.general
#print axioms Lockability.Instrument.Cylinder.previous
#print axioms Lockability.Instrument.Cylinder.fresh_distance

namespace Lockability.Instrument.VariableMetric
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {k n m : ℕ} {xs : List (Step (2*k))}
variable (D : ℕ → Prefix.Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T)

/-- The actual finite Alice effects are read in a common complex input
space. The coordinate maps can depend on block length but not on depth. -/
def Criterion :=
  ∃ (d : ℕ) (a b : Many xs n → Fin d)
    (E L : (i : ℕ) → (D i).T → Sharpness.Family d m)
    (W : (i : ℕ) → (D i).T → Loc (Fin d)),
    (∀ i t x z, (∑ y, ((D i).leaf t).effect x y z) = (E i t x (a z) (b z)).re) ∧
    Prediction.History π E L ∧ (∀ i t, Prediction.Physical (L i t)) ∧
    (∀ i t, Transport.inverseOn (∑ x, L i t x) (W i t)) ∧
    Tendsto (Prediction.overlap L W) atTop (𝓝 0)

theorem limit (h : Criterion D π) : Effects.HasLimit D π := by
  obtain ⟨d,a,b,E,L,W,hc,hh,hp,hw,ho⟩ := h
  obtain ⟨M,hm,he⟩ := Prediction.certificate π E L a b hh hp W hw ho
  refine ⟨M,fun j i hi f _ z => hm j i hi f z,?_⟩
  intro ε hε
  filter_upwards [he ε hε] with i hi
  intro z
  simp only [hc]
  exact hi z

theorem finite_error {δ ε : ℝ} (hm : 0 < (m:ℝ)) (he : 0 < ε)
    (hd : ∀ j, Prefix.Approx D δ (π j)) (h : Criterion D π) :
    ∀ᶠ j in atTop, SeriesPass (D j).leaf false (2*δ+ε) :=
  Effects.operator_series D π hm he hd (limit D π h)

def Rate (xs : List (Step (2*k))) (R : ℝ) :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
    ∃ (D : ℕ → Prefix.Stage xs n m) (π : (j i : ℕ) → (D i).T → (D j).T),
      (∀ j, Prefix.Approx D δ (π j)) ∧ Criterion D π

theorem inclusion {R : ℝ} (h : Rate xs R) : Effects.OperatorRate xs R := by
  intro s hs δ hd N
  obtain ⟨n,hn,m,hm,hlog,F,g,ha,hb⟩ := h s hs δ hd N
  exact ⟨n,hn,m,hm,hlog,F,g,ha,limit F g hb⟩

theorem general {R : ℝ} (h : Rate xs R) : GeneralRate xs false R :=
  Effects.series_general (Effects.operator_inclusion (inclusion h))

end Lockability.Instrument.VariableMetric
#print axioms Lockability.Instrument.VariableMetric.limit
#print axioms Lockability.Instrument.VariableMetric.finite_error
#print axioms Lockability.Instrument.VariableMetric.inclusion
#print axioms Lockability.Instrument.VariableMetric.general
