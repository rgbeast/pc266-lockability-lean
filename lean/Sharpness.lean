import Instrument
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open Finset
namespace Lockability.Instrument.Sharpness
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {d m p q : ℕ}

def ip (A B : Loc (Fin d)) :=
  ∑ i, ∑ j, ((A i j).re * (B i j).re + (A i j).im * (B i j).im)
def rp (A B : Loc (Fin d)) := ∑ i, ∑ j, (A i j).re * (B i j).re
def corr (A B : Loc (Fin d)) := ∑ i, ∑ j, (A i j * B i j).re

def conjM (B : Loc (Fin d)) : Loc (Fin d) := fun i j => (starRingEnd ℂ) (B i j)
def conjK (K : Op (Fin d) (Fin p)) : Op (Fin d) (Fin p) :=
  fun i j => (starRingEnd ℂ) (K i j)

theorem ip_corr (A B : Loc (Fin d)) : ip A B = corr A (conjM B) := by
  simp [ip,corr,conjM,Complex.mul_re]

theorem conj_gram (K : Op (Fin d) (Fin p)) : conjM (gram K) = gram (conjK K) := by
  funext i j
  simp [conjM,gram,conjK]

theorem norm_sum (f : Fin d → ℂ) :
    norm2 (∑ i, f i) = ∑ i, ∑ j, ((starRingEnd ℂ) (f i) * f j).re := by
  have e (z : ℂ) : norm2 z = ((starRingEnd ℂ) z * z).re := by
    simp [norm2,Complex.mul_re,sq]
  rw [e,map_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum]

theorem exchange {U V X Y : Type} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (f : U → V → X → Y → ℝ) :
    (∑ u, ∑ v, ∑ x, ∑ y, f u v x y) = ∑ x, ∑ y, ∑ u, ∑ v, f u v x y := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (U × V))) (t := (univ : Finset (X × Y)))
      (f := fun a b => f a.1 a.2 b.1 b.2))

theorem corr_gram (K : Op (Fin d) (Fin p)) (L : Op (Fin d) (Fin q)) :
    corr (gram K) (gram L) = ∑ a, ∑ b, norm2 (∑ i, K i a * L i b) := by
  simp only [corr,gram,norm_sum,map_mul,sum_mul]
  simp only [mul_sum,Complex.re_sum]
  have e (i j : Fin d) (a : Fin p) (b : Fin q) :
      ((starRingEnd ℂ) (K i a) * K j a * ((starRingEnd ℂ) (L i b) * L j b)).re =
      ((starRingEnd ℂ) (K i a) * (starRingEnd ℂ) (L i b) * (K j a * L j b)).re :=
    congrArg Complex.re (mul_mul_mul_comm _ _ _ _)
  simp only [e]
  apply exchange

theorem ip_pos {A B : Loc (Fin d)} (ha : positiveOp A) (hb : positiveOp B) :
    0 ≤ ip A B := by
  obtain ⟨_,K,rfl⟩ := ha
  obtain ⟨_,L,rfl⟩ := hb
  rw [ip_corr,conj_gram,corr_gram]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)

abbrev Family (d m : ℕ) := Fin m → Loc (Fin d)
def POVM (A : Family d m) := (∀ x, positiveOp (A x)) ∧ ∑ x, A x = identLoc
def cross (A : Family d m) :=
  ∑ x, ∑ y, if x = y then 0 else ip (A x) (A y)
def realCross (A : Family d m) :=
  ∑ x, ∑ y, if x = y then 0 else rp (A x) (A y)
def imagCost (A : Family d m) :=
  ∑ x, ∑ i, ∑ j, ((A x i j).im)^2
def err (A B : Family d m) := (d:ℝ) - ∑ x, corr (A x) (B x)
def mismatch (A B : Family d m) :=
  ∑ x, ∑ i, ∑ j, (((A x i j).re - (B x i j).re)^2 + ((A x i j).im + (B x i j).im)^2)

theorem cross_nonneg {A : Family d m} (h : POVM A) : 0 ≤ cross A := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split
  · exact le_rfl
  · exact ip_pos (h.1 x) (h.1 y)

theorem offdiag (f : Fin m → Fin m → ℝ) :
    (∑ x, ∑ y, if x=y then 0 else f x y) + (∑ x, f x x) = ∑ x, ∑ y, f x y := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  conv_lhs =>
    rhs
    rw [show f x x = ∑ y, if x=y then f x y else 0 by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split <;> simp

theorem ip_total {A : Family d m} (h : POVM A) :
    cross A + (∑ x, ip (A x) (A x)) = d := by
  unfold cross
  rw [offdiag (fun x y => ip (A x) (A y))]
  have e : ip (∑ x, A x) (∑ x, A x) = (d:ℝ) := by
    rw [h.2]
    simp [ip,identLoc,apply_ite,ite_mul,mul_ite]
  refine Eq.trans ?_ e
  simp only [ip,sum_apply,Complex.re_sum,Complex.im_sum,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  apply exchange

theorem rp_total {A : Family d m} (h : POVM A) :
    realCross A + (∑ x, rp (A x) (A x)) = d := by
  unfold realCross
  rw [offdiag (fun x y => rp (A x) (A y))]
  have e : rp (∑ x, A x) (∑ x, A x) = (d:ℝ) := by
    rw [h.2]
    simp [rp,identLoc,apply_ite,ite_mul,mul_ite]
  refine Eq.trans ?_ e
  simp only [rp,sum_apply,Complex.re_sum,sum_mul]
  simp only [mul_sum]
  apply exchange

theorem real_defect {A : Family d m} (h : POVM A) :
    realCross A = cross A + imagCost A := by
  have e : (∑ x, ip (A x) (A x)) = (∑ x, rp (A x) (A x)) + imagCost A := by
    simp only [ip,rp,imagCost,sq,sum_add_distrib]
  linarith only [e,ip_total h,rp_total h]

theorem balance {A B : Family d m} (ha : POVM A) (hb : POVM B) :
    cross A + cross B + mismatch A B = 2 * err A B := by
  have h : mismatch A B =
      (∑ x, ip (A x) (A x)) + (∑ x, ip (B x) (B x)) - 2*(∑ x, corr (A x) (B x)) := by
    simp only [mismatch,ip,corr,Complex.mul_re,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  unfold err
  linarith only [h,ip_total ha,ip_total hb]

theorem agreement {A B : Family d m} (ha : POVM A) (hb : POVM B) :
    cross A ≤ 2*err A B := by
  have e : 0 ≤ mismatch A B := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [e,balance ha hb,cross_nonneg hb]

theorem exact_criterion {A B : Family d m} (ha : POVM A) (hb : POVM B)
    (h : err A B = 0) : realCross A = imagCost A := by
  have e := agreement ha hb
  linarith only [e,h,cross_nonneg ha,real_defect ha]

theorem corr_total {A B : Family d m} (ha : POVM A) (hb : POVM B) :
    (∑ x, ∑ y, corr (A x) (B y)) = (d:ℝ) := by
  have e : corr (∑ x, A x) (∑ y, B y) = (d:ℝ) := by
    rw [ha.2,hb.2]
    simp [corr,identLoc,ite_mul,mul_ite,apply_ite]
  refine Eq.trans ?_ e
  simp only [corr,sum_apply,sum_mul]
  simp only [mul_sum,Complex.re_sum]
  apply exchange

theorem off_mass {A B : Family d m} (ha : POVM A) (hb : POVM B) :
    err A B = ∑ x, ∑ y, if x=y then 0 else corr (A x) (B y) := by
  have h := offdiag (fun x y => corr (A x) (B y))
  rw [corr_total ha hb] at h
  exact sub_eq_of_eq_add h.symm

def bellAmp (K : Op (Fin d) (Fin p)) (L : Op (Fin d) (Fin q)) (a : Fin p) (b : Fin q) :=
  (Real.sqrt (1/(d:ℝ)) : ℂ) * ∑ i, K i a * L i b

theorem born (K : Op (Fin d) (Fin p)) (L : Op (Fin d) (Fin q)) :
    (∑ a, ∑ b, norm2 (bellAmp K L a b)) = corr (gram K) (gram L) / d := by
  rw [corr_gram]
  simp only [sum_div]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [bellAmp,norm2,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1/d)]
  ring

def s : ℂ := (Real.sqrt (1/2) : ℝ)
theorem ss : s*s = 1/2 := by
  unfold s
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

def K (x : Fin 2) : Op (Fin 2) (Fin 1) := fun i _ =>
  if i = 0 then s else if x = 0 then s * Complex.I else -(s * Complex.I)
def Y (x : Fin 2) := gram (K x)
def Z (x : Fin 2) := gram (conjK (K x))

theorem conj_s : (starRingEnd ℂ) s = s := by simp [s]

theorem y_complete : POVM Y := by
  refine ⟨fun x => gram_positive _,?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Y,K,gram,identLoc,Fin.sum_univ_two,conj_s,ss]
  ring_nf
  norm_num [sq,ss,Complex.I_mul_I]

theorem z_complete : POVM Z := by
  refine ⟨fun x => gram_positive _,?_⟩
  have h := congrArg conjM y_complete.2
  have e : conjM (identLoc : Loc (Fin 2)) = identLoc := by
    funext i j
    simp [conjM,identLoc,apply_ite]
  rw [e] at h
  refine Eq.trans ?_ h
  funext i j
  simp [Z,← conj_gram,Y,conjM,sum_apply]

theorem y_output (x y : Fin 2) :
    bellAmp (K x) (conjK (K y)) 0 0 = uniformAmp 2 (0,x,y) := by
  fin_cases x <;> fin_cases y <;>
    simp [bellAmp,K,conjK,conj_s,Fin.sum_univ_two,uniformAmp,ss] <;>
    ring_nf <;> norm_num [sq,ss,Complex.I_mul_I]

theorem y_agree : err Y Z = 0 := by
  rw [off_mass y_complete z_complete]
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  split
  · rfl
  · next h =>
    have e := born (K x) (conjK (K y))
    simp [y_output,uniformAmp,h,norm2] at e
    unfold Y Z
    linarith only [e]

theorem y_real (x i j : Fin 2) :
    (Y x i j).re = if i=j then 1/2 else 0 := by
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    simp [Y,gram,K,conj_s,ss,s,Complex.mul_re,Complex.mul_im,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem y_cross : realCross Y = 1 := by
  norm_num [realCross,rp,Fin.sum_univ_two,y_real]

theorem y_complex : cross Y = 0 := by
  linarith only [cross_nonneg y_complete,agreement y_complete z_complete,y_agree]

/-- The sum of the two ordered overlaps on the joint input includes
Bob's identity factor. -/
def jointReal (A : Family d m) (b : ℕ) :=
  ∑ x, ∑ y, if x=y then 0 else
    ∑ i, ∑ j, ∑ u : Fin b, ∑ v : Fin b,
      (if u=v then (A x i j).re else 0) * (if u=v then (A y i j).re else 0)

theorem joint_factor (A : Family d m) (b : ℕ) :
    jointReal A b = b * realCross A := by
  simp [jointReal,realCross,rp,ite_mul,mul_ite,mul_sum]

theorem y_joint : jointReal Y 2 = 2 := by
  rw [joint_factor,y_cross]; norm_num

/-- Tensor the pure pair with any normalized spectator vector. -/
theorem private_pair {e : ℕ} (W : Output 1 2 1 1 e)
    (v : Fin e → ℂ) (hv : ∑ a, norm2 (v a) = 1)
    (hw : ∀ x y a, W.F (0,x,y) 0 0 a = bellAmp (K x) (conjK (K y)) 0 0 * v a) :
    Secret W 0 := by
  apply bell_secret W (by norm_num)
  intro x y
  have h (a : Fin e) : ((starRingEnd ℂ) (s * v a) * (s * v a)).re = 1/2 * norm2 (v a) := by
    rw [map_mul,conj_s,mul_mul_mul_comm,ss]
    simp [Complex.mul_re,norm2,sq]
  simp only [coherence,Rest,Fintype.sum_prod_type,Fin.sum_univ_one,diagonalAmp,hw,y_output,
    uniformAmp,if_true]
  change (∑ a, ((starRingEnd ℂ) (s * v a) * (s * v a)).re) = _
  simp only [h,← mul_sum,hv]
  norm_num

theorem explicit_secret : Secret (uniformOutput (by norm_num : 0 < ((2:ℕ):ℝ))) 0 := by
  apply private_pair _ (fun _ => 1)
  · simp [norm2]
  · intro x y a
    rw [y_output,mul_one]
    rfl

/-- An entirely real example with two occupied levels and one unused level. -/
def R (x : Fin 2) : Op (Fin 3) (Fin 2) := fun i a =>
  if i = 2 then (if a = 1 then s else 0)
  else if i = x.castSucc ∧ a = 0 then 1 else 0

def U (x : Fin 2) := gram (R x)

theorem r_complete : POVM U := by
  refine ⟨fun x => gram_positive _,?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U,gram,Fin.sum_univ_two,R,identLoc,conj_s,ss,Fin.ext_iff]

theorem r_cross : realCross U = 1/2 := by
  norm_num [realCross,rp,Fin.sum_univ_two,Fin.sum_univ_succ,U,gram,R,
    conj_s,ss,Fin.ext_iff]
  have h : s.re * s.re + s.im * s.im = 1/2 := by
    simpa [Complex.mul_re] using congrArg Complex.re (show (starRingEnd ℂ) s * s = 1/2 by rw [conj_s,ss])
  rw [h]; norm_num

theorem r_imag : imagCost U = 0 := by
  have h (x : Fin 2) (i j : Fin 3) : (U x i j).im = 0 := by
    fin_cases x <;> fin_cases i <;> fin_cases j <;>
      norm_num [U,gram,Fin.sum_univ_two,R,conj_s,ss,Fin.ext_iff]
  simp [imagCost,h]

def embedded (o : Outcomes 1 2) (a b : Fin 2) :=
  s * ∑ i : Fin 2, R o.2.1 i.castSucc a * R o.2.2 i.castSucc b

theorem embedded_eq (o : Outcomes 1 2) (a b : Fin 2) :
    embedded o a b = if a=0 ∧ b=0 then uniformAmp 2 o else 0 := by
  rcases o with ⟨t,x,y⟩
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    norm_num [embedded,R,uniformAmp,Fin.sum_univ_two,Fin.ext_iff,s]

def embeddedOutput : Output 1 2 2 2 1 where
  F := fun o a b _ => embedded o a b
  normalized := by
    simpa [embedded_eq,Fin.sum_univ_two,norm2] using
      uniform_norm (by norm_num : 0 < ((2:ℕ):ℝ))

theorem embedded_secret : Secret embeddedOutput 0 := by
  apply bell_secret _ (by norm_num)
  intro x y
  norm_num [coherence,diagonalAmp,Rest,Fintype.sum_prod_type,Fin.sum_univ_two,
    embeddedOutput,embedded_eq,uniformAmp,Complex.mul_re]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Columns of L y are unnormalized conditional vectors on Alice's
space. A mixed conditional state can have any finite number of columns. -/
def Spans (L : Fin m → Op (Fin d) (Fin q)) :=
  ∀ v : Fin d → ℂ, (∀ y b, (∑ i, v i * L y i b) = 0) → ∀ i, v i = 0

def act (M : Loc (Fin d)) (v : Fin d → ℂ) (i : Fin d) := ∑ j, M i j * v j

theorem zero_action {A : Loc (Fin d)} (ha : positiveOp A)
    (L : Op (Fin d) (Fin q)) (h : corr A (gram L) = 0)
    (b : Fin q) (i : Fin d) : act A (fun j => L j b) i = 0 := by
  obtain ⟨p,K,rfl⟩ := ha
  rw [corr_gram] at h
  have hz (a : Fin p) : (∑ j, K j a * L j b) = 0 := by
    have hn (u : Fin p) (v : Fin q) : 0 ≤ norm2 (∑ j, K j u * L j v) :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have e := (single_le_sum (f := fun v => norm2 (∑ j, K j a * L j v))
      (fun v _ => hn a v) (mem_univ b)).trans
      ((single_le_sum (f := fun u => ∑ v, norm2 (∑ j, K j u * L j v))
        (fun u _ => sum_nonneg fun v _ => hn u v) (mem_univ a)).trans h.le)
    generalize (∑ j, K j a * L j b) = z at e ⊢
    unfold norm2 at e
    apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;>
      nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  simp only [act,gram,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,hz,mul_zero,sum_const_zero]

theorem eigen {A : Family d m} (ha : POVM A) (L : Fin m → Op (Fin d) (Fin q))
    (h : ∀ x y, x ≠ y → corr (A x) (gram (L y)) = 0)
    (x y : Fin m) (b : Fin q) (i : Fin d) :
    act (A x) (fun j => L y j b) i = if x=y then L y i b else 0 := by
  by_cases e : x=y
  · subst x
    rw [if_pos rfl]
    have t : act (∑ z, A z) (fun j => L y j b) i = L y i b := by
      rw [ha.2]
      simp [act,identLoc,ite_mul]
    simp only [act,sum_apply,sum_mul] at t
    rw [sum_comm,sum_eq_single y] at t
    · exact t
    · intro z _ hz
      exact zero_action (ha.1 z) _ (h z y hz) b i
    · simp
  rw [if_neg e]
  exact zero_action (ha.1 x) _ (h x y e) b i

theorem orthogonal {A : Family d m} (ha : POVM A) (L : Fin m → Op (Fin d) (Fin q))
    (hs : Spans L) (h : ∀ x y, x ≠ y → corr (A x) (gram (L y)) = 0)
    (x y : Fin m) (hne : x ≠ y) (i k : Fin d) :
    (∑ j, A x i j * A y j k) = 0 := by
  refine hs (fun u => ∑ j, A x i j * A y j u) ?_ k
  intro z b
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  change (∑ j, A x i j * act (A y) (fun u => L z u b) j) = 0
  by_cases e : y=z
  · subst z
    simp only [eigen ha L h,if_true]
    exact zero_action (ha.1 x) _ (h x y hne) b i
  simp [eigen ha L h,e]

theorem faithful_cross {A : Family d m} (ha : POVM A) (L : Fin m → Op (Fin d) (Fin q))
    (hs : Spans L) (h : ∀ x y, x ≠ y → corr (A x) (gram (L y)) = 0) :
    cross A = 0 := by
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  split
  · rfl
  · next hne =>
    have e (i j : Fin d) : conjM (A y) i j = A y j i := by
      obtain ⟨p,K,hK⟩ := ha.1 y
      rw [hK]
      simp [conjM,gram,mul_comm]
    rw [ip_corr]
    apply sum_eq_zero
    intro i _
    simp only [e,← Complex.re_sum,orthogonal ha L hs h x y hne,Complex.zero_re]

theorem faithful_real {A : Family d m} (ha : POVM A) (L : Fin m → Op (Fin d) (Fin q))
    (hs : Spans L) (h : ∀ x y, x ≠ y → corr (A x) (gram (L y)) = 0)
    (hr : ∀ x i j, (A x i j).im = 0) : realCross A = 0 := by
  rw [real_defect ha,faithful_cross ha L hs h]
  simp [imagCost,hr]

theorem r_obstruction : POVM U ∧ Secret embeddedOutput 0 ∧
    imagCost U = 0 ∧ cross U = 1/2 := by
  exact ⟨r_complete,embedded_secret,r_imag,by linarith only [real_defect r_complete,r_cross,r_imag]⟩

theorem y_obstruction : POVM Y ∧ POVM Z ∧ err Y Z = 0 ∧
    Secret (uniformOutput (by norm_num : 0 < ((2:ℕ):ℝ))) 0 ∧
    cross Y = 0 ∧ realCross Y = 1 :=
  ⟨y_complete,z_complete,y_agree,explicit_secret,y_complex,y_cross⟩

/-- Quantitative extension with a lower frame bound on the conditional ensemble. -/
def power (v : Fin d → ℂ) := ∑ i, norm2 (v i)
def form (M : Loc (Fin d)) (v : Fin d → ℂ) :=
  ∑ i, ((starRingEnd ℂ) (v i) * act M v i).re

theorem form_gram (T : Op (Fin d) (Fin p)) (v : Fin d → ℂ) :
    form (gram T) v = ∑ a, norm2 (∑ j, T j a * v j) := by
  simp only [form,act,gram,sum_mul]
  simp only [norm_sum,map_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  -- reorder the two input indices around the private index
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

theorem form_pos {M : Loc (Fin d)} (h : positiveOp M) (v : Fin d → ℂ) :
    0 ≤ form M v := by
  obtain ⟨_,T,rfl⟩ := h
  rw [form_gram]
  exact sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem form_sum {A : Family d m} (ha : POVM A) (v : Fin d → ℂ) :
    ∑ x, form (A x) v = power v := by
  have h : form (∑ x, A x) v = power v := by
    rw [ha.2]
    simp [form,act,power,identLoc,ite_mul,norm2,Complex.mul_re,sq]
  refine Eq.trans ?_ h
  simp only [form,act,sum_apply,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem symmetry {M : Loc (Fin d)} (h : positiveOp M) (v w : Fin d → ℂ) :
    (∑ i, ((starRingEnd ℂ) (v i) * act M w i).re) =
    ∑ i, ((starRingEnd ℂ) (w i) * act M v i).re := by
  obtain ⟨_,T,rfl⟩ := h
  simp only [act,gram,mul_sum,sum_mul,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem contraction {A : Family d m} (ha : POVM A) (v : Fin d → ℂ) (x : Fin m) :
    power (act (A x) v) ≤ form (A x) v := by
  let w := act (A x) v
  have h := form_pos (ha.1 x) (v-w)
  have b : form (A x) w ≤ power w :=
    (single_le_sum (f := fun y => form (A y) w)
      (fun y _ => form_pos (ha.1 y) w) (mem_univ x)).trans (form_sum ha w).le
  have e (i : Fin d) : act (A x) (v-w) i = act (A x) v i - act (A x) w i := by
    simp [act,mul_sub,sum_sub_distrib]
  have t : (∑ i, ((starRingEnd ℂ) (w i) * act (A x) v i).re) = power w := by
    change (∑ i, ((starRingEnd ℂ) (w i) * w i).re) = _
    simp [power,norm2,Complex.mul_re,sq]
  simp only [form,e,Pi.sub_apply,map_sub,mul_sub,sub_mul,Complex.sub_re,
    sum_sub_distrib] at h
  rw [symmetry (ha.1 x) v w,t] at h
  change power w ≤ _
  unfold form at b ⊢
  linarith

def loss (A : Family d m) (v : Fin d → ℂ) :=
  power v - ∑ x, power (act (A x) v)

theorem loss_nonneg {A : Family d m} (ha : POVM A) (v : Fin d → ℂ) :
    0 ≤ loss A v :=
  sub_nonneg.mpr ((sum_le_sum (fun x _ => contraction ha v x)).trans (form_sum ha v).le)

theorem loss_bound (A : Family d m) (v : Fin d → ℂ) (y : Fin m) :
    loss A v ≤ 2*(power v - form (A y) v) := by
  have h : power (act (A y) v) ≤ ∑ x, power (act (A x) v) :=
    single_le_sum (f := fun x => power (act (A x) v))
      (fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ y)
  refine (sub_le_sub_left h _).trans ?_
  simp only [power,form,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [norm2,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg ((v i).re - (act (A y) v i).re),
    sq_nonneg ((v i).im - (act (A y) v i).im)]

def evalRow (f v : Fin d → ℂ) := norm2 (∑ i, f i * v i)

/-- The residual columns witness a positive decomposition of the
marginal after subtracting a scalar identity. -/
def Floor (L : Fin m → Op (Fin d) (Fin q)) (c : ℝ) :=
  ∃ (r : ℕ) (V : Fin r → Fin d → ℂ), ∀ f : Fin d → ℂ,
    (∑ y, ∑ b, evalRow f (fun i => L y i b)) = c * power f + ∑ a, evalRow f (V a)

def totalError (A : Family d m) (L : Fin m → Op (Fin d) (Fin q)) :=
  ∑ y, ∑ b, (power (fun i => L y i b) - form (A y) (fun i => L y i b))

theorem floor_loss {A : Family d m} (ha : POVM A)
    {L : Fin m → Op (Fin d) (Fin q)} {c : ℝ} (h : Floor L c) :
    c * cross A ≤ ∑ y, ∑ b, loss A (fun i => L y i b) := by
  obtain ⟨r,V,hV⟩ := h
  have mass : (∑ y, ∑ b, power (fun i => L y i b)) = c*d + ∑ a, power (V a) := by
    have E (i : Fin d) :
        (∑ y, ∑ b, norm2 (L y i b)) = c + ∑ a, norm2 (V a i) := by
      simpa [evalRow,power,ite_mul,norm2,apply_ite,mul_ite] using
        hV (fun j => if i=j then 1 else 0)
    have g := congrArg (fun z : Fin d → ℝ => ∑ i, z i) (funext E)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
    unfold power
    rw [mul_comm c,sum_comm (s := (univ : Finset (Fin r)))]
    rw [← g,sum_comm (s := (univ : Finset (Fin d)))]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
  have B (x : Fin m) : (∑ y, ∑ b, power (act (A x) (fun i => L y i b))) =
      c * ip (A x) (A x) + ∑ a, power (act (A x) (V a)) := by
    have e : ip (A x) (A x) = ∑ i, power (A x i) := by simp [ip,power,norm2,sq]
    rw [e,mul_sum]
    simp only [power,act]
    rw [sum_comm (s := (univ : Finset (Fin r)))]
    rw [← sum_add_distrib]
    calc
      _ = ∑ i, ∑ y, ∑ b, evalRow (A x i) (fun j => L y j b) := by
        rw [sum_comm (s := (univ : Finset (Fin d)))]
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
        rfl
      _ = _ := sum_congr rfl fun i _ => hV (A x i)
  have R : 0 ≤ ∑ a, loss A (V a) := sum_nonneg fun a _ => loss_nonneg ha _
  simp only [loss,sum_sub_distrib] at R ⊢
  have J : (∑ y, ∑ b, ∑ x, power (act (A x) (fun i => L y i b))) =
      ∑ x, ∑ y, ∑ b, power (act (A x) (fun i => L y i b)) := by
    rw [sum_comm (s := (univ : Finset (Fin m))) (f := fun x y =>
      ∑ b, power (act (A x) (fun i => L y i b)))]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
  rw [mass,J]
  simp only [B,sum_add_distrib,← mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin r)))] at R
  rw [← ip_total ha]
  linarith

theorem robust {A : Family d m} (ha : POVM A)
    {L : Fin m → Op (Fin d) (Fin q)} {c : ℝ} (h : Floor L c) :
    c * cross A ≤ 2 * totalError A L := by
  refine (floor_loss ha h).trans ?_
  simp only [totalError,mul_sum]
  exact sum_le_sum fun y _ => sum_le_sum fun b _ => loss_bound _ _ _

theorem error_law {A : Family d m} (ha : POVM A)
    (L : Fin m → Op (Fin d) (Fin q)) :
    totalError A L = ∑ y, ∑ x, if x=y then 0 else corr (A x) (gram (L y)) := by
  have e (x y : Fin m) : corr (A x) (gram (L y)) =
      ∑ b, form (A x) (fun i => L y i b) := by
    obtain ⟨_,T,hT⟩ := ha.1 x
    rw [hT,corr_gram,sum_comm]
    simp only [form_gram]
  apply sum_congr rfl
  intro y _
  simp only [e,← form_sum ha,sum_sub_distrib]
  rw [sum_comm]
  let r (x : Fin m) := ∑ b, form (A x) (fun i => L y i b)
  change (∑ x, r x) - r y = ∑ x, if x=y then 0 else r x
  rw [sub_eq_iff_eq_add]
  conv_rhs =>
    rhs
    rw [show r y = ∑ x, if x=y then r x else 0 by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem robust_real {A : Family d m} (ha : POVM A)
    {L : Fin m → Op (Fin d) (Fin q)} {c : ℝ} (h : Floor L c)
    (hr : ∀ x i j, (A x i j).im = 0) :
    c * realCross A ≤ 2 * totalError A L := by
  rw [real_defect ha,show imagCost A = 0 by simp [imagCost,hr],add_zero]
  exact robust ha h


theorem floor_of_gram {L : Fin m → Op (Fin d) (Fin q)} {c : ℝ}
    (h : positiveOp ((∑ y, gram (L y)) - (c : ℂ) • (identLoc : Loc (Fin d)))) :
    Floor L c := by
  obtain ⟨r,T,hT⟩ := h
  refine ⟨r,fun a i => T i a,?_⟩
  intro f
  have e : (∑ y, form (gram (L y)) f) = form (∑ y, gram (L y)) f := by
    simp only [form,act,sum_apply,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have g : form (∑ y, gram (L y)) f = c * power f + form (gram T) f := by
    rw [sub_eq_iff_eq_add.mp hT]
    simp only [form,act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_add,Complex.add_re,power,mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [identLoc,mul_ite,ite_mul,Complex.mul_re,Complex.mul_im,norm2]
    ring
  rw [← e] at g
  simp only [form_gram] at g
  simpa only [evalRow,mul_comm] using g

theorem weighted {T : Type} [Fintype T] (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (A : T → Family d m) (L : T → Fin m → Op (Fin d) (Fin q))
    (b : ℕ) (c : T → ℝ) (hc : ∀ t, 0 < c t)
    (ha : ∀ t, POVM (A t)) (hL : ∀ t, Floor (L t) (c t))
    (hr : ∀ t x i j, (A t x i j).im = 0) :
    (∑ t, w t * jointReal (A t) b) ≤
      ∑ t, w t * (b * (2 * totalError (A t) (L t) / c t)) := by
  apply sum_le_sum
  intro t _
  rw [joint_factor]
  apply mul_le_mul_of_nonneg_left _ (hw t)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg b)
  rw [le_div_iff₀ (hc t),mul_comm]
  exact robust_real (ha t) (hL t) (hr t)

end Lockability.Instrument.Sharpness

namespace Lockability.Instrument.Transport
open Sharpness
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n d m r q : ℕ}

def trn (K : Op (Fin n) (Fin d)) : Op (Fin d) (Fin n) := fun i j => K j i

theorem conj_chain (K : Op (Fin n) (Fin d)) (V : Op (Fin d) (Fin r)) :
    conjK (chain K V) = chain (conjK K) (conjK V) := by
  funext i j
  simp [chain,conjK]

theorem trn_chain (K : Op (Fin n) (Fin d)) (V : Op (Fin d) (Fin r)) :
    trn (chain K V) = chain (trn V) (trn K) := by
  funext i j
  simp [chain,trn,mul_comm]

theorem back_chain (K : Op (Fin n) (Fin d)) (X : Loc (Fin d)) :
    back K X = chain (conjK K) (chain X (trn K)) := by
  funext i j
  simp only [back,chain,conjK,trn,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem compose (K : Op (Fin n) (Fin d)) (V : Op (Fin d) (Fin r)) (X : Loc (Fin r)) :
    back K (back V X) = back (chain K V) X := by
  simp only [back_chain,conj_chain,trn_chain,assoc_op]

theorem unit_back (X : Loc (Fin d)) : back (wire (Fin d)) X = X := by
  funext i j
  simp [back,wire,identLoc,apply_ite,ite_mul,mul_ite]

def pull (K : Op (Fin n) (Fin d)) (A : Family d m) : Family n m :=
  fun x => back K (A x)

theorem recover {K : Op (Fin n) (Fin d)} {J : Op (Fin d) (Fin n)}
    (h : chain J K = wire _) (A : Family d m) :
    pull J (pull K A) = A := by
  funext x
  rw [pull,pull,compose,h,unit_back]

theorem compressed {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) (V : Op (Fin r) (Fin d)) (A : Family d m) :
    pull J (pull (chain F V) A) = pull V A := by
  funext x
  rw [pull,pull,compose,← assoc_op,h,start_op]
  rfl

theorem pull_povm (V : Op (Fin r) (Fin d)) (hv : gram V = identLoc)
    {A : Family d m} (ha : POVM A) : POVM (pull V A) := by
  constructor
  · intro x
    obtain ⟨p,L,e⟩ := ha.1 x
    exact ⟨p,chain V L,by rw [pull,e,chain_gram]⟩
  · have e : (∑ x, pull V A x) = back V (∑ x, A x) := by
      funext i j
      simp only [pull,back,sum_apply,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    rw [e,ha.2,back_id,hv]

def metric (J : Op (Fin r) (Fin n)) := chain (trn J) (conjK J)
def pair (G X Y : Loc (Fin n)) := traceR (chain X (chain G (chain Y G)))
def weightedCross (G : Loc (Fin n)) (E : Family n m) :=
  ∑ x, ∑ y, if x=y then 0 else pair G (E x) (E y)

theorem gram_eq (K : Op (Fin n) (Fin d)) : gram K = chain (conjK K) (trn K) := rfl

theorem sandwich {K : Op (Fin n) (Fin d)} {J : Op (Fin d) (Fin n)}
    (h : chain J K = wire _) (X Y : Loc (Fin d)) :
    chain (back K X) (chain (metric J) (back K Y)) = back K (chain X Y) := by
  have a : chain (trn K) (trn J) = wire _ := by
    rw [← trn_chain,h]
    funext i j
    simp [trn,wire,identLoc,eq_comm]
  have b : chain (conjK J) (conjK K) = wire _ := by
    rw [← conj_chain,h]
    funext i j
    simp [conjK,wire,identLoc,apply_ite]
  simp only [back_chain,metric,assoc_op]
  rw [← assoc_op (trn K) (trn J),a,start_op,← assoc_op (conjK J) (conjK K),b,start_op]

theorem cyclic (U : Op (Fin n) (Fin d)) (V : Op (Fin d) (Fin n)) :
    traceR (chain U V) = traceR (chain V U) := by
  simp only [traceR,chain,Complex.re_sum]
  rw [sum_comm]
  simp only [mul_comm]

theorem ip_trace {Y : Loc (Fin d)} (hy : positiveOp Y) (X : Loc (Fin d)) :
    ip X Y = traceR (chain X Y) := by
  have h (i j : Fin d) : conjM Y i j = Y j i := by
    obtain ⟨_,K,rfl⟩ := hy
    simp [conjM,gram,mul_comm]
  rw [ip_corr]
  simp only [corr,traceR,chain,Complex.re_sum,h]

theorem pair_eq (J : Op (Fin r) (Fin n)) (X : Loc (Fin n)) {Y : Loc (Fin n)}
    (hy : positiveOp Y) : pair (metric J) X Y = ip (back J X) (back J Y) := by
  have b : positiveOp (back J Y) := by
    obtain ⟨_,T,rfl⟩ := hy
    exact ⟨_,chain J T,(chain_gram _ _).symm⟩
  rw [ip_trace b]
  simp only [pair,back_chain,metric,assoc_op]
  rw [cyclic (conjK J)]
  simp only [assoc_op]

theorem weighted_eq (J : Op (Fin r) (Fin n)) {E : Family n m}
    (he : ∀ y, positiveOp (E y)) :
    weightedCross (metric J) E = Sharpness.cross (pull J E) := by
  simp only [weightedCross,Sharpness.cross,pull,pair_eq J _ (he _)]

theorem pull_pos (K : Op (Fin n) (Fin d)) {A : Family d m} (ha : POVM A)
    (x : Fin m) : positiveOp (pull K A x) := by
  obtain ⟨_,L,h⟩ := ha.1 x
  exact ⟨_,chain K L,by rw [pull,h,chain_gram]⟩

theorem transfer {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) (V : Op (Fin r) (Fin d)) {A : Family d m} (ha : POVM A) :
    weightedCross (metric J) (pull (chain F V) A) = Sharpness.cross (pull V A) := by
  rw [weighted_eq J (pull_pos _ ha),compressed h]

theorem bound {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) (V : Op (Fin r) (Fin d)) (hv : gram V = identLoc)
    {A : Family d m} (ha : POVM A) {L : Fin m → Op (Fin r) (Fin q)} {c : ℝ}
    (hl : Floor L c) :
    c * weightedCross (metric J) (pull (chain F V) A) ≤ 2 * totalError (pull V A) L := by
  rw [transfer h V ha]
  exact robust (pull_povm V hv ha) hl

def inverseOn (G W : Loc (Fin n)) := chain G (chain W G) = G

theorem available {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) : inverseOn (gram F) (metric J) := by
  have b := sandwich h identLoc identLoc
  have e : chain (identLoc : Loc (Fin r)) (identLoc : Loc (Fin r)) = identLoc := start_op _
  rw [e,back_id] at b
  exact b

theorem inside {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) {W : Loc (Fin n)} (hw : inverseOn (gram F) W) :
    chain (trn F) (chain W (conjK F)) = wire _ := by
  have u : back J (gram F) = wire _ := by
    rw [← chain_gram,h,wire_gram]
    rfl
  have e : back F (chain (trn F) (chain W (conjK F))) = gram F := by
    unfold inverseOn at hw
    rw [gram_eq] at hw
    rw [back_chain,gram_eq]
    simpa only [assoc_op] using hw
  have g := congrArg (back J) e
  rwa [compose,h,unit_back,u] at g

theorem inverse_pair (F : Op (Fin n) (Fin d)) (W : Loc (Fin n))
    (h : chain (trn F) (chain W (conjK F)) = wire _)
    (X : Loc (Fin d)) {Y : Loc (Fin d)} (hy : positiveOp Y) :
    pair W (back F X) (back F Y) = ip X Y := by
  rw [ip_trace hy]
  simp only [pair,back_chain,assoc_op]
  rw [cyclic (conjK F)]
  simp only [assoc_op]
  rw [h,stop_op,← assoc_op W (conjK F),← assoc_op (trn F) (chain W (conjK F)),h,start_op] 

theorem intrinsic {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) {W : Loc (Fin n)} (hw : inverseOn (gram F) W)
    (V : Op (Fin r) (Fin d)) {A : Family d m} (ha : POVM A) :
    weightedCross W (pull (chain F V) A) = Sharpness.cross (pull V A) := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split
  · rfl
  · simp only [pull,← compose]
    exact inverse_pair F W (inside h hw) _ (pull_pos V ha y)

theorem intrinsic_bound {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) {W : Loc (Fin n)} (hw : inverseOn (gram F) W)
    (V : Op (Fin r) (Fin d)) (hv : gram V = identLoc)
    {A : Family d m} (ha : POVM A) {L : Fin m → Op (Fin r) (Fin q)} {c : ℝ}
    (hl : Floor L c) :
    c * weightedCross W (pull (chain F V) A) ≤ 2 * totalError (pull V A) L := by
  rw [intrinsic h hw V ha]
  exact robust (pull_povm V hv ha) hl

/-- A successful filter and its complementary outcome at each site. -/
def left : Loc (Fin 2) := fun i j => if i=j then 4/5 else 1/5
def right : Loc (Fin 2) := fun i j => if i=j then 4/5 else -(1/5)
def leftFail : Loc (Fin 2) := fun i j => if i=j then 2/5 else -(2/5)
def rightFail : Loc (Fin 2) := fun _ _ => 2/5
def undo : Loc (Fin 2) := fun i j => if i=j then 4/3 else -(1/3)
def read (x : Fin 2) : Op (Fin 2) (Fin 1) := fun i _ => if x=i then 1 else 0
def basis (x : Fin 2) := gram (read x)

theorem filters :
    gram left + gram leftFail = identLoc ∧ gram right + gram rightFail = identLoc := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [map_ofNat,gram,left,right,leftFail,rightFail,Fin.sum_univ_two,identLoc]

theorem undo_left : chain undo left = wire _ := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chain,left,undo,Fin.sum_univ_two,wire,identLoc]

theorem basis_complete : POVM basis := by
  refine ⟨fun x => gram_positive _,?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis,read,gram,Fin.sum_univ_two,identLoc]

theorem basis_zero : Sharpness.cross basis = 0 := by
  norm_num [Sharpness.cross,basis,read,ip,gram,Fin.sum_univ_two]

theorem raw : Sharpness.cross (pull left basis) = 128/625 := by
  norm_num [map_ofNat,Sharpness.cross,pull,back,left,basis,read,ip,gram,Fin.sum_univ_two,
    Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im]

theorem corrected : weightedCross (metric undo) (pull left basis) = 0 := by
  rw [weighted_eq _ (pull_pos _ basis_complete),recover undo_left,basis_zero]

theorem successful (x y : Fin 2) :
    Sharpness.bellAmp (chain left (read x)) (chain right (read y)) 0 0 =
      3/5 * uniformAmp 2 (0,x,y) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [Sharpness.bellAmp,chain,left,right,read,Fin.sum_univ_two,uniformAmp] <;> ring

theorem success_mass :
    (∑ x, ∑ y, norm2 (Sharpness.bellAmp (chain left (read x)) (chain right (read y)) 0 0)) = 9/25 := by
  norm_num [successful,uniformAmp,Fin.sum_univ_two,norm2,Complex.mul_re,Complex.mul_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem branch_example :
    Secret (uniformOutput (by norm_num : 0 < ((2:ℕ):ℝ))) 0 ∧
    Sharpness.cross basis = 0 ∧ Sharpness.cross (pull left basis) = 128/625 ∧
    weightedCross (metric undo) (pull left basis) = 0 :=
  ⟨explicit_secret,basis_zero,raw,corrected⟩

/-- Construct the compressed range of an arbitrary finite branch. -/
theorem factor (K : Op (Fin n) (Fin d)) :
    ∃ (r : ℕ) (F : Op (Fin n) (Fin r)) (J : Op (Fin r) (Fin n))
      (V : Op (Fin r) (Fin d)),
      K = chain F V ∧ chain J F = wire _ ∧ gram V = identLoc := by
  let U := EuclideanSpace.equiv (Fin d) ℂ
  let v := fun i => U.symm (K i)
  let S := Submodule.span ℂ (Set.range v)
  let w : Fin n → S := fun i => ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  let r := FiniteDimensional.finrank ℂ S
  let B : OrthonormalBasis (Fin r) ℂ S := stdOrthonormalBasis ℂ S
  let E := EuclideanSpace.equiv (Fin r) ℂ
  let F : Op (Fin n) (Fin r) := fun i => E (B.repr (w i))
  let V : Op (Fin r) (Fin d) := fun i => U (B i : S)
  have gen (i : Fin r) : ∃ c : Fin n → ℂ, ∑ j, c j • w j = B i := by
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp (show (B i).val ∈
      Submodule.span ℂ (Set.range v) from (B i).property)
    refine ⟨c,Subtype.ext ?_⟩
    change S.subtype (∑ j, c j • w j) = _
    rw [map_sum]
    simp only [map_smul]
    exact hc
  choose J hj using gen
  refine ⟨r,F,J,V,?_,?_,?_⟩
  · funext i j
    have e := congrArg (fun a : S => U (S.subtype a)) (B.sum_repr (w i))
    dsimp only at e
    simp only [map_sum,map_smul] at e
    have b : U (S.subtype (w i)) = K i := U.apply_symm_apply _
    rw [b] at e
    have h := congrFun e.symm j
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h
  · funext i j
    have e := congrArg (fun a : S => E (B.repr a)) (hj i)
    dsimp only at e
    simp only [map_sum,map_smul,B.repr_self] at e
    have g := congrFun e j
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul] at g
    refine g.trans ?_
    change EuclideanSpace.single i (1:ℂ) j = _
    simp [EuclideanSpace.single_apply,wire,identLoc,eq_comm]
  · funext i j
    have g := (orthonormal_iff_ite.mp B.orthonormal) i j
    change inner (𝕜 := ℂ) (B i).val (B j).val = _ at g
    rw [EuclideanSpace.inner_eq_star_dotProduct] at g
    exact g

theorem embed_corr (V : Op (Fin r) (Fin d)) {X : Loc (Fin d)}
    (hx : positiveOp X) (L : Op (Fin r) (Fin q)) :
    corr (back V X) (gram L) = corr X (gram (chain (trn V) L)) := by
  obtain ⟨p,T,rfl⟩ := hx
  rw [← chain_gram,corr_gram,corr_gram]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  congr 1
  simp only [chain,trn,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem embed_error (V : Op (Fin r) (Fin d)) (hv : gram V = identLoc)
    {A : Family d m} (ha : POVM A) (L : Fin m → Op (Fin r) (Fin q)) :
    totalError (pull V A) L = totalError A (fun y => chain (trn V) (L y)) := by
  rw [error_law (pull_povm V hv ha),error_law ha]
  simp only [pull,embed_corr V (ha.1 _) _]

theorem arbitrary_branch (K : Op (Fin n) (Fin d)) :
    ∃ (r : ℕ) (V : Op (Fin r) (Fin d)), gram V = identLoc ∧
      (∃ W, inverseOn (gram K) W) ∧
      ∀ W, inverseOn (gram K) W → ∀ (m : ℕ) (A : Family d m), POVM A →
        weightedCross W (pull K A) = Sharpness.cross (pull V A) ∧
        ∀ (q : ℕ) (L : Fin m → Op (Fin r) (Fin q)) (c : ℝ), Floor L c →
          c * weightedCross W (pull K A) ≤
            2 * totalError A (fun y => chain (trn V) (L y)) := by
  obtain ⟨r,F,J,V,rfl,h,hv⟩ := factor K
  have e : gram (chain F V) = gram F := by rw [chain_gram,hv,back_id]
  refine ⟨r,V,hv,⟨metric J,by rw [e]; exact available h⟩,?_⟩
  intro W hw m A ha
  rw [e] at hw
  refine ⟨intrinsic h hw V ha,?_⟩
  intro q L c hl
  rw [← embed_error V hv ha L]
  exact intrinsic_bound h hw V hv ha hl

end Lockability.Instrument.Transport

namespace Lockability.Instrument.Prediction
open Sharpness Transport Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n m r d : ℕ}

def bil (M : Loc (Fin n)) (u v : Fin n → ℂ) :=
  ∑ i, ((starRingEnd ℂ) (u i) * act M v i).re

def cost (E : Family n m) (x : Fin m) (v q : Fin n → ℂ) :=
  form (E x) v - 2 * bil (E x) q v + form (∑ y, E y) q

theorem scale_pos {E : Family n m} (he : ∀ y, positiveOp (E y))
    (x : Fin m) (v q : Fin n → ℂ) (s : ℝ) :
    0 ≤ s^2 * form (E x) v - 2*s*bil (E x) q v + form (∑ y, E y) q := by
  have hd : form (E x) q ≤ form (∑ y, E y) q := by
    refine le_trans (single_le_sum (f := fun y => form (E y) q)
      (fun y _ => form_pos (he y) q) (mem_univ x)) ?_
    apply le_of_eq
    simp only [form,act,sum_apply,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have h := form_pos (he x) (fun i => (s:ℂ)*v i-q i)
  have a (i : Fin n) : act (E x) (fun j => (s:ℂ)*v j-q j) i =
      (s:ℂ)*act (E x) v i - act (E x) q i := by
    simp only [act,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  have u : form (E x) (fun i => (s:ℂ)*v i-q i) = s^2 * form (E x) v -
      s * bil (E x) q v - s * bil (E x) v q + form (E x) q := by
    simp only [form,bil,a,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have b : bil (E x) v q = bil (E x) q v := symmetry (he x) _ _
  rw [u,b] at h
  linarith only [hd,h]

theorem cost_pos {E : Family n m} (he : ∀ y, positiveOp (E y))
    (x : Fin m) (v q : Fin n → ℂ) : 0 ≤ cost E x v q := by
  simpa [cost] using scale_pos he x v q 1

theorem estimate {E : Family n m} (he : ∀ y, positiveOp (E y))
    (x : Fin m) (v q : Fin n → ℂ) (s : ℝ) :
    s * (form (∑ y, E y) q - form (E x) v) ≤
      (1+s)*cost E x v q + s^2 * form (E x) v := by
  unfold cost
  linarith only [scale_pos he x v q (1+s)]

theorem compare {E L : Family n m} (he : ∀ y, positiveOp (E y))
    (hl : ∀ y, positiveOp (L y)) (ht : ∑ y, E y = ∑ y, L y)
    (x : Fin m) (v q : Fin n → ℂ) {s : ℝ} (hs : 0 < s) :
    s * |form (E x) v - form (L x) v| ≤
      (1+s)*(cost E x v q + cost L x v q) +
      s^2 * (form (E x) v + form (L x) v) := by
  have a := estimate he x v q s
  have b := estimate he x v q (-s)
  rw [ht] at a b
  rcases le_total (form (E x) v) (form (L x) v) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [a,estimate hl x v q (-s),mul_nonneg hs.le (cost_pos hl x v q)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [b,estimate hl x v q s,mul_nonneg hs.le (cost_pos he x v q)]

def unit (i j : Fin n) : ℂ := if i=j then 1 else 0

/-- A dimension-free estimate by testing a positive quadratic form
on all two-coordinate vectors. -/
def minor (v : Fin n → ℂ) (i j k : Fin n) :=
  (starRingEnd ℂ) (v j) * unit i k - (starRingEnd ℂ) (v i) * unit j k

theorem minor_row (f v : Fin n → ℂ) :
    (∑ i, ∑ j, evalRow f (minor v i j)) =
    2*(power f * power v - evalRow f v) := by
  have e (i j : Fin n) : (∑ k, f k * minor v i j k) =
      f i * (starRingEnd ℂ) (v j) - f j * (starRingEnd ℂ) (v i) := by
    simp [minor,unit,mul_sub,sum_sub_distrib,mul_ite]
  have a (i j : Fin n) :
      evalRow f (minor v i j) = norm2 (f i) * norm2 (v j) + norm2 (f j) * norm2 (v i)
        - 2 * ((starRingEnd ℂ) (f i * v i) * (f j * v j)).re := by
    rw [evalRow,e]
    simp [norm2,Complex.mul_re,Complex.mul_im]
    ring
  simp only [a,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  rw [evalRow,norm_sum (fun i => f i * v i)]
  unfold power
  ring

theorem minor_power (v : Fin n → ℂ) :
    (∑ i, ∑ j, power (minor v i j)) = 2*((n:ℝ)*power v - power v) := by
  have e (k : Fin n) (w : Fin n → ℂ) : evalRow (unit k) w = norm2 (w k) := by
    simp [unit,evalRow,ite_mul]
  have h (k : Fin n) : power (unit k) = 1 := by
    simp [power,unit,norm2,apply_ite,ite_pow]
  have b (k : Fin n) := minor_row (unit k) v
  simp only [e,h,one_mul] at b
  change (∑ i, ∑ j, ∑ k, norm2 (minor v i j k)) = _
  calc
    _ = ∑ k, ∑ i, ∑ j, norm2 (minor v i j k) := by
      conv_lhs =>
        arg 2
        ext i
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      simp only [b,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rfl

theorem minor_act (X : Loc (Fin n)) (v : Fin n → ℂ) :
    (∑ i, ∑ j, power (act X (minor v i j))) =
      2*(ip X X * power v - power (act X v)) := by
  have e : ip X X = ∑ k, power (X k) := by simp [ip,power,norm2,sq]
  change (∑ i, ∑ j, ∑ k, evalRow (X k) (minor v i j)) = _
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm,e]
  simp only [minor_row,← mul_sum,sum_sub_distrib,← sum_mul]
  rfl

theorem loss_le {A : Family n m} (ha : POVM A) (v : Fin n → ℂ) :
    loss A v ≤ Sharpness.cross A * power v := by
  have H : 0 ≤ ∑ i, ∑ j, loss A (minor v i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => loss_nonneg ha _
  have e : (∑ i, ∑ j, ∑ x, power (act (A x) (minor v i j))) =
      ∑ x, ∑ i, ∑ j, power (act (A x) (minor v i j)) := by
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
  simp only [loss,sum_sub_distrib] at H
  rw [minor_power,e] at H
  simp only [minor_act,← mul_sum,sum_sub_distrib,← sum_mul] at H
  unfold loss
  linarith only [H,congrArg (fun z => z * power v) (ip_total ha)]

def applyK (F : Op (Fin n) (Fin r)) (v : Fin n → ℂ) (i : Fin r) :=
  ∑ j, F j i * v j

theorem composeK {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) (v : Fin r → ℂ) :
    applyK F (applyK J v) = v := by
  funext i
  have a : applyK F (applyK J v) i = applyK (chain J F) v i := by
    simp only [applyK,chain,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  rw [a,h]
  simp [applyK,wire,identLoc,ite_mul]

theorem bil_back (F : Op (Fin n) (Fin r)) (X : Loc (Fin r)) (u v : Fin n → ℂ) :
    bil (back F X) u v = bil X (applyK F u) (applyK F v) := by
  unfold bil act applyK
  simp only [back,map_sum,map_mul,sum_mul]
  simp only [mul_sum,Complex.re_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
    arg 2
    ext j
    rw [sum_comm]
  rw [exchange]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  congr 1
  ring

theorem form_back (F : Op (Fin n) (Fin r)) (X : Loc (Fin r)) (v : Fin n → ℂ) :
    form (back F X) v = form X (applyK F v) := bil_back F X v v

theorem form_gram_eq (F : Op (Fin n) (Fin r)) (v : Fin n → ℂ) :
    form (gram F) v = power (applyK F v) := form_gram F v

theorem sum_pull (F : Op (Fin n) (Fin r)) {A : Family r m} (ha : POVM A) :
    (∑ x, Transport.pull F A x) = gram F := by
  rw [← back_id,← ha.2]
  funext i j
  simp only [Transport.pull,back,sum_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

theorem predictor {F : Op (Fin n) (Fin r)} {J : Op (Fin r) (Fin n)}
    (h : chain J F = wire _) {A : Family r m} (ha : POVM A) (v : Fin n → ℂ) :
    ∃ q : Fin m → Fin n → ℂ, (∑ x, cost (Transport.pull F A) x v (q x)) ≤
       weightedCross (metric J) (Transport.pull F A) * form (gram F) v := by
  let w := applyK F v
  let q := fun x => applyK J (act (A x) w)
  have e (x : Fin m) : cost (Transport.pull F A) x v (q x) =
      form (A x) w - power (act (A x) w) := by
    have b : bil (A x) (act (A x) w) w = power (act (A x) w) := by
      simp [bil,power,norm2,Complex.mul_re,sq]
    rw [cost,sum_pull F ha,form_gram_eq,Transport.pull,form_back,bil_back]
    simp only [q,composeK h]
    change form (A x) w - 2 * bil (A x) (act (A x) w) w + _ = _
    rw [b]
    ring
  refine ⟨q,?_⟩
  simp only [e,sum_sub_distrib,form_sum ha]
  rw [weighted_eq _ (pull_pos F ha),recover h,form_gram_eq]
  exact loss_le ha w

variable {T : ℕ → Type} [∀ i, Fintype (T i)]
variable (π : (j i : ℕ) → T i → T j) (E L : (i : ℕ) → T i → Family n m)

structure History : Prop where
  posE : ∀ i t x, positiveOp (E i t x)
  posL : ∀ i t x, positiveOp (L i t x)
  same : ∀ i t, ∑ x, E i t x = ∑ x, L i t x
  bound : ∀ i v, (∑ t, ∑ x, form (L i t x) v) ≤ power v
  fixed : ∀ j x (f : T j → Fin n → ℂ),
    Tendsto (fun i => ∑ t, form (E i t x) (f (π j i t))) atTop
      (𝓝 (∑ u, form (L j u x) (f u)))
  consistent : ∀ j i, j ≤ i → ∀ x (f : T j → Fin n → ℂ),
    (∑ t, form (L i t x) (f (π j i t))) = ∑ u, form (L j u x) (f u)

def Predictable := ∀ (v : Fin n → ℂ) (δ : ℝ), 0 < δ →
  ∃ (j : ℕ) (q : T j → Fin m → Fin n → ℂ),
    (∑ u, ∑ x, cost (L j u) x v (q u x)) ≤ δ

theorem cost_form {A : Family n m} (ha : ∀ y, positiveOp (A y))
    (x : Fin m) (v q : Fin n → ℂ) :
    cost A x v q = (∑ y, form (A y) q) + form (A x) (v-q) - form (A x) q := by
  have h : form (∑ y, A y) q = ∑ y, form (A y) q := by
    simp only [form,act,sum_apply,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm (s := (univ : Finset (Fin m)))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have g : form (A x) (v-q) =
      form (A x) v - bil (A x) q v - bil (A x) v q + form (A x) q := by
    simp only [form,bil,act,Pi.sub_apply,map_sub,mul_sub,sub_mul,sum_sub_distrib,Complex.sub_re]
    simp only [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have b : bil (A x) v q = bil (A x) q v := symmetry (ha x) _ _
  rw [cost,h,g,b]
  ring

theorem cost_limit (h : History π E L) (j : ℕ) (v : Fin n → ℂ)
    (q : T j → Fin m → Fin n → ℂ) :
    Tendsto (fun i => ∑ t, ∑ x, cost (E i t) x v (q (π j i t) x)) atTop
      (𝓝 (∑ u, ∑ x, cost (L j u) x v (q u x))) := by
  have e (i : ℕ) : (∑ t, ∑ x, cost (E i t) x v (q (π j i t) x)) =
      ∑ x, ∑ t, cost (E i t) x v (q (π j i t) x) := sum_comm
  simp only [e]
  rw [sum_comm (s := (univ : Finset (T j)))]
  apply tendsto_finset_sum
  intro x _
  simp only [cost_form (h.posE _ _),cost_form (h.posL _ _),sum_sub_distrib,sum_add_distrib]
  have H := tendsto_finset_sum (univ : Finset (Fin m)) (fun y _ =>
    h.fixed j y (fun t => q t x))
  have G := (H.add (h.fixed j x (fun t => v-q t x))).sub (h.fixed j x (fun t => q t x))
  simp_rw [sum_comm (s := (univ : Finset (T j))) (t := (univ : Finset (Fin m)))]
  refine G.congr' (Eventually.of_forall ?_)
  intro i
  rw [sum_comm]

theorem lift_cost (h : History π E L) (j i : ℕ) (hi : j ≤ i) (v : Fin n → ℂ)
    (q : T j → Fin m → Fin n → ℂ) :
    (∑ t, ∑ x, cost (L i t) x v (q (π j i t) x)) =
      ∑ u, ∑ x, cost (L j u) x v (q u x) := by
  rw [sum_comm,sum_comm (s := (univ : Finset (T j)))]
  apply sum_congr rfl
  intro x _
  simp only [cost_form (h.posL _ _),sum_sub_distrib,sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (T j)))]
  rw [h.consistent j i hi x (fun t => v-q t x),h.consistent j i hi x (fun t => q t x)]
  simp only [h.consistent j i hi _ (fun t => q t x)]

def distance (i : ℕ) (v : Fin n → ℂ) :=
  ∑ t, ∑ x, |form (E i t x) v - form (L i t x) v|

theorem distance_bound (h : History π E L) (i : ℕ) (v : Fin n → ℂ)
    (q : T i → Fin m → Fin n → ℂ) {s : ℝ} (hs : 0 < s) :
    s * distance E L i v ≤
      (1+s)*((∑ t, ∑ x, cost (E i t) x v (q t x)) +
      ∑ t, ∑ x, cost (L i t) x v (q t x)) + s^2*(power v + power v) := by
  have ht (t : T i) : (∑ x, form (E i t x) v) = ∑ x, form (L i t x) v := by
    have e (A : Family n m) : form (∑ x, A x) v = ∑ x, form (A x) v := by
      simp only [form,act,sum_apply,sum_mul,mul_sum,Complex.re_sum]
      rw [sum_comm (s := (univ : Finset (Fin m)))]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
    rw [← e,← e,h.same]
  have hb : (∑ t, ∑ x, form (E i t x) v) ≤ power v := by
    simp only [ht]
    exact h.bound _ _
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hb (h.bound i v)) (sq_nonneg _)))
  simp only [distance,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro x _
  exact compare (h.posE i t) (h.posL i t) (h.same i t) x v (q t x) hs

theorem converge (h : History π E L) (hp : Predictable L) (v : Fin n → ℂ) :
    Tendsto (fun i => distance E L i v) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  intro ε he
  have hv : 0 ≤ power v := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  let s := ε / (4*power v + 1)
  have hs : 0 < s := div_pos he (by positivity)
  have es : s * (4*power v + 1) = ε := div_mul_cancel₀ _ (by positivity)
  let δ := s*ε/(8*(1+s))
  have hd : 0 < δ := div_pos (by positivity) (by positivity)
  have ed : δ*(8*(1+s)) = s*ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j,q,hq⟩ := hp v δ hd
  have e := cost_limit π E L h j v q
  filter_upwards [eventually_ge_atTop j,e.eventually (gt_mem_nhds
    (hq.trans_lt (show δ < 2*δ by linarith)))] with i hi hb
  have b := distance_bound π E L h i v (fun t => q (π j i t)) hs
  rw [lift_cost π E L h j i hi v q] at b
  apply lt_of_mul_lt_mul_left _ hs.le
  have u := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hb hq)
    (show 0 < 1+s by positivity)
  linarith only [b,u,ed,congrArg (fun z => s*z) es,sq_nonneg s,mul_pos hs he]

theorem gram_trace (F : Op (Fin n) (Fin r)) :
    traceR (gram F) = ∑ a, power (fun i => F i a) := by
  simp only [traceR,gram,Complex.re_sum,power,norm2,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,neg_mul,sub_neg_eq_add,sq]
  rw [sum_comm]

theorem gram_le (F : Op (Fin n) (Fin r)) (v : Fin n → ℂ) :
    form (gram F) v ≤ traceR (gram F) * power v := by
  rw [form_gram,gram_trace,sum_mul]
  apply sum_le_sum
  intro a _
  let f := fun i => F i a
  have h : 0 ≤ ∑ i, ∑ j, evalRow f (minor v i j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [minor_row] at h
  change evalRow f v ≤ power f * power v
  linarith only [h]

def Physical (A : Family n m) :=
  ∃ (d : ℕ) (K : Op (Fin n) (Fin d)) (B : Family d m), POVM B ∧ A = Transport.pull K B

theorem local_predict {A : Family n m} (h : Physical A)
    {W : Loc (Fin n)} (hw : inverseOn (∑ x, A x) W) (v : Fin n → ℂ) :
    ∃ q : Fin m → Fin n → ℂ, (∑ x, cost A x v (q x)) ≤
       traceR (∑ x, A x) * weightedCross W A * power v := by
  obtain ⟨d,K,B,hb,rfl⟩ := h
  obtain ⟨r,F,J,V,rfl,hj,hv⟩ := Transport.factor K
  have e : Transport.pull (chain F V) B = Transport.pull F (Transport.pull V B) := by
    funext x
    exact (compose F V _).symm
  have h' := pull_povm V hv hb
  have b : (∑ x, Transport.pull (chain F V) B x) = gram F := by rw [e,sum_pull F h']
  rw [b] at hw ⊢
  rw [intrinsic hj hw V hb,e]
  obtain ⟨q,hq⟩ := predictor hj h' v
  rw [weighted_eq J (pull_pos F h'),recover hj] at hq
  refine ⟨q,hq.trans ?_⟩
  rw [mul_comm (traceR _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (gram_le F v) (cross_nonneg h')

def overlap (W : (i : ℕ) → T i → Loc (Fin n)) (i : ℕ) :=
  ∑ t, traceR (∑ x, L i t x) * weightedCross (W i t) (L i t)

theorem predictable (ph : ∀ i t, Physical (L i t)) (W : (i : ℕ) → T i → Loc (Fin n))
    (hw : ∀ i t, inverseOn (∑ x, L i t x) (W i t))
    (ho : Tendsto (overlap L W) atTop (𝓝 0)) : Predictable L := by
  intro v δ hd
  have H := ho.mul_const (power v)
  rw [zero_mul] at H
  obtain ⟨j,hj⟩ := (H.eventually (gt_mem_nhds hd)).exists
  choose q hq using fun t => local_predict (ph j t) (hw j t) v
  refine ⟨j,q,(sum_le_sum (s := univ) (fun t _ => hq t)).trans ?_⟩
  rw [← sum_mul]
  exact le_of_lt hj

theorem variable_metric (h : History π E L) (ph : ∀ i t, Physical (L i t))
    (W : (i : ℕ) → T i → Loc (Fin n))
    (hw : ∀ i t, inverseOn (∑ x, L i t x) (W i t))
    (ho : Tendsto (overlap L W) atTop (𝓝 0)) (v : Fin n → ℂ) :
    Tendsto (fun i => distance E L i v) atTop (𝓝 0) :=
  converge π E L h (predictable L ph W hw ho) v

theorem polar {M : Loc (Fin n)} (h : positiveOp M) (a b : Fin n) :
    form M (unit a + unit b) = form M (unit a) + form M (unit b) + 2*(M a b).re := by
  have e : (M a b).re = (M b a).re := by
    obtain ⟨_,F,rfl⟩ := h
    simp [gram,Complex.re_sum,Complex.mul_re,mul_comm]
  have eq (v : Fin n → ℂ) (i : Fin n) :
      bil M (unit i) v = (act M v i).re := by
    simp [bil,unit,apply_ite,ite_mul]
  have g (i j : Fin n) : bil M (unit i) (unit j) = (M i j).re := by
    rw [eq]
    simp [act,unit,mul_ite]
  have t (u v : Fin n → ℂ) : form M (u+v) =
      form M u + form M v + bil M u v + bil M v u := by
    simp only [form,bil,act,Pi.add_apply,map_add,mul_add,add_mul,sum_add_distrib,
      Complex.add_re]
    ring
  rw [t,g,g,e]
  ring

theorem entry {A B : Loc (Fin n)} (ha : positiveOp A) (hb : positiveOp B)
    (a b : Fin n) :
    2*|(A a b).re - (B a b).re| ≤
      |form A (unit a + unit b) - form B (unit a + unit b)| +
      |form A (unit a) - form B (unit a)| + |form A (unit b) - form B (unit b)| := by
  rw [polar ha,polar hb]
  generalize (A a b).re = x
  generalize (B a b).re = y
  generalize form A (unit a) = p
  generalize form B (unit a) = q
  generalize form A (unit b) = r
  generalize form B (unit b) = s
  have h := abs_add_le (p+r+2*x-(q+s+2*y)) (-(p-q))
  have t := abs_add_le (p+r+2*x-(q+s+2*y)+ -(p-q)) (-(r-s))
  rw [abs_neg] at h t
  rw [show p+r+2*x-(q+s+2*y)+ -(p-q)+ -(r-s) = 2*(x-y) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at t
  linarith

theorem uniform_entries (h : History π E L) (hp : Predictable L)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in atTop, ∀ a b : Fin n,
    (∑ t, ∑ x, |(E i t x a b).re - (L i t x a b).re|) ≤ ε := by
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  have e (v : Fin n → ℂ) := (converge π E L h hp v).eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity))
  filter_upwards [e (unit a + unit b),e (unit a),e (unit b)] with i ht ha hb
  have g : 2 * (∑ t, ∑ x, |(E i t x a b).re - (L i t x a b).re|) ≤
      distance E L i (unit a + unit b) + distance E L i (unit a) + distance E L i (unit b) := by
    simp only [distance,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => sum_le_sum fun x _ =>
      entry (h.posE i t x) (h.posL i t x) a b
  linarith

theorem grouped (h : History π E L) (j i : ℕ) (hi : j ≤ i)
    (a b : Fin n) (x : Fin m) (u : T j) [DecidableEq (T j)] :
    (∑ t, if π j i t = u then (L i t x a b).re else 0) = (L j u x a b).re := by
  have g (v : Fin n → ℂ) :
      (∑ t, if π j i t = u then form (L i t x) v else 0) = form (L j u x) v := by
    have e (M : Loc (Fin n)) (p : Prop) [Decidable p] :
        form M (if p then v else 0) = if p then form M v else 0 := by
      split <;> simp [form]
    simpa only [e,sum_ite_eq',mem_univ,if_true] using
      h.consistent j i hi x (fun z => if z=u then v else 0)
  have p := g (unit a + unit b)
  simp only [polar (h.posL _ _ _),ite_add_zero,sum_add_distrib] at p
  have e (t : T i) : (if π j i t = u then 2*(L i t x a b).re else 0) =
      2*(if π j i t = u then (L i t x a b).re else 0) := by split <;> simp
  simp only [e,← mul_sum] at p
  linarith [g (unit a),g (unit b)]

theorem certificate {Z : Type} (a b : Z → Fin n)
    (h : History π E L) (ph : ∀ i t, Physical (L i t))
    (W : (i : ℕ) → T i → Loc (Fin n))
    (hw : ∀ i t, inverseOn (∑ x, L i t x) (W i t))
    (ho : Tendsto (overlap L W) atTop (𝓝 0)) :
    ∃ M : (i : ℕ) → T i → Fin m → Z → ℝ,
      (∀ j i, j ≤ i → ∀ f : T j → Fin m → ℝ, ∀ z,
        (∑ t, ∑ x, f (π j i t) x * M i t x z) = ∑ u, ∑ x, f u x * M j u x z) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z,
        (∑ t, ∑ x, |(E i t x (a z) (b z)).re - M i t x z|) ≤ ε := by
  classical
  refine ⟨fun i t x z => (L i t x (a z) (b z)).re,?_,?_⟩
  · intro j i hi f z
    simp_rw [← grouped π E L h j i hi (a z) (b z)]
    simp only [mul_sum,mul_ite,mul_zero]
    symm
    calc
      _ = ∑ u, ∑ t, ∑ x, if π j i t = u then
          f u x * (L i t x (a z) (b z)).re else 0 := by
        apply sum_congr rfl
        intro u _
        rw [sum_comm]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [sum_comm]
        simp
  · intro ε he
    filter_upwards [uniform_entries π E L h (predictable L ph W hw ho) he] with i hi
    exact fun z => hi _ _


/-- An error budget can be given directly on the compressed ensembles. -/
theorem predict_error {A : Family n m} {F : Op (Fin n) (Fin r)}
    {J : Op (Fin r) (Fin n)} (h : chain J F = wire _)
    {B : Family r m} (ha : POVM B) (he : A = Transport.pull F B)
    {d : ℕ} {X : Fin m → Op (Fin r) (Fin d)} {c : ℝ} (hc : 0 < c) (hx : Floor X c)
    (v : Fin n → ℂ) :
    ∃ q : Fin m → Fin n → ℂ, (∑ x, cost A x v (q x)) ≤
      traceR (∑ x, A x) * (2 * totalError B X / c) * power v := by
  subst A
  obtain ⟨q,hq⟩ := predictor h ha v
  rw [weighted_eq J (pull_pos F ha),recover h] at hq
  refine ⟨q,hq.trans ?_⟩
  rw [sum_pull F ha,mul_comm (traceR _),mul_assoc]
  have e : Sharpness.cross B ≤ 2 * totalError B X / c := by
    rw [le_div_iff₀ hc,mul_comm]
    exact robust ha hx
  exact mul_le_mul e (gram_le F v) (form_pos (gram_positive F) v)
    ((cross_nonneg ha).trans e)

end Lockability.Instrument.Prediction
#print axioms Lockability.Instrument.Sharpness.ip_corr
#print axioms Lockability.Instrument.Sharpness.conj_gram
#print axioms Lockability.Instrument.Sharpness.norm_sum
#print axioms Lockability.Instrument.Sharpness.exchange
#print axioms Lockability.Instrument.Sharpness.corr_gram
#print axioms Lockability.Instrument.Sharpness.ip_pos
#print axioms Lockability.Instrument.Sharpness.cross_nonneg
#print axioms Lockability.Instrument.Sharpness.offdiag
#print axioms Lockability.Instrument.Sharpness.ip_total
#print axioms Lockability.Instrument.Sharpness.rp_total
#print axioms Lockability.Instrument.Sharpness.real_defect
#print axioms Lockability.Instrument.Sharpness.balance
#print axioms Lockability.Instrument.Sharpness.agreement
#print axioms Lockability.Instrument.Sharpness.exact_criterion
#print axioms Lockability.Instrument.Sharpness.corr_total
#print axioms Lockability.Instrument.Sharpness.off_mass
#print axioms Lockability.Instrument.Sharpness.born
#print axioms Lockability.Instrument.Sharpness.ss
#print axioms Lockability.Instrument.Sharpness.conj_s
#print axioms Lockability.Instrument.Sharpness.y_complete
#print axioms Lockability.Instrument.Sharpness.z_complete
#print axioms Lockability.Instrument.Sharpness.y_output
#print axioms Lockability.Instrument.Sharpness.y_agree
#print axioms Lockability.Instrument.Sharpness.y_real
#print axioms Lockability.Instrument.Sharpness.y_cross
#print axioms Lockability.Instrument.Sharpness.y_complex
#print axioms Lockability.Instrument.Sharpness.joint_factor
#print axioms Lockability.Instrument.Sharpness.y_joint
#print axioms Lockability.Instrument.Sharpness.private_pair
#print axioms Lockability.Instrument.Sharpness.explicit_secret
#print axioms Lockability.Instrument.Sharpness.r_complete
#print axioms Lockability.Instrument.Sharpness.r_cross
#print axioms Lockability.Instrument.Sharpness.r_imag
#print axioms Lockability.Instrument.Sharpness.embedded_eq
#print axioms Lockability.Instrument.Sharpness.embedded_secret
#print axioms Lockability.Instrument.Sharpness.zero_action
#print axioms Lockability.Instrument.Sharpness.eigen
#print axioms Lockability.Instrument.Sharpness.orthogonal
#print axioms Lockability.Instrument.Sharpness.faithful_cross
#print axioms Lockability.Instrument.Sharpness.faithful_real
#print axioms Lockability.Instrument.Sharpness.r_obstruction
#print axioms Lockability.Instrument.Sharpness.y_obstruction
#print axioms Lockability.Instrument.Sharpness.form_gram
#print axioms Lockability.Instrument.Sharpness.form_pos
#print axioms Lockability.Instrument.Sharpness.form_sum
#print axioms Lockability.Instrument.Sharpness.symmetry
#print axioms Lockability.Instrument.Sharpness.contraction
#print axioms Lockability.Instrument.Sharpness.loss_nonneg
#print axioms Lockability.Instrument.Sharpness.loss_bound
#print axioms Lockability.Instrument.Sharpness.floor_loss
#print axioms Lockability.Instrument.Sharpness.robust
#print axioms Lockability.Instrument.Sharpness.error_law
#print axioms Lockability.Instrument.Sharpness.robust_real
#print axioms Lockability.Instrument.Sharpness.floor_of_gram
#print axioms Lockability.Instrument.Sharpness.weighted
#print axioms Lockability.Instrument.Transport.conj_chain
#print axioms Lockability.Instrument.Transport.trn_chain
#print axioms Lockability.Instrument.Transport.back_chain
#print axioms Lockability.Instrument.Transport.compose
#print axioms Lockability.Instrument.Transport.unit_back
#print axioms Lockability.Instrument.Transport.recover
#print axioms Lockability.Instrument.Transport.compressed
#print axioms Lockability.Instrument.Transport.pull_povm
#print axioms Lockability.Instrument.Transport.gram_eq
#print axioms Lockability.Instrument.Transport.sandwich
#print axioms Lockability.Instrument.Transport.cyclic
#print axioms Lockability.Instrument.Transport.ip_trace
#print axioms Lockability.Instrument.Transport.pair_eq
#print axioms Lockability.Instrument.Transport.weighted_eq
#print axioms Lockability.Instrument.Transport.pull_pos
#print axioms Lockability.Instrument.Transport.transfer
#print axioms Lockability.Instrument.Transport.bound
#print axioms Lockability.Instrument.Transport.available
#print axioms Lockability.Instrument.Transport.inside
#print axioms Lockability.Instrument.Transport.inverse_pair
#print axioms Lockability.Instrument.Transport.intrinsic
#print axioms Lockability.Instrument.Transport.intrinsic_bound
#print axioms Lockability.Instrument.Transport.filters
#print axioms Lockability.Instrument.Transport.undo_left
#print axioms Lockability.Instrument.Transport.basis_complete
#print axioms Lockability.Instrument.Transport.basis_zero
#print axioms Lockability.Instrument.Transport.raw
#print axioms Lockability.Instrument.Transport.corrected
#print axioms Lockability.Instrument.Transport.successful
#print axioms Lockability.Instrument.Transport.success_mass
#print axioms Lockability.Instrument.Transport.branch_example
#print axioms Lockability.Instrument.Transport.factor
#print axioms Lockability.Instrument.Transport.embed_corr
#print axioms Lockability.Instrument.Transport.embed_error
#print axioms Lockability.Instrument.Transport.arbitrary_branch
#print axioms Lockability.Instrument.Prediction.scale_pos
#print axioms Lockability.Instrument.Prediction.cost_pos
#print axioms Lockability.Instrument.Prediction.estimate
#print axioms Lockability.Instrument.Prediction.compare
#print axioms Lockability.Instrument.Prediction.minor_row
#print axioms Lockability.Instrument.Prediction.minor_power
#print axioms Lockability.Instrument.Prediction.minor_act
#print axioms Lockability.Instrument.Prediction.loss_le
#print axioms Lockability.Instrument.Prediction.composeK
#print axioms Lockability.Instrument.Prediction.bil_back
#print axioms Lockability.Instrument.Prediction.form_back
#print axioms Lockability.Instrument.Prediction.form_gram_eq
#print axioms Lockability.Instrument.Prediction.sum_pull
#print axioms Lockability.Instrument.Prediction.predictor
#print axioms Lockability.Instrument.Prediction.cost_form
#print axioms Lockability.Instrument.Prediction.cost_limit
#print axioms Lockability.Instrument.Prediction.lift_cost
#print axioms Lockability.Instrument.Prediction.distance_bound
#print axioms Lockability.Instrument.Prediction.converge
#print axioms Lockability.Instrument.Prediction.gram_trace
#print axioms Lockability.Instrument.Prediction.gram_le
#print axioms Lockability.Instrument.Prediction.local_predict
#print axioms Lockability.Instrument.Prediction.predictable
#print axioms Lockability.Instrument.Prediction.variable_metric
#print axioms Lockability.Instrument.Prediction.polar
#print axioms Lockability.Instrument.Prediction.entry
#print axioms Lockability.Instrument.Prediction.uniform_entries
#print axioms Lockability.Instrument.Prediction.grouped
#print axioms Lockability.Instrument.Prediction.certificate
#print axioms Lockability.Instrument.Prediction.predict_error
