import Instrument
import Mathlib.LinearAlgebra.Matrix.Spectrum
noncomputable section
open Finset
namespace Lockability.Instrument
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {e : ℕ}
abbrev Sq (e : ℕ) := Matrix (Fin e) (Fin e) ℂ
def rowMap (U : Sq e) : Loc (Fin e) := fun a i => U i a
theorem rows_unitary (U : Sq e) (hu : U * star U = 1) :
    orthRows (rowMap U) := by
  intro i j
  have h := congrArg (fun M : Sq e => M j i) hu
  simpa only [rowMap,Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,
    mul_comm,eq_comm] using h

theorem row_back (U X : Sq e) : back (rowMap U) X = star U * X * U := by
  funext a b
  simp only [back,rowMap,Matrix.mul_apply,Matrix.star_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Complex.star_def]
  ring

def herm (X : Loc (Fin e)) := Matrix.IsHermitian (X : Sq e)

theorem canonical_spectrum (X : Loc (Fin e)) (h : herm X) :
    IsSpectrum X (Matrix.IsHermitian.eigenvalues (A := (X : Sq e)) h) := by
  change Matrix.IsHermitian (X : Sq e) at h
  let U : Sq e := h.eigenvectorUnitary
  let D : Sq e := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have he : (diagM h.eigenvalues : Loc (Fin e)) = D := by
    funext a b
    simp only [D,diagM,Matrix.diagonal_apply,Function.comp_apply]
    rfl
  have left : star U * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2)
  have right : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2)
  refine ⟨rowMap (star U),rowMap U,
    rows_unitary _ (by rw [star_star,left]),rows_unitary _ right,?_,?_⟩
  · rw [he,row_back,star_star]
    exact h.spectral_theorem
  · rw [he,row_back]
    exact h.star_mul_self_mul_eq_diagonal.symm

theorem spectral_exists (X : Loc (Fin e)) (h : herm X) :
    ∃ v, IsSpectrum X v := ⟨_,canonical_spectrum X h⟩

theorem herm_gram {d : ℕ} (K : Op (Fin e) (Fin d)) : herm (gram K) := by
  change Matrix.conjTranspose (gram K : Sq e) = (gram K : Sq e)
  ext i j : 1
  simp [Matrix.conjTranspose_apply,gram,Complex.star_def,mul_comm]

theorem herm_positive {M : Loc (Fin e)} (h : positiveOp M) : herm M := by
  obtain ⟨d,K,rfl⟩ := h
  exact herm_gram K

theorem herm_sub {M N : Loc (Fin e)} (hm : herm M) (hn : herm N) : herm (M-N) :=
  Matrix.IsHermitian.sub hm hn

theorem close_spectral {O : Type} [Fintype O] {X Y : O → Loc (Fin e)} {ε : ℝ}
    (h : closeCQ X Y ε) : spectralClose X Y ε := by
  have H (o : O) : herm (X o - Y o) := by
    obtain ⟨A,B,ha,hb,hx,_⟩ := h
    rw [hx]
    exact herm_sub (herm_positive (ha o)) (herm_positive (hb o))
  choose v hv using fun o => spectral_exists _ (H o)
  exact ⟨v,hv,(distance_iff X Y ε v hv).mp h⟩

theorem spectral_iff {O : Type} [Fintype O] (X Y : O → Loc (Fin e)) (ε : ℝ) :
    spectralClose X Y ε ↔ closeCQ X Y ε :=
  ⟨spectral_close,close_spectral⟩

variable {k n r m p q : ℕ} {xs : List (Step (2*k))}
theorem secret_iff (W : Output r m p q e) (ε : ℝ) :
    spectralKey W ε ↔ Secret W ε := by
  simp only [spectralKey,Secret,spectral_iff]


/- Terminal effects. T may be infinite. A complete transcript is
retained even when the number of public messages is unbounded. -/
open Filter
variable {T : Type}
structure Terminal (xs : List (Step (2*k))) (n m : ℕ) where
  p : ℕ
  q : ℕ
  L : Final (Alice xs n) m p
  R : Final (Bob xs n) m q

namespace Terminal
variable (P : Terminal xs n m)
def effect (i j : Fin m) :=
  leafFamily (xs := xs) (n := n) (r := 1)
    (fun _ => rows P.L) (fun _ => rows P.R) (0,i,j)

def total (z : Many xs n) := ∑ i, ∑ j, P.effect i j z

theorem total_eq (z : Many xs n) :
    P.total z = together (gram P.L) (gram P.R) z := by
  rw [← final_gram,← final_gram]
  exact (together_finish (r := 1) (fun _ => rows P.L) (fun _ => rows P.R) 0 z).symm

theorem direct (i j : Fin m) (M : Fin n → Slot xs → ℝ)
    (h : ∀ a, positive (M a)) : 0 ≤ contract (P.effect i j) M :=
  leaf_family_pos _ _ M h _

theorem transposed (i j : Fin m) (M : Fin n → Slot xs → ℝ)
    (h : ∀ a, positive (M a)) : 0 ≤ contract (P.effect i j) (transList bob M) := by
  rw [move_bob]
  simp only [effect,leafFamily,leaf_bob]
  exact leaf_family_pos (r := 1) (fun _ => rows P.L)
    (fun _ j b => conjVec (rows P.R j b)) M h (0,i,j)

def leftWeight (i : Fin m) :=
  (1/dimN xs)^n * ∑ a, ∑ u, mag2 (rows P.L i u a)
def rightWeight (i : Fin m) :=
  ∑ a, ∑ u, mag2 (rows P.R i u a)

theorem weights (i j : Fin m) :
    noiseProb (P.effect i j) = P.leftWeight i * P.rightWeight j := by
  apply factor_noise (r := 1)
    (leafFamily (fun _ => rows P.L) (fun _ => rows P.R))
    (fun _ x a => ∑ u, mag2 (rows P.L x u a))
    (fun _ y b => ∑ u, mag2 (rows P.R y u b)) _ 0 i j
  intro t x y a b
  simp only [leafFamily,leaf_diag,← mul_sum,← sum_mul]

theorem left_pos (i : Fin m) : 0 ≤ P.leftWeight i :=
  mul_nonneg (pow_nonneg (div_nonneg zero_le_one (dimN_pos xs).le) n)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem right_pos (i : Fin m) : 0 ≤ P.rightWeight i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

def pass (i : Fin m) := accept 4 m (law P.leftWeight i)
def test (z : Many xs n) := ∑ i, P.pass i * P.effect i i z

theorem pass_bit (i : Fin m) : P.pass i = 0 ∨ P.pass i = 1 := by
  unfold pass accept
  split <;> simp

theorem eval_test (M : Fin n → Slot xs → ℝ) :
    contract P.test M = ∑ i, P.pass i * contract (P.effect i i) M := by
  simp only [contract,test,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem eval_total (M : Fin n → Slot xs → ℝ) :
    contract P.total M = ∑ i, ∑ j, contract (P.effect i j) M := by
  simp only [contract,total,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem dominated (M : Fin n → Slot xs → ℝ)
    (h : ∀ i j, 0 ≤ contract (P.effect i j) M) :
    0 ≤ contract P.test M ∧ contract P.test M ≤ contract P.total M := by
  rw [eval_test,eval_total]
  constructor
  · apply sum_nonneg
    intro i _
    rcases P.pass_bit i with t|t <;> simp [t,h]
  · apply sum_le_sum
    intro i _
    apply le_trans _ (single_le_sum (f := fun j => contract (P.effect i j) M)
      (fun j _ => h i j) (mem_univ i))
    rcases P.pass_bit i with t|t <;> simp [t,h]

theorem white_bound (hm : 0 < (m:ℝ)) :
    noiseProb P.test ≤ (4/m)*noiseProb P.total := by
  change contract P.test (fun _ => white) ≤ (4/m)*contract P.total (fun _ => white)
  rw [eval_test,eval_total]
  change (∑ i, P.pass i * noiseProb (P.effect i i)) ≤
    (4/m)*(∑ i, ∑ j, noiseProb (P.effect i j))
  obtain ⟨_,_,he⟩ := normalize_law P.leftWeight hm P.left_pos
  simp only [P.weights,← mul_sum,← sum_mul]
  rw [← mul_assoc,mul_sum]
  apply sum_le_sum
  intro i _
  have t : P.pass i * law P.leftWeight i ≤ 4/(m:ℝ) := by
    unfold pass accept
    split
    · next h => simpa using h
    · rw [zero_mul]; positivity
  have g := mul_le_mul_of_nonneg_right t
    (sum_nonneg (s := univ) (fun j _ => P.left_pos j))
  rw [mul_assoc,mul_comm (law _ i),he] at g
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right g (P.right_pos i)

theorem keep (hm : 0 < (m:ℝ)) : 3/4 ≤ ∑ i, P.pass i / m := by
  obtain ⟨hx,sx,_⟩ := normalize_law P.leftWeight hm P.left_pos
  calc
    _ = ∑ i, (1/(m:ℝ)-law P.leftWeight i/4) := by
      rw [sum_sub_distrib,← sum_div (f := law P.leftWeight),sx,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_self hm.ne']
      norm_num
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold pass accept
      split
      · exact sub_le_self _ (by have := hx i; positivity)
      · next h =>
        rw [zero_div,sub_nonpos,div_le_div_iff hm (by norm_num : (0:ℝ)<4),one_mul]
        exact ((div_lt_iff hm).mp (lt_of_not_ge h)).le

end Terminal


def CompleteSeries (P : T → Terminal xs n m) :=
  ∀ z, HasSum (fun t => (P t).total z) (∏ j, diagEntry (z j))

def prefixTest (P : T → Terminal xs n m) (S : Finset T) (z : Many xs n) :=
  ∑ t ∈ S, (P t).test z

theorem eval_prefix (P : T → Terminal xs n m) (S : Finset T) (M : Fin n → Slot xs → ℝ) :
    contract (prefixTest P S) M = ∑ t ∈ S, contract (P t).test M := by
  simp only [contract,prefixTest,sum_mul]
  rw [sum_comm]

theorem total_series {P : T → Terminal xs n m} (h : CompleteSeries P)
    (M : Fin n → Slot xs → ℝ) :
    HasSum (fun t => contract (P t).total M) (∏ i, trSlot (M i)) := by
  have H := hasSum_sum (s := (univ : Finset (Many xs n)))
    (fun z _ => (h z).mul_right (∏ i, M i (z i)))
  simp only [← prod_mul_distrib] at H
  rw [← Fintype.prod_sum (fun i z => diagEntry z * M i z)] at H
  simp only [diag_sum_slots] at H
  exact H

theorem prefix_effect {P : T → Terminal xs n m} (h : CompleteSeries P)
    (S : Finset T) (F : Slot xs → Slot xs) (hd : ∀ M, trSlot (fun i => M (F i)) = trSlot M)
    (hp : ∀ t i j M, (∀ l, positive (M l)) →
      0 ≤ contract ((P t).effect i j) (transList F M)) :
    ProductEffect (prefixTest P S) positive trSlot F := by
  intro M hm
  have b (t : T) := (P t).dominated (transList F M) (fun i j => hp t i j M hm)
  rw [eval_prefix]
  refine ⟨sum_nonneg (fun t _ => (b t).1),?_⟩
  have H := total_series h (transList F M)
  have E : (∏ i, trSlot (transList F M i)) = ∏ i, trSlot (M i) :=
    prod_congr rfl (fun i _ => hd (M i))
  rw [E] at H
  exact (sum_le_sum (fun t _ => (b t).2)).trans
    (sum_le_hasSum S (fun t _ => (b t).1.trans (b t).2) H)

theorem prefix_ppt {P : T → Terminal xs n m} (h : CompleteSeries P) (S : Finset T) :
    PPT (prefixTest P S) :=
  ⟨prefix_effect h S id (fun _ => rfl) (fun t i j => (P t).direct i j),
   prefix_effect h S bob diag_invariant (fun t i j => (P t).transposed i j)⟩

theorem prefix_noise {P : T → Terminal xs n m} (h : CompleteSeries P)
    (S : Finset T) (hm : 0 < (m:ℝ)) : noiseProb (prefixTest P S) ≤ 4/m := by
  have H := total_series h (fun _ => white)
  simp only [white_trace,prod_const_one] at H
  have hp (t : T) : 0 ≤ noiseProb (P t).total := by
    unfold noiseProb
    rw [Terminal.eval_total]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      (P t).direct i j _ (fun _ => white_pos)
  have z : (∑ t ∈ S, noiseProb (P t).total) ≤ 1 := sum_le_hasSum S (fun t _ => hp t) H
  unfold noiseProb
  rw [eval_prefix]
  refine (sum_le_sum (s := S) (fun t _ => (P t).white_bound hm)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) z


namespace Terminal
variable (P : Terminal xs n m)
def mass := prob P.total
def dist (v : ℝ) :=
  ∑ i, ∑ j, |prob (P.effect i j) - (if i=j then v/m else 0)|

theorem key_bound (hm : 0 < (m:ℝ)) (v : ℝ) (hv : 0 ≤ v) :
    3/4 * v - P.dist v ≤ prob P.test := by
  have h := mul_le_mul_of_nonneg_right (P.keep hm) hv
  rw [sum_mul] at h
  refine le_trans (sub_le_sub_right h _) ?_
  unfold prob dist
  rw [eval_test,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have w := single_le_sum
    (f := fun j => |prob (P.effect i j) - (if i=j then v/m else 0)|)
    (fun _ _ => abs_nonneg _) (mem_univ i)
  simp only [if_true] at w
  change P.pass i / m * v - _ ≤ P.pass i * prob (P.effect i i)
  rcases P.pass_bit i with t|t
  · rw [t,zero_div,zero_mul,zero_mul]
    exact sub_le_self _ ((abs_nonneg _).trans w)
  · rw [t,one_mul,div_mul_eq_mul_div,one_mul]
    linarith only [w, neg_le_abs (prob (P.effect i i) - v/m)]

/-- Coordinates may contain the real and imaginary parts of a full
branch purification including both private workspaces and Eve. -/
def BranchBell (v : ℝ) : Prop :=
  ∃ (d : ℕ) (A : Outcomes 1 m → Fin d → ℝ),
    (∀ i j, prob (P.effect i j) = ∑ l, (A (0,i,j) l)^2) ∧ v = score A

theorem bell_bound (hm : 0 < (m:ℝ)) (v : ℝ) (h : P.BranchBell v) :
    (27/40)*v - 9*(P.mass-v) ≤ prob P.test := by
  obtain ⟨d,A,ha,rfl⟩ := h
  have b : (∑ o, ∑ i, (projectionAmp A o i)^2) = score A := by
    simp only [projection_law A hm,ideal_total _ hm,score]
  have hn : (∑ o, ∑ l, (A o l)^2) = P.mass := by
    unfold mass prob
    rw [eval_total,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one,Fintype.sum_prod_type,← ha,prob]
  have err : ∑ o, ∑ i, (A o i - projectionAmp A o i)^2 = P.mass-score A := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,hn,b,mul_assoc,← mul_sum,
      projection_cross A hm]
    ring
  let loss := fun i j => ∑ l, (A (0,i,j) l - projectionAmp A (0,i,j) l)^2
  have hl (i j : Fin m) : 0 ≤ loss i j := sum_nonneg fun _ _ => sq_nonneg _
  have he : ∑ i, ∑ j, loss i j = P.mass - score A := by
    simpa only [Fintype.sum_prod_type,Fin.sum_univ_one,loss] using err
  have hv : 0 ≤ score A := b ▸ sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have hw := mul_le_mul_of_nonneg_right (P.keep hm) hv
  have up : (∑ i, ((9/10)*(P.pass i/m * score A) - 9*∑ j, loss i j)) ≤ prob P.test := by
    unfold prob
    rw [eval_test]
    apply sum_le_sum
    intro i _
    have h1 := single_le_sum (f := loss i) (fun j _ => hl i j) (mem_univ i)
    change _ ≤ P.pass i * prob (P.effect i i)
    rcases P.pass_bit i with t|t
    · rw [t,zero_div,zero_mul,mul_zero,zero_mul]
      linarith [hl i i]
    · have proj : (∑ l, (projectionAmp A (0,i,i) l)^2) = score A / m := by
        rw [projection_law A hm]
        simp [idealLaw,score,Fin.sum_univ_one]
      rw [t,show 1/(m:ℝ) * score A = score A / m by ring,one_mul,ha,← proj]
      refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤9)) _) ?_
      dsimp only [loss]
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_le_sum
      intro l _
      linarith only [sq_nonneg (10*A (0,i,i) l - 9*projectionAmp A (0,i,i) l)]
  rw [sum_sub_distrib,← mul_sum,← sum_mul,← mul_sum,he] at up
  linarith only [up,hw]
end Terminal


theorem series_mass {P : T → Terminal xs n m} (h : CompleteSeries P) :
    HasSum (fun t => (P t).mass) 1 := by
  have H := total_series h (fun _ => flat (rho xs))
  have g : trSlot (flat (rho xs)) = 1 := (rho_valid xs).2.2
  simpa only [g,prod_const_one,Terminal.mass,prob] using H

theorem select_finite {v : T → ℝ} {a b : ℝ} (hv : HasSum v a) (hb : b < a) :
    ∃ S : Finset T, b < ∑ t ∈ S, v t := by
  exact (hv.eventually (Ioi_mem_nhds hb)).exists

def SeriesPass (P : T → Terminal xs n m) (bell : Bool) (δ : ℝ) : Prop :=
  if bell then ∃ (v : T → ℝ) (w : ℝ), (∀ t, (P t).BranchBell (v t)) ∧
    HasSum v w ∧ 1-δ ≤ w
  else ∃ v : T → ℝ, (∀ t, 0 ≤ v t) ∧ HasSum v 1 ∧
    ∀ S : Finset T, ∑ t ∈ S, (P t).dist (v t) ≤ 2*δ

theorem finite_test {P : T → Terminal xs n m} {bell : Bool} {δ : ℝ}
    (hc : CompleteSeries P) (hm : 0 < (m:ℝ)) (h : SeriesPass P bell δ)
    (he : δ ≤ 1/256) :
    ∃ S : Finset T, 5/8 ≤ prob (prefixTest P S) := by
  unfold SeriesPass at h
  split at h
  · obtain ⟨v,w,b,H,g⟩ := h
    have F := (H.mul_left (27/40)).sub (((series_mass hc).sub H).mul_left 9)
    obtain ⟨S,hS⟩ := select_finite F (show (5:ℝ)/8 < _ by linarith)
    refine ⟨S,?_⟩
    unfold prob
    rw [eval_prefix]
    exact le_trans hS.le (sum_le_sum fun t _ => (P t).bell_bound hm _ (b t))
  · obtain ⟨v,hv,H,g⟩ := h
    obtain ⟨S,hS⟩ := select_finite H (show (15:ℝ)/16 < 1 by norm_num)
    refine ⟨S,?_⟩
    unfold prob
    rw [eval_prefix]
    refine le_trans ?_ (sum_le_sum (s := S) (fun t _ => (P t).key_bound hm _ (hv t)))
    rw [sum_sub_distrib,← mul_sum]
    linarith [g S]

def SeriesRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
    ∃ (T : Type) (P : T → Terminal xs n m), CompleteSeries P ∧ SeriesPass P bell δ

theorem series_reduction {bell : Bool} {R : ℝ} (h : SeriesRate xs bell R) : TestRate xs R := by
  intro s hs N
  obtain ⟨l,hl,u,hu,rate,T,P,hc,pass⟩ := h s hs (1/256) (by norm_num) N
  obtain ⟨S,hS⟩ := finite_test hc hu pass le_rfl
  exact ⟨l,hl,u,prefixTest P S,hu,prefix_ppt hc S,rate,hS,prefix_noise hc S hu⟩

def seriesCapacity (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | SeriesRate xs bell R})

theorem series_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ bell, seriesCapacity xs bell ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ ht ht'
  refine ⟨ys,l,d,?_⟩
  intro bell
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  intro R hR
  rcases Set.mem_insert_iff.mp hR with rfl | hr
  · exact upper_nonneg k θ ht'
  · exact b R (series_reduction hr)


/-- Finite Run protocols embed in the series converse. -/
def terminals (P : Protocol xs n r m) (t : Fin r) : Terminal xs n m :=
  ⟨P.p,P.q,P.L t,P.R t⟩

theorem finite_complete (P : Protocol xs n r m) : CompleteSeries (terminals P) := by
  intro z
  have eq := tree_complete (transcript P).tree z
  rw [Fintype.sum_prod_type] at eq
  simp only [Fintype.sum_prod_type] at eq
  rw [← eq]
  exact hasSum_fintype _

theorem leaf_law (P : Protocol xs n r m) (S : Purification xs n e) (t : Fin r) (i j : Fin m) :
    prob ((terminals P t).effect i j) = (result P S).law (t,i,j) :=
  (result_law P S (t,i,j)).symm

theorem finite_pass (P : Protocol xs n r m) (S : Purification xs n e)
    (bell : Bool) (hm : 0 < (m:ℝ)) (δ : ℝ)
    (h : if bell then 1-δ ≤ fidelity (result P S) else Secret (result P S) δ) :
    SeriesPass (terminals P) bell δ := by
  unfold SeriesPass
  split at h <;> rename_i hb
  · rw [if_pos hb]
    let W := result P S
    refine ⟨bellWeight (realAmp W),score (realAmp W),?_,hasSum_fintype _,?_⟩
    · intro t
      refine ⟨_,fun o => realAmp W (t,o.2),?_,?_⟩
      · intro i j
        exact (leaf_law P S t i j).trans (real_diagonal W _)
      · simp [score,Fin.sum_univ_one,bellWeight,center]
    · rw [real_score W hm]
      exact h
  · rw [if_neg hb]
    obtain ⟨V,hv,ht,h⟩ := h
    refine ⟨fun t => traceR (V t),fun t => sum_nonneg (fun i _ => diag_pos (hv t) i),?_,?_⟩
    · rw [← ht]
      exact hasSum_fintype _
    · intro A
      have H := marginal h
      simp only [eve_trace,trace_ideal,Fintype.sum_prod_type,idealLaw] at H
      refine le_trans ?_ H
      simp only [Terminal.dist,leaf_law P S]
      exact sum_le_sum_of_subset_of_nonneg (f := fun t => ∑ i, ∑ j, |(result P S).law (t,i,j) - (if i=j then traceR (V t) / m else 0)|) (subset_univ A)
        (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem finite_inclusion {bell : Bool} {R : ℝ} (h : Achievable xs bell R) :
    SeriesRate xs bell R := by
  intro s hs δ hd N
  obtain ⟨l,hl,t,u,d,hu,hR,P,S,hp⟩ := h s hs δ hd N
  exact ⟨l,hl,u,hu,hR,Fin t,terminals P,finite_complete P,finite_pass P S bell hu δ hp⟩

theorem secure_inclusion {bell : Bool} {R : ℝ} (h : SecureRate xs bell R) :
    SeriesRate xs bell R := finite_inclusion (secure_reduction h)


/- A finite pruning of a possibly unbounded public protocol.
Unresolved nodes carry their cumulative local maps, with no output
required from them. The continuation condition below is cofinal. -/
inductive Cut (P : T → Terminal xs n m) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
    Op (Alice xs n) X → Op (Bob xs n) Y → Finset T → Prop
  | live {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (K : Op (Alice xs n) X) (H : Op (Bob xs n) Y) : Cut P K H ∅
  | done {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} (t : T)
      (U : Final X m (P t).p) (V : Final Y m (P t).q)
      (hu : gram U = identLoc) (hv : gram V = identLoc)
      (el : (P t).L = chain K U) (er : (P t).R = chain H V) : Cut P K H {t}
  | left {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [DecidableEq T]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S G : Finset T}
      (J : Op X U) (F : Op X V) (h : gram J + gram F = identLoc)
      (a : Cut P (chain K J) H S) (b : Cut P (chain K F) H G)
      (d : Disjoint S G) : Cut P K H (S ∪ G)
  | right {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [DecidableEq T]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S G : Finset T}
      (J : Op Y U) (F : Op Y V) (h : gram J + gram F = identLoc)
      (a : Cut P K (chain H J) S) (b : Cut P K (chain H F) G)
      (d : Disjoint S G) : Cut P K H (S ∪ G)

def Exhaustible (P : T → Terminal xs n m) :=
  ∀ S : Finset T, ∃ G : Finset T, S ⊆ G ∧ Cut P (wire _) (wire _) G

def Budget (P : T → Terminal xs n m) :=
  ∀ (S : Finset T) (M : Fin n → Slot xs → ℝ) (F : Slot xs → Slot xs),
    (F = id ∨ F = bob) → (∀ j, positive (M j)) →
      ∑ t ∈ S, contract (P t).total (transList F M) ≤ ∏ j, trSlot (M j)

theorem all_pos (P : Terminal xs n m) (M : Fin n → Slot xs → ℝ)
    (F : Slot xs → Slot xs) (h : F = id ∨ F = bob) (hp : ∀ j, positive (M j)) :
    ∀ i j, 0 ≤ contract (P.effect i j) (transList F M) := by
  intro i j
  rcases h with rfl|rfl
  · exact P.direct i j M hp
  · exact P.transposed i j M hp

theorem total_pos (P : Terminal xs n m) (M : Fin n → Slot xs → ℝ)
    (F : Slot xs → Slot xs) (h : F = id ∨ F = bob) (hp : ∀ j, positive (M j)) :
    0 ≤ contract P.total (transList F M) := by
  rw [Terminal.eval_total]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => all_pos P M F h hp i j

theorem series_budget {P : T → Terminal xs n m} (h : CompleteSeries P) : Budget P := by
  intro S M F hf hp
  have H := total_series h (transList F M)
  have E : (∏ i, trSlot (transList F M i)) = ∏ i, trSlot (M i) := by
    apply prod_congr rfl
    intro i _
    rcases hf with rfl|rfl <;> rfl
  rw [E] at H
  exact sum_le_hasSum S (fun t _ => total_pos _ M F hf hp) H


theorem live_pos {X Y : Type} [Fintype X] [Fintype Y]
    (K : Op (Alice xs n) X) (H : Op (Bob xs n) Y)
    (M : Fin n → Slot xs → ℝ) (F : Slot xs → Slot xs)
    (hf : F = id ∨ F = bob) (hp : ∀ j, positive (M j)) :
    0 ≤ contract (together (gram K) (gram H)) (transList F M) := by
  let P : Terminal xs n 1 := ⟨Fintype.card X,Fintype.card Y,
    fun a i => K a ((Fintype.equivFin X).symm i.2),
    fun a i => H a ((Fintype.equivFin Y).symm i.2)⟩
  have el : gram P.L = gram K := by
    funext a b
    simp only [P,gram,Fintype.sum_prod_type,Fin.sum_univ_one]
    exact Equiv.sum_comp (Fintype.equivFin X).symm (fun i => (starRingEnd ℂ) (K a i) * K b i)
  have er : gram P.R = gram H := by
    funext a b
    simp only [P,gram,Fintype.sum_prod_type,Fin.sum_univ_one]
    exact Equiv.sum_comp (Fintype.equivFin Y).symm (fun i => (starRingEnd ℂ) (H a i) * H b i)
  have h := total_pos P M F hf hp
  simpa only [funext P.total_eq,el,er] using h

theorem cut_bound {P : T → Terminal xs n m} {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Finset T}
    (cut : Cut P K H S) (M : Fin n → Slot xs → ℝ) (F : Slot xs → Slot xs)
    (hf : F = id ∨ F = bob) (hp : ∀ j, positive (M j)) :
    ∑ t ∈ S, contract (P t).total (transList F M) ≤
      contract (together (gram K) (gram H)) (transList F M) := by
  induction cut with
  | live K H =>
    rw [sum_empty]
    exact live_pos K H M F hf hp
  | done t U V hu hv el er =>
    rw [sum_singleton,funext (P t).total_eq,el,er,chain_gram,chain_gram,hu,hv,back_id,back_id]
  | left J G h _ _ d a b =>
    rw [sum_union d]
    refine (add_le_add a b).trans_eq ?_
    conv_rhs => rw [← split_gram _ J G h]
    simp only [contract,together,Pi.add_apply,add_mul,Complex.add_re,sum_add_distrib]
  | right J G h _ _ d a b =>
    rw [sum_union d]
    refine (add_le_add a b).trans_eq ?_
    conv_rhs => rw [← split_gram _ J G h]
    simp only [contract,together,Pi.add_apply,mul_add,Complex.add_re,add_mul,sum_add_distrib]

theorem cut_budget {P : T → Terminal xs n m} (h : Exhaustible P) : Budget P := by
  intro S M F hf hp
  obtain ⟨G,sub,c⟩ := h S
  refine (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ =>
    total_pos (P t) M F hf hp)).trans ((cut_bound c M F hf hp).trans_eq ?_)
  rw [wire_gram,wire_gram]
  simp only [contract,together_identity,← prod_mul_distrib,transList]
  rw [← Fintype.prod_sum (fun j z => diagEntry z * M j (F z))]
  apply prod_congr rfl
  intro j _
  rw [diag_sum_slots]
  rcases hf with rfl|rfl <;> rfl


theorem budget_test {P : T → Terminal xs n m} (h : Budget P) (S : Finset T)
    (hm : 0 < (m:ℝ)) :
    PPT (prefixTest P S) ∧ noiseProb (prefixTest P S) ≤ 4/m := by
  have b (F : Slot xs → Slot xs) (hf : F = id ∨ F = bob) :
      ProductEffect (prefixTest P S) positive trSlot F := by
    intro M hp
    have z t := (P t).dominated _ (all_pos (P t) M F hf hp)
    rw [eval_prefix]
    exact ⟨sum_nonneg (fun t _ => (z t).1),
      (sum_le_sum (fun t _ => (z t).2)).trans (h S M F hf hp)⟩
  refine ⟨⟨b id (.inl rfl),b bob (.inr rfl)⟩,?_⟩
  have z := h S (fun _ => white) id (.inl rfl) (fun _ => white_pos)
  simp only [white_trace,prod_const_one] at z
  unfold noiseProb
  rw [eval_prefix]
  refine (sum_le_sum (s := S) (fun t _ => (P t).white_bound hm)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) z

theorem budget_select {P : T → Terminal xs n m} {bell : Bool} {δ : ℝ}
    (hc : Budget P) (hm : 0 < (m:ℝ)) (h : SeriesPass P bell δ)
    (he : δ ≤ 1/256) :
    ∃ S : Finset T, 5/8 ≤ prob (prefixTest P S) := by
  unfold SeriesPass at h
  split at h
  · obtain ⟨v,w,b,H,g⟩ := h
    obtain ⟨S,hS⟩ := select_finite H (show (199:ℝ)/200 < w by linarith)
    have hm' : (∑ t ∈ S, (P t).mass) ≤ 1 := by
      have z := hc S (fun _ => flat (rho xs)) id (.inl rfl)
        (fun _ => flat_pos (rho_valid xs))
      rw [show (∏ _ : Fin n, trSlot (flat (rho xs))) = 1 by
        have eu : trSlot (flat (rho xs)) = 1 := (rho_valid xs).2.2
        simp only [eu,prod_const_one]] at z
      exact z
    refine ⟨S,?_⟩
    unfold prob
    rw [eval_prefix]
    refine le_trans ?_ (sum_le_sum (s := S) (fun t _ => (P t).bell_bound hm _ (b t)))
    rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib]
    linarith only [hm',hS]
  · obtain ⟨v,hv,H,g⟩ := h
    obtain ⟨S,hS⟩ := select_finite H (show (15:ℝ)/16 < 1 by norm_num)
    refine ⟨S,?_⟩
    unfold prob
    rw [eval_prefix]
    refine le_trans ?_ (sum_le_sum (s := S) (fun t _ => (P t).key_bound hm _ (hv t)))
    rw [sum_sub_distrib,← mul_sum]
    linarith [g S]


/-- Finite observations of a possibly countable classical-quantum output.
Every public label is retained. Tests may inspect any finite subset. -/
abbrev BlocksCQ (T : Type) (m e : ℕ) := T → Fin m → Fin m → Loc (Fin e)
def restrictBlocks (X : BlocksCQ T m e) (S : Finset T) :
    (↥S × Fin m × Fin m) → Loc (Fin e) :=
  fun o => X o.1.val o.2.1 o.2.2

def nearBlocks (X Y : BlocksCQ T m e) (δ : ℝ) :=
  ∀ S : Finset T, spectralClose (restrictBlocks X S) (restrictBlocks Y S) δ

def idealBlocks (m : ℕ) (V : T → Loc (Fin e)) : BlocksCQ T m e :=
  fun t i j a b => if i=j then V t a b / (m:ℂ) else 0

theorem trace_block (V : T → Loc (Fin e)) (t : T) (i j : Fin m) :
    traceR (idealBlocks m V t i j) = if i=j then traceR (V t)/m else 0 := by
  by_cases h : i=j <;> simp [idealBlocks,h,traceR,sum_div]

theorem block_pass {X Y : BlocksCQ T m e} {V : T → Loc (Fin e)}
    {P : T → Terminal xs n m} {a b : ℝ}
    (h : nearBlocks X Y a) (g : nearBlocks Y (idealBlocks m V) b)
    (hv : ∀ t, positiveOp (V t)) (ht : HasSum (fun t => traceR (V t)) 1)
    (hp : ∀ t i j, traceR (X t i j) = prob ((P t).effect i j)) :
    SeriesPass P false (a+b) := by
  unfold SeriesPass
  simp only [Bool.false_eq_true,if_false]
  refine ⟨fun t => traceR (V t),fun t => sum_nonneg (fun i _ => diag_pos (hv t) i),ht,?_⟩
  intro S
  have D := marginal (close_triangle (spectral_close (h S)) (spectral_close (g S)))
  simp only [Fintype.sum_prod_type,restrictBlocks,hp,trace_block] at D
  rw [← sum_attach S (fun t => (P t).dist (traceR (V t)))]
  exact D


/-- The allowed families include complete discrete product instruments
and families whose every finite subfamily occurs in a finite pruning. -/
def Admissible (P : T → Terminal xs n m) := CompleteSeries P ∨ Exhaustible P

theorem admissible_budget {P : T → Terminal xs n m} (h : Admissible P) : Budget P :=
  h.elim series_budget cut_budget

/-- Closure on the observations used for the converse. The approximating
instrument is allowed to depend on the tolerance. Key comparison retains
all public labels and the Eve blocks, with a fixed common alphabet. -/
def LimitPass (xs : List (Step (2*k))) (n m : ℕ) (bell : Bool) (δ : ℝ) : Prop :=
  if bell then
    ∃ w : ℝ, 1-δ ≤ w ∧ ∀ η : ℝ, 0 < η →
      ∃ (T : Type) (P : T → Terminal xs n m) (v : T → ℝ) (u : ℝ),
        Admissible P ∧ (∀ t, (P t).BranchBell (v t)) ∧ HasSum v u ∧ |u-w| ≤ η
  else
    ∃ (T : Type) (e : ℕ) (Y : BlocksCQ T m e) (V : T → Loc (Fin e)),
      (∀ t, positiveOp (V t)) ∧ HasSum (fun t => traceR (V t)) 1 ∧
      nearBlocks Y (idealBlocks m V) δ ∧ ∀ η : ℝ, 0 < η →
        ∃ (P : T → Terminal xs n m) (X : BlocksCQ T m e), Admissible P ∧
          (∀ t i j, traceR (X t i j) = prob ((P t).effect i j)) ∧ nearBlocks X Y η

theorem limit_pass {δ : ℝ} {bell : Bool} (hd : 0 < δ) (h : LimitPass xs n m bell δ) :
    ∃ (T : Type) (P : T → Terminal xs n m), Budget P ∧ SeriesPass P bell (δ+δ) := by
  unfold LimitPass at h
  split at h
  · next hb =>
    obtain ⟨w,hw,H⟩ := h
    obtain ⟨T,P,v,u,a,b,g,z⟩ := H δ hd
    refine ⟨T,P,admissible_budget a,?_⟩
    rw [SeriesPass,if_pos hb]
    exact ⟨v,u,b,g,by linarith [(abs_le.mp z).1]⟩
  · next hb =>
    obtain ⟨T,e,Y,V,hv,ht,g,H⟩ := h
    obtain ⟨P,X,a,hp,z⟩ := H δ hd
    have bf : bell = false := by cases bell <;> simp_all
    subst bell
    exact ⟨T,P,admissible_budget a,block_pass z g hv ht hp⟩

def LimitRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ LimitPass xs n m bell δ

theorem limit_reduction {bell : Bool} {R : ℝ} (h : LimitRate xs bell R) : TestRate xs R := by
  intro s hs N
  obtain ⟨l,hl,u,hu,rate,b⟩ := h s hs (1/512) (by norm_num) N
  obtain ⟨T,P,hp,g⟩ := limit_pass (by norm_num) b
  obtain ⟨S,hS⟩ := budget_select hp hu g (by norm_num)
  obtain ⟨ppt,noise⟩ := budget_test hp S hu
  exact ⟨l,hl,u,prefixTest P S,hu,ppt,rate,hS,noise⟩


theorem restrict_near {X Y : Outcomes r m → Loc (Fin e)} {δ : ℝ}
    (h : closeCQ X Y δ) :
    nearBlocks (fun t i j => X (t,i,j)) (fun t i j => Y (t,i,j)) δ := by
  intro S
  apply close_spectral
  let f : (↥S × Fin m × Fin m) → Outcomes r m := fun o => (o.1.val,o.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨t,ht⟩,x⟩ ⟨⟨s,hs⟩,y⟩ eq
    simpa [f] using eq
  have sub (U : Outcomes r m → Loc (Fin e)) (hu : ∀ o, positiveOp (U o)) :
      ∑ o, traceR (U (f o)) ≤ ∑ o, traceR (U o) := by
    rw [← sum_image (f := fun o => traceR (U o)) (g := f) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun o _ _ =>
      sum_nonneg (fun i _ => diag_pos (hu o) i))
  obtain ⟨H,G,hp,gp,eq,ht⟩ := h
  exact ⟨H ∘ f,G ∘ f,fun o => hp _,fun o => gp _,fun o => eq (f o),
    (add_le_add (sub H hp) (sub G gp)).trans ht⟩

theorem finite_limit {bell : Bool} {R : ℝ} (h : SecureRate xs bell R) :
    LimitRate xs bell R := by
  intro s hs δ hd N
  obtain ⟨l,hl,t,u,d,hu,hR,P,S,hp⟩ := secure_reduction h s hs δ hd N
  refine ⟨l,hl,u,hu,hR,?_⟩
  unfold LimitPass
  have pass := finite_pass P S bell hu δ hp
  split at hp <;> rename_i hb
  · rw [if_pos hb]
    rw [SeriesPass,if_pos hb] at pass
    obtain ⟨v,w,b,g,hw⟩ := pass
    refine ⟨w,hw,?_⟩
    intro η hη
    exact ⟨Fin t,terminals P,v,w,.inl (finite_complete P),b,g,by simpa using hη.le⟩
  · rw [if_neg hb]
    obtain ⟨V,hv,ht,hk⟩ := hp
    let X : BlocksCQ (Fin t) u d := fun i j a => eve (result P S) (i,j,a)
    refine ⟨Fin t,d,X,V,hv,?_,restrict_near hk,?_⟩
    · rw [← ht]
      exact hasSum_fintype _
    intro η hη
    refine ⟨terminals P,X,.inl (finite_complete P),?_,fun _ => spectral_self _ hη.le⟩
    intro i j a
    exact (eve_trace (result P S) (i,j,a)).trans (leaf_law P S i j a).symm


def limitCapacity (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | LimitRate xs bell R})

theorem limit_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ bell, limitCapacity xs bell ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ ht ht'
  refine ⟨ys,l,d,?_⟩
  intro bell
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  intro R hR
  rcases Set.mem_insert_iff.mp hR with rfl | hr
  · exact upper_nonneg k θ ht'
  · exact b R (limit_reduction hr)

theorem limit_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        f*k < (k*Real.log 2 - limitCapacity xs bell) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  obtain ⟨ys,l,d,b⟩ := limit_bound k θ h (by linarith)
  refine ⟨ys,l,d,discard ys,?_⟩
  intro bell
  refine ⟨flagged_achievable ys bell,?_⟩
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ (b bell)

theorem limit_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        C < (k*Real.log 2 - limitCapacity xs bell) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := limit_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,?_⟩
  intro bell
  refine ⟨(g bell).1,lt_trans ?_ (g bell).2⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]


/-- A real integral specified only on its integrable functions. This
interface also permits non-atomic spaces. No finiteness of T is required. -/
structure Integral (T : Type) where
  has : (T → ℝ) → ℝ → Prop
  zero : has (fun _ => 0) 0
  add : ∀ {f g a b}, has f a → has g b → has (fun t => f t + g t) (a+b)
  scale : ∀ {f a}, has f a → ∀ c, has (fun t => f t * c) (a*c)
  mono : ∀ {f g a b}, has f a → has g b → (∀ t, f t ≤ g t) → a ≤ b

namespace Integral
variable (I : Integral T)
theorem sum {J : Type} (S : Finset J) {f : J → T → ℝ} {a : J → ℝ}
    (h : ∀ j, I.has (f j) (a j)) :
    I.has (fun t => ∑ j ∈ S, f j t) (∑ j ∈ S, a j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using I.zero
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact I.add (h j) ih

theorem sub {f g a b} (h : I.has f a) (e : I.has g b) :
    I.has (fun t => f t - g t) (a-b) := by
  simpa only [mul_neg_one,sub_eq_add_neg] using I.add h (I.scale e (-1))

theorem eval {E : T → Many xs n → ℝ} {Q : Many xs n → ℝ}
    (h : ∀ z, I.has (fun t => E t z) (Q z)) (M : Fin n → Slot xs → ℝ) :
    I.has (fun t => contract (E t) M) (contract Q M) :=
  I.sum (f := fun z t => E t z * ∏ j, M j (z j))
    (a := fun z => Q z * ∏ j, M j (z j)) univ (fun z => I.scale (h z) _)

def counting (T : Type) : Integral T where
  has := HasSum
  zero := hasSum_zero
  add := fun h g => h.add g
  scale := fun h c => h.mul_right c
  mono := fun h g l => hasSum_le l h g

end Integral

/-- Completeness and integrability of the selected entries of a
transcript-indexed product instrument density. -/
structure DensityFamily (I : Integral T) (xs : List (Step (2*k))) (n m : ℕ) where
  P : T → Terminal xs n m
  complete : ∀ z, I.has (fun t => (P t).total z) (∏ j, diagEntry (z j))
  integrable : ∀ z, ∃ a, I.has (fun t => (P t).test z) a

namespace DensityFamily
variable {I : Integral T} (D : DensityFamily I xs n m)

theorem integral_total (M : Fin n → Slot xs → ℝ) :
    I.has (fun t => contract (D.P t).total M) (∏ i, trSlot (M i)) := by
  have h := I.eval (E := fun t => (D.P t).total) D.complete M
  simp only [contract,← prod_mul_distrib] at h
  rw [← Fintype.prod_sum (fun i z => diagEntry z * M i z)] at h
  simp only [diag_sum_slots] at h
  exact h

def selected (z : Many xs n) := (D.integrable z).choose

theorem integral_test (M : Fin n → Slot xs → ℝ) :
    I.has (fun t => contract (D.P t).test M) (contract D.selected M) :=
  I.eval (E := fun t => (D.P t).test) (fun z => (D.integrable z).choose_spec) M

theorem ppt : PPT D.selected := by
  have b (F : Slot xs → Slot xs) (hf : F = id ∨ F = bob) :
      ProductEffect D.selected positive trSlot F := by
    intro M hp
    have h := D.integral_test (transList F M)
    have H := D.integral_total (transList F M)
    have d (t : T) := (D.P t).dominated _ (all_pos (D.P t) M F hf hp)
    have E : (∏ j, trSlot (transList F M j)) = ∏ j, trSlot (M j) := by
      apply prod_congr rfl
      intro j _
      rcases hf with rfl|rfl <;> rfl
    exact ⟨I.mono I.zero h (fun t => (d t).1),
      (I.mono h H (fun t => (d t).2)).trans_eq E⟩
  exact ⟨b id (.inl rfl),b bob (.inr rfl)⟩

theorem noise (hm : 0 < (m:ℝ)) : noiseProb D.selected ≤ 4/m := by
  have h := D.integral_test (fun _ => white)
  have H := D.integral_total (fun _ => white)
  simp only [white_trace,prod_const_one] at H
  have b := I.scale H (4/m)
  rw [one_mul] at b
  apply I.mono h b
  intro t
  exact ((D.P t).white_bound hm).trans_eq (mul_comm _ _)

def succeeds (bell : Bool) (δ : ℝ) : Prop :=
  if bell then ∃ v w, (∀ t, (D.P t).BranchBell (v t)) ∧ I.has v w ∧ 1-δ ≤ w
  else ∃ (v : T → ℝ) (w : ℝ), (∀ t, 0 ≤ v t) ∧ I.has v 1 ∧
    I.has (fun t => (D.P t).dist (v t)) w ∧ w ≤ 2*δ

theorem success {δ : ℝ} {bell : Bool} (h : D.succeeds bell δ)
    (hm : 0 < (m:ℝ)) (hd : δ ≤ 1/256) : 5/8 ≤ prob D.selected := by
  have ht := D.integral_test (fun _ => flat (rho xs))
  unfold succeeds at h
  unfold prob
  split at h
  · obtain ⟨v,w,b,hv,hw⟩ := h
    have hM := D.integral_total (fun _ => flat (rho xs))
    have eu : trSlot (flat (rho xs)) = 1 := (rho_valid xs).2.2
    simp only [eu,prod_const_one] at hM
    have r := I.sub (I.scale hv (27/40)) (I.scale (I.sub hM hv) 9)
    refine le_trans ?_ (I.mono r ht ?_)
    · linarith
    · intro t
      simpa only [mul_comm,Terminal.mass,prob] using (D.P t).bell_bound hm _ (b t)
  · obtain ⟨v,w,b,hv,hD,hw⟩ := h
    refine le_trans ?_ (I.mono (I.sub (I.scale hv (3/4)) hD) ht ?_)
    · linarith
    · intro t
      simpa only [mul_comm,prob] using (D.P t).key_bound hm _ (b t)
end DensityFamily


/-- Sufficient quantum criterion for the density version. Eve's state
and the ideal transcript density may vary with the public record. -/
theorem density_key {I : Integral T} (D : DensityFamily I xs n m)
    (X : BlocksCQ T m e) (V : T → Loc (Fin e)) (b : T → ℝ) (δ : ℝ)
    (hv : ∀ t, positiveOp (V t)) (hv1 : I.has (fun t => traceR (V t)) 1)
    (hx : ∀ t i j, traceR (X t i j) = prob ((D.P t).effect i j))
    (h : ∀ t, spectralClose (fun z : Fin m × Fin m => X t z.1 z.2)
      (fun z => idealBlocks m V t z.1 z.2) (b t))
    (hb : I.has b δ)
    (hd : ∃ a, I.has (fun t => (D.P t).dist (traceR (V t))) a) :
    D.succeeds false δ := by
  obtain ⟨a,ha⟩ := hd
  unfold DensityFamily.succeeds
  simp only [Bool.false_eq_true,if_false]
  refine ⟨_,a,fun t => sum_nonneg (fun i _ => diag_pos (hv t) i),hv1,ha,?_⟩
  rw [mul_comm]
  apply I.mono ha (I.scale hb 2)
  intro t
  have H := marginal (spectral_close (h t))
  simpa only [Fintype.sum_prod_type,hx,trace_block,Terminal.dist,mul_comm] using H

/-- Example of the integral interface using limits of weighted sums.
The sampling maps and the filter are fixed across all entries. -/
def quadrature {J : Type} (l : Filter J) [l.NeBot] (S : J → Finset T)
    (w : J → T → ℝ) (hw : ∀ j t, 0 ≤ w j t) : Integral T where
  has := fun f a => Tendsto (fun j => ∑ t ∈ S j, w j t * f t) l (nhds a)
  zero := by simp
  add := by
    intro f g a b hf hg
    simpa only [mul_add,sum_add_distrib] using hf.add hg
  scale := by
    intro f a hf c
    simpa only [sum_mul,mul_assoc] using hf.mul_const c
  mono := by
    intro f g a b hf hg h
    exact le_of_tendsto_of_tendsto' hf hg (fun j => sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (h t) (hw j t))

/-- An upper-envelope class. Each accuracy request may be met by a
different transcript space and local memory dimension. -/
def GeneralRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
    0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧
    (LimitPass xs n m bell δ ∨
      (∃ (T : Type) (P : T → Terminal xs n m), Admissible P ∧ SeriesPass P bell δ) ∨
      (∃ (T : Type) (I : Integral T) (D : DensityFamily I xs n m), D.succeeds bell δ))

theorem includes_limit {bell : Bool} {R : ℝ} (h : LimitRate xs bell R) :
    GeneralRate xs bell R := by
  intro s hs δ hd N
  obtain ⟨l,hl,u,hu,hr,g⟩ := h s hs δ hd N
  exact ⟨l,hl,u,hu,hr,.inl g⟩

theorem includes_finite {bell : Bool} {R : ℝ} (h : SecureRate xs bell R) :
    GeneralRate xs bell R := includes_limit (finite_limit h)

theorem general_reduction {bell : Bool} {R : ℝ} (h : GeneralRate xs bell R) :
    TestRate xs R := by
  intro s hs N
  obtain ⟨l,hl,u,hu,rate,hg⟩ := h s hs (1/512) (by norm_num) N
  have aux {T : Type} (P : T → Terminal xs l u) (hc : Budget P) {δ : ℝ}
      (hδ : δ ≤ 1/256) (pass : SeriesPass P bell δ) :
      ∃ Q : Many xs l → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/u := by
    obtain ⟨S,hS⟩ := budget_select hc hu pass hδ
    obtain ⟨ppt,noise⟩ := budget_test hc S hu
    exact ⟨_,ppt,hS,noise⟩
  have obtainTest : ∃ Q : Many xs l → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/u := by
    rcases hg with H | ⟨T,P,a,g⟩ | ⟨T,I,D,g⟩
    · obtain ⟨T,P,hp,hb⟩ := limit_pass (by norm_num) H
      exact aux P hp (by norm_num) hb
    · exact aux P (admissible_budget a) (by norm_num) g
    · exact ⟨D.selected,D.ppt,D.success g hu (by norm_num),D.noise hu⟩
  obtain ⟨Q,ppt,p,t⟩ := obtainTest
  exact ⟨l,hl,u,Q,hu,ppt,rate,p,t⟩


def generalCapacity (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | GeneralRate xs bell R})

theorem general_bound (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ bell, generalCapacity xs bell ≤ U (qdim k) θ := by
  obtain ⟨ys,l,d,_,b⟩ := collective_certificate k θ ht ht'
  refine ⟨ys,l,d,?_⟩
  intro bell
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  intro R hR
  rcases Set.mem_insert_iff.mp hR with rfl | hr
  · exact upper_nonneg k θ ht'
  · exact b R (general_reduction hr)

theorem general_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        f*k < (k*Real.log 2 - generalCapacity xs bell) / Real.log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  refine ⟨θ,h,h',K,?_⟩
  intro k hk
  obtain ⟨ys,l,d,b⟩ := general_bound k θ h (by linarith)
  refine ⟨ys,l,d,discard ys,?_⟩
  intro bell
  refine ⟨flagged_achievable ys bell,?_⟩
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ (b bell)

theorem general_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      ∀ bell, FlagRate xs bell (k*Real.log 2) ∧
        C < (k*Real.log 2 - generalCapacity xs bell) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := general_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,?_⟩
  intro bell
  refine ⟨(g bell).1,lt_trans ?_ (g bell).2⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]



/-- Reachable prefixes indexed by depth, local memories, cumulative
Kraus maps and the set of complete public histories below that prefix. -/
abbrev Nodes (xs : List (Step (2*k))) (n : ℕ) (T : Type) :=
  ℕ → {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
    Op (Alice xs n) X → Op (Bob xs n) Y → Set T → Prop

inductive Next (P : T → Terminal xs n m) (N : Nodes xs n T)
    (len : T → ℕ) (d : ℕ) :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
    Op (Alice xs n) X → Op (Bob xs n) Y → Set T → Prop
  | done {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} (t : T)
      (U : Final X m (P t).p) (V : Final Y m (P t).q)
      (hu : gram U = identLoc) (hv : gram V = identLoc)
      (el : (P t).L = chain K U) (er : (P t).R = chain H V) :
      Next P N len d K H {t}
  | left {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S G : Set T}
      (J : Op X U) (F : Op X V) (h : gram J + gram F = identLoc)
      (a : N (d+1) (chain K J) H S) (b : N (d+1) (chain K F) H G)
      (sep : Disjoint S G) (long : ∀ t ∈ S ∪ G, d < len t) :
      Next P N len d K H (S ∪ G)
  | right {X Y U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S G : Set T}
      (J : Op Y U) (F : Op Y V) (h : gram J + gram F = identLoc)
      (a : N (d+1) K (chain H J) S) (b : N (d+1) K (chain H F) G)
      (sep : Disjoint S G) (long : ∀ t ∈ S ∪ G, d < len t) :
      Next P N len d K H (S ∪ G)

/-- No common finite upper bound on the lengths is required. -/
structure Unbounded (P : T → Terminal xs n m) where
  N : Nodes xs n T
  len : T → ℕ
  start : N 0 (wire _) (wire _) Set.univ
  step : ∀ {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Set T},
    N d K H S → Next P N len d K H S

theorem pruning {P : T → Terminal xs n m} (U : Unbounded P)
    (fuel : ℕ) {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : Op (Alice xs n) X} {H : Op (Bob xs n) Y} {S : Set T} (a : U.N d K H S) :
    ∃ G : Finset T, Cut P K H G ∧ (∀ t ∈ G, t ∈ S) ∧
      ∀ t ∈ S, U.len t ≤ d+fuel → t ∈ G := by
  classical
  induction fuel generalizing d X Y S with
  | zero =>
    cases U.step a with
    | done t V W hv hw el er =>
      exact ⟨{t},.done t V W hv hw el er,by simp,by simp⟩
    | left J F h b c sep long =>
      refine ⟨∅,.live _ _,by simp,?_⟩
      intro t ht hl
      exact False.elim (by have := long t ht; omega)
    | right J F h b c sep long =>
      refine ⟨∅,.live _ _,by simp,?_⟩
      intro t ht hl
      exact False.elim (by have := long t ht; omega)
  | succ fuel ih =>
    cases U.step a with
    | done t V W hv hw el er =>
      exact ⟨{t},.done t V W hv hw el er,by simp,by simp⟩
    | left J F h b c sep long =>
      obtain ⟨L,cl,sl,tl⟩ := ih b
      obtain ⟨R,cr,sr,tr⟩ := ih c
      have eq : Disjoint L R := Finset.disjoint_left.mpr
        (fun {t} lt rt => Set.disjoint_left.mp sep (sl t lt) (sr t rt))
      refine ⟨L ∪ R,.left J F h cl cr eq,?_,?_⟩
      · intro t ht
        exact (mem_union.mp ht).imp (sl t) (sr t)
      · intro t ht hl
        exact mem_union.mpr (Or.imp (fun v => tl t v (by omega)) (fun v => tr t v (by omega)) ht)
    | right J F h b c sep long =>
      obtain ⟨L,cl,sl,tl⟩ := ih b
      obtain ⟨R,cr,sr,tr⟩ := ih c
      have eq : Disjoint L R := Finset.disjoint_left.mpr
        (fun {t} lt rt => Set.disjoint_left.mp sep (sl t lt) (sr t rt))
      refine ⟨L ∪ R,.right J F h cl cr eq,?_,?_⟩
      · intro t ht
        exact (mem_union.mp ht).imp (sl t) (sr t)
      · intro t ht hl
        exact mem_union.mpr (Or.imp (fun v => tl t v (by omega)) (fun v => tr t v (by omega)) ht)

theorem unbounded_exhaustible {P : T → Terminal xs n m} (U : Unbounded P) :
    Exhaustible P := by
  intro S
  obtain ⟨G,c,_,h⟩ := pruning U (S.sup U.len) U.start
  refine ⟨G,?_,c⟩
  intro t ht
  exact h t (Set.mem_univ _) (by simpa using (Finset.le_sup (f := U.len) ht))


namespace Terminal
def coeff (P : Terminal xs n m) (o : Outcomes 1 m)
    (i : Fin P.p) (j : Fin P.q) (u : Input xs n) : ℂ :=
  P.L u.1 (o.2.1,i) * P.R u.2 (o.2.2,j)

def amp (P : Terminal xs n m) (S : Purification xs n e)
    (o : Outcomes 1 m) (i : Fin P.p) (j : Fin P.q) (a : Fin e) : ℂ :=
  ∑ u, S.psi u a * coeff P o i j u

def born (P : Terminal xs n m) (S : Purification xs n e)
    (o : Outcomes 1 m) : ℝ :=
  ∑ i, ∑ j, ∑ a, norm2 (amp P S o i j a)

theorem coeff_eq (P : Terminal xs n m) (o : Outcomes 1 m)
    (i : Fin P.p) (j : Fin P.q) (z : Many xs n) :
    ((starRingEnd ℂ) (coeff P o i j (atSlot z)) *
      coeff P o i j (atSlot (swapAll z))).re =
    pureLeaf (rows (P.L) o.2.1 i) (rows (P.R) o.2.2 j) z := by
  rw [← together_outer]
  simp only [together,row_eq,coeff,atSlot,map_mul]
  congr 1
  ring

theorem born_eq (P : Terminal xs n m) (S : Purification xs n e)
    (o : Outcomes 1 m) :
    born P S o = prob (P.effect o.2.1 o.2.2) := by
  have h (i : Fin P.p) (j : Fin P.q) :
      ∑ a, norm2 (amp P S o i j a) =
      prob (pureLeaf (rows (P.L) o.2.1 i) (rows (P.R) o.2.2 j)) := by
    simpa only [amp,coeff_eq] using S.reduced (coeff P o i j)
  simp only [born,h,effect,leafFamily,prob,contract,sum_mul]
  rw [sum_comm (s := (univ : Finset (Many xs n)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def coordinate (W : Outcomes 1 m → Fin p → Fin q → Fin e → ℂ)
    (o : Outcomes 1 m) (b : Env p q e) : ℝ :=
  let z := W o b.1 b.2.1 b.2.2.1
  if b.2.2.2 then z.im else z.re

def realAmp (W : Outcomes 1 m → Fin p → Fin q → Fin e → ℂ)
    (o : Outcomes 1 m) (i : Fin (Fintype.card (Env p q e))) :=
  coordinate W o ((Fintype.equivFin (Env p q e)).symm i)

theorem real_diagonal (W : Outcomes 1 m → Fin p → Fin q → Fin e → ℂ)
    (o : Outcomes 1 m) :
    (∑ i, ∑ j, ∑ a, norm2 (W o i j a)) = ∑ i, (realAmp W o i)^2 := by
  unfold realAmp
  rw [Equiv.sum_comp (Fintype.equivFin (Env p q e)).symm (fun u => coordinate W o u ^ 2)]
  simp [Env,Fintype.sum_prod_type,Fintype.sum_bool,coordinate,norm2,add_comm]

theorem real_score (W : Outcomes 1 m → Fin p → Fin q → Fin e → ℂ)
    (hm : 0 < (m:ℝ)) : score (realAmp W) = (∑ t, ∑ i, ∑ j, ∑ a, norm2 (∑ x, W (t,x,x) i j a) / m) := by
  unfold score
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


def overlap (P : Terminal xs n m) (S : Purification xs n e) : ℝ :=
  ∑ t, ∑ i, ∑ j, ∑ a, norm2 (∑ x, P.amp S (t,x,x) i j a) / m

theorem overlap_ok (P : Terminal xs n m) (S : Purification xs n e)
    (hm : 0 < (m:ℝ)) : P.BranchBell (P.overlap S) := by
  refine ⟨_,realAmp (P.amp S),?_,(real_score (P.amp S) hm).symm⟩
  intro i j
  exact (P.born_eq S (0,i,j)).symm.trans (real_diagonal _ _)

def block (P : Terminal xs n m) (S : Purification xs n e) (x y : Fin m) : Loc (Fin e) :=
  fun a b => ∑ i, ∑ j, P.amp S (0,x,y) i j a * (starRingEnd ℂ) (P.amp S (0,x,y) i j b)

theorem block_trace (P : Terminal xs n m) (S : Purification xs n e) (x y : Fin m) :
    traceR (P.block S x y) = prob (P.effect x y) := by
  refine Eq.trans ?_ (P.born_eq S (0,x,y))
  simp only [traceR,block,Complex.re_sum,born]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [norm2,pow_two]

end Terminal

def TreeSuccess (P : T → Terminal xs n m) (S : Purification xs n e)
    (bell : Bool) (δ : ℝ) : Prop :=
  if bell then ∃ w, HasSum (fun t => (P t).overlap S) w ∧ 1-δ ≤ w
  else ∃ V : T → Loc (Fin e), (∀ t, positiveOp (V t)) ∧
    HasSum (fun t => traceR (V t)) 1 ∧
    nearBlocks (fun t => (P t).block S) (idealBlocks m V) δ

def UnboundedRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (T : Type) (P : T → Terminal xs n m),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ Nonempty (Unbounded P) ∧
      HasSum (fun t => (P t).mass) 1 ∧
      ∀ (e : ℕ) (S : Purification xs n e), TreeSuccess P S bell δ

theorem unbounded_limit {bell : Bool} {R : ℝ} (h : UnboundedRate xs bell R) :
    LimitRate xs bell R := by
  intro s hs δ hd N
  obtain ⟨l,H⟩ := h s hs δ hd
  obtain ⟨u,T,P,hu,hR,⟨U⟩,_,g⟩ := H (max N l) (le_max_right _ _)
  obtain ⟨d,⟨S⟩⟩ := purification_exists xs (max N l)
  have b := g d S
  have a : Admissible P := .inr (unbounded_exhaustible U)
  refine ⟨max N l,le_max_left _ _,u,hu,hR,?_⟩
  unfold LimitPass
  unfold TreeSuccess at b
  split at b <;> rename_i hb
  · rw [if_pos hb]
    obtain ⟨w,hw,hq⟩ := b
    refine ⟨w,hq,?_⟩
    intro η he
    exact ⟨T,P,_,w,a,fun t => (P t).overlap_ok S hu,hw,by simpa using he.le⟩
  · rw [if_neg hb]
    obtain ⟨V,hv,ht,c⟩ := b
    refine ⟨T,d,fun t => (P t).block S,V,hv,ht,c,?_⟩
    intro η he
    exact ⟨P,_,a,fun t => (P t).block_trace S,fun _ => spectral_self _ he.le⟩

theorem includes_unbounded {bell : Bool} {R : ℝ} (h : UnboundedRate xs bell R) :
    GeneralRate xs bell R := includes_limit (unbounded_limit h)


/-- Half the sum of absolute eigenvalues of the Hermitian difference
blocks. The eigenvalues here are the canonical Mathlib enumeration. -/
def traceDistance {O : Type} [Fintype O] (X Y : O → Loc (Fin e))
    (h : ∀ o, herm (X o - Y o)) :=
  (∑ o, ∑ i, |Matrix.IsHermitian.eigenvalues (A := (X o - Y o : Sq e)) (h o) i|) / 2

theorem canonical_distance {O : Type} [Fintype O] (X Y : O → Loc (Fin e))
    (h : ∀ o, herm (X o - Y o)) (δ : ℝ) :
    closeCQ X Y δ ↔ traceDistance X Y h ≤ δ :=
  distance_iff X Y δ _ (fun o => canonical_spectrum _ (h o))

theorem eve_herm (W : Output r m p q e) (o : Outcomes r m) : herm (eve W o) := by
  change Matrix.conjTranspose (eve W o : Sq e) = (eve W o : Sq e)
  ext i j : 1
  simp [Matrix.conjTranspose_apply,eve,Complex.star_def,mul_comm]

theorem ideal_herm (V : Fin r → Loc (Fin e)) (h : ∀ t, positiveOp (V t))
    (o : Outcomes r m) : herm (idealEve V o) := by
  change Matrix.conjTranspose (idealEve V o : Sq e) = (idealEve V o : Sq e)
  ext i j : 1
  have b : star (V o.1 j i) = V o.1 i j :=
    congrArg (fun M : Sq e => M i j) (herm_positive (h o.1))
  by_cases q : o.2.1 = o.2.2 <;> simp [Matrix.conjTranspose_apply,idealEve,q,b]

theorem secret_distance (W : Output r m p q e) (δ : ℝ) :
    Secret W δ ↔ ∃ (V : Fin r → Loc (Fin e)) (h : ∀ t, positiveOp (V t)),
      (∑ t, traceR (V t)) = 1 ∧
      traceDistance (eve W) (idealEve V)
        (fun o => herm_sub (eve_herm W o) (ideal_herm V h o)) ≤ δ := by
  constructor
  · rintro ⟨V,h,ht,hc⟩
    exact ⟨V,h,ht,(canonical_distance _ _ _ _).mp hc⟩
  · rintro ⟨V,h,ht,hc⟩
    exact ⟨V,h,ht,(canonical_distance _ _ (fun o =>
      herm_sub (eve_herm W o) (ideal_herm V h o)) _).mpr hc⟩

end Lockability.Instrument
#print axioms Lockability.Instrument.rows_unitary
#print axioms Lockability.Instrument.row_back
#print axioms Lockability.Instrument.canonical_spectrum
#print axioms Lockability.Instrument.spectral_exists
#print axioms Lockability.Instrument.herm_gram
#print axioms Lockability.Instrument.herm_positive
#print axioms Lockability.Instrument.herm_sub
#print axioms Lockability.Instrument.close_spectral
#print axioms Lockability.Instrument.spectral_iff
#print axioms Lockability.Instrument.secret_iff
#print axioms Lockability.Instrument.Terminal.total_eq
#print axioms Lockability.Instrument.Terminal.direct
#print axioms Lockability.Instrument.Terminal.transposed
#print axioms Lockability.Instrument.Terminal.weights
#print axioms Lockability.Instrument.Terminal.left_pos
#print axioms Lockability.Instrument.Terminal.right_pos
#print axioms Lockability.Instrument.Terminal.pass_bit
#print axioms Lockability.Instrument.Terminal.eval_test
#print axioms Lockability.Instrument.Terminal.eval_total
#print axioms Lockability.Instrument.Terminal.dominated
#print axioms Lockability.Instrument.Terminal.white_bound
#print axioms Lockability.Instrument.Terminal.keep
#print axioms Lockability.Instrument.eval_prefix
#print axioms Lockability.Instrument.total_series
#print axioms Lockability.Instrument.prefix_effect
#print axioms Lockability.Instrument.prefix_ppt
#print axioms Lockability.Instrument.prefix_noise
#print axioms Lockability.Instrument.Terminal.key_bound
#print axioms Lockability.Instrument.Terminal.bell_bound
#print axioms Lockability.Instrument.series_mass
#print axioms Lockability.Instrument.select_finite
#print axioms Lockability.Instrument.finite_test
#print axioms Lockability.Instrument.series_reduction
#print axioms Lockability.Instrument.series_bound
#print axioms Lockability.Instrument.finite_complete
#print axioms Lockability.Instrument.leaf_law
#print axioms Lockability.Instrument.finite_pass
#print axioms Lockability.Instrument.finite_inclusion
#print axioms Lockability.Instrument.secure_inclusion
#print axioms Lockability.Instrument.all_pos
#print axioms Lockability.Instrument.total_pos
#print axioms Lockability.Instrument.series_budget
#print axioms Lockability.Instrument.live_pos
#print axioms Lockability.Instrument.cut_bound
#print axioms Lockability.Instrument.cut_budget
#print axioms Lockability.Instrument.budget_test
#print axioms Lockability.Instrument.budget_select
#print axioms Lockability.Instrument.trace_block
#print axioms Lockability.Instrument.block_pass
#print axioms Lockability.Instrument.admissible_budget
#print axioms Lockability.Instrument.limit_pass
#print axioms Lockability.Instrument.limit_reduction
#print axioms Lockability.Instrument.restrict_near
#print axioms Lockability.Instrument.finite_limit
#print axioms Lockability.Instrument.limit_bound
#print axioms Lockability.Instrument.limit_fraction
#print axioms Lockability.Instrument.limit_gap
#print axioms Lockability.Instrument.Integral.sum
#print axioms Lockability.Instrument.Integral.sub
#print axioms Lockability.Instrument.Integral.eval
#print axioms Lockability.Instrument.DensityFamily.integral_total
#print axioms Lockability.Instrument.DensityFamily.integral_test
#print axioms Lockability.Instrument.DensityFamily.ppt
#print axioms Lockability.Instrument.DensityFamily.noise
#print axioms Lockability.Instrument.DensityFamily.success
#print axioms Lockability.Instrument.density_key
#print axioms Lockability.Instrument.includes_limit
#print axioms Lockability.Instrument.includes_finite
#print axioms Lockability.Instrument.general_reduction
#print axioms Lockability.Instrument.general_bound
#print axioms Lockability.Instrument.general_fraction
#print axioms Lockability.Instrument.general_gap
#print axioms Lockability.Instrument.pruning
#print axioms Lockability.Instrument.unbounded_exhaustible
#print axioms Lockability.Instrument.Terminal.coeff_eq
#print axioms Lockability.Instrument.Terminal.born_eq
#print axioms Lockability.Instrument.Terminal.real_diagonal
#print axioms Lockability.Instrument.Terminal.real_score
#print axioms Lockability.Instrument.Terminal.overlap_ok
#print axioms Lockability.Instrument.Terminal.block_trace
#print axioms Lockability.Instrument.unbounded_limit
#print axioms Lockability.Instrument.includes_unbounded
#print axioms Lockability.Instrument.canonical_distance
#print axioms Lockability.Instrument.eve_herm
#print axioms Lockability.Instrument.ideal_herm
#print axioms Lockability.Instrument.secret_distance
