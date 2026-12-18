import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset Filter
open scoped Topology
namespace Lockability

/- A2. A Hermitian form restricted to the real span of x and y has
coefficients xx, Re xy, yy. Evaluate auxiliary vectors (x, sqrt(2) y).
The variables x and y themselves can be arbitrary complex vectors. -/
structure Form where
  xx : ℝ
  xy : ℝ
  yy : ℝ

def Form.eval (h : Form) (t : ℝ) := h.xx + 2*t*h.xy + t^2*h.yy

def g (d : ℝ) := 3*d^2 + 3*d + 1

def upper (d : ℝ) (h : Form) := h.xx + 2*g d*h.yy

-- p is rho^Gamma/d and b is (2 rho - tau)^Gamma.
def signedBlock (d : ℝ) (p b : Form) :=
  b.eval (-2)/3 + d*(4*p.xy-2*p.yy)

def dominates (h p : Form) :=
  (∀ t, |p.eval t| ≤ h.eval t) ∧ |p.yy| ≤ h.yy

theorem block_side (d : ℝ) (hd : 0 ≤ d) (h p b : Form)
    (hp : dominates h p) (hb : dominates h b) :
    0 ≤ upper d h + signedBlock d p b := by
  have h₀ := (abs_le.mp (hb.1 (-2))).1
  have h₁ := (abs_le.mp (hp.1 (1+3*d))).1
  have h₂ := (abs_le.mp (hp.1 (1-3*d))).2
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hp.2).2 hd
  unfold upper g signedBlock
  simp only [Form.eval] at *
  linarith only [h₀,h₁,h₂,h₃]

def Form.neg (h : Form) : Form := ⟨-h.xx,-h.xy,-h.yy⟩

theorem dom_neg (h p : Form) (hp : dominates h p) : dominates h p.neg := by
  constructor
  · intro t
    have e : p.neg.eval t = -p.eval t := by simp [Form.eval,Form.neg]; ring
    rw [e,abs_neg]
    exact hp.1 t
  · simpa only [Form.neg,abs_neg] using hp.2

theorem block_A2 (d : ℝ) (hd : 0 ≤ d) (h p b : Form)
    (hp : dominates h p) (hb : dominates h b) :
    |signedBlock d p b| ≤ upper d h := by
  have h₁ := block_side d hd h p b hp hb
  have h₂ := block_side d hd h p.neg b.neg (dom_neg _ _ hp) (dom_neg _ _ hb)
  have e : signedBlock d p.neg b.neg = -signedBlock d p b := by
    simp only [signedBlock, Form.eval, Form.neg]
    ring
  rw [e] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/- A positive multilinear evaluation on a tensor product is nonnegative
on lists of positive factors, even for entangled test operators.
Only its two additive identities at Y ± X are needed. -/
structure Evaluation {E : Type} [Add E] [Sub E] (pos : E → Prop) (n : ℕ) where
  run : List E → ℝ
  nonneg : ∀ l, l.length = n → (∀ z ∈ l, pos z) → 0 ≤ run l
  add : ∀ u v x y, run (u ++ (x+y)::v) = run (u ++ x::v) + run (u ++ y::v)
  sub : ∀ u v x y, run (u ++ (x-y)::v) = run (u ++ x::v) - run (u ++ y::v)

section Tensor
variable {E : Type} [Add E] [Sub E] {pos : E → Prop} {n : ℕ}

theorem tensor_aux (T : Evaluation pos n) (X Y : E)
    (plus : pos (Y+X)) (minus : pos (Y-X)) (k : ℕ) (u : List E)
    (hu : ∀ z ∈ u, pos z) (len : u.length+k=n) :
    |T.run (u ++ List.replicate k X)| ≤ T.run (u ++ List.replicate k Y) := by
  induction k generalizing u with
  | zero =>
    simp only [List.replicate_zero,List.append_nil]
    exact le_of_eq (abs_of_nonneg (T.nonneg u (by simpa using len) hu))
  | succ k ih =>
    have step (Z : E) (hz : pos Z) :
        |T.run (u ++ Z::List.replicate k X)| ≤ T.run (u ++ Z::List.replicate k Y) := by
      have h : ∀ z ∈ u ++ [Z], pos z := by
        intro z h
        rcases List.mem_append.mp h with h|h
        · exact hu z h
        · simp only [List.mem_singleton] at h
          exact h.symm ▸ hz
      simpa using ih (u ++ [Z]) h (by simp; omega)
    have p := step _ plus
    have m := step _ minus
    rw [T.add,T.add,abs_le] at p
    rw [T.sub,T.sub,abs_le] at m
    rw [List.replicate_succ,List.replicate_succ,abs_le]
    constructor <;> linarith

theorem tensor_A4 (T : Evaluation pos n) (X Y : E)
    (plus : pos (Y+X)) (minus : pos (Y-X)) :
    |T.run (List.replicate n X)| ≤ T.run (List.replicate n Y) := by
  simpa using tensor_aux T X Y plus minus n [] (by simp) (by simp)
end Tensor

/-- A3 evaluated against an effect. The distinguished all-u atom has weight b.
Every other signed product block has an expectation in [-1,1]. -/
theorem truncation_A3 {ι : Type} (S : Finset ι) (w z : ι → ℝ) (b p : ℝ)
    (mass : ∑ i ∈ S, w i = 1-b) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hz : ∀ i ∈ S, |z i| ≤ 1) (hp : |p| ≤ 1) :
    |b*p + (∑ i ∈ S, w i*z i) - p| ≤ 2*(1-b) := by
  have bound : |∑ i ∈ S, w i*z i| ≤ 1-b := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← mass]
    apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_nonneg (hw i hi)]
    exact mul_le_of_le_one_right (hw i hi) (hz i hi)
  have hb : 0 ≤ 1-b := (abs_nonneg _).trans bound
  have q := mul_le_mul_of_nonneg_left hp hb
  rw [← abs_of_nonneg hb, ← abs_mul] at q
  rw [abs_of_nonneg hb] at q
  rw [abs_le] at bound q ⊢
  constructor <;> linarith

theorem interpolate (a d t θ : ℝ) (j : ℕ) (hd : 0 < d) (ht : 0 ≤ t)
    (hθ : 0 < θ) (hθ' : θ < 1) (ha : 0 ≤ a)
    (h₁ : a ≤ d ^ ((5-6/θ)*(j:ℝ))) (h₂ : a ≤ t*d^(5*(j:ℝ))) :
    a ≤ (d⁻¹)^j * t^(1-θ) := by
  have q := mul_le_mul (Real.rpow_le_rpow ha h₁ hθ.le)
    (Real.rpow_le_rpow ha h₂ (sub_nonneg.mpr hθ'.le))
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg (ha.trans h₁) _)
  have e : (5-6/θ)*(j:ℝ)*θ+5*j*(1-θ) = -(j:ℝ) := by field_simp; ring
  rw [← Real.rpow_add' ha (show θ+(1-θ)≠0 by linarith),
    show θ+(1-θ)=1 by ring, Real.rpow_one, Real.mul_rpow ht (by positivity),
    ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, mul_left_comm,
    ← Real.rpow_add hd, e, Real.rpow_neg hd.le, Real.rpow_natCast, ← inv_pow,
    mul_comm] at q
  exact q

def terms (n : ℕ) := (range n).powerset

theorem sum_A6 (d t θ : ℝ) (n : ℕ) (a : Finset ℕ → ℝ) (hd : 0 < d)
    (ht : 0 ≤ t) (hθ : 0 < θ) (hθ' : θ < 1)
    (ha : ∀ J ∈ terms n, 0 ≤ a J)
    (h₁ : ∀ J ∈ terms n, a J ≤ d ^ ((5-6/θ)*(J.card:ℝ)))
    (h₂ : ∀ J ∈ terms n, a J ≤ t*d^(5*(J.card:ℝ))) :
    ∑ J ∈ terms n, a J ≤ (1+d⁻¹)^n*t^(1-θ) := by
  have e : (1+d⁻¹)^n = ∑ J ∈ terms n, (d⁻¹)^J.card := by
    simpa [terms,add_comm] using prod_add (fun _ : ℕ => d⁻¹) (fun _ => (1:ℝ)) (range n)
  rw [e,sum_mul]
  exact sum_le_sum fun J h => interpolate _ _ _ _ _ hd ht hθ hθ' (ha J h) (h₁ J h) (h₂ J h)


def binom : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (2*binom n f + binom n (fun x => f (x+1)))/3

theorem affine (n : ℕ) (f : ℝ → ℝ) (s t : ℝ) :
    binom n (fun x => s+t*f x) = s+t*binom n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [binom,binom,ih,ih (fun x => f (x+1))]
    ring

theorem monotone_binom (n : ℕ) (f h : ℝ → ℝ) (le : ∀ x, f x ≤ h x) :
    binom n f ≤ binom n h := by
  induction n generalizing f h with
  | zero => exact le 0
  | succ n ih =>
    rw [binom,binom]
    linarith only [ih _ _ le, ih (fun x => f (x+1)) (fun x => h (x+1)) (fun x => le _)]

theorem moment (n : ℕ) (a : ℝ) :
    binom n (fun x => (x-a)^2) = 2*n/9+((n:ℝ)/3-a)^2 := by
  induction n generalizing a with
  | zero => simp [binom]
  | succ n ih =>
    rw [binom,ih,show (fun x : ℝ => (x+1-a)^2) = (fun x => (x-(a-1))^2) by
      funext x; ring,ih]
    push_cast
    ring

def below (l : ℕ) (x : ℝ) : ℝ := if x ≤ l then 1 else 0
def mass (n l : ℕ) := binom n (below l)

theorem tail (n l : ℕ) (δ : ℝ) (hd : 0 < δ)
    (hl : (1/3+δ)*n ≤ (l:ℝ)) (hn : 4 < δ^2*n) : 15/16 ≤ mass n l := by
  let t := (δ*n)^2
  have h := monotone_binom n (fun x => t+(-t)*below l x)
      (fun x => (x-(n:ℝ)/3)^2) (by
    intro x
    dsimp only [below]
    split
    · linarith [sq_nonneg (x-(n:ℝ)/3)]
    · have hn' : 0 ≤ δ*n := by positivity
      dsimp [t]
      nlinarith)
  rw [affine,moment] at h
  change 15/16 ≤ binom n (below l)
  by_contra! hbad
  have hn' : 0 < (n:ℝ) := by
    by_contra! hn'
    have : (n:ℝ) = 0 := le_antisymm hn' (by positivity)
    rw [this] at hn
    norm_num at hn
  have h' := mul_lt_mul_of_pos_left hbad (show 0 < t by dsimp [t]; positivity)
  dsimp [t] at h h'
  linarith only [h,h',mul_lt_mul_of_pos_right hn hn',hn']


def accept (L M : ℝ) (x : ℝ) : ℝ := if x ≤ L/M then 1 else 0

/-- Finite transcript model. Noise and ideal transcript laws can differ.
The event probability on the real state is controlled by trace distance. -/
structure Test (M L ε p t : ℝ) where
  keys : ℕ
  size : (keys:ℝ) = M
  rows : ℕ
  x : Fin rows → Fin keys → ℝ
  y : Fin rows → Fin keys → ℝ
  u : Fin rows → ℝ
  v : Fin rows → ℝ
  hx : ∀ i j, 0 ≤ x i j
  hy : ∀ i j, 0 ≤ y i j
  hu : ∀ i, 0 ≤ u i
  hv : ∀ i, 0 ≤ v i
  sx : ∀ i, ∑ j, x i j = 1
  sy : ∀ i, ∑ j, y i j = 1
  su : ∑ i, u i = 1
  sv : ∑ i, v i = 1
  noise : t = ∑ i, u i * ∑ j, accept L M (x i j)*x i j*y i j
  distance : (∑ i, v i * ∑ j, accept L M (x i j)/M) ≤ p+ε

theorem test_bound {M L ε p t : ℝ} (T : Test M L ε p t) (hm : 0 < M) (hl : 0 < L) :
    t ≤ L/M ∧ 1-ε-1/L ≤ p := by
  constructor
  · rw [T.noise, ← one_mul (L/M), ← T.su,sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (T.hu i)
    calc
      _ ≤ ∑ j, (L/M)*T.y i j := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (T.hy i j)
        unfold accept
        split
        · rename_i h; simpa using h
        · simp only [zero_mul]; positivity
      _ = _ := by rw [← mul_sum,T.sy,mul_one]
  · have h : 1-1/L ≤ ∑ i, T.v i * ∑ j, accept L M (T.x i j)/M := by
      rw [← one_mul (1-1/L), ← T.sv,sum_mul,T.sv]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (T.hv i)
      calc
        _ = ∑ j, (1/M-T.x i j/L) := by
          rw [sum_sub_distrib,← sum_div (f := T.x i),T.sx,sum_const,card_univ,Fintype.card_fin,
            nsmul_eq_mul,T.size,mul_one_div,div_self hm.ne']
        _ ≤ _ := by
          apply sum_le_sum
          intro j _
          unfold accept
          split
          · exact sub_le_self _ (div_nonneg (T.hx i j) hl.le)
          · rename_i h
            rw [zero_div, sub_nonpos,div_le_div_iff hm hl,one_mul]
            exact ((div_lt_iff hm).mp (lt_of_not_ge h)).le
    linarith only [h,T.distance]


/-- Quantum input interface for one cutoff. E is the space of Hermitian
matrices, I indexes vectors. The two expansions are evaluated in different
auxiliary bases. No bound on p in terms of t is assumed. -/
structure Data (d θ p t : ℝ) (n l : ℕ) where
  E : Type
  addE : Add E
  subE : Sub E
  pos : E → Prop
  X : E
  Y : E
  I : Type
  H : I → Form
  P : I → Form
  B : I → Form
  rho : ∀ i, dominates (H i) (P i)
  err : ∀ i, dominates (H i) (B i)
  plus : (∀ i, 0 ≤ upper d (H i) + signedBlock d (P i) (B i)) → pos (addE.add Y X)
  minus : (∀ i, 0 ≤ upper d (H i) - signedBlock d (P i) (B i)) → pos (subE.sub Y X)
  T : @Evaluation E addE subE pos n
  atoms : ℕ
  w : Fin atoms → ℝ
  z : Fin atoms → ℝ
  weights : ∑ i, w i = 1-mass n l
  hw : ∀ i, 0 ≤ w i
  hz : ∀ i, |z i| ≤ 1
  hp : |p| ≤ 1
  lowerExp : T.run (List.replicate n X) = mass n l*p + ∑ i, w i*z i
  c : ℕ → ℝ
  hc : ∀ j, 0 ≤ c j
  norm : ∑ j ∈ range (l+1), c j = 1
  a : Finset ℕ → ℝ
  ha : ∀ J ∈ terms n, 0 ≤ a J
  upperExp : T.run (List.replicate n Y) =
    (∑ j ∈ range (l+1), c j*g d^j) * ∑ J ∈ terms n, a J
  trF : ℝ
  opF : ℝ
  tr0 : 0 ≤ trF
  op0 : 0 ≤ opF
  tr : trF ≤ d ^ ((5:ℝ)-6/θ)
  op : opF ≤ d^(5:ℝ)
  ppt : ∀ J ∈ terms n, a J ≤ trF^J.card
  dual : ∀ J ∈ terms n, a J ≤ t*opF^J.card

theorem g_one {d : ℝ} (hd : 0 < d) : 1 < g d := by
  unfold g
  nlinarith [sq_nonneg d]

theorem collective {d θ p t : ℝ} {n l : ℕ} (D : Data d θ p t n l)
    (hd : 0 < d) (ht : 0 ≤ t) (hθ : 0 < θ) (hθ' : θ < 1) :
    p ≤ 2*(1-mass n l)+g d^l*(1+d⁻¹)^n*t^(1-θ) := by
  letI := D.addE
  letI := D.subE
  have h i := abs_le.mp (block_A2 d hd.le _ _ _ (D.rho i) (D.err i))
  have b := tensor_A4 D.T D.X D.Y
    (D.plus fun i => by linarith only [(h i).1])
    (D.minus fun i => sub_nonneg.mpr (h i).2)
  rw [D.lowerExp,D.upperExp] at b
  have e := truncation_A3 univ D.w D.z _ _ D.weights
    (fun i _ => D.hw i) (fun i _ => D.hz i) D.hp
  have c : ∑ j ∈ range (l+1), D.c j*g d^j ≤ g d^l := by
    conv_rhs => rw [← one_mul (g d^l),← D.norm,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_right (g_one hd).le (Nat.le_of_lt_succ (mem_range.mp hi))) (D.hc i)
  have a := sum_A6 d t θ n D.a hd ht hθ hθ' D.ha (by
    intro J hJ
    rw [Real.rpow_mul_natCast hd.le]
    exact (D.ppt J hJ).trans (pow_le_pow_left D.tr0 D.tr _)) (by
    intro J hJ
    rw [Real.rpow_mul_natCast hd.le]
    exact (D.dual J hJ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left D.op0 D.op _) ht))
  have r := b.trans (mul_le_mul c a (sum_nonneg D.ha)
    (pow_nonneg (zero_le_one.trans (g_one hd).le) l))
  linarith only [(abs_le.mp e).1,(abs_le.mp r).2]


open Real

def offset (θ : ℝ) := (1-θ)*log 4 - log (1/2)

theorem log_bound {d θ M p t ε : ℝ} {n l : ℕ}
    (D : Data d θ p t n l) (T : Test M 4 ε p t)
    (hd : 0 < d) (ht : 0 ≤ t) (hθ : 0 < θ) (hθ' : θ < 1)
    (hm : 0 < M) (he : ε ≤ 1/8) (hb : 15/16 ≤ mass n l) :
    (1-θ)*log M ≤ l*log (g d)+n*log (1+d⁻¹)+offset θ := by
  obtain ⟨hi,lo⟩ := test_bound T hm (by norm_num)
  have hg : 0 < g d := zero_lt_one.trans (g_one hd)
  have q := collective D hd ht hθ hθ'
  have b : (1:ℝ)/2 ≤ g d^l*(1+d⁻¹)^n*(4/M)^(1-θ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht hi (sub_nonneg.mpr hθ'.le)) (by positivity))
    linarith only [lo,hb,he,q]
  have r := Real.log_le_log (by norm_num) b
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_rpow (by positivity),
      Real.log_div (by norm_num) hm.ne'] at r
  unfold offset
  linarith only [r]

/-- Arbitrarily long blocks attaining any strictly smaller rate (in nats).
Only constant accuracy 1/8 and L=4 are needed. -/
def Achieves (d θ R : ℝ) : Prop :=
  ∀ s < R, ∀ N : ℕ, ∃ n ≥ N, ∃ M p t ε : ℝ, 0 < M ∧ 0 ≤ t ∧ ε ≤ 1/8 ∧
    n*s ≤ log M ∧ Nonempty (Test M 4 ε p t) ∧ ∀ l, Nonempty (Data d θ p t n l)

def U (d θ : ℝ) := ((1/3)*log (g d)+log (1+d⁻¹))/(1-θ)

theorem rate {d θ R : ℝ} (hd : 0 < d) (hθ : 0 < θ) (hθ' : θ < 1)
    (H : Achieves d θ R) : R ≤ U d θ := by
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := exists_between h
  have hg := Real.log_pos (g_one hd)
  have ht : 0 < 1-θ := by linarith
  unfold U at hs
  have gap := (div_lt_iff ht).mp hs
  let Δ := s*(1-θ)-((1/3)*log (g d)+log (1+d⁻¹))
  have hΔ : 0 < Δ := sub_pos.mpr gap
  let δ := Δ/(2*log (g d))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have eid : δ*(2*log (g d)) = Δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (4/δ^2)
  obtain ⟨K,hK⟩ := exists_nat_gt ((log (g d)+offset θ)/(Δ/2))
  obtain ⟨n,hn,M,p,t,ε,hm,ht',he,hsn,⟨T⟩,Ds⟩ := H s hs' (max N K)
  have hn₁ := (div_lt_iff (by positivity : 0 < δ^2)).mp
    (hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
  have hn₂ := (div_lt_iff (by positivity : 0 < Δ/2)).mp
    (hK.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)))
  let l := ⌈(1/3+δ)*n⌉₊
  have hb := tail n l δ hδ (Nat.le_ceil _) (by linarith only [hn₁])
  have hl : (l:ℝ) < (1/3+δ)*n+1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨D⟩ := Ds l
  have q := log_bound D T hd ht' hθ hθ' hm he hb
  have eq := congrArg (fun x : ℝ => n*x) eid
  dsimp only [Δ] at eq hn₂
  linarith only [eq,hn₂,q,mul_le_mul_of_nonneg_left hsn ht.le,mul_lt_mul_of_pos_right hl hg]


/-- For every fraction below one third, choose theta before k and n. -/
theorem fraction_upper (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ R : ℝ,
      R ≤ U (2^k) θ → f*(k*log 2) < k*log 2 - R := by
  let θ := min (1/4) ((1/3-f)/(2*(1-f)))
  have hf' : 0 < 1-f := by linarith
  have hθ : 0 < θ := lt_min (by norm_num) (by have := sub_pos.mpr hf; positivity)
  have hθ' : θ < 1/3 := (min_le_left _ _).trans_lt (by norm_num)
  have h := (le_div_iff₀ (by positivity : 0 < 2*(1-f))).mp
    (show θ ≤ (1/3-f)/(2*(1-f)) from min_le_right _ _)
  let c := (1-f)*(1-θ)-2/3
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨K,hK⟩ := exists_nat_gt ((log 7/3+log 2)/(c*log 2))
  refine ⟨θ,hθ,hθ',K,?_⟩
  intro k hk R H
  let d : ℝ := 2^k
  have hd : 1 ≤ d := one_le_pow_of_one_le (by norm_num) k
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hg : g d ≤ 7*d^2 := by unfold g; nlinarith
  have b := Real.log_le_log (zero_lt_one.trans (g_one hd')) hg
  have e : log d = k*log 2 := Real.log_pow _ _
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,e] at b
  norm_num at b
  have a : 1+d⁻¹ ≤ 2 := by rw [← one_div]; linarith [(div_le_iff₀ hd').mpr (show 1 ≤ 1*d by simpa using hd)]
  have b' := Real.log_le_log (by positivity) a
  have r : R ≤ U d θ := H
  unfold U at r
  have r' := (le_div_iff₀ (by linarith : 0 < 1-θ)).mp r
  have q := (div_lt_iff (by positivity : 0 < c*log 2)).mp
      (hK.trans_le (Nat.cast_le.mpr hk))
  dsimp [c] at q
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 1-θ)
  linarith only [b,b',r',q]


/- Appendix B. A binary column is encoded by signs. A nonzero frequency
is its nonempty support. Flipping a coordinate cancels the character. -/
abbrev Col (r : ℕ) := Fin r → Bool
abbrev Label (r : ℕ) := Finset (Fin r)
def signBit (b : Bool) : ℝ := if b then -1 else 1
def chi {r : ℕ} (u : Label r) (x : Col r) := ∏ i ∈ u, signBit (x i)

theorem cancel {r : ℕ} {u : Label r} (hu : u.Nonempty) :
    ∑ x : Col r, chi u x = 0 := by
  obtain ⟨i,hi⟩ := hu
  let f : Col r → Col r := fun x j => if j=i then !(x j) else x j
  have hf : Function.Involutive f := by
    intro x; funext j; by_cases h : j=i <;> simp [f,h]
  have he (x : Col r) : chi u (f x) = -chi u x := by
    unfold chi
    rw [← prod_erase_mul _ _ hi,← prod_erase_mul u (fun j => signBit (x j)) hi]
    have eq : (∏ j ∈ u.erase i, signBit (f x j)) = ∏ j ∈ u.erase i, signBit (x j) := by
      apply prod_congr rfl
      intro j hj
      simp [f,(mem_erase.mp hj).1]
    rw [eq]
    have e : signBit (f x i) = -signBit (x i) := by simp [f,signBit]; cases x i <;> simp
    rw [e,mul_neg]
  have h := Equiv.sum_comp (show Col r ≃ Col r from ⟨f,f,hf,hf⟩) (chi u)
  change (∑ x, chi u (f x)) = _ at h
  simp only [he,sum_neg_distrib] at h
  linarith

abbrev Pair (r : ℕ) := Label r × Label r
abbrev Step (r : ℕ) := Col r × Col r
def factor {r : ℕ} (i : Pair r) (x : Step r) :=
  (7+chi i.1 x.1+chi i.2 x.2-chi i.1 x.1*chi i.2 x.2)/8

theorem mean_factor {r : ℕ} (i : Pair r) (hu : i.1.Nonempty) (hv : i.2.Nonempty) :
    ∑ x : Step r, factor i x = ∑ _ : Step r, (7:ℝ)/8 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [factor,← sum_div,sum_sub_distrib,sum_add_distrib,← mul_sum,
    cancel hv,cancel hu,mul_zero,sub_zero,add_zero,sum_const,nsmul_eq_mul]


theorem chi_cases {r : ℕ} (u : Label r) (x : Col r) : chi u x = 1 ∨ chi u x = -1 := by
  unfold chi
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [prod_insert h]
    rcases ih with e|e <;> rw [e] <;> cases x i <;> simp [signBit]

theorem factor_eq {r : ℕ} (i : Pair r) (x : Step r) :
    factor i x = if chi i.1 x.1 = -1 ∧ chi i.2 x.2 = -1 then 1/2 else 1 := by
  unfold factor
  rcases chi_cases i.1 x.1 with a|a <;> rcases chi_cases i.2 x.2 with b|b <;> norm_num [a,b]

def weight {r : ℕ} (i : Pair r) (xs : List (Step r)) := (xs.map (factor i)).prod

theorem choose_code {r : ℕ} (S : Finset (Pair r))
    (h : ∀ i ∈ S, i.1.Nonempty ∧ i.2.Nonempty) (m : ℕ) :
    ∃ xs : List (Step r), xs.length = m ∧
      ∑ i ∈ S, weight i xs ≤ S.card * ((7:ℝ)/8)^m := by
  induction m with
  | zero => exact ⟨[],rfl,by simp [weight]⟩
  | succ m ih =>
    obtain ⟨xs,len,b⟩ := ih
    have a : (∑ x : Step r, ∑ i ∈ S, weight i (x::xs)) =
        ∑ _ : Step r, (7:ℝ)/8 * ∑ i ∈ S, weight i xs := by
      simp only [mul_sum]
      rw [sum_comm,sum_comm (s := univ)]
      apply sum_congr rfl
      intro i hi
      simp only [weight,List.map_cons,List.prod_cons,← sum_mul,
        mean_factor i (h i hi).1 (h i hi).2]
    obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty a.le
    refine ⟨x::xs,by simp [len],hx.trans ?_⟩
    rw [pow_succ,← mul_assoc,mul_comm _ ((7:ℝ)/8)]
    exact mul_le_mul_of_nonneg_left b (by norm_num)

theorem decay (k m : ℕ) (θ : ℝ) (ht : 0 < θ) (hm : 32*(k:ℝ)/θ ≤ m) :
    ((2:ℝ)^k)^5 * ((7:ℝ)/8)^m ≤ ((2:ℝ)^k) ^ ((5:ℝ)-6/θ) := by
  have a : ((7:ℝ)/8)^32 ≤ (2:ℝ)^(-(6:ℝ)) := by
    rw [Real.rpow_neg (by norm_num),show (6:ℝ) = ↑(6:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have e := Real.rpow_le_rpow (by norm_num) a (show 0 ≤ (k:ℝ)/θ by positivity)
  rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul (by norm_num)] at e
  have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (7:ℝ)/8)
    (by norm_num) hm
  rw [Real.rpow_natCast, mul_div_assoc] at h
  rw [show ((5:ℝ)-6/θ) = 5+(-6/θ) by ring, Real.rpow_add (by positivity),
    show (5:ℝ) = ↑(5:ℕ) by norm_num, Real.rpow_natCast,
    ← Real.rpow_natCast_mul (by norm_num),show (k:ℝ)*(-6/θ) = -6*(k/θ) by ring]
  exact mul_le_mul_of_nonneg_left (h.trans e) (by positivity)


theorem fixed_maps (k : ℕ) (θ : ℝ) (ht : 0 < θ)
    (S : Finset (Pair (2*k))) (h : ∀ i ∈ S, i.1.Nonempty ∧ i.2.Nonempty) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      (2:ℝ)^k * (∑ i ∈ S, weight i xs) ≤ ((2:ℝ)^k)^((5:ℝ)-6/θ) ∧
      (2:ℝ)^k * S.card ≤ ((2:ℝ)^k)^5 := by
  let m := ⌈32*(k:ℝ)/θ⌉₊
  obtain ⟨xs,len,b⟩ := choose_code S h m
  have c := card_le_univ S
  simp only [Pair,Label,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin] at c
  have c' : (S.card:ℝ) ≤ 2^(2*k)*2^(2*k) := by exact_mod_cast c
  have op : (2:ℝ)^k * S.card ≤ ((2:ℝ)^k)^5 := by
    refine le_trans (mul_le_mul_of_nonneg_left c' (by positivity : 0 ≤ (2:ℝ)^k)) ?_
    rw [← pow_add,← pow_add,← pow_mul,show k+(2*k+2*k)=k*5 by omega]
  refine ⟨xs,len,?_,op⟩
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right op (by positivity)).trans (decay k m θ ht (Nat.le_ceil _))

/- Exact sparse matrices on six bits. At fixed z = a XOR b, the entry
from (a,b) to (a XOR t,b XOR t) depends only on z,t. Partial transpose
changes z to z XOR t. Multiplication is convolution of shifts at fixed z. -/
abbrev Bits := Bool × Bool × Bool
abbrev Kernel := Bits → Bits → ℕ
def bx (x y : Bits) : Bits := (xor x.1 y.1,xor x.2.1 y.2.1,xor x.2.2 y.2.2)
def L₀ (z : Bits) : Bits := (false,z.1,z.2.1)
def L₁ (z : Bits) : Bits := (z.2.2,false,false)
def J (z : Bits) := bx (L₀ z) (L₁ z)
def perm (L : Bits → Bits) : Kernel := fun z t => if t=L z then 1 else 0
def pt (A : Kernel) : Kernel := fun z t => A (bx z t) t
def eye : Kernel := perm (fun _ => (false,false,false))
def evenZ (z : Bits) := !(xor (xor z.1 z.2.1) z.2.2)
def modulus : Kernel := fun z t => if evenZ z && (t.1 == t.2.1) && (t.1 == t.2.2) then 1 else 0
def sumBits (f : Bits → ℕ) :=
  f (false,false,false)+f (false,false,true)+f (false,true,false)+f (false,true,true)+
  f (true,false,false)+f (true,false,true)+f (true,true,false)+f (true,true,true)
def conv (A B : Kernel) : Kernel := fun z t => sumBits fun u => A z u * B z (bx t u)

theorem gadget (z t : Bits) :
    conv (perm L₀) (perm L₁) z t = perm J z t ∧
    conv (perm L₁) (perm L₀) z t = perm J z t ∧
    conv (pt (perm L₀)) (pt (perm L₀)) z t = eye z t ∧
    conv (pt (perm L₁)) (pt (perm L₁)) z t = eye z t ∧
    conv (pt (perm J)) (pt (perm J)) z t = 2*modulus z t ∧
    conv modulus modulus z t = 2*modulus z t ∧
    conv (pt modulus) (pt modulus) z t = eye z t := by
  rcases z with ⟨a,b,c⟩
  rcases t with ⟨i,j,k⟩
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> cases k <;> decide

theorem gadget_trace : 8*sumBits (fun z => modulus z (false,false,false)) = 32 := by decide


theorem bx_comm (a b : Bits) : bx a b = bx b a := by simp [bx,Bool.xor_comm]
theorem bx_inv (a b : Bits) : bx a (bx a b) = b := by
  simp [bx,← Bool.xor_assoc]
theorem bx_swap (a b c : Bits) : bx (bx a b) (bx a c) = bx b c := by
  have e (i j k : Bool) : xor (xor i j) (xor i k) = xor j k := by
    cases i <;> cases j <;> cases k <;> decide
  simp [bx,e]

def entry (A : Kernel) (a b c d : Bits) :=
  if bx a b = bx c d then A (bx a b) (bx a c) else 0

theorem actual_pt (A : Kernel) (a b c d : Bits) :
    entry (pt A) a b c d = entry A a d c b := by
  have e : bx a b = bx c d ↔ bx a d = bx c b := by
    constructor
    · intro h
      rw [← bx_swap c a d,← h,bx_comm c a,bx_swap,bx_comm c b]
    · intro h
      rw [← bx_swap c a b,← h,bx_comm c a,bx_swap,bx_comm c d]
  unfold entry pt
  simp only [← e]
  split
  · rename_i h
    rw [h,bx_comm a c,bx_comm (bx c d),bx_swap]
  · rfl

theorem sum_shift (f : Bits → ℕ) (a : Bits) :
    (∑ e, f e) = sumBits (fun u => f (bx a u)) := by
  let p : Bits ≃ Bits := ⟨bx a,bx a,bx_inv a,bx_inv a⟩
  rw [← Equiv.sum_comp p f]
  change (∑ u : Bool × Bool × Bool, f (bx a u)) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sumBits]
  ac_rfl

theorem actual_mul (A B : Kernel) (a b c d : Bits) :
    (∑ e, ∑ f, entry A a b e f * entry B e f c d) = entry (conv A B) a b c d := by
  have step (e : Bits) : (∑ f, entry A a b e f * entry B e f c d) =
      if bx a b = bx c d then A (bx a b) (bx a e) * B (bx a b) (bx e c) else 0 := by
    rw [sum_eq_single (bx e (bx a b))]
    · simp only [entry,bx_inv,if_true,mul_ite,mul_zero]
    · intro f _ h
      have ne : bx a b ≠ bx e f := by intro q; apply h; rw [q,bx_inv]
      simp [entry,ne]
    · simp
  simp only [step]
  unfold entry
  split
  · rename_i h
    simp only [h,if_true]
    rw [sum_shift _ a]
    have e (u : Bits) : bx (bx a u) c = bx (bx a c) u := by
      rw [← bx_swap a (bx a u) c,bx_inv,bx_comm u]
    simp only [conv,bx_inv,e]
  · rename_i h
    simp [h]


theorem symmetric_entry (A : Kernel) (a b c d : Bits) :
    entry A a b c d = entry A c d a b := by
  by_cases h : bx a b = bx c d
  · simp [entry,h,bx_comm c a]
  · simp [entry,h,Ne.symm h]

theorem eye_entry (a b c d : Bits) :
    entry eye a b c d = if a=c ∧ b=d then 1 else 0 := by
  have e (x : Bits) : bx x x = (false,false,false) := by simp [bx]
  have eq : bx a c = (false,false,false) ↔ a=c := by
    rw [← e a]
    exact ⟨fun h => (show Function.Injective (bx a) from
      Function.LeftInverse.injective (bx_inv a)) h.symm,fun h => by rw [h]⟩
  by_cases h : a=c
  · subst c
    have inj : Function.Injective (bx a) := Function.LeftInverse.injective (bx_inv a)
    simp [entry,eye,perm,e,inj.eq_iff]
  · simp [entry,eye,perm,eq,h]

theorem actual_trace : (∑ a, ∑ b, entry modulus a b a b) = 32 := by
  have step (a : Bits) : (∑ b, entry modulus a b a b) =
      sumBits (fun z => modulus z (false,false,false)) := by
    rw [sum_shift _ a]
    have h : bx a a = (false,false,false) := by simp [bx]
    simp only [entry,bx_inv,if_true,h]
  simp only [step,sum_const,card_univ,nsmul_eq_mul]
  have e : Fintype.card Bits = 8 := by simp [Bits,Fintype.card_prod]
  rw [e]
  exact gadget_trace


/-- Eq. (12) on a joint eigenspace of a row and column projector. -/
theorem cancellation (q x y : ℝ) (hq : 0 < q) :
    x+y-q*x*y = 1/q-q*(x-1/q)*(y-1/q) := by
  field_simp
  ring

/-- Restrict the unrotated operators to the same two vectors. In these
coordinates (x,sqrt(2)y), U gives 2/3 times evaluation at 1, V gives
1/3 times evaluation at -2. -/
def Bform (d : ℝ) (p τ : Form) : Form :=
  ⟨2*d*p.xx-τ.xx,2*d*p.xy-τ.xy,2*d*p.yy-τ.yy⟩

theorem decomposition_A1 (d : ℝ) (p τ : Form) :
    (2*d*p.eval 1 - τ.eval (-2))/3 = signedBlock d p (Bform d p τ) := by
  simp only [signedBlock,Bform,Form.eval]
  ring

theorem majorant (ω F p b : ℝ) (hp : |p| ≤ ω) (he : |ω-b| ≤ F) :
    |p| ≤ ω+F ∧ |b| ≤ ω+F := by
  have h := abs_le.mp he
  have h₀ := abs_nonneg p
  constructor
  · linarith
  · apply abs_le.mpr; constructor <;> linarith

theorem one_copy (d : ℝ) (hd : 0 ≤ d) (p τ ω F H : Form)
    (h : ∀ t, H.eval t = ω.eval t+F.eval t)
    (hy : H.yy = ω.yy+F.yy) (hp : dominates ω p)
    (he : ∀ t, |ω.eval t-(Bform d p τ).eval t| ≤ F.eval t)
    (hey : |ω.yy-(Bform d p τ).yy| ≤ F.yy) :
    |(2*d*p.eval 1 - τ.eval (-2))/3| ≤ upper d H := by
  rw [decomposition_A1]
  have q t := majorant _ _ _ _ (hp.1 t) (he t)
  have y := majorant _ _ _ _ hp.2 hey
  apply block_A2 d hd
  · exact ⟨fun t => by rw [h]; exact (q t).1,by rw [hy]; exact y.1⟩
  · exact ⟨fun t => by rw [h]; exact (q t).2,by rw [hy]; exact y.2⟩


theorem fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ R : ℝ,
      Achieves (2^k) θ R → f*(k*log 2) < k*log 2 - R := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper f hf
  exact ⟨θ,h,h',K,fun k hk R hR => H k hk R (rate (by positivity) h (by linarith) hR)⟩

/-- Each element of W represents a single candidate input with Alice's
qubit. The four rates are in bits or ebits per input copy. The hypothesis
is the numerical content of Theorem 1, with U converted from nats. -/
theorem pc266 {W : Type} (Dpre Kpre Dpost Kpost : W → ℝ)
    (liu : ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ k : ℕ, 0 < k →
      ∃ w, Dpre w = k ∧ Kpre w = k ∧ Dpost w ≤ Kpost w ∧
        Kpost w ≤ U (2^k) θ / log 2) :
    ∀ C : ℝ, ∃ w, C < Dpre w - Dpost w ∧ C < Kpre w - Kpost w := by
  intro C
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper (1/4) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*C)
  let k := K+m+1
  obtain ⟨w,a,b,c,e⟩ := liu θ h h' k (by dsimp [k]; omega)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have q := H k (by dsimp [k]; omega) _ ((le_div_iff₀ hl).mp e)
  have hk : (m:ℝ) ≤ k := Nat.cast_le.mpr (by dsimp [k]; omega)
  have u : C < (k:ℝ) - Kpost w := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [q,mul_lt_mul_of_pos_right (hm.trans_le hk) hl]
  exact ⟨w,by rw [a]; linarith,by rw [b]; exact u⟩

/- The Bell and register factors of the modulus are proportional to
identities. Work on the remaining m six-qubit sites, in units of N F. -/
abbrev Site := Bits × Bits
def sitePT (A : Site → Site → ℝ) (x y : Site) := A (x.1,y.2) (y.1,x.2)
def Cmat (x y : Site) : ℝ := entry modulus x.1 x.2 y.1 y.2
def Idmat (x y : Site) : ℝ := if x=y then 1 else 0

theorem row_C (x : Site) : ∑ y, sitePT Cmat x y = 1 := by
  rcases x with ⟨a,b⟩
  have aux (z : Bits) : sumBits (pt modulus z) = 1 := by
    rcases z with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> decide
  have h : ∑ c, ∑ d, entry (pt modulus) a b c d = 1 := by
    have step (c : Bits) : (∑ d, entry (pt modulus) a b c d) =
        pt modulus (bx a b) (bx a c) := by
      rw [sum_eq_single (bx c (bx a b))]
      · simp only [entry,bx_inv,if_true]
      · intro f _ h
        have ne : bx a b ≠ bx c f := by intro q; apply h; rw [q,bx_inv]
        simp [entry,ne]
      · simp
    simp only [step]
    rw [sum_shift _ a]
    simp only [bx_inv,aux]
  rw [Fintype.sum_prod_type]
  simp only [sitePT,Cmat]
  have e (c d : Bits) := actual_pt modulus a b c d
  simp only [← e]
  exact_mod_cast h

def localAbs {r : ℕ} (i : Pair r) (s : Step r) :=
  if chi i.1 s.1 = -1 ∧ chi i.2 s.2 = -1 then Cmat else Idmat

theorem local_trace {r : ℕ} (i : Pair r) (s : Step r) :
    ∑ x, localAbs i s x x = 64 * factor i s := by
  rw [factor_eq]
  unfold localAbs
  split
  · rw [Fintype.sum_prod_type]
    simp only [Cmat, ← Nat.cast_sum, actual_trace]
    norm_num
  · simp [Idmat,Site,Bits,Fintype.card_prod]

theorem local_row {r : ℕ} (i : Pair r) (s : Step r) (x : Site) :
    ∑ y, sitePT (localAbs i s) x y = 1 := by
  unfold localAbs
  split
  · exact row_C x
  · have eq (y : Site) : sitePT Idmat x y = Idmat x y := by
      simp [sitePT,Idmat,Prod.ext_iff,eq_comm]
    simp [eq,Idmat]

abbrev Space {r : ℕ} (xs : List (Step r)) := Fin xs.length → Site
def tens {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :=
  ∏ j, localAbs i (xs.get j) (x j) (y j)
def gamma {r : ℕ} {xs : List (Step r)} (A : Space xs → Space xs → ℝ) (x y : Space xs) :=
  A (fun j => ((x j).1,(y j).2)) (fun j => ((y j).1,(x j).2))

theorem tensor_trace {r : ℕ} (xs : List (Step r)) (i : Pair r) :
    (∑ x, tens xs i x x) = (64:ℝ)^xs.length * weight i xs := by
  unfold tens
  rw [← Fintype.prod_sum (fun j (x : Site) => localAbs i (xs.get j) x x)]
  simp only [local_trace,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have h : (List.ofFn fun j => factor i (xs.get j)) = xs.map (factor i) := by
    change List.ofFn (factor i ∘ xs.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [← List.prod_ofFn,h]
  rfl

theorem tensor_row {r : ℕ} (xs : List (Step r)) (i : Pair r) (x : Space xs) :
    ∑ y, gamma (xs := xs) (tens xs i) x y = 1 := by
  change (∑ y : Space xs, ∏ j, sitePT (localAbs i (xs.get j)) (x j) (y j)) = _
  rw [← Fintype.prod_sum (fun j (y : Site) => sitePT (localAbs i (xs.get j)) (x j) y)]
  simp only [local_row,prod_const_one]

def scaledF {r : ℕ} (d : ℝ) (S : Finset (Pair r)) (xs : List (Step r))
    (x y : Space xs) := d * ∑ i ∈ S, tens xs i x y

theorem trace_F {r : ℕ} (d : ℝ) (S : Finset (Pair r)) (xs : List (Step r)) :
    (∑ x, scaledF d S xs x x) / 64^xs.length = d * ∑ i ∈ S, weight i xs := by
  simp only [scaledF,← mul_sum]
  rw [sum_comm]
  simp only [tensor_trace,← mul_sum]
  field_simp
  ring

theorem row_F {r : ℕ} (d : ℝ) (S : Finset (Pair r)) (xs : List (Step r)) (x : Space xs) :
    (∑ y, gamma (xs := xs) (scaledF d S xs) x y) = d*S.card := by
  change (∑ y, d * ∑ i ∈ S, gamma (xs := xs) (tens xs i) x y) = _
  rw [← mul_sum,sum_comm]
  simp [tensor_row]

theorem positive_F_entries {r : ℕ} (d : ℝ) (hd : 0 ≤ d) (S : Finset (Pair r))
    (xs : List (Step r)) (x y : Space xs) : 0 ≤ scaledF d S xs x y := by
  apply mul_nonneg hd
  apply sum_nonneg
  intro i _
  apply prod_nonneg
  intro j _
  unfold localAbs
  split
  · unfold Cmat; positivity
  · unfold Idmat; split <;> norm_num

theorem sym_F {r : ℕ} (d : ℝ) (S : Finset (Pair r)) (xs : List (Step r))
    (x y : Space xs) : scaledF d S xs x y = scaledF d S xs y x := by
  unfold scaledF
  congr 1
  apply sum_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  unfold localAbs
  split
  · unfold Cmat; rw [symmetric_entry]
  · simp [Idmat,eq_comm]

/-- Absolute quadratic form bound. Applied to real and imaginary parts
it also bounds the Hermitian form of the same real symmetric matrix. -/
theorem row_bound {I : Type} [Fintype I] (A : I → I → ℝ) (v : I → ℝ) (c : ℝ)
    (hn : ∀ x y, 0 ≤ A x y) (hs : ∀ x y, A x y = A y x)
    (hr : ∀ x, ∑ y, A x y = c) :
    |∑ x, ∑ y, A x y*v x*v y| ≤ c * ∑ x, (v x)^2 := by
  have h : (∑ x, ∑ y, A x y*(v x)^2) = c * ∑ x, (v x)^2 := by
    simp only [← sum_mul,hr,← mul_sum]
  have h' : (∑ x, ∑ y, A x y*(v y)^2) = c * ∑ x, (v x)^2 := by
    rw [sum_comm]
    conv_lhs => arg 2; ext y; arg 2; ext x; rw [hs x y]
    exact h
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, ∑ y, (A x y*(v x)^2 + A x y*(v y)^2)/2 := by
      apply sum_le_sum
      intro x _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro y _
      rw [abs_le]
      constructor
      · linarith only [mul_nonneg (hn x y) (sq_nonneg (v x + v y))]
      · linarith only [mul_nonneg (hn x y) (sq_nonneg (v x - v y))]
    _ = _ := by simp only [← sum_div,sum_add_distrib,h,h']; ring

theorem code_F (k : ℕ) (θ : ℝ) (ht : 0 < θ)
    (S : Finset (Pair (2*k))) (h : ∀ i ∈ S, i.1.Nonempty ∧ i.2.Nonempty) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      (∑ x, scaledF (2^k) S xs x x) / 64^xs.length ≤ ((2:ℝ)^k)^((5:ℝ)-6/θ) ∧
      ∀ v : Space xs → ℝ,
        |∑ x, ∑ y, gamma (xs := xs) (scaledF (2^k) S xs) x y*v x*v y| ≤
           ((2:ℝ)^k)^5 * ∑ x, (v x)^2 := by
  obtain ⟨xs,len,tr,op⟩ := fixed_maps k θ ht S h
  refine ⟨xs,len,by rw [trace_F]; exact tr,?_⟩
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right op (sum_nonneg fun x _ => sq_nonneg (v x)))
  apply row_bound _ _ _ _ _ (row_F _ S xs)
  · intro x y
    exact positive_F_entries _ (by positivity) _ xs _ _
  · intro x y
    exact sym_F _ _ xs _ _

/-- Gram certificate with no eigensystem or matrix square root. -/
def rootSite {r : ℕ} (i : Pair r) (s : Step r) (x y : Site) : ℝ :=
  if chi i.1 s.1 = -1 ∧ chi i.2 s.2 = -1 then
    (entry (pt (perm J)) x.1 x.2 y.1 y.2 : ℝ) / Real.sqrt 2 else Idmat x y

theorem gram_site {r : ℕ} (i : Pair r) (s : Step r) (x y : Site) :
    ∑ z, rootSite i s z x * rootSite i s z y = localAbs i s x y := by
  unfold rootSite localAbs
  by_cases h : chi i.1 s.1 = -1 ∧ chi i.2 s.2 = -1
  · simp only [h,and_self,if_true]
    let A := pt (perm J)
    have e : (∑ z : Site, entry A z.1 z.2 x.1 x.2 * entry A z.1 z.2 y.1 y.2) =
        2 * entry modulus x.1 x.2 y.1 y.2 := by
      rw [Fintype.sum_prod_type]
      simp only [symmetric_entry A _ _ x.1 x.2]
      rw [actual_mul]
      unfold entry
      split
      · exact (gadget _ _).2.2.2.2.1
      · simp
    simp only [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
      ← sum_div,← Nat.cast_mul,← Nat.cast_sum]
    rw [e]
    simp [Cmat]
  · simp [h,Idmat,eq_comm]

def rootTensor {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :=
  ∏ j, rootSite i (xs.get j) (x j) (y j)

theorem gram_tensor {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :
    (∑ z, rootTensor xs i z x * rootTensor xs i z y) = tens xs i x y := by
  simp only [rootTensor,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (z : Site) =>
    rootSite i (xs.get j) z (x j) * rootSite i (xs.get j) z (y j))]
  simp only [gram_site,tens]

theorem psd_F {r : ℕ} (d : ℝ) (hd : 0 ≤ d) (S : Finset (Pair r)) (xs : List (Step r))
    (v : Space xs → ℝ) : 0 ≤ ∑ x, ∑ y, scaledF d S xs x y * v x * v y := by
  have g (i : Pair r) : 0 ≤ ∑ x, ∑ y, tens xs i x y * v x * v y := by
    simp only [← gram_tensor,sum_mul]
    conv_rhs =>
      arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply sum_nonneg
    intro z _
    have e (x y : Space xs) : rootTensor xs i z x * rootTensor xs i z y * v x * v y =
        (rootTensor xs i z x*v x)*(rootTensor xs i z y*v y) := by ring
    simp only [e,← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  simp only [scaledF,mul_assoc,← mul_sum,sum_mul]
  apply mul_nonneg hd
  conv_rhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun i _ => by simpa only [mul_assoc] using g i

/-- Same selected code for both bounds, positivity and arbitrary
complex vectors represented by their real and imaginary parts. -/
def qform {I : Type} [Fintype I] (A : I → I → ℝ) (v : I → ℝ) :=
  ∑ x, ∑ y, A x y * v x * v y

theorem imag_zero {I : Type} [Fintype I] (A : I → I → ℝ) (u v : I → ℝ)
    (hs : ∀ x y, A x y = A y x) :
    (∑ x, ∑ y, A x y * (u x*v y - v x*u y)) = 0 := by
  have h : (∑ x, ∑ y, A x y * (u x*v y - v x*u y)) =
      -(∑ x, ∑ y, A x y * (u x*v y - v x*u y)) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [hs y x]
    ring
  linarith

theorem certificate_F (k : ℕ) (θ : ℝ) (ht : 0 < θ)
    (S : Finset (Pair (2*k))) (h : ∀ i ∈ S, i.1.Nonempty ∧ i.2.Nonempty) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      (∑ x, scaledF (2^k) S xs x x) / 64^xs.length ≤ ((2:ℝ)^k)^((5:ℝ)-6/θ) ∧
      ∀ u v : Space xs → ℝ,
        let G := scaledF (2^k) S xs
        let A := gamma (xs := xs) G
        0 ≤ qform G u + qform G v ∧
        (∑ x, ∑ y, G x y * (u x*v y - v x*u y)) = 0 ∧
        (∑ x, ∑ y, A x y * (u x*v y - v x*u y)) = 0 ∧
        |qform A u + qform A v| ≤ ((2:ℝ)^k)^5 * ∑ x, ((u x)^2+(v x)^2) := by
  obtain ⟨xs,len,tr,op⟩ := code_F k θ ht S h
  refine ⟨xs,len,tr,?_⟩
  intro u v G A
  refine ⟨add_nonneg (psd_F _ (by positivity) S xs u) (psd_F _ (by positivity) S xs v),
    imag_zero G u v (sym_F _ S xs),imag_zero A u v (fun x y => sym_F _ S xs _ _),?_⟩
  rw [sum_add_distrib,mul_add]
  exact (abs_add _ _).trans (add_le_add (op u) (op v))

/- Cross-Gram factorization of the signed parity matrices. -/
def kmat (A : Kernel) (x y : Site) : ℝ := entry A x.1 x.2 y.1 y.2

theorem kmul (A B : Kernel) (x y : Site) :
    (∑ z, kmat A z x * kmat B z y) = kmat (conv A B) x y := by
  rw [Fintype.sum_prod_type]
  unfold kmat
  simp only [symmetric_entry A _ _ x.1 x.2,← Nat.cast_mul,← Nat.cast_sum]
  rw [actual_mul]

theorem mixed_gadget (z t : Bits) :
    conv (pt (perm J)) modulus z t = 2*pt (perm J) z t ∧
    conv eye eye z t = eye z t := by
  rcases z with ⟨a,b,c⟩
  rcases t with ⟨i,j,k⟩
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> cases k <;> decide

theorem k_eye (x y : Site) : kmat eye x y = Idmat x y := by
  simp [kmat,eye_entry,Idmat,Prod.ext_iff]

theorem k_double (A B : Kernel) (h : ∀ z t, A z t = 2 * B z t) (x y : Site) :
    kmat A x y = 2 * kmat B x y := by
  unfold kmat entry
  split <;> simp [h]

theorem normalized_gram (A B D : Kernel)
    (h : ∀ z t, conv A B z t = 2*D z t) (x y : Site) :
    (∑ z, (kmat A z x / √2)*(kmat B z y / √2)) = kmat D x y := by
  simp only [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← sum_div,kmul,k_double _ _ h]
  ring

def singleK (a b : ℝ) :=
  if a = -1 then pt (perm L₀) else if b = -1 then pt (perm L₁) else eye

theorem single_square (a b : ℝ) :
    conv (singleK a b) (singleK a b) = eye := by
  unfold singleK
  split
  · funext z t; exact (gadget z t).2.2.1
  · split
    · funext z t; exact (gadget z t).2.2.2.1
    · funext z t; exact (mixed_gadget z t).2

def overlap {r : ℕ} (i : Pair r) (s : Step r) :=
  chi i.1 s.1 = -1 ∧ chi i.2 s.2 = -1
instance {r : ℕ} (i : Pair r) (s : Step r) : Decidable (overlap i s) := by
  unfold overlap; infer_instance

def rightSite {r : ℕ} (i : Pair r) (s : Step r) (x y : Site) :=
  if overlap i s then kmat modulus x y / √2
  else kmat (singleK (chi i.1 s.1) (chi i.2 s.2)) x y

def signedSite {r : ℕ} (i : Pair r) (s : Step r) (x y : Site) :=
  if overlap i s then kmat (pt (perm J)) x y
  else kmat (singleK (chi i.1 s.1) (chi i.2 s.2)) x y

theorem gram_right {r : ℕ} (i : Pair r) (s : Step r) (x y : Site) :
    (∑ z, rightSite i s z x * rightSite i s z y) = localAbs i s x y := by
  unfold rightSite overlap localAbs
  by_cases h : chi i.1 s.1 = -1 ∧ chi i.2 s.2 = -1
  · simp only [if_pos h]
    exact normalized_gram _ _ modulus (fun z t => (gadget z t).2.2.2.2.2.1) x y
  · simp only [if_neg h,kmul,single_square,k_eye]

theorem gram_cross {r : ℕ} (i : Pair r) (s : Step r) (x y : Site) :
    (∑ z, rootSite i s z x * rightSite i s z y) = signedSite i s x y := by
  unfold rootSite rightSite signedSite overlap
  by_cases h : chi i.1 s.1 = -1 ∧ chi i.2 s.2 = -1
  · simp only [if_pos h]
    exact normalized_gram (pt (perm J)) modulus _ (fun z t => (mixed_gadget z t).1) x y
  · simp [h,Idmat]


def rightTensor {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :=
  ∏ j, rightSite i (xs.get j) (x j) (y j)

def signedTensor {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :=
  ∏ j, signedSite i (xs.get j) (x j) (y j)

theorem gram_right_tensor {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :
    (∑ z, rightTensor xs i z x * rightTensor xs i z y) = tens xs i x y := by
  simp only [rightTensor,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (z : Site) =>
    rightSite i (xs.get j) z (x j) * rightSite i (xs.get j) z (y j))]
  simp only [gram_right,tens]

theorem gram_cross_tensor {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :
    (∑ z, rootTensor xs i z x * rightTensor xs i z y) = signedTensor xs i x y := by
  simp only [rootTensor,rightTensor,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (z : Site) =>
    rootSite i (xs.get j) z (x j) * rightSite i (xs.get j) z (y j))]
  simp only [gram_cross,signedTensor]

def bil {I : Type} [Fintype I] (A : I → I → ℝ) (u v : I → ℝ) :=
  ∑ x, ∑ y, A x y * u x * v y

theorem bil_gram {I : Type} [Fintype I] (A L R : I → I → ℝ) (u v : I → ℝ)
    (e : ∀ x y, (∑ z, L z x * R z y) = A x y) :
    bil A u v = ∑ z, (∑ x, L z x*u x)*(∑ y, R z y*v y) := by
  unfold bil
  simp only [← e,sum_mul]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem signed_bound {r : ℕ} (xs : List (Step r)) (i : Pair r) (u v : Space xs → ℝ) :
    |bil (signedTensor xs i) u v| ≤ (qform (tens xs i) u + qform (tens xs i) v)/2 := by
  change _ ≤ (bil _ u u + bil _ v v)/2
  rw [bil_gram _ _ _ u v (gram_cross_tensor xs i),
    bil_gram _ _ _ u u (gram_tensor xs i),bil_gram _ _ _ v v (gram_right_tensor xs i),
    ← sum_add_distrib,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  have h (a b : ℝ) : |a*b| ≤ (a*a+b*b)/2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b)]
  exact h _ _


/- Bell label h is represented by a signed permutation U_h. The
partial transpose of d times its Bell projector is a signed swap. -/
def bellSwap {A : Type} (p : A ≃ A) : (A × A) ≃ (A × A) where
  toFun x := (p.symm x.2,p x.1)
  invFun x := (p.symm x.2,p x.1)
  left_inv x := by simp
  right_inv x := by simp

def bellAmp {A : Type} [DecidableEq A] (p : A ≃ A) (η : A → ℝ) (a b : A) :=
  if p a = b then η a else 0

theorem bell_pt {A : Type} [DecidableEq A] (p : A ≃ A) (η : A → ℝ) (x y : A × A) :
    bellAmp p η x.1 y.2 * bellAmp p η y.1 x.2 =
      if bellSwap p x = y then η x.1 * η (p.symm x.2) else 0 := by
  by_cases h : bellSwap p x = y
  · subst y; simp [bellAmp,bellSwap]
  · rw [if_neg h]
    unfold bellAmp
    split
    · rename_i h₁
      split
      · rename_i h₂
        exact False.elim (h (Prod.ext ((p.symm_apply_eq).mpr h₂.symm) h₁))
      · ring
    · ring

theorem bell_row {A : Type} [Fintype A] [DecidableEq A] (p : A ≃ A) (η : A → ℝ)
    (x : A × A) (v : A × A → ℝ) :
    (∑ y : A × A, bellAmp p η x.1 y.2 * bellAmp p η y.1 x.2 * v y) =
      η x.1 * η (p.symm x.2) * v (bellSwap p x) := by
  simp [bell_pt,ite_mul]

def bellTerm {A : Type} [Fintype A] [DecidableEq A] {r : ℕ} (xs : List (Step r))
    (i : Pair r) (p : A ≃ A) (η : A → ℝ) (u : A × A → Space xs → ℝ) :=
  ∑ x : A × A, ∑ y : A × A, bellAmp p η x.1 y.2 * bellAmp p η y.1 x.2 *
    bil (signedTensor xs i) (u x) (u y)

theorem bell_bound {A : Type} [Fintype A] [DecidableEq A] {r : ℕ} (xs : List (Step r))
    (i : Pair r) (p : A ≃ A) (η : A → ℝ) (he : ∀ a, |η a| = 1)
    (u : A × A → Space xs → ℝ) :
    |bellTerm xs i p η u| ≤ ∑ x, qform (tens xs i) (u x) := by
  let f := fun x => qform (tens xs i) (u x)
  unfold bellTerm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, (f x + f (bellSwap p x))/2 := by
      apply sum_le_sum
      intro x _
      rw [bell_row p η x (fun y => bil (signedTensor xs i) (u x) (u y))]
      rw [abs_mul,abs_mul,he,he,one_mul,one_mul]
      exact signed_bound xs i _ _
    _ = ∑ x, f x := by
      rw [← sum_div,sum_add_distrib,Equiv.sum_comp (bellSwap p) f]
      ring


def phase {r : ℕ} (a b h : Col r) (i : Pair r) :=
  chi i.1 a * chi i.1 h * (chi i.2 b * chi i.2 h)

theorem phase_abs {r : ℕ} (a b h : Col r) (i : Pair r) : |phase a b h i| = 1 := by
  have e (u : Label r) (x : Col r) : |chi u x| = 1 := by
    rcases chi_cases u x with h|h <;> simp [h]
  simp [phase,abs_mul,e]

def totalG {A : Type} [Fintype A] {r : ℕ} (d : ℝ) (S : Finset (Pair r))
    (xs : List (Step r)) (u : A × A → Space xs → ℝ) :=
  ∑ x, qform (scaledF d S xs) (u x)

theorem totalG_eq {A : Type} [Fintype A] {r : ℕ} (d : ℝ) (S : Finset (Pair r))
    (xs : List (Step r)) (u : A × A → Space xs → ℝ) :
    totalG d S xs u = d * ∑ i ∈ S, ∑ x, qform (tens xs i) (u x) := by
  unfold totalG
  rw [sum_comm (s := S),mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [qform,scaledF,mul_assoc,← mul_sum,sum_mul]
  congr 1
  conv_lhs =>
    arg 2; ext y; rw [sum_comm]
  rw [sum_comm]

/-- N times the error on fixed classical registers a,b. -/
def errorBlock {A : Type} [Fintype A] [DecidableEq A] {r : ℕ} (d : ℝ)
    (S : Finset (Pair r)) (xs : List (Step r)) (a b : Col r)
    (p : Col r → A ≃ A) (η : Col r → A → ℝ) (u : A × A → Space xs → ℝ) :=
  (∑ h : Col r, ∑ i ∈ S, phase a b h i * bellTerm xs i (p h) (η h) u) / d

theorem block_domination {A : Type} [Fintype A] [DecidableEq A] {r : ℕ} (d : ℝ)
    (hd : 0 < d) (hq : (Fintype.card (Col r) : ℝ) = d^2)
    (S : Finset (Pair r)) (xs : List (Step r)) (a b : Col r)
    (p : Col r → A ≃ A) (η : Col r → A → ℝ) (he : ∀ h x, |η h x| = 1)
    (u : A × A → Space xs → ℝ) :
    |errorBlock d S xs a b p η u| ≤ totalG d S xs u := by
  rw [errorBlock,abs_div,abs_of_pos hd,div_le_iff₀ hd,totalG_eq]
  let f := ∑ i ∈ S, ∑ x, qform (tens xs i) (u x)
  calc
    _ ≤ ∑ _ : Col r, f := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro h _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro i _
      rw [abs_mul,phase_abs,one_mul]
      exact bell_bound xs i (p h) (η h) (he h) u
    _ = d * f * d := by rw [sum_const,card_univ,nsmul_eq_mul,hq]; ring


def axis (L : Bits → Bits) (t : ℝ) (x y : Site) :=
  if t = -1 then kmat (perm L) x y else Idmat x y

theorem pt_axis_product {r : ℕ} (i : Pair r) (s : Step r) (x y : Site) :
    sitePT (fun a b => ∑ z, axis L₀ (chi i.1 s.1) a z * axis L₁ (chi i.2 s.2) z b) x y =
    signedSite i s x y := by
  have cross (a b : Site) :
      (∑ z, kmat (perm L₀) a z * kmat (perm L₁) z b) = kmat (perm J) a b := by
    have e (z : Site) : kmat (perm L₀) a z = kmat (perm L₀) z a := by
      unfold kmat; rw [symmetric_entry]
    have c : conv (perm L₀) (perm L₁) = perm J := by
      funext z t; exact (gadget z t).1
    simp only [e,kmul,c]
  have trans (K : Kernel) :
      kmat K (x.1,y.2) (y.1,x.2) = kmat (pt K) x y := by
    unfold kmat
    rw [actual_pt]
  by_cases a : chi i.1 s.1 = -1 <;> by_cases b : chi i.2 s.2 = -1
  · simp only [sitePT,axis,if_pos a,if_pos b,cross,trans,signedSite,overlap,if_pos (And.intro a b)]
  · simp [sitePT,axis,a,b,Idmat,signedSite,overlap,singleK,trans]
  · simp [sitePT,axis,a,b,Idmat,signedSite,overlap,singleK,trans]
  · simp [sitePT,axis,a,b,Idmat,signedSite,overlap,singleK,k_eye]
    simp [Prod.ext_iff,eq_comm]

def parityMat {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (u : Label r) (x y : Space xs) :=
  ∏ j, axis L (chi u (pick (xs.get j))) (x j) (y j)

theorem pt_product {r : ℕ} (xs : List (Step r)) (i : Pair r) (x y : Space xs) :
    gamma (xs := xs) (fun a b => ∑ z, parityMat xs L₀ Prod.fst i.1 a z *
      parityMat xs L₁ Prod.snd i.2 z b) x y = signedTensor xs i x y := by
  simp only [gamma,parityMat,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (z : Site) =>
    axis L₀ (chi i.1 (xs.get j).1) ((x j).1,(y j).2) z *
    axis L₁ (chi i.2 (xs.get j).2) z ((y j).1,(x j).2))]
  exact prod_congr rfl fun j _ => pt_axis_product i (xs.get j) (x j) (y j)


def freqs (r : ℕ) : Finset (Label r) := univ.erase ∅
def pairs (r : ℕ) : Finset (Pair r) := freqs r ×ˢ freqs r

theorem pairs_ok (r : ℕ) (i : Pair r) (hi : i ∈ pairs r) :
    i.1.Nonempty ∧ i.2.Nonempty := by
  obtain ⟨h,k⟩ := mem_product.mp hi
  exact ⟨nonempty_iff_ne_empty.mpr (mem_erase.mp h).1,
    nonempty_iff_ne_empty.mpr (mem_erase.mp k).1⟩

/-- Fourier inversion in units q P_h, or q R_h. -/
def readout {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) (x y : Space xs) :=
  ∑ u : Label r, chi u a * chi u h * parityMat xs L pick u x y

def centered {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) (x y : Space xs) :=
  readout xs L pick a h x y - if x=y then 1 else 0

theorem remove_zero {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) (x y : Space xs) :
    centered xs L pick a h x y =
    ∑ u ∈ freqs r, chi u a * chi u h * parityMat xs L pick u x y := by
  have z : parityMat xs L pick ∅ x y = if x=y then 1 else 0 := by
    norm_num [parityMat,axis,chi,Idmat,prod_boole,funext_iff]
  unfold centered readout freqs
  rw [← sum_erase_add _ _ (mem_univ (∅ : Label r)),z]
  simp [chi]

def residue {r : ℕ} (xs : List (Step r)) (a b h : Col r) :=
  gamma (xs := xs) (fun x y => ∑ z, centered xs L₀ Prod.fst a h x z *
    centered xs L₁ Prod.snd b h z y)

theorem expand_residue {r : ℕ} (xs : List (Step r)) (a b h : Col r) (x y : Space xs) :
    residue xs a b h x y =
      ∑ i ∈ pairs r, phase a b h i * signedTensor xs i x y := by
  unfold residue gamma
  simp only [remove_zero,sum_mul]
  simp only [mul_sum]
  rw [sum_comm,pairs,sum_product]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← pt_product xs (u,v)]
  unfold gamma phase
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  dsimp only
  ring


/-- The centered product expression in (12), evaluated on a vector at
fixed classical registers. Both readouts are scaled by q, and each Bell
projector by d, so multiplying (12) by N leaves the coefficient 1/d. -/
def centeredError {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (d : ℝ) (xs : List (Step r)) (a b : Col r) (p : Col r → A ≃ A)
    (η : Col r → A → ℝ) (u : A × A → Space xs → ℝ) :=
  (∑ h : Col r, ∑ x : A × A, ∑ y : A × A,
    bellAmp (p h) (η h) x.1 y.2 * bellAmp (p h) (η h) y.1 x.2 *
    bil (residue xs a b h) (u x) (u y)) / d

theorem bil_expansion {r : ℕ} (xs : List (Step r)) (a b h : Col r)
    (u v : Space xs → ℝ) :
    bil (residue xs a b h) u v =
    ∑ i ∈ pairs r, phase a b h i * bil (signedTensor xs i) u v := by
  unfold bil
  simp only [expand_residue,sum_mul]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  simp only [mul_sum,mul_assoc]

theorem error_identity {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (d : ℝ) (xs : List (Step r)) (a b : Col r) (p : Col r → A ≃ A)
    (η : Col r → A → ℝ) (u : A × A → Space xs → ℝ) :
    centeredError d xs a b p η u = errorBlock d (pairs r) xs a b p η u := by
  unfold centeredError errorBlock
  congr 1
  apply sum_congr rfl
  intro h _
  simp only [bil_expansion,mul_sum,bellTerm]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

abbrev Vector (A : Type) {r : ℕ} (xs : List (Step r)) :=
  Col r → Col r → A × A → Space xs → ℝ

def fullE {A : Type} [Fintype A] [DecidableEq A] {r : ℕ} (d : ℝ)
    (xs : List (Step r)) (p : Col r → A ≃ A) (η : Col r → A → ℝ)
    (u : Vector A xs) :=
  ∑ a, ∑ b, centeredError d xs a b p η (u a b)

def fullF {A : Type} [Fintype A] {r : ℕ} (d : ℝ)
    (xs : List (Step r)) (u : Vector A xs) :=
  ∑ a, ∑ b, totalG d (pairs r) xs (u a b)

theorem error_domination {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (d : ℝ) (hd : 0 < d) (hq : (Fintype.card (Col r) : ℝ) = d^2)
    (xs : List (Step r)) (p : Col r → A ≃ A) (η : Col r → A → ℝ)
    (he : ∀ h x, |η h x| = 1) (u : Vector A xs) :
    |fullE d xs p η u| ≤ fullF d xs u := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b _
  rw [error_identity]
  exact block_domination d hd hq _ _ _ _ _ _ he _


theorem sym_residue {r : ℕ} (xs : List (Step r)) (a b h : Col r) (x y : Space xs) :
    residue xs a b h x y = residue xs a b h y x := by
  rw [expand_residue,expand_residue]
  apply sum_congr rfl
  intro i _
  congr 1
  apply prod_congr rfl
  intro j _
  unfold signedSite
  split <;> unfold kmat <;> rw [symmetric_entry]

theorem col_count (k : ℕ) : (Fintype.card (Col (2*k)) : ℝ) = ((2:ℝ)^k)^2 := by
  simp [Col,Fintype.card_fun,← pow_mul,mul_comm]

/-- Common witness. The G matrix acts with an identity on the two Bell
indices and the two classical registers. fullE and fullF are in units
of N. Real and imaginary parts of arbitrary input vectors are u and v. -/
theorem appendix_B (k : ℕ) (θ : ℝ) (ht : 0 < θ) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      let d := (2:ℝ)^k
      let G := scaledF d (pairs (2*k)) xs
      (∑ x, G x x) / 64^xs.length ≤ d^((5:ℝ)-6/θ) ∧
      (∀ w : Space xs → ℝ, |qform (gamma (xs := xs) G) w| ≤ d^5 * ∑ x, (w x)^2) ∧
      ∀ (p : Col (2*k) → Fin (2^k) ≃ Fin (2^k))
        (η : Col (2*k) → Fin (2^k) → ℝ), (∀ h x, |η h x| = 1) →
        ∀ u v : Vector (Fin (2^k)) xs,
        |fullE d xs p η u + fullE d xs p η v| ≤ fullF d xs u + fullF d xs v := by
  obtain ⟨xs,len,tr,op⟩ := code_F k θ ht (pairs (2*k)) (pairs_ok _)
  refine ⟨xs,len,tr,op,?_⟩
  intro p η he u v
  exact (abs_add _ _).trans (add_le_add
    (error_domination _ (by positivity) (col_count k) xs p η he u)
    (error_domination _ (by positivity) (col_count k) xs p η he v))


/- Derive the readout from local sign projectors. Signs are bits, with
true denoting -1. The equality of labels is tested coordinatewise in
the multiplicative representation of the binary group. -/
def projector (L : Bits → Bits) (b : Bool) (x y : Site) :=
  (Idmat x y + signBit b * kmat (perm L) x y)/2

theorem local_inversion {r : ℕ} (L : Bits → Bits) (u : Label r) (s : Col r) (x y : Site) :
    (∑ b : Bool, (if b then chi u s else 1) * projector L b x y) =
      axis L (chi u s) x y := by
  rw [Fintype.sum_bool]
  rcases chi_cases u s with h|h <;> norm_num [axis,projector,signBit,h] <;> ring

def jointSign {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (b : Fin xs.length → Bool) (x y : Space xs) :=
  ∏ j, projector L (b j) (x j) (y j)

def codeSign {r : ℕ} (xs : List (Step r)) (pick : Step r → Col r)
    (b : Fin xs.length → Bool) (j : Fin r) :=
  ∏ l, if b l then signBit (pick (xs.get l) j) else 1

theorem sign_product {r : ℕ} (xs : List (Step r)) (pick : Step r → Col r)
    (b : Fin xs.length → Bool) (u : Label r) :
    (∏ j ∈ u, codeSign xs pick b j) =
      ∏ l, if b l then chi u (pick (xs.get l)) else 1 := by
  unfold codeSign
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro l _
  cases b l <;> simp [chi]

theorem parity_inversion {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (u : Label r) (x y : Space xs) :
    parityMat xs L pick u x y = ∑ b : Fin xs.length → Bool,
      (∏ j ∈ u, codeSign xs pick b j) * jointSign xs L b x y := by
  simp only [parityMat,← local_inversion]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,sign_product,jointSign]

def condSign {r : ℕ} (xs : List (Step r)) (pick : Step r → Col r)
    (a h : Col r) (b : Fin xs.length → Bool) (j : Fin r) :=
  signBit (a j)*signBit (h j)*codeSign xs pick b j

theorem code_abs {r : ℕ} (xs : List (Step r)) (pick : Step r → Col r)
    (a h : Col r) (b : Fin xs.length → Bool) (j : Fin r) :
    |condSign xs pick a h b j| = 1 := by
  have s (z : Bool) : |signBit z| = 1 := by cases z <;> simp [signBit]
  simp only [condSign,abs_mul,s,one_mul,codeSign,abs_prod]
  apply prod_eq_one
  intro l _
  cases b l <;> simp [s]

theorem character_sum {r : ℕ} (f : Fin r → ℝ) (hf : ∀ j, |f j| = 1) :
    (∑ u : Label r, ∏ j ∈ u, f j) = if ∀ j, f j = 1 then (2:ℝ)^r else 0 := by
  have e := prod_add f (fun _ => (1:ℝ)) univ
  simp only [powerset_univ,prod_const_one,mul_one] at e
  rw [← e]
  split
  · rename_i h
    simp [h,show (1:ℝ)+1=2 by norm_num]
  · rename_i h
    push_neg at h
    obtain ⟨j,hj⟩ := h
    apply prod_eq_zero (mem_univ j)
    rcases le_total 0 (f j) with a|a
    · exact False.elim (hj ((abs_of_nonneg a).symm.trans (hf j)))
    · have b := hf j
      rw [abs_of_nonpos a] at b
      linarith


/-- q times the sum of the projectors with label a + H b = h. -/
def measured {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) (x y : Space xs) :=
  (2:ℝ)^r * ∑ b : Fin xs.length → Bool,
    if ∀ j, condSign xs pick a h b j = 1 then jointSign xs L b x y else 0

theorem readout_eq {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) (x y : Space xs) :
    readout xs L pick a h x y = measured xs L pick a h x y := by
  simp only [readout,parity_inversion,mul_sum,measured]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have e (u : Label r) : chi u a * chi u h *
      ((∏ j ∈ u, codeSign xs pick b j) * jointSign xs L b x y) =
      (∏ j ∈ u, condSign xs pick a h b j) * jointSign xs L b x y := by
    simp only [chi,condSign,prod_mul_distrib,mul_assoc]
  simp only [e,← sum_mul,character_sum _ (code_abs xs pick a h b)]
  split <;> simp


theorem common_shift_square (L : Bits → Bits) : conv (perm L) (perm L) = eye := by
  funext z t
  unfold conv eye perm
  dsimp only
  generalize L z = s
  rcases s with ⟨a,b,c⟩
  rcases t with ⟨i,j,k⟩
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> cases k <;> decide

theorem projector_mul (L : Bits → Bits) (a b : Bool) (x y : Site) :
    (∑ z, projector L a x z * projector L b z y) =
      if a=b then projector L a x y else 0 := by
  let M := kmat (perm L)
  have e : (∑ z, M x z * M z y) = Idmat x y := by
    have h (z : Site) : M x z = M z x := by dsimp only [M,kmat]; rw [symmetric_entry]
    simp only [h]
    exact (kmul (perm L) (perm L) x y).trans (by rw [common_shift_square,k_eye])
  have id (f : Site → ℝ) : (∑ z, Idmat x z * f z) = f x := by simp [Idmat]
  have id' (f : Site → ℝ) : (∑ z, f z * Idmat z y) = f y := by simp [Idmat]
  have splitM (z : Site) : projector L a x z * projector L b z y =
      (Idmat x z * Idmat z y + signBit b * (Idmat x z * M z y) +
      signBit a * (M x z * Idmat z y) + signBit a * signBit b * (M x z * M z y))/4 := by
    dsimp only [projector,M]
    ring
  simp only [splitM,← sum_div,sum_add_distrib,← mul_sum,e]
  rw [id (fun z => Idmat z y),id (fun z => M z y),id' (M x)]
  cases a <;> cases b <;> simp [projector,signBit,M] <;> ring

theorem joint_mul {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (a b : Fin xs.length → Bool) (x y : Space xs) :
    (∑ z, jointSign xs L a x z * jointSign xs L b z y) =
      if a=b then jointSign xs L a x y else 0 := by
  simp only [jointSign,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (z : Site) =>
    projector L (a j) (x j) z * projector L (b j) z (y j))]
  simp only [projector_mul,Fintype.prod_ite_zero,funext_iff]


theorem complete_signs {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (x y : Space xs) :
    (∑ b : Fin xs.length → Bool, jointSign xs L b x y) = if x=y then 1 else 0 := by
  unfold jointSign
  rw [← Fintype.prod_sum (fun j b => projector L b (x j) (y j))]
  have e (a b : Site) : (∑ t, projector L t a b) = Idmat a b := by
    rw [Fintype.sum_bool]; simp [projector,signBit]; ring
  simp only [e,Idmat,Fintype.prod_ite_zero,prod_const_one,funext_iff]

theorem joint_symmetric {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (b : Fin xs.length → Bool) (x y : Space xs) :
    jointSign xs L b x y = jointSign xs L b y x := by
  apply prod_congr rfl
  intro j _
  unfold projector kmat
  rw [symmetric_entry]
  simp [Idmat,eq_comm]

/-- Convert the original coefficient q/D in Eq. (12) to scaled
variables qP, qR and dB. N = qD. -/
theorem scaling (q D d P R B δ₁ δ₂ : ℝ) (hq : 0 < q) (hD : 0 < D) (hd : 0 < d) :
    (q*D)*(q/D)*B*((P-δ₁/q)*(R-δ₂/q)) = (d*B)*((q*P-δ₁)*(q*R-δ₂))/d := by
  field_simp
  ring

theorem centered_measured {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) (x y : Space xs) :
    centered xs L pick a h x y = measured xs L pick a h x y - if x=y then 1 else 0 := by
  rw [centered,readout_eq]


def shift {k : ℕ} (s : Col k) : Col k ≃ Col k where
  toFun x j := xor (s j) (x j)
  invFun x j := xor (s j) (x j)
  left_inv x := by funext j; simp [← Bool.xor_assoc]
  right_inv x := by funext j; simp [← Bool.xor_assoc]

def bellIndex (k : ℕ) : Col (2*k) ≃ Col k × Label k :=
  Fintype.equivOfCardEq (by
    simp [Col,Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_finset,two_mul,pow_add])

def pauliP {k : ℕ} (h : Col (2*k)) := shift (bellIndex k h).1
def pauliSign {k : ℕ} (h : Col (2*k)) := chi (bellIndex k h).2

theorem pauli_abs {k : ℕ} (h : Col (2*k)) (x : Col k) : |pauliSign h x| = 1 := by
  unfold pauliSign
  rcases chi_cases (bellIndex k h).2 x with e|e <;> simp [e]

theorem ortho_chi {k : ℕ} (x y : Col k) :
    (∑ u : Label k, chi u x * chi u y) = if x=y then (2:ℝ)^k else 0 := by
  have e (a b : Bool) : |signBit a * signBit b| = 1 := by
    cases a <;> cases b <;> norm_num [signBit]
  have eq (a b : Bool) : signBit a * signBit b = 1 ↔ a=b := by
    cases a <;> cases b <;> norm_num [signBit]
  simp only [chi,← prod_mul_distrib]
  rw [character_sum _ (fun j => e (x j) (y j))]
  simp only [eq,funext_iff]

theorem bell_complete {k : ℕ} (x y : Col k × Col k) :
    (∑ h : Col (2*k), bellAmp (pauliP h) (pauliSign h) x.1 y.2 *
       bellAmp (pauliP h) (pauliSign h) y.1 x.2) =
       if x=y then (2:ℝ)^k else 0 := by
  let f := fun z : Col k × Label k =>
    bellAmp (shift z.1) (chi z.2) x.1 y.2 * bellAmp (shift z.1) (chi z.2) y.1 x.2
  change (∑ h, f (bellIndex k h)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  have e (s : Col k) : shift s x.1 = y.2 ↔ s = shift x.1 y.2 := by
    have q : shift s x.1 = shift x.1 s := by funext j; simp [shift,Bool.xor_comm]
    rw [q]; exact (shift x.1).eq_symm_apply.symm
  have step (s : Col k) : (∑ u, f (s,u)) =
      if s = shift x.1 y.2 then (if x=y then (2:ℝ)^k else 0) else 0 := by
    dsimp only [f,bellAmp]
    by_cases hs : shift s x.1 = y.2
    · rw [if_pos ((e s).mp hs)]
      simp only [if_pos hs]
      by_cases ht : shift s y.1 = x.2
      · simp only [if_pos ht,ortho_chi]
        have iff : x.1 = y.1 ↔ x = y := by
          refine ⟨fun q => Prod.ext q ?_,fun q => by rw [q]⟩
          rw [← ht,← hs,q]
        simp only [iff]
      · have ne : x ≠ y := by intro q; apply ht; rw [← q]; exact hs.trans (by rw [q])
        simp [ht,ne]
    · simp [hs,mt (e s).mpr hs]
  simp only [step]
  simp


/-- On one fixed register block this is the auxiliary coefficient
qP + qR - (qP)(qR) of N(2 rho - tau), after transposing Bob. -/
def auxDifference {r : ℕ} (xs : List (Step r)) (a b h : Col r) :=
  let P := measured xs L₀ Prod.fst a h
  let R := measured xs L₁ Prod.snd b h
  gamma (xs := xs) (fun x y => P x y + R x y - ∑ z, P x z * R z y)

theorem matrix_cancel {I : Type} [Fintype I] [DecidableEq I] (P R : I → I → ℝ)
    (x y : I) :
    P x y + R x y - (∑ z, P x z * R z y) =
    (if x=y then 1 else 0) -
    ∑ z, (P x z - if x=z then 1 else 0)*(R z y - if z=y then 1 else 0) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  simp [mul_ite,ite_mul]
  ring

theorem aux_cancel {r : ℕ} (xs : List (Step r)) (a b h : Col r) (x y : Space xs) :
    auxDifference xs a b h x y = (if x=y then 1 else 0) - residue xs a b h x y := by
  simp only [auxDifference,residue,gamma,centered_measured]
  rw [matrix_cancel]
  have e : ((fun j => ((x j).1,(y j).2)) = (fun j => ((y j).1,(x j).2))) ↔ x=y := by
    simp [funext_iff,Prod.ext_iff,eq_comm]
  simp only [e]

def bellCoeff {k : ℕ} (h : Col (2*k)) (x y : Col k × Col k) :=
  bellAmp (pauliP h) (pauliSign h) x.1 y.2 *
  bellAmp (pauliP h) (pauliSign h) y.1 x.2

theorem identity_bil {I : Type} [Fintype I] [DecidableEq I]
    (A : I → I → ℝ) (u v : I → ℝ) :
    bil (fun x y => (if x=y then 1 else 0)-A x y) u v =
      (∑ x, u x*v x) - bil A u v := by
  simp only [bil,sub_mul,sum_sub_distrib]
  simp [ite_mul]

def differenceBlock {k : ℕ} (xs : List (Step (2*k))) (a b : Col (2*k))
    (u : Col k × Col k → Space xs → ℝ) :=
  (∑ h : Col (2*k), ∑ x, ∑ y, bellCoeff h x y *
      bil (auxDifference xs a b h) (u x) (u y)) / (2:ℝ)^k

theorem difference_eq {k : ℕ} (xs : List (Step (2*k))) (a b : Col (2*k))
    (u : Col k × Col k → Space xs → ℝ) :
    differenceBlock xs a b u = (∑ x, ∑ j, (u x j)^2) -
      centeredError (2^k) xs a b pauliP pauliSign u := by
  have e (h : Col (2*k)) : auxDifference xs a b h =
      fun x y => (if x=y then 1 else 0) - residue xs a b h x y :=
    funext fun x => funext (aux_cancel xs a b h x)
  simp only [differenceBlock,e,identity_bil,mul_sub,sum_sub_distrib,sub_div,
    centeredError,bellCoeff]
  congr 1
  rw [sum_comm]
  conv_lhs =>
    lhs; arg 2; ext x; rw [sum_comm]
  simp only [← sum_mul,bell_complete]
  simp [ite_mul,← mul_sum,sq]


def stateDiff {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :=
  ∑ a, ∑ b, differenceBlock xs a b (u a b)

def normSq {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :=
  ∑ a, ∑ b, ∑ x, ∑ j, (u a b x j)^2

theorem state_relation {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :
    normSq xs u - stateDiff xs u = fullE (2^k) xs pauliP pauliSign u := by
  simp only [stateDiff,difference_eq,sum_sub_distrib,normSq,fullE]
  ring

theorem measured_domination {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :
    |normSq xs u - stateDiff xs u| ≤ fullF (2^k) xs u := by
  rw [state_relation]
  exact error_domination _ (by positivity) (col_count k) xs pauliP pauliSign pauli_abs u

/-- A common code for the explicit binary Pauli family and sign readouts.
All quadratic forms are in units of N, so white noise is the identity. -/
theorem measured_certificate (k : ℕ) (θ : ℝ) (ht : 0 < θ) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      let d := (2:ℝ)^k
      let G := scaledF d (pairs (2*k)) xs
      (∑ x, G x x) / 64^xs.length ≤ d^((5:ℝ)-6/θ) ∧
      (∀ w : Space xs → ℝ, |qform (gamma (xs := xs) G) w| ≤ d^5 * ∑ x, (w x)^2) ∧
      ∀ u v : Vector (Col k) xs,
        |(normSq xs u + normSq xs v) - (stateDiff xs u + stateDiff xs v)| ≤
          fullF d xs u + fullF d xs v := by
  obtain ⟨xs,len,tr,op⟩ := code_F k θ ht (pairs (2*k)) (pairs_ok _)
  refine ⟨xs,len,tr,op,?_⟩
  intro u v
  rw [show normSq xs u + normSq xs v - (stateDiff xs u + stateDiff xs v) =
      (normSq xs u - stateDiff xs u) + (normSq xs v - stateDiff xs v) by ring]
  exact (abs_add _ _).trans (add_le_add (measured_domination xs u) (measured_domination xs v))


/- Matrices in the real computational basis. Classical registers are
stored as a direct sum, without allocating zero off-diagonal blocks. -/
abbrev Mat (I : Type) := I → I → ℝ

section Matrices
variable {I : Type} [Fintype I]

def mm (P R : Mat I) : Mat I := fun x y => ∑ z, P x z * R z y
def SymmM (P : Mat I) := ∀ x y, P x y = P y x
def Projection (P : Mat I) := SymmM P ∧ mm P P = P

theorem mm_assoc (P R T : Mat I) : mm (mm P R) T = mm P (mm R T) := by
  funext x y
  simp only [mm,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem intersection_proj (P R : Mat I) (hp : Projection P) (hr : Projection R)
    (comm : mm P R = mm R P) : Projection (mm P R) := by
  constructor
  · intro x y
    conv_rhs => rw [comm]
    apply sum_congr rfl
    intro z _
    rw [hp.1 x z,hr.1 z y,mul_comm]
  · rw [mm_assoc,← mm_assoc R P R,← comm,mm_assoc P R R,hr.2,← mm_assoc,hp.2]

theorem proj_psd (P : Mat I) (hp : Projection P) (v : I → ℝ) :
    0 ≤ qform P v := by
  have e (x y : I) : (∑ z, P z x * P z y) = P x y := by
    have h := congrFun (congrFun hp.2 x) y
    unfold mm at h
    simpa only [hp.1 x] using h
  change 0 ≤ bil P v v
  rw [bil_gram P P P v v e]
  exact sum_nonneg fun i _ => mul_self_nonneg _

def mix {J : Type} [Fintype J] (w : J → ℝ) (M : J → Mat I) : Mat I :=
  fun x y => ∑ j, w j * M j x y

theorem mix_mul {J K : Type} [Fintype J] [Fintype K]
    (w : J → ℝ) (v : K → ℝ) (P : J → Mat I) (R : K → Mat I) (x y : I) :
    mm (mix w P) (mix v R) x y =
      ∑ j, ∑ k, w j * v k * mm (P j) (R k) x y := by
  simp only [mm,mix,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro z _
  ring

theorem mix_comm {J K : Type} [Fintype J] [Fintype K]
    (w : J → ℝ) (v : K → ℝ) (P : J → Mat I) (R : K → Mat I)
    (h : ∀ j k, mm (P j) (R k) = mm (R k) (P j)) :
    mm (mix w P) (mix v R) = mm (mix v R) (mix w P) := by
  funext x y
  rw [mix_mul,mix_mul,sum_comm]
  simp only [h,mul_comm]

theorem mix_proj {J : Type} [Fintype J] [DecidableEq J]
    (w : J → ℝ) (P : J → Mat I) (hw : ∀ j, w j * w j = w j)
    (hs : ∀ j, SymmM (P j))
    (hm : ∀ j k x y, mm (P j) (P k) x y = if j=k then P j x y else 0) :
    Projection (mix w P) := by
  constructor
  · intro x y
    exact sum_congr rfl fun j _ => by rw [hs j x y]
  · funext x y
    rw [mix_mul]
    simp [hm,mul_ite,hw,mix]
end Matrices


theorem local_comm (a b : Bool) (x y : Site) :
    mm (projector L₀ a) (projector L₁ b) x y =
    mm (projector L₁ b) (projector L₀ a) x y := by
  have expansion (L M : Bits → Bits) (i j : Bool) :
      mm (projector L i) (projector M j) x y =
      (Idmat x y + signBit j * kmat (perm M) x y +
       signBit i * kmat (perm L) x y +
       signBit i * signBit j * kmat (conv (perm L) (perm M)) x y)/4 := by
    have e (z : Site) : projector L i x z * projector M j z y =
        (Idmat x z * Idmat z y + signBit j * (Idmat x z * kmat (perm M) z y) +
        signBit i * (kmat (perm L) x z * Idmat z y) +
        signBit i * signBit j * (kmat (perm L) z x * kmat (perm M) z y))/4 := by
      unfold projector kmat
      rw [symmetric_entry (perm L) z.1 z.2 x.1 x.2]
      ring
    simp only [mm,e,← sum_div,sum_add_distrib,← mul_sum,kmul]
    simp [Idmat,ite_mul,mul_ite]
  have c : conv (perm L₀) (perm L₁) = conv (perm L₁) (perm L₀) := by
    funext z t
    exact (gadget z t).1.trans (gadget z t).2.1.symm
  rw [expansion,expansion,c]
  ring

theorem joint_comm {r : ℕ} (xs : List (Step r)) (a b : Fin xs.length → Bool) :
    mm (jointSign xs L₀ a) (jointSign xs L₁ b) =
    mm (jointSign xs L₁ b) (jointSign xs L₀ a) := by
  funext x y
  have e (L M : Bits → Bits) (i j : Fin xs.length → Bool) :
      mm (jointSign xs L i) (jointSign xs M j) x y =
        ∏ l, mm (projector L (i l)) (projector M (j l)) (x l) (y l) := by
    simp only [mm,jointSign,← prod_mul_distrib]
    rw [Fintype.prod_sum]
  rw [e,e]
  exact prod_congr rfl fun l _ => local_comm _ _ _ _

def qdim (r : ℕ) : ℝ := 2^r

theorem qpos (r : ℕ) : 0 < qdim r := by unfold qdim; positivity

def selectP {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) : Mat (Space xs) :=
  mix (fun b => if ∀ j, condSign xs pick a h b j = 1 then 1 else 0) (jointSign xs L)

theorem measured_scale {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) (x y : Space xs) :
    measured xs L pick a h x y = qdim r * selectP xs L pick a h x y := by
  simp [measured,selectP,mix,qdim,ite_mul]

theorem select_proj {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a h : Col r) : Projection (selectP xs L pick a h) := by
  apply mix_proj
  · intro j; split <;> norm_num
  · exact joint_symmetric xs L
  · exact joint_mul xs L

def rowP {r : ℕ} (xs : List (Step r)) := selectP xs L₀ Prod.fst
def colP {r : ℕ} (xs : List (Step r)) := selectP xs L₁ Prod.snd

theorem row_col_comm {r : ℕ} (xs : List (Step r)) (a b h l : Col r) :
    mm (rowP xs a h) (colP xs b l) = mm (colP xs b l) (rowP xs a h) :=
  mix_comm _ _ _ _ (joint_comm xs)

theorem cell_proj {r : ℕ} (xs : List (Step r)) (a b h l : Col r) :
    Projection (mm (rowP xs a h) (colP xs b l)) :=
  intersection_proj _ _ (select_proj xs _ _ a h) (select_proj xs _ _ b l)
    (row_col_comm xs a b h l)


theorem col_card (r : ℕ) : (Fintype.card (Col r) : ℝ) = qdim r := by
  simp [qdim,Col,Fintype.card_fun]

theorem space_card {r : ℕ} (xs : List (Step r)) :
    (Fintype.card (Space xs) : ℝ) = 64^xs.length := by
  simp [Space,Site,Bits,Fintype.card_fun,Fintype.card_prod]

theorem select_sum {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (h : Col r) (x y : Space xs) :
    (∑ a, selectP xs L pick a h x y) = if x=y then 1 else 0 := by
  apply mul_left_cancel₀ (qpos r).ne'
  rw [mul_sum]
  simp only [← measured_scale,← readout_eq,readout]
  rw [sum_comm,sum_eq_single (∅ : Label r)]
  · have e : parityMat xs L pick ∅ x y = if x=y then 1 else 0 := by
      norm_num [parityMat,axis,chi,Idmat,prod_boole,funext_iff]
    simp [e,chi,col_card,qdim]
  · intro u _ hu
    rw [← sum_mul,← sum_mul,cancel (nonempty_iff_ne_empty.mpr hu)]
    ring
  · simp

theorem cell_sum {r : ℕ} (xs : List (Step r)) (h l : Col r) (x y : Space xs) :
    (∑ a, ∑ b, mm (rowP xs a h) (colP xs b l) x y) = if x=y then 1 else 0 := by
  have e (a : Col r) :
      (∑ b, mm (rowP xs a h) (colP xs b l) x y) = rowP xs a h x y := by
    unfold mm colP
    rw [sum_comm]
    simp only [← mul_sum,select_sum]
    simp [mul_ite]
  simp only [e]
  exact select_sum xs L₀ Prod.fst h x y

theorem cell_trace {r : ℕ} (xs : List (Step r)) (h l : Col r) :
    (∑ x, ∑ a, ∑ b, mm (rowP xs a h) (colP xs b l) x x) = (64:ℝ)^xs.length := by
  simp [cell_sum,space_card]

/-- Coefficients of the Bell projectors, with a common denominator D.
For the intersection the factor q compensates for its smaller trace. -/
inductive Branch where
  | row | column | cell

def shield {r : ℕ} (xs : List (Step r)) (c : Branch) (a b h : Col r) : Mat (Space xs) :=
  match c with
  | .row => rowP xs a h
  | .column => colP xs b h
  | .cell => fun x y => qdim r * mm (rowP xs a h) (colP xs b h) x y

theorem shield_sum {r : ℕ} (xs : List (Step r)) (c : Branch) (h : Col r) (x : Space xs) :
    (∑ a, ∑ b, shield xs c a b h x x) = qdim r := by
  cases c with
  | row =>
    simp only [shield,rowP,sum_const,card_univ,nsmul_eq_mul,col_card,← mul_sum,
      select_sum,if_true,mul_one]
  | column => simp [shield,colP,select_sum,col_card,qdim]
  | cell => simp only [shield,← mul_sum,cell_sum,if_true,mul_one]

theorem shield_symm {r : ℕ} (xs : List (Step r)) (c : Branch) (a b h : Col r) :
    SymmM (shield xs c a b h) := by
  cases c with
  | row => exact (select_proj xs _ _ a h).1
  | column => exact (select_proj xs _ _ b h).1
  | cell =>
    intro x y
    simp only [shield,(cell_proj xs a b h h).1 x y]

theorem shield_psd {r : ℕ} (xs : List (Step r)) (c : Branch) (a b h : Col r)
    (v : Space xs → ℝ) : 0 ≤ qform (shield xs c a b h) v := by
  cases c with
  | row => exact proj_psd _ (select_proj xs _ _ a h) v
  | column => exact proj_psd _ (select_proj xs _ _ b h) v
  | cell =>
    have p := mul_nonneg (qpos r).le (proj_psd _ (cell_proj xs a b h h) v)
    simpa only [qform,shield,mul_assoc,mul_sum] using p


abbrev BellSpace (k : ℕ) := Col k × Col k
abbrev Blocks {k : ℕ} (xs : List (Step (2*k))) :=
  Col (2*k) → Col (2*k) → BellSpace k → BellSpace k → Mat (Space xs)

def amp {k : ℕ} (h : Col (2*k)) (x : BellSpace k) :=
  bellAmp (pauliP h) (pauliSign h) x.1 x.2

theorem amp_norm {k : ℕ} (h : Col (2*k)) :
    ∑ x : BellSpace k, amp h x * amp h x = qdim k := by
  have e (x : Col k) : pauliSign h x * pauliSign h x = 1 := by
    rw [← sq,← sq_abs,pauli_abs,one_pow]
  rw [Fintype.sum_prod_type]
  simp [amp,bellAmp,ite_mul,e,col_card,qdim]

def dimD {r : ℕ} (xs : List (Step r)) := qdim r ^ 2 * 64^xs.length
def dimN {r : ℕ} (xs : List (Step r)) := qdim r * dimD xs

theorem dimD_pos {r : ℕ} (xs : List (Step r)) : 0 < dimD xs := by
  unfold dimD qdim; positivity

def density {k : ℕ} (xs : List (Step (2*k))) (c : Branch) : Blocks xs :=
  fun a b x y i j =>
    (∑ h, amp h x * amp h y * shield xs c a b h i j) / (qdim k * dimD xs)

def traceB {k : ℕ} {xs : List (Step (2*k))} (M : Blocks xs) :=
  ∑ i, ∑ x, ∑ a, ∑ b, M a b x x i i

def evalB {k : ℕ} {xs : List (Step (2*k))} (M : Blocks xs) (u : Vector (Col k) xs) :=
  ∑ a, ∑ b, ∑ x, ∑ y, bil (M a b x y) (u a b x) (u a b y)

def DensityOK {k : ℕ} {xs : List (Step (2*k))} (M : Blocks xs) :=
  (∀ a b x y i j, M a b x y i j = M a b y x j i) ∧
  (∀ u, 0 ≤ evalB (xs := xs) M u) ∧ traceB (xs := xs) M = 1

theorem density_trace {k : ℕ} (xs : List (Step (2*k))) (c : Branch) :
    traceB (xs := xs) (density xs c) = 1 := by
  have e (x : BellSpace k) (i : Space xs) :
      (∑ a, ∑ b, density xs c a b x x i i) =
        (∑ h, amp h x * amp h x * qdim (2*k)) / (qdim k * dimD xs) := by
    simp only [density,← sum_div]
    congr 1
    conv_lhs =>
      arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
    simp only [← mul_sum,shield_sum]
  simp only [traceB,e,← sum_div]
  have h : (∑ x : BellSpace k, ∑ t : Col (2*k), amp t x * amp t x * qdim (2*k)) =
      qdim (2*k) * (qdim k * qdim (2*k)) := by
    rw [sum_comm]
    simp only [← sum_mul,amp_norm,sum_const,card_univ,nsmul_eq_mul,col_card]
    ring
  rw [h,sum_const,card_univ,nsmul_eq_mul,space_card,div_eq_iff (mul_pos (qpos k) (dimD_pos xs)).ne']
  unfold dimD
  ring

theorem density_symm {k : ℕ} (xs : List (Step (2*k))) (c : Branch)
    (a b : Col (2*k)) (x y : BellSpace k) (i j : Space xs) :
    density xs c a b x y i j = density xs c a b y x j i := by
  unfold density
  congr 1
  apply sum_congr rfl
  intro h _
  rw [shield_symm xs c a b h i j,mul_comm (amp h x)]


theorem bell_compression {I J : Type} [Fintype I] [Fintype J]
    (M : Mat I) (f : J → ℝ) (v : J → I → ℝ) :
    (∑ x, ∑ y, f x * f y * bil M (v x) (v y)) =
    qform M (fun i => ∑ x, f x * v x i) := by
  unfold qform bil
  simp only [mul_sum]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem bil_density {k : ℕ} (xs : List (Step (2*k))) (c : Branch)
    (a b : Col (2*k)) (x y : BellSpace k) (u v : Space xs → ℝ) :
    bil (density xs c a b x y) u v =
    (∑ h, amp h x * amp h y * bil (shield xs c a b h) u v) / (qdim k * dimD xs) := by
  simp only [bil,density,div_mul_eq_mul_div,← sum_div,sum_mul]
  congr 1
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  simp only [mul_sum,mul_assoc]

theorem density_psd {k : ℕ} (xs : List (Step (2*k))) (c : Branch)
    (u : Vector (Col k) xs) :
    0 ≤ evalB (xs := xs) (density xs c) u := by
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  simp only [bil_density,← sum_div]
  apply div_nonneg _ (mul_pos (qpos _) (dimD_pos xs)).le
  conv_rhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro h _
  rw [bell_compression _ (amp h) (u a b)]
  exact shield_psd xs c a b h _

theorem branches_valid {k : ℕ} (xs : List (Step (2*k))) (c : Branch) :
    DensityOK (xs := xs) (density xs c) :=
  ⟨density_symm xs c,density_psd xs c,density_trace xs c⟩

def rho {k : ℕ} (xs : List (Step (2*k))) : Blocks xs :=
  fun a b x y i j => (density xs .row a b x y i j + density xs .column a b x y i j)/2

theorem rho_valid {k : ℕ} (xs : List (Step (2*k))) :
    DensityOK (xs := xs) (rho xs) := by
  refine ⟨?_,?_,?_⟩
  · intro a b x y i j
    rw [rho,rho,density_symm xs .row a b x y i j,density_symm xs .column a b x y i j]
  · intro u
    have e : evalB (xs := xs) (rho xs) u =
        (evalB (xs := xs) (density xs .row) u + evalB (xs := xs) (density xs .column) u)/2 := by
      simp only [evalB,bil,rho,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
    rw [e]
    exact div_nonneg (add_nonneg (density_psd xs _ u) (density_psd xs _ u)) (by norm_num)
  · have e : traceB (xs := xs) (rho xs) =
        (traceB (xs := xs) (density xs .row) + traceB (xs := xs) (density xs .column))/2 := by
      simp only [traceB,rho,← sum_div,sum_add_distrib]
    rw [e,density_trace,density_trace]
    norm_num


/-- Bob holds the second Bell index and the second triple on each site.
The classical registers a,b belong to Alice. -/
def ptB {k : ℕ} {xs : List (Step (2*k))} (M : Blocks xs) : Blocks xs :=
  fun a b x y => gamma (xs := xs) (M a b (x.1,y.2) (y.1,x.2))

def combo {k : ℕ} (xs : List (Step (2*k))) : Blocks xs :=
  fun a b x y i j => 2*rho xs a b x y i j - density xs .cell a b x y i j

theorem aux_shield {r : ℕ} (xs : List (Step r)) (a b h : Col r) (i j : Space xs) :
    auxDifference xs a b h i j = qdim r *
      gamma (xs := xs) (fun x y => shield xs .row a b h x y +
        shield xs .column a b h x y - shield xs .cell a b h x y) i j := by
  simp only [auxDifference,measured_scale,gamma,shield,mm,rowP,colP]
  simp only [mul_add,mul_sub,mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  ring

theorem scaled_entry {k : ℕ} (xs : List (Step (2*k))) (a b : Col (2*k))
    (x y : BellSpace k) (i j : Space xs) :
    dimN xs * ptB (xs := xs) (combo xs) a b x y i j =
      (∑ h, bellCoeff h x y * auxDifference xs a b h i j) / qdim k := by
  let u : Space xs := fun l => ((i l).1,(j l).2)
  let v : Space xs := fun l => ((j l).1,(i l).2)
  have e (c : Branch) :
      density xs c a b (x.1,y.2) (y.1,x.2) u v =
      (∑ h, bellCoeff h x y * shield xs c a b h u v) / (qdim k * dimD xs) := by
    rfl
  change dimN xs * (2 * ((density xs .row a b (x.1,y.2) (y.1,x.2) u v +
    density xs .column a b (x.1,y.2) (y.1,x.2) u v)/2) -
    density xs .cell a b (x.1,y.2) (y.1,x.2) u v) = _
  rw [e,e,e,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [← add_div,← sub_div,← sum_add_distrib,← sum_sub_distrib,
    sum_div,mul_sum]
  apply sum_congr rfl
  intro h _
  rw [aux_shield]
  change dimN xs * ((bellCoeff h x y * shield xs .row a b h u v +
    bellCoeff h x y * shield xs .column a b h u v -
    bellCoeff h x y * shield xs .cell a b h u v) / _) =
    bellCoeff h x y * (qdim (2*k) * (shield xs .row a b h u v +
      shield xs .column a b h u v - shield xs .cell a b h u v)) / _
  unfold dimN
  have hd := (dimD_pos xs).ne'
  have hk := (qpos k).ne'
  field_simp
  ring


theorem scaled_form {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :
    dimN xs * evalB (xs := xs) (ptB (xs := xs) (combo xs)) u = stateDiff xs u := by
  unfold evalB stateDiff
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  unfold differenceBlock
  conv_rhs => lhs; rw [sum_comm]
  conv_rhs =>
    lhs; arg 2; ext x; rw [sum_comm]
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro y _
  have e (i j : Space xs) :
      dimN xs * (ptB (xs := xs) (combo xs) a b x y i j * u a b x i * u a b y j) =
      (∑ h, bellCoeff h x y * (auxDifference xs a b h i j * u a b x i * u a b y j)) / qdim k := by
    rw [← mul_assoc,← mul_assoc,scaled_entry,div_mul_eq_mul_div,div_mul_eq_mul_div]
    simp only [sum_mul,mul_assoc]
  simp only [bil,mul_sum,e,← sum_div]
  congr 1
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]

def Gmat {k : ℕ} (xs : List (Step (2*k))) :=
  scaledF (qdim k) (pairs (2*k)) xs

def majorF {k : ℕ} (xs : List (Step (2*k))) : Blocks xs :=
  fun _ _ x y i j => if x=y then Gmat xs i j / dimN xs else 0

theorem dimN_pos {r : ℕ} (xs : List (Step r)) : 0 < dimN xs :=
  mul_pos (qpos r) (dimD_pos xs)

theorem major_eval {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :
    evalB (xs := xs) (majorF xs) u = fullF (2^k) xs u / dimN xs := by
  have e (a b : Col (2*k)) (x y : BellSpace k) :
      bil (majorF xs a b x y) (u a b x) (u a b y) =
        if x=y then qform (Gmat xs) (u a b x) / dimN xs else 0 := by
    by_cases h : x=y
    · subst y; simp only [bil,majorF,qform,if_true,div_mul_eq_mul_div,← sum_div]
    · simp [bil,majorF,h]
  simp only [evalB,e,fullF,totalG,sum_ite_eq,mem_univ,if_true,← sum_div]
  rfl

theorem major_trace {k : ℕ} (xs : List (Step (2*k))) :
    traceB (xs := xs) (majorF xs) = (∑ i, Gmat xs i i)/64^xs.length := by
  have c : (Fintype.card (BellSpace k) : ℝ) = qdim (2*k) := by
    simp [BellSpace,Col,Fintype.card_fun,qdim,Fintype.card_prod,two_mul,pow_add]
  simp only [traceB,majorF,if_true,sum_const,card_univ,nsmul_eq_mul,c,col_card,
    ← mul_sum,← sum_div]
  unfold dimN dimD qdim
  field_simp
  ring


theorem major_pt_eval {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :
    dimN xs * evalB (xs := xs) (ptB (xs := xs) (majorF xs)) u =
      ∑ a, ∑ b, ∑ x, qform (gamma (xs := xs) (Gmat xs)) (u a b x) := by
  have e (a b : Col (2*k)) (x y : BellSpace k) :
      bil (ptB (xs := xs) (majorF xs) a b x y) (u a b x) (u a b y) =
        if x=y then qform (gamma (xs := xs) (Gmat xs)) (u a b x) / dimN xs else 0 := by
    have eq : ((x.1,y.2) = (y.1,x.2)) ↔ x=y := by simp [Prod.ext_iff,eq_comm]
    by_cases h : x=y
    · subst y; simp only [bil,ptB,gamma,majorF,qform,if_true,div_mul_eq_mul_div,← sum_div]
    · simp [bil,ptB,gamma,majorF,eq,h]
  simp only [evalB,e,sum_ite_eq,mem_univ,if_true,← sum_div]
  exact mul_div_cancel₀ _ (dimN_pos xs).ne'

theorem full_pt_bound {k : ℕ} (xs : List (Step (2*k))) (C : ℝ)
    (h : ∀ w, |qform (gamma (xs := xs) (Gmat xs)) w| ≤ C * ∑ i, (w i)^2)
    (u : Vector (Col k) xs) :
    |dimN xs * evalB (xs := xs) (ptB (xs := xs) (majorF xs)) u| ≤ C * normSq xs u := by
  rw [major_pt_eval,normSq,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a _
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b _
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => h _)

theorem normalized_domination {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :
    |normSq xs u / dimN xs - evalB (xs := xs) (ptB (xs := xs) (combo xs)) u| ≤
      evalB (xs := xs) (majorF xs) u := by
  have e (x y : ℝ) : x / dimN xs - y = (x - dimN xs * y) / dimN xs := by
    rw [sub_div,mul_div_cancel_left₀ _ (dimN_pos xs).ne']
  rw [major_eval,e]
  rw [abs_div,abs_of_pos (dimN_pos xs)]
  apply div_le_div_of_nonneg_right _ (dimN_pos xs).le
  rw [scaled_form]
  exact measured_domination xs u


/- Partial transpose of one axis at a time. L0 changes by a triangular
correction and L1 is fixed. No such assertion is used for intersections. -/
def L₂ (z : Bits) : Bits := (false,z.1,xor z.1 z.2.1)

theorem pt_shifts (z t : Bits) :
    pt (perm L₀) z t = perm L₂ z t ∧ pt (perm L₁) z t = perm L₁ z t := by
  rcases z with ⟨a,b,c⟩
  rcases t with ⟨i,j,k⟩
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> cases k <;> decide

theorem pt_projector (L M : Bits → Bits) (e : pt (perm L) = perm M)
    (b : Bool) (x y : Site) :
    projector L b (x.1,y.2) (y.1,x.2) = projector M b x y := by
  have h : kmat (perm L) (x.1,y.2) (y.1,x.2) = kmat (perm M) x y := by
    rw [← e]; unfold kmat; rw [actual_pt]
  simp [projector,h,Idmat,Prod.ext_iff,eq_comm]

theorem pt_select {r : ℕ} (xs : List (Step r)) (L M : Bits → Bits)
    (e : pt (perm L) = perm M) (pick : Step r → Col r) (a h : Col r) :
    gamma (xs := xs) (selectP xs L pick a h) = selectP xs M pick a h := by
  funext x y
  simp only [gamma,selectP,mix,jointSign,pt_projector L M e]

theorem sum_labels {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a : Col r) (x y : Space xs) :
    (∑ h, selectP xs L pick a h x y) = if x=y then 1 else 0 := by
  have e (h : Col r) : selectP xs L pick a h x y = selectP xs L pick h a x y := by
    apply mul_left_cancel₀ (qpos r).ne'
    rw [← measured_scale,← measured_scale,← readout_eq,← readout_eq]
    unfold readout
    apply sum_congr rfl
    intro i _
    rw [mul_comm (chi i a)]
  simp only [e]
  exact select_sum xs L pick a x y

theorem proj_bil {I : Type} [Fintype I] (P : Mat I) (hp : Projection P)
    (v w : I → ℝ) :
    |bil P v w| ≤ (qform P v + qform P w)/2 := by
  have e (x y : I) : (∑ z, P z x * P z y) = P x y := by
    have h := congrFun (congrFun hp.2 x) y
    unfold mm at h
    simpa only [hp.1 x] using h
  change _ ≤ (bil P v v + bil P w w)/2
  rw [bil_gram _ _ _ v w e,bil_gram _ _ _ v v e,bil_gram _ _ _ w w e,
    ← sum_add_distrib,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  have h (a b : ℝ) : |a*b| ≤ (a*a+b*b)/2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b)]
  exact h _ _


theorem pauli_proj_bound {k : ℕ} {I : Type} [Fintype I]
    (h : Col (2*k)) (P : Mat I) (hp : Projection P) (u : BellSpace k → I → ℝ) :
    |∑ x, ∑ y, bellCoeff h x y * bil P (u x) (u y)| ≤ ∑ x, qform P (u x) := by
  let f := fun x => qform P (u x)
  unfold bellCoeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, (f x + f (bellSwap (pauliP h) x))/2 := by
      apply sum_le_sum
      intro x _
      rw [bell_row _ _ x (fun y => bil P (u x) (u y))]
      rw [abs_mul,abs_mul,pauli_abs,pauli_abs,one_mul,one_mul]
      exact proj_bil _ hp _ _
    _ = ∑ x, f x := by
      rw [← sum_div,sum_add_distrib,Equiv.sum_comp (bellSwap (pauliP h)) f]
      ring

theorem qform_sum_labels {r : ℕ} (xs : List (Step r)) (L : Bits → Bits)
    (pick : Step r → Col r) (a : Col r) (v : Space xs → ℝ) :
    (∑ h, qform (selectP xs L pick a h) v) = ∑ i, (v i)^2 := by
  unfold qform
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← sum_mul,sum_labels]
  simp [ite_mul,sq]

theorem pt_branch_block {k : ℕ} (xs : List (Step (2*k))) (c : Branch)
    (a b : Col (2*k)) (u : BellSpace k → Space xs → ℝ)
    (L : Bits → Bits) (pick : Step (2*k) → Col (2*k)) (w : Col (2*k))
    (e : ∀ h, gamma (xs := xs) (shield xs c a b h) = selectP xs L pick w h) :
    |∑ x, ∑ y, bil (ptB (xs := xs) (density xs c) a b x y) (u x) (u y)| ≤
      (∑ x, ∑ i, (u x i)^2) / (qdim k * dimD xs) := by
  have id (x y : BellSpace k) :
      bil (ptB (xs := xs) (density xs c) a b x y) (u x) (u y) =
      (∑ h, bellCoeff h x y * bil (selectP xs L pick w h) (u x) (u y)) /
      (qdim k * dimD xs) := by
    simp only [← e,bil,ptB,gamma,density,div_mul_eq_mul_div,← sum_div,sum_mul]
    congr 1
    conv_lhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    simp only [amp,bellCoeff,mul_sum,mul_assoc]
  simp only [id,← sum_div,abs_div,abs_of_pos (mul_pos (qpos k) (dimD_pos xs))]
  apply div_le_div_of_nonneg_right _ (mul_pos (qpos k) (dimD_pos xs)).le
  conv_lhs =>
    arg 1
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun h _ => pauli_proj_bound h _ (select_proj xs L pick w h) u) ?_
  rw [sum_comm]
  simp only [qform_sum_labels,le_refl]


theorem rho_pt {k : ℕ} (xs : List (Step (2*k))) (u : Vector (Col k) xs) :
    |evalB (xs := xs) (ptB (xs := xs) (rho xs)) u| ≤ qdim k * (normSq xs u / dimN xs) := by
  have h (c : Branch) (hc : c = .row ∨ c = .column) :
      |evalB (xs := xs) (ptB (xs := xs) (density xs c)) u| ≤
        normSq xs u / (qdim k * dimD xs) := by
    rw [normSq,sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro a _
    rw [sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro b _
    rcases hc with rfl|rfl
    · apply pt_branch_block xs .row a b (u a b) L₂ Prod.fst a
      intro j
      exact pt_select xs L₀ L₂ (by funext z t; exact (pt_shifts z t).1) _ a j
    · apply pt_branch_block xs .column a b (u a b) L₁ Prod.snd b
      intro j
      exact pt_select xs L₁ L₁ (by funext z t; exact (pt_shifts z t).2) _ b j
  have e : evalB (xs := xs) (ptB (xs := xs) (rho xs)) u =
      (evalB (xs := xs) (ptB (xs := xs) (density xs .row)) u +
        evalB (xs := xs) (ptB (xs := xs) (density xs .column)) u)/2 := by
    simp only [evalB,bil,ptB,gamma,rho,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  have d : qdim k * (normSq xs u / dimN xs) = normSq xs u / (qdim k * dimD xs) := by
    have q : qdim (2*k) = qdim k * qdim k := by simp [qdim,two_mul,pow_add]
    rw [dimN,q]
    have hk := (qpos k).ne'
    have hD := (dimD_pos xs).ne'
    field_simp
    ring
  rw [e,d,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [(abs_add _ _).trans (add_le_add (h .row (.inl rfl)) (h .column (.inr rfl)))]


abbrev V {k : ℕ} (xs : List (Step (2*k))) := Vector (Col k) xs

section Concrete
variable {k : ℕ} {xs : List (Step (2*k))}

def lineV (u v : V xs) (t : ℝ) : V xs :=
  fun a b x i => u a b x i + t*v a b x i

def crossB (M : Blocks xs) (u v : V xs) :=
  ∑ a, ∑ b, ∑ x, ∑ y, bil (M a b x y) (u a b x) (v a b y)

def restrictB (M : Blocks xs) (u v : V xs) : Form :=
  ⟨evalB (xs := xs) M u, (crossB M u v + crossB M v u)/2, evalB (xs := xs) M v⟩

theorem restrict_eval (M : Blocks xs) (u v : V xs) (t : ℝ) :
    (restrictB M u v).eval t = evalB (xs := xs) M (lineV u v t) := by
  simp only [restrictB,Form.eval]
  rw [show 2*t*((crossB M u v + crossB M v u)/2) =
    t*crossB M u v + t*crossB M v u by ring]
  simp only [evalB,crossB,bil,lineV,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

def noiseForm (u v : V xs) : Form :=
  ⟨normSq xs u / dimN xs,
   (∑ a, ∑ b, ∑ x, ∑ i, u a b x i * v a b x i) / dimN xs,
   normSq xs v / dimN xs⟩

theorem noise_eval (u v : V xs) (t : ℝ) :
    (noiseForm u v).eval t = normSq xs (lineV u v t) / dimN xs := by
  simp only [noiseForm,Form.eval,normSq,lineV,← mul_div_assoc,← add_div]
  congr 1
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro i _
  ring

def scaledForm (d : ℝ) (A : Form) : Form := ⟨A.xx/d,A.xy/d,A.yy/d⟩
def addForm (A B : Form) : Form := ⟨A.xx+B.xx,A.xy+B.xy,A.yy+B.yy⟩

theorem scaled_eval (d : ℝ) (A : Form) (t : ℝ) :
    (scaledForm d A).eval t = A.eval t / d := by
  simp only [Form.eval,scaledForm,add_div,mul_div_assoc]

theorem added_eval (A B : Form) (t : ℝ) :
    (addForm A B).eval t = A.eval t + B.eval t := by
  simp only [Form.eval,addForm]; ring

theorem combo_eval (u : V xs) :
    evalB (xs := xs) (ptB (xs := xs) (combo xs)) u =
      2 * evalB (xs := xs) (ptB (xs := xs) (rho xs)) u -
      evalB (xs := xs) (ptB (xs := xs) (density xs .cell)) u := by
  simp only [evalB,ptB,combo,gamma,bil,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]


def rhoQ (u : V xs) := evalB (xs := xs) (ptB (xs := xs) (rho xs)) u
def tauQ (u : V xs) := evalB (xs := xs) (ptB (xs := xs) (density xs .cell)) u
def HQ (u : V xs) := normSq xs u / dimN xs + evalB (xs := xs) (majorF xs) u

theorem concrete_bounds (u : V xs) :
    |rhoQ u / qdim k| ≤ HQ u ∧ |2*rhoQ u - tauQ u| ≤ HQ u := by
  have h := normalized_domination xs u
  rw [combo_eval] at h
  refine majorant _ _ _ _ ?_ h
  rw [abs_div,abs_of_pos (qpos k),div_le_iff₀ (qpos k),mul_comm]
  exact rho_pt xs u

theorem concrete_A2 (u v : V xs) :
    |(2*rhoQ (lineV u v 1) - tauQ (lineV u v (-2)))/3| ≤
      HQ u + 2*g (qdim k)*HQ v := by
  let P := scaledForm (qdim k) (restrictB (ptB (xs := xs) (rho xs)) u v)
  let T := restrictB (ptB (xs := xs) (density xs .cell)) u v
  let H := addForm (noiseForm u v) (restrictB (majorF xs) u v)
  have hp (t : ℝ) : P.eval t = rhoQ (lineV u v t) / qdim k := by
    dsimp only [P]
    rw [scaled_eval,restrict_eval]; rfl
  have ht (t : ℝ) : T.eval t = tauQ (lineV u v t) := restrict_eval _ _ _ _
  have hh (t : ℝ) : H.eval t = HQ (lineV u v t) := by
    dsimp only [H,HQ]
    rw [added_eval,noise_eval,restrict_eval]
  have p : dominates H P := by
    refine ⟨?_,(concrete_bounds v).1⟩
    intro t
    rw [hp,hh]
    exact (concrete_bounds _).1
  have id (x : ℝ) : 2*qdim k*(x/qdim k) = 2*x := by
    have hk := (qpos k).ne'
    field_simp
    ring
  have b : dominates H (Bform (qdim k) P T) := by
    constructor
    · intro t
      have e : (Bform (qdim k) P T).eval t = 2*qdim k*P.eval t - T.eval t := by
        simp only [Bform,Form.eval]; ring
      rw [e,hp,ht,id,hh]
      exact (concrete_bounds _).2
    · change |2*qdim k*(rhoQ v/qdim k)-tauQ v| ≤ HQ v
      rw [id]
      exact (concrete_bounds _).2
  have q := block_A2 _ (qpos k).le H P _ p b
  rw [← decomposition_A1,hp,ht,id] at q
  exact q
end Concrete


/-- Classical flag, stored as two diagonal blocks. -/
def flagged {k : ℕ} (xs : List (Step (2*k))) (flag : Bool) : Blocks xs :=
  fun a b x y i j => density xs (if flag then .column else .row) a b x y i j / 2

theorem discard {k : ℕ} (xs : List (Step (2*k))) (a b : Col (2*k))
    (x y : BellSpace k) (i j : Space xs) :
    (∑ flag, flagged xs flag a b x y i j) = rho xs a b x y i j := by
  rw [Fintype.sum_bool]
  simp only [flagged,rho,if_true,Bool.false_eq_true,if_false]
  ring

theorem flag_trace {k : ℕ} (xs : List (Step (2*k))) :
    (∑ flag, traceB (xs := xs) (flagged xs flag)) = 1 := by
  have e (b : Bool) : traceB (xs := xs) (flagged xs b) = 1/2 := by
    simp only [traceB,flagged,← sum_div]
    exact congrArg (fun x : ℝ => x/2) (density_trace xs (if b then .column else .row))
  norm_num [e]

theorem flag_psd {k : ℕ} (xs : List (Step (2*k))) (u : Bool → V xs) :
    0 ≤ ∑ b, evalB (xs := xs) (flagged xs b) (u b) := by
  apply sum_nonneg
  intro b _
  have e : evalB (xs := xs) (flagged xs b) (u b) =
      evalB (xs := xs) (density xs (if b then .column else .row)) (u b)/2 := by
    simp only [evalB,bil,flagged,div_mul_eq_mul_div,← sum_div]
  rw [e]
  exact div_nonneg (density_psd xs _ _) (by norm_num)

/-- One list of column pairs gives all four normalized states, a
common full-space majorant, and the one-copy inequality (A2). -/
theorem density_certificate (k : ℕ) (θ : ℝ) (ht : 0 < θ) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      (∀ c, DensityOK (xs := xs) (density xs c)) ∧
      DensityOK (xs := xs) (rho xs) ∧
      traceB (xs := xs) (majorF xs) ≤ (qdim k)^((5:ℝ)-6/θ) ∧
      (∀ u : V xs, |dimN xs * evalB (xs := xs) (ptB (xs := xs) (majorF xs)) u| ≤
        (qdim k)^5 * normSq xs u) ∧
      (∀ u : V xs, |normSq xs u / dimN xs -
        evalB (xs := xs) (ptB (xs := xs) (combo xs)) u| ≤
          evalB (xs := xs) (majorF xs) u) ∧
      ∀ u v : V xs, |(2*rhoQ (lineV u v 1) - tauQ (lineV u v (-2)))/3| ≤
        HQ u + 2*g (qdim k)*HQ v := by
  obtain ⟨xs,len,tr,op⟩ := code_F k θ ht (pairs (2*k)) (pairs_ok _)
  exact ⟨xs,len,branches_valid xs,rho_valid xs,by rw [major_trace]; exact tr,
    full_pt_bound xs _ op,normalized_domination xs,concrete_A2⟩


theorem flag_symm {k : ℕ} (xs : List (Step (2*k))) (flag : Bool)
    (a b : Col (2*k)) (x y : BellSpace k) (i j : Space xs) :
    flagged xs flag a b x y i j = flagged xs flag a b y x j i := by
  unfold flagged
  rw [density_symm xs _ a b x y i j]

/-- Real and imaginary parts of the two test vectors. -/
theorem complex_A2 {k : ℕ} {xs : List (Step (2*k))} (u v u' v' : V xs) :
    |(2*(rhoQ (lineV u v 1) + rhoQ (lineV u' v' 1)) -
        (tauQ (lineV u v (-2)) + tauQ (lineV u' v' (-2))))/3| ≤
      (HQ u + HQ u') + 2*g (qdim k)*(HQ v + HQ v') := by
  obtain ⟨a,b⟩ := abs_le.mp (concrete_A2 u v)
  obtain ⟨c,d⟩ := abs_le.mp (concrete_A2 u' v')
  rw [abs_le]
  constructor <;> linarith


/- Collective tests noisePos arbitrary finite arrays. An index records one
matrix entry in a single copy, not a measurement outcome. -/
abbrev Word (n : ℕ) := Fin n → Bool
def flipSign (b : Bool) : ℝ := if b then -1 else 1

section Collect
variable {n : ℕ} {I : Type} [Fintype I]

def contract (Q : (Fin n → I) → ℝ) (M : Fin n → I → ℝ) :=
  ∑ z, Q z * ∏ j, M j (z j)

theorem expand_contract {J : Type} [Fintype J] (Q : (Fin n → I) → ℝ)
    (M : Fin n → J → I → ℝ) (c : Fin n → J → ℝ) :
    contract Q (fun j i => ∑ b, c j b * M j b i) =
    ∑ b : Fin n → J, (∏ j, c j (b j)) * contract Q (fun j => M j (b j)) := by
  unfold contract
  simp only [Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro z _
  ring

theorem product_sandwich (Q : (Fin n → I) → ℝ) (X Y : Fin n → I → ℝ)
    (h : ∀ b : Word n, 0 ≤ contract Q (fun j i => Y j i + flipSign (b j)*X j i)) :
    |contract Q X| ≤ contract Q Y := by
  let M := fun j b i => Y j i + flipSign b * X j i
  have e (j : Fin n) (i : I) : (∑ b, (flipSign b/2)*M j b i) = X j i := by
    rw [Fintype.sum_bool]; simp [M,flipSign]; ring
  have f (j : Fin n) (i : I) : (∑ b : Bool, (1:ℝ)/2*M j b i) = Y j i := by
    rw [Fintype.sum_bool]; simp [M,flipSign]; ring
  have e' := expand_contract Q M (fun _ b => flipSign b/2)
  have f' := expand_contract Q M (fun _ _ => (1:ℝ)/2)
  simp only [e] at e'
  simp only [f] at f'
  rw [e',f']
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b _
  have s (i : Bool) : |flipSign i/2| = 1/2 := by cases i <;> norm_num [flipSign]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ contract Q (fun j => M j (b j)) from h b)]
  simp only [abs_prod,s,le_refl]

def wt (b : Word n) := ∑ j, if b j then (1:ℕ) else 0

theorem mask_prod (b : Word n) (c : ℝ) :
    (∏ j, if b j then c else 1) = c^wt b := by
  unfold wt
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  cases b j <;> simp

def chooseM (F O : I → ℝ) (b : Word n) (j : Fin n) := if b j then F else O

theorem mask_expand (Q : (Fin n → I) → ℝ) (F O : I → ℝ) :
    contract Q (fun _ i => O i + F i) = ∑ b : Word n, contract Q (chooseM F O b) := by
  have e := expand_contract Q (fun _ (b : Bool) => if b then F else O) (fun _ _ => 1)
  simpa [Fintype.sum_bool,chooseM,add_comm] using e

theorem mask_sum (c : ℝ) (n : ℕ) :
    ∑ b : Word n, c^wt b = (1+c)^n := by
  have e := Fintype.prod_sum (fun _ : Fin n => fun b : Bool => if b then c else 1)
  simpa only [mask_prod,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,
    prod_const,card_univ,Fintype.card_fin,add_comm] using e.symm


def transList (pt : I → I) (M : Fin n → I → ℝ) := fun j i => M j (pt i)

/-- Order interval noisePos products of positive matrices. Required for Q and
Q^Gamma only. No bounds noisePos signed products are built into the definition. -/
def ProductEffect (Q : (Fin n → I) → ℝ) (pos : (I → ℝ) → Prop)
    (tr : (I → ℝ) → ℝ) (T : I → I) : Prop :=
  ∀ M : Fin n → I → ℝ, (∀ j, pos (M j)) →
    0 ≤ contract Q (transList T M) ∧
    contract Q (transList T M) ≤ ∏ j, tr (M j)

theorem mask_dual (Q : (Fin n → I) → ℝ) (F O : I → ℝ) (pt : I → I)
    (c : ℝ) (b : Word n)
    (h : ∀ s : Word n, 0 ≤ contract Q (fun j i =>
      (if b j then c*O i else O i) + flipSign (s j) * (chooseM F O b j (pt i)))) :
    contract Q (transList pt (chooseM F O b)) ≤ contract Q (fun _ => O) * c^wt b := by
  let Y := fun (j : Fin n) i => if b j then c*O i else O i
  have bound := product_sandwich Q (transList pt (chooseM F O b)) Y h
  refine ((le_abs_self _).trans bound).trans (le_of_eq ?_)
  have e (j : Fin n) (i : I) : Y j i = O i * (if b j then c else 1) := by
    cases a : b j <;> simp [Y,a,mul_comm]
  simp only [contract,e,prod_mul_distrib,mask_prod,sum_mul,mul_assoc]

theorem mask_bounds (Q : (Fin n → I) → ℝ) (F O : I → ℝ)
    (pt : I → I) (pos : (I → ℝ) → Prop) (tr : (I → ℝ) → ℝ)
    (eQ : ProductEffect Q pos tr id) (eP : ProductEffect Q pos tr pt)
    (fo : pos F) (oo : pos O) (to' : tr O = 1) (po : ∀ i, O (pt i) = O i)
    (c : ℝ) (op : ∀ s, pos (fun i => c*O i + flipSign s*F (pt i)))
    (noisePos : ∀ s, pos (fun i => O i + flipSign s*O i)) (b : Word n) :
    let a := contract Q (transList pt (chooseM F O b))
    0 ≤ a ∧ a ≤ (tr F)^wt b ∧ a ≤ contract Q (fun _ => O) * c^wt b := by
  obtain ⟨lo,hi⟩ := eP (chooseM F O b) (by
    intro j
    unfold chooseM; split <;> assumption)
  refine ⟨lo,hi.trans (le_of_eq ?_),mask_dual Q F O pt c b ?_⟩
  · rw [← mask_prod]
    apply prod_congr rfl
    intro j _
    cases a : b j <;> simp [chooseM,a,to']
  · intro s
    have hh (R : Fin n → I → ℝ) (hR : ∀ j, pos (R j)) : 0 ≤ contract Q R := (eQ R hR).1
    apply hh
    intro j
    cases a : b j
    · simpa only [a,chooseM,Bool.false_eq_true,if_false,po] using noisePos (s j)
    · simpa only [a,chooseM,if_true] using op (s j)


theorem ppt_sum (Q : (Fin n → I) → ℝ) (F O : I → ℝ)
    (pt : I → I) (pos : (I → ℝ) → Prop) (tr : (I → ℝ) → ℝ)
    (eQ : ProductEffect Q pos tr id) (eP : ProductEffect Q pos tr pt)
    (fo : pos F) (oo : pos O) (to' : tr O = 1) (po : ∀ i, O (pt i) = O i)
    (d θ : ℝ) (hd : 0 < d) (ht : 0 < θ) (ht' : θ < 1)
    (tr0 : 0 ≤ tr F) (trace : tr F ≤ d^((5:ℝ)-6/θ))
    (op : ∀ s, pos (fun i => d^5*O i + flipSign s*F (pt i)))
    (noisePos : ∀ s, pos (fun i => O i + flipSign s*O i)) :
    contract Q (fun _ i => O (pt i) + F (pt i)) ≤
      (1+d⁻¹)^n * (contract Q (fun _ => O))^(1-θ) := by
  have tn : 0 ≤ contract Q (fun _ => O) := (eQ (fun _ => O) (fun _ => oo)).1
  rw [mask_expand Q (fun i => F (pt i)) (fun i => O (pt i)),← mask_sum, sum_mul]
  apply sum_le_sum
  intro b _
  have eq : chooseM (fun i => F (pt i)) (fun i => O (pt i)) b =
      transList pt (chooseM F O b) := by
    funext j i; cases h : b j <;> simp [chooseM,transList,h]
  rw [eq]
  obtain ⟨l,t,p⟩ := mask_bounds Q F O pt pos tr eQ eP fo oo to' po _ op noisePos b
  apply interpolate _ _ _ _ _ hd tn ht ht' l
  · rw [Real.rpow_mul_natCast hd.le]
    exact t.trans (pow_le_pow_left tr0 trace _)
  · rw [Real.rpow_mul_natCast hd.le,show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
    exact p
end Collect


section Compression
variable {n : ℕ} {I : Type} [Fintype I]
abbrev Aux (I : Type) := Bool → Bool → I → ℝ

def press (Q : (Fin n → I) → ℝ) (w : Word n → ℝ) (M : Fin n → Aux I) :=
  ∑ x, ∑ y, w x * w y * contract Q (fun j => M j (x j) (y j))

def overlapSq (w : Word n → ℝ) (v : Fin n → Bool → ℝ) :=
  (∑ x, w x * ∏ j, v j (x j))^2

theorem press_rank {J : Type} [Fintype J] (Q : (Fin n → I) → ℝ) (w : Word n → ℝ)
    (v : Fin n → J → Bool → ℝ) (R : Fin n → J → I → ℝ) :
    press Q w (fun j a b i => ∑ l, v j l a * v j l b * R j l i) =
    ∑ l : Fin n → J, overlapSq w (fun j => v j (l j)) *
      contract Q (fun j => R j (l j)) := by
  unfold press
  have e (x y : Word n) := expand_contract Q R (fun j l => v j l (x j) * v j l (y j))
  simp only [e,mul_sum]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  unfold overlapSq
  rw [sq,sum_mul,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib]
  ring

theorem press_sandwich (Q : (Fin n → I) → ℝ) (w : Word n → ℝ) (X Y : Aux I)
    (h : ∀ b : Word n, 0 ≤ press Q w
      (fun j a c i => Y a c i + flipSign (b j)*X a c i)) :
    |press Q w (fun _ => X)| ≤ press Q w (fun _ => Y) := by
  let M := fun (s : Word n) j a c i => Y a c i + flipSign (s j)*X a c i
  have ex (f : Bool → ℝ) :
      press Q w (fun _ a c i => ∑ b, f b * (Y a c i + flipSign b * X a c i)) =
        ∑ s : Word n, (∏ j, f (s j)) * press Q w (M s) := by
    unfold press
    have e (x y : Word n) := expand_contract Q
      (fun j b i => Y (x j) (y j) i + flipSign b * X (x j) (y j) i) (fun _ b => f b)
    simp only [e,mul_sum]
    conv_lhs =>
      arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    dsimp only [M]
    ring
  have px := ex (fun b => flipSign b/2)
  have py := ex (fun _ => (1:ℝ)/2)
  have ex1 (a c : Bool) (i : I) :
      (∑ b, flipSign b/2*(Y a c i + flipSign b*X a c i)) = X a c i := by
    rw [Fintype.sum_bool]; simp [flipSign]; ring
  have ex2 (a c : Bool) (i : I) :
      (∑ b, (1:ℝ)/2*(Y a c i + flipSign b*X a c i)) = Y a c i := by
    rw [Fintype.sum_bool]; simp [flipSign]; ring
  simp only [ex1] at px
  simp only [ex2] at py
  rw [px,py]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro s _
  have a (b : Bool) : |flipSign b/2| = 1/2 := by cases b <;> norm_num [flipSign]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ press Q w (M s) from h s)]
  simp only [abs_prod,a,le_refl]


def rot (b a : Bool) : ℝ :=
  if b then (if a then -√(2/3:ℝ) else √(1/3:ℝ))
  else (if a then √(1/3:ℝ) else √(2/3:ℝ))

theorem rot_orth (a b : Bool) :
    ∑ j, rot j a * rot j b = if a=b then 1 else 0 := by
  have e := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
  have f := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/3)
  cases a <;> cases b <;> simp only [rot,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,if_neg (show true ≠ false by decide),if_pos rfl] <;> nlinarith

def rotWord (b x : Word n) := ∏ j, rot (b j) (x j)

theorem rot_complete (x y : Word n) :
    (∑ b, rotWord b x * rotWord b y) = if x=y then 1 else 0 := by
  simp only [rotWord,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (b : Bool) => rot b (x j)*rot b (y j))]
  simp only [rot_orth,Fintype.prod_ite_zero,prod_const_one,funext_iff]

theorem parseval (w : Word n → ℝ) :
    (∑ b : Word n, overlapSq w (fun j => rot (b j))) = ∑ x, (w x)^2 := by
  unfold overlapSq
  simp only [sq,sum_mul]
  simp only [mul_sum]
  conv_lhs =>
    arg 2; ext b; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have e (y b : Word n) : w y * rotWord b y * (w x * rotWord b x) =
      (w x * w y) * (rotWord b x * rotWord b y) := by ring
  change (∑ y : Word n, ∑ b : Word n, w y * rotWord b y * (w x * rotWord b x)) = _
  simp only [e,← mul_sum,rot_complete]
  simp [mul_ite]

def initial (x : Word n) := rotWord (fun _ => false) x
def cut (l : ℕ) (x : Word n) := if wt x ≤ l then initial x else 0

theorem binom_word (m : ℕ) (f : ℝ → ℝ) :
    (∑ x : Word m, (initial x)^2 * f (wt x)) = binom m f := by
  induction m generalizing f with
  | zero => simp [initial,rotWord,wt,binom]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))
      (fun x : Word (m+1) => (initial x)^2 * f (wt x)),Fintype.sum_prod_type,Fintype.sum_bool]
    have h (b : Bool) (x : Word m) :
        (initial ((Fin.consEquiv (fun _ : Fin (m+1) => Bool)) (b,x)))^2 *
          f (wt ((Fin.consEquiv (fun _ : Fin (m+1) => Bool)) (b,x))) =
        if b then (1/3)*((initial x)^2 * f ((wt x:ℝ)+1))
        else (2/3)*((initial x)^2 * f (wt x)) := by
      change (initial (n := m+1) (Fin.cons b x))^2 * f (wt (n := m+1) (Fin.cons b x)) = _
      simp only [initial,rotWord,wt,Fin.prod_univ_succ,Fin.sum_univ_succ,
        Fin.cons_zero,Fin.cons_succ,mul_pow]
      have a : (rot false false)^2 = 2/3 := Real.sq_sqrt (by norm_num)
      have a' : (rot false true)^2 = 1/3 := Real.sq_sqrt (by norm_num)
      cases b <;> simp only [a,a',if_true,Bool.false_eq_true,if_false,zero_add,
        Nat.cast_add,Nat.cast_one,add_comm] <;> ring
    simp only [h,if_true,Bool.false_eq_true,if_false,← mul_sum]
    rw [ih (fun x => f (x+1)),ih,binom]
    ring


theorem cut_mass (n l : ℕ) : (∑ x : Word n, (cut l x)^2) = mass n l := by
  rw [mass,← binom_word]
  apply sum_congr rfl
  intro x _
  simp [cut,below,apply_ite (fun z : ℝ => z^2),mul_ite]

theorem all_zero (n l : ℕ) :
    overlapSq (n := n) (cut l) (fun _ => rot false) = (mass n l)^2 := by
  rw [← cut_mass]
  unfold overlapSq
  congr 1
  apply sum_congr rfl
  intro x _
  unfold cut
  split <;> simp [initial,rotWord,sq]

def W (R T : I → ℝ) : Aux I := fun a b i =>
  ∑ l : Bool, rot l a * rot l b * (if l then -T i else R i)

theorem lower_press (Q : (Fin n → I) → ℝ) (R T : I → ℝ) (l : ℕ)
    (ok : ∀ s : Word n, |contract Q (fun j i => if s j then -T i else R i)| ≤ 1) :
    (mass n l)^2 * contract Q (fun _ => R) - (mass n l - (mass n l)^2) ≤
      press Q (cut l) (fun _ => W R T) := by
  let z : Word n := fun _ => false
  let f := fun s : Word n => overlapSq (cut l) (fun j => rot (s j))
  let p := fun s : Word n => contract Q (fun j i => if s j then -T i else R i)
  have e : press Q (cut l) (fun _ => W R T) = ∑ s, f s * p s :=
    press_rank Q (cut l) (fun _ => rot) (fun _ b i => if b then -T i else R i)
  have hf : f z = (mass n l)^2 := all_zero n l
  have hp : p z = contract Q (fun _ => R) := by simp [p,z]
  have mass' : ∑ s, f s = mass n l := (parseval (n := n) (cut l)).trans (cut_mass n l)
  have rest : ∑ s ∈ univ.erase z, -(f s) ≤ ∑ s ∈ univ.erase z, f s*p s := by
    apply sum_le_sum
    intro s _
    have h : -1 ≤ p s := (abs_le.mp (ok s)).1
    have hn : 0 ≤ f s := sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left h hn]
  rw [e,← sum_erase_add _ _ (mem_univ z),hf,hp]
  rw [sum_neg_distrib] at rest
  rw [← sum_erase_add _ _ (mem_univ z),hf] at mass'
  linarith only [mass',rest]


def upperAux (d : ℝ) (H : I → ℝ) : Aux I :=
  fun a b i => if a=b then (if a then g d else 1)*H i else 0

theorem upper_press (Q : (Fin n → I) → ℝ) (H : I → ℝ) (d : ℝ) (l : ℕ)
    (hd : 0 < d) (hn : 0 ≤ contract Q (fun _ => H)) :
    press Q (cut l) (fun _ => upperAux d H) ≤
      mass n l * (g d)^l * contract Q (fun _ => H) := by
  have e (x y : Word n) :
      contract Q (fun j => upperAux d H (x j) (y j)) =
        if x=y then (g d)^wt x * contract Q (fun _ => H) else 0 := by
    by_cases h : x=y
    · subst y
      simp only [contract,upperAux,if_true,prod_mul_distrib,mask_prod,mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    · simp only [contract,upperAux,Fintype.prod_ite_zero,← funext_iff,if_neg h,mul_zero,sum_const_zero]
  rw [← cut_mass]
  simp only [press,e,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,sum_mul]
  apply sum_le_sum
  intro x _
  by_cases h : wt x ≤ l
  · rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right (g_one hd).le h) (mul_self_nonneg _)) hn
  · simp [cut,h]

def vec4 (d : ℝ) (l : Bool × Bool) (a : Bool) : ℝ :=
  if l.1 then
    if l.2 then (if a then √(3*d) else 0)
    else (if a then (1-3*d)*√(2/3:ℝ)/2 else √(1/3:ℝ))
  else
    if l.2 then (if a then (1+3*d)*√(2/3:ℝ)/2 else √(1/3:ℝ))
    else rot true a

def coeff4 (d s : ℝ) (H R T : I → ℝ) (l : Bool × Bool) (i : I) :=
  if l.1 then H i - s*(R i/d)
  else if l.2 then H i + s*(R i/d) else H i + s*(2*R i - T i)

omit [Fintype I] in
theorem four_terms (d s : ℝ) (hd : 0 < d) (H R T : I → ℝ) (a b : Bool) (i : I) :
    upperAux d H a b i + s * W R T a b i =
      ∑ l, vec4 d l a * vec4 d l b * coeff4 d s H R T l i := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
  have f := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)
  have h := Real.sq_sqrt (show 0 ≤ 3*d by positivity)
  cases a <;> cases b <;>
    simp only [upperAux,g,W,Fintype.sum_prod_type,Fintype.sum_bool,rot,vec4,coeff4,
      if_true,Bool.false_eq_true,if_neg (show true ≠ false by decide),if_false] <;>
    generalize √(2/3:ℝ) = A at * <;> generalize √(1/3:ℝ) = B at * <;>
    generalize √(3*d) = C at * <;> field_simp <;> ring_nf
  all_goals try simp only [e,f,h]
  all_goals ring


theorem press_compare (Q : (Fin n → I) → ℝ) (H R T : I → ℝ)
    (d : ℝ) (hd : 0 < d) (w : Word n → ℝ)
    (h : ∀ (s : Word n) (l : Fin n → Bool × Bool),
      0 ≤ contract Q (fun j => coeff4 d (flipSign (s j)) H R T (l j))) :
    |press Q w (fun _ => W R T)| ≤ press Q w (fun _ => upperAux d H) := by
  apply press_sandwich
  intro s
  simp only [four_terms d _ hd]
  rw [press_rank Q w (fun _ => vec4 d)
    (fun j => coeff4 d (flipSign (s j)) H R T)]
  exact sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (h s l)

theorem signed_words (Q : (Fin n → I) → ℝ) (pos : (I → ℝ) → Prop)
    (tr : (I → ℝ) → ℝ) (q : ProductEffect Q pos tr id)
    (R T : I → ℝ) (pr : pos R) (pt : pos T) (r : tr R = 1) (t : tr T = 1)
    (s : Word n) : |contract Q (fun j i => if s j then -T i else R i)| ≤ 1 := by
  let M := chooseM T R s
  have e : contract Q (fun j i => if s j then -T i else R i) =
      (∏ j, flipSign (s j)) * contract Q M := by
    have h (j : Fin n) (i : I) :
        (if s j then -T i else R i) = flipSign (s j)*M j i := by
      cases a : s j <;> simp [a,M,chooseM,flipSign]
    simp only [contract,h,prod_mul_distrib,mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  have hm (j : Fin n) : pos (M j) := by dsimp only [M,chooseM]; split <;> assumption
  have he (j : Fin n) : tr (M j) = 1 := by dsimp only [M,chooseM]; split <;> assumption
  have b : 0 ≤ contract Q M ∧ contract Q M ≤ ∏ j, tr (M j) := q M hm
  have a (j : Fin n) : |flipSign (s j)| = 1 := by cases s j <;> simp [flipSign]
  rw [e,abs_mul,abs_prod,abs_of_nonneg b.1]
  simpa only [a,prod_const_one,one_mul,he] using
    (mul_le_mul_of_nonneg_left b.2 (show 0 ≤ ∏ j, |flipSign (s j)| from
      prod_nonneg fun _ _ => abs_nonneg _))
end Compression


theorem mass_range (n l : ℕ) : 0 ≤ mass n l ∧ mass n l ≤ 1 := by
  have h (m : ℕ) : binom m (fun _ => 1) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [binom,ih]; norm_num
  constructor
  · rw [← cut_mass]; exact sum_nonneg fun _ _ => sq_nonneg _
  · exact (monotone_binom n (below l) (fun _ => 1)
      (by intro x; unfold below; split <;> norm_num)).trans (h n).le

theorem discard_mass (b p A : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hp : p ≤ 1)
    (ha : 0 ≤ A) (h : b^2*p - (b-b^2) ≤ b*A) :
    p ≤ 2*(1-b)+A := by
  by_cases zero : b = 0
  · linarith
  have h' : b*p-(1-b) ≤ A := by
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hb (Ne.symm zero))
    linarith only [h]
  linarith only [h',mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hp)]

section FiniteTest
variable {I : Type} [Fintype I]

structure SingleCopy (d θ : ℝ) (pt : I → I) (pos : (I → ℝ) → Prop)
    (tr : (I → ℝ) → ℝ) (R T F O : I → ℝ) : Prop where
  inv : Function.Involutive pt
  white : ∀ i, O (pt i) = O i
  posR : pos R
  posT : pos T
  posF : pos F
  posO : pos O
  trR : tr R = 1
  trT : tr T = 1
  trO : tr O = 1
  tr0 : 0 ≤ tr F
  trace : tr F ≤ d^((5:ℝ)-6/θ)
  op : ∀ s, pos (fun i => d^5*O i + flipSign s*F (pt i))
  noisePos : ∀ s, pos (fun i => O i + flipSign s*O i)
  posH : pos (fun i => O i + F i)
  bounds : ∀ s l, pos (fun i =>
    coeff4 d (flipSign s) (fun a => O (pt a)+F (pt a)) R T l (pt i))

theorem finite_converse {n : ℕ} (Q : (Fin n → I) → ℝ) (l : ℕ)
    {d θ : ℝ} {pt : I → I} {pos : (I → ℝ) → Prop} {tr : (I → ℝ) → ℝ}
    {R T F O : I → ℝ} (D : SingleCopy d θ pt pos tr R T F O)
    (eQ : ProductEffect Q pos tr id) (eP : ProductEffect Q pos tr pt)
    (hd : 0 < d) (ht : 0 < θ) (ht' : θ < 1) :
    contract Q (fun _ => R) ≤ 2*(1-mass n l)+
      g d^l*(1+d⁻¹)^n*(contract Q (fun _ => O))^(1-θ) := by
  let H := fun i => O (pt i) + F (pt i)
  have hn : 0 ≤ contract Q (fun _ => H) :=
    (eP (fun _ i => O i + F i) (fun _ => D.posH)).1
  have t := ppt_sum Q F O pt pos tr eQ eP D.posF D.posO D.trO D.white
    d θ hd ht ht' D.tr0 D.trace D.op D.noisePos
  have s := signed_words Q pos tr eQ R T D.posR D.posT D.trR D.trT
  have hp : contract Q (fun _ => R) ≤ 1 := by
    simpa using (abs_le.mp (s (fun _ => false))).2
  have h := press_compare Q H R T d hd (cut l) (by
    intro b a
    let M := fun j i => coeff4 d (flipSign (b j)) H R T (a j) (pt i)
    have h := (eP M (fun j => D.bounds (b j) (a j))).1
    have eq : transList pt M = fun j => coeff4 d (flipSign (b j)) H R T (a j) := by
      funext j i; change coeff4 _ _ _ _ _ _ (pt (pt i)) = _; rw [D.inv i]
    rw [eq] at h; exact h)
  have e := (lower_press Q R T l s).trans
    ((le_abs_self _).trans (h.trans (upper_press Q H d l hd hn)))
  have hg := pow_nonneg (zero_le_one.trans (g_one hd).le) l
  have hb := mass_range n l
  have a := mul_le_mul_of_nonneg_left t (mul_nonneg hb.1 hg)
  apply discard_mass _ _ _ hb.1 hb.2 hp
  · have tn : 0 ≤ contract Q (fun _ => O) := (eQ (fun _ => O) (fun _ => D.posO)).1
    positivity
  · dsimp only [H] at e
    linarith only [e,a]
end FiniteTest


abbrev Slot {k : ℕ} (xs : List (Step (2*k))) :=
  Col (2*k) × Col (2*k) × BellSpace k × BellSpace k × Space xs × Space xs

section Slots
variable {k : ℕ} {xs : List (Step (2*k))}

def flat (M : Blocks xs) : Slot xs → ℝ :=
  fun ⟨a,b,x,y,i,j⟩ => M a b x y i j

def unpack (M : Slot xs → ℝ) : Blocks xs := fun a b x y i j => M (a,b,x,y,i,j)

def reverseSlot : Slot xs → Slot xs := fun ⟨a,b,x,y,i,j⟩ => (a,b,y,x,j,i)

def bob : Slot xs → Slot xs := fun ⟨a,b,x,y,i,j⟩ =>
  (a,b,(x.1,y.2),(y.1,x.2),(fun l => ((i l).1,(j l).2)),(fun l => ((j l).1,(i l).2)))

def white : Slot xs → ℝ := fun ⟨_,_,x,y,i,j⟩ => if x=y ∧ i=j then 1/dimN xs else 0

def value (M : Slot xs → ℝ) (v : V xs) := evalB (xs := xs) (unpack M) v
def trSlot (M : Slot xs → ℝ) := traceB (xs := xs) (unpack M)
def symmetric (M : Slot xs → ℝ) := ∀ a, M (reverseSlot a) = M a
def positive (M : Slot xs → ℝ) := symmetric M ∧ ∀ v, 0 ≤ value M v

theorem bob_inv : Function.Involutive (bob (xs := xs)) := by
  rintro ⟨a,b,x,y,i,j⟩; rfl

theorem white_inv (z : Slot xs) : white (bob z) = white z := by
  rcases z with ⟨a,b,x,y,i,j⟩
  simp [white,bob,funext_iff,Prod.ext_iff,eq_comm]

theorem white_sym : symmetric (white (xs := xs)) := by
  rintro ⟨a,b,x,y,i,j⟩
  simp [white,reverseSlot,eq_comm]

theorem white_trace : trSlot (white (xs := xs)) = 1 := by
  have c : (Fintype.card (BellSpace k) : ℝ) = qdim (2*k) := by
    simp [BellSpace,Col,Fintype.card_fun,qdim,Fintype.card_prod,two_mul,pow_add]
  simp only [trSlot,traceB,unpack,white,and_self,if_true,sum_const,card_univ,
    nsmul_eq_mul,col_card,c,space_card]
  unfold dimN dimD qdim
  field_simp
  ring

theorem white_value (v : V xs) : value white v = normSq xs v / dimN xs := by
  have e (a b : Col (2*k)) (x y : BellSpace k) :
      bil (unpack white a b x y) (v a b x) (v a b y) =
        if x=y then (∑ i, (v a b x i)^2)/dimN xs else 0 := by
    by_cases h : x=y
    · subst y
      simp [bil,unpack,white,ite_mul,sum_div,sq,div_mul_eq_mul_div]
      apply sum_congr rfl; intro i _; ring
    · simp [bil,unpack,white,h]
  simp only [value,evalB,e,sum_ite_eq,mem_univ,if_true,normSq,← sum_div]

theorem white_pos : positive (white (xs := xs)) := by
  refine ⟨white_sym,fun v => ?_⟩
  rw [white_value]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (dimN_pos xs).le

theorem sym_bob {M : Slot xs → ℝ} (h : symmetric M) :
    symmetric (fun i => M (bob i)) := by
  rintro ⟨a,b,x,y,i,j⟩
  exact h (bob (a,b,x,y,i,j))

theorem flat_pos {M : Blocks xs} (h : DensityOK (xs := xs) M) :
    positive (flat (xs := xs) M) := by
  refine ⟨?_,h.2.1⟩
  rintro ⟨a,b,x,y,i,j⟩
  exact (h.1 a b x y i j).symm

theorem F_pos : positive (flat (majorF xs)) := by
  constructor
  · rintro ⟨a,b,x,y,i,j⟩
    simp only [flat,reverseSlot,majorF,eq_comm (a := y) (b := x)]
    unfold Gmat; rw [sym_F _ _ xs j i]
  · intro v
    exact (abs_nonneg _).trans (normalized_domination xs v)

theorem value_linear (M B : Slot xs → ℝ) (c d : ℝ) (v : V xs) :
    value (fun i => c*M i+d*B i) v = c*value M v + d*value B v := by
  simp only [value,evalB,bil,unpack,add_mul,sum_add_distrib,mul_assoc,mul_sum]


theorem pos_sign {H A : Slot xs → ℝ} (h : symmetric H) (a : symmetric A)
    (q : ∀ v, |value A v| ≤ value H v) (s : Bool) :
    positive (fun i => H i + flipSign s*A i) := by
  refine ⟨fun i => by simp only [h i,a i],fun v => ?_⟩
  have e := value_linear H A 1 (flipSign s) v
  simp only [one_mul] at e
  rw [e]
  cases s <;> simp only [flipSign,if_true,Bool.false_eq_true,if_false] <;>
    linarith only [(abs_le.mp (q v)).1,(abs_le.mp (q v)).2]

def sumH (i : Slot xs) := white i + flat (majorF xs) i

theorem sumH_sym : symmetric (sumH (xs := xs)) := by
  intro i
  unfold sumH
  rw [white_sym i,(F_pos (xs := xs)).1 i]

theorem sumH_eval (v : V xs) : value sumH v = HQ v := by
  have e := value_linear white (flat (majorF xs)) 1 1 v
  simp only [one_mul,white_value] at e
  exact e

theorem sumH_pos : positive (sumH (xs := xs)) := by
  refine ⟨sumH_sym,fun v => ?_⟩
  rw [sumH_eval]
  exact (abs_nonneg _).trans (concrete_bounds v).1

def rb (i : Slot xs) := flat (rho xs) (bob i) / qdim k
def tb (i : Slot xs) := 2*flat (rho xs) (bob i) - flat (density xs .cell) (bob i)

theorem rb_bound (s : Bool) :
    positive (fun i : Slot xs => sumH i + flipSign s*rb i) := by
  apply pos_sign sumH_sym
  · intro i
    unfold rb
    exact congrArg (fun z => z / qdim k) (sym_bob (flat_pos (rho_valid xs)).1 i)
  intro v
  have e : value rb v = rhoQ v / qdim k := by
    simp only [value,rb,evalB,unpack,flat,bob,bil,div_mul_eq_mul_div,← sum_div]
    rfl
  rw [e,sumH_eval]
  exact (concrete_bounds v).1

theorem tb_bound (s : Bool) :
    positive (fun i : Slot xs => sumH i + flipSign s*tb i) := by
  apply pos_sign sumH_sym
  · intro i
    unfold tb
    exact congrArg₂ (fun x y : ℝ => 2*x-y) (sym_bob (flat_pos (rho_valid xs)).1 i)
      (sym_bob (flat_pos (branches_valid xs .cell)).1 i)
  intro v
  have e : value tb v = 2*rhoQ v - tauQ v := combo_eval v
  rw [e,sumH_eval]
  exact (concrete_bounds v).2

theorem slot_coeff (s : Bool) (l : Bool × Bool) :
    positive (fun i : Slot xs =>
      coeff4 (qdim k) (flipSign s) (fun a => white (bob a)+flat (majorF xs) (bob a))
        (flat (rho xs)) (flat (density xs .cell)) l (bob i)) := by
  rcases l with ⟨a,b⟩
  have e (i : Slot xs) : bob (bob i) = i := bob_inv i
  cases a <;> cases b <;>
    simp only [coeff4,if_true,Bool.false_eq_true,if_false,e]
  · exact tb_bound s
  · exact rb_bound s
  all_goals
    have h : flipSign (!s) = -flipSign s := by cases s <;> simp [flipSign]
    have q := rb_bound (xs := xs) (!s)
    simp only [h,neg_mul,← sub_eq_add_neg,rb,sumH] at q
    exact q


theorem F_tr_nonneg : 0 ≤ trSlot (flat (majorF xs)) := by
  change 0 ≤ traceB (xs := xs) (majorF xs)
  rw [major_trace]
  exact div_nonneg (sum_nonneg fun i _ =>
    positive_F_entries _ (qpos k).le _ xs i i) (by positivity)

theorem F_order (op : ∀ u : V xs,
    |dimN xs * evalB (xs := xs) (ptB (xs := xs) (majorF xs)) u| ≤
      (qdim k)^5 * normSq xs u) (s : Bool) :
    positive (fun i : Slot xs => (qdim k)^5 * white i + flipSign s*flat (majorF xs) (bob i)) := by
  refine ⟨fun i => ?_,fun v => ?_⟩
  · have h := sym_bob (F_pos (xs := xs)).1 i
    dsimp only at h ⊢
    rw [h,white_sym i]
  rw [value_linear white (fun i => flat (majorF xs) (bob i)),white_value]
  let r := value (fun i => flat (majorF xs) (bob i)) v
  have b : |dimN xs * r| ≤ (qdim k)^5 * normSq xs v := op v
  rw [abs_mul,abs_of_pos (dimN_pos xs),mul_comm] at b
  have c := (le_div_iff₀ (dimN_pos xs)).mpr b
  rw [mul_div_assoc] at c
  change 0 ≤ _ + flipSign s*r
  cases s <;> simp only [flipSign,if_true,Bool.false_eq_true,if_false] <;>
    linarith only [(abs_le.mp c).1,(abs_le.mp c).2]

def Ready (xs : List (Step (2*k))) (θ : ℝ) :=
  SingleCopy (qdim k) θ (bob (xs := xs)) positive trSlot
    (flat (rho xs)) (flat (density xs .cell)) (flat (majorF xs)) white

theorem ready (k : ℕ) (θ : ℝ) (ht : 0 < θ) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧ Ready xs θ := by
  obtain ⟨ys,len,st,r,tr,op,_,_⟩ := density_certificate k θ ht
  refine ⟨ys,len,bob_inv,white_inv,flat_pos r,flat_pos (st .cell),F_pos,
    white_pos,r.2.2,(st .cell).2.2,white_trace,F_tr_nonneg,tr,F_order op,?_,
    sumH_pos,slot_coeff⟩
  intro s
  exact pos_sign white_sym white_sym (fun v => (abs_of_nonneg (white_pos.2 v)).le) s

def PPT {n : ℕ} (Q : (Fin n → Slot xs) → ℝ) :=
  ProductEffect Q positive trSlot id ∧ ProductEffect Q positive trSlot bob

def prob {n : ℕ} (Q : (Fin n → Slot xs) → ℝ) :=
  contract Q (fun _ => flat (rho xs))
def noiseProb {n : ℕ} (Q : (Fin n → Slot xs) → ℝ) :=
  contract Q (fun _ => white)

theorem all_copies {θ : ℝ} (D : Ready xs θ) (ht : 0 < θ) (ht' : θ < 1)
    {n : ℕ} (Q : (Fin n → Slot xs) → ℝ) (h : PPT Q) (l : ℕ) :
    prob Q ≤ 2*(1-mass n l)+g (qdim k)^l*(1+(qdim k)⁻¹)^n*(noiseProb Q)^(1-θ) :=
  finite_converse Q l D h.1 h.2 (qpos k) ht ht'
end Slots


/-- A rate achievable even along a subsequence of binary tests with
constant advantage. The definition contains no cutoff, Data or θ. -/
def TestRate {k : ℕ} (xs : List (Step (2*k))) (R : ℝ) : Prop :=
  ∀ s < R, ∀ N : ℕ, ∃ n ≥ N, ∃ (M : ℝ) (Q : (Fin n → Slot xs) → ℝ),
    0 < M ∧ PPT Q ∧ n*s ≤ log M ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/M

theorem rate_tests {k : ℕ} {xs : List (Step (2*k))} {θ R : ℝ}
    (D : Ready xs θ) (hθ : 0 < θ) (hθ' : θ < 1)
    (H : TestRate xs R) : R ≤ U (qdim k) θ := by
  let d := qdim k
  have hd : 0 < d := qpos k
  change R ≤ U d θ
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := exists_between h
  have hg := Real.log_pos (g_one hd)
  have ht : 0 < 1-θ := by linarith
  unfold U at hs
  have gap := (div_lt_iff ht).mp hs
  let Δ := s*(1-θ)-((1/3)*log (g d)+log (1+d⁻¹))
  have hΔ : 0 < Δ := sub_pos.mpr gap
  let δ := Δ/(2*log (g d))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have eid : δ*(2*log (g d)) = Δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (4/δ^2)
  obtain ⟨K,hK⟩ := exists_nat_gt ((log (g d)+offset θ)/(Δ/2))
  obtain ⟨n,hn,M,Q,hm,hQ,hsn,lo,hi⟩ := H s hs' (max N K)
  have hn₁ := (div_lt_iff (by positivity : 0 < δ^2)).mp
    (hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
  have hn₂ := (div_lt_iff (by positivity : 0 < Δ/2)).mp
    (hK.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)))
  let l := ⌈(1/3+δ)*n⌉₊
  have hb := tail n l δ hδ (Nat.le_ceil _) (by linarith only [hn₁])
  have hl : (l:ℝ) < (1/3+δ)*n+1 := Nat.ceil_lt_add_one (by positivity)
  have hq := all_copies D hθ hθ' Q hQ l
  have ht' : 0 ≤ noiseProb Q := (hQ.1 (fun _ => white) (fun _ => white_pos)).1
  have q : (1-θ)*log M ≤ l*log (g d)+n*log (1+d⁻¹)+offset θ := by
    have gp : 0 < g d := zero_lt_one.trans (g_one hd)
    have b : (1:ℝ)/2 ≤ g d^l*(1+d⁻¹)^n*(4/M)^(1-θ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht' hi (sub_nonneg.mpr hθ'.le)) (by positivity))
      change prob Q ≤ 2*(1-mass n l)+g d^l*(1+d⁻¹)^n*(noiseProb Q)^(1-θ) at hq
      linarith only [lo,hb,hq]
    have r := Real.log_le_log (by norm_num) b
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_pow,Real.log_rpow (by positivity),
        Real.log_div (by norm_num) hm.ne'] at r
    unfold offset
    linarith only [r]
  have eq := congrArg (fun x : ℝ => n*x) eid
  dsimp only [Δ] at eq hn₂
  linarith only [eq,hn₂,q,mul_le_mul_of_nonneg_left hsn ht.le,mul_lt_mul_of_pos_right hl hg]

theorem collective_certificate (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ n (Q : (Fin n → Slot xs) → ℝ), PPT Q → ∀ l,
        prob Q ≤ 2*(1-mass n l)+g (qdim k)^l*(1+(qdim k)⁻¹)^n*(noiseProb Q)^(1-θ)) ∧
      ∀ R, TestRate xs R → R ≤ U (qdim k) θ := by
  obtain ⟨xs,len,D⟩ := ready k θ ht
  exact ⟨xs,len,rho_valid xs,fun _ Q h => all_copies D ht ht' Q h,
    fun _ H => rate_tests D ht ht' H⟩

/- Finite classical output with public transcript and two key registers. -/
abbrev Outcomes (r m : ℕ) := Fin r × Fin m × Fin m

def idealLaw {r m : ℕ} (v : Fin r → ℝ) (o : Outcomes r m) :=
  if o.2.1=o.2.2 then v o.1 / m else 0

theorem diag_sum {r m : ℕ} (f : Outcomes r m → ℝ) (a : Fin r → Fin m → ℝ) :
    (∑ o : Outcomes r m, (if o.2.1=o.2.2 then a o.1 o.2.1 else 0)*f o) =
      ∑ i, ∑ j, a i j * f (i,j,j) := by
  simp [Fintype.sum_prod_type,ite_mul]

theorem ideal_sum {r m : ℕ} (v : Fin r → ℝ) (hv : ∑ i, v i = 1) (hm : 0 < (m:ℝ)) :
    ∑ o : Outcomes r m, idealLaw v o = 1 := by
  simp only [Fintype.sum_prod_type,idealLaw,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm.ne',hv]

theorem event_distance {J : Type} [Fintype J] (P R a : J → ℝ)
    (hp : ∑ x, P x = 1) (hr : ∑ x, R x = 1)
    (ha : ∀ x, a x = 0 ∨ a x = 1) (tv : ∑ x, |P x - R x| ≤ 1/4) :
    (∑ x, a x * R x) ≤ (∑ x, a x * P x) + 1/8 := by
  have e : (∑ x, (a x*R x - a x*P x)*2) ≤ ∑ x, (|P x - R x| + R x - P x) := by
    apply sum_le_sum
    intro x _
    rcases ha x with h|h <;> rw [h] <;>
      linarith only [le_abs_self (P x - R x), neg_le_abs (P x - R x)]
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,hp,hr] at e
  linarith

section Protocols
variable {k n r m : ℕ} {xs : List (Step (2*k))}

abbrev OutcomeMap (xs : List (Step (2*k))) (n r m : ℕ) :=
  Outcomes r m → (Fin n → Slot xs) → ℝ

def outcomeRule (E : OutcomeMap xs n r m) (S : Slot xs → Slot xs) : Prop :=
  ∀ M : Fin n → Slot xs → ℝ, (∀ j, positive (M j)) →
    (∀ o, 0 ≤ contract (E o) (transList S M)) ∧
    (∑ o, contract (E o) (transList S M)) = ∏ j, trSlot (M j)

def coarse (E : OutcomeMap xs n r m) (a : Outcomes r m → ℝ) :=
  fun z => ∑ o, a o * E o z

theorem coarse_eval (E : OutcomeMap xs n r m) (a : Outcomes r m → ℝ)
    (M : Fin n → Slot xs → ℝ) :
    contract (coarse E a) M = ∑ o, a o * contract (E o) M := by
  simp only [contract,coarse,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem coarse_effect (E : OutcomeMap xs n r m) (a : Outcomes r m → ℝ)
    (ha : ∀ o, a o = 0 ∨ a o = 1) (S : Slot xs → Slot xs)
    (h : outcomeRule E S) : ProductEffect (coarse E a) positive trSlot S := by
  intro M hp
  obtain ⟨lo,hi⟩ := h M hp
  rw [coarse_eval,← hi]
  constructor
  · apply sum_nonneg
    intro o _
    rcases ha o with e|e <;> simp [e,lo o]
  · apply sum_le_sum
    intro o _
    rcases ha o with e|e <;> simp [e,lo o]

structure FiniteOutput (xs : List (Step (2*k))) (n r m : ℕ) where
  E : OutcomeMap xs n r m
  direct : outcomeRule E id
  transpose : outcomeRule E bob
  x : Fin r → Fin m → ℝ
  y : Fin r → Fin m → ℝ
  u : Fin r → ℝ
  v : Fin r → ℝ
  hx : ∀ i j, 0 ≤ x i j
  hy : ∀ i j, 0 ≤ y i j
  hu : ∀ i, 0 ≤ u i
  hv : ∀ i, 0 ≤ v i
  sx : ∀ i, ∑ j, x i j = 1
  sy : ∀ i, ∑ j, y i j = 1
  su : ∑ i, u i = 1
  sv : ∑ i, v i = 1
  product : ∀ i j l, noiseProb (E (i,j,l)) = u i * x i j * y i l
  close : ∑ o, |prob (E o) - idealLaw v o| ≤ 1/4


theorem from_output (P : FiniteOutput xs n r m) (hm : 0 < (m:ℝ)) :
    ∃ Q : (Fin n → Slot xs) → ℝ, PPT Q ∧ 5/8 ≤ prob Q ∧ noiseProb Q ≤ 4/(m:ℝ) := by
  let a := fun o : Outcomes r m =>
    if o.2.1=o.2.2 then accept 4 m (P.x o.1 o.2.1) else 0
  have ha (o) : a o = 0 ∨ a o = 1 := by
    dsimp only [a,accept]
    split
    · split <;> simp
    · simp
  let Q := coarse P.E a
  have tot : (∑ o, prob (P.E o)) = 1 := by
    have h := (P.direct (fun _ => flat (rho xs)) (fun _ => flat_pos (rho_valid xs))).2
    have t : trSlot (flat (rho xs)) = 1 := (rho_valid xs).2.2
    simp only [t,prod_const_one] at h
    exact h
  have e : prob Q = ∑ o, a o * prob (P.E o) := coarse_eval _ _ _
  have e' : noiseProb Q = ∑ i, P.u i * ∑ j, accept 4 m (P.x i j)*P.x i j*P.y i j := by
    have h : noiseProb Q = ∑ o, a o * noiseProb (P.E o) := coarse_eval _ _ _
    rw [h]
    dsimp only [a]
    rw [diag_sum (fun o => noiseProb (P.E o)) (fun i j => accept 4 m (P.x i j))]
    simp only [P.product,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have dist := event_distance _ _ a tot (ideal_sum P.v P.sv hm) ha P.close
  rw [← e] at dist
  have ie : (∑ o, a o * idealLaw P.v o) =
      ∑ i, P.v i * ∑ j, accept 4 m (P.x i j)/(m:ℝ) := by
    dsimp only [a]
    rw [diag_sum (idealLaw P.v) (fun i j => accept 4 m (P.x i j))]
    simp only [idealLaw,if_true,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [ie] at dist
  let T : Test m 4 (1/8) (prob Q) (noiseProb Q) :=
    ⟨m,rfl,r,P.x,P.y,P.u,P.v,P.hx,P.hy,P.hu,P.hv,P.sx,P.sy,P.su,P.sv,e',dist⟩
  obtain ⟨u,v⟩ := test_bound T hm (by norm_num)
  exact ⟨Q,⟨coarse_effect _ _ ha id P.direct,coarse_effect _ _ ha bob P.transpose⟩,
    by linarith only [v],u⟩

def OutputRate (xs : List (Step (2*k))) (R : ℝ) : Prop :=
  ∀ s < R, ∀ N : ℕ, ∃ n ≥ N, ∃ r m : ℕ, 0 < (m:ℝ) ∧ n*s ≤ log m ∧
    Nonempty (FiniteOutput xs n r m)

theorem output_reduction {R : ℝ} (h : OutputRate xs R) : TestRate xs R := by
  intro s hs N
  obtain ⟨n,hn,r,m,hm,rate,⟨P⟩⟩ := h s hs N
  obtain ⟨Q,ppt,lo,hi⟩ := from_output P hm
  exact ⟨n,hn,m,Q,hm,ppt,rate,lo,hi⟩

theorem output_converse (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ R, OutputRate xs R → R ≤ U (qdim k) θ := by
  obtain ⟨ys,len,valid,_,h⟩ := collective_certificate k θ ht ht'
  exact ⟨ys,len,valid,fun _ H => h _ (output_reduction H)⟩
end Protocols


section Diagonal
variable {k n r m : ℕ} {xs : List (Step (2*k))}

abbrev AI (xs : List (Step (2*k))) := Col (2*k) × Col (2*k) × Col k × (Fin xs.length → Bits)
abbrev BI (xs : List (Step (2*k))) := Col k × (Fin xs.length → Bits)

def diagonal (a : AI xs) (b : BI xs) : Slot xs :=
  (a.1,a.2.1,(a.2.2.1,b.1),(a.2.2.1,b.1),
    fun j => (a.2.2.2 j,b.2 j),fun j => (a.2.2.2 j,b.2 j))

def diagEntry (z : Slot xs) :=
  if z.2.2.1=z.2.2.2.1 ∧ z.2.2.2.2.1=z.2.2.2.2.2 then (1:ℝ) else 0

theorem diag_sum_slots (M : Slot xs → ℝ) :
    (∑ z : Slot xs, diagEntry z * M z) = trSlot M := by
  simp only [trSlot,traceB,unpack,Fintype.sum_prod_type (α₁ := Col (2*k)),
    Fintype.sum_prod_type (α₁ := BellSpace k),Fintype.sum_prod_type (α₁ := Space xs),diagEntry,
    ite_mul,one_mul,zero_mul,ite_and]
  simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext x; rw [sum_comm]
    arg 2; ext a; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]

theorem diag_invariant (M : Slot xs → ℝ) :
    trSlot (fun i => M (bob i)) = trSlot M := by rfl

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem rule_of_complete (E : OutcomeMap xs n r m) (S : Slot xs → Slot xs)
    (diag : ∀ M, trSlot (fun i => M (S i)) = trSlot M)
    (complete : ∀ z, (∑ o, E o z) = ∏ j, diagEntry (z j))
    (hp : ∀ (M : Fin n → Slot xs → ℝ), (∀ j, positive (M j)) →
      ∀ o, 0 ≤ contract (E o) (transList S M)) : outcomeRule E S := by
  intro M h
  refine ⟨hp M h,?_⟩
  unfold contract
  rw [sum_comm]
  simp only [← sum_mul,complete,← prod_mul_distrib]
  unfold transList
  rw [← Fintype.prod_sum (fun j (z : Slot xs) => diagEntry z * M j (S z))]
  apply prod_congr rfl
  intro j _
  exact (diag_sum_slots (fun i => M j (S i))).trans (diag (M j))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem white_separate (Q : (Fin n → Slot xs) → ℝ) :
    noiseProb Q =
      (1/dimN xs)^n * ∑ a : Fin n → AI xs, ∑ b : Fin n → BI xs,
        Q (fun j => diagonal (a j) (b j)) := by
  let glue := fun p : (Fin n → AI xs) × (Fin n → BI xs) =>
    fun j => diagonal (p.1 j) (p.2 j)
  let left := fun z : Fin n → Slot xs => fun j =>
    ((z j).1,(z j).2.1,(z j).2.2.1.1,fun l => ((z j).2.2.2.2.1 l).1)
  let right := fun z : Fin n → Slot xs => fun j =>
    ((z j).2.2.1.2,fun l => ((z j).2.2.2.2.1 l).2)
  let good := fun z : Fin n → Slot xs => ∀ j, (z j).2.2.1=(z j).2.2.2.1 ∧
    (z j).2.2.2.2.1=(z j).2.2.2.2.2
  have e (z : Fin n → Slot xs) : (∏ j, white (z j)) =
      if good z then (1/dimN xs)^n else 0 := by
    simp only [white,Fintype.prod_ite_zero,good,prod_const,card_univ,Fintype.card_fin]
  have inv (z : Fin n → Slot xs) (h : good z) : glue (left z,right z) = z := by
    funext j
    have a := (h j).1
    have b := (h j).2
    dsimp only [glue,diagonal,left,right]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext a (Prod.ext rfl b))))
  have eq : (∑ p, Q (glue p)) = ∑ z ∈ (univ : Finset (Fin n → Slot xs)).filter good, Q z := by
    apply sum_bij (fun p _ => glue p)
    · intro p _
      exact mem_filter.mpr ⟨mem_univ _, fun j => ⟨rfl,rfl⟩⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg left h) (congrArg right h)
    · intro z hz
      exact ⟨(left z,right z),mem_univ _,inv z (mem_filter.mp hz).2⟩
    · intro p _; rfl
  rw [Fintype.sum_prod_type] at eq
  unfold noiseProb contract
  rw [show (∑ a : Fin n → AI xs, ∑ b : Fin n → BI xs,
        Q (fun j => diagonal (a j) (b j))) = ∑ z ∈ (univ : Finset (Fin n → Slot xs)).filter good, Q z from eq]
  simp only [e,mul_ite,mul_zero]
  rw [← sum_filter,← sum_mul,mul_comm]


def law (f : Fin m → ℝ) (j : Fin m) :=
  if (∑ i, f i) = 0 then 1/(m:ℝ) else f j / ∑ i, f i

theorem normalize_law (f : Fin m → ℝ) (hm : 0 < (m:ℝ)) (hf : ∀ j, 0 ≤ f j) :
    (∀ i, 0 ≤ law f i) ∧ (∑ i, law f i) = 1 ∧ ∀ i, (∑ j, f j) * law f i = f i := by
  have h := sum_nonneg (s := univ) (fun j _ => hf j)
  by_cases e : (∑ j, f j) = 0
  · have z (i : Fin m) : f i = 0 := by
      have b := single_le_sum (f := f) (fun j _ => hf j) (mem_univ i)
      exact le_antisymm (b.trans e.le) (hf i)
    simp only [law,e,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hm.ne',zero_mul]
    exact ⟨fun _ => by positivity,trivial,fun i => (z i).symm⟩
  · simp only [law,if_neg e,← sum_div,div_self e,mul_div_cancel₀ _ e]
    exact ⟨fun i => div_nonneg (hf i) h,trivial,fun _ => trivial⟩

theorem factor_noise (E : OutcomeMap xs n r m)
    (L : Fin r → Fin m → (Fin n → AI xs) → ℝ)
    (B : Fin r → Fin m → (Fin n → BI xs) → ℝ)
    (fac : ∀ t x y (a : Fin n → AI xs) (b : Fin n → BI xs),
      E (t,x,y) (fun j => diagonal (a j) (b j)) = L t x a * B t y b)
    (t : Fin r) (x y : Fin m) :
    noiseProb (E (t,x,y)) = ((1/dimN xs)^n * ∑ a, L t x a) * ∑ b, B t y b := by
  rw [white_separate]
  simp only [fac,← mul_sum,← sum_mul,mul_assoc]


theorem normalize_paths (E : OutcomeMap xs n r m) (hm : 0 < (m:ℝ))
    (direct : outcomeRule E id) (transpose : outcomeRule E bob)
    (v : Fin r → ℝ) (hv : ∀ t, 0 ≤ v t) (sv : ∑ t, v t = 1)
    (close : ∑ o, |prob (E o) - idealLaw v o| ≤ 1/4)
    (L B : Fin r → Fin m → ℝ) (hl : ∀ t i, 0 ≤ L t i) (hb : ∀ t i, 0 ≤ B t i)
    (fac : ∀ t i j, noiseProb (E (t,i,j)) = L t i * B t j) :
    Nonempty (FiniteOutput xs n r m) := by
  let u := fun t => (∑ i, L t i) * ∑ j, B t j
  have left t := normalize_law (L t) hm (hl t)
  have right t := normalize_law (B t) hm (hb t)
  have tot : ∑ t, u t = 1 := by
    have e : (∑ o, noiseProb (E o)) = 1 := by
      have z := (direct (fun _ => white) (fun _ => white_pos)).2
      simp only [white_trace,prod_const_one] at z
      exact z
    simpa only [Fintype.sum_prod_type,fac,← mul_sum,← sum_mul,u] using e
  refine ⟨⟨E,direct,transpose,fun t => law (L t),fun t => law (B t),u,v,
    fun t => (left t).1,fun t => (right t).1,?_,hv,fun t => (left t).2.1,
    fun t => (right t).2.1,tot,sv,?_,close⟩⟩
  · exact fun t => mul_nonneg (sum_nonneg fun i _ => hl t i) (sum_nonneg fun i _ => hb t i)
  intro t i j
  rw [fac]
  dsimp only [u]
  conv_lhs =>
    rw [← (left t).2.2 i,← (right t).2.2 j]
  ring


/-- Conditions on individual outcome operators before constructing a
binary test. Local response weights need not have positive row sums. -/
structure PublicOutput (xs : List (Step (2*k))) (n r m : ℕ) where
  E : OutcomeMap xs n r m
  complete : ∀ z, (∑ o, E o z) = ∏ j, diagEntry (z j)
  nonneg : ∀ M : Fin n → Slot xs → ℝ, (∀ j, positive (M j)) →
    ∀ o, 0 ≤ contract (E o) M
  ppt : ∀ M : Fin n → Slot xs → ℝ, (∀ j, positive (M j)) →
    ∀ o, 0 ≤ contract (E o) (transList bob M)
  L : Fin r → Fin m → (Fin n → AI xs) → ℝ
  B : Fin r → Fin m → (Fin n → BI xs) → ℝ
  hl : ∀ t x a, 0 ≤ L t x a
  hb : ∀ t y b, 0 ≤ B t y b
  diagonalLaw : ∀ t x y a b,
    E (t,x,y) (fun j => diagonal (a j) (b j)) = L t x a * B t y b
  v : Fin r → ℝ
  hv : ∀ t, 0 ≤ v t
  sv : ∑ t, v t = 1
  close : ∑ o, |prob (E o) - idealLaw v o| ≤ 1/4

theorem public_reduction (P : PublicOutput xs n r m) (hm : 0 < (m:ℝ)) :
    Nonempty (FiniteOutput xs n r m) := by
  have d := rule_of_complete P.E id (fun _ => rfl) P.complete P.nonneg
  have b := rule_of_complete P.E bob diag_invariant P.complete P.ppt
  refine normalize_paths P.E hm d b P.v P.hv P.sv P.close
    (fun t x => (1/dimN xs)^n * ∑ a, P.L t x a) (fun t y => ∑ a, P.B t y a)
    ?_ ?_ (factor_noise _ _ _ P.diagonalLaw)
  · exact fun t x => mul_nonneg (pow_nonneg (div_nonneg zero_le_one (dimN_pos xs).le) n)
      (sum_nonneg fun a _ => P.hl t x a)
  · exact fun t y => sum_nonneg fun a _ => P.hb t y a

def PublicRate (xs : List (Step (2*k))) (R : ℝ) : Prop :=
  ∀ s < R, ∀ N : ℕ, ∃ n ≥ N, ∃ r m : ℕ, 0 < (m:ℝ) ∧ n*s ≤ log m ∧
    Nonempty (PublicOutput xs n r m)

theorem public_converse (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ R, PublicRate xs R → R ≤ U (qdim k) θ := by
  obtain ⟨ys,len,valid,h⟩ := output_converse k θ ht ht'
  refine ⟨ys,len,valid,?_⟩
  intro R H
  apply h
  intro s hs N
  obtain ⟨j,hj,t,l,hl,rate,⟨P⟩⟩ := H s hs N
  exact ⟨j,hj,t,l,hl,rate,public_reduction P hl⟩
end Diagonal


section Recovery
variable {r k : ℕ}

theorem unique_label (xs : List (Step r)) (pick : Step r → Col r)
    (a h l : Col r) (b : Fin xs.length → Bool)
    (hh : ∀ j, condSign xs pick a h b j = 1) (hl : ∀ j, condSign xs pick a l b j = 1) :
    h = l := by
  funext j
  have p := hh j
  have q := hl j
  unfold condSign at p q
  cases x : h j <;> cases y : l j <;> try rfl
  all_goals rw [x] at p; rw [y] at q; simp [signBit] at p q; linarith

theorem select_disjoint (xs : List (Step r)) (L : Bits → Bits) (pick : Step r → Col r)
    (a h l : Col r) (hne : h ≠ l) (x y : Space xs) :
    mm (selectP xs L pick a h) (selectP xs L pick a l) x y = 0 := by
  unfold selectP
  rw [mix_mul]
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro c _
  unfold mm
  rw [joint_mul]
  by_cases bc : b=c
  · subst c
    by_cases hh : ∀ j, condSign xs pick a h b j = 1
    · have hl : ¬∀ j, condSign xs pick a l b j = 1 := fun hl => hne (unique_label xs pick a h l b hh hl)
      simp [hl]
    · simp [hh]
  · simp [bc]

def branchOf (f : Bool) : Branch := if f then .column else .row

theorem shield_read (xs : List (Step r)) (f : Bool) (a b h l : Col r) (i : Space xs) :
    mm (shield xs (branchOf f) a b h) (shield xs (branchOf f) a b l) i i =
    if h=l then shield xs (branchOf f) a b h i i else 0 := by
  by_cases e : h=l
  · subst l
    rw [if_pos rfl]
    cases f
    · exact congrFun (congrFun (select_proj xs L₀ Prod.fst a h).2 i) i
    · exact congrFun (congrFun (select_proj xs L₁ Prod.snd b h).2 i) i
  rw [if_neg e]
  cases f
  · exact select_disjoint xs L₀ Prod.fst a h l e i i
  · exact select_disjoint xs L₁ Prod.snd b h l e i i

/-- Output matrix on the Bell systems, conditional on a measured label,
with its probability still included. -/
def branchOut (xs : List (Step (2*k))) (f : Bool) (h : Col (2*k))
    (x y : BellSpace k) :=
  ∑ i, ∑ a, ∑ b, ∑ j, shield xs (branchOf f) a b h i j *
    density xs (branchOf f) a b x y j i

theorem branch_block (xs : List (Step (2*k))) (f : Bool) (h : Col (2*k))
    (x y : BellSpace k) (i : Space xs) (a b : Col (2*k)) :
    (∑ j, shield xs (branchOf f) a b h i j * density xs (branchOf f) a b x y j i) =
      amp h x * amp h y * shield xs (branchOf f) a b h i i / (qdim k * dimD xs) := by
  simp only [density,← mul_div_assoc,mul_sum,← sum_div]
  congr 1
  rw [sum_comm]
  have e (l : Col (2*k)) : (∑ j, shield xs (branchOf f) a b h i j *
      (amp l x * amp l y * shield xs (branchOf f) a b l j i)) =
      amp l x * amp l y * mm (shield xs (branchOf f) a b h)
        (shield xs (branchOf f) a b l) i i := by
    rw [mm,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp [e,shield_read,mul_ite]

theorem branch_out_eq (xs : List (Step (2*k))) (f : Bool) (h : Col (2*k))
    (x y : BellSpace k) :
    branchOut xs f h x y = amp h x * amp h y / (qdim k * qdim (2*k)) := by
  simp only [branchOut,branch_block,← sum_div,← mul_sum,shield_sum,
    sum_const,card_univ,nsmul_eq_mul,space_card]
  unfold dimD qdim
  field_simp
  ring


def corrected (xs : List (Step (2*k))) (f : Bool) (x y : BellSpace k) :=
  ∑ h : Col (2*k), pauliSign h x.2 * pauliSign h y.2 *
    branchOut xs f h (x.1,pauliP h x.2) (y.1,pauliP h y.2)

def phi (x y : BellSpace k) : ℝ :=
  if x.1=x.2 ∧ y.1=y.2 then 1/qdim k else 0

theorem correct_amp (h : Col (2*k)) (x : BellSpace k) :
    pauliSign h x.2 * amp h (x.1,pauliP h x.2) = if x.1=x.2 then 1 else 0 := by
  simp only [amp,bellAmp,Equiv.apply_eq_iff_eq]
  by_cases he : x.1=x.2
  · rw [if_pos he,if_pos he,he,← sq,← sq_abs,pauli_abs,one_pow]
  · simp [he]

theorem recovered (xs : List (Step (2*k))) (f : Bool) (x y : BellSpace k) :
    corrected xs f x y = phi x y := by
  have e (h : Col (2*k)) : pauliSign h x.2 * pauliSign h y.2 *
      branchOut xs f h (x.1,pauliP h x.2) (y.1,pauliP h y.2) =
      phi x y / qdim (2*k) := by
    rw [branch_out_eq,← mul_div_assoc,mul_mul_mul_comm,correct_amp,correct_amp]
    unfold phi
    by_cases a : x.1=x.2 <;> by_cases b : y.1=y.2 <;> simp [a,b,div_div,div_eq_mul_inv,mul_comm]
  unfold corrected
  simp only [e,sum_const,card_univ,nsmul_eq_mul,col_card]
  exact mul_div_cancel₀ _ (qpos _).ne'

theorem flagged_recovery (xs : List (Step (2*k))) (x y : BellSpace k) :
    (∑ f : Bool, corrected xs f x y / 2) = phi x y := by
  rw [Fintype.sum_bool,recovered,recovered]; ring

/-- A rate gap for the explicit readout and the public-output class.
The operational identification of the two sides is a separate task. -/
theorem public_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
    (∀ f x y, corrected xs f x y = phi x y) ∧
    ∀ R, PublicRate xs R → C < k - R / log 2 := by
  obtain ⟨θ,h,h',K,H⟩ := fraction_upper (1/4) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*C)
  let k := K+m+1
  obtain ⟨xs,_,valid,b⟩ := public_converse k θ h (by linarith)
  refine ⟨k,xs,valid,recovered xs,?_⟩
  intro R hr
  have le : R ≤ U ((2:ℝ)^k) θ := b R hr
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have q := H k (by dsimp [k]; omega) _ le
  have hk : (m:ℝ) ≤ k := Nat.cast_le.mpr (by dsimp [k]; omega)
  apply lt_of_mul_lt_mul_right _ hl.le
  rw [sub_mul,div_mul_cancel₀ _ hl.ne']
  linarith only [q,mul_lt_mul_of_pos_right (hm.trans_le hk) hl]
end Recovery


section Gram
variable {J : Type} [Fintype J] [DecidableEq J]
def delta (i j : J) : ℝ := if i=j then 1 else 0

theorem shift_q (M : Mat J) (h : SymmM M) (p : J) (t : ℝ) (v : J → ℝ) :
    qform M (fun i => v i + t*delta p i) =
    qform M v + 2*t*(∑ i, M p i*v i) + t^2*M p p := by
  have e (i j : J) :
      M i j*(v i+t*delta p i)*(v j+t*delta p j) =
      M i j*v i*v j + t*(delta p j*(M i j*v i)) +
      t*(delta p i*(M i j*v j)) + t^2*(delta p i*(delta p j*M i j)) := by ring
  have a (i : J) : M i p = M p i := h _ _
  simp only [qform,e,sum_add_distrib,← mul_sum]
  simp [delta,ite_mul,← mul_sum,a]
  ring

theorem delta_q (M : Mat J) (p : J) : qform M (delta p) = M p p := by
  simp [qform,delta,mul_ite]

theorem pivot_psd (M : Mat J) (h : SymmM M) (hp : ∀ v, 0 ≤ qform M v)
    (p : J) (a : 0 < M p p) (v : J → ℝ) :
    0 ≤ qform (fun i j => M i j - (M p p)⁻¹*(M p i*M p j)) v := by
  let b := ∑ i, M p i*v i
  have t := hp (fun i => v i + (-b/M p p)*delta p i)
  rw [shift_q M h p (-b/M p p) v] at t
  have e : qform (fun i j => M i j - (M p p)⁻¹*(M p i*M p j)) v =
      qform M v - (M p p)⁻¹ * (b*b) := by
    dsimp only [qform,b]
    simp only [sub_mul,sum_sub_distrib]
    congr 1
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [e]
  change 0 ≤ qform M v + 2*(-b/M p p)*b + (-b/M p p)^2*M p p at t
  convert t using 1
  field_simp
  ring

theorem gram_ind (S : Finset J) (M : Mat J) (h : SymmM M)
    (hp : ∀ v, 0 ≤ qform M v) (hs : ∀ i ∉ S, M i i = 0) :
    ∃ (c : J → ℝ) (f : J → J → ℝ), (∀ p, 0 ≤ c p) ∧
      ∀ i j, M i j = ∑ p ∈ S, c p * (f p i * f p j) := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    have diag (i : J) : 0 ≤ M i i := by simpa only [delta_q] using hp (delta i)
    by_cases ex : ∃ p, 0 < M p p
    · obtain ⟨p,a⟩ := ex
      have mem : p ∈ S := by by_contra e; exact a.ne' (hs _ e)
      let B := fun i j => M i j - (M p p)⁻¹*(M p i*M p j)
      have sym : SymmM B := by intro i j; dsimp only [B]; rw [h i j,mul_comm (M p i)]
      have hb := pivot_psd M h hp p a
      have z (i : J) (hi : i ∉ S.erase p) : B i i = 0 := by
        by_cases e : i=p
        · subst i; dsimp only [B]; field_simp
        have m : i ∉ S := fun q => hi (mem_erase.mpr ⟨e,q⟩)
        have le : 0 ≤ B i i := by rw [← delta_q B i]; exact hb _
        exact le_antisymm (by
          dsimp only [B]; rw [hs _ m]
          exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr a.le) (mul_self_nonneg _))) le
      obtain ⟨c,f,hc,H⟩ := ih _ (erase_ssubset mem) B sym hb z
      refine ⟨fun j => if j=p then (M p p)⁻¹ else c j,
        fun j => if j=p then M p else f j,?_,?_⟩
      · intro j; dsimp only; split
        · exact inv_nonneg.mpr a.le
        · exact hc _
      intro i j
      rw [← sum_erase_add _ _ mem]
      have eq : (∑ x ∈ S.erase p, (if x=p then (M p p)⁻¹ else c x) *
          ((if x=p then M p else f x) i * (if x=p then M p else f x) j)) = B i j := by
        rw [H]
        apply sum_congr rfl
        intro x hx; simp [(mem_erase.mp hx).1]
      rw [eq]; simp only [if_pos rfl]
      exact (sub_add_cancel _ _).symm
    · push_neg at ex
      have z (i : J) := le_antisymm (ex i) (diag i)
      refine ⟨fun _ => 0,fun _ _ => 0,fun _ => le_rfl,?_⟩
      intro i j
      have e (t : ℝ) := hp (fun l => delta j l + t*delta i l)
      have g (t : ℝ) : 0 ≤ 2*t*M i j := by
        have b := e t
        rw [shift_q M h i t (delta j),delta_q,z,z] at b
        simpa [delta,mul_ite] using b
      simp
      linarith only [g 1,g (-1)]
end Gram


section PureTest
variable {k n : ℕ} {xs : List (Step (2*k))}
abbrev Ket (xs : List (Step (2*k))) := BellSpace k × Space xs

def sliceM (M : Slot xs → ℝ) (a b : Col (2*k)) : Mat (Ket xs) :=
  fun x y => M (a,b,x.1,y.1,x.2,y.2)

theorem slice_positive (M : Slot xs → ℝ) (hp : positive M)
    (a b : Col (2*k)) (v : Ket xs → ℝ) : 0 ≤ qform (sliceM M a b) v := by
  let u : V xs := fun c d x i => if c=a ∧ d=b then v (x,i) else 0
  have e (c d : Col (2*k)) :
      (∑ x, ∑ y, bil (unpack M c d x y) (u c d x) (u c d y)) =
        if c=a ∧ d=b then qform (sliceM M a b) v else 0 := by
    by_cases h : c=a ∧ d=b
    · obtain ⟨rfl,rfl⟩ := h
      simp only [qform,Fintype.sum_prod_type (α₁ := BellSpace k),bil,u,if_true,and_self,
        sliceM,unpack]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    · simp only [u,if_neg h,bil,mul_zero,sum_const_zero]
  have h := hp.2 u
  simp only [value,evalB,e,ite_and,sum_ite_irrel,sum_const_zero] at h
  simpa using h

def rankOne (v : V xs) : Slot xs → ℝ :=
  fun ⟨a,b,x,y,i,j⟩ => v a b x i * v a b y j

set_option synthInstance.maxSize 4096 in
theorem slot_gram (M : Slot xs → ℝ) (hp : positive M) :
    ∃ f : Ket xs → V xs, ∀ i, M i = ∑ p, rankOne (f p) i := by
  have g (a b : Col (2*k)) := gram_ind univ (sliceM M a b)
    (fun x y => (hp.1 (a,b,x.1,y.1,x.2,y.2)).symm)
    (slice_positive M hp a b) (by simp)
  choose c f h e using g
  refine ⟨fun p a b x i => √(c a b p) * f a b p (x,i),?_⟩
  rintro ⟨a,b,x,y,i,j⟩
  change sliceM M a b (x,i) (y,j) = _
  rw [e]
  apply sum_congr rfl
  intro p _
  dsimp only [rankOne]
  rw [mul_mul_mul_comm (√(c a b p)),Real.mul_self_sqrt (h a b p)]

theorem pure_extension (Q : (Fin n → Slot xs) → ℝ) (S : Slot xs → Slot xs)
    (h : ∀ u : Fin n → V xs, 0 ≤ contract Q (fun j i => rankOne (u j) (S i)))
    (M : Fin n → Slot xs → ℝ) (p : ∀ j, positive (M j)) :
    0 ≤ contract Q (transList S M) := by
  choose f e using fun j => slot_gram (M j) (p j)
  have eq : transList S M =
      fun j i => ∑ a, (1:ℝ)*rankOne (f j a) (S i) := by
    funext j i
    simp only [transList,one_mul,e]
  rw [eq,expand_contract Q (fun j a i => rankOne (f j a) (S i)) (fun _ _ => 1)]
  simp only [prod_const_one,one_mul]
  exact sum_nonneg fun a _ => h (fun j => f j (a j))


abbrev Reg (k : ℕ) := Col (2*k) × Col (2*k)
abbrev Many (xs : List (Step (2*k))) (n : ℕ) := Fin n → Slot xs
abbrev Bundle (xs : List (Step (2*k))) (n : ℕ) :=
  (Fin n → Reg k) × (Fin n → Ket xs) × (Fin n → Ket xs)

def packSlots (xs : List (Step (2*k))) (n : ℕ) : Bundle xs n ≃ Many xs n where
  toFun p j := ((p.1 j).1,(p.1 j).2,(p.2.1 j).1,(p.2.2 j).1,(p.2.1 j).2,(p.2.2 j).2)
  invFun z := (fun j => ((z j).1,(z j).2.1),
    fun j => ((z j).2.2.1,(z j).2.2.2.2.1),fun j => ((z j).2.2.2.1,(z j).2.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def sideA : Slot xs → AI xs :=
  fun ⟨a,b,x,_,i,_⟩ => (a,b,x.1,fun j => (i j).1)
def sideB : Slot xs → BI xs :=
  fun ⟨_,_,x,_,i,_⟩ => (x.2,fun j => (i j).2)

def firstA (z : Many xs n) := fun i => sideA (z i)
def firstB (z : Many xs n) := fun i => sideB (z i)
def swapAll (z : Many xs n) := fun i => reverseSlot (z i)
def bobAll (z : Many xs n) := fun i => bob (z i)

def realSquare (f : (Fin n → AI xs) → (Fin n → BI xs) → ℝ) (z : Many xs n) :=
  f (firstA z) (firstB z) * f (firstA (swapAll z)) (firstB (swapAll z))

set_option synthInstance.maxSize 4096 in
theorem realSquare_pos (f : (Fin n → AI xs) → (Fin n → BI xs) → ℝ)
    (u : Fin n → V xs) :
    0 ≤ contract (realSquare f) (fun j => rankOne (u j)) := by
  unfold contract
  rw [← Equiv.sum_comp (packSlots xs n) (fun z => realSquare f z * ∏ j, rankOne (u j) (z j)),
    Fintype.sum_prod_type]
  apply sum_nonneg
  intro a _
  let v := fun x : Fin n → Ket xs => f
    (fun j => ((a j).1,(a j).2,(x j).1.1,fun l => ((x j).2 l).1))
    (fun j => ((x j).1.2,fun l => ((x j).2 l).2)) *
    ∏ j, u j (a j).1 (a j).2 (x j).1 (x j).2
  rw [Fintype.sum_prod_type]
  have eq (x y : Fin n → Ket xs) :
      realSquare f (packSlots xs n (a,x,y)) *
        (∏ j, rankOne (u j) (packSlots xs n (a,x,y) j)) = v x * v y := by
    dsimp only [packSlots,Equiv.coe_fn_mk,rankOne,realSquare,firstA,firstB,swapAll,
      sideA,sideB,reverseSlot,v]
    rw [prod_mul_distrib,mul_mul_mul_comm]
    rfl
  simp only [eq,← mul_sum,← sum_mul]
  exact mul_self_nonneg _

set_option synthInstance.maxSize 4096 in
theorem move_bob (Q : Many xs n → ℝ) (M : Fin n → Slot xs → ℝ) :
    contract Q (transList bob M) = contract (fun z => Q (bobAll z)) M := by
  have e : Function.Involutive (bobAll (xs := xs) (n := n)) := by intro z; rfl
  let p : Many xs n ≃ Many xs n := ⟨bobAll,bobAll,e,e⟩
  unfold contract
  conv_lhs => rw [← Equiv.sum_comp p (fun z => Q z * ∏ j, transList bob M j (z j))]
  rfl


abbrev AVec (xs : List (Step (2*k))) (n : ℕ) := (Fin n → AI xs) → ℝ × ℝ
abbrev BVec (xs : List (Step (2*k))) (n : ℕ) := (Fin n → BI xs) → ℝ × ℝ

def pureLeaf (a : AVec xs n) (b : BVec xs n) (z : Many xs n) :=
  realSquare (fun x y => (a x).1 * (b y).1 - (a x).2 * (b y).2) z +
  realSquare (fun x y => (a x).1 * (b y).2 + (a x).2 * (b y).1) z

def conjVec (b : BVec xs n) : BVec xs n := fun y => ((b y).1,-(b y).2)

theorem leaf_bob (a : AVec xs n) (b : BVec xs n) (z : Many xs n) :
    pureLeaf a b (bobAll z) = pureLeaf a (conjVec b) z := by
  have a₁ : firstA (bobAll z) = firstA z := rfl
  have a₂ : firstA (swapAll (bobAll z)) = firstA (swapAll z) := rfl
  have b₁ : firstB (bobAll z) = firstB (swapAll z) := rfl
  have b₂ : firstB (swapAll (bobAll z)) = firstB z := rfl
  simp only [pureLeaf,realSquare,a₁,a₂,b₁,b₂,conjVec]
  ring

def mag2 (x : ℝ × ℝ) := x.1^2 + x.2^2

theorem leaf_diag (a : AVec xs n) (b : BVec xs n)
    (x : Fin n → AI xs) (y : Fin n → BI xs) :
    pureLeaf a b (fun j => diagonal (x j) (y j)) = mag2 (a x) * mag2 (b y) := by
  let z := fun j => diagonal (x j) (y j)
  have e : swapAll z = z := rfl
  have u : firstA z = x := rfl
  have v : firstB z = y := rfl
  change pureLeaf a b z = _
  simp only [pureLeaf,realSquare,e,u,v,mag2]
  ring

theorem leaf_positive (a : AVec xs n) (b : BVec xs n)
    (M : Fin n → Slot xs → ℝ) (h : ∀ j, positive (M j)) :
    0 ≤ contract (pureLeaf a b) M := by
  refine pure_extension (pureLeaf a b) id ?_ M h
  intro u
  change 0 ≤ contract (pureLeaf a b) (fun j => rankOne (u j))
  have add (X Y : Many xs n → ℝ) :
      contract (fun z => X z + Y z) (fun j => rankOne (u j)) =
      contract X (fun j => rankOne (u j)) + contract Y (fun j => rankOne (u j)) := by
    simp only [contract,add_mul,sum_add_distrib]
  unfold pureLeaf
  rw [add]
  exact add_nonneg (realSquare_pos _ _) (realSquare_pos _ _)

variable {r m : ℕ}

def leafFamily {p q : ℕ} (L : Fin r → Fin m → Fin p → AVec xs n)
    (B : Fin r → Fin m → Fin q → BVec xs n) : OutcomeMap xs n r m :=
  fun o z => ∑ i, ∑ j, pureLeaf (L o.1 o.2.1 i) (B o.1 o.2.2 j) z

set_option synthInstance.maxSize 4096 in
theorem leaf_family_pos {p q : ℕ} (L : Fin r → Fin m → Fin p → AVec xs n)
    (B : Fin r → Fin m → Fin q → BVec xs n) (M : Fin n → Slot xs → ℝ)
    (h : ∀ j, positive (M j)) (o : Outcomes r m) :
    0 ≤ contract (leafFamily L B o) M := by
  simp only [contract,leafFamily,sum_mul]
  rw [sum_comm]
  apply sum_nonneg
  intro i _
  rw [sum_comm]
  exact sum_nonneg fun j _ => leaf_positive _ _ M h


/-- Finite public transcripts with a local Kraus family for each
party's private output. The only conditions are normalization and
classical total variation distance from an ideal public key law. -/
structure LocalOutput (xs : List (Step (2*k))) (n r m : ℕ) where
  p : ℕ
  q : ℕ
  L : Fin r → Fin m → Fin p → AVec xs n
  B : Fin r → Fin m → Fin q → BVec xs n
  complete : ∀ z, (∑ o, leafFamily L B o z) = ∏ j, diagEntry (z j)
  v : Fin r → ℝ
  hv : ∀ t, 0 ≤ v t
  sv : ∑ t, v t = 1
  close : ∑ o, |prob (leafFamily L B o) - idealLaw v o| ≤ 1/4

theorem local_public (P : LocalOutput xs n r m) : Nonempty (PublicOutput xs n r m) := by
  refine ⟨⟨leafFamily P.L P.B,P.complete,leaf_family_pos P.L P.B,?_,
    (fun t x a => ∑ i, mag2 (P.L t x i a)), (fun t y b => ∑ j, mag2 (P.B t y j b)),
    ?_,?_,?_,P.v,P.hv,P.sv,P.close⟩⟩
  · intro M h o
    rw [move_bob]
    simp only [leafFamily,leaf_bob]
    exact leaf_family_pos P.L (fun t y j => conjVec (P.B t y j)) M h o
  · exact fun _ _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact fun _ _ _ => sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro t x y a b
    simp only [leafFamily,leaf_diag,← mul_sum,← sum_mul]

def LocalRate (xs : List (Step (2*k))) (R : ℝ) : Prop :=
  ∀ s < R, ∀ N : ℕ, ∃ n ≥ N, ∃ r m : ℕ, 0 < (m:ℝ) ∧ n*s ≤ log m ∧
    Nonempty (LocalOutput xs n r m)

theorem local_rate_public {R : ℝ} (h : LocalRate xs R) : PublicRate xs R := by
  intro s hs N
  obtain ⟨j,hj,t,l,hl,rate,⟨P⟩⟩ := h s hs N
  exact ⟨j,hj,t,l,hl,rate,local_public P⟩

theorem local_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
    (∀ x y, (∑ f : Bool, corrected xs f x y / 2) = phi x y) ∧
    ∀ R, LocalRate xs R → C < k - R / log 2 := by
  obtain ⟨d,ys,h,_,b⟩ := public_gap C
  exact ⟨d,ys,h,flagged_recovery ys,fun _ r => b _ (local_rate_public r)⟩
end PureTest


/- Local readout circuit on a six-qubit site. With row index x, the
imaginary observable below is -Y for the doubly active case. -/
def bitEntry (u x y : Bool) : ℝ := if xor x y = u then 1 else 0
def localObs (u r x y : Bool) : ℂ :=
  (if u && r then Complex.I else 1) *
  (if r then (signBit x : ℂ) else 1) * (bitEntry u x y : ℂ)

theorem local_hermitian (u r x y : Bool) :
    (starRingEnd ℂ) (localObs u r x y) = localObs u r y x := by
  cases u <;> cases r <;> cases x <;> cases y <;>
    norm_num [localObs,bitEntry,signBit,Complex.conj_I]

theorem local_unit (u r x y : Bool) :
    (∑ z, localObs u r x z * localObs u r z y) = if x=y then 1 else 0 := by
  cases u <;> cases r <;> cases x <;> cases y <;>
    norm_num [localObs,bitEntry,signBit,Fintype.sum_bool,Complex.I_mul_I]

def pairBit (u a b c d : Bool) := bitEntry u a c * bitEntry u b d
def compared (u r a b c d : Bool) :=
  (if r then signBit (xor a b) else 1) * pairBit u a b c d

theorem local_compare (u r a b c d : Bool) :
    (compared u r a b c d : ℂ) =
    (if u && r then (-1:ℂ) else 1) * (localObs u r a c * localObs u r b d) := by
  have e : signBit (xor a b) = signBit a * signBit b := by
    cases a <;> cases b <;> norm_num [signBit]
  cases u <;> cases r <;> simp [localObs,compared,pairBit,e] <;>
    ring_nf
  simp [Complex.I_sq]

def compareX (r a b c d : Bool) :=
  (pairBit false a b c d + signBit r * pairBit true a b c d)/2

theorem read_middle (u a b c d e f g h : Bool) :
    (∑ r, compareX r e f g h * compared u r a b c d) =
      pairBit u a b c d * pairBit (xor a b) e f g h := by
  rw [Fintype.sum_bool]
  unfold compareX compared
  cases xor a b <;> simp [signBit] <;> ring

theorem shift_entry (L : Bits → Bits) (a b c d : Bits) :
    kmat (perm L) (a,b) (c,d) =
      if bx a c = L (bx a b) ∧ bx b d = L (bx a b) then 1 else 0 := by
  have e : bx a b = bx c d ↔ bx a c = bx b d := by
    constructor
    · intro q
      rw [← bx_swap b a c,bx_comm b a,q,bx_comm b c,bx_comm (bx c d),bx_swap]
    · intro q
      rw [← bx_swap c a b,bx_comm c a,q,bx_comm c b,bx_comm (bx b d),bx_swap]
  simp only [kmat,entry,perm]
  by_cases h : bx a b = bx c d
  · simp [h,e.mp h]
  · have q : ¬(bx a c = L (bx a b) ∧ bx b d = L (bx a b)) :=
      fun z => h (e.mpr (z.1.trans z.2.symm))
    simp [h,q]


theorem shift_product (L : Bits → Bits) (a b c d : Bits) :
    let z := L (bx a b)
    kmat (perm L) (a,b) (c,d) =
      pairBit z.1 a.1 b.1 c.1 d.1 *
      pairBit z.2.1 a.2.1 b.2.1 c.2.1 d.2.1 *
      pairBit z.2.2 a.2.2 b.2.2 c.2.2 d.2.2 := by
  rw [shift_entry]
  simp only [pairBit,bitEntry,bx,Prod.mk.injEq,ite_mul,mul_ite,
    one_mul,mul_zero,zero_mul,← ite_and]
  simp [Prod.ext_iff,and_assoc,and_left_comm,and_comm]

def rowCircuit (a b c d : Bits) :=
  pairBit false a.1 b.1 c.1 d.1 *
    ∑ r, compareX r a.2.2 b.2.2 c.2.2 d.2.2 *
      compared (xor a.1 b.1) r a.2.1 b.2.1 c.2.1 d.2.1

def columnCircuit (a b c d : Bits) :=
  compared (xor a.2.2 b.2.2) false a.1 b.1 c.1 d.1 *
    pairBit false a.2.1 b.2.1 c.2.1 d.2.1 * pairBit false a.2.2 b.2.2 c.2.2 d.2.2

theorem read_row (a b c d : Bits) :
    rowCircuit a b c d = kmat (perm L₀) (a,b) (c,d) := by
  rw [rowCircuit,read_middle,shift_product]
  simp [L₀,bx,mul_assoc]

theorem read_column (a b c d : Bits) :
    columnCircuit a b c d = kmat (perm L₁) (a,b) (c,d) := by
  rw [columnCircuit,shift_product]
  simp [L₁,bx,compared]

/-- PVM of the local Hermitian involution, with outcome bit t. -/
def localP (u r t x y : Bool) : ℂ :=
  ((if x=y then 1 else 0) + (signBit t : ℂ)*localObs u r x y)/2

theorem local_pvm (u r t s x y : Bool) :
    (∑ z, localP u r t x z * localP u r s z y) =
      if t=s then localP u r t x y else 0 := by
  have e (z) : localP u r t x z * localP u r s z y =
      ((if x=z then (1:ℂ) else 0)*(if z=y then 1 else 0) +
      signBit s * ((if x=z then (1:ℂ) else 0)*localObs u r z y) +
      signBit t * (localObs u r x z * (if z=y then (1:ℂ) else 0)) +
      signBit t * (signBit s : ℂ) * (localObs u r x z * localObs u r z y))/4 := by
    unfold localP; ring
  simp only [e,← sum_div,sum_add_distrib,← mul_sum,local_unit]
  have f (g : Bool → ℂ) : (∑ z, (if x=z then (1:ℂ) else 0) * g z) = g x := by
    simp [ite_mul]
  have h (g : Bool → ℂ) : (∑ z, g z * (if z=y then (1:ℂ) else 0)) = g y := by
    simp [mul_ite]
  rw [f (fun z => if z=y then 1 else 0),f (fun z => localObs u r z y),h (localObs u r x)]
  cases t <;> cases s <;> by_cases q : x=y <;> simp [signBit,localP,q] <;> ring

theorem local_complete (u r x y : Bool) :
    ∑ t, localP u r t x y = if x=y then 1 else 0 := by
  rw [Fintype.sum_bool]
  simp [localP,signBit]
  ring


theorem localP_star (u r t x y : Bool) :
    (starRingEnd ℂ) (localP u r t x y) = localP u r t y x := by
  norm_num [localP,local_hermitian,eq_comm]
  rw [show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]

def pairP (u r t a b c d : Bool) :=
  (pairBit false a b c d + signBit t * compared u r a b c d)/2

theorem pairP_local (u r t a b c d : Bool) :
    (pairP u r t a b c d : ℂ) =
      ∑ x : Bool, localP u r x a c * localP u r (xor x (xor t (u && r))) b d := by
  have iden (i j : Bool) : (bitEntry false i j : ℂ) = if i=j then 1 else 0 := by
    cases i <;> cases j <;> simp [bitEntry]
  have h : (pairBit false a b c d : ℂ) =
      (if a=c then 1 else 0) * (if b=d then 1 else 0) := by
    simp only [pairBit,Complex.ofReal_mul,iden]
  simp only [pairP,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,local_compare,h,Fintype.sum_bool,localP]
  cases t <;> cases (u && r) <;>
    simp only [signBit,if_true,Bool.false_eq_true,if_false,Bool.xor_true,Bool.xor_false,
      Bool.not_true,Bool.not_false,Complex.ofReal_neg,Complex.ofReal_one] <;> ring

theorem x_readout (r a b c d : Bool) :
    compareX r a b c d = pairP true false r a b c d := by
  simp [compareX,pairP,compared]

theorem id_pair (a b c d : Bits) :
    Idmat (a,b) (c,d) = pairBit false a.1 b.1 c.1 d.1 *
      pairBit false a.2.1 b.2.1 c.2.1 d.2.1 *
      pairBit false a.2.2 b.2.2 c.2.2 d.2.2 := by
  rw [← k_eye]
  exact shift_product (fun _ => (false,false,false)) a b c d

theorem row_projector_local (t : Bool) (a b c d : Bits) :
    projector L₀ t (a,b) (c,d) =
    pairBit false a.1 b.1 c.1 d.1 *
      ∑ r, pairP true false r a.2.2 b.2.2 c.2.2 d.2.2 *
        pairP (xor a.1 b.1) r t a.2.1 b.2.1 c.2.1 d.2.1 := by
  rw [projector,← read_row,id_pair,rowCircuit]
  simp only [← x_readout,Fintype.sum_bool]
  unfold pairP compareX
  simp only [signBit,if_true,Bool.false_eq_true,if_false]
  ring

theorem col_projector_local (t : Bool) (a b c d : Bits) :
    projector L₁ t (a,b) (c,d) =
    pairP (xor a.2.2 b.2.2) false t a.1 b.1 c.1 d.1 *
      pairBit false a.2.1 b.2.1 c.2.1 d.2.1 *
      pairBit false a.2.2 b.2.2 c.2.2 d.2.2 := by
  rw [projector,← read_column,id_pair,columnCircuit,pairP]
  ring


/- A finite tree of public messages in the Heisenberg picture. At a
public split exactly one party refines its current local effect. The
terminal private outcomes are finite sums of rank-one local effects. -/
section PublicTree
set_option synthInstance.maxSize 4096
variable {k n r m p q : ℕ} {xs : List (Step (2*k))}

abbrev Loc (A : Type) := A → A → ℂ
def identLoc {A : Type} [DecidableEq A] : Loc A := fun x y => if x=y then 1 else 0
def outerLoc {A : Type} (f : A → ℝ × ℝ) : Loc A :=
  fun x y => ((f x).1 + (f x).2 * Complex.I) *
    ((f y).1 - (f y).2 * Complex.I)
def finishLoc {A : Type} (f : Fin m → Fin p → A → ℝ × ℝ) : Loc A :=
  fun x y => ∑ i, ∑ j, outerLoc (f i j) x y

def together (L : Loc (Fin n → AI xs)) (B : Loc (Fin n → BI xs))
    (z : Many xs n) :=
  (L (firstA z) (firstA (swapAll z)) * B (firstB z) (firstB (swapAll z))).re

theorem together_outer (a : AVec xs n) (b : BVec xs n) (z : Many xs n) :
    together (outerLoc a) (outerLoc b) z = pureLeaf a b z := by
  simp [together,outerLoc,pureLeaf,realSquare,Complex.mul_re,Complex.mul_im]
  ring

theorem together_finish (L : Fin r → Fin m → Fin p → AVec xs n)
    (B : Fin r → Fin m → Fin q → BVec xs n) (t : Fin r) (z : Many xs n) :
    together (finishLoc (L t)) (finishLoc (B t)) z =
      ∑ i, ∑ j, leafFamily L B (t,i,j) z := by
  simp only [together,finishLoc,sum_mul]
  simp only [mul_sum,Complex.re_sum,leafFamily]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  exact together_outer _ _ _

inductive MessageTree (L : Fin r → Fin m → Fin p → AVec xs n)
    (B : Fin r → Fin m → Fin q → BVec xs n) :
    Loc (Fin n → AI xs) → Loc (Fin n → BI xs) → Finset (Fin r) → Prop
  | done (t : Fin r) : MessageTree L B (finishLoc (L t)) (finishLoc (B t)) {t}
  | alice {X Y Z S T} (a : MessageTree L B X Z S) (b : MessageTree L B Y Z T)
      (h : Disjoint S T) : MessageTree L B (X+Y) Z (S ∪ T)
  | bob {X Y Z S T} (a : MessageTree L B X Y S) (b : MessageTree L B X Z T)
      (h : Disjoint S T) : MessageTree L B X (Y+Z) (S ∪ T)

theorem messages_sum {L : Fin r → Fin m → Fin p → AVec xs n}
    {B : Fin r → Fin m → Fin q → BVec xs n} {X Y S}
    (tree : MessageTree L B X Y S) (z : Many xs n) :
    (∑ t ∈ S, ∑ i, ∑ j, leafFamily L B (t,i,j) z) = together X Y z := by
  induction tree with
  | done t => rw [sum_singleton,together_finish]
  | alice a b h ha hb =>
    rw [sum_union h,ha,hb]
    simp [together,add_mul]
  | bob a b h ha hb =>
    rw [sum_union h,ha,hb]
    simp [together,mul_add]

theorem together_identity (z : Many xs n) :
    together identLoc identLoc z = ∏ j, diagEntry (z j) := by
  have e : (firstA z = firstA (swapAll z) ∧ firstB z = firstB (swapAll z)) ↔
      ∀ j, (z j).2.2.1 = (z j).2.2.2.1 ∧ (z j).2.2.2.2.1 = (z j).2.2.2.2.2 := by
    constructor
    · rintro ⟨a,b⟩ j
      have h := congrFun a j
      have g := congrFun b j
      simp only [firstA,firstB,sideA,sideB,swapAll,reverseSlot,Prod.mk.injEq] at h g
      exact ⟨Prod.ext h.2.2.1 g.1, funext fun i =>
        Prod.ext (congrFun h.2.2.2 i) (congrFun g.2 i)⟩
    · intro h
      have hz : swapAll z = z := by
        funext j
        have a := (h j).1
        have b := (h j).2
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext a.symm (Prod.ext a
          (Prod.ext b.symm b))))
      rw [hz]; exact ⟨rfl,rfl⟩
  simp only [together,identLoc,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,
    ← ite_and,e,diagEntry,Fintype.prod_ite_zero,prod_const_one]
  simp only [← e,and_comm]
  split <;> simp


theorem tree_complete {L : Fin r → Fin m → Fin p → AVec xs n}
    {B : Fin r → Fin m → Fin q → BVec xs n}
    (tree : MessageTree L B identLoc identLoc univ) (z : Many xs n) :
    (∑ o, leafFamily L B o z) = ∏ j, diagEntry (z j) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Fin m)]
  exact (messages_sum tree z).trans (together_identity z)

structure Transcript (xs : List (Step (2*k))) (n r m : ℕ) where
  p : ℕ
  q : ℕ
  L : Fin r → Fin m → Fin p → AVec xs n
  B : Fin r → Fin m → Fin q → BVec xs n
  tree : MessageTree L B identLoc identLoc univ

def distribution (P : Transcript xs n r m) (o : Outcomes r m) :=
  prob (leafFamily P.L P.B o)

theorem distribution_ok (P : Transcript xs n r m) :
    (∀ o, 0 ≤ distribution P o) ∧ ∑ o, distribution P o = 1 := by
  have h := rule_of_complete (leafFamily P.L P.B) id (fun _ => rfl)
    (tree_complete P.tree) (leaf_family_pos P.L P.B)
  have t : trSlot (flat (rho xs)) = 1 := (rho_valid xs).2.2
  have h' := h (fun _ => flat (rho xs)) (fun _ => flat_pos (rho_valid xs))
  simp only [t,prod_const_one] at h'
  exact h'

def ClassicalClose (P : Transcript xs n r m) : Prop :=
  ∃ v : Fin r → ℝ, (∀ t, 0 ≤ v t) ∧ ∑ t, v t = 1 ∧
    ∑ o, |distribution P o - idealLaw v o| ≤ 1/4

theorem close_output (P : Transcript xs n r m) (h : ClassicalClose P) :
    Nonempty (LocalOutput xs n r m) := by
  obtain ⟨v,hv,sv,e⟩ := h
  exact ⟨⟨P.p,P.q,P.L,P.B,tree_complete P.tree,v,hv,sv,e⟩⟩


/- Project an output purification onto Phi_m. The real coordinate
index may include both real and imaginary parts. -/
def center {d : ℕ} (A : Outcomes r m → Fin d → ℝ) (t : Fin r) (i : Fin d) :=
  (∑ j, A (t,j,j) i) / m
def projectionAmp {d : ℕ} (A : Outcomes r m → Fin d → ℝ) (o : Outcomes r m) (i : Fin d) :=
  if o.2.1=o.2.2 then center A o.1 i else 0
def bellWeight {d : ℕ} (A : Outcomes r m → Fin d → ℝ) (t : Fin r) :=
  (m:ℝ) * ∑ i, (center A t i)^2
def score {d : ℕ} (A : Outcomes r m → Fin d → ℝ) := ∑ t, bellWeight A t

theorem projection_law {d : ℕ} (A : Outcomes r m → Fin d → ℝ) (hm : 0 < (m:ℝ))
    (o : Outcomes r m) :
    (∑ i, (projectionAmp A o i)^2) = idealLaw (bellWeight A) o := by
  unfold projectionAmp idealLaw bellWeight
  split
  · rw [mul_div_cancel_left₀ _ hm.ne']
  · simp

theorem ideal_total (v : Fin r → ℝ) (hm : 0 < (m:ℝ)) :
    (∑ o : Outcomes r m, idealLaw v o) = ∑ t, v t := by
  simp only [Fintype.sum_prod_type,idealLaw,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm.ne']

theorem projection_cross {d : ℕ} (A : Outcomes r m → Fin d → ℝ) (hm : 0 < (m:ℝ)) :
    (∑ o, ∑ i, A o i * projectionAmp A o i) = score A := by
  simp only [Fintype.sum_prod_type,projectionAmp,mul_ite,mul_zero,sum_ite_irrel,
    sum_const_zero,sum_ite_eq,mem_univ,if_true,score,bellWeight]
  apply sum_congr rfl
  intro t _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,center]
  field_simp
  ring

theorem projection_error {d : ℕ} (A : Outcomes r m → Fin d → ℝ)
    (hm : 0 < (m:ℝ)) (hn : ∑ o, ∑ i, (A o i)^2 = 1) :
    ∑ o, ∑ i, (A o i - projectionAmp A o i)^2 = 1-score A := by
  have b : (∑ o, ∑ i, (projectionAmp A o i)^2) = score A := by
    simp only [projection_law A hm,ideal_total _ hm,score]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,hn,b,mul_assoc,← mul_sum,
    projection_cross A hm]
  ring

theorem projected_close {d : ℕ} (P : Transcript xs n r m)
    (A : Outcomes r m → Fin d → ℝ) (hm : 0 < (m:ℝ))
    (ha : ∀ o, distribution P o = ∑ i, (A o i)^2) (high : 255/256 ≤ score A) :
    ClassicalClose P := by
  have hn : ∑ o, ∑ i, (A o i)^2 = 1 := by
    simp only [← ha]; exact (distribution_ok P).2
  have err := projection_error A hm hn
  have h1 : score A ≤ 1 := sub_nonneg.mp (err ▸
    (sum_nonneg fun o _ => sum_nonneg fun i _ => sq_nonneg (A o i - projectionAmp A o i)))
  have hp : 0 < score A := by linarith
  let v := fun t => bellWeight A t / score A
  have bv (t) : 0 ≤ bellWeight A t := mul_nonneg hm.le (sum_nonneg fun i _ => sq_nonneg _)
  have hv : (∑ t, v t) = 1 := by
    dsimp [v]; rw [← sum_div]; exact div_self hp.ne'
  refine ⟨v,fun t => div_nonneg (bv t) hp.le,hv,?_⟩
  have close : (∑ o, |distribution P o - idealLaw (bellWeight A) o|) ≤
      16*(1-score A) + (1+score A)/32 := by
    rw [← err]
    have ht : (∑ o, ∑ i, (projectionAmp A o i)^2) = score A := by
      simp only [projection_law A hm,ideal_total _ hm,score]
    conv_rhs =>
      rhs; lhs; rw [← hn,← ht]
    simp only [mul_sum,← sum_add_distrib,sum_div,← ha]
    apply sum_le_sum
    intro o _
    rw [ha,← projection_law A hm,← sum_sub_distrib]
    simp only [← sum_add_distrib,sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    have e (a b : ℝ) : |a^2-b^2| ≤ 16*(a-b)^2+(a^2+b^2)/32 := by
      rw [abs_le]
      constructor <;> linarith only [sq_nonneg (32*(a-b)+(a+b)),
        sq_nonneg (32*(a-b)-(a+b)),sq_nonneg (a-b)]
    exact e _ _
  have up (o : Outcomes r m) : idealLaw (bellWeight A) o ≤ idealLaw v o := by
    unfold idealLaw
    split
    · apply div_le_div_of_nonneg_right _ hm.le
      exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (bv _) h1)
    · exact le_rfl
  have norm : (∑ o : Outcomes r m, |idealLaw (bellWeight A) o - idealLaw v o|) = 1-score A := by
    simp only [abs_of_nonpos (sub_nonpos.mpr (up _)),neg_sub,sum_sub_distrib,
      ideal_total _ hm,hv,score]
  have tri := sum_le_sum (s := (univ : Finset (Outcomes r m)))
    (fun o _ => abs_sub_le (distribution P o) (idealLaw (bellWeight A) o) (idealLaw v o))
  rw [sum_add_distrib,norm] at tri
  linarith


/-- A necessary tested-output criterion. The amplitude array in the
Bell case may be any purification-compatible list of coordinates with
the stated diagonal. This relaxes the constraint of physical preparation. -/
def Pass (bell : Bool) (P : Transcript xs n r m) : Prop :=
  if bell then ∃ (d : ℕ) (A : Outcomes r m → Fin d → ℝ),
    (∀ o, distribution P o = ∑ i, (A o i)^2) ∧ 255/256 ≤ score A
  else ClassicalClose P

def TreeRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ N : ℕ, ∃ n ≥ N, ∃ r m : ℕ, 0 < (m:ℝ) ∧ n*s ≤ log m ∧
    ∃ P : Transcript xs n r m, Pass bell P

theorem tree_reduction {R : ℝ} {bell : Bool} (h : TreeRate xs bell R) :
    LocalRate xs R := by
  intro s hs N
  obtain ⟨j,hj,t,l,hl,rate,P,pass⟩ := h s hs N
  refine ⟨j,hj,t,l,hl,rate,close_output P ?_⟩
  unfold Pass at pass
  split at pass
  · obtain ⟨_,A,hA,score'⟩ := pass
    exact projected_close P A hl hA score'
  · exact pass

theorem tree_converse (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      ∀ bell R, TreeRate xs bell R → R ≤ U (qdim k) θ := by
  obtain ⟨ys,len,valid,h⟩ := public_converse k θ ht ht'
  exact ⟨ys,len,valid,fun _ _ H => h _ (local_rate_public (tree_reduction H))⟩

theorem finite_tree_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ x y, (∑ f : Bool, corrected xs f x y / 2) = phi x y) ∧
      (∀ a b x y i j, (∑ f, flagged xs f a b x y i j) = rho xs a b x y i j) ∧
      ∀ Rkey Rbell, TreeRate xs false Rkey → TreeRate xs true Rbell →
        C < k - Rkey / log 2 ∧ C < k - Rbell / log 2 := by
  obtain ⟨d,ys,h,e,b⟩ := local_gap C
  exact ⟨d,ys,h,e,discard ys,fun _ _ h₁ h₂ =>
    ⟨b _ (tree_reduction h₁),b _ (tree_reduction h₂)⟩⟩
end PublicTree


section Circuit
variable {k : ℕ}
def compareLocal (u r t a b c d : Bool) : ℝ :=
  (∑ x : Bool, localP u r x a c * localP u r (xor x (xor t (u && r))) b d).re

theorem compareLocal_eq (u r t a b c d : Bool) :
    compareLocal u r t a b c d = pairP u r t a b c d := by
  unfold compareLocal
  rw [← pairP_local,Complex.ofReal_re]

def oneRead (f t : Bool) (x y : Site) :=
  let a := x.1
  let b := x.2
  let c := y.1
  let d := y.2
  if f then
    compareLocal (xor a.2.2 b.2.2) false t a.1 b.1 c.1 d.1 *
      pairBit false a.2.1 b.2.1 c.2.1 d.2.1 *
      pairBit false a.2.2 b.2.2 c.2.2 d.2.2
  else
    pairBit false a.1 b.1 c.1 d.1 *
      ∑ r, compareLocal true false r a.2.2 b.2.2 c.2.2 d.2.2 *
        compareLocal (xor a.1 b.1) r t a.2.1 b.2.1 c.2.1 d.2.1

theorem site_read_eq (f t : Bool) (x y : Site) :
    oneRead f t x y = projector (if f then L₁ else L₀) t x y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases f <;> simp only [oneRead,compareLocal_eq,if_true,Bool.false_eq_true,if_false,
    row_projector_local,col_projector_local]

def circuitRead (xs : List (Step (2*k))) (f : Bool) (a b h : Col (2*k))
    (x y : Space xs) :=
  ∑ s : Fin xs.length → Bool,
    (if ∀ j, condSign xs (if f then Prod.snd else Prod.fst) (if f then b else a) h s j = 1
      then (1:ℝ) else 0) * ∏ j, oneRead f (s j) (x j) (y j)

theorem circuitRead_eq (xs : List (Step (2*k))) (f : Bool) (a b h : Col (2*k))
    (x y : Space xs) :
    circuitRead xs f a b h x y = shield xs (branchOf f) a b h x y := by
  cases f <;> simp only [circuitRead,site_read_eq,branchOf,if_true,Bool.false_eq_true,
    if_false,shield,rowP,colP,selectP,mix,jointSign]

def circuitOut (xs : List (Step (2*k))) (x y : BellSpace k) :=
  ∑ f : Bool, ∑ h : Col (2*k), pauliSign h x.2 * pauliSign h y.2 *
    ∑ i, ∑ a, ∑ b, ∑ j, circuitRead xs f a b h i j *
      flagged xs f a b (x.1,pauliP h x.2) (y.1,pauliP h y.2) j i

theorem circuit_exact (xs : List (Step (2*k))) (x y : BellSpace k) :
    circuitOut xs x y = phi x y := by
  rw [← flagged_recovery xs x y]
  simp only [circuitOut,circuitRead_eq,corrected,branchOut,flagged,branchOf,
    ← mul_div_assoc,← sum_div]

theorem circuit_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ x y, circuitOut xs x y = phi x y) ∧
      (∀ a b x y i j, (∑ f, flagged xs f a b x y i j) = rho xs a b x y i j) ∧
      ∀ Rkey Rbell, TreeRate xs false Rkey → TreeRate xs true Rbell →
        C < k - Rkey / log 2 ∧ C < k - Rbell / log 2 := by
  obtain ⟨d,ys,h,_,e,b⟩ := finite_tree_gap C
  exact ⟨d,ys,h,circuit_exact ys,e,b⟩
end Circuit

end Lockability
#print axioms Lockability.block_side
#print axioms Lockability.dom_neg
#print axioms Lockability.block_A2
#print axioms Lockability.tensor_aux
#print axioms Lockability.tensor_A4
#print axioms Lockability.truncation_A3
#print axioms Lockability.interpolate
#print axioms Lockability.sum_A6
#print axioms Lockability.affine
#print axioms Lockability.monotone_binom
#print axioms Lockability.moment
#print axioms Lockability.tail
#print axioms Lockability.test_bound
#print axioms Lockability.g_one
#print axioms Lockability.collective
#print axioms Lockability.log_bound
#print axioms Lockability.rate
#print axioms Lockability.fraction_upper
#print axioms Lockability.cancel
#print axioms Lockability.mean_factor
#print axioms Lockability.chi_cases
#print axioms Lockability.factor_eq
#print axioms Lockability.choose_code
#print axioms Lockability.decay
#print axioms Lockability.fixed_maps
#print axioms Lockability.gadget
#print axioms Lockability.gadget_trace
#print axioms Lockability.bx_comm
#print axioms Lockability.bx_inv
#print axioms Lockability.bx_swap
#print axioms Lockability.actual_pt
#print axioms Lockability.sum_shift
#print axioms Lockability.actual_mul
#print axioms Lockability.symmetric_entry
#print axioms Lockability.eye_entry
#print axioms Lockability.actual_trace
#print axioms Lockability.cancellation
#print axioms Lockability.decomposition_A1
#print axioms Lockability.majorant
#print axioms Lockability.one_copy
#print axioms Lockability.fraction
#print axioms Lockability.pc266
#print axioms Lockability.row_C
#print axioms Lockability.local_trace
#print axioms Lockability.local_row
#print axioms Lockability.tensor_trace
#print axioms Lockability.tensor_row
#print axioms Lockability.trace_F
#print axioms Lockability.row_F
#print axioms Lockability.positive_F_entries
#print axioms Lockability.sym_F
#print axioms Lockability.row_bound
#print axioms Lockability.code_F
#print axioms Lockability.gram_site
#print axioms Lockability.gram_tensor
#print axioms Lockability.psd_F
#print axioms Lockability.imag_zero
#print axioms Lockability.certificate_F
#print axioms Lockability.kmul
#print axioms Lockability.mixed_gadget
#print axioms Lockability.k_eye
#print axioms Lockability.k_double
#print axioms Lockability.normalized_gram
#print axioms Lockability.single_square
#print axioms Lockability.gram_right
#print axioms Lockability.gram_cross
#print axioms Lockability.gram_right_tensor
#print axioms Lockability.gram_cross_tensor
#print axioms Lockability.bil_gram
#print axioms Lockability.signed_bound
#print axioms Lockability.bell_pt
#print axioms Lockability.bell_row
#print axioms Lockability.bell_bound
#print axioms Lockability.phase_abs
#print axioms Lockability.totalG_eq
#print axioms Lockability.block_domination
#print axioms Lockability.pt_axis_product
#print axioms Lockability.pt_product
#print axioms Lockability.pairs_ok
#print axioms Lockability.remove_zero
#print axioms Lockability.expand_residue
#print axioms Lockability.bil_expansion
#print axioms Lockability.error_identity
#print axioms Lockability.error_domination
#print axioms Lockability.sym_residue
#print axioms Lockability.col_count
#print axioms Lockability.appendix_B
#print axioms Lockability.local_inversion
#print axioms Lockability.sign_product
#print axioms Lockability.parity_inversion
#print axioms Lockability.code_abs
#print axioms Lockability.character_sum
#print axioms Lockability.readout_eq
#print axioms Lockability.common_shift_square
#print axioms Lockability.projector_mul
#print axioms Lockability.joint_mul
#print axioms Lockability.complete_signs
#print axioms Lockability.joint_symmetric
#print axioms Lockability.scaling
#print axioms Lockability.centered_measured
#print axioms Lockability.pauli_abs
#print axioms Lockability.ortho_chi
#print axioms Lockability.bell_complete
#print axioms Lockability.matrix_cancel
#print axioms Lockability.aux_cancel
#print axioms Lockability.identity_bil
#print axioms Lockability.difference_eq
#print axioms Lockability.state_relation
#print axioms Lockability.measured_domination
#print axioms Lockability.measured_certificate
#print axioms Lockability.mm_assoc
#print axioms Lockability.intersection_proj
#print axioms Lockability.proj_psd
#print axioms Lockability.mix_mul
#print axioms Lockability.mix_comm
#print axioms Lockability.mix_proj
#print axioms Lockability.local_comm
#print axioms Lockability.joint_comm
#print axioms Lockability.qpos
#print axioms Lockability.measured_scale
#print axioms Lockability.select_proj
#print axioms Lockability.row_col_comm
#print axioms Lockability.cell_proj
#print axioms Lockability.col_card
#print axioms Lockability.space_card
#print axioms Lockability.select_sum
#print axioms Lockability.cell_sum
#print axioms Lockability.cell_trace
#print axioms Lockability.shield_sum
#print axioms Lockability.shield_symm
#print axioms Lockability.shield_psd
#print axioms Lockability.amp_norm
#print axioms Lockability.dimD_pos
#print axioms Lockability.density_trace
#print axioms Lockability.density_symm
#print axioms Lockability.bell_compression
#print axioms Lockability.bil_density
#print axioms Lockability.density_psd
#print axioms Lockability.branches_valid
#print axioms Lockability.rho_valid
#print axioms Lockability.aux_shield
#print axioms Lockability.scaled_entry
#print axioms Lockability.scaled_form
#print axioms Lockability.dimN_pos
#print axioms Lockability.major_eval
#print axioms Lockability.major_trace
#print axioms Lockability.major_pt_eval
#print axioms Lockability.full_pt_bound
#print axioms Lockability.normalized_domination
#print axioms Lockability.pt_shifts
#print axioms Lockability.pt_projector
#print axioms Lockability.pt_select
#print axioms Lockability.sum_labels
#print axioms Lockability.proj_bil
#print axioms Lockability.pauli_proj_bound
#print axioms Lockability.qform_sum_labels
#print axioms Lockability.pt_branch_block
#print axioms Lockability.rho_pt
#print axioms Lockability.restrict_eval
#print axioms Lockability.noise_eval
#print axioms Lockability.scaled_eval
#print axioms Lockability.added_eval
#print axioms Lockability.combo_eval
#print axioms Lockability.concrete_bounds
#print axioms Lockability.concrete_A2
#print axioms Lockability.discard
#print axioms Lockability.flag_trace
#print axioms Lockability.flag_psd
#print axioms Lockability.density_certificate
#print axioms Lockability.flag_symm
#print axioms Lockability.complex_A2
#print axioms Lockability.expand_contract
#print axioms Lockability.product_sandwich
#print axioms Lockability.mask_prod
#print axioms Lockability.mask_expand
#print axioms Lockability.mask_sum
#print axioms Lockability.mask_dual
#print axioms Lockability.mask_bounds
#print axioms Lockability.ppt_sum
#print axioms Lockability.press_rank
#print axioms Lockability.press_sandwich
#print axioms Lockability.rot_orth
#print axioms Lockability.rot_complete
#print axioms Lockability.parseval
#print axioms Lockability.binom_word
#print axioms Lockability.cut_mass
#print axioms Lockability.all_zero
#print axioms Lockability.lower_press
#print axioms Lockability.upper_press
#print axioms Lockability.four_terms
#print axioms Lockability.press_compare
#print axioms Lockability.signed_words
#print axioms Lockability.mass_range
#print axioms Lockability.discard_mass
#print axioms Lockability.finite_converse
#print axioms Lockability.bob_inv
#print axioms Lockability.white_inv
#print axioms Lockability.white_sym
#print axioms Lockability.white_trace
#print axioms Lockability.white_value
#print axioms Lockability.white_pos
#print axioms Lockability.sym_bob
#print axioms Lockability.flat_pos
#print axioms Lockability.F_pos
#print axioms Lockability.value_linear
#print axioms Lockability.pos_sign
#print axioms Lockability.sumH_sym
#print axioms Lockability.sumH_eval
#print axioms Lockability.sumH_pos
#print axioms Lockability.rb_bound
#print axioms Lockability.tb_bound
#print axioms Lockability.slot_coeff
#print axioms Lockability.F_tr_nonneg
#print axioms Lockability.F_order
#print axioms Lockability.ready
#print axioms Lockability.all_copies
#print axioms Lockability.rate_tests
#print axioms Lockability.collective_certificate
#print axioms Lockability.diag_sum
#print axioms Lockability.ideal_sum
#print axioms Lockability.event_distance
#print axioms Lockability.coarse_eval
#print axioms Lockability.coarse_effect
#print axioms Lockability.from_output
#print axioms Lockability.output_reduction
#print axioms Lockability.output_converse
#print axioms Lockability.diag_sum_slots
#print axioms Lockability.diag_invariant
#print axioms Lockability.rule_of_complete
#print axioms Lockability.white_separate
#print axioms Lockability.normalize_law
#print axioms Lockability.factor_noise
#print axioms Lockability.normalize_paths
#print axioms Lockability.public_reduction
#print axioms Lockability.public_converse
#print axioms Lockability.unique_label
#print axioms Lockability.select_disjoint
#print axioms Lockability.shield_read
#print axioms Lockability.branch_block
#print axioms Lockability.branch_out_eq
#print axioms Lockability.correct_amp
#print axioms Lockability.recovered
#print axioms Lockability.flagged_recovery
#print axioms Lockability.public_gap
#print axioms Lockability.shift_q
#print axioms Lockability.delta_q
#print axioms Lockability.pivot_psd
#print axioms Lockability.gram_ind
#print axioms Lockability.slice_positive
#print axioms Lockability.slot_gram
#print axioms Lockability.pure_extension
#print axioms Lockability.realSquare_pos
#print axioms Lockability.move_bob
#print axioms Lockability.leaf_bob
#print axioms Lockability.leaf_diag
#print axioms Lockability.leaf_positive
#print axioms Lockability.leaf_family_pos
#print axioms Lockability.local_public
#print axioms Lockability.local_rate_public
#print axioms Lockability.local_gap
#print axioms Lockability.local_hermitian
#print axioms Lockability.local_unit
#print axioms Lockability.local_compare
#print axioms Lockability.read_middle
#print axioms Lockability.shift_entry
#print axioms Lockability.shift_product
#print axioms Lockability.read_row
#print axioms Lockability.read_column
#print axioms Lockability.local_pvm
#print axioms Lockability.local_complete
#print axioms Lockability.localP_star
#print axioms Lockability.pairP_local
#print axioms Lockability.x_readout
#print axioms Lockability.id_pair
#print axioms Lockability.row_projector_local
#print axioms Lockability.col_projector_local
#print axioms Lockability.together_outer
#print axioms Lockability.together_finish
#print axioms Lockability.messages_sum
#print axioms Lockability.together_identity
#print axioms Lockability.tree_complete
#print axioms Lockability.distribution_ok
#print axioms Lockability.close_output
#print axioms Lockability.projection_law
#print axioms Lockability.ideal_total
#print axioms Lockability.projection_cross
#print axioms Lockability.projection_error
#print axioms Lockability.projected_close
#print axioms Lockability.tree_reduction
#print axioms Lockability.tree_converse
#print axioms Lockability.finite_tree_gap
#print axioms Lockability.compareLocal_eq
#print axioms Lockability.site_read_eq
#print axioms Lockability.circuitRead_eq
#print axioms Lockability.circuit_exact
#print axioms Lockability.circuit_gap
