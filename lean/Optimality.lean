import Limits
import Preparation

/- Finite operational ordering, sharp one-shot bounds and the optimized gap. -/
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

namespace Lockability.Instrument
variable {k n r m p q e : ℕ} {xs : List (Step (2*k))}
abbrev FieldOut (r m p q e : ℕ) := Outcomes r m → Fin p → Fin q → Fin e → ℂ
abbrev Obs (r m p q e : ℕ) := Outcomes r m × Fin p × Fin q × Fin e
def atObs (A : FieldOut r m p q e) (i : Obs r m p q e) := A i.1 i.2.1 i.2.2.1 i.2.2.2
def massOut (A : FieldOut r m p q e) := ∑ i, norm2 (atObs A i)
def overlapOut (A B : FieldOut r m p q e) :=
  ∑ i, ((starRingEnd ℂ) (atObs A i) * atObs B i).re

theorem out_normal (W : Output r m p q e) : massOut W.F = 1 := by
  simpa only [massOut,Obs,Fintype.sum_prod_type,atObs] using W.normalized

/- Normalized projection for s equal to the square root of the Bell probability. -/
def projected (W : Output r m p q e) (s : ℝ) : FieldOut r m p q e :=
  fun o i j z => if o.2.1=o.2.2 then (∑ x, W.F (o.1,x,x) i j z) / ((m:ℂ)*s) else 0

theorem aggregate (f : Obs r m p q e → ℝ) :
    (∑ i, f i) = ∑ t, ∑ i, ∑ j, ∑ z, ∑ x, ∑ y, f ((t,x,y),i,j,z) := by
  rw [Fintype.sum_prod_type]
  simp only [Outcomes,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [← Fintype.sum_prod_type (fun w : Fin m × Fin m =>
    ∑ i, ∑ j, ∑ z, f ((t,w.1,w.2),i,j,z))]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp [Fintype.sum_prod_type]

theorem norm2_sq (z : ℂ) : norm2 z = Complex.normSq z := by
  simp [norm2,Complex.normSq_apply,sq]

theorem projected_mass (W : Output r m p q e) (s : ℝ) (hm : 0 < (m:ℝ)) :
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

theorem projected_overlap (W : Output r m p q e) (s : ℝ) :
    overlapOut W.F (projected W s) = fidelity W / s := by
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

def mixed (A B : FieldOut r m p q e) (a b : ℝ) : FieldOut r m p q e :=
  fun o i j z => a * A o i j z + b * B o i j z

theorem mixed_mass (A B : FieldOut r m p q e) (a b : ℝ) :
    massOut (mixed A B a b) = a^2 * massOut A + b^2 * massOut B +
      2*a*b*overlapOut A B := by
  simp only [massOut,overlapOut,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [norm2,atObs,mixed]
  ring

def blocksOf (A : FieldOut r m p q e) (o : Outcomes r m) : Loc (Fin e) :=
  fun z w => ∑ i, ∑ j, A o i j z * (starRingEnd ℂ) (A o i j w)

theorem blocks_positive (A : FieldOut r m p q e) (o : Outcomes r m) :
    positiveOp (blocksOf A o) := by
  have h : blocksOf A o = gram (fun z (u : Fin p × Fin q) =>
      (starRingEnd ℂ) (A o u.1 u.2 z)) := by
    funext z w
    simp [blocksOf,gram,Fintype.sum_prod_type]
  rw [h]
  exact gram_positive _

theorem blocks_trace (A : FieldOut r m p q e) :
    (∑ o, traceR (blocksOf A o)) = massOut A := by
  conv_rhs => rw [massOut,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro o _
  simp only [traceR,blocksOf,Complex.re_sum,atObs,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [norm2,sq]

theorem mixed_diff (W V : Output r m p q e) (a b : ℝ) (h : a^2-b^2=1)
    (o : Outcomes r m) :
    eve W o - eve V o = blocksOf (mixed W.F V.F a b) o -
      blocksOf (mixed W.F V.F b a) o := by
  have hc : (a:ℂ)^2-(b:ℂ)^2 = 1 := by exact_mod_cast h
  funext z w
  simp only [eve,blocksOf,mixed,Pi.sub_apply,← sum_sub_distrib,map_add,map_mul,Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  conv_lhs => rw [← one_mul (_ - _),← hc]
  ring

theorem projected_perfect (W V : Output r m p q e) (s : ℝ)
    (hv : V.F = projected W s) (hm : 0 < (m:ℝ)) : fidelity V = 1 := by
  rw [← out_normal V,massOut,aggregate,fidelity,hv]
  have h (a : ℂ) : norm2 ((m:ℂ) * a) / m = (m:ℝ) * norm2 a := by
    rw [norm2_sq,norm2_sq,map_mul,Complex.normSq_natCast]
    field_simp
    ring
  have zero : norm2 0 = 0 := by simp [norm2]
  simp [atObs,projected,apply_ite norm2,zero,h]

/- Two positive Gram matrices certify closeness to the projected output. -/
theorem mix_params (δ s : ℝ) (hd : 0 < δ)
    (hs : 0 ≤ s) (hf : 1-δ^2 ≤ s^2) :
    ∃ a b : ℝ, a^2-b^2=1 ∧ a^2+b^2+2*a*b*s ≤ δ := by
  let u := δ/(1+s)
  let t := Real.sqrt u
  have hu : 0 < u := div_pos hd (by linarith)
  have he : t^2 = u := Real.sq_sqrt hu.le
  have h1 : u*(1+s) = δ := div_mul_cancel₀ _ (by linarith)
  have h2 : 1-s ≤ δ*u := by
    dsimp [u]
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨(t+t⁻¹)/2,(t-t⁻¹)/2,?_,?_⟩
  · field_simp
    ring
  · have eq : ((t+t⁻¹)/2)^2+((t-t⁻¹)/2)^2+
        2*((t+t⁻¹)/2)*((t-t⁻¹)/2)*s = (u^2*(1+s)+(1-s))/(2*u) := by
      rw [← he]
      field_simp
      ring
    rw [eq,div_le_iff₀ (by positivity)]
    nlinarith [congrArg (fun x => u*x) h1]

theorem bell_to_secret (W : Output r m p q e) (hm : 0 < (m:ℝ))
    (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) (hf : 1-δ^2 ≤ fidelity W) :
    Secret W δ := by
  let s := Real.sqrt (fidelity W)
  have hp : 0 < fidelity W := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have he : s^2 = fidelity W := Real.sq_sqrt hp.le
  have hv : massOut (projected W s) = 1 := by
    rw [projected_mass _ _ hm,he,div_self hp.ne']
  let V : Output r m p q e := ⟨projected W s,by
    simpa only [massOut,Obs,Fintype.sum_prod_type,atObs] using hv⟩
  have ho : overlapOut W.F V.F = s := by
    change overlapOut W.F (projected W s) = s
    rw [projected_overlap,← he,sq,mul_div_cancel_right₀ _ hs.ne']
  obtain ⟨a,b,h,g⟩ := mix_params δ s hd hs.le (by rwa [he])
  obtain ⟨U,hU,hT,hV⟩ := perfect_factor V hm (projected_perfect W V s rfl hm)
  refine ⟨U,hU,hT,?_⟩
  rw [← hV]
  refine ⟨_,_,blocks_positive (mixed W.F V.F a b),blocks_positive (mixed W.F V.F b a),
    mixed_diff W V a b h,?_⟩
  rw [blocks_trace,blocks_trace,mixed_mass,mixed_mass,out_normal,out_normal,ho]
  linarith

def tol (ε : ℝ) := (min ε (1/2))^2 / 2

theorem tol_pos {ε : ℝ} (he : 0 < ε) : 0 < tol ε := by
  unfold tol
  positivity

theorem convert_key (W : Output r m p q e) (hm : 0 < (m:ℝ)) {ε : ℝ} (he : 0 < ε)
    (h : Approximates true W (tol ε)) : Approximates false W ε := by
  let δ := min ε (1/2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hl : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have f : 1-δ^2 ≤ fidelity W := approximate_pass true W (δ^2) h
  obtain ⟨V,hV,ht,H,G,hH,hG,g,b⟩ := bell_to_secret W hm δ hd hl f
  refine ⟨p,q,W,?_⟩
  rw [if_neg (by decide)]
  exact ⟨spectral_self _ he.le,(secret_iff W ε).mpr
    ⟨V,hV,ht,H,G,hH,hG,g,b.trans (by linarith [show δ ≤ ε from min_le_left _ _])⟩⟩

theorem flag_order {R : ℝ} (h : FlagRate xs true R) : FlagRate xs false R := by
  intro s hs ε he
  obtain ⟨N,H⟩ := h s hs _ (tol_pos he)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨u,r,m,p,q,hm,hr,L,B,run,g⟩ := H n hn
  refine ⟨u,r,m,p,q,hm,hr,L,B,run,?_⟩
  intro e S
  obtain ⟨W,hw,f⟩ := g e S
  exact ⟨W,hw,convert_key W hm he f⟩

theorem secure_order {R : ℝ} (h : SecureRate xs true R) : SecureRate xs false R := by
  intro s hs ε he
  obtain ⟨N,H⟩ := h s hs _ (tol_pos he)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨r,m,hm,hr,P,g⟩ := H n hn
  exact ⟨r,m,hm,hr,P,fun e S => convert_key _ hm he (g e S)⟩

/- Split a conditional input into at most d^n products, then apply both maps. -/
abbrev Words (k n : ℕ) := Fin n → Col k
abbrev SideA (xs : List (Step (2*k))) (n : ℕ) := Fin n → Tag k × Aux xs
abbrev SideB (xs : List (Step (2*k))) (n : ℕ) := Fin n → Col k × Aux xs

def regroupInput (xs : List (Step (2*k))) (n : ℕ) :
    (Words k n × SideA xs n × SideB xs n) ≃ Full xs n where
  toFun w := (fun l => (w.2.1 l).1,fun l =>
    ((w.1 l,(w.2.2 l).1),fun i => ((w.2.1 l).2 i,(w.2.2 l).2 i)))
  invFun u := (fun l => (u.2 l).1.1,fun l => (u.1 l,fun i => ((u.2 l).2 i).1),
    fun l => ((u.2 l).1.2,fun i => ((u.2 l).2 i).2))
  left_inv _ := rfl
  right_inv _ := rfl

def factorA (w : Fin n → Seed xs) (a : SideA xs n) :=
  ∏ l, if (a l).1 = (w l).1 then (scaleIn xs : ℂ) *
    localA (xs := xs) (w l).1 (w l).2 (a l).2 else 0

def factorB (w : Fin n → Seed xs) (x : Words k n) (b : SideB xs n) :=
  ∏ l, (Lockability.amp (label xs (w l).1 (w l).2.1) (x l,(b l).1) : ℂ) *
    localB (xs := xs) (w l).1 (w l).2 (b l).2

theorem source_split (w : Fin n → Seed xs) (x : Words k n) (a : SideA xs n)
    (b : SideB xs n) :
    tensorSample (xs := xs) w (regroupInput xs n (x,a,b)) =
    factorA (xs := xs) w a * factorB (xs := xs) w x b := by
  rw [factorA,factorB,← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  simp only [regroupInput,Equiv.coe_fn_mk,emitted,sample,resource,productAux]
  split <;> ring

def HasFactors (D : Type) [Fintype D] (W : Output r m p q e) :=
  ∀ t z, ∃ (A : D → Fin m → Fin p → ℂ) (B : D → Fin m → Fin q → ℂ),
    ∀ x y i j, W.F (t,x,y) i j z = ∑ d, A d x i * B d y j

theorem output_factors (L : Fin r → Final (FlagAlice xs n) m p)
    (B : Fin r → Final (FlagBob xs n) m q)
    (W : Output r m p q (Fintype.card (Fin n → Seed xs)))
    (h : Implements L B (seedSource xs n) W) : HasFactors (Words k n) W := by
  intro t z
  let w := (Fintype.equivFin (Fin n → Seed xs)).symm z
  refine ⟨fun d x i => ∑ a : SideA xs n, factorA (xs := xs) w a *
    L t (fun l => ((a l).1,symbol k (d l),(a l).2)) (x,i),
    fun d y j => ∑ b : SideB xs n, factorB (xs := xs) w d b *
    B t (fun l => (symbol k (b l).1,(b l).2)) (y,j),?_⟩
  intro x y i j
  rw [h,← Equiv.sum_comp (regroupInput xs n),Fintype.sum_prod_type]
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

variable {I D : Type} [Fintype I] [Fintype D]

theorem cauchy_complex (a b : I → ℂ) :
    norm2 (∑ i, a i * b i) ≤ (∑ i, norm2 (a i)) * (∑ i, norm2 (b i)) := by
  simp only [norm2_sq,Complex.normSq_eq_norm_sq]
  have h := norm_sum_le univ (fun i => a i * b i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem eval_sum {J : Type} [Fintype J] (f : J → EuclideanSpace ℂ I) (i : I) :
    (∑ j, f j) i = ∑ j, f j i := by
  let P : EuclideanSpace ℂ I →+ ℂ := ⟨⟨fun x => x i,rfl⟩, fun _ _ => rfl⟩
  exact map_sum P f univ

theorem pi_mass (u : EuclideanSpace ℂ I) :
    (∑ i, norm2 (u i)) = ‖u‖^2 := by
  simp only [norm2_sq,Complex.normSq_eq_norm_sq,PiLp.norm_sq_eq_of_L2]

/- Coordinate weights from an orthonormal basis of the span of Alice factors. -/
theorem leverage (A : D → I → ℂ) :
    ∃ h : I → ℝ, (∀ i, 0 ≤ h i) ∧ (∑ i, h i) ≤ Fintype.card D ∧
      ∀ (u : I → ℂ) (c : D → ℂ), (∀ i, u i = ∑ d, A d i * c d) →
      ∀ i, norm2 (u i) ≤ h i * ∑ j, norm2 (u j) := by
  classical
  let f : D → EuclideanSpace ℂ I := fun d => (WithLp.equiv 2 _).symm (A d)
  let S := Submodule.span ℂ (Set.range f)
  let b := stdOrthonormalBasis ℂ S
  let g := fun l i => (b l).val i
  refine ⟨fun i => ∑ l, norm2 (g l i),fun i => sum_nonneg (fun l _ => by
    unfold norm2; positivity),?_,?_⟩
  · rw [sum_comm]
    have h (l) : ∑ i, norm2 (g l i) = 1 := by
      change (∑ i, norm2 ((b l).val i)) = 1
      rw [pi_mass,Submodule.norm_coe,b.orthonormal.1 l,one_pow]
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast finrank_range_le_card (R := ℂ) f
  · intro u c hu i
    let v := ∑ d, c d • f d
    have hv : v ∈ S := Submodule.sum_mem S fun d _ =>
      Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_range_self d))
    let w : S := ⟨v,hv⟩
    have e (j : I) : v j = u j := by
      simp [v,eval_sum,f,hu,mul_comm]
    have p : ∑ l, g l i * b.repr w l = u i := by
      have h := congrArg (fun x : S => x.val i) (b.sum_repr w)
      simpa [g,Submodule.coe_sum,eval_sum,mul_comm,w,e] using h
    have q : ∑ l, norm2 (b.repr w l) = ∑ j, norm2 (u j) := by
      rw [pi_mass,LinearIsometryEquiv.norm_map,← Submodule.norm_coe]
      change ‖v‖^2 = _
      rw [← pi_mass]
      simp only [e]
    rw [← p,← q]
    exact cauchy_complex _ _

def probAt (W : Output r m p q e) (t : Fin r) (z : Fin e) (x y : Fin m) :=
  ∑ i, ∑ j, norm2 (W.F (t,x,y) i j z)

def rightMass (W : Output r m p q e) (t : Fin r) (z : Fin e) (y : Fin m) :=
  ∑ x, probAt W t z x y

theorem local_budget (W : Output r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e) :
    ∃ g : Fin m → ℝ, (∀ x, 0 ≤ g x) ∧ (∑ x, g x) ≤ Fintype.card D ∧
    ∀ x, probAt W t z x x ≤ g x * rightMass W t z x := by
  obtain ⟨A,B,h⟩ := h t z
  obtain ⟨a,ha,hs,hb⟩ := leverage (fun d (u : Fin m × Fin p) => A d u.1 u.2)
  refine ⟨fun x => ∑ i, a (x,i),fun x => sum_nonneg (fun i _ => ha _),by rwa [Fintype.sum_prod_type] at hs,?_⟩
  intro x
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have H (j : Fin q) := hb (fun u => W.F (t,u.1,x) u.2 j z) (fun d => B d x j)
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

theorem total_mass (W : Output r m p q e) :
    (∑ t, ∑ z, ∑ y, rightMass W t z y) = 1 := by
  rw [← W.normalized]
  simp only [rightMass,probAt,Outcomes,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def branchWeight (W : Output r m p q e) (t : Fin r) (z : Fin e) :=
  ∑ y, rightMass W t z y

theorem branch_nonneg (W : Output r m p q e) (t : Fin r) (z : Fin e) :
    0 ≤ branchWeight W t z := by
  unfold branchWeight rightMass probAt norm2
  repeat' apply sum_nonneg; intro _ _
  positivity

theorem root_budget (W : Output r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e) :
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

theorem bell_branch (W : Output r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e) :
    (∑ i, ∑ j, norm2 (∑ x, W.F (t,x,x) i j z)) ≤
      Fintype.card D * branchWeight W t z := by
  let v : Fin m → EuclideanSpace ℂ (Fin p × Fin q) :=
    fun x => (WithLp.equiv 2 _).symm (fun u => W.F (t,x,x) u.1 u.2 z)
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

theorem bell_one_shot (W : Output r m p q e) (h : HasFactors D W) (hm : 0 < (m:ℝ)) :
    fidelity W ≤ Fintype.card D / (m:ℝ) := by
  have H := sum_le_sum (s := univ) (fun t _ => sum_le_sum (s := univ)
    (fun z _ => bell_branch W h t z))
  simp only [branchWeight,← mul_sum,total_mass,mul_one] at H
  simp only [fidelity,← sum_div]
  apply div_le_div_of_nonneg_right _ hm.le
  apply le_trans _ H
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/- The negative part alone bounds the deficit of the observed diagonal law. -/
theorem directed_error (W : Output r m p q e) {V : Fin r → Loc (Fin e)} {ε : ℝ}
    (hm : 0 < (m:ℝ)) (ht : ∑ t, traceR (V t) = 1)
    (h : closeCQ (eve W) (idealEve V) ε) :
    ∑ t, ∑ z, ∑ x, ((V t z z).re / m -
      min (probAt W t z x x) ((V t z z).re / m)) ≤ ε := by
  obtain ⟨H,G,hH,hG,eq,b⟩ := h
  have bal := sum_congr (s₁ := univ) rfl (fun o _ => congrArg traceR (eq o))
  simp only [trace_sub,eve_trace,trace_ideal,sum_sub_distrib,ideal_total _ hm,
    ht,show (∑ o, W.law o) = 1 from W.normalized] at bal
  apply le_trans _ (show (∑ o, traceR (G o)) ≤ ε by linarith)
  simp only [Outcomes,Fintype.sum_prod_type]
  apply sum_le_sum
  intro t _
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  apply le_trans _ (single_le_sum (f := fun y => traceR (G (t,x,y)))
    (fun y _ => sum_nonneg (fun z _ => diag_pos (hG _) z)) (mem_univ x))
  dsimp only [traceR]
  apply sum_le_sum
  intro z _
  have E := congrArg (fun M : Loc (Fin e) => (M z z).re) (eq (t,x,x))
  have f : (eve W (t,x,x) z z).re = probAt W t z x x := by
    simp [eve,Complex.re_sum,probAt,norm2,sq]
  simp only [Pi.sub_apply,Complex.sub_re,f,idealEve,if_true,← Complex.ofReal_natCast,
    Complex.div_ofReal_re] at E
  rcases min_choice (probAt W t z x x) ((V t z z).re / m) with h | h <;>
    rw [h] <;> linarith [diag_pos (hH (t,x,x)) z,diag_pos (hG (t,x,x)) z]

theorem key_branch (W : Output r m p q e) (h : HasFactors D W) (t : Fin r) (z : Fin e)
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

theorem key_one_shot (W : Output r m p q e) (h : HasFactors D W)
    (hm : 0 < (m:ℝ)) {ε : ℝ} (s : Secret W ε) :
    1-ε ≤ Real.sqrt (Fintype.card D / (m:ℝ)) := by
  obtain ⟨V,hv,ht,c⟩ := s
  have E := directed_error W hm ht c
  have tot : ∑ t, ∑ z, (V t z z).re = 1 := ht
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hm.ne',tot] at E
  have b := sum_le_sum (s := univ) (fun t _ => sum_le_sum (s := univ)
    (fun z _ => key_branch W h t z _ (diag_pos (hv t) z)))
  simp only [← mul_sum] at b
  apply le_trans _ (b.trans _)
  · linarith
  have H := Real.sum_sqrt_mul_sqrt_le (f := fun i : Fin r × Fin e => (V i.1 i.2 i.2).re)
    (g := fun i => branchWeight W i.1 i.2) univ (fun i => diag_pos (hv _) _)
    (fun i => branch_nonneg W _ _)
  have ht' : ∑ t, ∑ z, branchWeight W t z = 1 := total_mass W
  simp only [Fintype.sum_prod_type,tot,ht',Real.sqrt_one,one_mul] at H
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) H


theorem size_bound (W : Output r m p q e) (h : HasFactors D W)
    (hm : 0 < (m:ℝ)) (hs : Secret W (1/2)) :
    (m:ℝ) ≤ 4 * Fintype.card D := by
  have H := pow_le_pow_left (by norm_num) (key_one_shot W h hm hs) 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ hm] at H
  linarith

theorem flag_key_upper {R : ℝ} (h : FlagRate xs false R) : R ≤ k * Real.log 2 := by
  by_contra! hR
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  obtain ⟨N,H⟩ := h s hsR ((1/2)/2) (by norm_num)
  obtain ⟨l,hl⟩ := exists_nat_gt (Real.log 4 / (s-k*Real.log 2))
  let n := max l N
  have big : Real.log 4 < n * (s-k*Real.log 2) :=
    (div_lt_iff (sub_pos.mpr hs)).mp
      (hl.trans_le (by exact_mod_cast (show l ≤ n from le_max_left _ _)))
  obtain ⟨_,r,m,p,q,hm,hR,L,B,_,P⟩ := H n (le_max_right _ _)
  obtain ⟨W,hw,hp⟩ := P _ (seedSource xs n)
  have sec : Secret W (1/2) := approximate_pass false W _ hp
  have bound := Real.log_le_log hm (size_bound W (output_factors L B W hw) hm sec)
  have card : (Fintype.card (Words k n) : ℝ) = (2^k : ℝ)^n := by
    simp [Words,Fintype.card_fun,col_card,qdim]
  rw [card,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at bound
  nlinarith

def flagCapacity (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | FlagRate xs bell R})

theorem flag_upper {R : ℝ} {bell : Bool} (h : FlagRate xs bell R) :
    R ≤ k * Real.log 2 := by
  cases bell
  · exact flag_key_upper h
  · exact flag_key_upper (flag_order h)

theorem flag_capacity (xs : List (Step (2*k))) (bell : Bool) :
    flagCapacity xs bell = k * Real.log 2 := by
  have H : ∀ x ∈ insert (0:ℝ) {R | FlagRate xs bell R}, x ≤ k * Real.log 2 := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    · exact flag_upper (show FlagRate xs bell x from h)
  exact le_antisymm (csSup_le (Set.insert_nonempty _ _) H)
    (le_csSup ⟨_,H⟩ (Set.mem_insert_of_mem _ (flagged_achievable xs bell)))

/- The residual relaxation dominates both finite rates for this same code. -/
theorem optimal_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      secureCapacity xs true ≤ secureCapacity xs false ∧
      ∀ bell, flagCapacity xs bell = k*Real.log 2 ∧
        secureCapacity xs bell ≤ generalCapacity xs bell ∧
        f*k < (flagCapacity xs bell - generalCapacity xs bell) / Real.log 2 := by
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
  have inc (bell : Bool) : insert 0 {R | SecureRate ys bell R} ⊆ insert 0 {R | GeneralRate ys bell R} :=
    Set.insert_subset_insert (fun _ h => includes_finite h)
  refine ⟨ys,l,d,discard ys,?_,?_⟩
  · apply csSup_le (Set.insert_nonempty _ _)
    intro x hx
    apply le_csSup (show BddAbove (insert 0 {R | SecureRate ys false R}) from
      ⟨_,fun r hr => ub false r (inc false hr)⟩)
    exact Set.insert_subset_insert (fun _ h => secure_order h) hx
  intro bell
  refine ⟨flag_capacity _ _,csSup_le (Set.insert_nonempty _ _)
    (fun x hx => le_csSup ⟨_,ub bell⟩ (inc bell hx)),?_⟩
  rw [flag_capacity]
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [div_mul_cancel₀ _ hp.ne',mul_assoc]
  exact H k hk _ (csSup_le (Set.insert_nonempty _ _) (ub bell))


theorem optimal_gap (C : ℝ) :
    ∃ (k : ℕ) (xs : List (Step (2*k))), DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      secureCapacity xs true ≤ secureCapacity xs false ∧
      ∀ bell, flagCapacity xs bell = k*Real.log 2 ∧
        C < (flagCapacity xs bell - secureCapacity xs bell) / Real.log 2 := by
  obtain ⟨_,_,_,K,H⟩ := optimal_fraction (1/4) (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C)
  obtain ⟨ys,_,d,b,u,g⟩ := H (K+j) (by omega)
  refine ⟨K+j,ys,d,b,u,?_⟩
  intro bell
  obtain ⟨a,h,l⟩ := g bell
  refine ⟨a,lt_of_lt_of_le (lt_trans ?_ l)
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) (Real.log_nonneg (by norm_num)))⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) K]

end Lockability.Instrument

#print axioms Lockability.Instrument.out_normal
#print axioms Lockability.Instrument.aggregate
#print axioms Lockability.Instrument.norm2_sq
#print axioms Lockability.Instrument.projected_mass
#print axioms Lockability.Instrument.projected_overlap
#print axioms Lockability.Instrument.mixed_mass
#print axioms Lockability.Instrument.blocks_positive
#print axioms Lockability.Instrument.blocks_trace
#print axioms Lockability.Instrument.mixed_diff
#print axioms Lockability.Instrument.projected_perfect
#print axioms Lockability.Instrument.mix_params
#print axioms Lockability.Instrument.bell_to_secret
#print axioms Lockability.Instrument.tol_pos
#print axioms Lockability.Instrument.convert_key
#print axioms Lockability.Instrument.flag_order
#print axioms Lockability.Instrument.secure_order
#print axioms Lockability.Instrument.source_split
#print axioms Lockability.Instrument.output_factors
#print axioms Lockability.Instrument.cauchy_complex
#print axioms Lockability.Instrument.eval_sum
#print axioms Lockability.Instrument.pi_mass
#print axioms Lockability.Instrument.leverage
#print axioms Lockability.Instrument.local_budget
#print axioms Lockability.Instrument.total_mass
#print axioms Lockability.Instrument.branch_nonneg
#print axioms Lockability.Instrument.root_budget
#print axioms Lockability.Instrument.bell_branch
#print axioms Lockability.Instrument.bell_one_shot
#print axioms Lockability.Instrument.directed_error
#print axioms Lockability.Instrument.key_branch
#print axioms Lockability.Instrument.key_one_shot
#print axioms Lockability.Instrument.size_bound
#print axioms Lockability.Instrument.flag_key_upper
#print axioms Lockability.Instrument.flag_upper
#print axioms Lockability.Instrument.flag_capacity
#print axioms Lockability.Instrument.optimal_fraction
#print axioms Lockability.Instrument.optimal_gap
