import Stopping

/- Public transcript simulation and uniform approximation of key outputs. -/
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

namespace Lockability.Instrument.Closure
open Filter
variable {C T : Type} {m e k n : ℕ} {xs : List (Step (2*k))}

/- A public simulator. Each output uses finitely many incoming labels.
   A single label can have infinitely many refinements. -/
structure Kernel (C T : Type) where
  K : C → T → ℝ
  pos : ∀ c t, 0 ≤ K c t
  norm : ∀ c, HasSum (K c) 1
  src : T → Finset C
  supp : ∀ c t, c ∉ src t → K c t = 0

def scale (x : ℝ) (A : Loc (Fin e)) : Loc (Fin e) := fun i j => (x:ℂ) * A i j

theorem scale_pos {x : ℝ} (hx : 0 ≤ x) {A : Loc (Fin e)} (h : positiveOp A) :
    positiveOp (scale x A) := by
  obtain ⟨d,M,rfl⟩ := h
  refine ⟨d,fun i j => (Real.sqrt x : ℂ) * M i j,?_⟩
  funext i j
  simp only [scale,gram,mul_sum,map_mul,Complex.conj_ofReal]
  apply sum_congr rfl
  intro l _
  rw [mul_mul_mul_comm (Real.sqrt x : ℂ) _ (Real.sqrt x : ℂ),← Complex.ofReal_mul,
    Real.mul_self_sqrt hx]

theorem scale_trace (x : ℝ) (A : Loc (Fin e)) :
    traceR (scale x A) = x * traceR A := by
  simp [traceR,scale,mul_sum]

theorem positive_sum (S : Finset C) (A : C → Loc (Fin e)) (h : ∀ i, positiveOp (A i)) :
    positiveOp (∑ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0,fun _ _ => 0,by funext i j; simp [gram]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact positive_add (h i) ih

theorem trace_sum (S : Finset C) (A : C → Loc (Fin e)) :
    traceR (∑ i ∈ S, A i) = ∑ i ∈ S, traceR (A i) := by
  simp only [traceR,sum_apply,Complex.re_sum]
  rw [sum_comm]

def send (L : Kernel C T) (A : C → Loc (Fin e)) (t : T) :=
  ∑ c ∈ L.src t, scale (L.K c t) (A c)

def relabel (L : Kernel C T) (X : BlocksCQ C m e) : BlocksCQ T m e :=
  fun t i j => send L (fun c => X c i j) t

theorem send_positive (L : Kernel C T) (A : C → Loc (Fin e)) (h : ∀ c, positiveOp (A c))
    (t : T) : positiveOp (send L A t) :=
  positive_sum _ _ (fun c => scale_pos (L.pos c t) (h c))

theorem send_normal (L : Kernel C T) (A : C → Loc (Fin e)) (h : ∀ c, positiveOp (A c))
    (ht : HasSum (fun c => traceR (A c)) 1) :
    HasSum (fun t => traceR (send L A t)) 1 := by
  let f : C × T → ℝ := fun u => L.K u.1 u.2 * traceR (A u.1)
  have hp : 0 ≤ f := fun u => mul_nonneg (L.pos _ _)
    (sum_nonneg (fun i _ => diag_pos (h _) i))
  have hr (c : C) : HasSum (fun t => f (c,t)) (traceR (A c)) := by
    simpa only [one_mul] using (L.norm c).mul_right (traceR (A c))
  have hc (t : T) : HasSum (fun c => f (c,t)) (traceR (send L A t)) := by
    simp only [send,trace_sum,scale_trace]
    exact hasSum_sum_of_ne_finset_zero (fun c g => by simp [f,L.supp c t g])
  have sf : Summable f := (summable_prod_of_nonneg hp).mpr ⟨fun c => (hr c).summable,
    by simpa only [(hr _).tsum_eq] using ht.summable⟩
  have hf : HasSum f 1 := by
    have equ := (sf.hasSum.prod_fiberwise hr).unique ht
    exact equ ▸ sf.hasSum
  exact ((Equiv.prodComm T C).hasSum_iff.mpr hf).prod_fiberwise hc

theorem send_ideal (L : Kernel C T) (A : C → Loc (Fin e)) :
    relabel L (idealBlocks m A) = idealBlocks m (send L A) := by
  funext t i j a b
  by_cases h : i=j <;> simp [relabel,send,idealBlocks,h,scale,sum_apply,sum_div,mul_div_assoc]

theorem send_local (L : Kernel C T) (X : BlocksCQ C m e) (B : Finset C) (t : T)
    (h : L.src t ⊆ B) (i j : Fin m) :
    relabel L X t i j = ∑ c : ↥B, scale (L.K c.val t) (X c.val i j) := by
  erw [sum_attach B (fun c => scale (L.K c t) (X c i j))]
  exact sum_subset h (fun c _ g => by funext a b; simp [scale,L.supp c t g])

def push (L : Kernel C T) (B : Finset C) (S : Finset T)
    (H : (↥B × Fin m × Fin m) → Loc (Fin e)) (o : ↥S × Fin m × Fin m) :=
  ∑ c : ↥B, scale (L.K c.val o.1.val) (H (c,o.2))

theorem push_cost (L : Kernel C T) (B : Finset C) (S : Finset T)
    (H : (↥B × Fin m × Fin m) → Loc (Fin e)) (hp : ∀ o, positiveOp (H o)) :
    (∑ o, traceR (push L B S H o)) ≤ ∑ o, traceR (H o) := by
  have sub (c : ↥B) : (∑ t : ↥S, L.K c.val t.val) ≤ 1 := by
    erw [sum_attach S (L.K c.val)]
    exact sum_le_hasSum S (fun t _ => L.pos _ _) (L.norm _)
  simp only [push,trace_sum,scale_trace,Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext t
    arg 2; ext x
    rw [sum_comm]
  conv_lhs =>
    arg 2; ext t
    rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sum_nonneg (fun i _ => diag_pos (hp _) i)) (sub c)

theorem contract (L : Kernel C T) {X Y : BlocksCQ C m e} {δ : ℝ} (h : nearBlocks X Y δ) :
    nearBlocks (relabel L X) (relabel L Y) δ := by
  classical
  intro S
  let B := S.biUnion L.src
  have hs (t : ↥S) : L.src t.val ⊆ B :=
    fun _ hc => mem_biUnion.mpr ⟨t.val,t.property,hc⟩
  obtain ⟨H,G,hp,gp,eq,hb⟩ := spectral_close (h B)
  apply close_spectral
  refine ⟨push L B S H,push L B S G,
    fun o => positive_sum _ _ (fun c => scale_pos (L.pos _ _) (hp _)),
    fun o => positive_sum _ _ (fun c => scale_pos (L.pos _ _) (gp _)),?_,
    (add_le_add (push_cost L B S H hp) (push_cost L B S G gp)).trans hb⟩
  rintro ⟨t,i,j⟩
  simp only [restrictBlocks,send_local L X B _ (hs t),send_local L Y B _ (hs t),
    push,← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  funext a b
  have g := congrFun (congrFun (eq (c,i,j)) a) b
  simp only [Pi.sub_apply,restrictBlocks] at g
  simp only [Pi.sub_apply,scale,← mul_sub,g]

theorem triangle {X Y Z : BlocksCQ T m e} {a b : ℝ}
    (h : nearBlocks X Y a) (g : nearBlocks Y Z b) : nearBlocks X Z (a+b) :=
  fun S => close_spectral (close_triangle (spectral_close (h S)) (spectral_close (g S)))

theorem weaken {X Y : BlocksCQ T m e} {a b : ℝ} (h : nearBlocks X Y a)
    (l : a ≤ b) : nearBlocks X Y b := by
  intro S
  obtain ⟨v,hv,g⟩ := h S
  exact ⟨v,hv,g.trans l⟩

def identity (T : Type) : Kernel T T := by
  classical
  exact ⟨fun c t => if t=c then 1 else 0,fun c t => by dsimp; split <;> norm_num,
    fun c => by simpa using (hasSum_ite_eq c (1:ℝ)),
    fun t => {t},fun c t h => if_neg (Ne.symm (by simpa using h))⟩

theorem unchanged (X : BlocksCQ T m e) : relabel (identity T) X = X := by
  classical
  funext t i j a b
  simp [relabel,send,identity,scale]

/- The kernel is public. It is fixed before the purifying input is chosen. -/
def Key (X : BlocksCQ C m e) (δ : ℝ) :=
  ∃ V : C → Loc (Fin e), (∀ c, positiveOp (V c)) ∧
    HasSum (fun c => traceR (V c)) 1 ∧ nearBlocks X (idealBlocks m V) δ

theorem transfer (L : Kernel C T) {X : BlocksCQ T m e} {Y : BlocksCQ C m e}
    {a b : ℝ} (g : nearBlocks X (relabel L Y) a) (h : Key Y b) : Key X (a+b) := by
  obtain ⟨V,hv,ht,d⟩ := h
  refine ⟨send L V,send_positive L V hv,send_normal L V hv ht,?_⟩
  rw [← send_ideal]
  exact triangle g (contract L d)

theorem reconstruction (L : Kernel C T) {X : BlocksCQ T m e} {Y Z : BlocksCQ C m e}
    {a b : ℝ} (fine : nearBlocks X (relabel L Z) a) (coarse : nearBlocks Z Y b) :
    nearBlocks X (relabel L Y) (a+b) :=
  triangle fine (contract L coarse)

structure Target (C : Type) (m e : ℕ) where
  f : ℝ
  X : BlocksCQ C m e

def Good (Y : Target C m e) (bell : Bool) (δ : ℝ) :=
  if bell then 1-δ ≤ Y.f else Key Y.X δ

def Tracks (Y : Target C m e) (L : Kernel C T) (bell : Bool) (η : ℝ)
    (F : T → ℝ) (X : BlocksCQ T m e) :=
  if bell then ∃ f, HasSum F f ∧ |f-Y.f| ≤ η
  else nearBlocks X (relabel L Y.X) η

theorem pass_limit (Y : Target C m e) (L : Kernel C T) (bell : Bool)
    {δ : ℝ} (F : T → ℝ) (X : BlocksCQ T m e)
    (g : Good Y bell (δ/2)) (h : Tracks Y L bell (δ/2) F X) :
    if bell then ∃ f, HasSum F f ∧ 1-δ ≤ f else Key X δ := by
  cases bell
  · simpa only [add_halves] using transfer L (show nearBlocks X (relabel L Y.X) (δ/2) from h)
      (show Key Y.X (δ/2) from g)
  · simp only [Tracks,Good,if_true] at h g ⊢
    obtain ⟨f,hf,b⟩ := h
    exact ⟨f,hf,by linarith [(abs_le.mp b).1]⟩

theorem constant_target (bell : Bool) {δ : ℝ} (F : T → ℝ) (X : BlocksCQ T m e)
    (h : if bell then ∃ f, HasSum F f ∧ 1-δ ≤ f else Key X δ) :
    ∃ Y : Target T m e, Good Y bell δ ∧ ∀ η : ℝ, 0 < η →
      Tracks Y (identity T) bell η F X := by
  cases bell
  · exact ⟨⟨0,X⟩,h,fun η hη => by
      simp only [Tracks,Bool.false_eq_true,if_false,unchanged]
      exact fun _ => spectral_self _ hη.le⟩
  · simp only [if_true] at h
    obtain ⟨f,hf,b⟩ := h
    exact ⟨⟨f,X⟩,b,fun η hη => ⟨f,hf,by simpa using hη.le⟩⟩


def beforeRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (C : Type) (Y : ∀ e, FlagSource xs n e → Target C m e),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ (∀ e S, Good (Y e S) bell δ) ∧
      ∀ η : ℝ, 0 < η → ∃ (T : Type) (A : T → Stopping.FlagLeaf xs n m) (L : Kernel C T),
        Nonempty (Stopping.FlagTree A) ∧
        ∀ e (S : FlagSource xs n e), HasSum (fun t => massOut (Stopping.generate A S t)) 1 ∧
          Tracks (Y e S) L bell η (fun t => Stopping.fidelity (Stopping.generate A S t)) (Stopping.blocks (Stopping.generate A S))

theorem before_iff (bell : Bool) (R : ℝ) :
    beforeRate xs bell R ↔ Stopping.FlagStopRate xs bell R := by
  constructor
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs (δ/2) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,C,Y,hm,hr,g,d⟩ := H n hn
    obtain ⟨T,A,L,u,w⟩ := d (δ/2) (by positivity)
    refine ⟨m,T,A,hm,hr,u,?_⟩
    intro e S
    have E := pass_limit (Y e S) L bell (fun t => Stopping.fidelity (Stopping.generate A S t)) (Stopping.blocks (Stopping.generate A S)) (g e S)
      ((w e S).2)
    refine ⟨(w e S).1,?_⟩
    unfold Stopping.Pass
    simpa only [Key] using E
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs δ hd
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,T,A,hm,hr,u,g⟩ := H n hn
    have G (e) (S : FlagSource xs n e) :=
      constant_target bell (δ := δ) (fun t => Stopping.fidelity (Stopping.generate A S t)) (Stopping.blocks (Stopping.generate A S))
        (by simpa only [Stopping.Pass,Key] using (g e S).2)
    choose Y hY hT using G
    refine ⟨m,T,Y,hm,hr,hY,?_⟩
    intro η hη
    exact ⟨T,A,identity T,u,fun e S => ⟨(g e S).1,hT e S η hη⟩⟩

def before (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | beforeRate xs bell R})

theorem before_eq (xs : List (Step (2*k))) (bell : Bool) :
    before xs bell = Stopping.initial xs bell := by
  simp only [before,Stopping.initial,before_iff]


def afterRate (xs : List (Step (2*k))) (bell : Bool) (R : ℝ) : Prop :=
  ∀ s < R, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (C : Type) (Y : ∀ e, Purification xs n e → Target C m e),
      0 < (m:ℝ) ∧ n*s ≤ Real.log m ∧ (∀ e S, Good (Y e S) bell δ) ∧
      ∀ η : ℝ, 0 < η → ∃ (T : Type) (A : T → Terminal xs n m) (L : Kernel C T),
        Nonempty (Unbounded A) ∧ HasSum (fun t => (A t).mass) 1 ∧
        ∀ e (S : Purification xs n e),
          Tracks (Y e S) L bell η (fun t => (A t).overlap S) (fun t => (A t).block S)

theorem after_iff (bell : Bool) (R : ℝ) :
    afterRate xs bell R ↔ UnboundedRate xs bell R := by
  constructor
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs (δ/2) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,C,Y,hm,hr,g,d⟩ := H n hn
    obtain ⟨T,A,L,u,a,w⟩ := d (δ/2) (by positivity)
    refine ⟨m,T,A,hm,hr,u,a,?_⟩
    intro e S
    have E := pass_limit (Y e S) L bell (fun t => (A t).overlap S) (fun t => (A t).block S) (g e S)
      (w e S)

    unfold TreeSuccess
    simpa only [Key] using E
  · intro h s hs δ hd
    obtain ⟨N,H⟩ := h s hs δ hd
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,T,A,hm,hr,u,a,g⟩ := H n hn
    have G (e) (S : Purification xs n e) :=
      constant_target bell (δ := δ) (fun t => (A t).overlap S) (fun t => (A t).block S)
        (by simpa only [TreeSuccess,Key] using g e S)
    choose Y hY hT using G
    refine ⟨m,T,Y,hm,hr,hY,?_⟩
    intro η hη
    exact ⟨T,A,identity T,u,a,fun e S => hT e S η hη⟩

def after (xs : List (Step (2*k))) (bell : Bool) :=
  sSup (insert 0 {R | afterRate xs bell R})

theorem after_eq (xs : List (Step (2*k))) (bell : Bool) :
    after xs bell = Stopping.residual xs bell := by
  simp only [after,Stopping.residual,after_iff]

/- A public uniform bit copied into both outputs, with trivial Eve space. -/
def forget : Kernel (Fin 2) Unit where
  K _ _ := 1
  pos _ _ := zero_le_one
  norm _ := by simp
  src _ := univ
  supp _ _ h := False.elim (h (mem_univ _))

def leaked : BlocksCQ (Fin 2) 2 1 :=
  fun t x y _ _ => if x=t ∧ y=t then 1/2 else 0

theorem forgotten_exact : Key (relabel forget leaked) 0 := by
  let V : Unit → Loc (Fin 1) := fun _ _ _ => 1
  have eq : relabel forget leaked = idealBlocks 2 V := by
    funext t x y a b
    fin_cases x <;> fin_cases y <;>
      norm_num [relabel,send,scale,sum_apply,forget,leaked,idealBlocks,V,Fin.sum_univ_two]
  have pos (u) : positiveOp (V u) := by
    refine ⟨1,fun _ _ => 1,?_⟩
    funext a b
    simp [V,gram]
  have tot : HasSum (fun u => traceR (V u)) 1 := by
    simp [traceR,V]
  rw [eq]
  exact ⟨V,pos,tot,fun S => spectral_self _ le_rfl⟩

theorem leaked_error {δ : ℝ} (h : Key leaked δ) : 1/2 ≤ δ := by
  obtain ⟨V,_,_,hc⟩ := h
  have H := marginal (spectral_close (hc univ))
  have tr (t x y : Fin 2) :
      traceR (leaked t x y) = if x=t ∧ y=t then 1/2 else 0 := by
    by_cases g : x=t ∧ y=t <;> simp [traceR,leaked,g,Complex.div_ofNat_re]
  let err := fun t x y : Fin 2 =>
    |(if x=t ∧ y=t then (1:ℝ)/2 else 0) - (if x=y then traceR (V t)/2 else 0)|
  have e : ∑ t, ∑ x, ∑ y, err t x y ≤ 2*δ := by
    rw [← sum_attach univ (fun t => ∑ x, ∑ y, err t x y)]
    simpa only [Fintype.sum_prod_type,restrictBlocks,tr,trace_block,Nat.cast_ofNat,err] using H
  have b (v : ℝ) : 1/2 ≤ |1/2-v/2| + |0-v/2| := by
    linarith [le_abs_self (1/2-v/2),neg_le_abs (0-v/2)]
  norm_num [Fin.sum_univ_two,err] at e
  have u := b (traceR (V 0))
  have v := b (traceR (V 1))
  norm_num at u v
  linarith

theorem no_simulator (L : Kernel Unit (Fin 2)) {δ : ℝ}
    (h : nearBlocks leaked (relabel L (relabel forget leaked)) δ) : 1/2 ≤ δ := by
  simpa using leaked_error (transfer L h forgotten_exact)


/- A deterministic grouping with finite fibres, including a many-to-one
   grouping of any finite stage of a protocol. -/
def group (f : T → C) (B : C → Finset T) (h : ∀ t, t ∈ B (f t)) : Kernel T C := by
  classical
  refine ⟨fun t c => if c=f t then 1 else 0,fun t c => by dsimp; split <;> norm_num,
    fun t => by simpa using (hasSum_ite_eq (f t) (1:ℝ)), B,?_⟩
  intro t c hc
  exact if_neg (show c ≠ f t by intro g; subst c; exact hc (h t))

/- The target is fixed. The approximating alphabet, simulator and
   private dimensions may all change as the stage increases. -/
theorem sequence_transfer {I : Type} {l : Filter I} [l.NeBot]
    {S : ℕ → Type} {U : I → Type}
    (X : ∀ i e, S e → BlocksCQ (U i) m e)
    (Y : ∀ e, S e → BlocksCQ C m e)
    (G : ∀ i, Kernel (U i) C) (L : ∀ i, Kernel C (U i))
    (conv : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ e s,
      nearBlocks (relabel (G i) (X i e s)) (Y e s) η)
    (leak : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ e s,
      nearBlocks (X i e s) (relabel (L i) (relabel (G i) (X i e s))) η)
    (η : ℝ) (hη : 0 < η) :
    ∃ i, ∀ e s, nearBlocks (X i e s) (relabel (L i) (Y e s)) η := by
  obtain ⟨i,hi,gi⟩ := ((conv (η/2) (by positivity)).and (leak (η/2) (by positivity))).exists
  exact ⟨i,fun e s => by simpa only [add_halves] using reconstruction (L i) (gi e s) (hi e s)⟩

theorem closed_bounds (k : ℕ) (θ : ℝ) (h : 0 < θ) (ht : θ < 1/3) :
    ∃ ys : List (Step (2*k)), ys.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := ys) (rho ys) ∧
      (∀ a b x y i j, (∑ c, flagged ys c a b x y i j) = rho ys a b x y i j) ∧
      (∀ bell, before ys bell = k * Real.log 2) ∧
      after ys true ≤ after ys false ∧ after ys false ≤ U (qdim k) θ := by
  simpa only [before_eq,after_eq] using Stopping.stopping_bounds k θ h ht

theorem closed_gap (C : ℝ) :
    ∃ (k : ℕ) (ys : List (Step (2*k))), DensityOK (xs := ys) (rho ys) ∧
      (∀ a b x y i j, (∑ c, flagged ys c a b x y i j) = rho ys a b x y i j) ∧
      after ys true ≤ after ys false ∧
      ∀ bell, before ys bell = k*Real.log 2 ∧
        C < (before ys bell - after ys bell) / Real.log 2 := by
  simpa only [before_eq,after_eq] using Stopping.stopping_gap C


variable {d b : ℕ}

/- A single test on unnormalized Choi blocks controls every finite
   reference system. K is the conjugated input amplitude matrix. -/
def budget (K : Op (Fin e) (Fin d)) := ∑ a, ∑ i, norm2 (K a i)

theorem trace_gram (K : Op (Fin e) (Fin d)) : traceR (gram K) = budget K := by
  simp [traceR,gram,budget,Complex.re_sum,norm2,sq]

theorem back_cost (K : Op (Fin e) (Fin d)) (hk : budget K ≤ 1)
    {M : Loc (Fin d)} (h : positiveOp M) : traceR (back K M) ≤ traceR M := by
  obtain ⟨l,J,rfl⟩ := h
  rw [← chain_gram,trace_gram,trace_gram]
  have hl : 0 ≤ budget J := by
    unfold budget norm2
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
  apply le_trans _ (mul_le_of_le_one_left hl hk)
  unfold budget
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  conv_rhs => arg 2; rw [sum_comm]
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  exact cauchy_complex (K a) (fun i => J i j)

def evaluate (K : Op (Fin e) (Fin d)) (X : BlocksCQ T m d) : BlocksCQ T m e :=
  fun t i j => back K (X t i j)

theorem back_rect (K : Op (Fin e) (Fin d)) {H : Loc (Fin d)} (h : positiveOp H) :
    positiveOp (back K H) := by
  obtain ⟨l,J,rfl⟩ := h
  rw [← chain_gram]
  exact gram_positive _

theorem uniform_reference (K : Op (Fin e) (Fin d)) (hk : budget K ≤ 1)
    {X Y : BlocksCQ T m d} {δ : ℝ} (h : nearBlocks X Y δ) :
    nearBlocks (evaluate K X) (evaluate K Y) δ := by
  intro S
  obtain ⟨H,G,hH,hG,g,b⟩ := spectral_close (h S)
  apply close_spectral
  refine ⟨fun o => back K (H o),fun o => back K (G o),
    fun o => back_rect K (hH o),fun o => back_rect K (hG o),?_,?_⟩
  · intro o
    have a := congrArg (back K) (g o)
    funext i j
    simpa only [restrictBlocks,evaluate,back,Pi.sub_apply,mul_sub,sum_sub_distrib] using
      congrFun (congrFun a i) j
  · exact (add_le_add (sum_le_sum (fun i _ => back_cost K hk (hH i)))
      (sum_le_sum (fun i _ => back_cost K hk (hG i)))).trans b

theorem evaluate_send (K : Op (Fin e) (Fin d)) (L : Kernel C T)
    (X : BlocksCQ C m d) : evaluate K (relabel L X) = relabel L (evaluate K X) := by
  funext t x y a b
  simp only [evaluate,relabel,send,back,sum_apply,scale,mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def choi (A : Op (Fin d) (Fin b)) : Loc (Fin d) :=
  fun i j => ∑ u, A i u * (starRingEnd ℂ) (A j u)

def applyInput (ψ : Op (Fin e) (Fin d)) (A : Op (Fin d) (Fin b)) :=
  choi (chain ψ A)

def reference (ψ : Op (Fin e) (Fin d)) : Op (Fin e) (Fin d) :=
  fun z i => (starRingEnd ℂ) (ψ z i)

theorem reference_budget (ψ : Op (Fin e) (Fin d)) :
    budget (reference ψ) = budget ψ := by
  simp [budget,reference,norm2]

theorem choi_input (ψ : Op (Fin e) (Fin d)) (A : Op (Fin d) (Fin b)) :
    applyInput ψ A = back (reference ψ) (choi A) := by
  funext z w
  simp only [applyInput,choi,chain,back,reference,map_sum,map_mul,
    Complex.conj_conj,mul_sum,sum_mul]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  simp only [mul_assoc,mul_comm,mul_left_comm]

theorem choi_transfer (G : Kernel T C) (L : Kernel C T)
    (A : T → Fin m → Fin m → Op (Fin d) (Fin b)) (Y : BlocksCQ C m d)
    {η ε : ℝ}
    (conv : nearBlocks (relabel G (fun t i j => choi (A t i j))) Y η)
    (leak : nearBlocks (fun t i j => choi (A t i j))
      (relabel L (relabel G (fun t i j => choi (A t i j)))) ε)
    (ψ : Op (Fin e) (Fin d)) (hp : budget ψ ≤ 1) :
    nearBlocks (fun t i j => applyInput ψ (A t i j))
      (relabel L (evaluate (reference ψ) Y)) (ε+η) := by
  have h := uniform_reference (reference ψ) (by rwa [reference_budget])
    (reconstruction L leak conv)
  rw [evaluate_send] at h
  simp only [choi_input]
  exact h

theorem closed_fraction (f : ℝ) (hf : f < 1/3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/3 ∧ ∃ K : ℕ, ∀ k ≥ K,
    ∃ xs : List (Step (2*k)), xs.length = ⌈32*(k:ℝ)/θ⌉₊ ∧
      DensityOK (xs := xs) (rho xs) ∧
      (∀ a b x y i j, (∑ c, flagged xs c a b x y i j) = rho xs a b x y i j) ∧
      after xs true ≤ after xs false ∧
      ∀ bell, before xs bell = k*Real.log 2 ∧
        after xs bell ≤ generalCapacity xs bell ∧
        f*k < (before xs bell - generalCapacity xs bell) / Real.log 2 := by
  simpa only [before_eq,after_eq] using Stopping.stopping_fraction f hf

theorem choi_sequence {I : Type} {l : Filter I} [l.NeBot] {U : I → Type}
    (X : ∀ i, BlocksCQ (U i) m d) (Y : BlocksCQ C m d)
    (G : ∀ i, Kernel (U i) C) (L : ∀ i, Kernel C (U i))
    (conv : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, nearBlocks (relabel (G i) (X i)) Y η)
    (leak : ∀ η : ℝ, 0 < η → ∀ᶠ i in l,
      nearBlocks (X i) (relabel (L i) (relabel (G i) (X i))) η)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in l, ∀ e (ψ : Op (Fin e) (Fin d)), budget ψ ≤ 1 →
      nearBlocks (evaluate (reference ψ) (X i)) (relabel (L i) (evaluate (reference ψ) Y)) η := by
  filter_upwards [conv (η/2) (by positivity),leak (η/2) (by positivity)] with i hi gi
  intro e ψ hp
  rw [← evaluate_send]
  apply uniform_reference _ (by rwa [reference_budget])
  simpa only [add_halves] using reconstruction (L i) gi hi

theorem leaked_valid :
    (∀ t x y, positiveOp (leaked t x y)) ∧
    (∑ t, ∑ x, ∑ y, traceR (leaked t x y)) = 1 := by
  constructor
  · intro t x y
    have h : positiveOp (fun _ _ : Fin 1 => (1:ℂ)) := by
      refine ⟨1,fun _ _ => 1,?_⟩
      funext a b
      simp [gram]
    let v : ℝ := if x=t ∧ y=t then 1/2 else 0
    have g : 0 ≤ v := by dsimp [v]; split <;> norm_num
    have E : leaked t x y = scale v (fun _ _ => 1) := by
      funext a b
      by_cases u : x=t ∧ y=t <;> simp [scale,leaked,v,u]
    rw [E]
    exact scale_pos g h
  · norm_num [Fin.sum_univ_two,traceR,leaked,Complex.div_ofNat_re]

end Lockability.Instrument.Closure

#print axioms Lockability.Instrument.Closure.scale_pos
#print axioms Lockability.Instrument.Closure.scale_trace
#print axioms Lockability.Instrument.Closure.positive_sum
#print axioms Lockability.Instrument.Closure.trace_sum
#print axioms Lockability.Instrument.Closure.send_positive
#print axioms Lockability.Instrument.Closure.send_normal
#print axioms Lockability.Instrument.Closure.send_ideal
#print axioms Lockability.Instrument.Closure.send_local
#print axioms Lockability.Instrument.Closure.push_cost
#print axioms Lockability.Instrument.Closure.contract
#print axioms Lockability.Instrument.Closure.triangle
#print axioms Lockability.Instrument.Closure.weaken
#print axioms Lockability.Instrument.Closure.unchanged
#print axioms Lockability.Instrument.Closure.transfer
#print axioms Lockability.Instrument.Closure.reconstruction
#print axioms Lockability.Instrument.Closure.pass_limit
#print axioms Lockability.Instrument.Closure.constant_target
#print axioms Lockability.Instrument.Closure.before_iff
#print axioms Lockability.Instrument.Closure.before_eq
#print axioms Lockability.Instrument.Closure.after_iff
#print axioms Lockability.Instrument.Closure.after_eq
#print axioms Lockability.Instrument.Closure.forgotten_exact
#print axioms Lockability.Instrument.Closure.leaked_error
#print axioms Lockability.Instrument.Closure.no_simulator
#print axioms Lockability.Instrument.Closure.sequence_transfer
#print axioms Lockability.Instrument.Closure.closed_bounds
#print axioms Lockability.Instrument.Closure.closed_gap
#print axioms Lockability.Instrument.Closure.trace_gram
#print axioms Lockability.Instrument.Closure.back_cost
#print axioms Lockability.Instrument.Closure.back_rect
#print axioms Lockability.Instrument.Closure.uniform_reference
#print axioms Lockability.Instrument.Closure.evaluate_send
#print axioms Lockability.Instrument.Closure.reference_budget
#print axioms Lockability.Instrument.Closure.choi_input
#print axioms Lockability.Instrument.Closure.choi_transfer
#print axioms Lockability.Instrument.Closure.closed_fraction
#print axioms Lockability.Instrument.Closure.choi_sequence
#print axioms Lockability.Instrument.Closure.leaked_valid
