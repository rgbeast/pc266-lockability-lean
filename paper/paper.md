---
title: "One-Bit Lockability of Two-Way Entanglement and Secret Key Distillation"
subtitle: "A Lean verification of Liu, Yu and Qiao for discrete stopping protocols (PC-266)"
author:
  - Grigory I. Rubtsov
  - Institute for Nuclear Research of the Russian Academy of Sciences
  - "[ORCID 0000-0002-6106-2673](https://orcid.org/0000-0002-6106-2673)"
date: "18 December 2026"
mainfont: DejaVu Serif
monofont: DejaVu Sans Mono
fontsize: 10pt
numbersections: true
geometry: margin=19mm
papersize: a4
colorlinks: true
abstract: |
  Can discarding one qubit per copy reduce both two-way distillable entanglement and secret key by arbitrarily many bits per copy? For Physics Commons PC-266 we study the construction of Liu, Yu and Qiao. We optimize both tasks before and after the loss over the same class of adaptive, discrete local instruments with public communication. Local systems are finite at each node. The number of messages can be unbounded, with termination required almost surely on the input. Eve holds a purification and the full public transcript. For each fixed $0<f<1/3$ and all sufficiently large $k$, both initial rates are $k$ bits per copy and discarding Alice's classical flag reduces each by more than $fk$. We prove equality of achievable rate sets under a specified approximation of the outputs. For key distillation a public stochastic map must simulate the transcript uniformly over finite purifications. For Bell distillation the approximation controls the Bell projection probability. We establish this equality separately for binary trees and for discrete completely positive (CP) instruments. Whether these two classes have the same rates remains open here. Equivalence to the linked limits of Chitambar et al. or to the topological closure of LOCC is outside this verification. Lean 4 confirms simultaneous lockability in the discrete CP model. For every prescribed loss in bits per copy, there is a single state for which discarding one classical bit per copy reduces both capacities by more than that amount.
---

# Introduction

Physics Commons PC-266 [\[1\]][pc] asks whether discarding a single local
qubit can cause an unbounded loss of two-way distillable entanglement
or secret key per copy. See also Open Quantum Problems [\[2\]][oqp].
Liu, Yu and Qiao claim simultaneous lockability in Theorem 1 of [\[3\]][liu]. Their construction uses a classical bit
$C$ held by Alice. With $C$, a sequence of local measurements and public messages recovers the label
of a Pauli error. Without $C$, a collective test bounds both rates.

Our aim is to verify in Lean Eqs. (15)–(17) of Theorem 1 in [\[3\]][liu] for the
protocol class specified in Section 2. We use version 1 of the
preprint. The construction and the quantitative bound are due to
Liu, Yu and Qiao.

**Protocol classes.** Liu et al. [\[3\]][liu] allow any number of rounds of
two-way public communication (pp. 1–2). In Sections 2.1–2.2 of [\[4\]][clm], Chitambar et al. define LOCC using linked finite-round instruments
and convergence after grouping outcomes. In our stopping model each
completed history has finite length and the total completion
probability on the source is one. The full public history enters the
key error. Section 5 proves a rate equivalence for a specified
approximation with public transcript simulation. It applies separately
to binary stopping trees and discrete CP trees. We establish neither
an equivalence between these two tree classes nor an identification
of either class with the linked-limit definition or its closure.

\newpage

## Main theorem

Let $D$ and $K$ denote the Bell and secret key capacities of Section 2
in **nats per copy**. Write $d=2^k$ and
$$
 U(d,\theta)=
 \frac{\frac13\ln(3d^2+3d+1)+\ln(1+1/d)}{1-\theta}.
$$

**Theorem 1** (`cp_lockability`). For every $k\in\mathbb N$ and
$0<\theta<1/3$ there is a list $s$ of $\lceil32k/\theta\rceil$
encoding steps defining a flagged state $\Omega_s$ and a residual
state $\rho_s=\operatorname{Tr}_C\Omega_s$ such that
$$
 \begin{aligned}
 D(CA:B)_{\Omega_s}&=K(CA:B)_{\Omega_s}=k\ln 2,\\
 D(A:B)_{\rho_s}&\le K(A:B)_{\rho_s}\le U(d,\theta).
 \end{aligned}
$$

**Corollary 1** (`cp_loss`, `cp_unbounded_loss`). Define the loss in
bits for $E\in\{D,K\}$ by
$$
 \Delta_E(s)=\frac{E(CA:B)_{\Omega_s}-E(A:B)_{\rho_s}}{\ln 2}.
$$
For each $f<1/3$ there exist $0<\theta<1/3$ and $k_0$ such that for
every $k\ge k_0$ a single list of the stated length satisfies
$\Delta_D(s)>fk$ and $\Delta_K(s)>fk$, with both initial capacities
equal to $k\ln 2$. For each real $c$ there is a single instance
with $\Delta_D(s)>c$ and $\Delta_K(s)>c$.

**Structure of the verification.** Section 2 defines the operational
quantifiers. Sections 3 and 4 follow the encoding, decoding and
collective converse of Liu et al. [\[3\]][liu]. Section 4 specifies the weaker
test statement used in place of their full Lemma 1. Section 5 proves
the rate equivalences. Section 6 states independent conditional
results about limits. Section 7 summarizes the Lean results and Section 8 lists the open questions.
Names in monospace identify Lean declarations. The displayed
statements and proof steps below refer to those declarations.
The descriptions of other authors' definitions specify the objects
of comparison.

# Discrete protocols and rates

## Sources and transcripts

For a fixed code $s$ the two inputs at length $n$ are
$\Omega_s^{\otimes n}$ and $\rho_s^{\otimes n}$. The former has an
independent flag in each copy. In `FlagSource` the amplitudes
$\psi(u,a)$ satisfy the marginal identity
$\sum_a\psi(u,a)\overline{\psi(v,a)}=\mathrm{fullMatrix}(s,n)_{uv}$.
For the residual source `Purification` fixes the reduced quadratic
form for every complex input row. Eve's dimension $e$ is finite.
Existence is proved by `flag_source_exists` and `purification_exists`.

For complex matrices, positivity in Lean means the existence of a
finite Gram factor (`positiveOp`). Both inputs use `CPTree`. A node specifies two finite local systems,
the CP maps along each local path, a depth and the set of completed
histories below it. The root uses the two local input spaces of all
$n$ copies. One sender at a time applies a discrete instrument with
coefficients
$$
 C_i(u,v;x,y)=\langle x|\mathcal E_i(|u\rangle\langle v|)|y\rangle,
 \qquad \sum_i\sum_x C_i(u,v;x,x)=\mathbf1_{u=v}.
$$
Here $i$ is the public outcome. Each map preserves Gram positivity
under extension by the identity on every finite reference system
(`completelyPositive`, `CPChoice`). Its output dimension may depend
on $i$. The other laboratory retains its system. At a leaf each
party applies a trace-preserving channel to a register of dimension
$m\ge1$ (`CPEnd`). The same $m$ applies to all leaves of the block.

For a node with history set $S$, the child for message $i$ has set
$\{t\in S:\operatorname{label}(t)=i\}$. A leaf has set $\{t\}$.
At an internal node of depth $j$, each $t\in S$ satisfies
$j<\operatorname{len}(t)$ for a prescribed integer bound depending
on $t$ (`CPNext`). There is no common depth bound or mean-depth
hypothesis. Sums over outcomes and histories use `HasSum`, the limit
over finite subsets. This convention admits finite and countable
alphabets. No measure on a continuum of outcomes is supplied.

## Output tests

Let $L_t,R_t$ be the local coefficient maps obtained by composing the
selected outcomes and terminal channels (`routeCoeff`, `finalCoeff`).
With $u_A,u_B$ the two local register indices, put
$$
 W_t(xy,a;zw,b)=\sum_{u,v}\psi(u,a)\overline{\psi(v,b)}
    L_t(u_A,v_A;x,z)R_t(u_B,v_B;y,w).
$$
The register assignment in `flagDensity` puts $C$ on Alice's side.
`cpDensity` uses the residual input. In either case require
$\sum_t\operatorname{Tr}W_t=1$ on the specified source. No
renormalization on a selected set of histories is permitted.

**Bell test.** The required projection probability is
$$
 F=\sum_t\frac1m\sum_{a,x,y}\operatorname{Re}W_t(xx,a;yy,a)
 \ \ge\ 1-\varepsilon .
$$

**Key test.** Write $E_{txy}(a,b)=W_t(xy,a;xy,b)$. There must exist
positive Eve blocks $V_t$ with $\sum_t\operatorname{Tr}V_t=1$ such
that for every finite $S\subseteq T$,
$$
 \frac12\sum_{t\in S}\sum_{x,y}
 \left\|E_{txy}-\mathbf1_{x=y}V_t/m\right\|_1\le\varepsilon .
$$
The same family $V$ is used for every $S$. The ideal Eve and
transcript marginal is free subject to positivity and normalization.
`nearBlocks` uses `spectralClose` on each finite restriction.
`distance_iff` and `canonical_spectrum` give the positive
decomposition criterion for Hermitian difference blocks $D_o$,
$o=(t,x,y)$,
$$
 D_o=H_o-G_o,\quad H_o,G_o\succeq0,\qquad
 \sum_o\operatorname{Tr}(H_o+G_o)\le2\varepsilon .
$$

## Rate quantifiers

For either input and task the rate predicate is
$$
 \begin{aligned}
 &\forall s'<R\ \forall\varepsilon>0\ \exists N\ \forall n\ge N\
   \exists m\ge1,\ T,\ P,\\
 &\quad \ln m\ge ns',\quad P\text{ admits a CP tree},\\
 &\quad \forall e\ \forall\psi\text{ purifying the input},\quad
   \sum_t\operatorname{Tr}W_t=1\quad\text{and the selected test holds}.
 \end{aligned}
$$
In particular the protocol is fixed before the purification is
chosen. The ideal blocks may depend on the purification.
`FlagCPRate` uses `FlagCPSuccess` and `CPRate` uses `CPSuccess`.
Each capacity is the supremum of the corresponding rate set with
zero adjoined (`cpInitial`, `cpCapacity`). The task index is
`true` for $D$ and `false` for $K$.

## Realization by amplitude maps

**Lemma 1** (`choi_factor`, `branch_gram`, `route_factor`).
For every public outcome there is a finite family $K_{ij}$ such that
$$
 C_i(u,v;x,y)=\sum_j K_{ij}(x,u)\overline{K_{ij}(y,v)}.
$$
The family satisfies the instrument completeness condition
(`compileChoice`). For previous cumulative operators $A_h$, the new
family at $i$ is $K_{ij}A_h$ with private indices $(h,j)$.

**Proof.** `choi_factor` applies complete positivity to the Gram
matrix of the vector with coordinates $\mathbf1_{u=v}$. The output
Gram factor gives the displayed coefficients. `branch_gram` sums
over the output diagonal. `route_factor` proves the composition
identity by induction on the path, exchanging the input and private
sums via `exchange_pairs`. `cp_compile` realizes the tree with these
families. `kraus_compile` stores the private indices locally, with
the identity action on earlier discarded indices (`kept_chain`).
The resulting public outcome is still $i$.

For each terminal record the sum over the two private indices gives
the entire matrix $W_t$ (`cp_density`, `flag_density`).
`cp_mass`, `cp_success` and `flag_transfer` identify the normalization
and both tests with those on the terminal amplitude maps.


# The flagged state

## Encoding and exact recovery

Fix a list $s$ of $r$ pairs of binary columns of length $2k$.
Put $q=2^{2k}$ and $D_{\rm aux}=q^2 64^r$. The two classical registers
index the auxiliary blocks. For a Pauli label $h$, let $B_h$ be
the matrix $B_h(x,y)=\mathrm{amp}(h,x)\mathrm{amp}(h,y)/d$
of the signed Bell vector (`amp`, `amp_norm`).
Write $P_h,R_h$ for the row and column readout projectors. In the block notation of `density`, `flagged`
and `rho` the states are
$$
 \sigma_0=D_{\rm aux}^{-1}\sum_h B_h\otimes P_h,\qquad
 \sigma_1=D_{\rm aux}^{-1}\sum_h B_h\otimes R_h,
$$
$$
 \Omega_s=\tfrac12\sum_c|c\rangle\langle c|\otimes\sigma_c,\qquad
 \rho_s=\tfrac12(\sigma_0+\sigma_1).
$$
Here is the explicit selection rule (`projector`, `jointSign`,
`selectP`, `select_proj`). On three-bit strings define
$L_0(z)=(0,z_1,z_2)$ and $L_1(z)=(z_3,0,0)$. In the basis of
pairs of three-bit strings put
$$
 M_L(ab,cd)=\mathbf1_{a\oplus b=c\oplus d}
             \mathbf1_{a\oplus c=L(a\oplus b)} .
$$
In a classical block $(a,b)$ take $(L,u,s_j')=(L_0,a,s_{j,1})$
for $P_h$ and $(L_1,b,s_{j,2})$ for $R_h$. Sum
$\bigotimes_j (I+(-1)^{z_j}M_L)/2$ over the words $z$ satisfying
$$
 (-1)^{u_i}(-1)^{h_i}\prod_{j:z_j=1}(-1)^{(s_j')_i}=1
 \qquad(1\le i\le 2k).
$$

`branches_valid`, `flag_psd`, `flag_trace`, `rho_valid` and
`discard` give positivity, normalization and the discard identity.
For all $j,l$, `Stopping.array_traces` proves Eq. (8) of [\[3\]][liu],
$$
 \operatorname{Tr}P_j=\operatorname{Tr}R_l=D_{\rm aux}/q,\qquad
 \operatorname{Tr}(P_j R_l)=D_{\rm aux}/q^2 .
$$

**Lemma 2** (`flagged_exact`, `exchange_cp`, `flag_cp_lower`).
For every $s,n$ the repeated decoder has $m=d^n$, Bell probability
one and key error zero on every flagged purification. The rate
$k\ln 2$ is achievable in both tasks.

**Proof.** The local exchange in `decoder` has three public messages.
The order of control, probe and target is $(1,3,2)$ for a row and
$(3,2,1)$ for a column.

1. Alice announces the flag, the classical labels and the local
   control and probe outcomes. Controls are measured in the
   computational basis. The row probe is measured in the $X$ basis.
   The column probe has deterministic output.
2. Bob measures the corresponding controls and probes. Let $u$ be
   the control parity and $v$ the row probe parity, with $v=0$ for
   columns. Bob measures $i^{uv}Z^vX^u$ on the target and announces
   his outcomes.
3. Alice measures the same target observable and announces the result.
   The decoded bit is the target parity plus $uv$ modulo two. Bob
   applies the inverse signed permutation for the decoded label.

`site_aggregate` and `transcript_effect` sum the private and public
indices for the specified readout. `sum_tags` restricts the classical
registers to the input block. For the parallel exchange, `actual_matrix`
computes the reduced entries
$$
 [\rho_{\rm out}]_{xy,uv}=m^{-1}\mathbf1_{x=y}\mathbf1_{u=v}.
$$
`decoder_secure` and `flagged_exact` give the two exact tests.
`channel_positive` proves complete positivity after tracing the private
register. `three_tree` constructs a CP tree for the exchange.
`exchange_cp` identifies both local coefficient maps at each transcript.
`flag_transfer` and `slice_pass` give the required tests on this tree.
The length identity $\ln m=nk\ln 2$ is `size_rate`.

## Bell and key ordering

**Lemma 3** (`Stopping.convert`, `cp_order`, `flag_cp_order`).
On either source a Bell protocol with deficit at most $\eta^2$,
$0<\eta<1$, gives a key protocol with error at most $\eta$ on
the same tree. Each achievable Bell rate is an achievable key rate.

**Proof.** Write $u_t$ for the output amplitude at history $t$,
$b_t$ for its Bell weight and $F=\sum_t b_t$. Set $s_0=\sqrt F$
and $v_t=\Pi_{\rm Bell}u_t/s_0$. The identities
$$
 \|v_t\|^2=b_t/s_0^2,\qquad
 \operatorname{Re}\langle u_t,v_t\rangle=b_t/s_0
$$
are `Stopping.projected_mass` and `Stopping.projected_overlap`.
The projected blocks give ideal key blocks (`Stopping.projected_ideal`).
Choose real $a,b$ with $a^2-b^2=1$ and
$a^2+b^2+2ab s_0\le\eta$ (`mix_params`). The blocks of
$au_t+bv_t$ and $bu_t+av_t$ give the two positive parts of the
difference. `Stopping.mixed_diff`, `Stopping.mixed_series` and
`Stopping.partial_cost` bound their combined trace on every finite
restriction by $2\eta$. The rate proofs take
$\eta=\min(\varepsilon,1/2)$.

## Upper bound with the flag

**Lemma 4** (`flag_cp_key_upper`, `flag_cp_capacity`).
Both initial capacities equal $k\ln 2$.

**Proof.** Use the purification `seedSource`. Its construction uses
the product decomposition of the auxiliary readout effects
(`aux_split`), the local factors of the sampled states
(`sample_factor`) and their normalized product distribution
(`seed_distribution`). The sum over the sample words reproduces
the full input matrix (`prepare_exact`).

Fix a public history $t$ and a seed coordinate $z$. The amplitude
on this branch is a sum of $d^n$ product vectors
(`source_split`, `Stopping.generated_rank`). Write $p_{tz}(x,y)$
for the output weights on the branch and $a_{tz}$ for its mass.
`Stopping.root_budget` gives
$$
 \sum_x\sqrt{p_{tz}(x,x)}\le\sqrt{d^n a_{tz}} .
$$
For the ideal Eve block $V_t$, put
$$
 v_t=\operatorname{Tr}V_t,\qquad a_t=\sum_z a_{tz},\qquad
 c_t=\sum_{z,x}\min\{p_{tz}(x,x),(V_t)_{zz}/m\}.
$$
By `Stopping.key_branch`, `Stopping.common_upper` and
`Stopping.common_lower` we have
$$
 2c_t\le \sqrt{d^n/m}\,(a_t+v_t),\qquad
 \sum_{t\in S}(a_t+v_t-2c_t)\le 2\varepsilon .
$$
With both total masses equal to one, `Stopping.key_bound` yields
$1-\varepsilon\le\sqrt{d^n/m}$. In `flag_cp_key_upper` the choice
$\varepsilon=1/2$ gives $m\le4d^n$. A proposed rate strictly above
$k\ln2$ violates this bound at a sufficiently large block length.
`flag_cp_capacity` takes the supremum using Lemmas 2 and 3.

# The residual converse

## The formal test predicate

Let $Q$ be a real coefficient table on $n$ copies of `Slot`.
Write $Q[M_1,\ldots,M_n]$ for its contraction with the product
of the indicated matrices. For every collection of positive real
symmetric single-copy block matrices $M_i$ require
$$
 0\le Q[J M_1,\ldots,J M_n]\le\prod_i\operatorname{Tr}M_i,
 \qquad J\in\{\mathrm{id},\Gamma_B\}.
$$
Here $\Gamma_B$ exchanges Bob's matrix indices. This is
`Lockability.PPT`, defined by two instances of `ProductEffect`.
The factors are indexed by copies. $Q$ may act collectively.
Set $p=Q[\rho_s,\ldots,\rho_s]$ and $t=Q[\omega,\ldots,\omega]$
for the normalized white input $\omega$.

**Lemma 5** (`message_test`). For either task, a residual tree
satisfying the test of Section 2 with error at most $1/256$
admits a table satisfying the above predicate and
$$
 p\ge5/8,\qquad t\le4/m .
$$

**Proof.** Apply `cp_compile` and `kraus_compile`. On the white
input the joint weights at record $u$ have the product form
$a_u(x)b_u(y)$ (`Terminal.weights`). Write $\pi_u$ for the normalized
left weights, with the uniform fallback at zero total weight (`law`).
Select $x=y$ with $\pi_u(x)\le4/m$ (`Terminal.pass`).
`Terminal.white_bound` gives the white estimate relative to the
record mass.

For a finite collection of terminal records, partition by the next
message. `message_gram` expresses completeness after composition.
`message_fibres` bounds the finite sum over occupied children by
the parent weight. Induction on a bound on the selected lengths gives
`message_bound` and `message_budget` in both orientations. The selected
finite sum of effects satisfies the test predicate (`budget_test`).
This step uses no stopping assumption on white noise.

Write $a_u,b_u'$ for actual mass and Bell weight, $v_u$ for ideal
mass and $d_u$ for the unhalved marginal key error. The two respective
lower bounds for accepted mass are
$$
 \tfrac{27}{40}b_u'-9(a_u-b_u'),\qquad
 \tfrac34 v_u-d_u
$$
(`Terminal.bell_bound`, `Terminal.key_bound`). `budget_select`
selects a finite collection with Bell weight above $199/200$
or ideal mass above $15/16$, respectively. `block_pass` controls
the marginal key error from the Eve blocks. These bounds give
the stated constants.

**Comparison with Lemma 1 of [\[3\]][liu].** The threshold is
their $L=4$. The conclusion used here is the product-input predicate
and the two numerical bounds above. Full operator order on arbitrary
collective inputs and the one-shot inequality for every $L>1$ are
outside this lemma.

## Collective estimate and rates

**Lemma 6** (`collective_certificate`). For $0<\theta<1$ there
exists one list $s$ of length $\lceil32k/\theta\rceil$ with
`DensityOK` for $\rho_s$ such that for every $n,Q$ satisfying the
test predicate and every cutoff $\ell$,
$$
 p\le 2(1-b_\ell)+g^\ell(1+1/d)^n t^{1-\theta},\qquad
 g=3d^2+3d+1,\quad b_\ell=B_n(\mathbf1_{x\le\ell}).
$$
Here `binom` and `mass` use the recursion
$$
 B_0(h)=h(0),\qquad B_{n+1}(h)=(2B_n(h)+B_n(x\mapsto h(x+1)))/3 .
$$
For this list, `TestRate` at $R$ implies $R\le U(d,\theta)$.
The predicate `TestRate` requires for every $s'<R$ and every $N$
a length $n\ge N$, a real $M>0$ and a test with
$ns'\le\ln M$, $p\ge5/8$ and $t\le4/M$.

**Proof.** In `ready` the single-copy data are
$R_0=\rho_s$, $\tau$ from `density` with the cell choice $qP_h R_h$
in place of $P_h$, the majorant $F$ and $\omega=I/(qD_{\rm aux})$.
For nonempty coordinate sets $u,v$ let
$\alpha_j=\prod_{i\in u}(-1)^{(s_{j,1})_i}$ and
$\beta_j=\prod_{i\in v}(-1)^{(s_{j,2})_i}$. With $S$ the set of such
pairs, `mean_factor` and `choose_code` give a list of length $r$ with
$$
 \sum_{(u,v)\in S}\prod_j
 \frac{7+\alpha_j+\beta_j-\alpha_j\beta_j}{8}
 \le |S|(7/8)^r .
$$
In each classical block `majorF` is diagonal in the Bell register's
computational basis with identical blocks
$d\sum_{(u,v)\in S}\bigotimes_j A_j(u,v)/(qD_{\rm aux})$.
Here `localAbs` selects the fixed site matrix `Cmat` when both
signs are negative and the identity otherwise. Its entry at
$(ab,cd)$ is one if $a\oplus b=c\oplus d$ has even parity and
$a\oplus c$ has three equal bits, and zero otherwise (`modulus`, `entry`).
The code selection and estimates in `density_certificate` and
`F_order` give
$$
 0\le\operatorname{Tr} F\le d^{5-6/\theta},\qquad
 d^5\omega\pm F^{\Gamma_B}\succeq0 .
$$
Set $H=(\omega+F)^{\Gamma_B}$. The sign expansion and interpolation
in `ppt_sum` give
$Q[H,\ldots,H]\le(1+1/d)^n t^{1-\theta}$.

For $v_0=(\sqrt{2/3},\sqrt{1/3})$ and
$v_1=(\sqrt{1/3},-\sqrt{2/3})$ define the auxiliary array
$W=v_0v_0^\top R_0-v_1v_1^\top\tau$.
Let $w$ be $v_0^{\otimes n}$ restricted to words of weight at most
$\ell$. Write
$$
 P_w(A)=\sum_{x,y} w_x w_y Q[A_{x_1y_1},\ldots,A_{x_ny_n}].
$$
The cut mass and squared overlap are $b_\ell$ and $b_\ell^2$
(`cut_mass`, `all_zero`). The compression estimates
`lower_press`, `press_compare` and `upper_press` give
$$
 \begin{aligned}
 b_\ell^2 p-(b_\ell-b_\ell^2)&\le P_w(W),\\
 |P_w(W)|&\le P_w(\operatorname{diag}(H,gH))
 \le b_\ell g^\ell Q[H,\ldots,H].
 \end{aligned}
$$
The middle comparison uses the signed single-copy inequalities
`slot_coeff` in the four-term expansion `four_terms`.
`discard_mass` gives the asserted bound in `finite_converse`.
`rate_tests` takes $\ell=\lceil(1/3+\delta)n\rceil$ with
$\delta>0$ chosen from the proposed excess rate. The binomial
estimate `tail` gives $b_\ell\ge15/16$ for sufficiently large
$n$. The hypotheses of `TestRate` give (`log_bound`)
$$
 (1-\theta)\ln M
 \le \ell\ln g+n\ln(1+1/d)+(1-\theta)\ln4-\ln(1/2) .
$$
The choice of $\delta$ and the lower bound on $n$ contradict
$ns'\le\ln M$ for the intermediate rate $U(d,\theta)<s'<R$
(`rate_tests`).

**Proof of Theorem 1.** For the list from Lemma 6, `cp_inclusion`,
`kraus_inclusion` and `message_reduction` give `TestRate` for each
achievable residual key rate. `upper_nonneg` includes zero in the
bound. `cp_lockability` uses this upper bound to pass the rate
inclusion of Lemma 3 to the suprema. Lemma 4 supplies the initial
equalities on the same list.

**Proof of Corollary 1.** `fraction_upper` chooses $\theta$ and
$k_0$ for the prescribed $f$. `cp_loss` applies the estimate to
each residual capacity. `cp_unbounded_loss` specializes to $f=1/4$
and chooses $k=k_0+j$ with $j>4c$.


# Rate equivalence under public transcript simulation

## The approximation rule

Fix a tree class. The first choice is `CPTree`. The second uses the
binary stopping protocols of `Stopping.FlagStopRate` and
`UnboundedRate`, with local amplitude maps, complete
binary splits and terminal local isometries. On the residual
binary tree the mass condition is $\sum_t\mathrm{mass}(P_t)=1$
for the source, with the tests quantified over its purifications.
`message_inclusion` embeds residual binary rates into `MessageRate`,
the model with one coherent map per message.

Keep the quantifiers through $n$ and the size constraint of Section 2.
Choose $m$, a target alphabet $C'$ and a family of targets indexed by
finite purifications $\psi$. For the Bell task the target number
$f_\psi$ must satisfy $f_\psi\ge1-\delta$. For key, the target array
$Y^\psi_{cxy}$ must pass the key test at error $\delta$ on $C'$.
These are the conditions `Closure.Good`. No common target channel is
required.

For every $\eta>0$ there must exist a single tree of the chosen class
and a public kernel $L$ working for **all** $\psi$. Require
$L(t\mid c)\ge0$, $\sum_t L(t\mid c)=1$ and finite incoming support
$\{c:L(t\mid c)\ne0\}$ for each actual history $t$. Require actual
mass one and the corresponding condition `Closure.Tracks`,
$$
 \begin{aligned}
 D:\quad &|F^\psi-f_\psi|\le\eta,\\
 K:\quad &\operatorname{nearBlocks}(E^\psi,LY^\psi,\eta),\qquad
 (LY^\psi)_{txy}=\sum_c L(t\mid c)Y^\psi_{cxy}.
 \end{aligned}
$$
Here `nearBlocks` compares the two arrays on every finite restriction
as in Section 2. The kernel sees only $c$.

**Theorem 2.** For each source and task, the achievable rates under
this rule coincide with the stopping rates of the chosen class.
The corresponding suprema with zero adjoined are equal.

| Trees | Flagged input | Residual input |
|:---|:---|:---|
| CP | `flagSim_iff`, `flagSim_eq` | `residualSim_iff`, `residualSim_eq` |
| Binary | `Closure.before_iff`, `Closure.before_eq` | `Closure.after_iff`, `Closure.after_eq` |

**Proof.** For a stopping protocol choose its own output as target
and the identity kernel (`constant_target`). Conversely, choose target
and tracking errors $\delta/2$ each. `contract` pushes the positive
decompositions through $L$ on the finite union of incoming supports.
`send_normal` and `send_ideal` preserve normalized ideal keys.
`transfer` adds the tracking error to the target error.
`pass_limit` gives the test at error $\delta$ in both tasks.
The four rate equivalences are applied inside the definitions of
the suprema. `Closure.closed_bounds` and `Closure.closed_gap`
give the bound and unbounded loss for the binary approximation rule.

## A sufficient condition and a counterexample

Write $A_i\simeq B_i$ when for every $\eta>0$ the predicate
`nearBlocks` at tolerance $\eta$ holds eventually. Let $X_i,Y$ be
Choi block arrays on a common finite input. For public kernels
$G_i,L_i$ in opposite directions assume
$$
 G_iX_i\simeq Y,\qquad X_i\simeq L_iG_iX_i .
$$
Then for every $\eta>0$, eventually the evaluated $X_i$ and the
relabelled evaluated $Y$ are within $\eta$ simultaneously for all
finite reference matrices $\psi$ of squared Frobenius norm at most
one (`Closure.choi_sequence`). Evaluation acts by $J\mapsto\psi J\psi^*$.
The proof uses `evaluate_send`, `uniform_reference` and the two
hypotheses at $\eta/2$.

For a uniform bit copied into $X,Y,T$ with trivial quantum side
information, grouping away $T$ gives an ideal key (`forgotten_exact`).
The full output has error at least $1/2$ against every ideal key
(`leaked_error`). Its distance from every public reconstruction
of the grouped output is at least $1/2$ (`no_simulator`).


# Conditional results for limiting records

These propositions concern a fixed residual block of length $n$ and
$m>0$ symbols. They are independent of the proof of Theorem 1.
The conclusions about measured probabilities do not assert secrecy
against a quantum reference.

## Finite stages

Let stage $i$ consist of finitely many terminal product maps satisfying
the completeness identity `CompleteSeries` (`Prefix.Stage`).
Write $P_i(t,x,y)$ for the actual law, $w_i(t)$ for the white
record law and $p_{it}$ for Alice's conditional white law, uniform at
zero weight. Let $\pi_{ji}$ take stage-$i$ records to stage-$j$ records.
Assume `Prefix.Approx` for each $j$, i.e. for some table $d_j$ and
probability law $v_j$,
$$
 \sum_{t:\pi_{ji}t=u}P_i(t,x,x)\longrightarrow d_j(u,x),\qquad
 \sum_{u,x}|d_j(u,x)-v_j(u)/m|\le\delta .
$$

**Proposition 1** (`Prefix.extract`). Assume $\delta<1/24$.
Suppose there are probability vectors $a_{ju}$ such that for every
$\epsilon>0$ some fixed $j$ satisfies, eventually in $i$,
$$
 \sum_t w_i(t)\|p_{it}-a_{j,\pi_{ji}t}\|_2^2\le\epsilon .
$$
Then a test of Section 4 exists with $p\ge5/8$ and $t\le4/m$.
Alternative sufficient hypotheses on refinements and couplings are
given in `Sequential.instrument_test`, `sequential_test` and `coupling_test`.

**Proposition 2** (`Readout.actual_bound`, `Readout.limit_test`).
Assume a probability space carrying records $R_i$ and symbols $X_i,Y_i$
with $\pi_{ji}R_i=R_j$ for $i\ge j$. Require agreement with $P_i$ on
every event $X_i=Y_i,\ (R_i,X_i)\in S$. If $X_i$ is Cauchy in
probability, then for every $\epsilon>0$ the stage test eventually
has actual acceptance at least $3/4-2\delta-\epsilon$.
For $\delta<1/16$ a test with the bounds of Proposition 1 exists.

**Proposition 3** (`Effects.operator_series`). Write $A_i(t,x;z)$
for the real effect coefficients summed over Bob's symbol, where $z$
indexes the input coordinates of Section 4. Assume `Effects.HasLimit`.
This requires tables $L_i$ consistent under $\pi_{ji}$ for $i\ge j$
when summed against every binary mask on $(u,x)$, at each $z$, and
$$
 \max_z\sum_{t,x}|A_i(t,x;z)-L_i(t,x;z)|\longrightarrow0 .
$$
For every $\epsilon>0$, eventually there is a probability law $v$ with
$$
 \tfrac12\sum_{t,x,y}|P_i(t,x,y)-\mathbf1_{x=y}v(t)/m|
 \le 2\delta+\epsilon .
$$
`Effects.unchanged` proves that adjoining `OperatorRate` and
`Readout.PathRate` to the residual `GeneralRate` for measured key
probabilities leaves its supremum with zero adjoined unchanged.

## Sufficient conditions for effect convergence

**Real coefficients** (`Cylinder.resolved_limit`). Use consistent
probability weights $w_i$ and write $A_i=w_i a_i$, $L_i=w_i l_i$
record by record. Require consistency of $L$ and convergence of $A_i$
to $L_j$ against every real function of the stage-$j$ record for
each fixed $j,x,z$. Assume $\sum_x a_i(t,x)=\sum_x l_i(t,x)$ with
uniformly bounded coordinates and
$$
 \sum_t w_i(t)\sum_{x\ne y}l_i(t,x)\cdot l_i(t,y)\longrightarrow0 .
$$
Then `Effects.HasLimit` holds.

**Complex effects** (`Sharpness.robust`, `real_defect`).
For a finite POVM $A$ put $C(A)=\sum_{x\ne y}\operatorname{Re}
\operatorname{Tr}(A_xA_y)$. For ensemble vectors $v_{yb}$ assume
`Floor`, a decomposition of their total quadratic form into $cI$
and a finite Gram remainder. Then
$$
 c C(A)\le 2\sum_{y,b}(\|v_{yb}\|^2-\langle v_{yb},A_yv_{yb}\rangle),
 \qquad
 C_{\mathbb R}(A)=C(A)+\sum_x\|\operatorname{Im}A_x\|_F^2 ,
$$
where $C_{\mathbb R}$ uses entrywise real parts and the Euclidean
inner product. Examples are `y_obstruction` and `r_obstruction`.

**Branch correction** (`Transport.arbitrary_branch`).
For a finite amplitude map $K$ let $G=K^\dagger K$.
There exist an isometry $V$ into the output space and a matrix $W$
with $GWG=G$. For every such $W$ and every output POVM $A$, put
$B_x=K^\dagger A_x K$. Then
$$
 C_W(B)=\sum_{x\ne y}\operatorname{Re}\operatorname{Tr}(B_x W B_y W)
 = C(V^\dagger A V).
$$
`Transport.branch_example` gives ordinary overlap $128/625$ and
corrected overlap zero.

**Proposition 4** (`Prediction.variable_metric`).
On a fixed finite input space let positive effects $E_i(t,x),L_i(t,x)$
have the same totals $G_i(t)$ over $x$, with $\sum_t G_i(t)\le I$.
For each $j,x$ and family of vectors $v_u$ assume
$$
 \sum_t\langle v_{\pi_{ji}t},E_i(t,x)v_{\pi_{ji}t}\rangle
 \longrightarrow\sum_u\langle v_u,L_j(u,x)v_u\rangle .
$$
With $L_i$ on the left require equality for $i\ge j$.
Require each $L_i(t,\cdot)$ to be a POVM pulled back through a finite
amplitude map. For each record choose $G_i W_i G_i=G_i$ and assume
$$
 \sum_t\operatorname{Tr}G_i(t)\, C_{W_i(t)}(L_i(t,\cdot))
 \longrightarrow0 .
$$
Then for every $v$,
$$
 \sum_{t,x}|\langle v,(E_i(t,x)-L_i(t,x))v\rangle|\longrightarrow0 .
$$
If $A_i(t,x;z)=\operatorname{Re}E_i(t,x)_{a(z),b(z)}$ for fixed
index maps $a,b$, `VariableMetric.limit` gives `Effects.HasLimit`.
Under `Prefix.Approx`, `VariableMetric.finite_error` gives the bound
of Proposition 3. `VariableMetric.general` proves the associated
rate inclusion in `GeneralRate`.


# Conclusion

Lean 4 verifies the simultaneous lockability claim of Liu, Yu and Qiao
[\[3\]][liu] for the discrete CP protocols of Section 2.
For each $k$ and $0<\theta<1/3$, `cp_lockability` gives one code
with $D=K=k\ln 2$ nats per copy before the loss of Alice's flag
and $D\le K\le U(2^k,\theta)$ afterwards.
For each fixed $0<f<1/3$ and every sufficiently large $k$,
`cp_loss` gives a state on which both losses exceed $fk$ bits per copy.
Thus a single discarded classical bit per copy can cause arbitrarily
large losses in both tasks simultaneously (`cp_unbounded_loss`).

Lean also verifies that the approximation rule of Section 5 preserves
the achievable rates for each input and task, separately for binary
and discrete CP trees. We have not proved that the two classes
give the same rates or that either agrees with the linked limits
of Chitambar et al. [\[4\]][clm] or the topological closure of LOCC.

# Open questions

1. Do binary and discrete CP stopping trees yield identical rate sets?
   Can a finite truncation preserve both tests uniformly over finite
   purifications with arbitrarily small additional error?
2. Under which public-record convention do the linked limits of
   Chitambar et al. [\[4\]][clm] (pp. 4–6) satisfy Section 5? What changes
   for their topological closure or for infinite public paths?
3. Can the key criterion be transferred to a fixed purification and
   the asymptotic rate convention of Horodecki et al. [\[5\]][hhhh]
   (Section VIII.B, Definitions 7–9 and Eq. (116))? Can one replace the block
   quantifiers for Bell rates by those in Definition 1 of [\[6\]][rains]?
4. Can the test construction in Lemma 5 be extended to the full
   operator inequalities and general threshold of Lemma 1 of [\[3\]][liu]?

# Reproduction and attribution

With Lean 4.12.0 and the Mathlib revision in `lean/README.md`,
run `bash check.sh` in `lean` to rebuild the ten modules.
The script checks the axiom reports with `audit-log.sh`.
The main results are in `Branching.lean`. Section 5 also uses
`Closure.lean`. Section 6 uses `Prefixes.lean` and `Sharpness.lean`.
The mapping between the cited literature and the Lean definitions
requires human review. The author used OpenAI Codex for proof
development, testing and drafting.


# References

[\[1\]][pc] OpenRSI Physics Commons. Problem PC-266.

[\[2\]][oqp] Open Quantum Problems. Lockable entanglement measures.

[\[3\]][liu] A.-X. Liu, X.-H. Yu and C.-F. Qiao. *Locking Two-Way Distillable
   Entanglement and the Secret Key Rate with One Classical Bit*.
   arXiv:2612.26590v1 (2026). Theorem 1, End Matter and supplemental
   calculations. The source archive and PDF are identified in `sources.sha256`.

[\[4\]][clm] E. Chitambar et al. Everything You Always Wanted to Know About LOCC
   (But Were Afraid to Ask). Sections 2.1–2.2, especially pp. 4–6 of the preprint.

[\[5\]][hhhh] K. Horodecki, M. Horodecki, P. Horodecki and J. Oppenheim.
   General Paradigm for Distilling Classical Key from Quantum States.
   Section VIII.B, Definitions 7–9 and Eqs. (105), (113)–(118).

[\[6\]][rains] E. M. Rains. A Rigorous Treatment of Distillable Entanglement.
   Definition 1 and Theorem 2.

[hhhh]: https://arxiv.org/pdf/quant-ph/0506189#page=18
[rains]: https://arxiv.org/pdf/quant-ph/9809078#page=4
[oqp]: https://oqp.iqoqi.oeaw.ac.at/lockable-entanglement-measures/
[clm]: https://arxiv.org/pdf/1210.4583
[liu]: https://arxiv.org/pdf/2612.26590v1
[pc]: https://openrsi.foundation/openrsi-physics/#commons/p/PC-266