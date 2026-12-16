# Replica-permutation shuffling, coupled skipping, and an improved bound for three-term arithmetic progressions

**Zachary J. Lewis** · Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) · December 2026

[Read the paper](replica-permutation.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py) · [Lean checks](lean/README.md)

## Result

Let $r_3(N)$ be the largest size of a subset of the first $N$ positive integers
that contains no nonconstant three-term arithmetic progression. The paper gives
a self-contained proof of the following estimate for each fixed
$0 < \epsilon < 1/3.7338$ and all $N \ge N_\epsilon$, with $c_\epsilon > 0$.

$$
r_3(N) \le N \exp\left(-c_\epsilon(\log N)^{1/3.7338 - \epsilon}\right).
$$

Note that $1/3.7338 \approx 0.2678237 > 1/4$. The constants depend on $\epsilon$.
The proof leaves the endpoint $1/3.7338$ open. It gives an upper bound for three
terms only, and it does not establish an asymptotic formula for $r_3(N)$.

A companion high-margin parameter tuple in Section 6 gives every exponent below
$1/3.7339$ (minimum rational margin $+0.000056$, low margin $+0.000091$) using
the standard contact constants $c_0 = 2.000001$, $c_1 = 10^7$, and
$t_{\mathrm{bdd}} = 1.00001$.

As an independent physical theorem (Theorem 1.2 and Theorem 6.2), the same
replica-permutation coupling with zero histogram weight ($\theta = 0$) extends
the exact $12/7$ physical list-price bound from threshold $u = 1$ ($\rho = 0$)
to all $u \le 36/35$ ($\rho \in [0, 1/5]$): for every fixed
$A_0 \in (12/7, 2]$, there exists a fixed $t > 36/35$ such that for all
$A \in [A_0, 2]$, all $0 \le \nu \le 1/7$, and every $u \in [0, t]$,

$$
P^{\mathrm{list}}(u) \ge \left(3 - \frac{36}{35 t} u\right) \log_L w(E_0) - o(k),
$$

giving $P^{\mathrm{list}}(t) \ge \frac{69}{35}\log_L w(E_0) - o(k)$ at
$t > 36/35$ and $P^{\mathrm{list}}(v) \ge c(v)\log_L w(E_0) - o(k)$ with
$c(v) > 3 - v$ strictly for every $v = 1 + \rho\nu$ ($\rho \in [0, 1/5]$).

## Comparison and physical payoff curve

| Regime ($\rho$ in $v = 1 + \rho\nu$, $c > 3 - v$) | Repeated smoothing (`< 1/4`) | Gibbs-proxy coupled skipping (`< 1/3.7351`) | This work (`< 1/3.7338`) | Histogram weight $\theta$ |
|---|---|---|---|---|
| $\rho = 1$ (unconditional $r_3(N)$) | $A_0 = 2$ ($< 1/4$) | $A_0 = 1.7351$ ($< 1/3.7351$) | **$A_0 = 1.7338$ ($< 1/3.7338$)** (`1.7339` showcase) | $0.052$ (Exp. 1 only) |
| $\rho = 3/4$ | -- | -- | **$A_0 = 1.7268$** | $0$ |
| $\rho = 1/2$ | -- | -- | **$A_0 = 1.7202$** | $0$ |
| $\rho = 1/4$ | -- | -- | **$A_0 = 1.7145$** | $0$ |
| $\rho \in [0, 1/5]$ ($u \le 36/35$) | -- | $A_0 > 12/7$ ($\rho = 0$ only) | **Every $A_0 > 12/7$** (Theorem 1.2) | $0$ |

## Reading the argument

1. **Section 2.** Assembles the five self-contained analytic primitives: high-power localized density increments on regular Bohr sets, finite-group entropy transport and interpolation with separate labels, conditional private-label sum interpolation, angular regular Bohr hosts with local Bessel and long signed sum bounds, and unrestricted frequency projection inequalities.
2. **Section 3.** Maximizes a priced host functional to obtain two nested regular Bohr hosts $D \supseteq J$ at a common translate carrying exact square-optimized densities with a mixed Fourier deficit, and converts this into a weighted cell alphabet with a uniform all-law sum-rate bound $g(1) \le c_0$, one-letter cubic lower bound $g(0) \ge 3z$, and smooth interior contacts.
3. **Section 4.** Excludes the bounded-multiplicity regime ($\kappa = O(1)$, $\nu = 0$) by constructing a single additive table with one common offset and error box, giving a list cover at any smooth exponent $t \in (1, R)$ with price at most $c_0 \kappa + o(\kappa)$.
4. **Section 5.** Handles the growing-multiplicity regime ($\kappa \to \infty$) via minimal symmetric masks of positive normalized size, stabilized lifts, name mergers, addressed second-moment table refreshes, decoupled low-pool redistribution, and count-group interpolation over a finite-field vector space $\mathbb{F}_q^D$, yielding $3\mu z_E + (1-\mu)P^{\mathrm{list}}(v) \le c_0 \kappa + o(\kappa)$ ($\mu = 1 - 1/v$) with zero added physical axes.
5. **Section 6.** Proves the physical list-price lower bound $P^{\mathrm{list}}(t) \ge c \log_L w(E_0) - o(k)$ for all $A \in [1.7338, 2]$, $0 \le \nu \le 0.133101$, $t = 1.133103$, and $c = 1.866899$, together with the high-margin showcase at $A_0 = 1.7339$, the $\theta = 0$ payoff curve at $\rho \in \{3/4, 1/2, 1/4\}$, and the exact $12/7$ bound up to $u \le 36/35$ ($\rho \in [0, 1/5]$). Instead of forgetting the column histograms $Z$ to pass to $D_L(q \| R_q)$ (which is capped at $\lambda_2 = 2(s - \nu)/(t + (c - 1)\nu)$), we work directly with $G_{\mathrm{shuf}}(q)$ via a replica-permutation coupling $(W, W', \tau)$ conditioned on $Z$. Pairing an exact permutation-entropy lower bound (B1) with a $Z$-conditioned empirical block-product bound (B2) on the same coupling $(V', \Pi)$ removes the $+(c - 1)\nu$ denominator loss for every $1 < c \le 2$, raising the admissible shuffle return weight to $0 < \lambda_2 < \min(1, 2(s - \nu)/t)$ (jumping from $0.6472$ to $0.7131$ at $\rho = 1$), and combines with multi-cutoff coupled adaptive skipping.
6. **Section 7.** Combines Sections 2 through 6 with the integer-to-group embedding to contradict both multiplicity regimes and prove Theorem 1.1.

## Reproduction

### Rebuild the PDF

Use either Tectonic or a standard pdfLaTeX installation with Latin Modern fonts.
The LaTeX source is pure ASCII, embeds the bibliography, and requires no shell
escape or external figures.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

or

```sh
tectonic main.tex
```

The distributed PDF has the descriptive filename `replica-permutation.pdf`. PDF
metadata can vary between builds.

### Reproduce the exact rational checks

Run the following with Python 3.9 or later (standard library only, zero external
packages, zero floating-point arithmetic, zero floating-point tolerances). A
successful run finishes with **PASS**.

```sh
python3 -I -B verify.py
```

Expected output is recorded in [verification.txt](verification.txt).

### Reproduce the selected Lean 4 checks

Run the following with Lean 4.33.1 available (no Mathlib checkout required).

```sh
sh lean/check.sh
```

[Verification notes](lean/README.md) map the manuscript to the 22 formal
declarations across `ReplicaPermutation.lean`, `CoupledSkipping.lean`,
`BlendCoefficients.lean`, and `ContactAssembly.lean`.
[Recorded output](lean/check-output.txt) includes the toolchain version and axiom
reports. File hashes for this copy are in [SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is an unrefereed preprint and has not undergone independent human peer
review. The written proof has undergone model-assisted adversarial audit. Human
peer review and a complete Lean 4 formalization of Theorem 1.1 remain
outstanding.

Scope of each verification layer:

- `verify.py` certifies in exact `fractions.Fraction` arithmetic (with zero
  floating-point arithmetic and zero floating-point tolerances) the
  replica-permutation $\lambda_2$ upgrade, exact finite-state enumerations of
  (B1), (B2), and the pointwise coupling and block-product marginal identities
  (using exact rational interval bounds on $\ln$), all parameter, skipping,
  tiled low-gain, tail, and contact-assembly inequalities for $A_0 = 1.7338$
  ($< 1/3.7338$), $A_0 = 1.7339$ ($< 1/3.7339$), the $\rho \in \{3/4, 1/2, 1/4\}$
  payoff curve, the universal $12/7$ theorem up to $u \le 36/35$
  ($\rho \in [0, 1/5]$) and its explicit $A_0 = 1.7145$ witness, plus seven
  adversarial negative controls.
- Lean 4.33.1 (`lean/`) machine-checks 22 declarations across four Mathlib-free
  files: abstract `OrderedRing` proofs of the `(B1)+(B2)` elimination removing
  $+(c - 1)\nu$, the redundancy of $2s/(t + c\nu)$ for $1 < c \le 2$ and
  $\lambda_2 \le 1$, low-word return combination, coupled skipping regimes and
  convex averaging, three-way blend identities, and bounded/growing contact
  assembly, together with five zero-axiom kernel `decide` certificates covering
  all open, skipping, tiled low-gain, tail, and contact margins for
  $A_0 = 1.7338$, $A_0 = 1.7339$, and the universal $12/7$ boundary up to
  $u \le 36/35$.
- The written proof (`main.tex` / `replica-permutation.pdf`) establishes the
  analytic density-increment engine, Bohr-host geometry, entropy-transport
  theorems, contact extraction, finite-field count-group interpolation,
  probabilistic replica-permutation shuffling and skipping bounds, and the
  integer-to-group embedding.

Zachary J. Lewis is the sole author. The author credits **GPT-6.3 Astra**
(OpenAI), **Claude Fable 5.2** (Anthropic), and **Gemini 4 Neon** (Google) as AI
research assistants. AI tools helped develop the replica-permutation coupling
and arguments, run adversarial proof audits, prepare the manuscript, and write
the exact rational and Lean 4 checks.
