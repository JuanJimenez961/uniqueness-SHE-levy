# Uniqueness for the multiplicative stochastic heat equation with Lévy white noise on $\mathbb{R}^d$

Lean 4 companion to *Uniqueness for the multiplicative stochastic heat equation with Lévy white noise on $\mathbb{R}^d$* by **Juan J. Jiménez**.

**Paper** · [arXiv:2612.33498](https://arxiv.org/abs/2612.33498) · [PDF](https://arxiv.org/pdf/2612.33498v1) · [Formal verification, p. 10](https://arxiv.org/pdf/2612.33498v1#page=10)

**Lean companion v1.0.0** · [GitHub release](https://github.com/JuanJimenez961/uniqueness-SHE-levy/releases/tag/v1.0.0) · Zenodo DOI [10.5281/zenodo.25457314](https://doi.org/10.5281/zenodo.25457314)

**Integration library v1.0.0** · [levy-integration-lean](https://github.com/JuanJimenez961/levy-integration-lean/tree/c5bb211fa5742e239eef8abebff72242c91ed643) · Zenodo DOI [10.5281/zenodo.25430055](https://doi.org/10.5281/zenodo.25430055)

## Main results

Consider the stochastic heat equation on $(0,\infty)\times\mathbb{R}^d$

$$
\partial_t u(t,x)=\frac12\Delta u(t,x)+\sigma(u(t,x))\,\dot{\Lambda}(t,x),
\qquad u(0,\cdot)=u_0,
$$

where $\sigma$ is globally Lipschitz and $\dot{\Lambda}$ is pure-jump Lévy white noise. The initial datum $u_0$ is a locally finite signed measure whose total variation has finite heat convolution at every positive time and spatial point.

**Theorem 1.1 — Uniqueness up to modification.** Let $u$ and $v$ be predictable mild solutions on the same filtered probability space, driven by the same noise and with the same initial measure. Under the noise assumptions below,

$$
\mathbb P\{u(t,x)=v(t,x)\}=1
\qquad\text{for every }t>0\text{ and every }x\in\mathbb R^d.
$$

The theorem imposes **no additional moment or growth conditions on the solutions**. It holds for all positive times. The exceptional null set may depend on $(t,x)$.

[Theorem 1.1 in the paper](https://arxiv.org/pdf/2612.33498v1#page=3) · [`uniqueness_daniell`](LevySHE/Formulations.lean#L84) · [`theorem_1_1`](LevySHE/Main.lean#L63)

### Assumptions on the noise

Write $b$ for the drift in (1.2) and $\nu$ for the Lévy measure. **Chong’s condition** requires exponents satisfying

$$
0<p\le 2,\qquad p<1+\frac2d,\qquad \frac{p}{2+2/d-p}<q\le p,
$$

$$
\int_{|z|\le1}|z|^p\,\nu(dz)+\int_{|z|>1}|z|^q\,\nu(dz)<\infty.
$$

If $p<1$, also require $b=\int_{|z|\le1}z\,\nu(dz)$. Set $M_a(r)=\int (|z|\wedge r)^a\,\nu(dz)$.

| Case | Additional assumption | Lean result |
| --- | --- | --- |
| $d=1$ | None | [`uniqueness_daniell_on_line`](LevySHE/Formulations.lean#L90) |
| $d\ge2$ | **(M)** For some $a\in[p,1+2/d)$ and finite $C$, $M_a(r)\le Cr^{a-2}M_2(r)$ for $0<r\le1$. | [`uniqueness_daniell`](LevySHE/Formulations.lean#L84) |
| $d\ge2$, alternative (1.5) | In place of (M), assume $p\le1$, jumps of one sign and $b=\int_{\lvert z\rvert\le1}z\,\nu(dz)$. | [`uniqueness_centered_one_sign`](LevySHE/Main.lean#L89) with [`mild_iff_daniell`](LevySHE/Formulations.lean#L74) |

### Stable noise

**Corollary 1.2.** The same conclusion holds for $0<\alpha<\min\{2,1+2/d\}$ and

$$
\nu(dz)=\left(c_+\mathbf{1}_{\{z>0\}}+c_-\mathbf{1}_{\{z<0\}}\right)|z|^{-1-\alpha}\,dz,
\qquad c_+,c_-\ge0,\quad c_++c_->0.
$$

For $\alpha<1$, take $b=\int_{|z|\le1}z\,\nu(dz)$. For $\alpha\ge1$, any real drift is allowed. Lean also covers truncated and exponentially tempered stable measures, using the corresponding measure in the drift condition.

[Corollary 1.2 in the paper](https://arxiv.org/pdf/2612.33498v1#page=4) · [`corollary_1_2_daniell`](LevySHE/Formulations.lean#L97) · [Stable moments](LevySHE/StableDensity.lean#L182) · [Truncation and tempering](LevySHE/Tempered.lean#L217)

## From the manuscript to the Lean files

| Manuscript | Formal development |
| --- | --- |
| **Section 1**, (1.1)–(1.4) | [Initial data and mild solutions](LevySHE/Integral.lean#L27), [noise assumptions](LevySHE/Comparison.lean#L22) and [Daniell formulation](LevySHE/Formulations.lean#L31) |
| **Theorem 1.1 and (1.5)** | [Global uniqueness, dimension one and one-sided jumps](LevySHE/Main.lean#L63) |
| **Corollary 1.2 and (1.6)** | [Stable density](LevySHE/StableDensity.lean) and [choice of exponents](LevySHE/Stable.lean#L33) |
| **Section 2**, (2.1)–(2.4) | [Difference of integrands](LevySHE/Admissible.lean), [localization](LevySHE/Localization.lean) and [characteristic bounds](LevySHE/Characteristic.lean) |
| **Gaussian estimates**, (2.5)–(2.7) | [Heat weights](LevySHE/Heat.lean), [kernel bounds](LevySHE/Kernel.lean) and [spatial decay](LevySHE/Shape.lean) |
| **Stopped moments**, (2.8)–(2.11) | [Terminal estimates](LevySHE/TerminalLaw.lean) and [finiteness of the weighted moment](LevySHE/Weighted.lean) |
| **Truncation and contraction**, (2.12)–(2.14) | [Truncated jumps](LevySHE/SpatialLaw.lean), [operator bounds](LevySHE/Operator.lean), [contraction](LevySHE/Contraction.lean) and [pointwise equality](LevySHE/Reduction.lean) |

## Scope of verification

- **Solutions.** The project proves uniqueness for two given solutions. Existence and indistinguishability of entire sample fields are outside the claim. Lean represents signed initial data by a difference of two locally finite positive measures.
- **Integration.** The pinned library proves [`Noise.daniell_criterion`](https://github.com/JuanJimenez961/levy-integration-lean/blob/c5bb211fa5742e239eef8abebff72242c91ed643/LevyIntegration/DaniellCriterion.lean#L23) and [`Noise.extension_iff_canonical`](https://github.com/JuanJimenez961/levy-integration-lean/blob/c5bb211fa5742e239eef8abebff72242c91ed643/LevyIntegration/Necessity.lean#L139). These characterize integrability and identify the Daniell extension with the Lévy–Itô integral. The [window formulation](LevySHE/Formulations.lean#L110) allows approximation on increasing bounded space-time regions.
- **Time horizons.** The [finite-horizon theorem](LevySHE/Horizon.lean#L56) allows data and solutions specified only through $T$ and includes the endpoint. The [global argument](LevySHE/Integral.lean#L115) takes $T=t$ for each requested time.
- **Proof strategy.** Lean uses predictable cutoffs and localized estimates. Its [spatial cutoff](LevySHE/Marks.lean) has the form $n(1+|y|)^k$, while the paper uses $M(1+|y|^k)$. The table maps the steps of the proof by mathematical purpose. The atomic example on p. 10 illustrating failure of (M) is outside the formalization.

## Build and verify

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.9 or later. The [toolchain](lean-toolchain) pins Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib at `fc4f59e` and the integration library at `c5bb211`.

~~~sh
git clone https://github.com/JuanJimenez961/uniqueness-SHE-levy.git
cd uniqueness-SHE-levy
lake exe cache get
sh scripts/verify.sh
~~~

The [verification script](scripts/verify.sh) builds the proof, checks the [dependency graph and source files](scripts/audit_split.py) and runs the [axiom audit](Audit.lean). To inspect the two main statements in Lean, use

~~~lean
import LevySHE

#check LevySHE.uniqueness_daniell
#check LevySHE.corollary_1_2_daniell
~~~

## Acknowledgments

The formalization draws on the stochastic integration theory of Carsten Chong and Claudia Klüppelberg and the works cited below. The author used AI tools to assist with mathematical checks, exposition and Lean formalization under his direction.

## Review

### Lean 4 Kernel Verification and Blind Multi-Persona Adversarial Review

**Project audit attestation · [v1.0.0](https://github.com/JuanJimenez961/uniqueness-SHE-levy/tree/7d52a710719e3ff6ecab1b1eddc9338b5112e902) · 22 December 2026**

1. **Formal correctness.** A clean build and `sh scripts/verify.sh` passed. The axiom audit checked 599 project declarations and 763 imported integration declarations. It found only `propext`, `Classical.choice` and `Quot.sound`.
2. **Procedural independence.** Four AI reviewers worked in separate contexts with the Lean sources and mathematical text from [arXiv:2612.33498v1](https://arxiv.org/abs/2612.33498v1). The review packets excluded the paper’s verification paragraph, earlier audit conclusions and the other reviewers’ reports. Source comments remained visible.
3. **Mathematical fidelity.** Reviewers examined the main theorem, the integral and noise model, the stable cases and the localization argument. They found agreement with Theorem 1.1 and Corollary 1.2 within the [scope described above](#scope-of-verification).

### Disclosure

Lean’s kernel checks proofs against formal statements. The correspondence between those statements and the paper requires mathematical judgment. All reviewers used the same underlying AI model and may share blind spots. Complete independence from author influence cannot be guaranteed. This project review carries no external certification.

Comments, corrections and suggestions for additional attribution are welcome at [jjuanjose719@gmail.com](mailto:jjuanjose719@gmail.com).

## References and formalized results

### Paper and software

- **Juan J. Jiménez** (2026). [Uniqueness for the multiplicative stochastic heat equation with Lévy white noise on $\mathbb{R}^d$](https://arxiv.org/abs/2612.33498). Theorem 1.1 and Corollary 1.2 are the principal results formalized here.
- **Uniqueness companion** · [GitHub](https://github.com/JuanJimenez961/uniqueness-SHE-levy) · [DOI 10.5281/zenodo.25457314](https://doi.org/10.5281/zenodo.25457314) · [Citation metadata](CITATION.cff)
- **Stochastic integration library** · [GitHub](https://github.com/JuanJimenez961/levy-integration-lean) · [DOI 10.5281/zenodo.25430055](https://doi.org/10.5281/zenodo.25430055)

### Stochastic integration and localization

Numbers follow the paper’s bibliography.

- **[5] C. Chong** (2017). [Lévy-driven Volterra equations in space and time](https://doi.org/10.1007/s10959-015-0662-4). Predictable random fields and stochastic convolutions.
- **[6] C. Chong** (2017). [Stochastic PDEs with heavy-tailed noise](https://doi.org/10.1016/j.spa.2016.10.011). The [noise assumptions](LevySHE/Comparison.lean#L22) and [spatial truncation](LevySHE/SpatialLaw.lean) draw on this work.
- **[7] C. Chong, R. C. Dalang and T. Humeau** (2019). [Path properties of the solution to the stochastic heat equation with Lévy noise](https://doi.org/10.1007/s40072-018-0124-y). Lemma A.2 gives the background for the localized jump estimates.
- **[8] C. Chong and C. Klüppelberg** (2015). [Integrability conditions for space–time stochastic integrals](https://doi.org/10.3150/14-BEJ640). The companion uses the Daniell mean and the pure-jump specialization of the integrability criterion.

<details>
<summary>Other references in the paper (background and related work)</summary>

- **[1] R. Balan** (2023). [Stochastic wave equation with Lévy white noise](https://doi.org/10.30757/ALEA.v20-16).
- **[2] Q. Berger, C. Chong and H. Lacoin** (2023). [The stochastic heat equation with multiplicative Lévy noise](https://doi.org/10.1007/s00220-023-04768-9).
- **[3] K. Bichteler and J. Jacod** (1983). [Random measures and stochastic integration](https://doi.org/10.1007/BFb0044678).
- **[4] G. Bodó, S. Cox, A. Jakubowski and M. Riedle** (2026). [Stochastic evolution equations driven by arbitrary cylindrical Lévy processes](https://arxiv.org/abs/2605.13727).
- **[9] J. J. Jiménez** (2024). [Stochastic wave equation with heavy-tailed noise](https://doi.org/10.1016/j.spa.2024.104479).
- **[10] L. Mytnik** (2002). [Stochastic partial differential equation driven by stable noise](https://doi.org/10.1007/s004400100180).
- **[11] X. Yang and X. Zhou** (2017). [Pathwise uniqueness for an SPDE with Hölder continuous coefficient driven by α-stable noise](https://doi.org/10.1214/16-EJP23).

</details>
