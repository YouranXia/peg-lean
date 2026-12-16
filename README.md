# Optimal slit width for a freely jointed chain

[中文结论](#theorem-1) · [Model](lean/Chain.lean) · [Statement](lean/Goal.lean) · [Proof](lean/OptimalSlit.lean) · [Verification](#verification)

How far apart should two hard parallel plates be to minimize a polymer chain’s mean squared end-to-end distance? For an ideal chain with $N$ links of length $b$, every optimal width satisfies

$$
D_N \sim \kappa\, b N^{1/4}, \qquad
\kappa=\left(\frac{2\pi^2/45}{1/2-4/\pi^2}\right)^{1/4}\approx 1.46698.
$$

The Lean 4 proof establishes existence, compactness and quantitative bounds for **all** global minimizers. The model is motivated by polymer confinement, including polyethylene glycol (PEG). Its conclusions concern an ideal freely jointed chain. Applying them to a particular material requires separate physical validation.

<a id="theorem-1"></a>

## 定理 1　等长自由连接链的最优板距

把一条由 $N$ 根长度为 $b>0$ 的链段组成的链放在间距为 $D>0$ 的两块平行硬板之间。各段方向独立、均匀地取自单位球面，初始高度独立地在板间均匀选取。链允许自交，两端均可移动。在所有顶点都位于两板之间的条件下，记三维均方端到端距离为 $F_b(N,D)$，并记

$$
\mathcal M_N(b)=\underset{D>0}{\operatorname{argmin}}\ F_b(N,D).
$$

当 $N\ge 2$ 时，最优板距集合 $\mathcal M_N(b)$ 非空且紧。令

$$
A=\frac{2\pi^2}{45},\qquad B=\frac12-\frac4{\pi^2},\qquad \kappa=(A/B)^{1/4}.
$$

存在常数 $P>0$ 和整数 $N_0$，使得对所有 $N\ge N_0$、$b>0$ 及 $D\in\mathcal M_N(b)$，以下两式同时成立。

$$
\left|\frac{D}{bN^{1/4}}-\kappa\right|\le P N^{-1/8},
$$

$$
\left|F_b(N,D)-b^2\left(\frac{2N}{3}+2\sqrt{AB}\sqrt N\right)\right|
\le b^2P N^{1/4}.
$$

这里的常数对链段长度和最小点的选择一致。定理允许同一条有限长链有多个最优板距。形式化直接用等面积坐标定义均匀方向，取 $u=\cos\theta$ 和方位角 $\varphi$ 的联合测度为 $du\,d\varphi/(4\pi)$。

## Formal proof

```lean
import OptimalSlit

example : Slit.SlitConclusion Slit.chain3D := Slit.optimal_slit
#print axioms Slit.optimal_slit
```

| Part | Lean source |
| --- | --- |
| Three-dimensional conditional expectation and reduction to height integrals | [Chain](lean/Chain.lean) |
| Existence and compactness of minimizers | [Existence](lean/Existence.lean) · [Result](lean/Result.lean) |
| Displacement estimates | [HorizontalRate](lean/HorizontalRate.lean) · [VerticalRate](lean/VerticalRate.lean) |
| Localization and optimization | [GlobalLower](lean/GlobalLower.lean) · [WindowBounds](lean/WindowBounds.lean) · [WindowOptimization](lean/WindowOptimization.lean) |
| Assembly of the theorem | [Concrete](lean/Concrete.lean) · [OptimalSlit](lean/OptimalSlit.lean) |

## Verification

The project contains the 84 local modules reachable from `OptimalSlit`, including the root itself. [Lean 4.28.0](lean/lean-toolchain) and the [Mathlib revision](lean/lakefile.toml) are pinned. With [elan](https://github.com/leanprover/elan) and Git installed, run from the repository root.

```sh
cd lean
lake update
lake exe cache get
lake build SlitProofs
lake env lean Check.lean
```

[Check.lean](lean/Check.lean) checks the statement against the concrete three-dimensional model and prints the axioms of the root theorem.

```text
Slit.optimal_slit : Slit.SlitConclusion Slit.chain3D
'Slit.optimal_slit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The formalization and its review used AI assistance, including [MerLean](https://github.com/MerLeanProver/MerLean). Lean checks the mathematical statement above. Questions of experimental validity and research priority are outside its scope.
