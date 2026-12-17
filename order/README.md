# 固定权重周期链的最大与次大谱半径

[返回项目首页](../README.md) · [模型定义](lean/OrderA/Model.lean) · [主定理](lean/OrderA.lean) · [复验入口](lean/Check.lean)

在一个周期内，三种间隔的数量都已固定。怎样排列这些间隔，才能使相应的转移矩阵乘积的谱半径最大？去掉所有最优排列后，哪些排列排在第二位？

**模型。** 在理想的水桥排他模型中，字母 $1,2,3$ 分别表示相邻两个氧原子之间有一个、两个或三个亚甲基。相邻的两处间隔不能同时形成水桥。取模型权重 $q_1=1$、$q_2=2$、$q_3=4$。对一个周期的排列 $w=x_1\cdots x_n$，令

```math
M(q)=\begin{pmatrix}1&q\\1&0\end{pmatrix},\qquad
P(w)=M(q_{x_1})\cdots M(q_{x_n}).
```

用 $\rho(w)$ 表示 $P(w)$ 的谱半径，即其复特征值模长的最大值。若两个排列相差循环移位、反向或两者的复合，就视为同一类，记作 $w\sim v$。

**结论。** 设 $r\ge 2$、$s\ge 1$ 为整数。在所有恰含 $r$ 个 $1$、$s$ 个 $2$ 和 $r$ 个 $3$ 的排列中，谱半径最大和次大的排列各有且只有一个等价类，代表元分别为

```math
w_1=(13)^r 2^s,\qquad w_2=1\,2^{s-1}(13)^{r-1}\,23.
```

这里的幂表示重复，零次幂表示空串。对每个满足计数条件的排列 $w$，都有

$$
\rho(w)\le \rho(w_1),\qquad
w\not\sim w_1 \ \Longrightarrow\ \rho(w)\le \rho(w_2)<\rho(w_1).
$$

**等号条件。** 对第一名和第二名分别有

$$
\rho(w)=\rho(w_i)\quad\Longleftrightarrow\quad w\sim w_i,\qquad i=1,2.
$$

**精确迹差。** 记 $Z(w)$ 为 $P(w)$ 的迹。令 $U_0=0$、$U_1=1$，并按 $U_{k+2}=6U_{k+1}-4U_k$ 递推，则

```math
Z(w_1)-Z(w_2)=\frac{5\cdot 2^s-8(-1)^s}{6}\,U_{r-1}.
```

例如，取 $r=2$、$s=4$，前两名的代表元分别为 $13132222$ 和 $12221323$，对应的矩阵迹相差 $12$。

## 形式证明

Lean 源码中的字母 `a`、`b`、`c` 对应上文的 $1,2,3$。当各字母的数量固定时，所有乘积的行列式相同，因此可以通过比较迹来确定谱半径的次序。

| 数学内容 | Lean 源码 |
| --- | --- |
| 字母、计数约束、转移矩阵与两个代表元 | [Model](lean/OrderA/Model.lean) |
| 核对谱半径的定义，证明固定行列式下的严格比较 | [Radius](lean/OrderA/Radius.lean) · [Spectrum](lean/OrderA/Spectrum.lean) |
| 循环移位与反向不变性，循环分段 | [Words](lean/OrderA/Words.lean) · [Decompose](lean/OrderA/Decompose.lean) |
| 矩阵幂、迹公式与两段排列的优化 | [Powers](lean/OrderA/Powers.lean) · [TraceA](lean/OrderA/TraceA.lean) · [Optimize](lean/OrderA/Optimize.lean) · [Two](lean/OrderA/Two.lean) |
| 排除三段及更多段的排列 | [ClosedPath](lean/OrderA/ClosedPath.lean) · [Exclusion](lean/OrderA/Exclusion.lean) |
| 完整分类、两组等号条件与迹差公式 | [Ranking](lean/OrderA/Ranking.lean) · [theorem_A](lean/OrderA.lean#L6) |

## 复验

安装 [elan](https://github.com/leanprover/elan) 和 Git 后，从仓库根目录运行以下命令。

```sh
cd order/lean
lake update
lake exe cache get
lake --no-cache --wfail build OrderA
lake env lean -DwarningAsError=true Check.lean
```

工程使用 [Lean 4.28.0](lean/lean-toolchain) 和 [Mathlib 指定提交](lean/lakefile.toml)。[检查文件](lean/Check.lean) 核对主定理和另外 19 个声明的公理依赖，并检验 $s=1$ 时的空串约定、字母计数以及三组具体迹差。

形式化与审查使用了 AI 和 [MerLean](https://github.com/MerLeanProver/MerLean)。定理针对给定权重的矩阵乘积。权重 $1,2,4$ 是模型参数，未用真实 PEG 的实验数据标定。
