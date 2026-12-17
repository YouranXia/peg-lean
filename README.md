# 聚乙二醇（PEG）启发的数学问题与 Lean 证明

[自由连接链](#slit) · [螺旋采样](#helix) · [周期链排列](#order) · [复验方法](#check)

<a id="slit"></a>

## 定理 1　等长自由连接链的最优板距

把一条由 $N$ 根等长链段组成的链放在两块平行硬板之间。板距取多大时，链两端的三维距离平方的条件期望最小？

**模型。** 设链段长度为 $b>0$，板距为 $D>0$。各段方向独立、均匀地取自单位球面，初始高度独立地在板间均匀选取。链允许自交，两端均可移动。以所有顶点都位于两板之间为条件，记三维均方端到端距离为 $F_b(N,D)$。定义最优板距集合

$$
\mathcal{M}_N(b)=\underset{D>0}{\mathrm{argmin}}\ F_b(N,D).
$$

**结论。** 对每个正的链段长度和每个整数 $N\ge 2$，集合 $\mathcal{M}_N(b)$ 非空且紧。任取最优板距 $D_N\in\mathcal{M}_N(b)$，当 $N$ 趋于无穷时，

$$
D_N \sim \kappa\, b N^{1/4},\qquad
\kappa=\left(\frac{2\pi^2/45}{1/2-4/\pi^2}\right)^{1/4}\approx 1.46698.
$$

**定量误差界。** 令

$$
A=\frac{2\pi^2}{45},\qquad B=\frac12-\frac4{\pi^2},\qquad \kappa=(A/B)^{1/4}.
$$

存在常数 $P>0$ 和整数 $N_0$，使得对所有 $N\ge N_0$、所有正的链段长度 $b$ 和所有 $D\in\mathcal{M}_N(b)$，以下两式同时成立。

$$
\left|\frac{D}{bN^{1/4}}-\kappa\right|\le P N^{-1/8},
$$

$$
\left|F_b(N,D)-b^2\left(\frac{2N}{3}+2\sqrt{AB}\sqrt{N}\right)\right|
\le b^2 P N^{1/4}.
$$

第一式控制最优板距的位置，第二式控制该板距下的最小均方端到端距离。同一个常数适用于所有链段长度和全部最小点，有限链长下无需假设最小点唯一。

形式化用等面积坐标定义均匀方向。取极角的余弦 $u=\cos\theta$ 和方位角 $\varphi$，其联合概率测度为 $du\,d\varphi/(4\pi)$。

[三维链模型](slit/lean/Chain.lean) · [精确命题](slit/lean/Goal.lean) · [主定理](slit/lean/OptimalSlit.lean) · [证明各环节](slit/README.md)

<a id="helix"></a>

## 定理 2　理想螺旋的最优采样与二次剩余

一个周期里有 $p$ 个带编号的位置，只能观测其中 $(p-1)/2$ 个。怎样选取采样位置，才能让错误频率最难在最小二乘拟合中追平真频率？

**模型。** 设 $p\ge 7$ 为素数，且 $p\equiv 3\pmod{4}$。位置由有限域 $\mathbb{F}_p$ 的元素编号，采样集 $S\subseteq\mathbb{F}_p$ 的大小为 $m=(p-1)/2$。假设轴向、周期和位置编号已知，螺旋中心未知。将垂直于轴的平面视为复平面，令 $\omega=\exp(2\pi i/p)$，真信号为

$$
x_j=c+A\omega^{kj},\qquad c,A\in\mathbb{C},\quad |A|=1,\quad k\in\mathbb{F}_p^{\times}.
$$

两个旋向对应的频率 $k$ 和 $-k$ 分别计分。对观测 $y$，每个候选频率 $t$ 都可以独立拟合复截距和复振幅，最小二乘残差为

$$
L_t(y)=\min_{u,v\in\mathbb{C}}\sum_{j\in S}|y_j-u-v\omega^{tj}|^2.
$$

**扰动阈值。** 若存在非零频率 $\ell\ne k$ 使 $L_\ell(y)\le L_k(y)$，则错误频率已经追平或胜出。在所有满足此条件的真信号 $x$ 和观测 $y$ 中，定义

$$
R(S)^2=\min_{x,y}\frac{1}{m}\sum_{j\in S}|y_j-x_j|^2.
$$

这个最小值可以达到。它越大，混淆真频率与其他频率所需的扰动就越大。

**结论。** 令 $Q$ 为 $\mathbb{F}_p$ 中的非零二次剩余集合。任意大小为 $(p-1)/2$ 的采样集 $S$ 都满足

$$
R(S)^2\le R(Q)^2=\frac{p(p-3)-(p+1)\sqrt{p}}{2(p-1)^2}.
$$

**等号条件。** 等号成立当且仅当存在 $d\in\mathbb{F}_p$，使得 $S=d+Q$ 或 $S=d-Q$。等价地，最优采样集恰为所有 $S=d+aQ$，其中 $a$ 是任意非零域元素。保留位置编号时，最优采样集共有 $2p$ 个。

例如，模 7 的非零二次剩余是 1、2、4，它们的相反数分别是 6、5、3。这两个集合各有七个不同的平移，一共给出十四个最优采样集。

[信号与扰动](helix/lean/Helix/Experiment.lean) · [阈值的傅里叶表示](helix/lean/Helix/Model.lean) · [主定理与等号条件](helix/lean/Helix.lean) · [证明各环节](helix/README.md)

<a id="order"></a>

## 定理 3　固定权重周期链的最大与次大谱半径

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

[周期链模型](order/lean/OrderA/Model.lean) · [谱半径的定义](order/lean/OrderA/Radius.lean) · [主定理与等号条件](order/lean/OrderA.lean) · [证明各环节](order/README.md)

<a id="check"></a>

## 复验

三个项目独立构建，均使用 Lean 4.28.0 和同一版本的 Mathlib。安装 [elan](https://github.com/leanprover/elan) 和 Git 后，进入下表对应的构建目录，运行表后的命令。

| 项目 | 构建目录 | 检查入口 |
| --- | --- | --- |
| 自由连接链 | `slit/lean` | [Slit.optimal_slit](slit/lean/Check.lean) |
| 螺旋采样 | `helix/lean` | [Helix.conjecture_C 与 Helix.signal_design](helix/lean/Check.lean) |
| 周期链排列 | `order/lean` | [OrderA.theorem_A](order/lean/Check.lean) |

```sh
lake update
lake exe cache get
lake build
lake env lean Check.lean
```

三个主定理的公理依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。三项工作使用了 AI 和 [MerLean](https://github.com/MerLeanProver/MerLean) 辅助形式化与审查。Lean 核验的范围是给定模型下的数学命题。将结论用于真实分子还需要独立的实验验证。

<a id="history"></a>


| 日期（北京时间） | 内容 | 固定版本 |
| --- | --- | --- |
| 2026-12-16 | 自由连接链的最优板距，含 84 个证明模块和检查文件 | [9daca7b](https://github.com/YouranXia/peg-lean/tree/9daca7b3054537bb4fda4b4dd97621884eb5f47c) |
| 2026-12-17 | 理想螺旋的最优采样、等号分类与计数 | [5decad9](https://github.com/YouranXia/peg-lean/tree/5decad97ef1d722d734ae89bc89d1594d708b3dc/helix) |
| 2026-12-17 | 固定权重周期链的最大与次大谱半径、等号分类与精确迹差 | [f4d067c](https://github.com/YouranXia/peg-lean/tree/f4d067cf6d68467c5d2bc00e3ca9656c8e030808/order) |


