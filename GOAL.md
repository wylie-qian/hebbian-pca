# Hebbian/anti-Hebbian 在线 PCA 的连续时间收敛问题

## 研究目标

固定 $1\le k<n$、实对称正定矩阵 $A$ 及其有序特征值 $\lambda_1\ge\cdots\ge\lambda_n>0$，假设 $\lambda_k>\lambda_{k+1}$。在 $\mathcal D=\mathbb R^{k\times n}\times\operatorname{Sym}_{++}(k)$ 上研究

$$
\dot W=2(M^{-1}WA-W),\qquad
\tau\dot M=M^{-1}WAW^\top M^{-1}-M .
$$

以 $E_{\rm top}$ 记这两个右端均为零、$F=M^{-1}W$ 行正交归一且行空间为前 $k$ 主子空间的点。令 $V$ 的列为该子空间的一组正交归一特征向量，$\Lambda$ 为对应的正对角阵，则 $(W,M)=(\Lambda V^\top,\Lambda)\in E_{\rm top}$。事实上该集合是此点在 $(W,M)\mapsto(QW,QMQ^\top)$ 下的 $O(k)$ 轨道，因而非空且紧。

**论文目标**要求每个固定 $0<\tau<1/2$ 都有一个 Lebesgue 零测集 $Z$，从 $\mathcal D\setminus Z$ 出发的解满足 $\operatorname{dist}((W(t),M(t)),E_{\rm top})\to0$。使用 Frobenius 乘积距离。任一等价的有限维范数给出同一结论。作者在第 7 节还猜想有两阶段不变流形。本项目的验收命题是上述收敛结论。[论文 v1，第 3、7 节](https://arxiv.org/html/2601.13170v1)

**榜单目标**要求对 $0<\tau\le1/2$、每一个合法初值的每条解（在同一零测集之外），存在一个固定的 $(W_*,M_*)\in E_{\rm top}$，使整条解在 $t\to\infty$ 时趋向该点。见原文的 `Tendsto ... atTop (𝓝 (Wst, Mst))`。这蕴含论文的集合距离收敛。仅有一个子列趋近好平衡点还弱于集合距离收敛。[榜单页面](https://lefttosolve.com/p/aist-hebbian-antihebbian-global-stability) · [题面 API](https://lefttosolve.com/api/problems/aist-hebbian-antihebbian-global-stability)

## 原始声明与假设

| 项目 | 论文与本题 | 榜单原始 Lean 声明 |
| --- | --- | --- |
| 维数、谱隙 | $1\le k<n$，$\lambda_k>\lambda_{k+1}$，重根可出现在两边内部 | `A.PosDef`。对每个使 `finrank (topSpace A c) = k` 的阈值 $c$ 断言。谱定理给出恰好的阈值范围 $\lambda_{k+1}\le c<\lambda_k$。 |
| 初值测度 | $kn+k(k+1)/2$ 维 Lebesgue 测度，限制在 $\mathcal D$ | `UT k` 只索引对称上三角独立坐标。在整个坐标空间取 `volume Z = 0`，随后要求初始 $M$ 正定。 |
| 量词次序 | 对每个 $A,k,\tau$ 允许各自的零测例外集 | $Z$ 位于 $\tau,c$ 之后、所有 $W_0,u,W,M$ 之前。满足维数条件的 $c$ 选出同一个主子空间。 |
| 解的定义 | 全部非负时间上的经典解，始终位于 $\mathcal D$ | `IsSolution` 对每个 $t\ge0$ 要求 $M(t)$ 正定并满足两个 `HasDerivWithinAt ... (Set.Ici 0)`。负时间值任意，初值处用右导数。 |
| 非空性 | 每个合法初值都有唯一全局解，$E_{\rm top}$ 的显式构造见上 | `main` 对给定解作蕴含，本身未断言解存在。结论中的极限点必须正定且满足两条平衡方程及滤波器条件。全局存在已在论文附录 A 给出，证明稿也给出本区间的延拓估计。 |
| 时间尺度 | 新目标是开区间。端点是复现 | $0<\tau\le1/2$，包括端点。 |
| 极限 | 整条轨迹到正确平衡态集合的距离趋零 | 整条轨迹到同一个正确平衡点。紧集非空也不能把集合距离收敛自动升级为单点极限。 |

## 版本与原件

- arXiv 的提交历史列出 v1（2026-01-19）。期刊版发表于 *Neural Computation* 38(7), 1180–1202。第 7 节仍列出固定时间尺度的猜想。下文式号按 arXiv v1。检索所见的 Centorrino–Bullo–Russo 工作在不同时间尺度上约化系统，其定理 3 列有猜想前提。固定一个小正数 $\tau$ 时，原方程的 $M$ 仍独立演化。[arXiv 版本历史](https://arxiv.org/abs/2601.13170) · [期刊版](https://doi.org/10.1162/NECO.a.1524) · [Centorrino 等，第 5.3 节](https://arxiv.org/html/2506.06134v1)
- 北京时间 2026-12-02 的只读快照保存在 [完整 API 响应](sources/leaderboard.json)、[逐字提取的声明](sources/leaderboard-declaration.lean.txt) 和[含辅助定义的官方源文件](sources/leaderboard-module.lean.txt)。API 字段 `upstreamCommit` 为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。该哈希属于 `google-deepmind/formal-conjectures`。本题为榜单自行形式化，实际官方文件取自 `lefttosolve2/open-math-agents` 提交 `97ac413e4af3380c9240bbe7ed9db113943f4391`，Git blob 为 `4ac9180b0814f3ab08adecb6b3c4aeb5d10fe04a`。已逐字核对 API 的 `lean` 字段包含在该文件中。[官方源文件永久链接](https://github.com/lefttosolve2/open-math-agents/blob/97ac413e4af3380c9240bbe7ed9db113943f4391/statements/aist-hebbian-antihebbian-global-stability.lean)
- 完整 API 响应的 SHA-256 为 `94648b446cc0f2ed5ddc43258fbc6b4a10fb3148c1af74c5dd99d0fad0e50331`。原件的占位证明和 API 里的参赛模板仅作为原始文本保存，均在 Lean 构建目标之外。

## 验收口径

1. 数学证明需覆盖所有固定 $0<\tau<1/2$ 和原初值空间。反例需给出合法 $A,k,\tau$ 及正测度的失败初值。证明稿逐项处理长期控制、点极限、边界吸引域及内部错误平衡点的吸引域。[数学证明](research/proof.md)
2. 榜单的数学结论另需单点收敛及 $\tau=1/2$。官方 Lean 验收另需同型 `main` 的闭合证明。构建了模型或证明了其中引理，只按实际声明计入验证。
3. 项目 Lean 代码使用锁定版本。机器验证范围以实际构建和 `#print axioms` 清单为准。论文的连续时间结果与随机离散算法的长期行为分别论述。

## Lean 验证记录

Lean 4.19.0 / mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。论文有序谱隙版本由 `paper_eigengap_convergence` 给出，同时断言每个合法初值的全局存在唯一性。严格区间的单点极限为 `strict_principal_limit`，端点单独复现为 `endpoint_principal_limit`。榜单原命名空间的 `main` 直接应用这两个结果。官方模块与原件只在导入和证明体处不同。[论文主定理](HebbianPCA/GlobalConvergence.lean) · [官方声明的闭合证明](HebbianPCA/Official.lean) · [构建与公理审计命令](HebbianPCA/README.md)

| 环节 | 已验证范围 |
| --- | --- |
| 规格与非空性 | 逐字保留官方声明的类型及辅助定义，将其作为 `Catalogue.Statement : Prop` 编译，证明与 `LeaderboardPointTarget` 等价。`principalEquilibria_nonempty` 从正定性和阈值子空间维数构造主平衡点。`StrictTimescaleConvergence.setConvergence` 证明单点收敛蕴含到非空主平衡集的 Frobenius 乘积距离趋零。 |
| 原始 ODE 的全时上界 | `IsSolution.uniform_frobenius_sq_bound` 对任意 $0<\tau\le1/2$、$A\succeq0$ 和原方程的每个全局解，给出 $\sup_{t\ge0}(\|W\|_F^2+\|M\|_F^2)<\infty$。编译证明使用 $\tau\operatorname{tr}(M^3)+b\operatorname{tr}D$ 的标量比较。 |
| 原始 ODE 的缺陷与下界 | 证明 $D$ 和 $X=D/(1-2\tau)$ 的导数、$e^{4t}D$ 与 $e^{2t/\tau}D$ 的半正定序单调、含任意不定 $D_0$ 的全时矩阵下界。若 $D_0\succeq0,\ A\succeq aI$，$a\ge0$，另得 $M(t)\succeq e^{-t/\tau}M_0+(1-e^{-t/\tau})\,2\tau aI$。 |
| 时间变换与逆矩阵极限 | 从原 `IsSolution` 推出证明稿式 (4)，包括取逆与乘积的导数。证明 $K$ 的负 Gram 导数、迹耗散及 `IsSolution.scaledInverse_tendsto`，即存在 $K_\infty\succeq0$，$K(u)\to K_\infty$ 且 $K(u)\succeq K_\infty$。 |
| 势函数和有限轨长 | 证明式 (9) 的等式、非正性与严格性。`IsSolution.hasDerivWithinAt_potential` 在给定正定可微平方根轨迹时给出势函数导数。`finiteLength_of_exponential_error` 从能量极限、沿轨梯度不等式、耗散和速度界推出速度可积与单点收敛。 |
| 奇异平衡点线性化 | `boundary_linearization_on_G` 验证扩展系统在 $(0,\delta G,0)$ 方向上的真实导数。`exists_positive_eigenmatrix_of_boundary_block` 利用 $k<n,\ A\succ0,\ q>0,\ K_\infty\succeq0,\ K_\infty\ne0$ 构造其正特征方向。 |

全时上界的机器证明可用一个标量检查。取 $b>0$ 使 $A\preceq bI$，记 $E=\tau\operatorname{tr}(M^3)+b\operatorname{tr}D$。利用迹的循环性，$\tau\frac d{dt}\operatorname{tr}(M^3)=3[\operatorname{tr}(WAW^\top)-\operatorname{tr}(M^3)]$。与缺陷导数相加得 $E'+E\le b(4-2\tau)\operatorname{tr}(M^2)-(3-\tau)\operatorname{tr}(M^3)\le k(4b)^3$。最后一步对 $M$ 的正特征值逐项应用 $4b x^2-x^3\le(4b)^3$。积分控制 $E$，再用 $\operatorname{tr}D(t)\ge e^{-2t/\tau}\operatorname{tr}D(0)$ 控制 $\operatorname{tr}(M^3)$ 和 $\operatorname{tr}(WW^\top)$。[Bounds.lean](HebbianPCA/Bounds.lean)

对每个给定全局解，若 $0<\tau\le1/2$、$A\succeq0$ 且 $C=C^\top,\ C^2=A$，则在慢时钟 $u\ge1$ 上有 $\sup_u\|G(u)\|_F<\infty$ 和 $K(u)G(u)\to0$。压缩估计给出 $M$ 在 $\operatorname{ran}K_\infty$ 上的指数衰减上界。若 $A\succeq aI$，对每个 $c<2\tau a$，在 $\ker K_\infty$ 上尾部有 $V^\top M(t)V\succeq cI$。谱框架构造允许零维块。[滤波器控制](HebbianPCA/FilterBounds.lean) · [压缩估计](HebbianPCA/Compression.lean)

零测集论证已验证局部膨胀锥、可数邻域覆盖和时间切片引理。在平衡轨迹附近，若局部流联合连续且满足向量场方程，已从双轨道 Grönwall 估计推出时间 $T$ 映射的严格导数 $\exp(TDf(p))$。[时间映射导数](HebbianPCA/FlowLinearization.lean) · [膨胀锥和零测性](HebbianPCA/ConeEscape.lean)

原方程在所有 $\tau>0$、$A\succeq0$ 下，对每个合法初值有全局解，且在 $[0,\infty)$ 上唯一。证明在任意有限时段用正定性比较控制逆矩阵，构造紧域后延拓。已将该结果接入论文规格，得到 `paperSetConvergenceTarget_iff`。[全局适定性](HebbianPCA/WellPosed.lean) · [论文规格](HebbianPCA/Convergence.lean)

原解还满足 $K_\infty G(u)\to0$。若 $U,V$ 是谱分块中的正交标架，原时间下有 $U^\top F(t)\to0$，且 $(V^\top M V)(V^\top F)-V^\top W$ 的各分量为 $O(\exp(-t/(2\tau)))$。常数可依赖初值和标架。[投影与误差](HebbianPCA/FilterLimit.lean)

记 $N=(V^\top M^2 V)^{1/2}$。在上述谱标架上，已从原方程给出 $N$ 最终正定，以及 $V^\top F-N^{-1}V^\top W$ 每项为 $O(\exp(-t/(2\tau)))$，涵盖 $0<\tau\le1/2$。[压缩滤波误差](HebbianPCA/CompressedError.lean)

已验证原轨迹在扩展的上三角独立坐标中满足换时后的方程。对每个奇异边界平衡点和每个内部错误平衡点，已构造球内的正时间局部流。其各正时间映射在共同方向上的乘子为 $\exp(ct)>1$，其中 $c>0$ 由该点的 Jacobian 决定。局部流也给出了逆 Lipschitz 界和球内的 Haar 零测回拉。[局部流构造](HebbianPCA/LocalFlow.lean) · [两类平衡点的实际局部流](HebbianPCA/EquilibriumFlows.lean)

边界 Jacobian 在任意切向量上的公式已验证。滤波器块在两个实正交谱基中对角化，侧向和时钟坐标的导数为零；它们对滤波器块的一阶影响保留在完整公式中。已验证三角形线性系统的指数坐标公式，允许零特征值处出现与时间成线性关系的项。[边界导数和谱坐标](HebbianPCA/BoundarySpectrum.lean)

对每个固定的严格区间参数，缩放逆矩阵的极限确定压缩子空间。轨迹在压缩坐标中最终进入紧集，局部能量差由残差平方控制，能量耗散与指数可积误差给出有限轨长和单点极限。重建得到两个可能的极限。扩展系统的奇异点吸引域经时钟缩放和 Fubini 切回原初值空间，内部错误平衡点的吸引域经有限时流的局部逆 Lipschitz 性回拉。二者都在原初值空间中零测。[压缩收敛](HebbianPCA/StrictConvergence.lean) · [极限重建](HebbianPCA/StrictLimit.lean) · [坏吸引域](HebbianPCA/BadBasins.lean) · [端点](HebbianPCA/EndpointConvergence.lean)

## LeftToSolve 投稿文件验收

`proofs/aist-hebbian-antihebbian-global-stability.lean` 是可单独交给网站的证明。该文件仅导入网站提供的题面模块，导出精确类型的 `OMA.solution`。本分支沿用根工程的 Lean 4.19 锁定文件以便复现原证明；投稿文件应在网站工具链中检查。

2026-12-02 用官方检查器验收了下列投稿文件。公开 PR 中的 Git blob 已下载复核，逐字节与本地验收版本相同。

| 项目 | 结果 |
| --- | --- |
| 检查器 | `lefttosolve2/open-math-agents@5a687ee8957964c75e9cfa15f7cb806b75f10a30` 的 `tools/oma.sh check aist-hebbian-antihebbian-global-stability` |
| 工具链 | Lean 4.33.1，formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| 检查结论 | `accepted`。Lean 内核通过，公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。 |
| 上游 CI | GitHub Actions 在上游仓库独立运行编译、公理审计，返回 `accepted`。[官方 CI](https://github.com/lefttosolve2/open-math-agents/actions/runs/46803918707/job/143197020267) · [官方 verdict 原件](sources/lefttosolve-verdict-178494.json) |
| 被检查的文件 | 473,744 字节，UTF-8、LF，SHA-256 为 `db621ccbf6c9ea4f69acb4d9914d76e8473d427193d2ab5a8e85fbbc89d082e5` |
| 公开投稿 | 2026-12-02 03:37:17 UTC 由 `wylie-qian` 提交到上游 `main`，PR 只包含本题 Lean 文件。[PR #178494](https://github.com/lefttosolve2/open-math-agents/pull/178494) · [公开提交 5a5d8fc](https://github.com/lefttosolve2/open-math-agents/pull/178494/commits/5a5d8fc94bd638116a1096c50c1127ab58a39f36) |
| 投稿顺位 | `yiyuanli939` 已于 2026-12-01 20:28:17 UTC 提交同题证明并通过 CI。若其稿先合并，首解仍归该作者。[在先 PR #173689](https://github.com/lefttosolve2/open-math-agents/pull/173689) |
| 最短证明资格 | `tools/prooflen.py` 对此稿计 337,017 字符，对在先稿计 360,242 字符，相差 23,225 字符（6.45%）。此稿满足以该版本为基准的替换门槛。最终记录由网站在合并后记载。[网站投稿与计分规则](https://lefttosolve.com/join.txt) |
