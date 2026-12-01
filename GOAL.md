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
