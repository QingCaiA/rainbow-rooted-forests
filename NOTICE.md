# 许可与归属

QingCaiA，2026 年 12 月 13 日。OpenAI Codex 参与问题选择、证明、Lean 形式化、核验、实验、查新与写作。未送交独立同行评审。

代码、脚本和配置按 [MIT](LICENSE) 授权。论文、图示和说明按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 授权。再利用后者时请注明 QingCaiA、[本作品地址](https://github.com/QingCaiA/rainbow-rooted-forests)、许可及所作变更。

## 直接复用

[固定上游 ef21fa4](https://github.com/QingCaiA/rainbow-rooted-substitution/tree/ef21fa4acf104af2971e6cb53047b683b9976345) 的 [MIT](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/LICENSE) 原文保留。[上游来源](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/NOTICE.md) 追溯至逐色配额指数谱、松链秩及此前各项工作。共享源文件的 [SHA-256 清单](verification/upstream.tsv) 包含 Exponent100 的 148 个模块和 7 项配置、许可及重放文件，每项按 Git 对象字节核对。未分发外部包、依赖编译产物或外部论文。

新证明模块文件名以 105 结尾。Tree105 的几何证明改写自 Geometry96，Grow105 改写 Mixed100 的逐层插入与 Frame100 的起点比较，Chains105 的坐标论证沿用 Ports100 的左右臂转换思路。其余前提和新增证明的分工见[论文](PAPER.md)和[索引](CLAIMS.md)。Audit.lean、verify.py 在上游工具上更新模块、核查和输出。下列外部许可表按相同的锁文件保留。

## 外部依赖及原始许可

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
