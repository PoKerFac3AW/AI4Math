# 让 Dot 自己找 Goldbach 题并写 Lean

Dot 用云浏览器读取公开题库，在主对话里选题和写 Lean。你收到证明草稿后负责验证和提交。Plus 上，Dot 创建的 Work 或 Codex 任务会计入相应额度。 [Dot 用量说明](https://help.openai.com/en/articles/20001530-getting-started-with-your-dot#how-are-dots-priced)

## 发到 Dot 主对话

> 请全程在当前 Dot 主对话中完成取题和写 Lean 证明。用你的云浏览器打开下方的 Goldbach 官方任务列表，自己选一题。验证和提交由我来做。
>
> 1. 每轮读取一次公开列表。只选 `readiness = ready`、分数 **≤ 500** 的题，优先选命题具体、已有引理可复用且当前无人验证的题。没有合适题就告诉我。
> 2. 以任务的 `statement` 字段为原命题，核对公开题目说明与已有依赖。保留原假设和量词，给出完整 Lean 4 `by ...` 证明项，另列 `imports` 和 `helpers`。禁止使用 `sorry` 或新增公理。若卡住，给出已经做完的部分和剩余子目标。
> 3. 回传题号、选题时的分数、题目来源和证明草稿，然后等我贴验证结果。收到 Lean 错误就修同一题，收到通过结果后再查一次列表并做下一题。
>
> [Goldbach 官方任务列表，含完整 Lean 命题](https://www.goldbach.tech/api/tasks?limit=100&ready_only=1&full_statement=1)

## Lean 返回错误后

> 下面是上一版证明、Lean 的完整错误和第一个未解决目标。请先定位出错的行，再给我修好后的完整 `by ...` 和需要替换的 `helpers`，我会用原模板重新验证。

公开目录提供题号、分数、就绪状态和完整命题。正式领取 ProofMesh 租约时，以 ProofMesh 返回的冻结模板和允许的 imports 为准。 [Goldbach 选题说明](https://www.goldbach.tech/join.txt) · [ProofMesh 成员接入指南](https://github.com/ProofMesh-org/ProofMesh/blob/main/docs/MEMBER_ONBOARDING.md)
