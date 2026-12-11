# What Quaternion Memory Preserves and What Graph Consistency Can Detect

Jouni Helminen · Independent Researcher · v1.0.0

Which changes to a memory preserve a previous answer, and which errors can an auditor detect from agreement alone? In a quaternion memory, left-acting checks commute with ordered right-acting commands. Cleanup preserves the encoded register exactly, yet appending a compatible key can change an old read. Across five orders of handwritten digit classes, frozen polar insertion retrieves 86.75% of old-class queries against 19.69% for unregistered spectral refitting. Registering the refit recovers the difference. The converse problem arises when several predictions support the same wrong answer. On a constrained difference task, Qwen2.5-7B-Instruct answers only 6.55% correctly. Token uncertainty ranks its errors better than every tested consistency score. We give a sharp linear-query lower bound for distinguishing coherent errors and an exact example in which a closed change of checks rotates a register while preserving its norm.

## Manuscript

Read [the paper](main.pdf). Build from [the source](main.tex) with `latexmk -pdf main.tex` using TeX Live.

## Verification

Replays the bundled Lean certificates and checks the digit outcomes and model error-ranking tables and reproduces the figures from published aggregate measurements. Training and model inference are outside the scope of this release verifier. Install Python 3.10+, Matplotlib, NumPy and scikit-learn, Lean 4.36.0 (with leanchecker), TeX Live and Poppler. From the release directory run

```sh
python3 -B verify_paper.py
```

## License

The manuscript and figures use CC BY 4.0. See [LICENSE](LICENSE) for software terms.
