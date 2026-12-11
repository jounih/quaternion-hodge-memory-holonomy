"""Draw deterministic vector figures and typeset the measurements used by TeX."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from evidence import HERE, replay

TEAL, ORANGE, NAVY = "#096c70", "#aa4b26", "#24364a"
FIGS = (
    "fig1_bimodule_architecture_and_hurwitz",
    "fig2_leverage_and_holonomy_drift",
    "fig3_holonomy_auroc_and_borromean_repair",
)


def macros(d):
    rows = {}

    def put(name, key, fmt):
        rows[name] = format(d[key], fmt)

    for name, key in [
        ("RevAP", "scalar_all_torsion_ap"),
        ("ScalarPrev", "scalar_prevalence"),
        ("FramePrev", "frame_prevalence"),
        ("ShiftLow", "frame_shiftmin"),
        ("ShiftHigh", "frame_shiftmax"),
        ("Full", "scalar_all_full_auc"),
        ("Entropy", "scalar_all_entropy_auc"),
        ("Blind", "scalar_coherent_false_full_auc"),
        ("Rev", "scalar_all_torsion_auc"),
        ("ScalarAP", "scalar_all_full_ap"),
        ("EntropyAP", "scalar_all_entropy_ap"),
        ("FrameAP", "frame_all_sheaf_edge_ap"),
        ("FrameEntropyAP", "frame_all_entropy_ap"),
        ("LoopAP", "frame_all_loop_ap"),
        ("Frame", "frame_all_sheaf_edge_auc"),
        ("FrameEntropy", "frame_all_entropy_auc"),
        ("Loop", "frame_all_loop_auc"),
        ("OodFrame", "frame_ood_sheaf_edge_auc"),
        ("OodEntropy", "frame_ood_entropy_auc"),
        ("OodLoop", "frame_ood_loop_auc"),
        ("MseBefore", "scalar_mse_before"),
        ("MseAfter", "scalar_mse_after"),
        ("AccBefore", "scalar_accuracy_before"),
        ("AccAfter", "scalar_accuracy_after"),
    ]:
        put(name, key, ".3f")
    for name, key, fmt in [
        ("Arrivals", "arrivals", "d"),
        ("PolarTen", "polar_ten", "d"),
        ("PolarOne", "polar_one", "d"),
        ("RelaxOne", "relax_one", "d"),
        ("PayloadDrift", "payload_drift", ".2f"),
        ("CheckedUs", "checked_us", ".1f"),
        ("GrowMs", "grow_ms", ".3f"),
        ("TrainGraphs", "train_graphs", ",d"),
        ("Width", "width", "d"),
        ("Batch", "batch", "d"),
        ("Rate", "rate", "g"),
        ("Epochs", "epochs", "d"),
        ("Queries", "queries", ",d"),
        ("Seeds", "seeds", "d"),
        ("Oct", "oct", ".4f"),
        ("Drift", "polar_decoded_error", ".4f"),
        ("Period", "period", "d"),
        ("Success", "successful", "d"),
        ("Trials", "trials", "d"),
        ("Cubic", "cubic", ".8f"),
        ("Draws", "draws0", "d"),
        ("AxisHigh", "axis_degrees2", ".1f"),
    ]:
        put(name, key, fmt)
    rows["LeanVersion"] = "4.36.0"  # verify_paper checks the executing compiler
    mant, exp = format(d["quat"], ".2e").split("e")
    rows["Quat"] = mant + r"\times 10^{" + str(int(exp)) + "}"
    rows["Threshold"] = "10^{" + str(int(np.log10(d["threshold"]))) + "}"
    return "".join(r"\newcommand{\m" + k + "}{" + v + "}\n" for k, v in rows.items())


def generate(d, directory=HERE):
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 9,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.labelcolor": NAVY,
            "text.color": NAVY,
            "axes.titlelocation": "left",
            "axes.titleweight": "bold",
            "axes.titlesize": 10,
            "pdf.fonttype": 42,
            "axes.axisbelow": True,
        }
    )
    directory = Path(directory)
    (directory / "measurements.tex").write_text(macros(d))

    def save(fig, idx):
        fig.savefig(
            directory / (FIGS[idx] + ".pdf"),
            metadata={"CreationDate": None, "ModDate": None},
        )
        plt.close(fig)

    fig, (a, b) = plt.subplots(
        1,
        2,
        figsize=(7.2, 2.4),
        gridspec_kw={"width_ratios": [1.35, 1]},
        layout="constrained",
    )
    a.axis("off")
    a.set_title("A   The commuting update")
    coords = [(0.20, 0.79), (0.79, 0.79), (0.20, 0.20), (0.79, 0.20)]
    nodes = []
    for (x, y), label in zip(coords, [r"$x$", r"$Bx$", r"$xp$", r"$(Bx)p=B(xp)$"]):
        node = a.text(
            x,
            y,
            label,
            ha="center",
            va="center",
            fontsize=13,
            bbox=dict(boxstyle="round,pad=.32", fc="#edf5f4", ec="none"),
        )
        nodes.append(node.get_bbox_patch())
    for i, j, label in [
        (0, 1, "check"),
        (2, 3, "check"),
        (0, 2, "gate"),
        (1, 3, "gate"),
    ]:
        x, y = coords[i]
        u, v = coords[j]
        a.annotate(
            "",
            xy=(u, v),
            xytext=(x, y),
            arrowprops=dict(arrowstyle="->", patchA=nodes[i], patchB=nodes[j],
                            shrinkA=3, shrinkB=3, color=TEAL),
        )
        a.text(
            (x + u) / 2 + (0.07 if x == u else 0),
            (y + v) / 2 + (0.07 if y == v else 0),
            label,
            ha="center",
            fontsize=8,
        )
    b.set_title("B   Matched right gate")
    for i, (key, color) in enumerate([("quat", TEAL), ("oct", ORANGE)]):
        b.scatter(d[key], i, color=color, s=52)
    b.set_yticks([0, 1], ["Quaternion", "Octonion"])
    b.set_ylim(-0.65, 1.65)
    b.set_xscale("log")
    b.set_xlim(1e-17, 10)
    b.grid(axis="x", alpha=0.2)
    b.set_xlabel("Worst-case leakage amplitude")
    save(fig, 0)
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.2, 2.8), layout="constrained")
    x = np.arange(3)
    a.bar(x, [d[f"leverage{i}"] for i in x], width=0.44, color=TEAL, label="Worst edge")
    a.scatter(
        x,
        [d[f"gaussian{i}"] for i in x],
        marker="D",
        color=ORANGE,
        label="Isotropic mean",
    )
    a.set_xticks(x, [str(d[f"edges{i}"]) for i in x])
    a.set_xlabel("Quaternion edges")
    a.set_ylabel("Retained squared fraction")
    a.set_title("A   Equal logical capacity")
    a.legend(frameon=False)
    x = np.arange(4)
    modes = ("direct_frame", "intertwiner", "polar", "missing")
    b.bar(x - 0.17, [d[k + "_norm"] for k in modes], 0.34, color=TEAL, label="Norm")
    b.bar(
        x + 0.17,
        [d[k + "_decoded_error"] for k in modes],
        0.34,
        color=ORANGE,
        label="Return error",
    )
    b.set_xticks(x, ["Frame", "Chart map", "Polar", "No map"], rotation=18)
    b.set_ylim(0, 1.33)
    b.legend(frameon=False, ncol=2, fontsize=8)
    b.set_ylabel("Amplitude")
    b.set_title("B   Closed constraint loop")
    save(fig, 1)
    fig, (a, c, b) = plt.subplots(
        1,
        3,
        figsize=(7.5, 2.7),
        gridspec_kw={"width_ratios": [1.4, 0.85, 1]},
        layout="constrained",
    )
    labels = [
        "Scalar / pooled",
        "Scalar / coherent",
        "Frame / pooled",
        "Frame / shifted",
    ]
    for i, (task, s, method) in enumerate(
        [
            ("scalar", "all", "full"),
            ("scalar", "coherent_false", "full"),
            ("frame", "all", "sheaf_edge"),
            ("frame", "ood", "sheaf_edge"),
        ]
    ):
        vals = [d[f"{task}_{s}_{m}_auc"] for m in (method, "entropy")]
        a.plot(vals, [i, i], color="0.7", zorder=1)
        for v, col, m, lab in zip(
            vals, [TEAL, ORANGE], ["o", "x"], ["Residual", "Entropy"]
        ):
            a.scatter(v, i, color=col, marker=m, label=lab if i == 0 else None)
    a.axvline(0.5, ls=":", color="0.5")
    a.set_yticks(range(4), labels)
    a.set_ylim(3.6, -1)
    a.legend(loc="upper center", frameon=False, fontsize=8, ncol=2)
    a.set_xlabel("Error-detection AUROC")
    a.set_title("A   Error detection")
    c.scatter([0, 1], [d["pairperiod"], d["period"]], color=[TEAL, ORANGE], s=38)
    c.axhline(0, color="0.7", lw=0.8, zorder=0)
    c.set_xticks([0, 1], ["Pair", "Triple"])
    c.set_xlim(-0.5, 1.5)
    c.set_ylim(-1.2, 0.3)
    c.set_yticks([d["period"], d["pairperiod"]])
    c.set_ylabel("Oriented period")
    c.set_title("B   Borromean test")
    x = np.arange(3)
    b.bar(x, [d[f"axis_degrees{i}"] for i in x], width=0.5, color=TEAL)
    b.set_xticks(x, [f"{d[f'sigma{i}']:g}" for i in x])
    b.set_xlabel("Noise s.d.")
    b.set_ylabel("Median axis error (deg.)")
    b.set_title("C   Axis repair")
    save(fig, 2)


if __name__ == "__main__":
    generate(replay())
