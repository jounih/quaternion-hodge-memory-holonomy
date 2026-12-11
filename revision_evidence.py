"""Recompute the published digit outcomes and error-ranking tables."""
from statistics import mean, median
import math
import numpy as np
from sklearn.metrics import roc_auc_score
from observations import read

def revision_tex():
    audit = read(985, "audit")
    digits = read(985, "digits")
    views = read(987, "replicates")
    rows = audit["rows"]
    lines = []

    def macro(name, value):
        lines.append("\\newcommand{\\" + name + "}{" + str(value) + "}")

    def table(name, records):
        macro(name, "\n" + "\n".join(" & ".join(r) + r" \\" for r in records) + "\n")

    memory = []
    for i, order in enumerate(digits["orders"] + [None]):
        row = ["".join(map(str, order)) if order else "Pooled"]
        for method in ("frozen_polar", "global_relaxation", "unregistered_svd", "aligned_sleep"):
            appends = [
                r
                for r in digits["appends"]
                if r["method"] == method
                and (order is None or r["seed"] == digits["seeds"][i])
            ]
            rates = [
                sum(r[k + "_correct"] for r in appends)
                / sum(r[k + "_count"] for r in appends)
                for k in ("old", "new")
            ]
            row.extend(f"{100 * v:.2f}" for v in rates)
        memory.append(row)
    table("digitRows", memory)
    macro("polarOld", memory[-1][1])
    macro("svdOld", memory[-1][5])
    fr = [r for r in digits["appends"] if r["method"] == "frozen_polar"]
    macro("readShift", f"{median(r['competing_key_read_mean_l2'] for r in fr):.3f}")
    macro("validateTime", f"{median(r['validate_write_us'] for r in fr):.1f}")
    macro("modelName", audit["model"]["name"].split("/")[-1])
    for key, name in [("all", "All"), ("high_confidence", "High")]:
        p = audit["panels"][key]
        for field, suffix in [
            ("n", "Edges"),
            ("errors", "Errors"),
            ("components", "Graphs"),
        ]:
            macro("audit" + name + suffix, p[field])
    macro("baseAccuracy", f"{100 * audit['routing']['single_pass']['accuracy']:.2f}")
    interval = audit["panels"]["all"]["scores"]["hodge"]["auroc_delta_vs_entropy"][
        "ci95"
    ]
    for name, value in zip(("deltaLow", "deltaHigh"), interval, strict=True):
        macro(name, f"{value:.3f}")
    scores = []
    for key, label in [
        ("entropy", "Token entropy"),
        ("p_error", r"$1-p$"),
        ("hodge", "Hodge residual"),
        ("reversal", "Reversal"),
        ("loop", "Loop"),
        ("obs2", "Square class"),
        ("borromean_l3", "Borromean cubic"),
        ("combined", "Combined geometry"),
    ]:
        cells = []
        for panel in ("all", "high_confidence"):
            chosen = [
                r
                for r in rows
                if panel == "all" or math.exp(r["first"]["logp"]) >= 0.85
            ]
            auc = roc_auc_score(
                [r["first"]["answer"] != r["truth"] for r in chosen],
                [r["scores"][key] for r in chosen],
            )
            np.testing.assert_allclose(
                auc, audit["panels"][panel]["scores"][key]["auroc"]["value"]
            )
            cells.append(f"{auc:.3f}")
        scores.append([label, *cells])
    table("liveRows", scores)
    route = []
    for key, label in [
        ("single_pass", "Single pass"),
        ("geometry", "Combined"),
        ("curl_only", "Curl only"),
        ("confidence", "Confidence"),
        ("entropy", "Entropy"),
        ("random", "Random"),
    ]:
        r = audit["routing"][key]
        route.append(
            [
                label,
                str(r["calls"]),
                f"{100 * r['accuracy']:.2f}",
                f"{100 * r['delta_accuracy']['single_pass']:.2f}",
            ]
        )
    table("routeRows", route)
    for method in ("raw", "sync"):
        val = mean(r["digits_base"][method]["r1"] for r in views["replicates"])
        macro(method + "Retrieval", f"{100 * val:.1f}")
    return "\n".join(lines) + "\n"


