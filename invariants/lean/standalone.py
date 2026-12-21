"""Collect a proof and its local imports in one Mathlib-only Lean file.

Run from this directory with Python 3.10 or later. Use the project's
pinned toolchain and Mathlib revision. For example

    python standalone.py AbelianSeparation > /tmp/AbelianSeparation.lean
    lake env lean -DautoImplicit=false /tmp/AbelianSeparation.lean
"""

import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKAGES = {
    "JointMetric": (
        ["JointMetric"],
        [
            "JointMetric.kernel",
            "JointMetric.projected_dimension",
            "JointMetric.Joint.pull",
            "JointMetric.aggregate",
            "JointMetric.kernel_sum",
            "JointMetric.Joint.charge",
            "JointMetric.Joint.infimum",
            "JointMetric.Joint.prices",
            "JointMetric.Joint.increment",
            "JointMetric.Joint.squeeze",
            "JointMetric.joint_bounds",
            "JointMetric.metric_bounds",
            "JointMetric.gap_nonneg",
            "JointMetric.gap_symm",
            "JointMetric.gap_zero",
            "JointMetric.triangle",
            "JointMetric.contraction",
        ],
    ),
    "CovarianceJets": (
        ["CovarianceJets"],
        [
            "Orientation.probe_iff",
            "Orientation.unique_slope",
            "Orientation.relative_signs",
            "Jets.mass",
            "Jets.positive_weights",
            "Jets.parameter_bounds",
            "Jets.first",
            "Jets.second",
            "Jets.third",
            "Jets.directions",
            "Jets.circuit",
            "Jets.jac_signs",
            "Jets.one_probe",
        ],
    ),
    "CollisionRecovery": (
        ["CubeRecovery"],
        [
            "Collision.fourth_iff",
            "Collision.fourth_distinct",
            "Collision.completion",
            "Collision.count",
            "Collision.tally",
            "Collision.shape_unique",
            "Collision.folded_recovery",
            "Collision.closer_pair",
            "Collision.isometry",
            "Collision.chart_recovery",
            "Collision.hilbert_aligned",
            "Collision.moment_support",
            "Collision.interpolates",
            "Collision.four_sum",
            "Collision.four_rank",
            "Collision.fourth_of_relation",
            "Collision.rect_rank",
            "Collision.rect_recovery",
            "Collision.recover_all",
            "Collision.higher",
            "Collision.recovered_distance",
        ],
    ),
    "VarianceModes": (
        ["VarianceProducts"],
        [
            "Variance.complete",
            "Variance.seven",
            "Variance.all_positive",
            "Variance.stationary_iff",
            "Variance.second",
            "Variance.actual_index",
            "Variance.indices",
            "Variance.exists_best",
            "Variance.Best.critical",
            "Variance.Critical.compare",
            "Variance.classify",
            "Variance.crossing",
            "Variance.tie",
            "Variance.higher",
            "Variance.best_iff",
            "Variance.four",
            "Variance.four_optima",
            "Variance.joint_count",
            "Variance.many_optima",
        ],
    ),
    "OddSpectrum": (
        ["OddPencil"],
        [
            "Eliminant.Pencil.increasing",
            "Eliminant.Pencil.positive",
            "Eliminant.Pencil.Certificate.prove",
            "Eliminant.Pencil.all_nine",
            "Eliminant.Pencil.range",
        ],
    ),
    "FivePointMorse": (
        ["FiveIndices"],
        [
            "Eliminant.Box.holds.mul",
            "Eliminant.Box.holds.inv",
            "Eliminant.Box.root",
            "Eliminant.Certified.enumerate",
            "Eliminant.Covariance.euler",
            "Eliminant.Certified.boxes",
            "Eliminant.Hessian.negative_index",
            "Eliminant.Input.stationary",
            "Eliminant.Input.second",
            "Eliminant.Input.index_eq",
            "Eliminant.Certified.audit",
            "Eliminant.ParabolaRealProjection.counts",
            "Eliminant.TripleRealProjection.counts",
            "Eliminant.ParabolaIndices.certified_table",
            "Eliminant.TripleIndices.certified_table",
            "Eliminant.ParabolaIndices.indices",
            "Eliminant.TripleIndices.indices",
            "Eliminant.all_real",
            "Eliminant.index_polynomial",
            "Eliminant.from_hessian",
            "Eliminant.from_action",
        ],
    ),
    "CovarianceRecovery": (
        ["MorseHierarchy"],
        [
            "Morse.cutting",
            "Morse.difference_gain",
            "Morse.beta_nonneg",
            "Morse.beta_closed",
            "Morse.beta_one",
            "Morse.bound",
            "Morse.attain",
            "Morse.maximum",
            "Morse.full_maximum",
            "Morse.whole",
            "Morse.pair_unique",
            "Morse.decode",
            "Morse.polynomial",
            "Morse.specialization",
            "Morse.polar",
            "Morse.count",
            "Morse.measured",
            "Morse.inverse",
            "Morse.Experiment.reading",
            "Morse.Experiment.recover",
            "Morse.Experiment.degree",
            "Morse.Experiment.polar_sum",
            "Morse.threshold",
            "Morse.minima",
            "Morse.recover_hits",
            "Morse.shift",
            "Morse.local_law",
            "Morse.observed_shift",
            "Morse.Experiment.localized_reading",
            "Morse.Experiment.hierarchy",
            "Morse.Experiment.sufficient",
        ],
    ),
    "OrthantDegree": (
        ["RegionHierarchy","EightReadings"],
        [
            "Chamber.Orbit.exact_count",
            "Chamber.Orbit.even_excess",
            "Chamber.Orbit.tight",
            "Chamber.classification",
            "Chamber.least_degree",
            "Chamber.Transport.profile",
            "Chamber.blind",
            "Chamber.reading_four",
            "Chamber.hierarchy",
            "Chamber.lower_bound",
            "Chamber.inverse",
            "Chamber.Eight.separation",
            "Chamber.Eight.comparison",
            "Chamber.Eight.only_one",
            "Chamber.Eight.local_values",
        ],
    ),
    "FivePointSystems": (
        ["FiveTraceRanks"],
        [
            "Cone.Witness.exact_value",
            "Cone.all_subsets",
            "Cone.ranks",
            "Cone.readings",
            "Cone.only_triple",
            "Cone.reading_values",
            "Cone.recovered_rank",
            "Cone.three_from_readings",
            "Cone.difference",
            "Cone.loss",
            "Eliminant.Exclusion.coprime",
            "Eliminant.Forward.force",
            "Eliminant.Backward.lift",
            "Eliminant.Backward.unique",
            "Eliminant.Certified.equiv",
            "Eliminant.Certified.monogenic",
            "Eliminant.Certified.quotient",
            "Eliminant.Certified.report",
            "Eliminant.Parabola0Projection.counts",
            "Eliminant.Parabola1Projection.counts",
            "Eliminant.Parabola2Projection.counts",
            "Eliminant.Triple0Projection.counts",
            "Eliminant.Triple1Projection.counts",
            "Eliminant.Triple2Projection.counts",
            "Eliminant.six",
            "Eliminant.from_tensor",
            "Eliminant.actual_loss",
            "Eliminant.Report.cubic",
            "Eliminant.bridge",
        ],
    ),
    "HermiteRanks": (
        ["RootRanks"],
        [
            "RealBlocks.dimension",
            "RealBlocks.rank",
            "RealBlocks.inertia",
            "RealBlocks.recover",
            "Cubic.NilMap.block",
            "Cubic.NilMap.comparison",
            "Cubic.reduction_iff",
            "Cubic.real_identity",
            "Cubic.extension",
            "Cubic.recover",
            "Cubic.finite_roots",
            "Cubic.hermite",
        ],
    ),
    "FivePointRoots": (
        ["FiveCounts"],
        [
            "Sturm.sound",
            "Five.parabola0_count",
            "Five.parabola1_count",
            "Five.parabola2_count",
            "Five.triple0_count",
            "Five.triple1_count",
            "Five.triple2_count",
        ],
    ),
    "RepetitionBounds": (
        [
            "SectorChanges",
            "PairBudgets",
            "BudgetSteps",
            "DoubledBranch",
            "DoubledRational",
        ],
        [
            "CopyBound.two",
            "CopyBound.three",
            "Adaptive.first_moment",
            "Adaptive.signed_index",
            "Adaptive.halves",
            "Adaptive.halves_right",
            "Adaptive.gap",
            "Adaptive.crossing",
            "Adaptive.quota",
            "Adaptive.width",
            "Adaptive.changes",
            "PairBudget.gain",
            "PairBudget.second_term",
            "PairBudget.strict",
            "PairBudget.separate",
            "PairBudget.required",
            "CopyBound.adjacent",
            "CopyBound.separation",
            "CopyBound.needed",
            "PriceDescent.monotone",
            "PriceDescent.near_maximum",
            "PriceDescent.secant",
            "PriceDescent.nearby",
            "PriceDescent.stop",
            "PriceDescent.jump",
            "Doubled.named",
            "Doubled.no_wall",
            "DoubleRat.marked_even",
            "DoubleRat.irrational",
            "DoubleRat.no_wall",
            "DoubleRat.named",
        ],
    ),
    "PlanePairs": (
        ["SplitEvents", "OddPackets", "MirrorProfiles"],
        [
            "PairProfiles.Event.test",
            "PairProfiles.Trace.unique",
            "PairProfiles.triangle",
            "OddPackets.recover",
            "PairProfiles.two_centers",
            "PairProfiles.top_step",
        ],
    ),
    "PrimeFourier": (
        ["PrimeFourier"],
        ["Fourier.reduce_det", "Fourier.chebotarev"],
    ),
    "BranchFiltrations": (
        ["BranchPhases", "PrimeFourier", "BranchQuotas"],
        [
            "BranchPrices.Active.expose",
            "BranchPrices.recover",
            "BranchPrices.rounded",
            "BranchDigits.isolated",
            "BranchPhases.recover",
            "Fourier.chebotarev",
            "BranchQuotas.rado",
        ],
    ),
    "PoincareRecovery": (
        ["TwoGroups"],
        [
            "Poincare.Contacts.transfer",
            "Poincare.Contacts.recover",
            "Poincare.Contacts.smooth_case",
            "Poincare.TwoGroups.rigid",
        ],
    ),
    "ConductorRecovery": (
        ["PolarizedCode", "ComplementQueries", "AdaptiveCharges"],
        [
            "Conductor.Reciprocal.half",
            "Conductor.Reciprocal.recover",
            "Conductor.Reciprocal.even_translation",
            "Conductor.formula",
            "Conductor.Polarized.reciprocity",
            "Conductor.Splits.laminar",
            "Conductor.Splits.dichotomy",
            "Conductor.Splits.endpoints",
            "Conductor.Splits.parabola",
            "Conductor.Splits.antipode",
            "Conductor.Splits.combine",
            "Conductor.Splits.separate",
            "Conductor.Splits.truncate",
            "Conductor.Splits.one_per_index",
            "Conductor.Splits.prefix_nonnegative",
            "Conductor.Queries.count",
            "Conductor.Queries.lower_bound",
            "Conductor.Queries.sufficient",
        ],
    ),
    "StableReadings": (
        ["StableReadings"],
        ["Noise.transport", "Noise.at_mean", "Noise.Coupling.sharp", "Noise.two_cases"],
    ),
    "NewtonCertificates": (
        ["ScoreBalls"],
        [
            "NewtonBalls.unique_root",
            "NewtonBalls.covariance_check",
            "NewtonBalls.sparse_check",
            "NewtonBalls.distinct_simple_roots",
        ],
    ),
    "TwinPrices": (
        ["TwinMargin"],
        ["Pivots.supporting", "Pivots.margin"],
    ),
    "RandomSigns": (
        ["SignMoments", "LinearProbes"],
        [
            "Signs.maximum",
            "Signs.moments",
            "Signs.short_iff_consistent",
            "Signs.Short.histogram",
        ],
    ),
    "RealPatchworking": (
        ["CyclePairs"],
        [
            "QuadraticCycle.no_eight",
            "QuadraticCycle.three_blocks",
            "QuadraticCycle.pair_obstruction",
        ],
    ),
    "PositiveSplitting": (
        ["TwentyBranches"],
        ["LocalSparse.initial", "LocalSparse.consecutive", "LocalSparse.twenty"],
    ),
    "LatticeRecovery": (
        ["SignedTests"],
        [
            "Dictionaries.rank_recovery",
            "Dictionaries.SmithTests.recovery",
            "Dictionaries.signed_recovery",
        ],
    ),
    "TropicalBound": (
        ["TropicalBound", "TropicalProduct"],
        [
            "Tropical.Cells.edge_independence",
            "Tropical.Cells.nonsingular_sample",
            "Tropical.Cells.binomial_bound",
            "Tropical.Cells.product_bound",
        ],
    ),
    "ImageDegrees": (
        ["FiberAction", "SharpSite"],
        [
            "FiberRank.action_exact",
            "FiberRank.real_mass",
            "FiberPowers.exact_cutoff",
            "FiberPowers.midpoint_cutoff",
        ],
    ),
    "SparseProjections": (
        ["SparseLabels", "ProjectionRanks"],
        [
            "Projected.Coordinates.restrict_iff",
            "Projected.PositiveTuple.least_joint",
            "Projected.Catalogue.Supports.all_projections",
        ],
    ),
    "AbelianSeparation": (
        ["FourWitness"],
        [
            "MixedLinear.field_inequality",
            "MixedLinear.one_bit",
            "MixedLinear.abelian_separation",
        ],
    ),
    "CentralLevel": (
        ["TwoToThree"],
        [
            "Grid.left_gap",
            "Grid.right_gap",
            "Grid.Geometry.from_left",
            "Grid.Geometry.from_right",
            "Grid.Geometry.threshold",
            "Grid.Scale.shifted",
            "Grid.Balance.least",
            "Grid.linear_segment",
            "Grid.exact_on_cell",
            "Grid.rounded_optimum",
            "Grid.central_test",
            "Grid.Family.order",
            "Grid.Family.split",
            "Grid.Family.leaf",
            "Grid.Family.jump",
            "Grid.Data.scaled_best",
            "Grid.Data.test",
            "Grid.Data.central",
            "Grid.actual",
            "Grid.principal_value",
            "Grid.Family.crossing",
            "Grid.Data.per_copy",
            "Grid.central_formula",
            "Grid.equal_copies",
            "Grid.spread_upper",
            "Grid.support_bound",
            "Grid.envelope",
            "Grid.compact_dual",
            "Grid.max_dominates",
            "Grid.optimal_box",
            "Grid.global_price",
            "Grid.adjunction",
            "Grid.Depth.residual",
            "Grid.compatible_add",
            "Grid.rectangles",
            "Grid.matrix_sub",
            "Grid.matrix_split",
            "Grid.geometry",
            "Grid.continuous_inputs",
            "Grid.selected_charge",
            "Grid.collapse",
            "Grid.repeated_actual",
            "Grid.Data.threshold_set",
            "Grid.finite_chord",
            "Grid.midpoint",
            "Grid.repeated_midpoint",
            "Grid.pair_formula",
            "Grid.shifted",
            "Grid.pair_slope",
            "Grid.depth_exists",
            "Grid.from_pair_values",
            "Grid.repeated_from_pairs",
        ],
    ),
    "ThreeSiteHierarchy": (
        ["OddBounds", "HierarchyResults"],
        [
            "Diagonal.dominates",
            "Diagonal.weighted_exists",
            "Diagonal.Weighted.per_column",
            "Diagonal.Weighted.lower",
            "Diagonal.Weighted.increment",
            "Diagonal.Weighted.interval",
            "Diagonal.Step.recurrence",
            "Diagonal.Step.cost_eq",
            "Diagonal.eliminate",
            "Diagonal.Laws.integral_upper",
            "Diagonal.Laws.upper",
            "Diagonal.Laws.extract_bound",
            "Diagonal.Laws.lower",
            "Diagonal.exists_run",
            "Diagonal.Run.total",
            "Diagonal.Run.finite_bounds",
            "Diagonal.Run.relative_width",
            "Diagonal.Laws.price_rule",
            "Diagonal.Laws.restricted",
            "Diagonal.placed_hierarchy",
            "Restriction.exact_matrix_hierarchy",
            "Restriction.certified_hierarchy",
            "Prices.submodular",
            "Chains.chain_recovery",
        ],
    ),
    "RandomZeros": (
        ["ProbabilityHierarchy", "MomentHierarchy"],
        ["RandomModulus.probability_hierarchy", "RandomModulus.moment_hierarchy"],
    ),
    "OverlapDegrees": (
        ["EulerHierarchy", "MomentGap"],
        [
            "Overlap.integral_degrees",
            "Overlap.integral_down",
            "Overlap.integral_strict",
            "Overlap.integral_reconstruction",
            "Overlap.sharp_moments",
        ],
    ),
    "RankInequalities": (
        ["IngletonValue"],
        ["Ingleton.optimized_bound", "Ingleton.modular_convolution"],
    ),
}


def collect(name: str) -> str:
    targets, theorems = PACKAGES[name]
    imports, bodies = {}, {}

    def visit(stem):
        if stem in bodies:
            return
        source = HERE / "DegreeInvariants" / f"{stem}.lean"
        lines = []
        for line in source.read_text(encoding="utf-8").splitlines():
            if line in ("module", "@[expose] public section"):
                continue
            if line.startswith("public import DegreeInvariants."):
                visit(line.split(".")[-1])
            elif line.startswith("public import "):
                imports[line.removeprefix("public ")] = None
            else:
                lines.append(line)
        # Close the local section which the individual module ends implicitly.
        body = "\n".join(lines).strip()
        if "noncomputable section" in lines and body.find(
            "noncomputable section"
        ) < body.find("namespace "):
            body += "\nend"
        bodies[stem] = f"-- DegreeInvariants.{stem}\nsection\n{body}\nend"

    for module in targets:
        visit(module)
    toolchain = (HERE / "lean-toolchain").read_text().strip()
    header = f"-- {name}   |   {toolchain}   |   Mathlib v4.37.0\n-- Generated by standalone.py from the individual proofs.\n"
    footer = "\n".join(f"#print axioms DegreeInvariants.{n}" for n in theorems)
    return (
        header
        + "\n".join(imports)
        + "\n\nset_option autoImplicit false\nset_option maxHeartbeats 800000\n\n"
        + "\n\n".join(bodies.values())
        + "\n\n"
        + footer
        + "\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", choices=PACKAGES)
    print(collect(parser.parse_args().package), end="")
