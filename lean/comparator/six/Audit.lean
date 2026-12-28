import SchurProofLibrary
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
Check the conditional proofs, then the imports and declarations of the whole
proof library. Trace the final theorems back to the remaining open inputs.
The allowed lists are upper bounds, so closing an input needs no audit edit.
-/

open Lean ClassicalSchur ClassicalSchur.ObstructionClosure546

run_cmd do
  let standard := #[``propext, ``Quot.sound, ``Classical.choice]
  let inputs := #[
    ``BlueprintS6.noFive, ``BlueprintS6.ramseyFour60,
    ``BlueprintS6.no_exactlyFive, ``BlueprintS6.no_sixTo272]
  for n in #[``unique_row, ``unique_first546_row, ``proper_first546,
      ``MinedBatch1.range_only_counterexample, ``MinedBatch1.unconditional_absorption_false,
      ``MinedBounds.not_triangleRamsey_of_schurColoring,
      ``MinedBounds.no_triangleRamsey_six_546, ``MinedBounds.no_triangleRamsey_six_539,
      ``MinedBounds.published_growth_consequences, ``MinedBounds.deadline161,
      ``ActiveSlots537.active_step_disjoint, ``ActiveSlots537.blockerCount_eq_active,
      ``ActiveSlots537.stepFin_iterate_89, ``ActiveSlots537.stepFin_fixed,
      ``ActiveSlots537.stepFin_injective, ``ActiveSlots537.cycle_sizes,
      ``ActiveSlots537.cycle_partition, ``MinedSubcell.subcell_mono,
      ``Rule90.MinedFinite.three_proper, ``Rule90.MinedFinite.three_available_eight_exact,
      ``Rule90.MinedFinite.three_blocked_sixteen, ``Rule90.MinedFinite.near_distance_lower,
      ``Rule90.MinedFinite.near_distance_exact,
      ``Rule90.MinedDistance.first_both_changed, ``Rule90.MinedDistance.second_both_changed,
      ``MinedProgressions.schurColoring_triangleFree, ``MinedProgressions.color_class_meets_noCover,
      ``MinedProgressions.no_cover_of_sum_preserving, ``MinedProgressions.positive_sum_solution_no_cover,
      ``MinedProgressions.residue_indicator_add, ``MinedProgressions.residue_indicator_independent,
      ``MinedProgressions.solution_three_six_determined,
      ``LocalCounting.unique_in_ball, ``LocalCounting.nearest,
      ``LocalCounting.ball_surjective, ``LocalCounting.restricted_ball_count,
      ``LocalCountingProduct.generatingPolynomial_product,
      ``LocalCountingProduct.coeff_generatingPolynomial,
      ``disjoint_blocker_hamming_bound, ``disjoint_blocker_excludes,
      ``LocalCounting.independent_components, ``LocalCounting.polynomial_branches,
      ``LocalCounting.hamming_union, ``LocalCounting.polynomial_of_split,
      ``LocalCounting.colourings_disjoint_components,
      ``Rule90.intersection_eq, ``Rule90.restrict_to_intersection,
      ``Rule90.card_D, ``Rule90.unordered_sum_count, ``Rule90.near_violations, ``Rule90.deletion_card,
      ``Rule90.deletion_colourable, ``Rule90.requiredSites_of_noFive,
      ``Rule90.distance_ge, ``Rule90.renamed_distance_ge, ``Rule90.retained_distance_ge,
      ``Rule90.Joint.card_E, ``Rule90.Joint.extension, ``Rule90.Joint.colourable,
      ``Rule90.Joint.no_extension, ``Rule90.signed_five, ``Rule90.signedRow_pins_le,
      ``Rule90.deletionPairs_card, ``Rule90.deletionPairs_sites,
      ``Rule90.pair_deletion_colourable, ``Rule90.deletionPairs_of_noFive,
      ``Rule90.second_erase, ``Rule90.second_violations, ``Rule90.secondTree_checked,
      ``Rule90.second_distance_ge, ``Rule90.second_renamed_distance_ge,
      ``Rule90.interval_dilation, ``Rule90.supportMap_threshold,
      ``Rule90.signedRow_card, ``Rule90.signedRow_subset, ``Rule90.signedRow_pair_le,
      ``no_proper_long_word_of_row_exclusions, ``no_atMostThree, ``no_outside18,
      ``no_outside18_of_noFive, ``remaining_rows_of_noFive,
      ``BlueprintS6.five_le_mixedLabels_of_listed,
      ``BlueprintS6.no_proper546_of_seven_rows, ``schurNumber_six_of_seven_rows,
      ``SevenIsolatedColumns.graph_of_classification_designated,
      ``SevenIsolatedColumns.translatedMarks_card,
      ``SevenIsolatedColumns.periodic_bound,
      ``SevenIsolatedColumns.marks_card_le_315_designated,
      ``SevenIsolatedColumns.translatedMarks0_card_all,
      ``SevenIsolatedColumns.translatedMarks1_card_all,
      ``Reflection546.SevenLastEndpoints.of_sparse, ``Reflection546.SevenLastEndpoints.of_row,
      ``Reflection546.SevenLastEndpoints.Profile.centre_cases,
      ``Reflection546.SevenLastEndpoints.Profile.forced_labels,
      ``Reflection546.SevenLastEndpoints.Profile.terminal_sites,
      ``Reflection546.Centre.at364, ``Reflection546.Centre.normalized_four,
      ``Reflection546.Centre.census_counts, ``Reflection546.Centre.neither_cases,
      ``Reflection546.force_double, ``Reflection546.OtherSignatureEndpoints.of_row,
      ``Reflection546.OtherSignatureEndpoints.Profile.exclusions,
      ``Reflection546.OtherSignatureEndpoints.Profile.fresh78,
      ``FreeSetCapacity.cap_pivot, ``FreeSetCapacity.cap_pivot_div, ``FreeSetCapacity.cap_marks,
      ``FreeSetCapacity.Setup.leaf_false,
      ``BlueprintS6.no_sevenPair_of_noFive, ``BlueprintS6.no_proper546_of_rows_noFive,
      ``schurNumber_six_of_rows_noFive,
      ``Reflection546.SevenLastEndpoints.excluded,
      ``BlueprintS6.no_sevenLast_of_noFive, ``BlueprintS6.no_sevenLast,
      ``BlueprintS6.no_row_of_at364, ``BlueprintS6.rows_of_five, ``schurNumber_six_of_five_rows,
      ``Initial13Exclusion.no_initial13_of_noFive,
      ``Signature905Exclusion.no_signature905_of_noFive,
      ``OtherSignaturesExclusion.no_otherSignatures_of_noFive,
      ``BlueprintS6.no_initial13_of_noFive, ``BlueprintS6.no_initial13,
      ``BlueprintS6.no_signature905_of_noFive, ``BlueprintS6.no_signature905,
      ``BlueprintS6.no_otherSignatures_of_noFive, ``BlueprintS6.no_otherSignatures,
      ``BlueprintS6.five_le_mixedLabels_of_noFive,
      ``BlueprintS6.rows_of_two, ``BlueprintS6.no_proper546_of_two_rows,
      ``schurNumber_six_of_two_rows,
      ``BlueprintS6.no_sevenPair_of_bounds, ``BlueprintS6.no_sevenPair,
      ``SparseTerminal.seventeen_le_splits_of_six_dvd, ``SparseTerminal.seventeen_le_splits,
      ``SparseTerminal.two_terminal_sites_of_le_sixteen,
      ``TerminalSaturation546.terminal_representative,
      ``TerminalSaturation546.centre364_anchor,
      ``TerminalSaturation546.ordered_representative,
      ``TerminalSaturation546.terminal_capacity,
      ``TerminalSaturation546.exists_saturated_ge_22,
      ``TerminalSaturation546.exists_ordered_saturated_ge_22,
      ``TerminalSaturation546.no_proper_of_saturated_exclusion,
      ``TerminalSaturation546.interval_capacity,
      ``TerminalSaturation546.concrete_interval_capacity,
      ``TerminalSaturation546.counts_sum,
      ``TerminalSaturation546.binCount_refine,
      ``CommonDifferences.colour_ne_of_difference,
      ``CommonDifferences.colour_eq_terminal,
      ``CommonDifferences.no_add,
      ``CommonDifferences.progression_excludes_steps,
      ``CommonDifferences.nonterminal_progressions_card_le,
      ``CommonDifferences.six_colour_progressions_card_le_three,
      ``TerminalClosure546.lower,
      ``TerminalClosure546.terminal_min,
      ``TerminalClosure546.preserving,
      ``TerminalClosure546.normalized,
      ``TerminalClosure546.no_proper_of_exclusion,
      ``TerminalClosure546.schurNumber_six_of_exclusion,
      ``TerminalGrowth546.seven_free,
      ``TerminalGrowth546.six_others,
      ``TerminalTwo546.two,
      ``TerminalTwo546.grow24,
      ``TerminalTwo546.grow_small,
      ``TerminalTwo546.escape,
      ``TerminalTwo546.no_large,
      ``TerminalTwo546.rigid_all,
      ``TerminalTwo546.schurNumber_six_of_two,
      ``TerminalNoSmall546.noMaximal25,
      ``TerminalNoSmall546.no_maximal_card_25,
      ``TerminalNoSmall546.small,
      ``TerminalNoSmall546.schurNumber_six_of_large,
      ``TerminalCenter546.terminal_card_le_splits_of_center,
      ``TerminalCenter546.large_of_center_cases,
      ``TerminalFoldProjection546.high_terminal_triple,
      ``TerminalFoldProjection546.high_terminal_triple_on_multiples,
      ``TerminalFoldProjection546.nonterminal_thirds_split_of_late,
      ``TerminalParity546.cover,
      ``TerminalParity546.saturated_card,
      ``TerminalParity546.saturated_parity_of_card_le_35,
      ``TerminalParity546.saturated_parity_of_card_le_26,
      ``TerminalMultiples546.terminal_in_scaled_prefix,
      ``TerminalMultiples546.terminal_even_le_322,
      ``TerminalFourPalette546.no_four_65,
      ``TerminalFourPalette546.scaled_pair_occurs,
      ``TerminalFourPalette546.all_other_colours_of_absent,
      ``TerminalOneHigh546.excluded,
      ``TerminalOneHigh546.word_exclusion,
      ``Terminal544Classification.maximal_independent_odd,
      ``Terminal544Classification.excluded_of_card_ge_138,
      ``TerminalHighLow546.coverage_bound,
      ``TerminalHighLow546.terminal_bound,
      ``TerminalHighLow546.no_nineteen_high_of_card_26,
      ``TerminalHighLow546.eighteen_high_low_le_135,
      ``TerminalGeometric546.doublePairs_card_deficit,
      ``TerminalGeometric546.singlePairs_card_deficit,
      ``TerminalGeometric546.mem_doublePairs,
      ``TerminalGeometric546.mem_singlePairs,
      ``TerminalLowPairDeficit546.badPairs_card,
      ``TerminalLowPairDeficit546.usefulLowSums_card,
      ``TerminalLowPairDeficit546.useful_low_sum_mem,
      ``TerminalGeometricCoverage546.covering_refined,
      ``TerminalGeometricCoverage546.coverage_bound,
      ``TerminalGeometricSaturated546.set_bound,
      ``TerminalGeometricSaturated546.word_maximal,
      ``TerminalGeometricSaturated546.word_bound,
      ``TerminalGeometricProfiles546.site_bound,
      ``TerminalGeometricProfiles546.set_card_partition,
      ``TerminalGeometricProfiles546.exclude_132_268,
      ``TerminalGeometricProfiles546.exclude_133_269,
      ``TerminalLowPairDeficit546.single_small_deficit,
      ``TerminalLowPairDeficit546.eligible_large_card,
      ``TerminalLowPairDeficit546.summed_small_deficit,
      ``TerminalGeometricLowProfiles546.pair_budget,
      ``TerminalGeometricLowProfiles546.low_site_deficit,
      ``TerminalGeometricLowProfiles546.exclude_small_25,
      ``TerminalGeometricLowProfiles546.one_three_deficit,
      ``TerminalGeometricLowProfiles546.exclude_one_three_26,
      ``TerminalJointGeometric546.fibers_disjoint,
      ``TerminalJointGeometric546.joint_fiber_deficit,
      ``TerminalJointGeometric546.coverage_joint,
      ``TerminalLowPairDeficit546.cross_pair_joint,
      ``TerminalJointGeometric546.joint_profile_exclusion,
      ``TerminalJointGeometric546.set_profile_exclusion,
      ``TerminalJointGeometric546.excludedProfile_arithmetic,
      ``TerminalJointGeometric546.exclude_fourteen_profiles,
      ``TerminalOverlapEdgeCover.edge_cover_bound,
      ``TerminalOverlapEdgeCover.site_edge_count,
      ``TerminalOverlapEdgeCover.summed_edge_count,
      ``TerminalOverlapEdgeCover.cross_pairs_count,
      ``TerminalOverlapEdgeCover.overlap_arithmetic,
      ``TerminalOverlapEdgeCover.overlap_from_deficit,
      ``TerminalActualDeficitCoverage546.actual_pair_capacity,
      ``TerminalActualDeficitCoverage546.coverage_actual_deficit,
      ``TerminalActualDeficitCoverage546.coverage_overlap_bound,
      ``TerminalActualDeficitCoverage546.set_overlap_bound,
      ``TerminalBoundaryOverlap546.site_strong_count,
      ``TerminalBoundaryOverlap546.summed_strong_count,
      ``TerminalBoundaryOverlap546.strong_card,
      ``TerminalBoundaryOverlap546.boundary_arithmetic,
      ``TerminalBoundaryOverlap546.boundary_from_deficit,
      ``TerminalBoundaryOverlap546.coverage_boundary_bound,
      ``TerminalBoundaryOverlap546.set_boundary_bound,
      ``TerminalOverlapProfileCensus546.excluded_for_maximal,
      ``TerminalOverlapProfileCensus546.not_rejected_for_maximal,
      ``TerminalOverlapProfileCensus546.baseline25_count,
      ``TerminalOverlapProfileCensus546.rejected25_count,
      ``TerminalOverlapProfileCensus546.baseline26_count,
      ``TerminalOverlapProfileCensus546.rejected26_count,
      ``TerminalLowEleven546.numeric_exclusion,
      ``TerminalLowEleven546.low_le_eleven,
      ``TerminalIntervalCollision546.IntervalMaximal.maximal_cover,
      ``TerminalIntervalCollision546.IntervalMaximal.maximal_cover_strip,
      ``TerminalNearcriticalH8546.P9Accounting.maximal_profile,
      ``TerminalCoverageRefined546.high_low_capacity,
      ``TerminalCoverageRefined546.high_card_quadratic,
      ``TerminalCoverageRefined546.high_card_table,
      ``TerminalCoverageRefined546.highs_card_le_13_of_card_eq_25,
      ``TerminalCoverageRefined546.highs_card_le_16_of_card_eq_26,
      ``Upper26Conclusion.high_at_most_fourteen,
      ``Upper26Conclusion.low_at_least_eleven,
      ``TerminalK26Coverage.profiles_cover,
      ``TerminalK26Coverage.maximal26_cases,
      ``TerminalK26Coverage.saturated_terminal_maximal,
      ``TerminalK26Coverage.saturated26_cases,
      ``Terminal710.noCovered710, ``Terminal710.noMaximal710, ``Terminal710.noSaturated710,
      ``TerminalK26Q14.noCovered106, ``TerminalK26Q14.noMaximal106,
      ``TerminalK26Q14.noSaturated106,
      ``TerminalK26OtherQ1.noCoveredQ1, ``TerminalK26OtherQ2.noCoveredQ2,
      ``TerminalK26OtherQ3.noCoveredQ3, ``TerminalK26OtherQ4.noCoveredQ4,
      ``TerminalK26OtherQ5.noCoveredQ5, ``TerminalK26OtherQ6.noCoveredQ6,
      ``TerminalK26OtherQ7.noCoveredQ7, ``TerminalK26OtherQ13.noCoveredQ13,
      ``TerminalHighLowQuadratic546.terminal_quadratic,
      ``TerminalHighCap546.high_card_le_181,
      ``TerminalDenseCap546.cap_of_structure,
      ``TerminalDenseCap546.cap_of_structure_even,
      ``TerminalDenseCap546.colour_in_scaled_prefix,
      ``TerminalDenseCap546.colour_card_le_219,
      ``TerminalDenseCap546.terminal_card_le_219,
      ``SparsePins29.no_coloring_537,
      ``SparsePins29.no_coloring_aligned,
      ``dfstTheorem11,
      ``DFSTPort.dense_structure_546,
      ``DFSTPort.terminal_card_le_219,
      ``DFSTPort.colour_card_le_219,
      ``DFSTPort.colour_card_le_218_of_ne_terminal,
      ``DFSTPort.colour_size_max_bound,
      ``BlueprintS6.exists_schurColoring545, ``schurNumber_six_lower,
      ``schurNumber_le_iff_noProper_succ, ``noFive_iff_schurNumber_le,
      ``schurNumber_six_of_bounds,
      ``BlueprintS6.no_proper546_of_rows, ``schurNumber_six_of_rows,
      ``BlueprintS6.no_proper546_of_obligations, ``schurNumber_six_of_obligations,
      ``SchurSixClaims.ObstructionClosure546.unique_row,
      ``SchurSixClaims.BlueprintS6.exists_schurColoring545,
      ``SchurSixClaims.BlueprintS6.five_le_mixedLabels_of_noFive,
      ``SchurSixClaims.schurNumber_six_lower,
      ``SchurSixClaims.noFive_iff_schurNumber_le,
      ``SchurSixClaims.schurNumber_six_of_seven_rows,
      ``SchurSixClaims.schurNumber_six_of_rows_noFive,
      ``SchurSixClaims.schurNumber_six_of_five_rows,
      ``SchurSixClaims.schurNumber_six_of_two_rows,
      ``SchurSixClaims.schurNumber_six_of_bounds,
      ``SchurSixClaims.schurNumber_six_of_rows,
      ``SchurSixClaims.schurNumber_six_of_obligations] do
    let axioms ← collectAxioms n
    unless axioms.all standard.contains do
      throwError "{n} has unexpected axioms {axioms}"
    logInfo m!"{n} uses {axioms}"
  let env ← getEnv
  -- Check the files on disk on every run, even when Lake reused every olean.
  -- A proof can live outside its module's namespace, or have a private name.
  let consumers := #[``BlueprintS6.remainingRows, ``BlueprintS6.no_proper546,
    ``schurNumber_six, ``SchurSixClaims.schurNumber_six]
  let inventory ← IO.Process.output { cmd := "git", args := #[
    "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"] }
  unless inventory.exitCode == 0 do
    throwError "Cannot list project sources with Git: {inventory.stderr}"
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut modules : NameSet := {}
  let mut openNames : Array Name := #[]
  let mut privateWitness := false
  for path in inventory.stdout.splitOn "\x00" do
    if path.isEmpty then continue
    let file := System.FilePath.mk path
    let parts := (file.withExtension "").components
    if parts == ["Challenge"] || parts == ["comparator", "six", "SchurSixChallenge"] ||
        parts == ["comparator", "six", "Audit"] then continue
    let parts := if parts.take 2 == ["comparator", "six"] then parts.drop 2 else parts
    let mod := parts.foldl Name.str .anonymous
    if modules.contains mod then
      throwError "Multiple project sources for module {mod} ({file})"
    let some idx := env.getModuleIdx? mod
      | throwError "Missing proof module {mod} ({file}). Import it in SchurProofLibrary."
    modules := modules.insert mod
    -- Equation lemmas may be generated by several modules. Check the body
    -- in each module before looking up its dependencies by name.
    for info in env.header.moduleData[idx.toNat]!.constants do
      let n := info.name
      if let .axiomInfo _ := info then throwError "Project axiom {n} in {mod}"
      checked := checked + 1
      if info.isTheorem then theorems := theorems + 1
      if mod == `SchurSix538 && privateToUserName? n == some `SchurWitness538.check_word538 then
        privateWitness := true
      let mut isOpen := false
      for dep in info.getUsedConstantsAsSet do
        if dep == ``sorryAx && !inputs.contains n then
          throwError "Unexpected placeholder in {n} in {mod}"
        let axioms ← collectAxioms dep
        unless axioms.all (fun a => standard.contains a || a == ``sorryAx) do
          throwError "{n} in {mod} uses {dep} with unexpected axioms {axioms}"
        if axioms.contains ``sorryAx then isOpen := true
      if isOpen then
        unless inputs.contains n || consumers.contains n do
          throwError "{n} in {mod} depends on an open proof"
        openNames := openNames.push n
  unless privateWitness do
    throwError "Audit did not see the private 538 witness proof. Run from lean/ with private imports."
  logInfo m!"Audited {checked} declaration entries ({theorems} theorems) in {modules.size} project modules"
  logInfo m!"Declarations depending on open proofs ({openNames.size}) {openNames}"
  for root in #[``schurNumber_six, ``SchurSixClaims.schurNumber_six, ``BlueprintS6.no_proper546] do
    let mut seen : NameSet := {}
    let mut pending := #[root]
    let mut holes : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let axioms ← collectAxioms n
      unless axioms.all (fun a => standard.contains a || a == ``sorryAx) do
        throwError "{n} has unexpected axioms {axioms}"
      unless axioms.contains ``sorryAx do continue
      let some info := env.find? n | throwError "Missing declaration {n}"
      for dep in info.getUsedConstantsAsSet do
        if dep == ``sorryAx then
          unless inputs.contains n do
            throwError "Unexpected placeholder in {n}"
          holes := holes.push n
        else
          pending := pending.push dep
    logInfo m!"Open inputs reachable from {root} ({holes.size}) {holes}"
