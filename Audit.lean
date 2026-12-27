import DesignThresholds
import Lean.Util.CollectAxioms

/-!
Run from the repository root AFTER building, with 'lake env lean Audit.lean'.
This is a check on imported declarations, not an assessment of what a theorem states.
-/

open Lean

run_cmd do
  let env ← getEnv
  let nsRoot := `DesignThresholds
  -- Fail if a proof file was left out of the default import tree.
  for file in ← System.FilePath.walkDir "DesignThresholds" do
    if file.extension == some "lean" then
      let modName := (String.intercalate "." (file.withExtension "").components).toName
      if (env.getModuleIdx? modName).isNone then
        throwError "File not reachable from DesignThresholds.lean: {file}"
  -- Visit shared dependencies only once, using the same traversal as #print axioms.
  let mut names := #[]
  let mut modules := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if nsRoot.isPrefixOf mod.module then
      names := names ++ data.constNames
      modules := modules + 1
  if names.isEmpty then
    throwError "No declarations were found in project modules"
  let collectAll : Lean.CollectAxioms.M Unit := do
    for decl in names do
      Lean.CollectAxioms.collect decl
  let (_, result) := (collectAll.run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in result.axioms do
    if !allowed.contains ax then
      throwError "Unexpected axiom in the project dependency closure: {ax}"
  logInfo m!"Checked {modules} modules. Axioms used: {result.axioms}."

#print axioms DesignThresholds.deficient_obstruction
#print axioms DesignThresholds.Bernoulli.prob_avoid
#print axioms DesignThresholds.Shared.extract
#print axioms DesignThresholds.Shared.lost_support
#check DesignThresholds.MainTarget
#check DesignThresholds.Process.HittingTarget

#print axioms DesignThresholds.Shared.Restriction.Run.invariant
#print axioms DesignThresholds.Shared.Restriction.Run.terminal
#print axioms DesignThresholds.Shared.Restriction.Run.activates
#print axioms DesignThresholds.Shared.Restriction.delete_singleton
#print axioms DesignThresholds.prob_two_isolated
#print axioms DesignThresholds.card_ordinary_star

#print axioms DesignThresholds.Shared.exists_location_class
#print axioms DesignThresholds.Shared.exists_common_residual
#print axioms DesignThresholds.Shared.Pruning.prune
#print axioms DesignThresholds.Shared.Pruning.request
#print axioms DesignThresholds.Shared.Pruning.common_witness
#print axioms DesignThresholds.Shared.Pruning.missing_support

#print axioms DesignThresholds.Shared.Restriction.Run.weighted_common_residual
#print axioms DesignThresholds.solvable_prob_le_secondMoment
#print axioms DesignThresholds.lowerTail_estimate
#print axioms DesignThresholds.exists_admissible_ge

#print axioms DesignThresholds.card_partite_codegree
#print axioms DesignThresholds.ordinary_lower_tail
#print axioms DesignThresholds.partite_lower_tail

#print axioms DesignThresholds.Shared.Restriction.variance_hitWeight
#print axioms DesignThresholds.Shared.Restriction.small_failure

#print axioms DesignThresholds.Bernoulli.prob_mono_param
#print axioms DesignThresholds.Bernoulli.prob_at_most_one
#print axioms DesignThresholds.Shared.Restriction.large_failure
#print axioms DesignThresholds.Cascade.excludes_empty
#print axioms DesignThresholds.Cascade.attempt_bound

#print axioms DesignThresholds.Robust.ordinary_complete
#print axioms DesignThresholds.Robust.partite_complete
#print axioms DesignThresholds.Shared.Restriction.Run.deletion_fallback

#print axioms DesignThresholds.ordinarySharp_of_robust
#print axioms DesignThresholds.partiteSharp_of_robust
#print axioms DesignThresholds.mainTarget_of_robust

#print axioms DesignThresholds.Damage.finite_damage
#print axioms DesignThresholds.Shared.Restriction.Grouping.policy_mass
#print axioms DesignThresholds.Shared.Restriction.Grouping.policy_optional_other

#print axioms DesignThresholds.Robust.ordinaryDivisible_sub_degree
#print axioms DesignThresholds.Robust.balanced_sub_degree
#print axioms DesignThresholds.Shared.Restriction.Grouping.restriction_failure

#print axioms DesignThresholds.Shared.Greedy.drift_bounds
#print axioms DesignThresholds.Shared.Greedy.second_moment
#print axioms DesignThresholds.Shared.Restriction.Run.fresh_restriction
#print axioms DesignThresholds.Bernoulli.Trial.failure_tail
#print axioms DesignThresholds.Damage.root_witness_count

#print axioms DesignThresholds.Shared.Greedy.conditional_mean
#print axioms DesignThresholds.Shared.Greedy.tracking_prefix

#print axioms DesignThresholds.Process.good_iff_common_first
#print axioms DesignThresholds.Process.eventually_full_degree
#print axioms DesignThresholds.Shared.Restriction.Input.mass_tail
#print axioms DesignThresholds.Shared.Restriction.Input.mass_confidence

#print axioms DesignThresholds.Shared.exists_initial_family
#print axioms DesignThresholds.Shared.Restriction.Input.uniform_selection

#print axioms DesignThresholds.Shared.Restriction.Input.Selection.entropy_lower
#print axioms DesignThresholds.Shared.Restriction.Input.Selection.nonoptional_cost
#print axioms DesignThresholds.Shared.Restriction.Input.Selection.missing_support

#print axioms DesignThresholds.Shared.Greedy.sum_historyWeight
#print axioms DesignThresholds.Shared.Greedy.matching_count
#print axioms DesignThresholds.Shared.Restriction.Input.failure_on_host

#print axioms DesignThresholds.Shared.Entropy.log_card_le_reveal
#print axioms DesignThresholds.Shared.Entropy.matching_reveal
#print axioms DesignThresholds.Shared.Entropy.fixed_cover_reveal
#print axioms DesignThresholds.Shared.Entropy.availability_blockers
#print axioms DesignThresholds.Shared.Entropy.exceptional_count
#print axioms DesignThresholds.Shared.Entropy.priority_count
#print axioms DesignThresholds.Shared.Entropy.priority_reveal
#print axioms DesignThresholds.Shared.Entropy.total_assignments_le
#print axioms DesignThresholds.Shared.Entropy.fiber_sum_eq
#print axioms DesignThresholds.Shared.Entropy.priority_jensen_bound
#print axioms DesignThresholds.Shared.Entropy.fixed_cover_grid
#print axioms DesignThresholds.Shared.Entropy.grid_log_cap
#print axioms DesignThresholds.Shared.Entropy.choose_grid
#print axioms DesignThresholds.Shared.Greedy.initial_entropy_of_branching
#print axioms DesignThresholds.Shared.Entropy.fixed_cover_entropy
#print axioms DesignThresholds.Shared.Greedy.predicted_step
#print axioms DesignThresholds.Shared.Greedy.degree_after_history
#print axioms DesignThresholds.Shared.Greedy.trajectory_error
#print axioms DesignThresholds.Shared.Greedy.history_tail
#print axioms DesignThresholds.Shared.Greedy.mean_at_error
#print axioms DesignThresholds.Shared.Greedy.simultaneous_loss_tail
#print axioms DesignThresholds.Shared.Greedy.live_slots_card
#print axioms DesignThresholds.Shared.Greedy.remaining_card_lower
#print axioms DesignThresholds.Shared.Greedy.tracking_until
#print axioms DesignThresholds.Shared.Greedy.choose_tracking_accuracy
#print axioms DesignThresholds.Shared.Greedy.good_loss_mass
#print axioms DesignThresholds.Shared.Greedy.running_mean_le
#print axioms DesignThresholds.Shared.Greedy.running_drift
#print axioms DesignThresholds.Shared.Greedy.goodLoss_centered
#print axioms DesignThresholds.Shared.Greedy.trajectory_on_good
#print axioms DesignThresholds.Shared.Greedy.branch_of_tracking
#print axioms DesignThresholds.Shared.initial_entropy_from_paths
#print axioms DesignThresholds.Shared.Greedy.uniform_branching
#print axioms DesignThresholds.Shared.Restriction.Input.selection_of_mass_on
#print axioms DesignThresholds.Shared.uniform_starting_family
#print axioms DesignThresholds.Shared.Restriction.Input.initial_family_to_residual
#print axioms DesignThresholds.Shared.ResidualFamily.of_selection
#print axioms DesignThresholds.Shared.Restriction.Input.rates_of_simple_host
#print axioms DesignThresholds.Shared.Pruning.uniform_service
#print axioms DesignThresholds.Shared.shared_residual
#print axioms DesignThresholds.Shared.serving
#print axioms DesignThresholds.Bernoulli.bounded_differences_tail
#print axioms DesignThresholds.Pattern.simultaneous
#print axioms DesignThresholds.Pattern.unrooted_load
#print axioms DesignThresholds.Pattern.rooted_load
#print axioms DesignThresholds.Pattern.outside_count
#print axioms DesignThresholds.Switch.exists_separated_labels
#print axioms DesignThresholds.Pattern.unrooted_two_tests
#print axioms DesignThresholds.Pattern.rooted_estimate
#print axioms DesignThresholds.Pattern.placement_count
#print axioms DesignThresholds.ReservePattern.card_required
#print axioms DesignThresholds.ReservePattern.card_free
#print axioms DesignThresholds.ReservePattern.required_uses_free
#print axioms DesignThresholds.Pattern.unrooted_simultaneous
#print axioms DesignThresholds.Shared.realize_roles
#print axioms DesignThresholds.Switch.exists_pattern
#print axioms DesignThresholds.Switch.Pattern.role_old_le
#print axioms DesignThresholds.Pattern.unrooted_reserve
#print axioms DesignThresholds.Pattern.uniform_rooted_count
#print axioms DesignThresholds.Pattern.simultaneous_rooted_bound
#print axioms DesignThresholds.ReservePattern.rooted_ordinary
#print axioms DesignThresholds.ReservePattern.rooted_partite
#print axioms DesignThresholds.ReservePattern.testsShape_card
#print axioms DesignThresholds.ReservePattern.unrooted_ordinary_partite
#print axioms DesignThresholds.ReservePattern.rooted_reserves_eventually
#print axioms DesignThresholds.ReservePattern.uniform_pattern_counts
#print axioms DesignThresholds.Pattern.ridge_hole_upper
#print axioms DesignThresholds.Damage.finite_damage_on_reserve
#print axioms DesignThresholds.ReservePattern.history_tests_on_reserve
#print axioms DesignThresholds.VariableBernoulli.expected_count
#print axioms DesignThresholds.Cascade.minimal_hole
#print axioms DesignThresholds.Cascade.deleted_extension_bound
#print axioms DesignThresholds.Damage.named_coordinates
#print axioms DesignThresholds.Damage.finite_damage_named
#print axioms DesignThresholds.ReserveThinning.ordered_card
#print axioms DesignThresholds.ReserveThinning.expected_of_undamaged
#print axioms DesignThresholds.ReserveThinning.ordinary_weights
#print axioms DesignThresholds.ReserveThinning.partite_weights
#print axioms DesignThresholds.ReserveThinning.partite_projection
#print axioms DesignThresholds.VariableBernoulli.bounded_differences_tail
#print axioms DesignThresholds.VariableBernoulli.exists_simultaneous
#print axioms DesignThresholds.ReserveThinning.central_oscillation
#print axioms DesignThresholds.ReserveThinning.total_load
#print axioms DesignThresholds.ReserveThinning.ordinary_load_bounds
#print axioms DesignThresholds.ReserveThinning.partite_load_bounds
#print axioms DesignThresholds.ReserveThinning.expected_projection
#print axioms DesignThresholds.Damage.frequent_root_type
#print axioms DesignThresholds.Damage.sum_ridge_types
#print axioms DesignThresholds.Damage.choose_damage_tolerance
#print axioms DesignThresholds.Damage.small_local_losses
#print axioms DesignThresholds.Damage.few_damaged_ridges
#print axioms DesignThresholds.ReservePattern.named_count_le_ordered
#print axioms DesignThresholds.ReservePattern.expected_named_ordinary
#print axioms DesignThresholds.ReservePattern.expected_named_partite
#print axioms DesignThresholds.Damage.many_recorded_losses
#print axioms DesignThresholds.Damage.damage_history
#print axioms DesignThresholds.Damage.partition_damage_history
#print axioms DesignThresholds.Damage.all_type_damage_charge
#print axioms DesignThresholds.ReservePattern.ordered_root_count
#print axioms DesignThresholds.ReservePattern.fixed_type_damage
#print axioms DesignThresholds.ReserveThinning.simultaneous_statistics
#print axioms DesignThresholds.ReserveThinning.ordinary_balanced_reserve
#print axioms DesignThresholds.ReserveThinning.partite_balanced_reserve
#print axioms DesignThresholds.ReserveThinning.extensions_after_prohibitions
#print axioms DesignThresholds.Template.occurrences_through
#print axioms DesignThresholds.Template.lower_record_cost
#print axioms DesignThresholds.Template.retirement_cost
#print axioms DesignThresholds.Template.prefix_issuance
#print axioms DesignThresholds.Cascade.initial_survives
#print axioms DesignThresholds.Cascade.initial_hole_load
#print axioms DesignThresholds.Cascade.LowerRecordRun.load_bound
#print axioms DesignThresholds.ReservePattern.partite_damage_charge
#print axioms DesignThresholds.ReservePattern.ordinary_named_reserve
#print axioms DesignThresholds.ReservePattern.partite_named_reserve
#print axioms DesignThresholds.ReservePattern.uniform_ordinary_damage
#print axioms DesignThresholds.ReservePattern.uniform_partite_damage
#print axioms DesignThresholds.Overload.surviving_placements
#print axioms DesignThresholds.Overload.overloaded_sets
#print axioms DesignThresholds.Replacement.live_dependencies
#print axioms DesignThresholds.Replacement.replacement_loads
#print axioms DesignThresholds.Replacement.half_budget
#print axioms DesignThresholds.Replacement.saturated_extensions_scaled
#print axioms DesignThresholds.Template.decomposition_survives
#print axioms DesignThresholds.Template.transport_after_batch
#print axioms DesignThresholds.Template.PieceStates.occurrence_load
#print axioms DesignThresholds.Template.lower_from_face_support
#print axioms DesignThresholds.Template.Signed.divisible_next
#print axioms DesignThresholds.Template.Signed.all_projections_next
#print axioms DesignThresholds.Template.Signed.divisible_piece
#print axioms DesignThresholds.PartiteLift.lift_inclusion
#print axioms DesignThresholds.PartiteLift.lift_old_support
#print axioms DesignThresholds.Replacement.greedy_placement
#print axioms DesignThresholds.Replacement.place_bounded
#print axioms DesignThresholds.Replacement.loads_before_placement
#print axioms DesignThresholds.Replacement.replace_of_placement
#print axioms DesignThresholds.Replacement.choose_placement_constants
#print axioms DesignThresholds.Template.Signed.square_filling
#print axioms DesignThresholds.Template.Signed.wilson_of_square
#print axioms DesignThresholds.Template.Signed.bounded_old_filling_of_wilson
#print axioms DesignThresholds.PartiteLift.rooted_boundary_filling
#print axioms DesignThresholds.Bulk.exists_repair
#print axioms DesignThresholds.Bulk.repair_near_sides
#print axioms DesignThresholds.Template.Signed.bounded_old_filling
#print axioms DesignThresholds.Template.Signed.complete_integer_filling
#print axioms DesignThresholds.Template.Signed.wilson_proved
#print axioms DesignThresholds.Bulk.remaining_reserve
#print axioms DesignThresholds.Bulk.remaining_ordinary
#print axioms DesignThresholds.Bulk.repair_labels
#print axioms DesignThresholds.Template.Signed.record_hierarchy
#print axioms DesignThresholds.Template.Signed.next_record
#print axioms DesignThresholds.Template.Copies.negative_identity
#print axioms DesignThresholds.Template.Copies.positive_identity
#print axioms DesignThresholds.Template.Copies.copy_uses_private
#print axioms DesignThresholds.Replacement.level_source
#print axioms DesignThresholds.Replacement.absorber_source
#print axioms DesignThresholds.Bulk.reserveNibble_of_faithful
#print axioms DesignThresholds.Bulk.ordinary_packing_of_ready
#print axioms DesignThresholds.Bulk.reserveNibble
#print axioms RefinedAbsorption.Pending.theorem_2_8
#print axioms DesignThresholds.Bulk.Product.exceptional_rate
#print axioms DesignThresholds.Bulk.Product.endpoints_cylinder
#print axioms DesignThresholds.Replacement.signed_old_source_scaled
#print axioms DesignThresholds.Replacement.loads_before_ordinary_level
#print axioms DesignThresholds.Replacement.piece_sharing
#print axioms DesignThresholds.Template.abstract_ordinary_of_dense
#print axioms DesignThresholds.Template.Signed.ordinary_records

-- Check every declaration in the vendored sources, including supporting lemmas
-- outside the dependency paths of the local application theorems.
run_cmd do
  let env ← getEnv
  let source : System.FilePath := "vendor/refined-absorption"
  let mut count := 0
  let mut names := #[]
  for file in ← (source / "RefinedAbsorption").walkDir do
    if file.extension == some "lean" then
      let parts := (file.withExtension "").components.drop source.components.length
      let name := (String.intercalate "." parts).toName
      let some idx := env.getModuleIdx? name | throwError "External file missing from import tree: {file}"
      names := names ++ env.header.moduleData[idx.toNat]!.constNames
      count := count + 1
  if count == 0 then throwError "No vendored Lean sources found"
  let collect : Lean.CollectAxioms.M Unit := do
    for decl in names do Lean.CollectAxioms.collect decl
  let (_, result) := (collect.run env).run {}
  for ax in result.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom in vendored dependency closure: {ax}"
  logInfo m!"Checked {count} vendored proof modules. Axioms used: {result.axioms}."
#print axioms DesignThresholds.Template.two_states_of_dense
#print axioms DesignThresholds.Bulk.Product.exceptional_balls
#print axioms DesignThresholds.Bulk.exceptional_ball_rate
#print axioms RefinedAbsorption.Faithful2024.theorem_1_7
#print axioms RefinedAbsorption.Faithful2024.theorem_1_11
#print axioms RefinedAbsorption.Absorber17.absorberExistence
#print axioms DesignThresholds.Template.ordinary_abstract_template
#print axioms DesignThresholds.Template.ordinary_two_states
#print axioms DesignThresholds.Template.Copies.pair_at
#print axioms DesignThresholds.Template.Signed.place_lower_record
#print axioms DesignThresholds.Template.Signed.ordinary_records_uniform
#print axioms DesignThresholds.Bulk.ActionWeights.physical_events
#print axioms DesignThresholds.Bulk.ActionWeights.available_mean
#print axioms DesignThresholds.Bulk.Product.reserve_cap_tail
#print axioms DesignThresholds.Precover.divisible_link
#print axioms DesignThresholds.Precover.lift_packing
#print axioms DesignThresholds.Precover.physical_step
#print axioms DesignThresholds.Template.Signed.physical_hierarchy
#print axioms DesignThresholds.Template.Signed.uniform_physical_level
#print axioms DesignThresholds.Template.Copies.placed_divisible
#print axioms DesignThresholds.Template.Copies.occurrence_divisible
#print axioms DesignThresholds.Template.Copies.pair_divisible
#print axioms DesignThresholds.Template.Copies.named_disjoint
#print axioms DesignThresholds.Precover.lower_rank_pivot
#print axioms DesignThresholds.Bulk.Extension.uniform_strong_blocks
#print axioms DesignThresholds.Bulk.Draw.ordinary_mean
#print axioms DesignThresholds.Bulk.Draw.designated_mean
#print axioms DesignThresholds.Bulk.Draw.pivot_mean
#print axioms DesignThresholds.Template.rooted_states_of_groups
#print axioms DesignThresholds.Template.assemble_partition
#print axioms DesignThresholds.Template.Signed.refill_physical_level
#print axioms DesignThresholds.Precover.terminal_pivot
#print axioms DesignThresholds.Bulk.Fractional.adjustment_row
#print axioms DesignThresholds.Bulk.Fractional.adjustment_bound
#print axioms DesignThresholds.Template.Copies.unit_partitions
#print axioms DesignThresholds.Template.Copies.mapped_occurrence
#print axioms DesignThresholds.Template.Copies.Named.bundle_divisible
#print axioms DesignThresholds.Template.Copies.Named.family_divisible
#print axioms DesignThresholds.Bulk.Fractional.ordinary_weights
#print axioms DesignThresholds.Template.Copies.UnitCopies.groups
#print axioms DesignThresholds.Bulk.Draw.ready_of_tests
#print axioms DesignThresholds.Template.TopPlacement.refill_top
#print axioms DesignThresholds.Template.Copies.named_units_of_le
#print axioms DesignThresholds.Template.TopPlacement.ordinary_top_copies
#print axioms DesignThresholds.Template.TopPlacement.CopySystem.piece_divisible
#print axioms DesignThresholds.Template.Copies.bounded_states_of_units
#print axioms DesignThresholds.Template.TopPlacement.sparse_ordinary_copy_stage
#print axioms DesignThresholds.Template.TopPlacement.CopySystem.candidate
#print axioms DesignThresholds.Bulk.Draw.physical_pair_mean
#print axioms DesignThresholds.Template.ordinary_rooted_absorber
#print axioms DesignThresholds.Template.ordinary_compact_rooted
#print axioms DesignThresholds.Template.CompactRooted.realized
#print axioms DesignThresholds.Bulk.Draw.bad_face_balls
#print axioms DesignThresholds.Bulk.Draw.readiness_failure
#print axioms DesignThresholds.Template.TopPlacement.ordinary_from_placed
#print axioms DesignThresholds.Template.ordinary_clean_template
#print axioms DesignThresholds.Template.TopPlacement.Installed.transport
#print axioms DesignThresholds.Template.TopPlacement.refill_absorbers
#print axioms DesignThresholds.Template.TopPlacement.affectedLower_cost
#print axioms DesignThresholds.Template.TopPlacement.affectedTop_cost
#print axioms DesignThresholds.Bulk.repair_scale
#print axioms DesignThresholds.Precover.ordinary_pivot_failures
#print axioms DesignThresholds.Template.TopPlacement.repair_absorber_state
#print axioms DesignThresholds.Bulk.Draw.uniform_readiness
#print axioms DesignThresholds.Template.TopPlacement.batch_cost
#print axioms DesignThresholds.Template.TopPlacement.survives_batch
#print axioms DesignThresholds.Template.TopPlacement.eligible_after_batch
#print axioms DesignThresholds.Template.TopPlacement.prefix_generations
#print axioms DesignThresholds.Template.TopPlacement.reissue_cost
#print axioms DesignThresholds.Precover.prefix_load
#print axioms DesignThresholds.Precover.pivot_ridge
#print axioms DesignThresholds.Precover.small_history
#print axioms DesignThresholds.Bulk.Ordinary.availability_count
#print axioms DesignThresholds.Template.TopPlacement.uniform_copy_recipes
#print axioms DesignThresholds.Template.TopPlacement.repair_copy_state
#print axioms DesignThresholds.Template.Signed.uniform_refill_level
#print axioms DesignThresholds.Precover.clean_link_instance
#print axioms DesignThresholds.Precover.unclean_extensions
#print axioms DesignThresholds.Bulk.Ordinary.physical_transfer
#print axioms DesignThresholds.Bulk.Product.categorical_tail
#print axioms DesignThresholds.Bulk.Ordinary.logarithmic_rate
#print axioms DesignThresholds.Bulk.Ordinary.logarithmic_bulk
#print axioms DesignThresholds.Mask.prescribed
#print axioms DesignThresholds.Mask.reserve_events
#print axioms DesignThresholds.Template.Signed.hierarchy_service
#print axioms DesignThresholds.Precover.Restrictions.forbidden_degree
#print axioms DesignThresholds.Precover.Restrictions.restore_domain
#print axioms DesignThresholds.Bernoulli.Exposure.prefix_azuma
#print axioms DesignThresholds.Mask.rainbow_probability
#print axioms DesignThresholds.Mask.tested_tail
#print axioms DesignThresholds.Template.TopPlacement.dynamic_plan
#print axioms DesignThresholds.Mask.ordinary_rainbow_degrees
#print axioms DesignThresholds.Mask.ordinary_reserve
#print axioms DesignThresholds.Template.TopPlacement.DynamicState.repair
#print axioms DesignThresholds.Precover.physical_lower_rank
#print axioms DesignThresholds.ArmLists.trial
#print axioms DesignThresholds.Template.TopPlacement.ordinary_dynamic_service
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.prefix_bound
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.Batch.issuance
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.adaptive_issuance
#print axioms DesignThresholds.ArmLists.winner_failure
#print axioms DesignThresholds.Precover.physical_terminal
#print axioms DesignThresholds.Precover.uniform_pivot_steps
#print axioms DesignThresholds.Mask.rooted_host
#print axioms DesignThresholds.Mask.host_codegree
#print axioms DesignThresholds.Mask.switch_colors
#print axioms DesignThresholds.Precover.Run.stage
#print axioms DesignThresholds.ArmLists.Installation.prefix_bound
#print axioms DesignThresholds.VariableBernoulli.expect_physical_union
#print axioms DesignThresholds.Mask.ordinary_near_regular
#print axioms DesignThresholds.Switch.uniform_uncoloured
#print axioms DesignThresholds.VariableBernoulli.physical_degree_tail
#print axioms DesignThresholds.Precover.ordinary_precover
#print axioms DesignThresholds.Mask.ordinary_switch_supply
#print axioms DesignThresholds.Mask.role_in_host
#print axioms DesignThresholds.Switch.usable_placements
#print axioms DesignThresholds.ArmLists.Installation.full_union_law
#print axioms DesignThresholds.Mask.uniform_ridges
#print axioms DesignThresholds.Mask.many_full
#print axioms DesignThresholds.Mask.ordinary_classes
#print axioms DesignThresholds.Mask.ordinary_common_realization
#print axioms DesignThresholds.Shared.prepare_roles_power
#print axioms DesignThresholds.ArmLists.Installation.ordinary_degrees
#print axioms DesignThresholds.ArmLists.Installation.physical_comparison
#print axioms DesignThresholds.Bulk.Ordinary.failure_on_fresh
#print axioms DesignThresholds.Precover.OrdinaryData.post_instance
#print axioms DesignThresholds.ReservePattern.ordinary_damage_of_counts
#print axioms DesignThresholds.Cascade.Closing.close
#print axioms DesignThresholds.Cascade.Closing.Run.lower_run
#print axioms DesignThresholds.Cascade.Closing.after_closure
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.Tagged.retired_invalid
#print axioms DesignThresholds.Precover.prepared_ordinary_finish
#print axioms DesignThresholds.Switch.RoleHistory.global
#print axioms DesignThresholds.Cascade.Closing.Run.cascade_prefix
#print axioms DesignThresholds.Cascade.initial_level_count
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.few_ridges
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.remaining_eq
#print axioms DesignThresholds.Switch.RoleHistory.overloaded
#print axioms DesignThresholds.Precover.installed_ordinary_finish
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.Account.attempt_budget
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.Archive.batch
#print axioms DesignThresholds.Shared.Prepared.activate
#print axioms DesignThresholds.Precover.ordinary_step_of_installation
#print axioms DesignThresholds.Precover.ordinary_robust_of_installations
#print axioms DesignThresholds.Precover.ordinarySharp_of_installations
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.Archive.empty_excluded
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.closed_batch
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.Control.Policy.termination
#print axioms DesignThresholds.Switch.RoleHistory.template_absorber
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.closed_installed
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.terminal_reserve
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.Control.Policy.failed_prefix
#print axioms DesignThresholds.Cascade.installation_constants
#print axioms DesignThresholds.Cascade.normalize_account
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.serviced_installation
#print axioms DesignThresholds.Template.TopPlacement.Snapshot.Control.Policy.terminal_witnesses
#print axioms DesignThresholds.Switch.RoleHistory.over_count
#print axioms DesignThresholds.Switch.Machine.supply
#print axioms DesignThresholds.Precover.installationFailure_le_history
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.Archive.physical_nonempty
#print axioms DesignThresholds.Switch.Machine.trace_run
#print axioms DesignThresholds.Switch.Machine.terminal
#print axioms DesignThresholds.Switch.Machine.ClosingSetup.run_valid
#print axioms DesignThresholds.Precover.OrdinarySources.physical_role_preparation
#print axioms DesignThresholds.Precover.OrdinarySources.role_law
#print axioms DesignThresholds.ReservePattern.OrdinaryDamage.mask_template
#print axioms DesignThresholds.Switch.Machine.ticket_safe
#print axioms DesignThresholds.Switch.Machine.ClosingSetup.first_state
#print axioms DesignThresholds.Switch.Machine.ClosingSetup.protected_state
#print axioms DesignThresholds.Switch.Machine.ClosingSetup.nonrefused_installed
#print axioms DesignThresholds.Switch.Machine.ClosingSetup.no_refusal_tail
#print axioms DesignThresholds.Switch.Machine.ClosingSetup.closed_supply
#print axioms DesignThresholds.Cascade.final_constants
#print axioms DesignThresholds.Precover.OrdinarySources.physical_installation_rate
#print axioms DesignThresholds.Switch.Machine.ClosingSetup.prepared_run_bound
#print axioms DesignThresholds.Precover.ordinary_installation
#print axioms DesignThresholds.Precover.ordinary_robust
#print axioms DesignThresholds.Precover.ordinary_sharp
#print axioms RefinedAbsorption.beck_fiala
#print axioms DesignThresholds.PartiteBox.round_relations
#print axioms DesignThresholds.Bulk.Partite.liftRows_bound
#print axioms DesignThresholds.PartiteBox.real_box
#print axioms DesignThresholds.PartiteBox.bounded_integral
#print axioms DesignThresholds.Bulk.Partite.repair_weights
#print axioms DesignThresholds.Bulk.Partite.compatible_of_adjacent
#print axioms DesignThresholds.Bulk.Partite.uniform_strong_blocks
#print axioms DesignThresholds.RankOne.flexible_core
#print axioms DesignThresholds.RankOne.partite_template_of_expansion
#print axioms DesignThresholds.PartiteBox.cut_comparison
#print axioms DesignThresholds.PartiteBox.pair_terminals
#print axioms DesignThresholds.Mask.Partite.switch_supply
#print axioms DesignThresholds.Bulk.Partite.initial_estimates
#print axioms DesignThresholds.PartiteBox.poincare
#print axioms DesignThresholds.PartiteBox.expander_pairing
#print axioms DesignThresholds.Bulk.Partite.partite_weights
#print axioms DesignThresholds.Bulk.Partite.logarithmic_bulk
#print axioms DesignThresholds.Mask.Partite.common_realization
#print axioms DesignThresholds.Mask.Partite.prepare_roles
#print axioms DesignThresholds.Switch.Partite.fresh_trial
#print axioms DesignThresholds.RankOne.rank_one_template
#print axioms DesignThresholds.RankOne.partite_rank_one_template
#print axioms DesignThresholds.PartiteBox.Tower.attach
#print axioms DesignThresholds.Bulk.Partite.failure_on_fresh
#print axioms DesignThresholds.Precover.Partite.Pivot.balanced_link
#print axioms DesignThresholds.Precover.Partite.lower_rank_pivot
#print axioms DesignThresholds.Precover.Partite.Pivot.link_instance
#print axioms DesignThresholds.Shared.ServiceTrace.global
#print axioms DesignThresholds.PartiteBox.Tower.expansion
#print axioms DesignThresholds.PartiteBox.Tower.Frame.extend
#print axioms DesignThresholds.PartiteBox.Tower.four_children
#print axioms DesignThresholds.Switch.Partite.served_trial
#print axioms DesignThresholds.Switch.Partite.template_absorber
#print axioms Cslib.RotationMap.sum_norm_sq_le_gabberGalil
#print axioms DesignThresholds.PartiteBox.gabberGalil_cut
#print axioms DesignThresholds.PartiteBox.Tower.order_interval
#print axioms DesignThresholds.PartiteBox.Tower.dyadic_expansion
#print axioms DesignThresholds.PartiteBox.Tower.graph_degree
#print axioms DesignThresholds.PartiteBox.Tower.graph_expansion
#print axioms DesignThresholds.PartiteBox.Tower.graph_connected
#print axioms DesignThresholds.PartiteBox.Tower.graph_orders
#print axioms DesignThresholds.PartiteAbsorber.exists_gadget
#print axioms DesignThresholds.PartiteAbsorber.added_rainbow
#print axioms DesignThresholds.PartiteLift.rooted_multiData
#print axioms DesignThresholds.PartiteLift.physical_multiData_of_room
#print axioms DesignThresholds.Precover.Partite.complete
#print axioms DesignThresholds.Precover.Partite.physical_lower_rank
#print axioms DesignThresholds.PartiteBox.Tensor.compare
#print axioms DesignThresholds.PartiteAbsorber.rooted_states
#print axioms DesignThresholds.Precover.Partite.partite_precover
#print axioms DesignThresholds.PartiteBox.Tensor.dual
#print axioms DesignThresholds.PartiteBox.Tensor.real_solution
#print axioms DesignThresholds.PartiteBox.Tensor.bounded_of_relations
#print axioms DesignThresholds.PartiteBox.Tensor.connected_paths
#print axioms DesignThresholds.PartiteBox.Tensor.Relations.kernel
#print axioms DesignThresholds.PartiteBox.Tensor.Relations.support
#print axioms DesignThresholds.PartiteAbsorber.bounded_rooted_absorber
#print axioms DesignThresholds.PartiteBox.Tensor.integer_solution
#print axioms DesignThresholds.PartiteBox.Tensor.Relations.span
#print axioms DesignThresholds.PartiteBox.Tensor.tower_box
#print axioms DesignThresholds.PartiteBox.Peaks.common_alternatives
#print axioms DesignThresholds.PartiteList.signs_of_bound
#print axioms DesignThresholds.PartiteList.Box.projection_zero
#print axioms DesignThresholds.PartiteList.column_projection
#print axioms DesignThresholds.PartiteList.corner_axes
#print axioms DesignThresholds.PartiteBox.Peaks.spread
#print axioms DesignThresholds.PartiteList.Sharing.link_pool
#print axioms DesignThresholds.PartiteLift.lower_service
#print axioms DesignThresholds.PartiteLift.LowerService.repair_drops
#print axioms DesignThresholds.PartiteList.box_stock
#print axioms DesignThresholds.PartiteList.choose_extensions
#print axioms DesignThresholds.PartiteList.dense_stage
#print axioms DesignThresholds.PartiteList.dense_run
#print axioms DesignThresholds.PartiteList.dense_list
#print axioms DesignThresholds.Precover.Partite.rank_one_installation
#print axioms DesignThresholds.Precover.Partite.partite_rank_one_sharp
#print axioms DesignThresholds.RankOne.run_budget
#print axioms DesignThresholds.RankOne.terminal
#print axioms DesignThresholds.PartiteBox.router_for
#print axioms DesignThresholds.PartiteList.physical_compatible
#print axioms DesignThresholds.PartiteLift.copy_refill
#print axioms DesignThresholds.PartiteList.sparse_list
#print axioms DesignThresholds.PartiteList.sparse_law
#print axioms DesignThresholds.PartiteList.shared_link_lists
#print axioms DesignThresholds.PartiteList.choices_at_faces
#print axioms DesignThresholds.PartiteList.Choices.piece_system
#print axioms DesignThresholds.PartiteList.sparse_placements
#print axioms DesignThresholds.PartiteLift.candidate_piece
#print axioms DesignThresholds.ReservePattern.PartiteDamage.closed_repair
#print axioms DesignThresholds.PartiteList.physical_source_list
#print axioms DesignThresholds.PartiteList.final_template
#print axioms DesignThresholds.PartiteList.static_copy_batch
#print axioms DesignThresholds.PartiteList.static_abs_batch
#print axioms DesignThresholds.PartiteList.Choices.site_cost
#print axioms DesignThresholds.ReservePattern.PartiteDamage.closed_tickets
#print axioms DesignThresholds.PartiteLift.LocalState.repair
#print axioms DesignThresholds.PartiteLift.LocalState.batch_cost
#print axioms DesignThresholds.PartiteList.prepare_copies
#print axioms DesignThresholds.PartiteList.prepare_absorbers
#print axioms DesignThresholds.PartiteList.assembled_template
#print axioms DesignThresholds.PartiteList.partite_template
#print axioms DesignThresholds.PartiteLift.template_start
#print axioms DesignThresholds.Switch.Partite.Run.Setup.protected_of_prices
#print axioms DesignThresholds.Switch.Partite.Run.Setup.run_complete_rate
#print axioms DesignThresholds.Switch.Partite.Run.Setup.complete_installed
#print axioms DesignThresholds.Precover.Partite.Higher.installation_of_template
#print axioms DesignThresholds.Precover.Partite.partite_installation
#print axioms DesignThresholds.Precover.Partite.partite_robust
#print axioms DesignThresholds.Precover.Partite.partite_sharp
#print axioms DesignThresholds.main_theorem
#print axioms DesignThresholds.Dependent.inherit
#print axioms DesignThresholds.Dependent.sparse_list
#print axioms DesignThresholds.Process.ordinary_low_faces
#print axioms DesignThresholds.Process.partite_low_faces
#print axioms DesignThresholds.Process.Arrival.fraction_of_bands
#print axioms DesignThresholds.Process.ordinary_degree_window
#print axioms DesignThresholds.Process.partite_degree_window
#print axioms DesignThresholds.Process.degree_design_gap
#print axioms DesignThresholds.Process.Arrival.physical_core_exposure
#print axioms DesignThresholds.Process.Arrival.core_ready
#print axioms DesignThresholds.Process.Arrival.history_law
#print axioms DesignThresholds.Process.Arrival.GoodHistory.repair
#print axioms DesignThresholds.Process.Arrival.paid_history
#print axioms DesignThresholds.Process.Arrival.finite_hitting
#print axioms DesignThresholds.Dependent.installed_failure
#print axioms DesignThresholds.Bulk.Ordinary.dependent_bulk
#print axioms DesignThresholds.Bulk.Partite.dependent_bulk
#print axioms DesignThresholds.Dependent.ordinary_precover_finite
#print axioms DesignThresholds.Dependent.partite_precover_finite
#print axioms DesignThresholds.Process.Arrival.hitting_of_dependent
#print axioms DesignThresholds.Dependent.ordinary_precover
#print axioms DesignThresholds.Dependent.partite_precover
#print axioms DesignThresholds.Process.ordinary_deficient_count
#print axioms DesignThresholds.Process.partite_deficient_count
#print axioms DesignThresholds.Template.ordinary_physical_template
#print axioms DesignThresholds.Template.partite_clean_template
#print axioms DesignThresholds.ordinary_threshold_level
#print axioms DesignThresholds.partite_threshold_level
#print axioms DesignThresholds.Dependent.installed_ordinary_finish
#print axioms DesignThresholds.Dependent.installed_partite_finish
#print axioms DesignThresholds.Dependent.ordinary_input
#print axioms DesignThresholds.Dependent.partite_input
#print axioms DesignThresholds.Process.hitting_theorem
#print axioms DesignThresholds.Process.ordinary_sharp_window
#print axioms DesignThresholds.Process.partite_sharp_window
#print axioms DesignThresholds.PartitePadding.padded_decompositions
#print axioms DesignThresholds.PartiteBox.Tower.Subdivision.simple_graphs
