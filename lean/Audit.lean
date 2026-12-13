import BoundedPrimes

open FFL.FirstOrder.Arithmetic.BoundedPrimes

#print unboundedPrimes
#print Target
#print AllModels
#print axioms target_iff_allModels
#print axioms exists_prime_divisor
#print axioms primeDivisor_provable
#print axioms trace_exists
#print axioms trace_agrees
#print axioms trace_shift
#print axioms pair_of_updates
#print axioms power_initial_segment
#print axioms digit_defined
#print axioms digit_eq
#print axioms path_head
#print axioms path_shift
#print axioms path_trace
#print axioms child_prefix
#print axioms represent_prefix
#print axioms avoids_total
#print axioms not_updates
#check missed_update
#print axioms missed_update
#check idelta0_iff_target
#print axioms idelta0_iff_isigma0
#print axioms idelta0_iff_target
#print axioms idelta0_iff_allModels
#print axioms primeDivisor_idelta0
#print DecoderGraph
#print Misses
#check models_updateSentence_iff
#print axioms models_updateSentence_iff
#print axioms decoder_definable
#print axioms graph_misses
#print axioms update_provable
#check update_idelta0
#print axioms update_idelta0
#print axioms first_gap_exists
#print axioms first_gap_unique
#print axioms message_missing
#check message_bounded
#print axioms message_bounded
#print axioms eval_messageFormula
#print IsMissingTable
#check models_messageSentence_iff
#print axioms models_messageSentence_iff
#print axioms message_provable
#check message_idelta0
#print axioms message_idelta0
#print axioms slot_stable
#print axioms block_definable
#print axioms block_run_exists
#print axioms block_run_agrees
#print axioms one_block
#print axioms compose_iteration
#print axioms iterGraph_definable
#check short_iteration
#print axioms short_iteration
#check iteration_bounded
#print axioms iteration_bounded
#print axioms eval_iterationFormula
#print Transition
#check models_iterationSentence_iff
#print axioms models_iterationSentence_iff
#print axioms iteration_provable
#check iteration_idelta0
#print axioms iteration_idelta0
#print axioms pack_words
#print axioms mod_next_place
#print axioms packed_ext
#check bit_comprehension
#print axioms bit_comprehension
#print WordExists
#check models_comprehensionSentence_iff
#print axioms models_comprehensionSentence_iff
#print axioms comprehension_provable
#check comprehension_idelta0
#print axioms comprehension_idelta0
#print axioms count_transition
#print axioms count_total
#print axioms count_bound
#print axioms count_recurrence
#print axioms column_next
#print axioms column_bounded
#print axioms eval_columnFormula
#print axioms column_uniform
#print axioms carry_transition
#print axioms carry_total
#print axioms carry_next
#print axioms low_word_exists
#print axioms readout_exists
#print axioms column_value_next
#check readout_add
#print axioms readout_add
#print axioms readout_unique
#print axioms readout_zero
#print axioms short_sum
#print axioms carry_bounded
#check sum_bounded
#print axioms sum_bounded
#print axioms eval_sumFormula
#print axioms sum_uniform
#print SumStatement
#print CorrectSum
#check prefix_iff
#print axioms models_sumSentence_iff
#print axioms sum_statement
#print axioms sum_provable
#check sum_idelta0
#print axioms sum_idelta0
#print axioms power_scale
#print axioms square_le_power
#print axioms polynomial_lt_power
#print axioms log_length_bound
#print axioms sizes_exist
#print axioms length_fits
#print axioms sum_sizes
#print axioms polySum_iff
#print axioms poly_bounded
#print axioms eval_polyFormula
#print axioms poly_uniform
#print axioms poly_correct
#print cutoff
#print rounds
#print PolyStatement
#print axioms models_polySentence_iff
#print axioms poly_provable
#check poly_sum_idelta0
#print axioms poly_sum_idelta0

#print PrefixSum
#print axioms PrefixSum.bound
#print axioms PrefixSum.agree
#print Running
#print Sums
#print DoubleSum
#print GapTree
#print AverageTree
#print TreeMask
#print LeafGap
#print Apart
#print axioms Running.restrict
#print axioms Running.sums
#print axioms Sums.congr
#print axioms Sums.mono
#print axioms Sums.unique
#print axioms Sums.add
#print axioms Sums.scale
#print axioms sum_constant
#print axioms sum_zero
#print axioms Sums.bound
#print axioms sum_append
#print axioms family_formula
#print axioms model_sum
#check uniform_sums
#print axioms uniform_sums
#check sum_exists
#print axioms sum_exists
#check sum_cauchy
#print axioms sum_cauchy
#print axioms DoubleSum.unique
#print axioms cutoff_step
#print axioms short_lt
#print axioms subtotal_lt
#print axioms double_exists
#check DoubleSum.swap
#print axioms DoubleSum.swap
#print axioms sum_single
#print axioms masked_bounded
#print axioms masked_definable
#print axioms sum_fibers
#check sum_reindex
#print axioms sum_reindex
#print axioms Running.mono
#print axioms Sums.entry_le
#print axioms sum_union
#check avoid
#print axioms avoid
#print axioms children
#print axioms GapTree.root
#print axioms sum_gap
#print axioms forest_leaf
#print axioms GapTree.mask
#print axioms GapTree.add
#print axioms combination
#print axioms masked_leaf
#print axioms level_exists
#print axioms level_graph
#print axioms level_pow
#print axioms level_spec
#print axioms level_bounded
#print axioms level_definable
#print axioms level_eq
#print axioms level_left
#print axioms level_right
#print axioms level_div
#print axioms Running.interval
#print axioms Running.mass_split
#print axioms node_defined
#print axioms node_limit
#print axioms node_bound
#print axioms node_leaf
#print axioms node_root
#print axioms node_step
#check exact_tree
#print axioms exact_tree
#print axioms xor_exists
#print axioms xor_graph
#print axioms xor_spec
#print axioms xor_definable
#print axioms xor_bounded
#print axioms digit_succ
#print axioms digit_low
#print axioms xor_parent
#print axioms xor_low
#print axioms xor_range
#print axioms xor_children
#check xor_tree_mask
#print axioms xor_tree_mask
#check xor_bits
#print axioms xor_bits
#print axioms xor_leaf
#check xor_discrepancy
#print axioms xor_discrepancy
#print axioms flag_spec
#print axioms flag_defined
#check seed_trees
#print axioms seed_trees

#print Positions
#print Outside
#print MaskBits
#print axioms bit_flip
#print axioms word_ext
#print axioms xor_difference
#print axioms mask_exists
#print axioms mask_graph
#print axioms interleave_spec
#print axioms interleave_bounded
#print axioms interleave_defined
#print axioms interleave_iff
#check subcube_bijection
#print axioms subcube_bijection
#check subcube_discrepancy
#print axioms subcube_discrepancy

#print CountRoom
#print CountOf
#print MaskRank
#print Fits
#print Forbidden
#print Common
#print Design
#print FirstSizes
#print firstThreshold
#print FirstResult
#print Chosen
#print ListOK
#print PassStatement
#print OutputBit
#print Hybrid
#print HybridFailure
#print WitnessFixing
#print LocalDiscrepancy
#print LocalGap
#print FirstHybrid
#print axioms CountRoom.pos
#print axioms CountRoom.bit
#print axioms bit_defined
#print axioms count_exists
#print axioms CountOf.unique
#print axioms count_none
#check count_image
#print axioms count_image
#check subcube_count
#print axioms subcube_count
#print axioms count_cover
#print axioms avoid_cover
#print axioms shift_total
#print axioms drop_graph
#print axioms drop_definable
#print axioms drop_bounded
#print axioms drop_eq
#print axioms slot_defined
#print axioms slot_definable
#print axioms slot_bounded
#print axioms slot_lt
#print axioms slot_eq
#print axioms slot_ext
#print axioms slot_pack
#print axioms slot_append
#print axioms mask_ranks
#print axioms MaskRank.bound
#print axioms MaskRank.strict
#print axioms MaskRank.injective
#print axioms MaskRank.surjective
#print axioms fits_defined
#print axioms fills_defined
#print axioms fill_word
#print axioms unfill_word
#check completion_count
#print axioms completion_count
#print axioms agrees_defined
#print axioms forbidden_defined
#check forbidden_count
#print axioms forbidden_count
#print axioms disagreement_count
#print axioms few_agreements
#print axioms separated_defined
#print axioms Separated.push
#check greedy_list
#print axioms greedy_list
#print axioms firstSeparated_defined
#print axioms first_separated
#print axioms graph_eq
#print axioms graph_design
#check first_design_explicit
#print axioms first_design_explicit
#print axioms ceiling_spec
#print axioms standard_power
#print axioms cube_lengths
#print axioms quarter_bounds
#print axioms first_table
#print axioms agreement_cost
#print axioms first_room
#print axioms first_list_bound
#print axioms scaled_length
#print axioms first_at_ceiling
#print axioms first_floor
#print axioms first_threshold
#check first_design
#print axioms first_design
#print axioms symbol_bounded
#print axioms agreeBit_bounded
#print axioms drop_le
#print axioms slot_le
#print axioms eval_dropFormula
#print axioms eval_symbolFormula
#print axioms eval_equalSymbol
#print axioms eval_agreeBit
#print axioms counted_iff
#print axioms agreement_bounded
#print axioms eval_agreementFormula
#print axioms list_bounded
#check eval_listFormula
#print axioms eval_listFormula
#print axioms list_definable
#print axioms common_iff_agree
#check list_iff_design
#print axioms list_iff_design
#print axioms chosen_bounded
#print axioms eval_chosenFormula
#print axioms Chosen.unique
#check Chosen.design
#print axioms Chosen.design
#print axioms choose_design
#print axioms first_result
#print axioms result_bounded
#print axioms eval_resultFormula
#print axioms pass_statement
#print axioms eval_passSpec
#check models_passSentence_iff
#print axioms models_passSentence_iff
#check first_design_idelta0
#print axioms first_design_idelta0
#print axioms position_bounded
#check eval_positionFormula
#print axioms eval_positionFormula
#check initial_pass
#print axioms initial_pass
#print axioms hybrid_zero
#print axioms hybrid_full
#print axioms restricted_unique
#print axioms output_bit
#print axioms output_defined
#print axioms hybrid_unique
#print axioms seed_test_zero
#print axioms seed_family_defined
#print axioms hybrid_trees
#print axioms HybridTrees.start
#print axioms InitialPass.hybrids
#print axioms times_exact
#print axioms cancel_leaves
#print axioms scaled_discrepancy
#print axioms masked_count
#print axioms exact_local_gap
#print axioms seed_test_defined
#print axioms HybridTrees.failure
#print axioms first_extra_cutoff
#check Design.earlier
#print axioms Design.earlier
#print axioms force_exists
#print axioms hybrid_force
#check seed_test_split
#print axioms seed_test_split
#check first_hybrid_pass
#print axioms first_hybrid_pass

#print Address
#print Reproduces
#print Supplied
#print Select
#print Advantage
#print Predictable
#print Estimates
#print SeedOracle
#print ReadOne
#print SingleDecoder
#print LocalRecovery
#print Coding
#print CodingFor
#print LocalCodes
#print cubicRow
#print Pointwise
#print PointCode
#print HasPointCode
#print axioms digit_same
#print axioms overlap_unique
#print axioms OverlapMask.small
#check address_unique
#print axioms address_unique
#print axioms Address.read
#check Address.earlier
#print axioms Address.earlier
#print axioms lookup_defined
#print axioms pack_entries
#check pack_overlap_tables
#print axioms pack_overlap_tables
#print axioms Reproduces.test
#print axioms insert_input
#check Slice.inputs
#print axioms Slice.inputs
#print axioms Slice.count
#print axioms select_defined
#print axioms select_sum
#print axioms signed_gap
#check Slice.advantage
#print axioms Slice.advantage
#print axioms WitnessFixing.sample
#print axioms supplied_defined
#print axioms BadSlice.tables
#print axioms join_lt
#print axioms predictor_code
#print axioms packed_lookup_defined
#print axioms table_eval_defined
#print axioms predictL_defined
#print axioms predictR_defined
#check BadSlice.predict
#print axioms BadSlice.predict
#print axioms roots_defined
#print axioms HybridTrees.estimates
#print axioms first_table_power
#print axioms predictor_size
#check first_predictor_pass
#print axioms first_predictor_pass
#print axioms times_average
#print axioms doubled_gap
#print axioms approximate_root
#print axioms cancel_approximate
#print axioms approximate_local
#check approximate_sample
#print axioms approximate_sample
#print axioms repaired_defined
#print axioms SeedOracle.hybrids
#print axioms ApproxRows.estimates
#check second_predictor_pass
#print axioms second_predictor_pass
#print axioms read_one_iff
#print axioms read_code_iff
#print axioms read_one_defined
#print axioms read_code_defined
#print axioms single_decoder_defined
#check single_decoder_total
#print axioms single_decoder_total
#print axioms single_decoder_graph
#print axioms edit_gap_defined
#print axioms edit_first_defined
#print axioms edited_defined
#print axioms LocalRecovery.shared
#check LocalRecovery.reconstruct
#print axioms LocalRecovery.reconstruct
#check Coding.hard
#print axioms Coding.hard
#print axioms padded_unique
#print axioms padded_spec
#print axioms node_word_bounded
#print axioms node_word_defined
#print axioms node_leaf_word
#print axioms shift_index
#print axioms node_force
#print axioms node_children
#print axioms row_hard
#print axioms row_eval_defined
#print axioms batchL_defined
#print axioms batchR_defined
#print axioms Estimates.tree
#print axioms row_tree_defined
#print axioms batch_trees
#print axioms batch_output_defined
#print axioms CodingFor.source
#check first_seed_oracle
#print axioms first_seed_oracle
#print axioms precision_budget
#print axioms precision_space
#check two_pass_counting
#print axioms two_pass_counting
#print axioms factor_step
#print axioms lin_factor
#print axioms quad_factor
#print axioms cubic_factor
#print axioms cancel_slope
#print axioms lin_unique
#print axioms quad_unique
#check cubic_unique
#print axioms cubic_unique
#print axioms MaskRank.reflect
#check four_hits
#print axioms four_hits
#print axioms from_digits
#print axioms cubic_row_unique
#print axioms horner_bound
#print axioms cubic_range
#check integer_design
#print axioms integer_design
#print axioms times_le
#print axioms cubic_radix
#print axioms cubic_length
#print axioms cubic_seed
#check second_design
#print axioms second_design
#print axioms CodingFor.shrink
#print axioms output_power
#print axioms batch_size
#print axioms full_size
#print axioms four_bits
#print axioms six_sizes
#check section_six
#print axioms section_six
#print axioms message_power
#print axioms locations_bound
#print axioms message_space
#print axioms message_locations
#print axioms rate_to_count
#print axioms rate_to_total
#print axioms Advantage.lower
#check PointCode.coding
#print axioms PointCode.coding
#check section_six_from_pointwise
#print axioms section_six_from_pointwise
#print axioms branch_children
#print axioms branch_level
#print axioms branch_range
#print axioms branch_inside
#print axioms branch_leaf
#print axioms SeedRow.subtree
#print axioms estimates_oracle
#check section_six_uniform
#print axioms section_six_uniform
#print Certified
#print ProductStep
#print WordEquations
#print WordField
#print WordField.Horner
#print WordField.Common
#print DecoderScale
#print WordField.charBit
#print WordField.CurvePair
#print WordField.Anchor
#print WordField.Substitute
#print WordField.Score
#print WordField.Competitor
#print WordField.Candidate
#print WordField.CheckAnchor
#print WordField.Failure
#print WordField.Interpolates
#print WordField.Interpolation
#print WordField.FailureRate
#print WordField.RateBound
#print CurveInputs
#print axioms pool_defined
#print axioms pool_single
#print axioms pool_union
#print axioms certified_iff
#print axioms Stored.union
#print axioms Stored.single
#print axioms Supports.union
#print axioms Supports.append
#print axioms Certified.reason
#print axioms Certified.weaken
#print axioms field_add_defined
#print axioms field_add_bounded
#print axioms field_add_definable
#print axioms field_add_spec
#print axioms digit_mod_field
#print axioms digit_div_field
#print axioms field_add_coords
#print axioms rule_at
#print axioms product_positive
#print axioms pair_fits
#print axioms claim_fits
#print axioms gate_defined
#print axioms reason_defined
#print axioms check_product_defined
#print axioms product_at_defined
#print axioms half_below
#print axioms above_two
#print axioms subproducts_unique
#check product_unique
#print axioms product_unique
#print axioms certificate_unit
#print axioms certificate_five
#print axioms five_calls_fit
#print axioms recombine_small
#print axioms has_products_defined
#print axioms extend_products
#print axioms one_bit_product
#check product_total
#print axioms product_total
#print axioms answer_unique
#print axioms product_graph
#print axioms field_mul_bounded
#print axioms field_mul_defined
#print axioms HasProducts.read
#print axioms product_base
#print axioms product_step
#print axioms BinaryLaws.cancel
#print axioms BinaryLaws.norm_ne
#check BinaryLaws.quadratic
#print axioms BinaryLaws.quadratic
#print axioms binary_transport
#print axioms WordRange.equations_iff
#print axioms coordinates_injective
#print axioms coordinates_surjective
#print axioms coordinates_mark
#print axioms WordRange.quadratic
#print axioms HasProducts.range
#print axioms field_invariant_defined
#print axioms is_bit
#print axioms add_bit
#print axioms equal_bits_add
#print axioms base_equations
#print axioms products_within
#print axioms tower_laws
#print axioms records_fit
#check tower_at
#print axioms tower_at
#check binary_field
#print axioms binary_field
#check WordField.algebra
#print axioms WordField.algebra
#print axioms WordField.cancel
#print axioms WordField.inverse_unique
#print axioms WordField.inv_iff
#print axioms WordField.inv_lt
#check WordField.mul_inv
#print axioms WordField.mul_inv
#print axioms WordField.inv_bounded
#print axioms WordField.inv_defined
#print axioms certificate_size
#check decoder_field
#print axioms decoder_field
#print axioms WordField.horner_defined
#print axioms WordField.evaluates_defined
#print axioms WordField.horner_exists
#print axioms WordField.horner_unique
#check WordField.evaluate_unique
#print axioms WordField.evaluate_unique
#print axioms WordField.common_defined
#print axioms BinaryLaws.remove_add
#print axioms BinaryLaws.add_cancel
#print axioms BinaryLaws.sum_ne
#print axioms BinaryLaws.division_step
#print axioms BinaryLaws.division_cancel
#print axioms quotient_pack
#check WordField.synthetic
#print axioms WordField.synthetic
#print axioms WordField.quotient_different
#print axioms WordField.quotient_common
#check WordField.common_reduction
#print axioms WordField.common_reduction
#print axioms slot_replace
#check WordField.root_cover
#print axioms WordField.root_cover
#print axioms count_singleton
#check WordField.polynomial_agreement
#print axioms WordField.polynomial_agreement
#print axioms grid_exists
#print axioms grid_capacity
#check grid_vector_bits
#print axioms grid_vector_bits
#check decoder_scale
#print axioms decoder_scale
#print axioms DecoderScale.field_short
#print axioms DecoderScale.grid_small
#print axioms DecoderScale.degree_small
#print axioms DecoderScale.degree_short
#print axioms DecoderScale.key_small
#print axioms DecoderScale.sample_short
#print axioms DecoderScale.input_width
#print axioms DecoderScale.agreement
#check decoder_polynomials
#print axioms decoder_polynomials
#print axioms WordField.solve_mul
#print axioms WordField.char_defined
#print axioms WordField.char_bounded
#print axioms WordField.char_formula
#print axioms WordField.char_linear
#print axioms WordField.char_equal
#check WordField.character_balance
#print axioms WordField.character_balance
#print axioms count_tail
#print axioms WordField.same_char_defined
#print axioms WordField.character_row
#check WordField.character_correlation
#print axioms WordField.character_correlation
#check DecoderScale.correlation
#print axioms DecoderScale.correlation
#print axioms WordField.curve_defined
#print axioms WordField.curve_lt
#print axioms WordField.add_right_iff
#print axioms WordField.curve_line
#print axioms WordField.curve_one_point
#print axioms WordField.eliminate_first
#print axioms WordField.curve_two_points
#print axioms slot_pair
#print axioms pair_unique
#print axioms WordField.on_curve_defined
#print axioms WordField.curve_value
#print axioms WordField.vector_one_point
#check WordField.vector_two_points
#print axioms WordField.vector_two_points
#print axioms PermutationGraph.transfer
#print axioms pair_outputs
#check WordField.curve_permutation
#print axioms WordField.curve_permutation
#check WordField.anchor_permutation
#print axioms WordField.anchor_permutation
#print axioms WordField.scale_forward
#print axioms WordField.scale_backward
#print axioms WordField.mul_ne_zero
#check WordField.rescale_permutation
#print axioms WordField.rescale_permutation
#print axioms WordField.curve_rescale
#check WordField.rescale_on_curve
#print axioms WordField.rescale_on_curve
#print axioms WordField.weights_exist
#print axioms WordField.weights_nonzero
#print axioms WordField.reverse_step
#print axioms WordField.substitute_defined
#check WordField.substitution_permutation
#print axioms WordField.substitution_permutation
#print axioms WordField.weighted_step
#print axioms WordField.weighted_trace
#check WordField.substitute_evaluation
#print axioms WordField.substitute_evaluation
#print axioms test_point_lt
#print axioms test_point_pos
#print axioms test_pair
#print axioms WordField.change_permutation
#print axioms WordField.event_defined
#print axioms WordField.event_change
#print axioms WordField.event_count_change
#check WordField.score_change
#print axioms WordField.score_change
#check WordField.competitor_change
#print axioms WordField.competitor_change
#print axioms count_bit_bound
#print axioms fix_middle
#check count_family
#print axioms count_family
#print axioms wins_graph
#print axioms wins_formula
#print axioms unpack_four
#print axioms WordField.packed_event_defined
#check WordField.score_formula
#print axioms WordField.score_formula
#print axioms WordField.check_anchor_formula
#print axioms WordField.output_one_defined
#check WordField.candidate_formula
#print axioms WordField.candidate_formula
#check WordField.candidate_correct
#print axioms WordField.candidate_correct
#print axioms WordField.restriction_defined
#print axioms WordField.failed_test_defined
#check WordField.failure_formula
#print axioms WordField.failure_formula
#print axioms WordField.curve_zero
#print axioms WordField.restriction_at_zero
#print axioms WordField.locate_test
#print axioms WordField.locate_failure
#check WordField.curve_recovery
#print axioms WordField.curve_recovery
#print axioms WordField.encoded_defined
#print axioms DecoderScale.test_short
#check DecoderScale.point_code
#print axioms DecoderScale.point_code
#check CurveInputs.coding
#print axioms CurveInputs.coding
#check section_six_from_curves
#print axioms section_six_from_curves
#print PolyRep
#print Tensor
#print gridLocation
#print Brief
#print WordField.Miss
#print WordField.Rival
#print WordField.MissBound
#print WordField.ListBound
#print LocalBounds
#print Estimates
#print SuffixOnly
#print FamilyTree
#print MeanTree
#print axioms WordField.add_zero
#print axioms WordField.zero_add
#print axioms WordField.add_self
#print axioms WordField.mul_zero
#print axioms WordField.zero_mul
#print axioms WordField.mul_one
#print axioms WordField.one_mul
#print axioms WordField.times_comm
#print axioms WordField.distribute
#print axioms WordField.associate
#print axioms WordField.add_swap
#print axioms PolySpace.eval_add
#print axioms PolySpace.eval_scale
#print axioms PolySpace.eval_constant
#print axioms PolySpace.eval_shift
#print axioms PolyRep.congr
#print axioms PolyRep.weaken
#print axioms PolyRep.constant
#check PolyRep.add
#print axioms PolyRep.add
#check PolyRep.scale
#print axioms PolyRep.scale
#check PolyRep.shift
#print axioms PolyRep.shift
#print axioms PolyRep.range
#print axioms WordField.factor_step
#print axioms PolyRep.curve
#print axioms PolyRep.factor
#print axioms choose_table
#print axioms uniform_block
#print axioms omit_defined
#print axioms omit_bounded
#print axioms omit_formula
#print axioms pred_below
#print axioms omitted_lt
#print axioms omitted_hits
#print axioms lag_lt
#print axioms lag_keep
#print axioms lag_hit
#print axioms lag_zero
#print axioms PolyRep.lagrange
#print axioms GridRoom.block
#print axioms lagrange_run
#print axioms LagrangeRun.at_digit
#print axioms LagrangeRun.off_digit
#print axioms LagrangeRun.degree
#print axioms lagrange_sum
#check LagrangeSum.degree
#print axioms LagrangeSum.degree
#print axioms LagrangeSum.at_grid
#print axioms grid_location_defined
#print axioms grid_location_bounded
#print axioms grid_location_formula
#print axioms grid_stable
#print axioms grid_digit_lt
#print axioms grid_location
#print axioms tensor_degree_succ
#print axioms tensor_index
#check tensor_step
#print axioms tensor_step
#check tensor_exists
#print axioms tensor_exists
#print axioms curve_path
#check Tensor.restriction
#print axioms Tensor.restriction
#print axioms msg_at_defined
#check grid_message
#print axioms grid_message
#print axioms DecoderScale.grid_room
#print axioms tensor_degree_full
#check DecoderScale.interpolation
#print axioms DecoderScale.interpolation
#print axioms CountRoom.enlarge
#print axioms Brief.mono
#print axioms brief_of_bound
#print axioms Brief.mul
#print axioms Brief.both
#print axioms finite_majorant
#print axioms Brief.sum
#print axioms Sums.total_eq
#print axioms Brief.tot
#check Brief.swap
#print axioms Brief.swap
#check Brief.reindex
#print axioms Brief.reindex
#print axioms Brief.choose_count
#print axioms parameter_formula
#print axioms parameter_majorant
#print axioms specialize_sum
#print axioms total_correct
#check Brief.family
#print axioms Brief.family
#print axioms definable_pair_lift
#print axioms Brief.family₂
#print axioms Brief.compare
#print axioms Brief.identify
#print axioms Brief.plus
#print axioms Brief.times
#print axioms Brief.right_times
#print axioms Brief.spatial_sum
#print axioms WordField.error_formulas
#print axioms WordField.fix_test
#print axioms WordField.parts_defined
#print axioms WordField.restriction_change
#check WordField.rival_change
#print axioms WordField.rival_change
#print axioms bit_matrix
#print axioms Brief.transport
#print axioms Brief.symmetry
#print axioms Brief.union_bound
#print axioms WordField.nonzero_point
#check WordField.rival_average
#print axioms WordField.rival_average
#check WordField.failure_union
#print axioms WordField.failure_union
#print axioms error_coefficient
#check DecoderScale.rate_room
#print axioms DecoderScale.rate_room
#print axioms combine_errors
#print axioms DecoderScale.point_power
#print axioms DecoderScale.sample_brief
#print axioms DecoderScale.tail_brief
#print axioms DecoderScale.degree_lt_field
#check DecoderScale.restriction_unique
#print axioms DecoderScale.restriction_unique
#print axioms DecoderScale.rivals
#print axioms tail_positive
#check DecoderScale.rate
#print axioms DecoderScale.rate
#print axioms LocalBounds.curves
#check section_six_from_bounds
#print axioms section_six_from_bounds
#print axioms Brief.pack
#print axioms low_pack
#print axioms high_pack
#print axioms Brief.unpack
#print axioms matrix_weight
#check Brief.gram
#print axioms Brief.gram
#print axioms Brief.gram_def
#print axioms Brief.column_mean
#print axioms Brief.diagonal
#print axioms Brief.second_moment
#print axioms gap_square
#print axioms flag_square
#print axioms brief_chebyshev
#check Brief.variance
#print axioms Brief.variance
#print axioms WordField.sample_matrix
#print axioms WordField.sample_unique
#print axioms Brief.coord
#print axioms Brief.product
#check WordField.sample_variance
#print axioms WordField.sample_variance
#print axioms votes_defined
#print axioms votes_bound
#print axioms shift_difference
#print axioms shifted_exists
#print axioms flatten_votes
#print axioms sum_shift
#print axioms raise_margin
#print axioms global_score
#print axioms score_deficit
#check WordField.true_event
#print axioms WordField.true_event
#print axioms WordField.event_tally
#print axioms compose_row
#check WordField.deficient
#print axioms WordField.deficient
#print axioms DecoderScale.point_brief
#print axioms DecoderScale.score_defined
#check DecoderScale.miss_bound
#print axioms DecoderScale.miss_bound
#print axioms correlation_square
#print axioms row_square
#print axioms list_energy
#print axioms list_cancel
#print axioms matrix_row
#print axioms matrix_flip
#print axioms square_function
#print axioms Brief.inner_rows
#print axioms Brief.inner_bound
#print axioms Brief.column_pass
#check Brief.list_inequality
#print axioms Brief.list_inequality
#print axioms first_hit_exists
#print axioms choose_first_hit
#print axioms active_def
#print axioms active_total
#print axioms inactive_total
#print axioms active_aligned
#print axioms zero_inner
#print axioms active_inner
#print axioms active_cap
#print axioms WordField.minus_defined
#print axioms WordField.minus_iff
#print axioms WordField.char_binary
#print axioms WordField.same_sign
#print axioms DecoderScale.test_brief
#check DecoderScale.packed_correlation
#print axioms DecoderScale.packed_correlation
#print axioms DecoderScale.repeated_correlation
#print axioms WordField.event_iff
#print axioms WordField.score_alignment
#print axioms WordField.active_pass
#check DecoderScale.competitors
#print axioms DecoderScale.competitors
#check DecoderScale.column_cap
#print axioms DecoderScale.column_cap
#print axioms DecoderScale.list_room
#check DecoderScale.list_bound
#print axioms DecoderScale.list_bound
#check local_bounds
#print axioms local_bounds
#check curve_inputs
#print axioms curve_inputs
#check additive_counting
#print axioms additive_counting
#print axioms clear_exists
#print axioms clear_spec
#print axioms clear_defined
#print axioms clear_force
#check Estimates.canonical
#print axioms Estimates.canonical
#print axioms low_digit
#print axioms high_digit
#print axioms pack_force
#print axioms pack_suffix
#check slice_tree
#print axioms slice_tree
#check suffix_counting
#print axioms suffix_counting
#print axioms packed_predicate
#check uniform_counting
#print axioms uniform_counting
#print axioms Estimates.mean_tree
#print axioms constant_tree
#print axioms MeanTree.scale
#print axioms propagate_pair
#check MeanTree.compare
#print axioms MeanTree.compare
#print axioms Estimates.monotone
#print axioms permute_family
#print axioms family_column
#print axioms Brief.mean_sum
#check Brief.weighted_tree
#print axioms Brief.weighted_tree
#print axioms count_initial_segment
#check threshold_tree
#print axioms threshold_tree
#check grid_average
#print axioms grid_average
#print PairEqual
#print PairAction
#print ChangePrefix
#print BlockControl
#print BlockShear
#print HasFamilies
#print Filled
#print AxisFlip
#print OddAt
#print EvenAt
#print RevealAt
#print axis
#print ShiftControl
#print CancelAxis
#print GridFamily
#print FlipSeparated
#print ShiftFamily
#print shiftLength
#print axioms xor_involution
#print axioms xor_unchanged
#print axioms xor_force
#print axioms xor_pair
#check MeanTree.translate
#print axioms MeanTree.translate
#print axioms MeanTree.add
#print axioms SuffixOnly.root
#print axioms MeanTree.pair_le
#check MeanTree.pair_compare
#print axioms MeanTree.pair_compare
#print axioms PairAction.equal
#print axioms pair_of_involution
#print axioms toggle_defined
#print axioms toggle_action
#print axioms pair_toggle
#print axioms reorder_exists
#print axioms reorder_map
#print axioms exchange_defined
#print axioms exchange_spec
#print axioms exchange_lt
#print axioms read_digit
#print axioms exchange_action
#check transposition_mean
#print axioms transposition_mean
#print axioms apart_chain
#print axioms pair_chain
#check FamilyTree.chain
#print axioms FamilyTree.chain
#print axioms prefix_map
#print axioms ChangePrefix.start
#print axioms one_flip
#check change_step
#print axioms change_step
#print axioms controlled_mean
#print axioms BlockControl.stable
#print axioms ChangePrefix.unchanged
#print axioms BlockControl.involution
#print axioms block_shear_exists
#print axioms apart_join
#print axioms Estimates.equivalent
#check HasFamilies.controlled
#print axioms HasFamilies.controlled
#print axioms HasFamilies.indicator
#check family_counting
#print axioms family_counting
#check shear_counting
#print axioms shear_counting
#print axioms translated_graph
#print axioms MeanTree.mask_sum
#print axioms MeanTree.compare_exact
#check mask_section_average
#print axioms mask_section_average
#print axioms filled_unique
#print axioms fill_exists
#print axioms fill_map
#print axioms read_block
#check block_permutation
#print axioms block_permutation
#check block_average
#print axioms block_average
#check indicator_sections
#print axioms indicator_sections
#print axioms AverageTree.times
#print axioms AverageTree.gap
#print axioms AverageTree.bound
#print axioms tree_scale_def
#check Estimates.exact_count
#print axioms Estimates.exact_count
#print axioms full_initial_count
#check initial_density
#print axioms initial_density
#check point_density
#print axioms point_density
#check subsingleton_density
#print axioms subsingleton_density
#print axioms axis_mask
#print axioms odd_even_pair
#check flip_orthogonal
#print axioms flip_orthogonal
#print axioms flip_distinct
#check suffix_difference
#print axioms suffix_difference
#print axioms RevealAt.odd
#print axioms RevealAt.even
#print axioms axis_rank
#print axioms axis_lt
#print axioms axis_order
#print axioms axis_inj
#print axioms axis_ne
#print axioms axis_before
#print axioms shift_defined
#print axioms shift_block
#check shift_shear
#print axioms shift_shear
#print axioms shift_control_iff
#print axioms same_digit_by_one
#print axioms shift_preserves_bit
#print axioms shift_prefix
#print axioms shift_toggle
#print axioms xor_change_left
#check shift_odd
#print axioms shift_odd
#print axioms shift_even
#print axioms shift_even_later
#check shift_even_source
#print axioms shift_even_source
#print axioms other_lane_unique
#check shift_cancel
#print axioms shift_cancel
#check CancelAxis.orthogonal
#print axioms CancelAxis.orthogonal
#print axioms lift_pair_rows
#print axioms Brief.threshold_rows
#print axioms reindex_rows
#check HasFamilies.grid
#print axioms HasFamilies.grid
#print axioms Brief.cross_row
#print axioms Brief.cross_bound
#check Brief.diagonal_error
#print axioms Brief.diagonal_error
#print axioms gram_graphs
#print axioms packed_product_column
#check gram_totals
#print axioms gram_totals
#print axioms CancelAxis.scale
#check orthogonal_error
#print axioms orthogonal_error
#print axioms tree_select
#print axioms grid_sum
#print axioms grid_diag
#print axioms gram_bound
#check orthogonal_sum
#print axioms orthogonal_sum
#print axioms complement_exists
#print axioms flipAt_spec
#print axioms flipAt_defined
#print axioms flipAt_axis
#print axioms flipAt_mask
#check SuffixOnly.reveal
#print axioms SuffixOnly.reveal
#print axioms tree_height_short
#print axioms sum_endpoints
#print axioms total_close
#print axioms telescope_cancel
#print axioms telescope_rows
#print axioms MeanTree.sibling
#check MeanTree.telescope
#print axioms MeanTree.telescope
#print axioms sibling_graph
#print axioms reveal_separated
#check reveal_energy
#print axioms reveal_energy
#print axioms lane_range
#print axioms across_range
#print axioms lane_diff
#print axioms distance_range
#print axioms source_top
#print axioms source_inside
#print axioms shift_index_inj
#print axioms family_image
#check shift_family
#print axioms shift_family
#print axioms ShiftFamily.moved_def
#check ShiftFamily.separated
#print axioms ShiftFamily.separated
#check ShiftFamily.energy
#print axioms ShiftFamily.energy
#print Compared
#print laneSum
#print interior
#print plusSq
#print minusSq
#print NormIdentity
#print RevealFrame
#print MeanLE
#print fee
#print MoveCost
#print PayData
#print MotionFrame
#print dirP
#print dirN
#print spectralError
#check grid_chain
#print axioms grid_chain
#print axioms apart_add
#print axioms SuffixOnly.add
#print axioms Compared.add
#print axioms Compared.congr
#check Compared.bound
#print axioms Compared.bound
#print axioms two_total
#print axioms low_lane
#print axioms low_source
#print axioms low_distance
#print axioms two_columns
#print axioms four_groups
#print axioms lane_defined
#print axioms lane_bound
#print axioms ShiftFamily.at_code
#print axioms ShiftFamily.at_move
#print axioms ShiftFamily.same_move
#print axioms ShiftFamily.group_sum
#print axioms interior_size
#print axioms ShiftFamily.moved_total
#check ShiftFamily.total_compare
#print axioms ShiftFamily.total_compare
#print axioms square_graphs
#check shifted_diagonal
#print axioms shifted_diagonal
#check ShiftFamily.diagonal_compare
#print axioms ShiftFamily.diagonal_compare
#print axioms apart_reverse
#print axioms apart_pad
#check ShiftFamily.interior_energy
#print axioms ShiftFamily.interior_energy
#check vector_energy
#print axioms vector_energy
#check subfamily_energy
#print axioms subfamily_energy
#print axioms reversed_in
#print axioms reversed_inj
#print axioms Brief.reverse_append
#print axioms interior_partition
#print axioms interior_order
#check split_reveals
#print axioms split_reveals
#print axioms RevealFrame.subset
#print axioms RevealFrame.initial
#check RevealFrame.lane_norm
#print axioms RevealFrame.lane_norm
#check RevealFrame.interior_norm
#print axioms RevealFrame.interior_norm
#print axioms Compared.mean_le
#print axioms Compared.reverse
#print axioms MeanLE.add
#print axioms MeanLE.scale
#check MeanLE.weaken
#print axioms MeanLE.weaken
#check MeanLE.bound
#print axioms MeanLE.bound
#print axioms square_transfer
#print axioms shear_square
#print axioms flip_square
#print axioms full_square
#check shear_cost
#print axioms shear_cost
#check grid_test
#print axioms grid_test
#check flip_cost
#print axioms flip_cost
#print axioms pay_bounds
#print axioms le_of_balance
#print axioms PayData.transfer
#check PayData.shear
#print axioms PayData.shear
#check PayData.flip
#print axioms PayData.flip
#print axioms four_code
#print axioms quad_mean
#print axioms quad_total
#print axioms quad_vector
#print axioms lane_quad
#print axioms ShiftFamily.pull_eq
#print axioms four_add
#print axioms four_scale
#print axioms four_pos
#print axioms four_neg
#print axioms lane_payP
#print axioms lane_payN
#print axioms plus_quad
#check four_shears
#print axioms four_shears
#check four_boundary
#print axioms four_boundary
#print axioms RevealFrame.sibling_bound
#print axioms MotionFrame.shear_group
#print axioms MotionFrame.flip_group
#check MotionFrame.combined
#print axioms MotionFrame.combined
#check MotionFrame.pull_le
#print axioms MotionFrame.pull_le
#print axioms NormIdentity.upper
#print axioms NormIdentity.lower
#print axioms MotionFrame.lanes_le
#print axioms diag_positive
#print axioms MotionFrame.diagonal
#print axioms MotionFrame.full_diagonal
#check MotionFrame.full_energy
#print axioms MotionFrame.full_energy
#print axioms positive_residual
#print axioms signed_residual
#check telescope_residual
#print axioms telescope_residual
#print axioms MeanLE.allowance
#check MotionFrame.gap
#print axioms MotionFrame.gap
#print axioms payBound_short
#print axioms test_room
#print axioms motion_size
#print axioms pay_space
#check MeanTree.motion_frame
#print axioms MeanTree.motion_frame
#check spectral_gap
#print axioms spectral_gap
#print TestSupply
#print LazyStep
#print PreservesSquare
#print stepFee
#print varRoot
#print WalkRows
#print walkPrecision
#print walkLoss
#check TestSupply.grid
#print axioms TestSupply.grid
#print axioms TestSupply.restrict
#check arbitrary_supply
#print axioms arbitrary_supply
#print axioms gap_polynomial
#check gap_polynomial_bound
#print axioms gap_polynomial_bound
#print axioms residual_bound
#check spectral_error_bound
#print axioms spectral_error_bound
#check spectral_counting
#print axioms spectral_counting
#print axioms LazyStep.scale
#print axioms pair_l2
#print axioms pair_l2_join
#print axioms four_l2
#check eight_l2
#print axioms eight_l2
#print axioms four_const
#print axioms center_expand
#print axioms move_nonneg
#check lazy_drop
#print axioms lazy_drop
#check lazy_contract
#print axioms lazy_contract
#print axioms preserve_square
#print axioms shift_square
#print axioms flip_square_mean
#print axioms MeanTree.increase
#print axioms MeanLE.inflate
#check MeanTree.center
#print axioms MeanTree.center
#check lazy_contraction
#print axioms lazy_contraction
#print axioms center_cost_bound
#print axioms motion_cost_bound
#check step_error_bound
#print axioms step_error_bound
#print axioms positive_step
#check variance_step
#print axioms variance_step
#print axioms block_succ
#check decay_block
#print axioms decay_block
#check dyadic_decay
#print axioms dyadic_decay
#print axioms varRoot_graph
#print axioms variance_graphs
#print axioms variance_cap
#check variance_rows
#print axioms variance_rows
#print axioms WalkRows.root_bound
#check WalkRows.contract
#print axioms WalkRows.contract
#check WalkRows.decay
#print axioms WalkRows.decay
#print axioms standard_brief
#print axioms walk_precision_short
#print axioms n_le_fourth
#print axioms walk_error_bound
#check walk_error_at_precision
#print axioms walk_error_at_precision
#print axioms BothMeans.add
#print axioms BothMeans.change
#print axioms motion_mean
#check step_mean
#print axioms step_mean
#print axioms BothMeans.roots
#print axioms motion_cancel
#print axioms MeanTree.left_scale
#check mean_drift
#print axioms mean_drift
#print axioms var_short
#check walk_counting
#print axioms walk_counting
#print UniformPair
#print WalkTest
#print CoeffColumn
#print ColumnSpace
#print ColumnRoom
#print ColumnState
#print ColumnRun
#print axioms root_pospart
#print axioms square_mean_le
#print axioms linear_mean_le
#print axioms product_square
#print axioms product_mean_le
#print axioms mean_product_shift
#print axioms precision_room
#print axioms product_rate
#print axioms WalkRows.pair
#check mixed_product
#print axioms mixed_product
#print axioms Brief.repeat_low
#print axioms UniformPair.product
#check UniformPair.hits
#print axioms UniformPair.hits
#print axioms UniformPair.event
#print axioms FamilyTree.aggregate
#print axioms MeanLE.rescale
#print axioms label_tree
#print axioms label_budget
#check label_mixing
#print axioms label_mixing
#check intersection_mixing
#print axioms intersection_mixing
#print axioms WordField.walk_word_defined
#print axioms WordField.walk_word_range
#print axioms WordField.word_permutation
#check WordField.uniform_walk_words
#print axioms WordField.uniform_walk_words
#check short_field
#print axioms short_field
#print axioms Brief.pow_nat
#check walk_word_space
#print axioms walk_word_space
#check curve_mixing
#print axioms curve_mixing
#print axioms column_formula
#check PolySpace.column
#print axioms PolySpace.column
#print axioms column_ext
#check PolySpace.eval_ext
#print axioms PolySpace.eval_ext
#print axioms atColumn_defined
#print axioms columnState_defined
#print axioms ColumnSpace.point
#check ColumnSpace.pack
#print axioms ColumnSpace.pack
#check ColumnSpace.agree
#print axioms ColumnSpace.agree
#print axioms column_width_bound
#print axioms two_level_blocks
#print axioms column_blocks
#check column_setup
#print axioms column_setup
#check ColumnRoom.iterate
#print axioms ColumnRoom.iterate
#print axioms columnPair_defined
#print axioms ColumnSpace.pair
#print axioms ColumnSpace.pair_ext
#print axioms column_boundary_defined
#print axioms column_tail_defined
#print axioms small_run_defined
#check column_run_defined
#print axioms column_run_defined
#print axioms ColumnRoom.run_unique
#print axioms ColumnRoom.run_zero
#print axioms ColumnRoom.run_succ
#check ColumnRoom.simulate
#print axioms ColumnRoom.simulate
#print SameColumns
#print PairMatch
#print Respects
#print PointUpdate
#print LongIteration
#print Operand
#print DegreeRoom
#print MovePlan
#print pathOperand
#print ReadLanes
#print LetterMask
#print WordPaths
#print pathCount
#print axioms ColumnSpace.bit_sum
#print axioms ColumnSpace.capacity
#print axioms ColumnSpace.point_sum
#print axioms ColumnSpace.shifted_bit
#print axioms ColumnSpace.shift_top
#print axioms ColumnSpace.point_shift
#print axioms ColumnSpace.point_wrap
#print axioms ColumnSpace.same_self
#print axioms ColumnSpace.same_unique
#print axioms ColumnSpace.same_pointwise
#check ColumnSpace.same_sum
#print axioms ColumnSpace.same_sum
#check ColumnSpace.same_shift
#print axioms ColumnSpace.same_shift
#print axioms point_update_defined
#print axioms ColumnSpace.match_of_common
#print axioms ColumnSpace.match_unique
#check ColumnSpace.point_transition
#print axioms ColumnSpace.point_transition
#print axioms long_run_defined
#check ColumnRoom.transfer
#print axioms ColumnRoom.transfer
#print axioms digit_above
#print axioms xor_narrow
#print axioms double_le
#print axioms Operand.bound
#print axioms Operand.congr
#print axioms degree_room_defined
#print axioms next_degree
#print axioms ColumnRoom.capacity_step
#print axioms MovePlan.step_defined
#print axioms MovePlan.successor
#print axioms ColumnRoom.double_room
#print axioms MovePlan.respects
#check MovePlan.iterate
#print axioms MovePlan.iterate
#print axioms joined_image_defined
#print axioms joined_update_defined
#check indexed_run_defined
#print axioms indexed_run_defined
#print axioms distance_cases
#print axioms path_operand
#print axioms path_operand_defined
#print axioms path_operand_bounded
#print axioms path_operand_formula
#check path_plan
#print axioms path_plan
#print axioms read_lanes_defined
#print axioms parity_cases
#check read_lanes
#print axioms read_lanes
#print axioms load_lanes
#print axioms initial_lanes_defined
#print axioms initial_lanes
#print axioms word_move_defined
#print axioms path_trace_defined
#check LaneRuns.total
#print axioms LaneRuns.total
#print axioms LaneRuns.zero
#print axioms ColumnRoom.lanes
#print axioms binary_choice
#print axioms twice_bits
#print axioms shifted_bits
#print axioms unit_bit
#print axioms flip_bits
#print axioms xor_test
#print axioms dual_bit
#print axioms reverse_axis
#print axioms axis_coordinates
#check reverse_control
#print axioms reverse_control
#print axioms code_split
#check operand_hit
#print axioms operand_hit
#print axioms letter_value
#check read_move
#print axioms read_move
#print axioms ColumnRoom.trace_step
#print axioms trace_function
#check prescribed_walks
#print axioms prescribed_walks
#print axioms word_radix
#print axioms low_letter
#print axioms word_reduce
#print axioms word_tail
#print axioms WordPaths.reduce
#check WordPaths.first
#print axioms WordPaths.first
#print axioms brief_sixteen
#print axioms four_congr
#check letter_sum
#print axioms letter_sum
#print axioms WordPaths.count_defined
#print axioms WordPaths.count_zero
#check WordPaths.count_step
#print axioms WordPaths.count_step
#check WordPaths.test
#print axioms WordPaths.test
#print axioms letter_involution
#print axioms letter_reverse
#print axioms WordPaths.inverse
#check WordPaths.permutation
#print axioms WordPaths.permutation
#print axioms WordPaths.image
#check walk_mixing
#print axioms walk_mixing
#print ReverseSlots
#print CubeStages
#print Accepted
#print Projection
#print Projector
#print OneBlock
#print PairMix
#print ImageBound
#print unionLoss
#print densityLoss
#print DensityBudget
#print Projected
#print UpperImage
#print DensityData
#print axioms reduce_control
#print axioms reduce_mask
#check reduce_letter
#print axioms reduce_letter
#print axioms reduce_twice
#print axioms reverse_slots_defined
#print axioms reverse_index
#print axioms segment_bound
#check WordPaths.reverse_segment
#print axioms WordPaths.reverse_segment
#print axioms Earlier.shorten
#print axioms Earlier.copy
#check append_reverse
#print axioms append_reverse
#print axioms WordPaths.earlier
#print axioms CubeStages.cut
#print axioms CubeStages.length
#print axioms CubeStages.size
#print axioms CubeStages.nested
#check CubeStages.ratio
#print axioms CubeStages.ratio
#print axioms initial_size
#print axioms accepted_defined
#print axioms projection_defined
#check build_projector
#print axioms build_projector
#print axioms Projector.stage_range
#print axioms Projector.visible
#print axioms Projector.stage_agree
#print axioms Projector.accepted_agree
#print axioms Projector.extend
#print axioms Projector.label_space
#print axioms Projector.label_extend
#print axioms Projector.identity
#print axioms label_agree
#print axioms one_block_defined
#print axioms WordPaths.one_block
#print axioms Projector.last_block
#print axioms Projector.step
#check Projector.append_label
#print axioms Projector.append_label
#check Projector.total
#print axioms Projector.total
#check shrinking_projections
#print axioms shrinking_projections
#print axioms scaled_loss
#print axioms MeanTree.transfer
#print axioms MeanTree.to_estimate
#print axioms FamilyTree.transfer
#print axioms rate_product
#print axioms rate_change
#check common_intersection
#print axioms common_intersection
#print axioms section_walk_defined
#print axioms precision_floor
#print axioms walk_predicate
#print axioms pair_predicate
#check shared_mixing
#print axioms shared_mixing
#print axioms apart_complement
#print axioms Estimates.relabel
#print axioms Estimates.complement
#print axioms full_tree
#print axioms FamilyTree.complement
#print axioms complement_sum
#print axioms complement_rate
#check PairMix.marginal
#print axioms PairMix.marginal
#print axioms double_hit_defined
#check Brief.bonferroni
#print axioms Brief.bonferroni
#print axioms root_precision
#check root_union
#print axioms root_union
#print axioms TestSupply.rectangle
#print axioms RectangleTrees.row
#print axioms RectangleTrees.column
#print axioms RectangleTrees.roots
#print axioms moved_event_defined
#print axioms collide_defined
#print axioms Brief.linear_bound
#print axioms Brief.scale_bound
#print axioms ImageBound.moved
#check ImageBound.section_bound
#print axioms ImageBound.section_bound
#print axioms section_product
#print axioms empty_tree
#print axioms Estimates.miss
#check PairMix.collision
#print axioms PairMix.collision
#print axioms PairMix.all_marginals
#print axioms ImageBound.all_unions
#print axioms cancel_labels
#check ImageBound.sum_sections
#print axioms ImageBound.sum_sections
#print axioms high_force
#print axioms high_average
#check high_compare
#print axioms high_compare
#print axioms section_price
#check one_block_density
#print axioms one_block_density
#print axioms ProjectBound.sections
#print axioms DensityBudget.quadratic_fee
#print axioms DensityBudget.simplify
#check density_inequality
#print axioms density_inequality
#print axioms Estimates.low_cube
#print axioms SuffixOnly.low_cube
#check TestSupply.low_cube
#print axioms TestSupply.low_cube
#print axioms apart_scale
#print axioms Estimates.enlarge
#check TestSupply.enlarge
#print axioms TestSupply.enlarge
#print axioms CubeStages.bits
#print axioms Projector.projected_defined
#check Projector.project_bound
#print axioms Projector.project_bound
#print axioms DensityData.local_supply
#print axioms DensityData.local_precision
#check DensityData.density_step
#print axioms DensityData.density_step
#print Compression
#print IntervalStatement
#print PigeonScale
#print axioms part_start_defined
#print axioms part_start_bound
#print axioms part_start_formula
#print axioms part_end
#print axioms part_fit
#print axioms part_small
#print axioms parts_sum
#print axioms parts_cover
#print axioms Compression.pre
#print axioms book_fit
#print axioms Projector.book
#print axioms IntervalBook.read
#print axioms short_union_root
#print axioms interval_cover
#print axioms Projector.parts_defined
#print axioms IntervalBook.parts
#print axioms error_next
#print axioms error_fits
#print axioms root_floor
#print axioms threshold_fits
#print axioms add_child_prices
#print axioms interval_statement_defined
#print axioms Compression.single
#print axioms root_allowance
#print axioms IntervalFrame.cheap
#print axioms IntervalFrame.unit_allowance
#print axioms IntervalFrame.thin
#print axioms IntervalFrame.base
#print axioms IntervalFrame.cube_multiple
#print axioms IntervalFrame.partition
#print axioms IntervalFrame.lower_upper
#print axioms IntervalFrame.child
#print axioms IntervalFrame.advance
#check IntervalFrame.interval_induction
#print axioms IntervalFrame.interval_induction
#print axioms IntervalFrame.start_image
#check IntervalFrame.conclusion
#print axioms IntervalFrame.conclusion
#check PigeonScale.bound
#print axioms PigeonScale.bound
#check pigeon_radix
#print axioms pigeon_radix
#print axioms pigeon_round
#print axioms radix_small
#print axioms fee_plus
#print axioms fee_times
#print axioms radix_height
#print axioms radix_loss
#print axioms radix_depth
#print axioms radix_budget
#check pigeon_instance
#print axioms pigeon_instance
#print axioms compression_precision
#print axioms compression_error
#check weak_pigeonhole
#print axioms weak_pigeonhole
#check no_nine_into_eight
#print axioms no_nine_into_eight
#print axioms bounded_pick
#check relational_compression
#print axioms relational_compression
#check relational_weak_pigeonhole
#print axioms relational_weak_pigeonhole
#print PurePower
#print PriorPart
#print PrimeStep
#print Wrapped
#print TopRow
#print FirstRow
#print Transport
#print Route
#print GapRoute
#print primeBoundFormula
#print primeBoundSentence
#print pigeonFormula
#print pigeonSentence
#print doublePigeon
#print axioms congruent_product
#print axioms mul_reduce_left
#print axioms reverse_residue
#check prime_inverse
#print axioms prime_inverse
#check prime_product
#print axioms prime_product
#print axioms greatest_below
#print axioms pure_one
#print axioms PurePower.dvd
#print axioms PurePower.factor
#print axioms PurePower.peel
#print axioms prime_dvd_prime
#print axioms PurePower.step
#print axioms cancel_divisor
#check PurePower.chain
#print axioms PurePower.chain
#check PurePower.remove
#print axioms PurePower.remove
#print axioms PurePower.combine
#print axioms PurePower.grow
#print axioms prior_exists
#print axioms PriorPart.unique
#print axioms PriorPart.avoids
#print axioms prior_extend
#print axioms prior_before
#print axioms strip_prime
#print axioms positive_factor
#check prime_cross
#print axioms prime_cross
#check step_cover
#print axioms step_cover
#print axioms log_product_low
#print axioms log_product_high
#check slot_cover
#print axioms slot_cover
#print axioms PrimeStep.end_le
#print axioms PrimeStep.slot_bound
#print axioms PrimeStep.ordered
#check prime_slot_injective
#print axioms prime_slot_injective
#print axioms divisor_offset
#print axioms difference_pos
#check wrap_exists
#print axioms wrap_exists
#check Wrapped.unique
#print axioms Wrapped.unique
#print axioms top_defined
#print axioms first_defined
#print axioms marked_defined
#check first_row
#print axioms first_row
#print axioms FirstRow.unique
#print axioms prime_code
#print axioms PrimeCode.unique
#print axioms prior_defined
#print axioms prime_step_defined
#print axioms transport_defined
#print axioms stripe_lt
#print axioms stripe_unique
#print axioms carried_bound
#print axioms dist_index
#check transport_exists
#print axioms transport_exists
#check transport_unique
#print axioms transport_unique
#print axioms route_defined
#print axioms MarkCode.lt
#print axioms MarkCode.unique
#check route_unique
#print axioms route_unique
#check route_exists
#print axioms route_exists
#print axioms six_two
#print axioms gap_positive
#check gap_capacity
#print axioms gap_capacity
#print axioms row_room
#print axioms row_high
#print axioms split_input
#check gap_route_defined
#print axioms gap_route_defined
#check gap_route_total
#print axioms gap_route_total
#check gap_route_disjoint
#print axioms gap_route_disjoint
#check prime_gap_compression
#print axioms prime_gap_compression
#check prime_above_six
#print axioms prime_above_six
#check primes_in_every_model
#print axioms primes_in_every_model
#check all_models_primes
#print axioms all_models_primes
#check primes_target
#print axioms primes_target
#check unbounded_primes_idelta0
#print axioms unbounded_primes_idelta0
#check primes_explicit
#print axioms primes_explicit
#check models_pigeonSentence_iff
#print axioms models_pigeonSentence_iff
#print axioms pigeon_provable
#check pigeon_idelta0
#print axioms pigeon_idelta0
#check double_pigeonhole_idelta0
#print axioms double_pigeonhole_idelta0
#check primes_expanded
#print axioms primes_expanded
#check models_primeBound_iff
#print axioms models_primeBound_iff
#check prime_bound_idelta0
#print axioms prime_bound_idelta0

-- Lagrange's four-square theorem
#print axioms FourSquares.hyperbola_unique
#print axioms FourSquares.six_into_five
#print axioms FourSquares.minus_one
#print axioms FourSquares.shifted_euler
#print axioms FourSquares.Rep.mul
#print axioms FourSquares.nearest
#print axioms FourSquares.rounded_product
#print axioms FourSquares.window_strict
#print axioms FourSquares.descend
#print axioms FourSquares.remove_multiplier
#print axioms FourSquares.first_multiple
#print axioms FourSquares.prime_rep
#print axioms FourSquares.all_rep
#check four_squares_in_every_model
#print axioms four_squares_in_every_model
#check four_squares_bounded_idelta0
#print axioms four_squares_bounded_idelta0
#check four_squares_idelta0
#print axioms four_squares_idelta0

-- Relativized language and first-order schemas.
#print Relativized.theory
#print Relativized.scheme
#print Relativized.doubling
#print Relativized.quantitative
#print Relativized.shortPigeonhole
#check @Relativized.models_theory_iff
#check @Relativized.provable_iff
#check @Relativized.doubling_iff
#check @Relativized.quantitative_iff
#check @Relativized.missed_update
#check @Relativized.message_missing
#check @Relativized.short_iteration
#check @Relativized.poly_correct
#check @Relativized.models_shortPigeonhole_iff
#check @Relativized.short_collision
#check @Relativized.update_provable
#check @Relativized.message_provable
#check @Relativized.iteration_provable
#check @Relativized.comprehension_provable
#check @Relativized.poly_provable
#check @Relativized.short_pigeonhole_provable
#print axioms Relativized.lift_bounded
#print axioms Relativized.succ_induction
#print axioms Relativized.least_number
#print axioms Relativized.models_theory_iff
#print axioms Relativized.provable_iff
#print axioms Relativized.models_doubling
#print axioms Relativized.models_quantitative
#print axioms Relativized.doubling_iff
#print axioms Relativized.quantitative_iff
#print axioms Relativized.FunctionGraph.bind
#print axioms Relativized.FunctionGraph.subst
#print axioms Relativized.FunctionGraph.comp
#print axioms Relativized.trace_exists
#print axioms Relativized.trace_agrees
#print axioms Relativized.trace_shift
#print axioms Relativized.path_trace
#print axioms Relativized.represent_prefix
#print axioms Relativized.avoids_total
#print axioms Relativized.not_updates
#print axioms Relativized.missed_update
#print axioms Relativized.graph_misses
#print axioms Relativized.first_gap_exists
#print axioms Relativized.message_missing
#print axioms Relativized.models_updateSentence_iff
#print axioms Relativized.update_provable
#print axioms Relativized.message_bounded
#print axioms Relativized.eval_messageFormula
#print axioms Relativized.models_messageSentence_iff
#print axioms Relativized.message_provable
#print axioms Relativized.block_run_exists
#print axioms Relativized.one_block
#print axioms Relativized.compose_iteration
#print axioms Relativized.iterGraph_definable
#print axioms Relativized.short_iteration
#print axioms Relativized.iteration_bounded
#print axioms Relativized.eval_iterationFormula
#print axioms Relativized.models_iterationSentence_iff
#print axioms Relativized.iteration_provable
#print axioms Relativized.pack_words
#print axioms Relativized.bit_comprehension
#print axioms Relativized.row_word
#print axioms Relativized.models_comprehensionSentence_iff
#print axioms Relativized.comprehension_provable
#print axioms Relativized.count_total
#print axioms Relativized.count_bound
#print axioms Relativized.count_recurrence
#print axioms Relativized.column_total
#print axioms Relativized.column_next
#print axioms Relativized.carry_total
#print axioms Relativized.low_word_exists
#print axioms Relativized.readout_exists
#print axioms Relativized.readout_add
#print axioms Relativized.readout_unique
#print axioms Relativized.prefix_bound
#print axioms Relativized.short_sum
#print axioms Relativized.eval_expose
#print axioms Relativized.expose_bounded
#print axioms Relativized.column_uniform
#print axioms Relativized.sum_bounded
#print axioms Relativized.eval_sumFormula
#print axioms Relativized.sum_uniform
#print axioms Relativized.poly_bounded
#print axioms Relativized.eval_polyFormula
#print axioms Relativized.poly_uniform
#print axioms Relativized.poly_correct
#print axioms Relativized.models_polySentence_iff
#print axioms Relativized.poly_provable
#print axioms Relativized.hitBit_bounded
#print axioms Relativized.eval_hitBit
#print axioms Relativized.census_defined
#print axioms Relativized.census_prefix
#print axioms Relativized.census_endpoints
#print axioms Relativized.census_step
#print axioms Relativized.census_bound
#print axioms Relativized.short_collision
#print axioms Relativized.models_shortPigeonhole_iff
#print axioms Relativized.short_pigeonhole_provable

-- Conditional reductions to the existing arithmetic statements.
#check @Relativized.eliminate_oracle
#print axioms Relativized.eliminate_oracle
#check @Relativized.scheme_of_definable
#print axioms Relativized.scheme_of_definable
#check @Relativized.interpret
#print axioms Relativized.interpret
#check @Relativized.conservative
#print axioms Relativized.conservative
#check @Relativized.conservative_idelta0
#print axioms Relativized.conservative_idelta0
#check @Relativized.relational_of_quantitative
#print axioms Relativized.relational_of_quantitative
#check @Relativized.pigeon_idelta0_of_quantitative
#print axioms Relativized.pigeon_idelta0_of_quantitative
#check @Relativized.double_pigeonhole_idelta0_of_doubling
#print axioms Relativized.double_pigeonhole_idelta0_of_doubling
#check @Relativized.weak_pigeonhole_of_quantitative
#print axioms Relativized.weak_pigeonhole_of_quantitative
#check @Relativized.doubling_of_quantitative_one
#print axioms Relativized.doubling_of_quantitative_one
#check @Relativized.pigeon_schema_of_quantitative
#print axioms Relativized.pigeon_schema_of_quantitative

-- Unrestricted relativized WPHP and arithmetic recovery.
#check @Relativized.Proof.uniform_counting
#check @Relativized.Proof.bounded_pick
#check @Relativized.Proof.weak_pigeonhole
#check @Relativized.Proof.relational_weak_pigeonhole
#check @Relativized.Proof.iff_defined
#check @Relativized.oracle_bound
#check @Relativized.oracle_collision
#check @Relativized.doubling_provable
#check @Relativized.quantitative_provable
#check @Relativized.recovered_pigeon_idelta0
#check @Relativized.recovered_double_pigeonhole_idelta0
#check @Relativized.recovered_weak_pigeonhole
#print axioms Relativized.oracle_bound
#print axioms Relativized.oracle_collision
#print axioms Relativized.doubling_provable
#print axioms Relativized.quantitative_provable
#print axioms Relativized.recovered_pigeon_idelta0
#print axioms Relativized.recovered_double_pigeonhole_idelta0
#print axioms Relativized.recovered_weak_pigeonhole
#print axioms Relativized.FunctionGraph.of_iff

-- Sums
#print axioms Relativized.Proof.Running.restrict
#print axioms Relativized.Proof.Running.sums
#print axioms Relativized.Proof.Sums.congr
#print axioms Relativized.Proof.Sums.mono
#print axioms Relativized.Proof.Sums.unique
#print axioms Relativized.Proof.Sums.add
#print axioms Relativized.Proof.Sums.scale
#print axioms Relativized.Proof.sum_constant
#print axioms Relativized.Proof.sum_zero
#print axioms Relativized.Proof.Sums.bound
#print axioms Relativized.Proof.sum_append
#print axioms Relativized.Proof.family_formula
#print axioms Relativized.Proof.model_sum
#print axioms Relativized.Proof.uniform_sums
#print axioms Relativized.Proof.sum_exists
#print axioms Relativized.Proof.sum_cauchy
#print axioms Relativized.Proof.DoubleSum.unique
#print axioms Relativized.Proof.cutoff_step
#print axioms Relativized.Proof.short_lt
#print axioms Relativized.Proof.subtotal_lt
#print axioms Relativized.Proof.double_exists
#print axioms Relativized.Proof.DoubleSum.swap
#print axioms Relativized.Proof.sum_single
#print axioms Relativized.Proof.sum_fibers
#print axioms Relativized.Proof.sum_reindex
#print axioms Relativized.Proof.Running.mono
#print axioms Relativized.Proof.Sums.entry_le
#print axioms Relativized.Proof.sum_union
#print axioms Relativized.Proof.avoid

-- Trees
#print axioms Relativized.Proof.iff_defined
#print axioms Relativized.Proof.children
#print axioms Relativized.Proof.GapTree.root
#print axioms Relativized.Proof.sum_gap
#print axioms Relativized.Proof.forest_leaf
#print axioms Relativized.Proof.GapTree.mask
#print axioms Relativized.Proof.GapTree.add
#print axioms Relativized.Proof.combination
#print axioms Relativized.Proof.masked_leaf
#print axioms Relativized.Proof.level_exists
#print axioms Relativized.Proof.level_graph
#print axioms Relativized.Proof.level_pow
#print axioms Relativized.Proof.level_spec
#print axioms Relativized.Proof.level_eq
#print axioms Relativized.Proof.level_left
#print axioms Relativized.Proof.level_right
#print axioms Relativized.Proof.level_div
#print axioms Relativized.Proof.Running.interval
#print axioms Relativized.Proof.Running.mass_split
#print axioms Relativized.Proof.node_defined
#print axioms Relativized.Proof.node_limit
#print axioms Relativized.Proof.node_bound
#print axioms Relativized.Proof.node_leaf
#print axioms Relativized.Proof.node_root
#print axioms Relativized.Proof.node_step
#print axioms Relativized.Proof.exact_tree
#print axioms Relativized.Proof.xor_exists
#print axioms Relativized.Proof.xor_graph
#print axioms Relativized.Proof.xor_spec
#print axioms Relativized.Proof.digit_succ
#print axioms Relativized.Proof.digit_low
#print axioms Relativized.Proof.xor_parent
#print axioms Relativized.Proof.xor_low
#print axioms Relativized.Proof.xor_range
#print axioms Relativized.Proof.xor_children
#print axioms Relativized.Proof.xor_tree_mask
#print axioms Relativized.Proof.xor_bits
#print axioms Relativized.Proof.xor_leaf
#print axioms Relativized.Proof.xor_discrepancy
#print axioms Relativized.Proof.flag_spec
#print axioms Relativized.Proof.flag_defined
#print axioms Relativized.Proof.seed_trees
#print axioms Relativized.Proof.bit_flip
#print axioms Relativized.Proof.word_ext
#print axioms Relativized.Proof.xor_difference
#print axioms Relativized.Proof.mask_exists
#print axioms Relativized.Proof.mask_graph
#print axioms Relativized.Proof.interleave_spec
#print axioms Relativized.Proof.interleave_iff
#print axioms Relativized.Proof.subcube_bijection
#print axioms Relativized.Proof.subcube_discrepancy
#print axioms Relativized.Proof.CountRoom.pos
#print axioms Relativized.Proof.CountRoom.bit
#print axioms Relativized.Proof.bit_defined
#print axioms Relativized.Proof.count_exists
#print axioms Relativized.Proof.CountOf.unique
#print axioms Relativized.Proof.count_none
#print axioms Relativized.Proof.count_image
#print axioms Relativized.Proof.subcube_count
#print axioms Relativized.Proof.count_cover
#print axioms Relativized.Proof.avoid_cover

-- Designs
#print axioms Relativized.Proof.slot_pack
#print axioms Relativized.Proof.mask_ranks
#print axioms Relativized.Proof.MaskRank.bound
#print axioms Relativized.Proof.MaskRank.strict
#print axioms Relativized.Proof.MaskRank.injective
#print axioms Relativized.Proof.MaskRank.surjective
#print axioms Relativized.Proof.fill_word
#print axioms Relativized.Proof.unfill_word
#print axioms Relativized.Proof.completion_count
#print axioms Relativized.Proof.forbidden_count
#print axioms Relativized.Proof.disagreement_count
#print axioms Relativized.Proof.few_agreements
#print axioms Relativized.Proof.Separated.push
#print axioms Relativized.Proof.greedy_list
#print axioms Relativized.Proof.first_separated
#print axioms Relativized.Proof.graph_eq
#print axioms Relativized.Proof.graph_design
#print axioms Relativized.Proof.first_design_explicit
#print axioms Relativized.Proof.ceiling_spec
#print axioms Relativized.Proof.standard_power
#print axioms Relativized.Proof.cube_lengths
#print axioms Relativized.Proof.quarter_bounds
#print axioms Relativized.Proof.first_table
#print axioms Relativized.Proof.agreement_cost
#print axioms Relativized.Proof.first_room
#print axioms Relativized.Proof.first_list_bound
#print axioms Relativized.Proof.scaled_length
#print axioms Relativized.Proof.first_at_ceiling
#print axioms Relativized.Proof.first_floor
#print axioms Relativized.Proof.first_threshold
#print axioms Relativized.Proof.first_design

-- Schedules
#print axioms Relativized.Proof.symbol_bounded
#print axioms Relativized.Proof.agreeBit_bounded
#print axioms Relativized.Proof.drop_le
#print axioms Relativized.Proof.slot_le
#print axioms Relativized.Proof.eval_dropFormula
#print axioms Relativized.Proof.eval_symbolFormula
#print axioms Relativized.Proof.eval_equalSymbol
#print axioms Relativized.Proof.eval_agreeBit
#print axioms Relativized.Proof.prefix_agree
#print axioms Relativized.Proof.counted_iff
#print axioms Relativized.Proof.agreement_bounded
#print axioms Relativized.Proof.eval_agreementFormula
#print axioms Relativized.Proof.list_bounded
#print axioms Relativized.Proof.eval_listFormula
#print axioms Relativized.Proof.list_definable
#print axioms Relativized.Proof.common_iff_agree
#print axioms Relativized.Proof.list_iff_design
#print axioms Relativized.Proof.chosen_bounded
#print axioms Relativized.Proof.eval_chosenFormula
#print axioms Relativized.Proof.Chosen.unique
#print axioms Relativized.Proof.Chosen.design
#print axioms Relativized.Proof.choose_design
#print axioms Relativized.Proof.initial_pass

-- CubicDesign
#print axioms Relativized.Proof.WordField.factor_step
#print axioms Relativized.Proof.factor_step
#print axioms Relativized.Proof.lin_factor
#print axioms Relativized.Proof.quad_factor
#print axioms Relativized.Proof.cubic_factor
#print axioms Relativized.Proof.cancel_slope
#print axioms Relativized.Proof.lin_unique
#print axioms Relativized.Proof.quad_unique
#print axioms Relativized.Proof.cubic_unique
#print axioms Relativized.Proof.MaskRank.reflect
#print axioms Relativized.Proof.four_hits
#print axioms Relativized.Proof.from_digits
#print axioms Relativized.Proof.cubic_row_unique
#print axioms Relativized.Proof.horner_bound
#print axioms Relativized.Proof.cubic_range
#print axioms Relativized.Proof.integer_design
#print axioms Relativized.Proof.times_le
#print axioms Relativized.Proof.cubic_radix
#print axioms Relativized.Proof.cubic_length
#print axioms Relativized.Proof.cubic_seed
#print axioms Relativized.Proof.second_design

-- Predictors
#print axioms Relativized.Proof.hybrid_zero
#print axioms Relativized.Proof.hybrid_full
#print axioms Relativized.Proof.restricted_unique
#print axioms Relativized.Proof.output_bit
#print axioms Relativized.Proof.hybrid_unique
#print axioms Relativized.Proof.seed_test_zero
#print axioms Relativized.Proof.hybrid_trees
#print axioms Relativized.Proof.HybridTrees.start
#print axioms Relativized.Proof.InitialPass.hybrids
#print axioms Relativized.Proof.times_exact
#print axioms Relativized.Proof.cancel_leaves
#print axioms Relativized.Proof.scaled_discrepancy
#print axioms Relativized.Proof.masked_count
#print axioms Relativized.Proof.exact_local_gap
#print axioms Relativized.Proof.HybridTrees.failure
#print axioms Relativized.Proof.first_extra_cutoff
#print axioms Relativized.Proof.Design.earlier
#print axioms Relativized.Proof.force_exists
#print axioms Relativized.Proof.hybrid_force
#print axioms Relativized.Proof.seed_test_split
#print axioms Relativized.Proof.first_hybrid_pass
#print axioms Relativized.Proof.digit_same
#print axioms Relativized.Proof.overlap_unique
#print axioms Relativized.Proof.OverlapMask.small
#print axioms Relativized.Proof.address_unique
#print axioms Relativized.Proof.Address.read
#print axioms Relativized.Proof.Address.earlier
#print axioms Relativized.Proof.pack_entries
#print axioms Relativized.Proof.pack_overlap_tables
#print axioms Relativized.Proof.Reproduces.test
#print axioms Relativized.Proof.insert_input
#print axioms Relativized.Proof.Slice.inputs
#print axioms Relativized.Proof.Slice.count
#print axioms Relativized.Proof.select_sum
#print axioms Relativized.Proof.signed_gap
#print axioms Relativized.Proof.Slice.advantage
#print axioms Relativized.Proof.WitnessFixing.sample
#print axioms Relativized.Proof.BadSlice.tables
#print axioms Relativized.Proof.join_lt
#print axioms Relativized.Proof.predictor_code
#print axioms Relativized.Proof.BadSlice.predict

-- Passes
#print axioms Relativized.Proof.roots_defined
#print axioms Relativized.Proof.HybridTrees.estimates
#print axioms Relativized.Proof.first_table_power
#print axioms Relativized.Proof.predictor_size
#print axioms Relativized.Proof.first_predictor_pass
#print axioms Relativized.Proof.times_average
#print axioms Relativized.Proof.doubled_gap
#print axioms Relativized.Proof.approximate_root
#print axioms Relativized.Proof.cancel_approximate
#print axioms Relativized.Proof.approximate_local
#print axioms Relativized.Proof.approximate_sample
#print axioms Relativized.Proof.repaired_defined
#print axioms Relativized.Proof.SeedOracle.hybrids
#print axioms Relativized.Proof.ApproxRows.estimates
#print axioms Relativized.Proof.second_predictor_pass
#print axioms Relativized.Proof.read_one_iff
#print axioms Relativized.Proof.read_code_iff
#print axioms Relativized.Proof.single_decoder_total
#print axioms Relativized.Proof.single_decoder_graph
#print axioms Relativized.Proof.LocalRecovery.shared
#print axioms Relativized.Proof.LocalRecovery.reconstruct
#print axioms Relativized.Proof.Coding.hard
#print axioms Relativized.Proof.padded_unique
#print axioms Relativized.Proof.padded_spec
#print axioms Relativized.Proof.node_leaf_word
#print axioms Relativized.Proof.shift_index
#print axioms Relativized.Proof.node_force
#print axioms Relativized.Proof.node_children
#print axioms Relativized.Proof.row_hard
#print axioms Relativized.Proof.Estimates.tree
#print axioms Relativized.Proof.row_tree_defined
#print axioms Relativized.Proof.batch_trees
#print axioms Relativized.Proof.batch_output_defined
#print axioms Relativized.Proof.CodingFor.source
#print axioms Relativized.Proof.first_seed_oracle
#print axioms Relativized.Proof.precision_budget
#print axioms Relativized.Proof.precision_space
#print axioms Relativized.Proof.two_pass_counting

-- Hardness
#print axioms Relativized.Proof.CodingFor.shrink
#print axioms Relativized.Proof.output_power
#print axioms Relativized.Proof.batch_size
#print axioms Relativized.Proof.full_size
#print axioms Relativized.Proof.four_bits
#print axioms Relativized.Proof.six_sizes
#print axioms Relativized.Proof.section_six
#print axioms Relativized.Proof.message_power
#print axioms Relativized.Proof.locations_bound
#print axioms Relativized.Proof.message_space
#print axioms Relativized.Proof.message_locations
#print axioms Relativized.Proof.rate_to_count
#print axioms Relativized.Proof.rate_to_total
#print axioms Relativized.Proof.Advantage.lower
#print axioms Relativized.Proof.PointCode.coding
#print axioms Relativized.Proof.section_six_from_pointwise
#print axioms Relativized.Proof.branch_children
#print axioms Relativized.Proof.branch_level
#print axioms Relativized.Proof.branch_range
#print axioms Relativized.Proof.branch_inside
#print axioms Relativized.Proof.branch_leaf
#print axioms Relativized.Proof.SeedRow.subtree
#print axioms Relativized.Proof.estimates_oracle
#print axioms Relativized.Proof.section_six_uniform

-- Fields
#print axioms Relativized.Proof.order_induction
#print axioms Relativized.Proof.pool_single
#print axioms Relativized.Proof.pool_union
#print axioms Relativized.Proof.certified_iff
#print axioms Relativized.Proof.Stored.union
#print axioms Relativized.Proof.Stored.single
#print axioms Relativized.Proof.Supports.union
#print axioms Relativized.Proof.Supports.append
#print axioms Relativized.Proof.Certified.reason
#print axioms Relativized.Proof.Certified.weaken
#print axioms Relativized.Proof.field_add_defined
#print axioms Relativized.Proof.field_add_spec
#print axioms Relativized.Proof.digit_mod_field
#print axioms Relativized.Proof.digit_div_field
#print axioms Relativized.Proof.field_add_coords
#print axioms Relativized.Proof.rule_at
#print axioms Relativized.Proof.product_positive
#print axioms Relativized.Proof.pair_fits
#print axioms Relativized.Proof.claim_fits
#print axioms Relativized.Proof.half_below
#print axioms Relativized.Proof.above_two
#print axioms Relativized.Proof.subproducts_unique
#print axioms Relativized.Proof.product_unique
#print axioms Relativized.Proof.certificate_unit
#print axioms Relativized.Proof.certificate_five
#print axioms Relativized.Proof.five_calls_fit
#print axioms Relativized.Proof.recombine_small
#print axioms Relativized.Proof.extend_products
#print axioms Relativized.Proof.one_bit_product
#print axioms Relativized.Proof.product_total
#print axioms Relativized.Proof.answer_unique
#print axioms Relativized.Proof.product_graph
#print axioms Relativized.Proof.HasProducts.read
#print axioms Relativized.Proof.product_base
#print axioms Relativized.Proof.product_step
#print axioms Relativized.Proof.WordRange.equations_iff
#print axioms Relativized.Proof.coordinates_injective
#print axioms Relativized.Proof.coordinates_surjective
#print axioms Relativized.Proof.coordinates_mark
#print axioms Relativized.Proof.WordRange.quadratic
#print axioms Relativized.Proof.HasProducts.range
#print axioms Relativized.Proof.is_bit
#print axioms Relativized.Proof.add_bit
#print axioms Relativized.Proof.equal_bits_add
#print axioms Relativized.Proof.base_equations
#print axioms Relativized.Proof.products_within
#print axioms Relativized.Proof.tower_laws
#print axioms Relativized.Proof.records_fit
#print axioms Relativized.Proof.tower_at
#print axioms Relativized.Proof.binary_field
#print axioms Relativized.Proof.WordField.algebra
#print axioms Relativized.Proof.WordField.cancel
#print axioms Relativized.Proof.WordField.inverse_unique
#print axioms Relativized.Proof.WordField.inv_iff
#print axioms Relativized.Proof.WordField.inv_lt
#print axioms Relativized.Proof.WordField.mul_inv

-- Polynomials
#print axioms Relativized.Proof.certificate_size
#print axioms Relativized.Proof.decoder_field
#print axioms Relativized.Proof.WordField.horner_exists
#print axioms Relativized.Proof.WordField.horner_unique
#print axioms Relativized.Proof.WordField.evaluate_unique
#print axioms Relativized.Proof.quotient_pack
#print axioms Relativized.Proof.WordField.synthetic
#print axioms Relativized.Proof.WordField.quotient_different
#print axioms Relativized.Proof.WordField.quotient_common
#print axioms Relativized.Proof.WordField.common_reduction
#print axioms Relativized.Proof.slot_replace
#print axioms Relativized.Proof.WordField.root_cover
#print axioms Relativized.Proof.count_singleton
#print axioms Relativized.Proof.WordField.polynomial_agreement

-- Grid
#print axioms Relativized.Proof.grid_exists
#print axioms Relativized.Proof.grid_capacity
#print axioms Relativized.Proof.grid_vector_bits
#print axioms Relativized.Proof.decoder_scale
#print axioms Relativized.Proof.DecoderScale.field_short
#print axioms Relativized.Proof.DecoderScale.grid_small
#print axioms Relativized.Proof.DecoderScale.degree_small
#print axioms Relativized.Proof.DecoderScale.degree_short
#print axioms Relativized.Proof.DecoderScale.key_small
#print axioms Relativized.Proof.DecoderScale.sample_short
#print axioms Relativized.Proof.DecoderScale.input_width
#print axioms Relativized.Proof.DecoderScale.agreement
#print axioms Relativized.Proof.decoder_polynomials

-- CharacterSums
#print axioms Relativized.Proof.WordField.solve_mul
#print axioms Relativized.Proof.WordField.char_defined
#print axioms Relativized.Proof.WordField.char_linear
#print axioms Relativized.Proof.WordField.char_equal
#print axioms Relativized.Proof.WordField.character_balance
#print axioms Relativized.Proof.count_tail
#print axioms Relativized.Proof.WordField.character_row

-- Curves
#print axioms Relativized.Proof.WordField.curve_lt
#print axioms Relativized.Proof.WordField.add_right_iff
#print axioms Relativized.Proof.WordField.curve_line
#print axioms Relativized.Proof.WordField.curve_one_point
#print axioms Relativized.Proof.WordField.eliminate_first
#print axioms Relativized.Proof.WordField.curve_two_points
#print axioms Relativized.Proof.slot_pair
#print axioms Relativized.Proof.pair_unique
#print axioms Relativized.Proof.WordField.curve_value
#print axioms Relativized.Proof.WordField.vector_one_point
#print axioms Relativized.Proof.WordField.vector_two_points
#print axioms Relativized.Proof.PermutationGraph.transfer
#print axioms Relativized.Proof.pair_outputs
#print axioms Relativized.Proof.WordField.curve_permutation
#print axioms Relativized.Proof.WordField.anchor_permutation
#print axioms Relativized.Proof.WordField.scale_forward
#print axioms Relativized.Proof.WordField.scale_backward
#print axioms Relativized.Proof.WordField.mul_ne_zero
#print axioms Relativized.Proof.WordField.rescale_permutation
#print axioms Relativized.Proof.WordField.curve_rescale
#print axioms Relativized.Proof.WordField.rescale_on_curve
#print axioms Relativized.Proof.WordField.weights_exist
#print axioms Relativized.Proof.WordField.weights_nonzero
#print axioms Relativized.Proof.WordField.reverse_step
#print axioms Relativized.Proof.WordField.substitution_permutation
#print axioms Relativized.Proof.WordField.weighted_step
#print axioms Relativized.Proof.WordField.weighted_trace
#print axioms Relativized.Proof.WordField.substitute_evaluation
#print axioms Relativized.Proof.test_point_lt
#print axioms Relativized.Proof.test_point_pos
#print axioms Relativized.Proof.test_pair
#print axioms Relativized.Proof.WordField.change_permutation
#print axioms Relativized.Proof.WordField.event_change
#print axioms Relativized.Proof.WordField.event_count_change
#print axioms Relativized.Proof.WordField.score_change
#print axioms Relativized.Proof.WordField.competitor_change

-- Candidates
#print axioms Relativized.Proof.count_bit_bound
#print axioms Relativized.Proof.fix_middle
#print axioms Relativized.Proof.count_family
#print axioms Relativized.Proof.wins_graph
#print axioms Relativized.Proof.wins_formula
#print axioms Relativized.Proof.unpack_four
#print axioms Relativized.Proof.WordField.score_formula
#print axioms Relativized.Proof.WordField.check_anchor_formula
#print axioms Relativized.Proof.WordField.candidate_formula
#print axioms Relativized.Proof.WordField.candidate_correct
#print axioms Relativized.Proof.WordField.failed_test_defined
#print axioms Relativized.Proof.WordField.failure_formula
#print axioms Relativized.Proof.WordField.curve_zero
#print axioms Relativized.Proof.WordField.restriction_at_zero

-- Analysis
#print axioms Relativized.Proof.WordField.character_correlation
#print axioms Relativized.Proof.DecoderScale.correlation
#print axioms Relativized.Proof.WordField.locate_test
#print axioms Relativized.Proof.WordField.locate_failure
#print axioms Relativized.Proof.WordField.curve_recovery
#print axioms Relativized.Proof.DecoderScale.test_short
#print axioms Relativized.Proof.DecoderScale.point_code
#print axioms Relativized.Proof.CurveInputs.coding
#print axioms Relativized.Proof.section_six_from_curves

-- Restrictions
#print axioms Relativized.Proof.WordField.add_zero
#print axioms Relativized.Proof.WordField.zero_add
#print axioms Relativized.Proof.WordField.add_self
#print axioms Relativized.Proof.WordField.mul_zero
#print axioms Relativized.Proof.WordField.zero_mul
#print axioms Relativized.Proof.WordField.mul_one
#print axioms Relativized.Proof.WordField.one_mul
#print axioms Relativized.Proof.WordField.times_comm
#print axioms Relativized.Proof.WordField.distribute
#print axioms Relativized.Proof.WordField.associate
#print axioms Relativized.Proof.WordField.add_swap
#print axioms Relativized.Proof.PolySpace.eval_add
#print axioms Relativized.Proof.PolySpace.eval_scale
#print axioms Relativized.Proof.PolySpace.eval_constant
#print axioms Relativized.Proof.PolySpace.eval_shift
#print axioms Relativized.Proof.Compared.congr
#print axioms Relativized.Proof.Operand.congr
#print axioms Relativized.Proof.PolyRep.congr
#print axioms Relativized.Proof.MeanLE.weaken
#print axioms Relativized.Proof.PolyRep.weaken
#print axioms Relativized.Proof.PolyRep.constant
#print axioms Relativized.Proof.BothMeans.add
#print axioms Relativized.Proof.Compared.add
#print axioms Relativized.Proof.MeanLE.add
#print axioms Relativized.Proof.MeanTree.add
#print axioms Relativized.Proof.PolyRep.add
#print axioms Relativized.Proof.SuffixOnly.add
#print axioms Relativized.Proof.CancelAxis.scale
#print axioms Relativized.Proof.LazyStep.scale
#print axioms Relativized.Proof.MeanLE.scale
#print axioms Relativized.Proof.MeanTree.scale
#print axioms Relativized.Proof.PolyRep.scale
#print axioms Relativized.Proof.PolyRep.shift
#print axioms Relativized.Proof.PolyRep.range
#print axioms Relativized.Proof.PolyRep.curve
#print axioms Relativized.Proof.PolyRep.factor
#print axioms Relativized.Proof.choose_table
#print axioms Relativized.Proof.uniform_block
#print axioms Relativized.Proof.omit_defined
#print axioms Relativized.Proof.pred_below
#print axioms Relativized.Proof.omitted_lt
#print axioms Relativized.Proof.omitted_hits
#print axioms Relativized.Proof.lag_lt
#print axioms Relativized.Proof.lag_keep
#print axioms Relativized.Proof.lag_hit
#print axioms Relativized.Proof.lag_zero
#print axioms Relativized.Proof.PolyRep.lagrange
#print axioms Relativized.Proof.GridRoom.block
#print axioms Relativized.Proof.lagrange_run
#print axioms Relativized.Proof.LagrangeRun.at_digit
#print axioms Relativized.Proof.LagrangeRun.off_digit
#print axioms Relativized.Proof.LagrangeRun.degree
#print axioms Relativized.Proof.lagrange_sum
#print axioms Relativized.Proof.ColumnSpace.degree
#print axioms Relativized.Proof.LagrangeSum.degree
#print axioms Relativized.Proof.Tensor.degree
#print axioms Relativized.Proof.LagrangeSum.at_grid

-- Interpolation
#print axioms Relativized.Proof.grid_location_defined
#print axioms Relativized.Proof.grid_stable
#print axioms Relativized.Proof.grid_digit_lt
#print axioms Relativized.Proof.grid_location
#print axioms Relativized.Proof.tensor_degree_succ
#print axioms Relativized.Proof.tensor_index
#print axioms Relativized.Proof.tensor_step
#print axioms Relativized.Proof.tensor_exists
#print axioms Relativized.Proof.curve_path
#print axioms Relativized.Proof.Tensor.restriction
#print axioms Relativized.Proof.grid_message
#print axioms Relativized.Proof.DecoderScale.grid_room
#print axioms Relativized.Proof.tensor_degree_full
#print axioms Relativized.Proof.DecoderScale.interpolation

-- Totals
#print axioms Relativized.Proof.graph_term
#print axioms Relativized.Proof.CountRoom.enlarge
#print axioms Relativized.Proof.Brief.mono
#print axioms Relativized.Proof.brief_of_bound
#print axioms Relativized.Proof.Brief.mul
#print axioms Relativized.Proof.Brief.both
#print axioms Relativized.Proof.finite_majorant
#print axioms Relativized.Proof.Brief.sum
#print axioms Relativized.Proof.Sums.total_eq
#print axioms Relativized.Proof.Brief.tot
#print axioms Relativized.Proof.Brief.swap
#print axioms Relativized.Proof.Brief.reindex
#print axioms Relativized.Proof.Brief.choose_count
#print axioms Relativized.Proof.parameter_formula
#print axioms Relativized.Proof.parameter_majorant
#print axioms Relativized.Proof.specialize_sum
#print axioms Relativized.Proof.total_correct
#print axioms Relativized.Proof.Brief.family
#print axioms Relativized.Proof.definable_pair_lift
#print axioms Relativized.Proof.Brief.family₂
#print axioms Relativized.Proof.Brief.compare
#print axioms Relativized.Proof.Brief.identify
#print axioms Relativized.Proof.Brief.plus
#print axioms Relativized.Proof.Brief.times
#print axioms Relativized.Proof.Brief.right_times
#print axioms Relativized.Proof.Brief.spatial_sum

-- MatrixRows
#print axioms Relativized.Proof.matrix_row
#print axioms Relativized.Proof.matrix_flip
#print axioms Relativized.Proof.square_function

-- Failure
#print axioms Relativized.Proof.WordField.error_formulas
#print axioms Relativized.Proof.WordField.fix_test
#print axioms Relativized.Proof.Projector.parts_defined
#print axioms Relativized.Proof.WordField.parts_defined
#print axioms Relativized.Proof.WordField.restriction_change
#print axioms Relativized.Proof.WordField.rival_change
#print axioms Relativized.Proof.bit_matrix
#print axioms Relativized.Proof.Brief.transport
#print axioms Relativized.Proof.Brief.symmetry
#print axioms Relativized.Proof.Brief.union_bound
#print axioms Relativized.Proof.WordField.nonzero_point
#print axioms Relativized.Proof.WordField.rival_average
#print axioms Relativized.Proof.WordField.failure_union
#print axioms Relativized.Proof.error_coefficient
#print axioms Relativized.Proof.DecoderScale.rate_room
#print axioms Relativized.Proof.combine_errors
#print axioms Relativized.Proof.DecoderScale.point_power
#print axioms Relativized.Proof.DecoderScale.sample_brief
#print axioms Relativized.Proof.DecoderScale.tail_brief
#print axioms Relativized.Proof.DecoderScale.degree_lt_field
#print axioms Relativized.Proof.DecoderScale.restriction_unique
#print axioms Relativized.Proof.DecoderScale.rivals
#print axioms Relativized.Proof.tail_positive
#print axioms Relativized.Proof.DecoderScale.rate
#print axioms Relativized.Proof.LocalBounds.curves
#print axioms Relativized.Proof.section_six_from_bounds

-- PackSum
#print axioms Relativized.Proof.Brief.pack
#print axioms Relativized.Proof.low_pack
#print axioms Relativized.Proof.high_pack
#print axioms Relativized.Proof.Brief.unpack

-- Moments
#print axioms Relativized.Proof.matrix_weight
#print axioms Relativized.Proof.Brief.gram
#print axioms Relativized.Proof.Brief.gram_def
#print axioms Relativized.Proof.Brief.column_mean
#print axioms Relativized.Proof.Brief.diagonal
#print axioms Relativized.Proof.Brief.second_moment
#print axioms Relativized.Proof.gap_square
#print axioms Relativized.Proof.flag_square
#print axioms Relativized.Proof.brief_chebyshev
#print axioms Relativized.Proof.Brief.variance
#print axioms Relativized.Proof.WordField.sample_matrix
#print axioms Relativized.Proof.WordField.sample_unique
#print axioms Relativized.Proof.Brief.coord
#print axioms Relativized.Proof.Brief.product
#print axioms Relativized.Proof.WordField.sample_variance
#print axioms Relativized.Proof.votes_defined
#print axioms Relativized.Proof.votes_bound
#print axioms Relativized.Proof.shift_difference
#print axioms Relativized.Proof.shifted_exists
#print axioms Relativized.Proof.flatten_votes
#print axioms Relativized.Proof.sum_shift
#print axioms Relativized.Proof.raise_margin
#print axioms Relativized.Proof.global_score
#print axioms Relativized.Proof.score_deficit
#print axioms Relativized.Proof.WordField.true_event
#print axioms Relativized.Proof.WordField.event_tally
#print axioms Relativized.Proof.compose_row
#print axioms Relativized.Proof.WordField.deficient
#print axioms Relativized.Proof.DecoderScale.point_brief
#print axioms Relativized.Proof.DecoderScale.score_defined
#print axioms Relativized.Proof.DecoderScale.miss_bound

-- Lists
#print axioms Relativized.Proof.correlation_square
#print axioms Relativized.Proof.row_square
#print axioms Relativized.Proof.list_energy
#print axioms Relativized.Proof.list_cancel
#print axioms Relativized.Proof.Brief.inner_rows
#print axioms Relativized.Proof.Brief.inner_bound
#print axioms Relativized.Proof.Brief.column_pass
#print axioms Relativized.Proof.Brief.list_inequality
#print axioms Relativized.Proof.first_hit_exists
#print axioms Relativized.Proof.choose_first_hit
#print axioms Relativized.Proof.active_def
#print axioms Relativized.Proof.active_total
#print axioms Relativized.Proof.inactive_total
#print axioms Relativized.Proof.active_aligned
#print axioms Relativized.Proof.zero_inner
#print axioms Relativized.Proof.active_inner
#print axioms Relativized.Proof.active_cap
#print axioms Relativized.Proof.WordField.minus_iff
#print axioms Relativized.Proof.WordField.char_binary
#print axioms Relativized.Proof.WordField.same_sign
#print axioms Relativized.Proof.DecoderScale.test_brief
#print axioms Relativized.Proof.DecoderScale.packed_correlation
#print axioms Relativized.Proof.DecoderScale.repeated_correlation
#print axioms Relativized.Proof.WordField.event_iff
#print axioms Relativized.Proof.WordField.score_alignment
#print axioms Relativized.Proof.WordField.active_pass
#print axioms Relativized.Proof.DecoderScale.competitors
#print axioms Relativized.Proof.DecoderScale.column_cap
#print axioms Relativized.Proof.DecoderScale.list_room
#print axioms Relativized.Proof.DecoderScale.list_bound

-- Averaging
#print axioms Relativized.Proof.clear_exists
#print axioms Relativized.Proof.clear_spec
#print axioms Relativized.Proof.clear_defined
#print axioms Relativized.Proof.clear_force
#print axioms Relativized.Proof.Estimates.canonical
#print axioms Relativized.Proof.low_digit
#print axioms Relativized.Proof.high_digit
#print axioms Relativized.Proof.pack_force
#print axioms Relativized.Proof.pack_suffix
#print axioms Relativized.Proof.slice_tree
#print axioms Relativized.Proof.Estimates.mean_tree
#print axioms Relativized.Proof.constant_tree
#print axioms Relativized.Proof.propagate_pair
#print axioms Relativized.Proof.MeanTree.compare
#print axioms Relativized.Proof.Estimates.monotone
#print axioms Relativized.Proof.permute_family
#print axioms Relativized.Proof.family_column
#print axioms Relativized.Proof.Brief.mean_sum
#print axioms Relativized.Proof.Brief.weighted_tree

-- Supply
#print axioms Relativized.Proof.local_bounds
#print axioms Relativized.Proof.curve_inputs
#print axioms Relativized.Proof.additive_counting
#print axioms Relativized.Proof.suffix_counting
#print axioms Relativized.Proof.packed_predicate
#print axioms Relativized.Proof.uniform_counting

-- Comparison
#print axioms Relativized.Proof.count_initial_segment
#print axioms Relativized.Proof.threshold_tree
#print axioms Relativized.Proof.xor_involution
#print axioms Relativized.Proof.xor_unchanged
#print axioms Relativized.Proof.xor_force
#print axioms Relativized.Proof.xor_pair
#print axioms Relativized.Proof.MeanTree.translate
#print axioms Relativized.Proof.SuffixOnly.root
#print axioms Relativized.Proof.MeanTree.pair_le
#print axioms Relativized.Proof.MeanTree.pair_compare
#print axioms Relativized.Proof.PairAction.equal
#print axioms Relativized.Proof.pair_of_involution
#print axioms Relativized.Proof.toggle_defined
#print axioms Relativized.Proof.toggle_action
#print axioms Relativized.Proof.pair_toggle
#print axioms Relativized.Proof.reorder_exists
#print axioms Relativized.Proof.reorder_map
#print axioms Relativized.Proof.exchange_defined
#print axioms Relativized.Proof.exchange_spec
#print axioms Relativized.Proof.exchange_lt
#print axioms Relativized.Proof.read_digit
#print axioms Relativized.Proof.exchange_action
#print axioms Relativized.Proof.transposition_mean
#print axioms Relativized.Proof.apart_chain
#print axioms Relativized.Proof.pair_chain
#print axioms Relativized.Proof.FamilyTree.chain
#print axioms Relativized.Proof.prefix_map
#print axioms Relativized.Proof.ChangePrefix.start
#print axioms Relativized.Proof.one_flip
#print axioms Relativized.Proof.change_step
#print axioms Relativized.Proof.controlled_mean
#print axioms Relativized.Proof.BlockControl.stable
#print axioms Relativized.Proof.ChangePrefix.unchanged
#print axioms Relativized.Proof.BlockControl.involution
#print axioms Relativized.Proof.block_shear_exists
#print axioms Relativized.Proof.apart_join
#print axioms Relativized.Proof.Estimates.equivalent
#print axioms Relativized.Proof.HasFamilies.controlled
#print axioms Relativized.Proof.HasFamilies.indicator

-- Reveals
#print axioms Relativized.Proof.translated_graph
#print axioms Relativized.Proof.MeanTree.mask_sum
#print axioms Relativized.Proof.MeanTree.compare_exact
#print axioms Relativized.Proof.mask_section_average
#print axioms Relativized.Proof.filled_unique
#print axioms Relativized.Proof.fill_exists
#print axioms Relativized.Proof.fill_map
#print axioms Relativized.Proof.read_block
#print axioms Relativized.Proof.block_permutation
#print axioms Relativized.Proof.block_average
#print axioms Relativized.Proof.indicator_sections
#print axioms Relativized.Proof.AverageTree.times
#print axioms Relativized.Proof.AverageTree.gap
#print axioms Relativized.Proof.AverageTree.bound
#print axioms Relativized.Proof.tree_scale_def
#print axioms Relativized.Proof.Estimates.exact_count
#print axioms Relativized.Proof.full_initial_count
#print axioms Relativized.Proof.initial_density
#print axioms Relativized.Proof.point_density
#print axioms Relativized.Proof.subsingleton_density
#print axioms Relativized.Proof.axis_mask
#print axioms Relativized.Proof.odd_even_pair
#print axioms Relativized.Proof.flip_orthogonal
#print axioms Relativized.Proof.flip_distinct
#print axioms Relativized.Proof.suffix_difference
#print axioms Relativized.Proof.RevealAt.odd
#print axioms Relativized.Proof.RevealAt.even
#print axioms Relativized.Proof.axis_rank
#print axioms Relativized.Proof.axis_lt
#print axioms Relativized.Proof.axis_order
#print axioms Relativized.Proof.axis_inj
#print axioms Relativized.Proof.axis_ne
#print axioms Relativized.Proof.axis_before
#print axioms Relativized.Proof.shift_block
#print axioms Relativized.Proof.shift_shear
#print axioms Relativized.Proof.shift_control_iff
#print axioms Relativized.Proof.same_digit_by_one
#print axioms Relativized.Proof.shift_preserves_bit
#print axioms Relativized.Proof.shift_prefix
#print axioms Relativized.Proof.shift_toggle
#print axioms Relativized.Proof.xor_change_left
#print axioms Relativized.Proof.shift_odd
#print axioms Relativized.Proof.shift_even
#print axioms Relativized.Proof.shift_even_later
#print axioms Relativized.Proof.shift_even_source
#print axioms Relativized.Proof.other_lane_unique
#print axioms Relativized.Proof.shift_cancel
#print axioms Relativized.Proof.CancelAxis.orthogonal

-- Energy
#print axioms Relativized.Proof.lift_pair_rows
#print axioms Relativized.Proof.Brief.threshold_rows
#print axioms Relativized.Proof.reindex_rows
#print axioms Relativized.Proof.TestSupply.grid
#print axioms Relativized.Proof.HasFamilies.grid
#print axioms Relativized.Proof.Brief.cross_row
#print axioms Relativized.Proof.Brief.cross_bound
#print axioms Relativized.Proof.Brief.diagonal_error
#print axioms Relativized.Proof.gram_graphs
#print axioms Relativized.Proof.packed_product_column
#print axioms Relativized.Proof.gram_totals
#print axioms Relativized.Proof.orthogonal_error
#print axioms Relativized.Proof.tree_select
#print axioms Relativized.Proof.grid_sum
#print axioms Relativized.Proof.grid_diag
#print axioms Relativized.Proof.gram_bound
#print axioms Relativized.Proof.orthogonal_sum
#print axioms Relativized.Proof.complement_exists
#print axioms Relativized.Proof.flipAt_spec
#print axioms Relativized.Proof.flipAt_defined
#print axioms Relativized.Proof.flipAt_axis
#print axioms Relativized.Proof.flipAt_mask
#print axioms Relativized.Proof.SuffixOnly.reveal
#print axioms Relativized.Proof.tree_height_short
#print axioms Relativized.Proof.sum_endpoints
#print axioms Relativized.Proof.total_close
#print axioms Relativized.Proof.telescope_cancel
#print axioms Relativized.Proof.telescope_rows
#print axioms Relativized.Proof.MeanTree.sibling
#print axioms Relativized.Proof.MeanTree.telescope
#print axioms Relativized.Proof.sibling_graph
#print axioms Relativized.Proof.reveal_separated
#print axioms Relativized.Proof.reveal_energy
#print axioms Relativized.Proof.lane_range
#print axioms Relativized.Proof.across_range
#print axioms Relativized.Proof.lane_diff
#print axioms Relativized.Proof.distance_range
#print axioms Relativized.Proof.source_top
#print axioms Relativized.Proof.source_inside
#print axioms Relativized.Proof.shift_index_inj
#print axioms Relativized.Proof.family_image
#print axioms Relativized.Proof.shift_family
#print axioms Relativized.Proof.ShiftFamily.moved_def
#print axioms Relativized.Proof.ShiftFamily.separated
#print axioms Relativized.Proof.ShiftFamily.energy

-- Moves
#print axioms Relativized.Proof.grid_chain
#print axioms Relativized.Proof.apart_add
#print axioms Relativized.Proof.Compared.bound
#print axioms Relativized.Proof.two_total
#print axioms Relativized.Proof.low_lane
#print axioms Relativized.Proof.low_source
#print axioms Relativized.Proof.low_distance
#print axioms Relativized.Proof.two_columns
#print axioms Relativized.Proof.four_groups
#print axioms Relativized.Proof.lane_defined
#print axioms Relativized.Proof.lane_bound
#print axioms Relativized.Proof.ShiftFamily.at_code
#print axioms Relativized.Proof.ShiftFamily.at_move
#print axioms Relativized.Proof.ShiftFamily.same_move
#print axioms Relativized.Proof.ShiftFamily.group_sum
#print axioms Relativized.Proof.interior_size
#print axioms Relativized.Proof.ShiftFamily.moved_total
#print axioms Relativized.Proof.ShiftFamily.total_compare
#print axioms Relativized.Proof.square_graphs
#print axioms Relativized.Proof.shifted_diagonal
#print axioms Relativized.Proof.ShiftFamily.diagonal_compare
#print axioms Relativized.Proof.apart_reverse
#print axioms Relativized.Proof.apart_pad
#print axioms Relativized.Proof.ShiftFamily.interior_energy
#print axioms Relativized.Proof.vector_energy
#print axioms Relativized.Proof.subfamily_energy
#print axioms Relativized.Proof.reversed_in
#print axioms Relativized.Proof.reversed_inj
#print axioms Relativized.Proof.Brief.reverse_append
#print axioms Relativized.Proof.interior_partition
#print axioms Relativized.Proof.interior_order
#print axioms Relativized.Proof.split_reveals
#print axioms Relativized.Proof.RevealFrame.subset
#print axioms Relativized.Proof.RevealFrame.initial
#print axioms Relativized.Proof.RevealFrame.lane_norm
#print axioms Relativized.Proof.RevealFrame.interior_norm
#print axioms Relativized.Proof.Compared.mean_le
#print axioms Relativized.Proof.Compared.reverse
#print axioms Relativized.Proof.MeanLE.bound
#print axioms Relativized.Proof.square_transfer
#print axioms Relativized.Proof.shear_square
#print axioms Relativized.Proof.flip_square
#print axioms Relativized.Proof.full_square
#print axioms Relativized.Proof.shear_cost
#print axioms Relativized.Proof.grid_test
#print axioms Relativized.Proof.flip_cost
#print axioms Relativized.Proof.pay_bounds
#print axioms Relativized.Proof.le_of_balance
#print axioms Relativized.Proof.PayData.transfer
#print axioms Relativized.Proof.PayData.shear
#print axioms Relativized.Proof.PayData.flip
#print axioms Relativized.Proof.four_code
#print axioms Relativized.Proof.quad_mean
#print axioms Relativized.Proof.quad_total
#print axioms Relativized.Proof.quad_vector
#print axioms Relativized.Proof.lane_quad
#print axioms Relativized.Proof.ShiftFamily.pull_eq
#print axioms Relativized.Proof.four_add
#print axioms Relativized.Proof.four_scale
#print axioms Relativized.Proof.four_pos
#print axioms Relativized.Proof.four_neg
#print axioms Relativized.Proof.lane_payP
#print axioms Relativized.Proof.lane_payN
#print axioms Relativized.Proof.plus_quad
#print axioms Relativized.Proof.four_shears
#print axioms Relativized.Proof.four_boundary

-- Gap
#print axioms Relativized.Proof.RevealFrame.sibling_bound
#print axioms Relativized.Proof.MotionFrame.shear_group
#print axioms Relativized.Proof.MotionFrame.flip_group
#print axioms Relativized.Proof.MotionFrame.combined
#print axioms Relativized.Proof.MotionFrame.pull_le
#print axioms Relativized.Proof.NormIdentity.upper
#print axioms Relativized.Proof.NormIdentity.lower
#print axioms Relativized.Proof.MotionFrame.lanes_le
#print axioms Relativized.Proof.diag_positive
#print axioms Relativized.Proof.MotionFrame.diagonal
#print axioms Relativized.Proof.MotionFrame.full_diagonal
#print axioms Relativized.Proof.MotionFrame.full_energy
#print axioms Relativized.Proof.positive_residual
#print axioms Relativized.Proof.signed_residual
#print axioms Relativized.Proof.telescope_residual
#print axioms Relativized.Proof.MeanLE.allowance
#print axioms Relativized.Proof.MotionFrame.gap
#print axioms Relativized.Proof.payBound_short
#print axioms Relativized.Proof.test_room
#print axioms Relativized.Proof.motion_size
#print axioms Relativized.Proof.pay_space
#print axioms Relativized.Proof.MeanTree.motion_frame
#print axioms Relativized.Proof.spectral_gap
#print axioms Relativized.Proof.TestSupply.restrict
#print axioms Relativized.Proof.arbitrary_supply
#print axioms Relativized.Proof.gap_polynomial
#print axioms Relativized.Proof.gap_polynomial_bound
#print axioms Relativized.Proof.residual_bound
#print axioms Relativized.Proof.spectral_error_bound

-- Walk
#print axioms Relativized.Proof.pair_l2
#print axioms Relativized.Proof.pair_l2_join
#print axioms Relativized.Proof.four_l2
#print axioms Relativized.Proof.eight_l2
#print axioms Relativized.Proof.four_const
#print axioms Relativized.Proof.center_expand
#print axioms Relativized.Proof.move_nonneg
#print axioms Relativized.Proof.lazy_drop
#print axioms Relativized.Proof.lazy_contract
#print axioms Relativized.Proof.preserve_square
#print axioms Relativized.Proof.shift_square
#print axioms Relativized.Proof.flip_square_mean
#print axioms Relativized.Proof.MeanTree.increase
#print axioms Relativized.Proof.MeanLE.inflate
#print axioms Relativized.Proof.MeanTree.center
#print axioms Relativized.Proof.lazy_contraction
#print axioms Relativized.Proof.center_cost_bound
#print axioms Relativized.Proof.motion_cost_bound
#print axioms Relativized.Proof.step_error_bound
#print axioms Relativized.Proof.positive_step
#print axioms Relativized.Proof.variance_step
#print axioms Relativized.Proof.block_succ
#print axioms Relativized.Proof.decay_block
#print axioms Relativized.Proof.dyadic_decay
#print axioms Relativized.Proof.varRoot_graph
#print axioms Relativized.Proof.variance_graphs
#print axioms Relativized.Proof.variance_cap
#print axioms Relativized.Proof.variance_rows
#print axioms Relativized.Proof.WalkRows.root_bound
#print axioms Relativized.Proof.WalkRows.contract
#print axioms Relativized.Proof.WalkRows.decay
#print axioms Relativized.Proof.standard_brief
#print axioms Relativized.Proof.walk_precision_short
#print axioms Relativized.Proof.n_le_fourth
#print axioms Relativized.Proof.walk_error_bound
#print axioms Relativized.Proof.walk_error_at_precision
#print axioms Relativized.Proof.BothMeans.change
#print axioms Relativized.Proof.motion_mean
#print axioms Relativized.Proof.step_mean
#print axioms Relativized.Proof.BothMeans.roots
#print axioms Relativized.Proof.motion_cancel
#print axioms Relativized.Proof.MeanTree.left_scale
#print axioms Relativized.Proof.mean_drift
#print axioms Relativized.Proof.var_short
#print axioms Relativized.Proof.walk_counting

-- Mixing
#print axioms Relativized.Proof.root_pospart
#print axioms Relativized.Proof.square_mean_le
#print axioms Relativized.Proof.linear_mean_le
#print axioms Relativized.Proof.product_square
#print axioms Relativized.Proof.product_mean_le
#print axioms Relativized.Proof.mean_product_shift
#print axioms Relativized.Proof.precision_room
#print axioms Relativized.Proof.product_rate
#print axioms Relativized.Proof.WalkRows.pair
#print axioms Relativized.Proof.mixed_product
#print axioms Relativized.Proof.Brief.repeat_low
#print axioms Relativized.Proof.UniformPair.product
#print axioms Relativized.Proof.UniformPair.hits
#print axioms Relativized.Proof.UniformPair.event
#print axioms Relativized.Proof.FamilyTree.aggregate
#print axioms Relativized.Proof.MeanLE.rescale
#print axioms Relativized.Proof.label_tree
#print axioms Relativized.Proof.label_budget
#print axioms Relativized.Proof.label_mixing
#print axioms Relativized.Proof.intersection_mixing
#print axioms Relativized.Proof.WordField.walk_word_defined
#print axioms Relativized.Proof.WordField.walk_word_range
#print axioms Relativized.Proof.WordField.word_permutation
#print axioms Relativized.Proof.WordField.uniform_walk_words
#print axioms Relativized.Proof.short_field
#print axioms Relativized.Proof.Brief.pow_nat
#print axioms Relativized.Proof.walk_word_space
#print axioms Relativized.Proof.curve_mixing

-- ColumnsLong
#print axioms Relativized.Proof.column_formula
#print axioms Relativized.Proof.PolySpace.column
#print axioms Relativized.Proof.column_ext
#print axioms Relativized.Proof.PolySpace.eval_ext
#print axioms Relativized.Proof.ColumnSpace.point
#print axioms Relativized.Proof.ColumnSpace.pack
#print axioms Relativized.Proof.ColumnSpace.agree
#print axioms Relativized.Proof.column_width_bound
#print axioms Relativized.Proof.two_level_blocks
#print axioms Relativized.Proof.column_blocks
#print axioms Relativized.Proof.column_setup
#print axioms Relativized.Proof.ColumnRoom.iterate
#print axioms Relativized.Proof.ColumnSpace.pair
#print axioms Relativized.Proof.ColumnSpace.pair_ext
#print axioms Relativized.Proof.column_boundary_defined
#print axioms Relativized.Proof.column_tail_defined
#print axioms Relativized.Proof.small_run_defined
#print axioms Relativized.Proof.column_run_defined
#print axioms Relativized.Proof.ColumnRoom.run_unique
#print axioms Relativized.Proof.ColumnRoom.run_zero
#print axioms Relativized.Proof.ColumnRoom.run_succ
#print axioms Relativized.Proof.ColumnRoom.simulate
#print axioms Relativized.Proof.ColumnSpace.bit_sum
#print axioms Relativized.Proof.ColumnSpace.capacity
#print axioms Relativized.Proof.DecoderScale.capacity
#print axioms Relativized.Proof.ColumnSpace.point_sum
#print axioms Relativized.Proof.ColumnSpace.shifted_bit
#print axioms Relativized.Proof.ColumnSpace.shift_top
#print axioms Relativized.Proof.ColumnSpace.point_shift
#print axioms Relativized.Proof.ColumnSpace.point_wrap
#print axioms Relativized.Proof.ColumnSpace.same_self
#print axioms Relativized.Proof.ColumnSpace.same_unique
#print axioms Relativized.Proof.ColumnSpace.same_pointwise
#print axioms Relativized.Proof.ColumnSpace.same_sum
#print axioms Relativized.Proof.ColumnSpace.same_shift
#print axioms Relativized.Proof.point_update_defined
#print axioms Relativized.Proof.ColumnSpace.match_of_common
#print axioms Relativized.Proof.ColumnSpace.match_unique
#print axioms Relativized.Proof.ColumnSpace.point_transition
#print axioms Relativized.Proof.long_run_defined
#print axioms Relativized.Proof.ColumnRoom.transfer
#print axioms Relativized.Proof.digit_above
#print axioms Relativized.Proof.xor_narrow
#print axioms Relativized.Proof.double_le
#print axioms Relativized.Proof.Operand.bound
#print axioms Relativized.Proof.next_degree
#print axioms Relativized.Proof.ColumnRoom.capacity_step
#print axioms Relativized.Proof.MovePlan.step_defined
#print axioms Relativized.Proof.MovePlan.successor
#print axioms Relativized.Proof.ColumnRoom.double_room
#print axioms Relativized.Proof.MovePlan.respects
#print axioms Relativized.Proof.MovePlan.iterate

-- PathsLong
#print axioms Relativized.Proof.joined_image_defined
#print axioms Relativized.Proof.joined_update_defined
#print axioms Relativized.Proof.indexed_run_defined
#print axioms Relativized.Proof.distance_cases
#print axioms Relativized.Proof.path_operand
#print axioms Relativized.Proof.path_operand_defined
#print axioms Relativized.Proof.path_plan
#print axioms Relativized.Proof.parity_cases
#print axioms Relativized.Proof.read_lanes
#print axioms Relativized.Proof.load_lanes
#print axioms Relativized.Proof.initial_lanes
#print axioms Relativized.Proof.word_move_defined
#print axioms Relativized.Proof.path_trace_defined
#print axioms Relativized.Proof.LaneRuns.total
#print axioms Relativized.Proof.LaneRuns.zero
#print axioms Relativized.Proof.ColumnRoom.lanes
#print axioms Relativized.Proof.binary_choice
#print axioms Relativized.Proof.twice_bits
#print axioms Relativized.Proof.shifted_bits
#print axioms Relativized.Proof.unit_bit
#print axioms Relativized.Proof.flip_bits
#print axioms Relativized.Proof.xor_test
#print axioms Relativized.Proof.dual_bit
#print axioms Relativized.Proof.reverse_axis
#print axioms Relativized.Proof.axis_coordinates
#print axioms Relativized.Proof.reverse_control
#print axioms Relativized.Proof.code_split
#print axioms Relativized.Proof.operand_hit
#print axioms Relativized.Proof.letter_value
#print axioms Relativized.Proof.read_move
#print axioms Relativized.Proof.ColumnRoom.trace_step
#print axioms Relativized.Proof.trace_function
#print axioms Relativized.Proof.prescribed_walks
#print axioms Relativized.Proof.word_radix
#print axioms Relativized.Proof.low_letter
#print axioms Relativized.Proof.word_reduce
#print axioms Relativized.Proof.word_tail
#print axioms Relativized.Proof.WordPaths.reduce
#print axioms Relativized.Proof.MovePlan.first
#print axioms Relativized.Proof.WordPaths.first
#print axioms Relativized.Proof.brief_sixteen
#print axioms Relativized.Proof.four_congr
#print axioms Relativized.Proof.letter_sum
#print axioms Relativized.Proof.WordPaths.count_defined
#print axioms Relativized.Proof.WordPaths.count_zero
#print axioms Relativized.Proof.WordPaths.count_step
#print axioms Relativized.Proof.WordPaths.test
#print axioms Relativized.Proof.letter_involution
#print axioms Relativized.Proof.letter_reverse
#print axioms Relativized.Proof.WordPaths.inverse
#print axioms Relativized.Proof.WordPaths.permutation
#print axioms Relativized.Proof.WordPaths.image

-- Projections
#print axioms Relativized.Proof.walk_mixing
#print axioms Relativized.Proof.reduce_control
#print axioms Relativized.Proof.reduce_mask
#print axioms Relativized.Proof.reduce_letter
#print axioms Relativized.Proof.reduce_twice
#print axioms Relativized.Proof.reverse_index
#print axioms Relativized.Proof.segment_bound
#print axioms Relativized.Proof.WordPaths.reverse_segment
#print axioms Relativized.Proof.Earlier.shorten
#print axioms Relativized.Proof.Earlier.copy
#print axioms Relativized.Proof.append_reverse
#print axioms Relativized.Proof.WordPaths.earlier
#print axioms Relativized.Proof.CubeStages.cut
#print axioms Relativized.Proof.ColumnRoom.length
#print axioms Relativized.Proof.CubeStages.length
#print axioms Relativized.Proof.FirstSizes.length
#print axioms Relativized.Proof.MotionFrame.length
#print axioms Relativized.Proof.Projector.length
#print axioms Relativized.Proof.CubeStages.size
#print axioms Relativized.Proof.WordRange.size
#print axioms Relativized.Proof.CubeStages.nested
#print axioms Relativized.Proof.CubeStages.ratio
#print axioms Relativized.Proof.initial_size
#print axioms Relativized.Proof.accepted_defined
#print axioms Relativized.Proof.projection_defined
#print axioms Relativized.Proof.build_projector
#print axioms Relativized.Proof.Projector.stage_range
#print axioms Relativized.Proof.Projector.visible
#print axioms Relativized.Proof.Projector.stage_agree
#print axioms Relativized.Proof.Projector.accepted_agree
#print axioms Relativized.Proof.Projector.extend
#print axioms Relativized.Proof.Projector.label_space
#print axioms Relativized.Proof.Projector.label_extend
#print axioms Relativized.Proof.Projector.identity
#print axioms Relativized.Proof.label_agree
#print axioms Relativized.Proof.one_block_defined
#print axioms Relativized.Proof.WordPaths.one_block
#print axioms Relativized.Proof.Projector.last_block
#print axioms Relativized.Proof.Estimates.step
#print axioms Relativized.Proof.LongIteration.step
#print axioms Relativized.Proof.Projector.step
#print axioms Relativized.Proof.WordPaths.step
#print axioms Relativized.Proof.Projector.append_label
#print axioms Relativized.Proof.LongIteration.total
#print axioms Relativized.Proof.Projector.total
#print axioms Relativized.Proof.shrinking_projections

-- Density
#print axioms Relativized.Proof.scaled_loss
#print axioms Relativized.Proof.MeanTree.transfer
#print axioms Relativized.Proof.MeanTree.to_estimate
#print axioms Relativized.Proof.FamilyTree.transfer
#print axioms Relativized.Proof.rate_product
#print axioms Relativized.Proof.rate_change
#print axioms Relativized.Proof.common_intersection
#print axioms Relativized.Proof.section_walk_defined
#print axioms Relativized.Proof.precision_floor
#print axioms Relativized.Proof.walk_predicate
#print axioms Relativized.Proof.pair_predicate
#print axioms Relativized.Proof.shared_mixing
#print axioms Relativized.Proof.apart_complement
#print axioms Relativized.Proof.Estimates.relabel
#print axioms Relativized.Proof.Estimates.complement
#print axioms Relativized.Proof.full_tree
#print axioms Relativized.Proof.FamilyTree.complement
#print axioms Relativized.Proof.complement_sum
#print axioms Relativized.Proof.complement_rate
#print axioms Relativized.Proof.PairMix.marginal
#print axioms Relativized.Proof.double_hit_defined
#print axioms Relativized.Proof.Brief.bonferroni
#print axioms Relativized.Proof.root_precision
#print axioms Relativized.Proof.root_union
#print axioms Relativized.Proof.TestSupply.rectangle
#print axioms Relativized.Proof.RectangleTrees.row
#print axioms Relativized.Proof.RectangleTrees.column
#print axioms Relativized.Proof.RectangleTrees.roots
#print axioms Relativized.Proof.moved_event_defined
#print axioms Relativized.Proof.collide_defined
#print axioms Relativized.Proof.Brief.linear_bound
#print axioms Relativized.Proof.Brief.scale_bound
#print axioms Relativized.Proof.ImageBound.moved
#print axioms Relativized.Proof.ImageBound.section_bound
#print axioms Relativized.Proof.section_product
#print axioms Relativized.Proof.empty_tree
#print axioms Relativized.Proof.Estimates.miss
#print axioms Relativized.Proof.PairMix.collision
#print axioms Relativized.Proof.PairMix.all_marginals
#print axioms Relativized.Proof.ImageBound.all_unions
#print axioms Relativized.Proof.cancel_labels
#print axioms Relativized.Proof.ImageBound.sum_sections
#print axioms Relativized.Proof.high_force
#print axioms Relativized.Proof.high_average
#print axioms Relativized.Proof.high_compare
#print axioms Relativized.Proof.section_price
#print axioms Relativized.Proof.one_block_density
#print axioms Relativized.Proof.ProjectBound.sections
#print axioms Relativized.Proof.DensityBudget.quadratic_fee
#print axioms Relativized.Proof.DensityBudget.simplify
#print axioms Relativized.Proof.density_inequality
#print axioms Relativized.Proof.Estimates.low_cube
#print axioms Relativized.Proof.SuffixOnly.low_cube
#print axioms Relativized.Proof.TestSupply.low_cube
#print axioms Relativized.Proof.apart_scale
#print axioms Relativized.Proof.Estimates.enlarge
#print axioms Relativized.Proof.TestSupply.enlarge
#print axioms Relativized.Proof.CubeStages.bits
#print axioms Relativized.Proof.Projector.projected_defined
#print axioms Relativized.Proof.Projector.project_bound
#print axioms Relativized.Proof.DensityData.local_supply
#print axioms Relativized.Proof.DensityData.local_precision
#print axioms Relativized.Proof.DensityData.density_step

-- Intervals
#print axioms Relativized.Proof.part_start_defined
#print axioms Relativized.Proof.part_end
#print axioms Relativized.Proof.part_fit
#print axioms Relativized.Proof.part_small
#print axioms Relativized.Proof.parts_sum
#print axioms Relativized.Proof.parts_cover
#print axioms Relativized.Proof.Compression.pre
#print axioms Relativized.Proof.book_fit
#print axioms Relativized.Proof.Projector.book
#print axioms Relativized.Proof.IntervalBook.read
#print axioms Relativized.Proof.short_union_root
#print axioms Relativized.Proof.interval_cover
#print axioms Relativized.Proof.IntervalBook.parts
#print axioms Relativized.Proof.error_next
#print axioms Relativized.Proof.error_fits
#print axioms Relativized.Proof.root_floor
#print axioms Relativized.Proof.threshold_fits
#print axioms Relativized.Proof.add_child_prices
#print axioms Relativized.Proof.interval_statement_defined
#print axioms Relativized.Proof.Compression.single
#print axioms Relativized.Proof.root_allowance
#print axioms Relativized.Proof.IntervalFrame.cheap
#print axioms Relativized.Proof.IntervalFrame.unit_allowance
#print axioms Relativized.Proof.IntervalFrame.thin
#print axioms Relativized.Proof.IntervalFrame.base
#print axioms Relativized.Proof.IntervalFrame.cube_multiple
#print axioms Relativized.Proof.IntervalFrame.partition
#print axioms Relativized.Proof.IntervalFrame.lower_upper
#print axioms Relativized.Proof.IntervalFrame.child
#print axioms Relativized.Proof.IntervalFrame.advance
#print axioms Relativized.Proof.IntervalFrame.interval_induction
#print axioms Relativized.Proof.IntervalFrame.start_image
#print axioms Relativized.Proof.IntervalFrame.conclusion

-- Pigeonhole
#print axioms Relativized.Proof.PigeonScale.bound
#print axioms Relativized.Proof.pigeon_radix
#print axioms Relativized.Proof.pigeon_round
#print axioms Relativized.Proof.radix_small
#print axioms Relativized.Proof.fee_plus
#print axioms Relativized.Proof.fee_times
#print axioms Relativized.Proof.radix_height
#print axioms Relativized.Proof.radix_loss
#print axioms Relativized.Proof.radix_depth
#print axioms Relativized.Proof.radix_budget
#print axioms Relativized.Proof.pigeon_instance
#print axioms Relativized.Proof.compression_precision
#print axioms Relativized.Proof.compression_error
#print axioms Relativized.Proof.weak_pigeonhole
#print axioms Relativized.Proof.no_nine_into_eight
#print axioms Relativized.Proof.bounded_pick
#print axioms Relativized.Proof.relational_compression
#print axioms Relativized.Proof.relational_weak_pigeonhole
