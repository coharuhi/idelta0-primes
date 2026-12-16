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
#print axioms cutoff_step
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

#print CountRoom
#print FirstResult
#print PassStatement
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
#print axioms standard_power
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
#print axioms chosen_bounded
#print axioms eval_chosenFormula
#print axioms first_result
#print axioms result_bounded
#print axioms eval_resultFormula
#print axioms pass_statement
#print axioms eval_passSpec
#check models_passSentence_iff
#print axioms models_passSentence_iff
#check first_design_idelta0
#print axioms first_design_idelta0

#print axioms times_le
#print axioms BinaryLaws.cancel
#print axioms BinaryLaws.norm_ne
#check BinaryLaws.quadratic
#print axioms BinaryLaws.quadratic
#print axioms binary_transport
#print axioms BinaryLaws.remove_add
#print axioms BinaryLaws.add_cancel
#print axioms BinaryLaws.sum_ne
#print axioms BinaryLaws.division_step
#print axioms BinaryLaws.division_cancel
#print Brief
#print axioms CountRoom.enlarge
#print axioms Brief.mono
#print axioms brief_of_bound
#print axioms Brief.mul
#print axioms le_of_balance
#print axioms standard_brief
#print Compression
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

-- Interpretation and transfer to the unchanged arithmetic statements.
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
#print Relativized.Proof.Running
#print Relativized.Proof.Compression
#print Relativized.Proof.Brief
#print Relativized.Proof.FamilyTree
#check @Relativized.Proof.spectral_gap
#check @Relativized.Proof.shrinking_projections
#check @Relativized.Proof.DensityData.density_step
#check @Relativized.Proof.IntervalFrame.interval_induction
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

#print axioms LKSum.places
#print axioms LKSum.read_iff
#print axioms LKSum.tape_compare
#print axioms LKSum.tape_exists
#print axioms LKSum.grow
#print axioms LKSum.seed
#print axioms LKSum.compose
#print axioms LKSum.clip
#print axioms LKSum.summation
#print axioms LKSum.pass_bounded
#print axioms LKSum.graph_bounded
#print axioms LKSum.eval_graphF
#print axioms LKSum.models_sentence
#print axioms LKSum.provable
#print axioms LKSum.idelta0
#print axioms LKSum.sum_and_wide
#print axioms LKSum.sum_and_wide_idelta0
#check LKSum.graph_bounded
#check LKSum.models_sentence
#check LKSum.provable
#check LKSum.idelta0
#check LKSum.sum_and_wide
#check LKSum.sum_and_wide_idelta0
