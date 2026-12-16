module

public import QuantumImmanantPetz.SpecGate

@[expose] public section

noncomputable section

namespace QuantumImmanantPetz

open Finset Equiv
open scoped Classical Matrix ComplexOrder

theorem petz_data_processing : SpecGate.petz_data_processing := by
  intro X Y E _ _ _ _ _ A B V a hA hB hV ha
  exact quantum_dpi hA hB hV ha

theorem petz_root_transfer : SpecGate.petz_root_transfer := by
  intro X Y E _ _ _ _ _ A B V a hA hB hV ha he
  exact root_transfer hA hB hV ha he

theorem overlap_permanent_monotone : SpecGate.overlap_permanent_monotone := by
  intro I X Y E _ _ _ _ _ _ _ ρ V a ha hr hv
  exact quantum_permanent hr hv ha

theorem exact_repeated_permanent : SpecGate.exact_repeated_permanent := by
  intro I X Y E _ _ _ _ _ _ J _ _ s x ρ V a hs ha hr hd hv
  exact quantum_exact s hs x hr hd hv ha

theorem mixture_petz_at_equality : SpecGate.mixture_petz_at_equality := by
  intro I X Y E _ _ _ _ _ _ x ρ V p a ha hr hp hv he i
  exact prescribed_exact hv hr ha he hp x i

theorem classical_sqrt_recovery : SpecGate.classical_sqrt_recovery := by
  intro I X Y _ _ _ _ _ P T a ha hb hp ht
  exact classical_uniform ha hb hp ht

theorem classical_sqrt_optimal : SpecGate.classical_sqrt_optimal := by
  intro I _ _ i j a g C hij ha hb hg hc
  exact faithful_obstruction i j hij ha hb hg hc

theorem fixed_graph_detection : SpecGate.fixed_graph_detection := by
  intro I _ _ H G S a ha hs
  exact graph_iff ha H hs S

theorem unrestricted_coverage : SpecGate.unrestricted_coverage := by
  intro I _ _ H
  exact all_pairs_empty H

theorem symmetric_immanant_real : SpecGate.symmetric_immanant_real := by
  intro I D _ _ _ _ H U A ha
  exact symmetric_reality U ha

theorem immanant_increase_iff : SpecGate.immanant_increase_iff := by
  intro I D _ _ _ _ _ H U a ha hir
  exact increase_iff ha U hir

theorem quantum_residual : SpecGate.quantum_residual := by
  intro X Y E _ _ _ _ _ A B V U a ha hb hA hB hv hu h
  exact quantitative_transfer hv ha hb hA hB hu h

theorem simultaneous_weighted : SpecGate.simultaneous_weighted := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V a p hr ht h hp hv
  exact weighted_recovery x j hr ht hv h hp

theorem balanced_port_probability : SpecGate.balanced_port_probability := by
  intro I _ _ u M hu
  exact balanced_bunching u hu M

theorem triad_phase_criterion : SpecGate.triad_phase_criterion := by
  intro u v w hu hv hw
  exact phase_boundary hu hv hw

theorem path_control : SpecGate.path_control := closing_edge

theorem simultaneous_eighth : SpecGate.simultaneous_eighth := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V a hr ht h hv
  exact uniform_quantum x j hr ht hv h

theorem directed_immanant_real : SpecGate.directed_immanant_real := by
  intro I _ _ H a c ha hn
  exact quantum_reality ha hn c

theorem abelian_orbit_test : SpecGate.abelian_orbit_test := by
  intro I O _ _ _ _ H l c hc hl hs
  exact abelian_corners hc hl hs c

theorem normal_degree_test : SpecGate.normal_degree_test := by
  intro G D _ _ _ _ _ U hir hn
  exact sign_degree_criterion hir hn

theorem normal_character_formula : SpecGate.normal_character_formula := by
  intro G D _ _ _ _ _ U hir N hN hu hd g
  exact normal_character_value hir hN hu hd g

theorem four_state_obstruction : SpecGate.four_state_obstruction := by
  intro I _ _ a g C hi ha hg hc
  exact four_or_more hi ha hg hc

theorem three_state_obstruction : SpecGate.three_state_obstruction := by
  intro a g C ha hg hc
  exact three_obstruction ha hg hc

theorem two_state_obstruction : SpecGate.two_state_obstruction := by
  intro a g C ha hg hc
  exact two_obstruction ha hg hc

theorem three_mode_determinant : SpecGate.three_mode_determinant := by
  intro u v w hu hv hw
  exact triad_det_criterion hu hv hw

theorem canonical_bunching_recovery : SpecGate.canonical_bunching_recovery := by
  intro I X Y E _ _ _ _ _ _ J _ _ _ s x ρ V u hs hr ht hu hv
  exact canonical_recovery x s hs hr ht hv hu

theorem reciprocal_determinant_recovery : SpecGate.reciprocal_determinant_recovery := by
  intro I X Y E _ _ _ _ _ _ _ x ρ V a z v hr ha hz hv hi
  exact determinant_decoder x hr hv ha hz hi

theorem finite_rotation_envelope : SpecGate.finite_rotation_envelope := rotation_product

theorem dominated_reference_tail : SpecGate.dominated_reference_tail := by
  intro X _ p s v w hp hs hv hw h
  exact reference_tail hp hs hv hw h

theorem marked_triangle_bound : SpecGate.marked_triangle_bound := by
  intro a b c d e f A B C D E F ha hb hc hd he hf ha' hb' hc' hd' he' hf' u v w
  exact incident_bound ha hb hc hd he hf ha' hb' hc' hd' he' hf' u v w

theorem ternary_character_antitone : SpecGate.ternary_character_antitone := by
  intro x y z X Y Z hx hy hz hX hY hZ uX uY uZ
  exact fold_antitone hx hy hz hX hY hZ uX uY uZ

theorem localization_remainder : SpecGate.localization_remainder := by
  intro t ht hu
  exact compression_example ht hu

theorem unique_minimal_normal : SpecGate.unique_minimal_normal := by
  intro G D _ _ _ _ _ U hu hn hs
  exact least_normal hu hn hs

theorem exceptional_normal_characters : SpecGate.exceptional_normal_characters := by
  intro G D _ _ _ _ _ U hu N hN hn hd J _ _ _ V hv
  exact exceptional_characters hu hv hN hn hd

theorem simultaneous_capped : SpecGate.simultaneous_capped := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V a b hr ht h hv hb hg
  exact simultaneous_both x j hr ht hv h hb hg

theorem faithful_two_obstruction : SpecGate.faithful_two_obstruction := by
  intro a g C ha hg hc
  exact faithful_two ha hg hc

theorem faithful_three_obstruction : SpecGate.faithful_three_obstruction := by
  intro a g C ha hg hc
  exact faithful_three ha hg hc

theorem faithful_many_obstruction : SpecGate.faithful_many_obstruction := by
  intro I _ _ a g C hi ha hg hc
  exact faithful_many hi ha hg hc

theorem ordered_gap_obstruction : SpecGate.ordered_gap_obstruction := by
  intro a g C ha hg hc
  exact ordered_obstruction ha hg hc

theorem root_fidelity_data_processing : SpecGate.root_fidelity_data_processing := by
  intro X Y E _ _ _ _ _ A B V ha hb hv
  exact fidelity_dpi ha hb hv

theorem root_fidelity_increase : SpecGate.root_fidelity_increase := by
  intro I D _ _ _ _ _ H U hir
  exact fidelity_increase_iff U hir

theorem root_fidelity_corners : SpecGate.root_fidelity_corners := by
  intro I O _ _ _ _ H l c hc hl hs
  exact fidelity_corners hc hl hs c

theorem classical_arrow_criterion : SpecGate.classical_arrow_criterion := by
  intro I _ _ H c a ha
  exact classical_derivative_iff ha c

theorem quantum_arrow_criterion : SpecGate.quantum_arrow_criterion := by
  intro I _ _ H c a ha
  exact quantum_derivative_iff ha c

theorem fidelity_edge_criterion : SpecGate.fidelity_edge_criterion := by
  intro I _ _ H c
  exact fidelity_derivative_iff c

theorem trace_norm_formula : SpecGate.trace_norm_formula := by
  intro X _ _ Z
  exact trace_formula Z

theorem binary_quarter : SpecGate.binary_quarter := by
  intro X Y E _ _ _ _ _ x ρ V a hr ht h hv
  exact binary_recovery x hr ht hv h

theorem phased_permanent_growth : SpecGate.phased_permanent_growth := by
  intro I _ _ u A B hu hp hA hB ha hab
  exact covariance_growth hu hp hA hB ha hab

theorem phased_bunching_recovery : SpecGate.phased_bunching_recovery := by
  intro I X Y E _ _ _ _ _ _ _ x ρ V u hr hv hu hp A B ho
  exact phased_optical_exact x hr hv hu hp ho

theorem signed_gaussian_growth : SpecGate.signed_gaussian_growth := by
  intro I _ _ u A B b z hz hb hu hp hA hB ha hab hP hQ
  exact gaussian_growth hu hp hA hB ha hab hz hb hP hQ

theorem gaussian_equality_recovery : SpecGate.gaussian_equality_recovery := by
  intro I X Y E _ _ _ _ _ _ _ x ρ V u b z hr hv hu hb hp hz A B ho hP hQ
  exact gaussian_exact x hr hv hu hb hp hz ho hP hQ

theorem permanent_cycle_criterion : SpecGate.permanent_cycle_criterion := by
  intro I _ _ u hu
  exact bunch_phase_iff hu

theorem gaussian_cycle_criterion : SpecGate.gaussian_cycle_criterion := by
  intro I _ _ u b hu hb
  exact gaussian_phase_iff hu hb

theorem classical_rational_rows : SpecGate.classical_rational_rows := by
  intro I _ _ H c a ha
  exact classical_rational_iff ha c

theorem quantum_rational_rows : SpecGate.quantum_rational_rows := by
  intro I _ _ H c a ha
  exact quantum_rational_iff ha c

theorem fidelity_rational_rows : SpecGate.fidelity_rational_rows := by
  intro I _ _ H c
  exact fidelity_rational_iff c

theorem decreasing_immanant_iff : SpecGate.decreasing_immanant_iff := by
  intro I D _ _ _ _ H U a ha
  exact character_halfspaces ha U

theorem unrotated_mixture_rate : SpecGate.unrotated_mixture_rate := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V p a hr ht hv h hp hw
  exact petz_rate x j hr ht hv h hp hw

theorem weighted_observable_contraction : SpecGate.weighted_observable_contraction := by
  intro X Y E _ _ _ _ _ A V U hv ha
  exact balance_pull hv ha U

theorem rotated_mixture_rate : SpecGate.rotated_mixture_rate := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V p a t hr ht hv h hp hw
  exact rotated_rate x j hr ht hv h hp hw t

theorem complex_mellin_normalization : SpecGate.complex_mellin_normalization := by
  intro t
  exact ⟨coeff_pos t,beta_phase t⟩

theorem averaged_mixture_rate : SpecGate.averaged_mixture_rate := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V p a i hr ht hv h hp hw
  exact average_petz_rate x j hr ht hv h hp hw i

theorem rotation_probability : SpecGate.rotation_probability := by
  exact ⟨rotationDensity_pos,rotation_mass,rotation_moment⟩

theorem all_moment_cycle_criterion : SpecGate.all_moment_cycle_criterion := by
  intro I _ _ u hu
  exact moments_phase_iff hu

theorem repeated_moment_recovery : SpecGate.repeated_moment_recovery := by
  intro I X Y E _ _ _ _ _ _ _ x J _ _ f ρ V u hr hv hu hp A B hf ho
  exact repeated_exact x hr hv hu hp hf ho

theorem inverse_moment_criterion : SpecGate.inverse_moment_criterion := by
  intro I _ _ u s hu hs
  exact inverse_phase_iff hu hs

theorem inverse_moment_recovery : SpecGate.inverse_moment_recovery := by
  intro I X Y E _ _ _ _ _ _ _ x ρ V u s hr hv hu hp hs A B hc hd ho hf
  exact inverse_exact x hr hv hu hp hs hc hd ho hf

theorem elementary_normal_support : SpecGate.elementary_normal_support := by
  intro G D _ _ _ _ _ U hu hn hs
  exact elementary_support hu hn hs

theorem exceptional_character_test : SpecGate.exceptional_character_test := by
  intro G D _ _ _ _ _ U hir hn
  exact exceptional_criterion hir hn

theorem three_column_cancellation : SpecGate.three_column_cancellation := by
  intro X Y _ _ _ _ A B C ha hb hc hB hC t ht hk hl T U V hT hU hV
  exact cancel_three ha hb hc hB hC ht hk hl hT hU hV

theorem two_sided_residual : SpecGate.two_sided_residual := by
  intro X Y E _ _ _ _ _ A B V U a ha hb hv h
  exact charged_transfer hv ha hb h U

theorem triple_fifth : SpecGate.triple_fifth := by
  intro X Y E _ _ _ _ _ x ρ V a hr ht h hv
  exact three_recovery x hr ht hv h

theorem optical_sector_pair : SpecGate.optical_sector_pair := by
  intro I D X _ _ _ _ _ _ H U hu u v
  exact sector_identity hu u v

theorem optical_sector_probability : SpecGate.optical_sector_probability := by
  intro I D X _ _ _ _ _ _ H U hu v hv
  exact ⟨sector_probability hu v,sector_unit hu v hv⟩

theorem seven_photon_obstruction : SpecGate.seven_photon_obstruction := by
  intro z hz
  exact ⟨(seven_permanents hz).1,(seven_permanents hz).2,fun _ hu => seven_drop hz hu⟩

theorem binary_word_necessity : SpecGate.binary_word_necessity := by
  intro I D _ _ _ _ _ H U a hu ha h
  exact binary_support hu ha h

theorem symmetric_group_classification : SpecGate.symmetric_group_classification := by
  intro I D _ _ _ _ _ U a hu ha
  exact symmetric_group_iff hu ha

theorem involution_generators : SpecGate.involution_generators := by
  intro I _ _ H g hg
  exact matches_generate g hg

theorem abelian_matching_necessity : SpecGate.abelian_matching_necessity := by
  intro I D _ _ _ _ _ H U a hu ha hc hd
  exact match_necessity hu hc ha hd

theorem exponent_two_classification : SpecGate.exponent_two_classification := by
  intro I D _ _ _ _ _ H U a hu ha he
  exact exponent_two_iff hu ha he

theorem matching_factorization : SpecGate.matching_factorization := by
  intro I D _ _ _ _ _ H U hu hc ht A ha
  exact match_product hu hc ht ha univ

theorem abelian_directed_classification : SpecGate.abelian_directed_classification := by
  intro I D _ _ _ _ _ H U a hu ha hc hne
  exact directed_abelian hu hc ha hne

theorem abelian_two_group_classification : SpecGate.abelian_two_group_classification := by
  intro I D _ _ _ _ _ H U hu hc n hn
  exact symmetric_abelian hu hc hn

theorem abelian_prime_divisors : SpecGate.abelian_prime_divisors := by
  intro I D _ _ _ _ _ H U a hu ha hc hd
  exact abelian_prime_bound hu hc ha hd

theorem alphabet_compression : SpecGate.alphabet_compression := by
  intro I X _ _ P a ha hp
  exact small_alphabet hp ha

theorem finite_alphabet_rows : SpecGate.finite_alphabet_rows := by
  intro I _ _ H c a ha
  exact small_rational_iff ha c

theorem classical_arithmetic_test : SpecGate.classical_arithmetic_test := by
  intro I _ _ _ H c a ha
  exact classical_arithmetic ha le_rfl

theorem quantum_arithmetic_test : SpecGate.quantum_arithmetic_test := by
  intro I _ _ H c a ha
  exact quantum_arithmetic ha le_rfl

theorem fidelity_arithmetic_test : SpecGate.fidelity_arithmetic_test := by
  intro I _ _ H c
  exact fidelity_arithmetic le_rfl

theorem character_arithmetic_test : SpecGate.character_arithmetic_test := by
  intro I D _ _ _ _ _ H U a ha
  exact character_arithmetic ha U

theorem cube_polynomial_average : SpecGate.cube_polynomial_average := by
  intro J K _ _ c n
  exact cube_finite_expansion c n

theorem power_tail_control : SpecGate.power_tail_control := by
  intro a x m ha hx
  exact approx_error ha hx m

theorem five_letter_classification : SpecGate.five_letter_classification := by
  intro I D _ _ _ _ _ H U a hu ha hl
  exact five_letters_iff hu ha hl

theorem finite_census_certificates : SpecGate.finite_census_certificates := by
  exact census_computation

theorem sample_sylvester : SpecGate.sample_sylvester := by
  exact control_sylvester_verified

theorem sample_whitening : SpecGate.sample_whitening := by
  exact control_whitening_verified

theorem sample_collision : SpecGate.sample_collision := by
  exact control_collision_verified

theorem sample_flag : SpecGate.sample_flag := by
  exact control_flag_verified

theorem sample_small_state : SpecGate.sample_small_state := by
  exact control_small_state_verified

theorem sample_posterior : SpecGate.sample_posterior := by
  exact control_posterior_verified

theorem sample_three_letters : SpecGate.sample_three_letters := by
  exact control_three_letters_verified

theorem sample_coverage : SpecGate.sample_coverage := by
  exact control_coverage_verified

theorem sample_four_letters : SpecGate.sample_four_letters := by
  exact control_four_letters_verified

theorem sample_binomial : SpecGate.sample_binomial := by
  exact control_binomial_verified

theorem sample_extensions : SpecGate.sample_extensions := by
  exact control_extensions_verified

theorem sample_eight_letters : SpecGate.sample_eight_letters := by
  exact control_eight_letters_verified

theorem sample_gaussian : SpecGate.sample_gaussian := by
  exact control_gaussian_verified

theorem sample_reciprocal : SpecGate.sample_reciprocal := by
  exact control_reciprocal_verified

theorem sample_mixed_optics : SpecGate.sample_mixed_optics := by
  exact control_mixed_optics_verified

theorem sample_cut : SpecGate.sample_cut := by
  exact control_cut_verified

theorem sample_prior : SpecGate.sample_prior := by
  exact control_prior_verified

theorem sample_seven_port : SpecGate.sample_seven_port := by
  exact control_seven_port_verified

theorem grid_series : SpecGate.grid_series := by
  exact companion_series_verified

theorem grid_path_coefficients : SpecGate.grid_path_coefficients := by
  exact companion_path_coefficients_verified

theorem grid_marked_grid : SpecGate.grid_marked_grid := by
  exact companion_marked_grid_verified

theorem grid_port_grid : SpecGate.grid_port_grid := by
  exact companion_port_grid_verified

theorem grid_fold_grid : SpecGate.grid_fold_grid := by
  exact companion_fold_grid_verified

theorem gaussian_normalization : SpecGate.gaussian_normalization := by
  intro I _
  exact complexGaussian_mass

theorem gaussian_transform_integral : SpecGate.gaussian_transform_integral := by
  intro I _ _ u A b z h hz hb hp
  exact gaussian_expectation h hz hb hp

theorem gaussian_inverse_integral : SpecGate.gaussian_inverse_integral := by
  intro I _ _ u A s hc hs
  exact inverse_expectation hc hs

theorem gaussian_wick_integral : SpecGate.gaussian_wick_integral := by
  intro I J _ _ _ _ f H hh
  exact wick_moment f hh

theorem prior_deficit_estimate : SpecGate.prior_deficit_estimate := by
  intro I X Y E _ _ _ _ _ _ _ ρ V p a hr ht hv h hp hw
  exact reference_loss_bound hr ht hv h hp hw

theorem prescribed_petz_constant : SpecGate.prescribed_petz_constant := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V p a hr ht hv h hp hw
  exact prescribed_both x j hr ht hv h hp hw

theorem root_fidelity_affinity : SpecGate.root_fidelity_affinity := by
  intro X _ _ A B ha hb hta htb
  exact fidelity_affinity ha hb hta htb

theorem negative_unphased_criterion : SpecGate.negative_unphased_criterion := by
  intro I _ _ G
  exact graph_negative_iff G

theorem mixed_photon_law : SpecGate.mixed_photon_law := by
  intro I X _ _ _ _ ρ hr u hu
  exact ⟨mixed_port_law hr u hu,mode_trace ρ⟩

theorem mixed_photon_bounds : SpecGate.mixed_photon_bounds := by
  intro I X _ _ _ _ ρ hr ht
  exact mixed_sandwich hr ht

theorem entries_iff_common_recovery : SpecGate.entries_iff_common_recovery := by
  intro I X Y E _ _ _ _ _ _ x ρ V a ha hr hv
  refine ⟨quantum_decoder x hr hv ha,?_⟩
  rintro ⟨R,hR,he⟩
  exact quantum_converse hr hv hR he ha

theorem singleton_recovery : SpecGate.singleton_recovery := by
  intro I X Y E _ _ _ _ _ _ _ x ρ V hr hv
  apply quantum_decoder x hr hv (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
  ext i j
  obtain rfl := Subsingleton.elim i j
  exact (qOverlap_self (hr i) _).trans
    ((qOverlap_self (push_psd V (hr i)) _).trans
      (congrArg Complex.re (push_trace hv (ρ i)))).symm

theorem classical_posterior_control : SpecGate.classical_posterior_control := by
  intro I X Y _ _ _ _ P T w c a ha hb hw hp ht
  exact ⟨posterior_stoch hw c hp ht,posterior_exact ha hb hp ht hw c,
    classical_weighted_recovery ha hb hw c hp ht⟩

theorem complete_support_transitivity : SpecGate.complete_support_transitivity := by
  intro I H
  exact forall_congr' fun i => forall_congr' fun j => coverage_complete H i j

theorem group_character_counts : SpecGate.group_character_counts := labelled_census

theorem group_character_totals : SpecGate.group_character_totals := labelled_totals

theorem quantum_orbit_rows : SpecGate.quantum_orbit_rows := by
  intro I _ _ H c D a ha hR
  rw [quantum_arithmetic ha (le_refl (∑ g, |c g|))]
  refine forall_congr' ?_
  intro X
  refine forall_congr' ?_
  intro iX
  refine forall_congr' ?_
  intro dX
  refine forall_congr' ?_
  intro nX
  exact forall_congr' fun l => forall_congr' fun _ => orbit_B (X := X) hR _ l

theorem classical_orbit_rows : SpecGate.classical_orbit_rows := by
  intro I _ _ _ H c D a ha hR
  rw [classical_arithmetic ha (le_refl (∑ g, |c g|))]
  exact forall_congr' fun l => forall_congr' fun _ =>
    orbit_classical (X := Fin (alphabetSize I a)) hR _ l

theorem fidelity_orbit_rows : SpecGate.fidelity_orbit_rows := by
  intro I _ _ H c D hR
  rw [fidelity_arithmetic (le_refl (∑ g, |c g|))]
  refine forall_congr' ?_
  intro X
  refine forall_congr' ?_
  intro iX
  refine forall_congr' ?_
  intro dX
  refine forall_congr' ?_
  intro nX
  exact forall_congr' fun l => forall_congr' fun _ => orbit_F (X := X) hR _ l

theorem photon_factorial_moments : SpecGate.photon_factorial_moments := by
  intro I J _ _ _ _ f H hh
  exact optical_factorial f hh

theorem photon_generating_function : SpecGate.photon_generating_function := by
  intro I _ _ u A b z h hz hb hp
  exact optical_generator h hz hb hp

theorem faithful_ordered_gap : SpecGate.faithful_ordered_gap := by
  intro a g C ha hg hc
  exact faithful_ordered ha hg hc

theorem interior_spectral_radius : SpecGate.interior_spectral_radius := by
  intro I _ _ B hb
  exact radius_criterion hb

theorem one_point_recovery : SpecGate.one_point_recovery := by
  intro I X Y E _ _ _ _ _ _ _ x ρ V a hr ha hv
  exact point_equivalence x hr ha hv

theorem logarithmic_bound : SpecGate.logarithmic_bound := by
  intro I _ _ M N hm hd hle hn
  exact log_deficit hm hd hle hn

theorem simultaneous_weighted_cap : SpecGate.simultaneous_weighted_cap := by
  intro I X Y E _ _ _ _ _ _ _ x j ρ V a p hr ht ha hp hs hv
  exact weighted_cap x j hr ht ha hp hs hv

theorem fidelity_preserving_readout : SpecGate.fidelity_preserving_readout := by
  intro m ρ V
  refine ⟨fun i => ray_psd (wordAmp i),fun i => ray_trace (word_unit i),readout_tp,
    word_array m,congrArg Matrix.permanent (word_array m),?_⟩
  intro E _ R hr
  exact word_risk hr

theorem readout_threshold : SpecGate.readout_threshold := ⟨eighty_letters,limiting_readout⟩

theorem pure_output_criterion : SpecGate.pure_output_criterion := by
  intro I X Y _ _ _ _ _ _ y P Q hp hq
  exact pure_channel_iff y hp hq

theorem nonnegative_output_growth : SpecGate.nonnegative_output_growth := by
  intro I X Y _ _ _ _ _ _ E _ P Q V hp hq hv he hb u
  exact pure_port_growth hv hp hq he hb u

theorem seven_state_channel : SpecGate.seven_state_channel := by
  intro z hz
  exact discard_copy hz

theorem intensity_transform_criterion : SpecGate.intensity_transform_criterion := by
  intro I _ _ u b hu hb
  exact intensity_phase hu hb

theorem intensity_moment_criterion : SpecGate.intensity_moment_criterion := by
  intro I _ _ u hu
  exact positive_moment_phase hu

theorem intensity_inverse_criterion : SpecGate.intensity_inverse_criterion := by
  intro I _ _ u s hu hs
  exact negative_moment_phase hu hs

theorem resolvent_constant : SpecGate.resolvent_constant := by
  intro a ha
  exact recovery_constant ha

end QuantumImmanantPetz
