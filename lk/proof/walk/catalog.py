"""Dependencies are implications in plain logic. Order matters only for linking."""
prior = {
    'binaryring': [], 'leading': [],
    'adddegree': ['binaryring', 'leading'],
    'muldegree': ['binaryring', 'leading', 'adddegree'],
    'factorbound': ['binaryring', 'leading', 'adddegree', 'muldegree'],
}
algebra = list(prior)
for name in ['domainlaws', 'divisionpoly', 'uniqueqr', 'residue', 'channel', 'residue_letter']:
    prior[name] = algebra[:5] if name in ('divisionpoly', 'uniqueqr') else algebra[:]
    algebra.append(name)
modules = {
    'coordinates': [],
    'lowres': [],
}
modules.update({
    'mask_bounds': ['coordinates'],
    'finite_edges': ['mask_bounds'],
    'global_edge': ['mask_bounds', 'finite_edges', 'leading'],
    'projection_edge': ['lowres', 'mask_bounds'],
})
modules.update({
    'lane_reads': [],
    'toggle_bits': ['coordinates', 'lane_reads'],
    'lane_motion': ['lane_reads', 'toggle_bits', 'polyops'],
})
modules.update({
    'remainder_link': ['binaryring', 'residue'],
    'coordinate_update': ['remainder_link', 'polyops', 'residue'],
    'probe_action': ['lane_reads', 'lane_motion', 'coordinate_update', 'interleave', 'residue'],
})
modules.update({
    'common_lift': ['finite_edges', 'global_edge', 'projection_edge', 'probe_action'],
    'permutation_edges': ['finite_edges'],
})
modules.update({'geometric_lift': []})
modules.update({'rank_instance': []})
modules.update({'walk_controls': ['machine', 'permutation_edges', 'geometric_lift']})
modules.update({
    'sized_gates': ['probes', 'walk_controls'],
    'rank_counts': ['rank_instance', 'sized_gates'],
    'concrete_counts': [],
})
modules.update({'section_counts': []})
modules.update({'radix_gap': []})
modules.update({'short_index': ['radix_gap', 'advance_rank']})
modules.update({'block_index': ['radix_gap', 'advance_rank', 'short_index']})
modules.update({'number_masks': ['block_index']})
modules.update({'actual_indices': ['short_index', 'number_masks', 'wordplaces', 'no_wrap']})
modules.update({'index_order': []})
modules.update({'index_product': []})
modules.update({'row_layout': ['index_order', 'index_product']})
modules.update({'shear_rows': ['row_layout']})
modules.update({'variance_edges': ['row_layout', 'shear_rows', 'index_order']})
modules.update({'numbered_lanes': []})
modules.update({'rank_square': []})
modules.update({'sized_layout': ['actual_indices', 'rank_square']})
modules.update({'section_layout': ['sized_layout', 'finite_edges', 'section_counts'], 'section_walk': []})
modules.update({'centered_point': []})
modules.update({'energy_step': ['section_walk', 'centered_point'], 'section_energy': []})
