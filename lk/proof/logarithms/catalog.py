prior = {}
modules = {}
prior.update({'coordinates': [], 'mask_bounds': ['coordinates'], 'finite_edges': ['mask_bounds'],
    'advance_rank': [], 'radix_gap': [], 'short_index': ['radix_gap', 'advance_rank'],
    'block_index': ['radix_gap', 'advance_rank', 'short_index'], 'number_masks': ['block_index'],
    'actual_indices': ['short_index', 'number_masks', 'wordplaces', 'no_wrap']})
modules['top_layout'] = []
modules['top_blocks'] = []
modules['block_transfer'] = []
modules['select_blocks'] = []
modules['top_indices'] = prior['actual_indices']
modules['top_numbering'] = ['top_indices']
modules['top_capacity'] = []
modules['top_prepare'] = ['top_numbering', 'top_capacity', 'plan175']
modules['top_oracle'] = []
modules['top_select'] = ['top_oracle']
modules['top_install'] = []
modules['pair_numbers'] = []
modules['tuple_numbers'] = []
modules['decoded_blocks'] = []
modules['top_decode'] = []
modules['top_offer'] = ['top_prepare']
modules['top_ready'] = ['top_select', 'top_install', 'top_decode']
modules['top_arithmetic'] = []
modules['top_factory'] = []
modules['log_exists'] = ['parameters', 'top_indices', 'binary_log']
modules['log_small'] = ['log_exists', 'binary_log', 'single_extra']
modules['log_total'] = ['log_exists', 'binary_log']
modules['log_rules'] = ['log_total']
