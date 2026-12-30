#!/usr/bin/env bash
# Build the proof from small prefix inputs and check the whole result.
set -euo pipefail
ulimit -s 262144
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "$here/../..")
case=$1
case "$case" in
    packing) audit=audit_packing.py ;;
    digit_step) audit=audit_digit.py ;;
    mask) audit=audit_mask.py ;;
    endpoint) audit=audit_endpoint.py ;;
    drift) audit=audit_drift.py ;;
    freed) audit=audit_freed.py ;;
    agreement) audit=audit_agreement.py ;;
    isolate) audit=audit_isolate.py ;;
    slices) audit=audit_slices.py ;;
    route) audit=audit_route.py ;;
    selector) audit=audit_selector.py ;;
    recover) audit=audit_recover.py ;;
    through) audit=audit_through.py ;;
    whole) audit=audit_whole.py ;;
    conflict) audit=audit_conflict.py ;;
    roots) audit=audit_roots.py ;;
    division|factor_isolation|rank_roots) audit=audit_division.py ;;
    geometry|factor_merge) audit=audit_geometry.py ;;
    menu) audit=audit_menu.py ;;
    unshift) audit=audit_unshift.py ;;
    long_tests) audit=audit_long_tests.py ;;
    ledger) audit=audit_ledger.py ;;
    indexed) audit=audit_indexed.py ;;
    xor_shift) audit=audit_xor_shift.py ;;
    shifted) audit=audit_shifted.py ;;
    direct) audit=audit_direct.py ;;
    seed_action) audit=audit_seed_action.py ;;
    seeded) audit=audit_seeded.py ;;
    sample_steps) audit=audit_sample_steps.py ;;
    lists) audit=audit_lists.py ;;
    row_shift) audit=audit_row_shift.py ;;
    joined) audit=audit_joined.py ;;
    windowed) audit=audit_windowed.py ;;
    windows) audit=audit_windows.py ;;
    layout) audit=audit_layout.py ;;
    placement) audit=audit_placement.py ;;
    ordered) audit=audit_ordered.py ;;
    last_digit) audit=audit_last_digit.py ;;
    tail_shift) audit=audit_tail_shift.py ;;
    terminal) audit=audit_terminal.py ;;
    requests_lk) audit=audit_requests_lk.py ;;
    compact_paths|applied) audit=audit_terminal.py ;;
    padded_rows|survivors|cell_edges|collision|slots|cell_slots|avoid|representatives|occupied_cells|ranked_cells|count_tests|counted_merge|parent_row|child_row|mask_digit|matched_merge|place_products|index_word|place_shift|window_blocks|located|branches|enumeration|register|stable_cell|numbered_merge|products|shear|fibers|product_labels|projected_merge|schedule|changes|scheduled_merge|place_bounds|ambient|sixth|stage_count|error_budget|reader_sizes|tuning|tuned_merge|test_keys|public_merge|sampled_merge|comparison_merge|output_merge|edit_places|edit_code|edit_capacity|edit_unique|edit_realize|column_merge|edit_address|stage_merge|column_room|width_merge|field_blocks|canonical_edit|packed_merge|field_laws|field_vectors|horner_scan|degree_scan|horner_division|horner_difference|root_cover|algebra_merge|column_polynomial|hole_palette|interpolation_merge|palette_merge|multiplier|score_labels|competitors|word_canonical|history|history_signal|query_cell|competitor_merge|word_merge|query_merge|long_assignment_merge|short_assignment_merge|irreducible_merge|residue_field|binary_field|primary_facts|primary_rows|primary_bands|primary_columns|primary_mass|primary_prime|moving_wphp) audit="audit_$case.py" ;;
    *) echo "Unknown proof case" >&2; exit 2 ;;
esac
if [[ $# == 1 ]]; then
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT
else
    out=$(realpath -m "$2")
    mkdir "$out"
fi
mkdir "$out/inputs" "$out/short"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH=$repo/lk
export WPHP_WORK=$out/objects
inputs=(capacity frame tape reader)
if [[ $case == long_tests || $case == ledger || $case == mask_digit || $case == index_word || $case == window_blocks || $case == located || $case == products || $case == shear || $case == product_labels || $case == schedule || $case == changes || $case == fibers || $case == last_digit || $case == placement || $case == windows || $case == row_shift || $case == sample_steps || $case == seed_action ]]; then inputs=(capacity); fi
if [[ $case == shear || $case == product_labels || $case == schedule || $case == changes || $case == fibers || $case == avoid || $case == representatives || $case == occupied_cells || $case == parent_row || $case == child_row || $case == place_bounds || $case == ambient || $case == sixth || $case == stage_count || $case == error_budget || $case == reader_sizes || $case == tuning || $case == edit_places || $case == edit_code || $case == edit_capacity || $case == edit_realize || $case == column_room || $case == field_blocks || $case == canonical_edit || $case == field_laws || $case == field_vectors || $case == horner_scan || $case == degree_scan || $case == horner_division || $case == horner_difference || $case == root_cover || $case == column_polynomial || $case == hole_palette || $case == multiplier || $case == score_labels || $case == competitors || $case == word_canonical || $case == history || $case == history_signal || $case == binary_field || $case == place_products || $case == place_shift || $case == branches || $case == enumeration || $case == register || $case == stable_cell || $case == cell_edges || $case == xor_shift || $case == tail_shift ]]; then inputs=(capacity frame); fi
if [[ $case == layout || $case == slots || $case == cell_slots || $case == cell_slots || $case == edit_unique || $case == edit_address || $case == query_cell || $case == residue_field || $case == test_keys || $case == padded_rows || $case == survivors ]]; then inputs=(); fi
if [[ $case == requests_lk ]]; then inputs=(reader); fi
if [[ $case == primary_facts || $case == primary_rows || $case == primary_bands || $case == primary_columns || $case == primary_mass || $case == primary_prime || $case == moving_wphp ]]; then
    python3 "$here/poly_kit.py" "$out/inputs" --primary
    if [[ $case == primary_facts ]]; then
        inputs=()
    else
        python3 "$here/primary_facts.py" "$out/inputs" "$out/inputs/primary_facts.lk"
        cmp "$here/primary_facts/statement.goal" "$out/inputs/primary_facts.goal"
        if [[ $case != moving_wphp ]]; then inputs=(capacity frame); fi
    fi
fi
if [[ $case == irreducible_merge || $case == residue_field || $case == binary_field ]]; then
    python3 "$here/poly_kit.py" "$out/inputs"
fi
if [[ $case == irreducible_merge || $case == binary_field || $case == moving_wphp ]]; then
    python3 "$here/residue_field.py" "$out/inputs" "$out/inputs/residue_field.lk"
    cmp "$here/residue_field/statement.goal" "$out/inputs/residue_field.goal"
fi
for item in "${inputs[@]}"; do
    cp "$here/inputs/$item.goal" "$out/inputs/"
    xz -dc "$here/inputs/$item.lk.xz" > "$out/inputs/$item.lk"
done
if [[ $case == long_tests || $case == ledger || $case == mask_digit || $case == index_word || $case == window_blocks || $case == located || $case == products || $case == shear || $case == product_labels || $case == schedule || $case == changes || $case == fibers || $case == last_digit || $case == placement || $case == windows || $case == row_shift || $case == sample_steps || $case == seed_action || $case == indexed || $case == shifted || $case == ranked_cells || $case == counted_merge || $case == matched_merge || $case == numbered_merge || $case == projected_merge || $case == scheduled_merge || $case == tuned_merge || $case == public_merge || $case == sampled_merge || $case == comparison_merge || $case == output_merge || $case == column_merge || $case == stage_merge || $case == width_merge || $case == packed_merge || $case == algebra_merge || $case == interpolation_merge || $case == palette_merge || $case == competitor_merge || $case == word_merge || $case == query_merge || $case == long_assignment_merge || $case == short_assignment_merge || $case == irreducible_merge || $case == moving_wphp || $case == collision || $case == applied || $case == compact_paths || $case == terminal || $case == ordered || $case == windowed || $case == joined || $case == lists || $case == seeded || $case == direct ]]; then
    python3 "$here/design.py" "$out/inputs/design.lk"
fi
if [[ $case == ranked_cells || $case == counted_merge || $case == matched_merge || $case == numbered_merge || $case == projected_merge || $case == scheduled_merge || $case == tuned_merge || $case == public_merge || $case == sampled_merge || $case == comparison_merge || $case == output_merge || $case == column_merge || $case == stage_merge || $case == width_merge || $case == packed_merge || $case == algebra_merge || $case == interpolation_merge || $case == palette_merge || $case == competitor_merge || $case == word_merge || $case == query_merge || $case == long_assignment_merge || $case == short_assignment_merge || $case == irreducible_merge || $case == moving_wphp || $case == collision || $case == applied || $case == compact_paths ]]; then
    python3 "$here/requests_lk.py" "$out/inputs" "$out/inputs/requests_lk.lk"
    cmp "$out/inputs/reader.goal" "$out/inputs/requests_lk.goal"
fi
# Optional native writer for the larger cases. Its output is untrusted.
if [[ -z ${ORBIT_TOOLS:-} && ( $case == primary_rows || $case == primary_bands || $case == primary_columns || $case == primary_mass || $case == primary_prime || $case == route || $case == through || $case == conflict || $case == division || $case == geometry || $case == menu || $case == unshift || $case == indexed || $case == shifted || $case == ranked_cells || $case == counted_merge || $case == matched_merge || $case == numbered_merge || $case == projected_merge || $case == scheduled_merge || $case == tuned_merge || $case == public_merge || $case == sampled_merge || $case == comparison_merge || $case == output_merge || $case == column_merge || $case == stage_merge || $case == width_merge || $case == packed_merge || $case == algebra_merge || $case == interpolation_merge || $case == palette_merge || $case == competitor_merge || $case == word_merge || $case == query_merge || $case == long_assignment_merge || $case == short_assignment_merge || $case == irreducible_merge || $case == moving_wphp || $case == collision || $case == applied || $case == compact_paths || $case == terminal || $case == ordered || $case == windowed || $case == joined || $case == lists || $case == seeded || $case == direct || $case == factor_merge || $case == factor_isolation || ${FAST_WRITER:-0} == 1 ) ]] &&
   command -v python3-config >/dev/null && python3 -c 'import sysconfig,os
assert os.path.exists(os.path.join(sysconfig.get_path("include"), "Python.h"))'; then
    export ORBIT_TOOLS=$out/objects
    mkdir -p "$ORBIT_TOOLS"
    src=$repo/lk/leanless
    sed 's/4096/8192/g;s/j<12/j<13/g;s/j=11/j=12/g;s/n=128/n=256/g;s/128 words/256 words/' \
        "$src/compact.hpp" >"$ORBIT_TOOLS/compact.hpp"
    sed 's/,11,true/,12,true/g;s/\[128\]/[256]/g' \
        "$src/fastwriter.cpp" >"$ORBIT_TOOLS/fastwriter.cpp"
    c++ -std=c++17 -O2 -fPIC -shared $(python3-config --includes) \
        "$ORBIT_TOOLS/fastwriter.cpp" -o "$ORBIT_TOOLS/_writer.so"
fi
c++ -O2 -std=c++17 "$repo/lk/leanless/orbit/linecheck.cpp" -o "$out/check"
target="$here/$case/statement.goal"
if [[ $case == applied ]]; then target="$here/terminal/statement.goal"; fi
python3 "$here/$audit" "$target" "$case"
python3 "$here/$case.py" "$out/inputs" "$out/short/padded.lk"
cmp "$target" "$out/short/padded.goal"
"$out/check" "$target" "$out/short/padded.lk"
