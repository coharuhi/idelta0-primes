import BoundedPrimes.DecoderScale

/-! Short intervals with flexible ambient bounds. Increasing the ambient witness allows arbitrarily large parameters in bounded summands. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


def Brief (n : V) : Prop := ∃ X d, CountRoom X d ∧ n ≤ (log X)^d

lemma CountRoom.enlarge (room : CountRoom X d) (le : X ≤ Y) : CountRoom Y d :=
  ⟨room.large.trans_le le, room.cutoff_le.trans (log_monotone le)⟩

lemma Brief.mono (h : Brief n) (le : m ≤ n) : Brief m := by
  obtain ⟨X,d,room,bound⟩ := h
  exact ⟨X,d,room,le.trans bound⟩

lemma brief_of_bound (h : n ≤ (log X)^d) : Brief n := by
  let L : V := ((2^cutoff d 1 : ℕ) : V)
  let Y := 2+X+L
  have two : (2 : V) ≤ Y := le_trans le_self_add le_self_add
  have xl : X ≤ Y := le_trans le_add_self le_self_add
  have lim : (cutoff d 1 : V) ≤ log Y :=
    (standard_power (V := V) (cutoff d 1)).log_eq_of_exp.ge.trans
      (log_monotone (show L ≤ Y from le_add_self))
  exact ⟨Y,d,⟨one_lt_two.trans_le two,lim⟩,
    h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xl) d)⟩

lemma Brief.mul (l : Brief m) (r : Brief n) : Brief (m*n) := by
  obtain ⟨X,d,_,hm⟩ := l
  obtain ⟨Y,e,_,hn⟩ := r
  apply brief_of_bound (X := X+Y) (d := d+e)
  rw [pow_add]
  exact times_le (hm.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_self_add) d))
    (hn.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_add_self) e))

lemma Brief.both (l : Brief m) (r : Brief n) (B : V) :
    ∃ X d, CountRoom X d ∧ B < X ∧ m ≤ (log X)^d ∧ n ≤ (log X)^d := by
  rcases le_total m n with le | le
  · obtain ⟨X,d,room,h⟩ := r
    have e : X ≤ X+B+1 := le_trans le_self_add le_self_add
    have top := h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone e) d)
    exact ⟨_,d,room.enlarge e,lt_succ_iff_le.mpr le_add_self,le.trans top,top⟩
  · obtain ⟨X,d,room,h⟩ := l
    have e : X ≤ X+B+1 := le_trans le_self_add le_self_add
    have top := h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone e) d)
    exact ⟨_,d,room.enlarge e,lt_succ_iff_le.mpr le_add_self,top,le.trans top⟩

theorem finite_majorant {q : V → V → V} (bd : Bounded₂ q) (m n : V) :
    ∃ B, ∀ i < m, ∀ j < n, q i j ≤ B := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨t,ht⟩ := bd
  refine ⟨t.val ![m,n] id,fun i hi j hj => le_trans (ht ![i,j]) ?_⟩
  apply Tarski.Structure.Monotone.term_monotone t _ (fun _ => le_rfl)
  intro k
  refine Fin.cases hi.le (fun k => ?_) k
  exact Fin.cases hj.le (fun k => Fin.elim0 k) k

lemma Brief.sum (l : Brief n) (df : DefinableBoundedFunction₁ f) : ∃! y, Sums n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  obtain ⟨t,ht⟩ := df.1
  obtain ⟨X,d,room,top,small,_⟩ := l.both l (t.val ![n] id)
  apply sum_exists room.pos (cutoff_step (c := 0) room.cutoff_le) small
  intro i hi
  rw [pow_one]
  exact lt_of_le_of_lt (ht ![i]) ((Tarski.Structure.Monotone.term_monotone t
    (fun j => by cases j using Fin.cases <;> simp [hi.le]) (fun _ => le_rfl)).trans_lt top)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
