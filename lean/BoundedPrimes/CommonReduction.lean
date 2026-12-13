import BoundedPrimes.Synthetic

/-! A common value lets us delete one coefficient in each polynomial. The
quotients remain distinct and retain all other agreements. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n x t v v' a b q q' : V}

def Different (w p n a b : V) : Prop := ∃ i < n, slot w p a i ≠ slot w p b i

namespace WordField

variable (F : WordField p)

theorem quotient_different (hp : Exponential w p) (ht : t < p)
    (hv : F.Horner w (n+1) a t v) (hv' : F.Horner w (n+1) b t v')
    (same : slot w p v (n+1) = slot w p v' (n+1))
    (hq : QuotientSlots w p n v q) (hq' : QuotientSlots w p n v' q')
    (diff : Different w p (n+1) a b) : Different w p n q q' := by
  by_contra fail
  have eq (i : V) (hi : i < n) : slot w p v (i+1) = slot w p v' (i+1) := by
    rw [← hq i hi, ← hq' i hi]
    exact of_not_not fun e => fail ⟨i, hi, e⟩
  obtain ⟨i, hi, ne⟩ := diff
  have last : slot w p v (i+1) = slot w p v' (i+1) := by
    rcases (lt_succ_iff_le.mp hi).eq_or_lt with rfl | l
    · exact same
    · exact eq i l
  have prev : slot w p v i = slot w p v' i := by
    rcases (Arithmetic.zero_le i).eq_or_lt with e | pos
    · rw [← e, hv.1, hv'.1]
    · have e := sub_add_self_of_le (pos_iff_one_le.mp pos)
      have h := eq (i-1) (succ_le_iff_lt.mp (e.le.trans (lt_succ_iff_le.mp hi)))
      rwa [e] at h
  rw [hv.2 i hi, hv'.2 i hi, prev] at last
  let W := fun z => (⟨slot w p z i, slot_lt hp z i⟩ : FieldWord p)
  let d := F.closed.times ⟨t, ht⟩ (W v')
  have e : F.closed.plus (W a) d = F.closed.plus (W b) d := Subtype.ext last
  rw [F.algebra.ac (W a), F.algebra.ac (W b)] at e
  exact ne (congrArg Subtype.val (F.algebra.add_cancel e))

lemma quotient_common (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (hx : x < p) (ht : t < p) (ne : x ≠ t)
    (hv : F.Horner w (n+1) a t v) (hv' : F.Horner w (n+1) b t v')
    (same : slot w p v (n+1) = slot w p v' (n+1))
    (hq : QuotientSlots w p n v q) (hq' : QuotientSlots w p n v' q')
    (hit : F.Common w K (n+1) a b x) : F.Common w K n q q' x := by
  obtain ⟨_, _, ⟨u, _, hu, eu⟩, u', _, hu', eu'⟩ := hit
  obtain ⟨r, lr, hr⟩ := F.horner_exists hp hK hn hx q
  obtain ⟨s, ls, hs⟩ := F.horner_exists hp hK hn hx q'
  have e := eu.trans eu'.symm
  rw [F.synthetic hp hx ht hu hv hq hr n le_rfl, F.synthetic hp hx ht hu' hv' hq' hs n le_rfl,
    same] at e
  have eq := F.algebra.division_cancel (x := ⟨x,hx⟩) (t := ⟨t,ht⟩)
    (v := ⟨_, slot_lt hp v' (n+1)⟩) (r := ⟨_, slot_lt hp r n⟩) (s := ⟨_, slot_lt hp s n⟩)
    (fun h => ne (congrArg Subtype.val h)) (Subtype.ext e)
  exact ⟨_, slot_lt hp r n, ⟨r, lr, hr, rfl⟩, s, ls, hs, congrArg Subtype.val eq.symm⟩

theorem common_reduction (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (ht : t < p) (diff : Different w p (n+1) a b)
    (hit : F.Common w K (n+1) a b t) :
    ∃ q < K, ∃ q' < K, Different w p n q q' ∧
      ∀ x < p, F.Common w K (n+1) a b x → x ≠ t → F.Common w K n q q' x := by
  obtain ⟨_, _, ⟨v, _, hv, ev⟩, v', _, hv', ev'⟩ := hit
  obtain ⟨q, lq, hq⟩ := quotient_pack hp hK hn v
  obtain ⟨q', lq', hq'⟩ := quotient_pack hp hK hn v'
  have same := ev.trans ev'.symm
  exact ⟨q, lq, q', lq', F.quotient_different hp ht hv hv' same hq hq' diff,
    fun _ hx e ne => F.quotient_common hp hK hn hx ht ne hv hv' same hq hq' e⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
