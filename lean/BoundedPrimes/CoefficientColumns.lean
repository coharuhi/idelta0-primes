import BoundedPrimes.CurveMixing

/-! Split a long binary polynomial into residue classes of degrees modulo the field width. Each column has a legal Horner code. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}


variable {S h m q r d : V} {F : WordField p}

def CoeffColumn (p w h x i a : V) : Prop :=
  ∀ j < h+1, slot w p a j = digit (i+w*(h-j)) x

lemma column_formula (p w h : V) : 𝚺ᴬ₀.DefinableRel₃ (CoeffColumn p w h) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CoeffColumn
  definability

theorem PolySpace.column (R : PolySpace p w K h) (gt : 1 < p) (x i : V) :
    ∃! a, a < K ∧ CoeffColumn p w h x i a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun j y => y = digit (i+w*(h-j)) x
  have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  obtain ⟨a,ha,ca⟩ := slot_pack (F := G) R.hp R.hk
    (fun j _ => ⟨_,(digit_le_one (i+w*(h-j)) x).trans_lt gt,rfl⟩)
  refine ⟨a,⟨ha,ca⟩,?_⟩
  intro b hb
  exact slot_ext R.hp R.hk hb.1 ha (fun j hj => (hb.2 j hj).trans (ca j hj).symm)

theorem column_ext (wpos : 0 < w) (hK : Exponential (w*(h+1)) K) (hx : x < K) (hy : y < K)
    (same : ∀ i < w, ∃ a, CoeffColumn p w h x i a ∧ CoeffColumn p w h y i a) :
    x = y := by
  apply word_ext hK hx hy
  intro j hj
  have lo := mod_lt j wpos
  have hi : j/w < h+1 := div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
  have cut : h-(h-j/w) = j/w := by
    have e := lt_succ_iff_le.mp hi
    have g := sub_add_self_of_le e
    apply add_right_cancel (b := h-j/w)
    rw [sub_add_self_of_le (sub_le_self _ _),add_comm,g]
  obtain ⟨a,ca,cb⟩ := same _ lo
  have fit : h-j/w < h+1 := lt_succ_iff_le.mpr (sub_le_self _ _)
  have eq := (ca _ fit).symm.trans (cb _ fit)
  rw [cut,add_comm (j%w),div_add_mod] at eq
  rw [eq]

theorem PolySpace.eval_ext (R : PolySpace p w K h) (F : WordField p)
    (short : Brief p) (small : h < p) (ha : a < K) (hb : b < K)
    (same : ∀ t < p, F.Common w K (h+1) a b t) : a = b := by
  by_contra ne
  obtain ⟨X,d,room,top⟩ := short
  obtain ⟨v,hv,count⟩ := F.polynomial_agreement R.hp R.hk room top (small.le.trans top) ha hb ne
  have full : CountOf p (F.Common w K (h+1) a b) (p*1) :=
    (sum_constant p 1).congr (fun t ht => by simp [truthBit,same _ ht])
  have eq := count.unique full
  rw [mul_one] at eq
  exact small.not_ge (eq ▸ hv)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
