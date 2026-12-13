import BoundedPrimes.ShortIntervals

/-! A canonical numerical sum and elementary rules whenever the corresponding running sums exist. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


open Classical in
noncomputable def total (n : V) (f : V → V) : V :=
  if h : ∃ y, Sums n f y then Classical.choose h else 0

theorem Sums.total_eq (s : Sums n f u) : total n f = u := by
  have ex : ∃ y, Sums n f y := ⟨_,s⟩
  rw [total, dite_eq_left ex]
  exact (Classical.choose_spec ex : Sums n f _).unique s

lemma Brief.tot (l : Brief n) (df : DefinableBoundedFunction₁ f) :
    Sums n f (total n f) := by
  obtain ⟨u,s,_⟩ := l.sum df
  rw [s.total_eq]
  exact s

theorem Brief.swap (l : Brief m) (r : Brief n) {q : V → V → V}
    (dq : DefinableBoundedFunction₂ q) :
    total m (fun i => total n (q i)) = total n (fun j => total m (fun i => q i j)) := by
  have := dq.1
  have := dq.2
  obtain ⟨B,hB⟩ := finite_majorant dq.1 m n
  obtain ⟨X,d,room,top,hm,hn⟩ := l.both r B
  have lim (i : V) (hi : i < m) (j : V) (hj : j < n) :
      q i j < X^(0+1 : ℕ) := by simpa using (hB i hi j hj).trans_lt top
  obtain ⟨u,ds,_⟩ := double_exists room.pos room.cutoff_le hm hn lim
  obtain ⟨s,hs,es⟩ := ds.swap room.pos room.cutoff_le hm hn lim
  obtain ⟨t,ht,et⟩ := ds
  exact (et.congr (fun i hi => (ht i hi).total_eq.symm)).total_eq.trans
    (es.congr (fun j hj => (hs j hj).total_eq.symm)).total_eq.symm

theorem Brief.reindex (l : Brief m) (r : Brief n) {G : V → V → Prop}
    (dG : 𝚺ᴬ₀.DefinableRel G) (df : DefinableBoundedFunction₁ f)
    (rows : ∀ i < m, ∃! j, j < n ∧ G i j)
    (cols : ∀ j < n, ∃! i, i < m ∧ G i j)
    (eq : ∀ i < m, ∀ j < n, G i j → f i = g j) : total m f = total n g := by
  have := df.1
  have := df.2
  have s := l.tot df
  obtain ⟨X,d,room,top,hm,hn⟩ := l.both r (total m f)
  exact (sum_reindex (P := G) (c := 0) s room.pos room.cutoff_le hm hn
    (fun _ hi => by simpa using (s.entry_le hi).trans_lt top) rows cols eq).total_eq.symm

theorem Brief.choose_count (l : Brief n) (P : V → Prop) [𝚺ᴬ₀.DefinablePred P] :
    CountOf n P (total n (fun i => truthBit (P i))) :=
  l.tot (bit_defined P)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
