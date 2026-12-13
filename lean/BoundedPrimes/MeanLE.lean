import BoundedPrimes.RevealFrame

/-! An upper bound on a signed mean, certified by two nonnegative trees. Include propagation in the cost once. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {w t u v : V} {p q h k : V → V}

def MeanLE (n N w c : V) (p q : V → V) : Prop :=
  ∃ E a f g r s, MeanTree n N E f r ∧ MeanTree n N E g s ∧
    (∀ y < N, w*p y + g y ≤ w*q y + f y) ∧ r n 0 ≤ s n 0 + a ∧ c = a + n*(E+E)

noncomputable def fee (n E a : V) := a+n*(E+E)

theorem Compared.mean_le (d : Compared n N E a (fun y => w*p y) (fun y => w*q y)) :
    MeanLE n N w (fee n E a) p q := by
  obtain ⟨_,_,u,v,_,_,e⟩ := d
  exact ⟨_,_,_,_,_,_,u,v,fun y _ => (add_comm _ _).le,le_of_not_gt fun h => e (.inl h),rfl⟩

lemma Compared.reverse (d : Compared n N E a f g) : Compared n N E a g f := by
  obtain ⟨_,_,u,v,l,r,e⟩ := d
  exact ⟨_,_,v,u,r,l,apart_reverse e⟩

lemma MeanLE.add (d : MeanLE n N w a p q) (e : MeanLE n N w b h k) :
    MeanLE n N w (a+b) (fun y => p y+h y) (fun y => q y+k y) := by
  obtain ⟨_,c,_,_,_,_,u,v,l,r,rfl⟩ := d
  obtain ⟨_,c',_,_,_,_,u',v',l',r',rfl⟩ := e
  refine ⟨_,c+c',_,_,_,_,u.add u',v.add v',?_,?_,?_⟩
  · intro y hy
    simp only [mul_add]
    exact le_of_eq_of_le (by ac_rfl) ((add_le_add (l y hy) (l' y hy)).trans_eq (by ac_rfl))
  · exact (add_le_add r r').trans_eq (by ac_rfl)
  · grind

lemma MeanLE.scale (d : MeanLE n N w a p q) (t : V) :
    MeanLE n N w (t*a) (fun y => t*p y) (fun y => t*q y) := by
  obtain ⟨_,c,_,_,_,_,u,v,l,r,rfl⟩ := d
  refine ⟨_,t*c,_,_,_,_,u.scale t,v.scale t,?_,?_,?_⟩
  · intro y hy
    rw [mul_left_comm w t,mul_left_comm w t,← mul_add,← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left r
  · grind

theorem MeanLE.weaken (d : MeanLE n N w a p q)
    (e : ∀ y < N, h y + q y ≤ k y + p y) : MeanLE n N w a h k := by
  obtain ⟨_,_,f,g,_,_,u,v,l,r,t⟩ := d
  refine ⟨_,_,_,_,_,_,u,v,?_,r,t⟩
  intro y hy
  apply (add_le_add_iff_left (w*q y)).mp
  calc
    _ = w*(h y+q y)+g y := by rw [mul_add]; ac_rfl
    _ ≤ w*(k y+p y)+g y := add_le_add_left (Arithmetic.mul_le_mul_left (e y hy)) _
    _ = w*k y+(w*p y+g y) := by rw [mul_add,add_assoc]
    _ ≤ w*k y+(w*q y+f y) := add_le_add_right (l y hy) _
    _ = _ := by ac_rfl

theorem MeanLE.bound (d : MeanLE n N w a p q) (hn : Exponential n N)
    (u : MeanTree n N E (fun y => w*p y) r) (v : MeanTree n N F (fun y => w*q y) s) :
    r n 0 ≤ s n 0 + (a+n*(E+F)) := by
  obtain ⟨G,c,_,_,t,z,ut,vz,l,o,rfl⟩ := d
  have comp := (u.add vz).compare (v.add ut) hn
    (a := 0) (fun y hy => by rw [add_zero]; exact l y hy) le_rfl _ hn.range_pos
  apply (add_le_add_iff_left (z n 0)).mp
  calc
    _ = r n 0+z n 0 := add_comm _ _
    _ ≤ _ := comp
    _ ≤ s n 0+(z n 0+c)+(0+n*((E+G)+(F+G))) :=
      add_le_add_left (add_le_add_right o _) _
    _ = _ := by grind

end FFL.FirstOrder.Arithmetic.BoundedPrimes
