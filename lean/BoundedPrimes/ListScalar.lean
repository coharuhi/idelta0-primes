import BoundedPrimes.Variance

/-! The cleared square and cancellation in the competitor estimate. All quantities are nonnegative. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n h p D N a b u v x y S A B : V}


lemma correlation_square (D N u v : V) :
    2*D*N*u + D^2*(u+v)^2 ≤ 2*D*N*v + (2*D^2*(u*u+v*v)+N^2) := by
  apply (add_le_add_iff_right (2*(D*u)*(D*v))).mp
  calc
    _ = 2*(D*u)*(D*v+N)+D^2*(u+v)^2 := by grind
    _ ≤ (D*u)^2+(D*v+N)^2+D^2*(u+v)^2 :=
      add_le_add_left (two_mul_le_add_sq (D*u) (D*v+N)) _
    _ = _ := by grind

lemma row_square (D : V) (size : u+v=N)
    (mode : a=b ∨ (a=u ∧ b=v) ∨ (a=v ∧ b=u)) :
    2*D*N*a + D^2*N^2 ≤ 2*D*N*b + (2*D^2*(u*u+v*v)+N^2) := by
  rcases mode with rfl | ⟨e,f⟩ | ⟨e,f⟩
  · apply add_le_add_right
    calc
      _ = D^2*((u*u+v*v)+2*u*v) := by rw [← size]; grind
      _ ≤ D^2*((u*u+v*v)+(u^2+v^2)) :=
        Arithmetic.mul_le_mul_left (add_le_add_right (two_mul_le_add_sq u v) _)
      _ = 2*D^2*(u*u+v*v) := by grind
      _ ≤ _ := le_self_add
  · rw [e,f]
    have z := correlation_square D N u v
    rwa [size] at z
  · rw [e,f]
    have z := correlation_square D N v u
    rwa [add_comm v u,size,add_comm (v*v)] at z

lemma list_energy (pass : D*B+m*N ≤ D*A)
    (sqsum : 2*D*N*A + m*(D^2*N^2) ≤ 2*D*N*B + (2*D^2*S+m*N^2))
    (gram : 2*S ≤ N*(N*(m+p*h)+m*h)) :
    m*N^2 ≤ D^2*N*(N*(p*h)+m*h) := by
  apply (add_le_add_iff_right (2*D*N*B + m*(D^2*N^2)+m*N^2)).mp
  calc
    _ = 2*N*(D*B+m*N)+m*(D^2*N^2) := by grind
    _ ≤ 2*N*(D*A)+m*(D^2*N^2) :=
      add_le_add_left (Arithmetic.mul_le_mul_left pass) _
    _ = 2*D*N*A + m*(D^2*N^2) := by ac_rfl
    _ ≤ _ := sqsum
    _ = 2*D*N*B + (D^2*(2*S)+m*N^2) := by ac_rfl
    _ ≤ 2*D*N*B + (D^2*(N*(N*(m+p*h)+m*h))+m*N^2) :=
      add_le_add_right (add_le_add_left (Arithmetic.mul_le_mul_left gram) _) _
    _ = _ := by grind

lemma list_cancel (hp : 0 < p) (hn : 0 < n) (room : 2*h*D^2 ≤ n)
    (e : p*n*N^2 ≤ D^2*N*(N*(p*h)+p*n*h)) : N ≤ 2*h*D^2 := by
  rcases (Arithmetic.zero_le N).eq_or_lt with z | pos
  · rw [← z]; exact Arithmetic.zero_le _
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hp hn) pos)).mp
  apply (add_le_add_iff_left (p*n*N^2)).mp
  calc
    _ = 2*(p*n*N^2) := by grind
    _ ≤ 2*(D^2*N*(N*(p*h)+p*n*h)) := Arithmetic.mul_le_mul_left e
    _ = p*N^2*(2*h*D^2)+p*n*N*(2*h*D^2) := by grind
    _ ≤ p*N^2*n+p*n*N*(2*h*D^2) := add_le_add_left (Arithmetic.mul_le_mul_left room) _
    _ = _ := by ac_rfl

end FFL.FirstOrder.Arithmetic.BoundedPrimes
