import Init

/-!
Small integer checks from three computations. The coefficient count, the two
prime indices, and the classifications of finite groups are separate inputs
to their respective mathematical arguments.
-/
namespace ArithmeticCertificates

def horner (x : Int) (coeffs : List Int) : Int :=
  coeffs.foldr (fun c v => c + x * v) 0

def coefficients : List Int :=
  [40738880, 52, 2, 9064, 14, 4250180, 4, 1396, 500000, 62420, 1, 256]

theorem permuted_coefficients_have_integer_root : horner (-2) coefficients = 0 := by decide

theorem two_equal_prime_index_ratios :
    70116679 + 8 = 17 * (4124503 + 8) ∧
    70117699 + 8 = 17 * (4124563 + 8) ∧ (4124503 : Nat) ≠ 4124563 := by decide

theorem residue_witness : (72 : Nat) % 37 = 37 - 2 := by decide

end ArithmeticCertificates

#print axioms ArithmeticCertificates.permuted_coefficients_have_integer_root
#print axioms ArithmeticCertificates.two_equal_prime_index_ratios
#print axioms ArithmeticCertificates.residue_witness
