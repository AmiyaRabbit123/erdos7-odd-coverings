module
import Specification
import Solution

-- Direct terms: only definitional equality can bridge the two statements.
example : Specification.period_bound := @OddCover.period_bound
example : Specification.compressed_density := @OddCover.compressed_density
example : Specification.tail_mass := @OddCover.tail_mass
example : Specification.tail_density := @OddCover.tail_density
example : Specification.nine_density := @OddCover.nine_density
example : Specification.weight_preserving := @OddCover.weight_preserving
example : ∀ m, Specification.fixed_weight m := OddCover.fixed_weight
example : Specification.standard_periods := OddCover.standard_periods
