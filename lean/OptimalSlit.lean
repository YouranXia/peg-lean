import Chain
import Concrete

open MeasureTheory Set
set_option autoImplicit false
namespace Slit
noncomputable section

/-- The slit theorem for the three-dimensional freely jointed chain.
The starting height is uniform, and every vertex must remain in the slit.
The constant in both error bounds is uniform over all positive link lengths
and all global minimizers. -/
theorem optimal_slit : SlitConclusion chain3D :=
  conclusion_of_rates concrete_rates

#print axioms optimal_slit

end
end Slit
