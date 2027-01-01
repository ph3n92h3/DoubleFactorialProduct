import CoverPlane
namespace DoubleFactorial.Odd.Cover

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slope1249 : (Plane.mk 5120 0 0).check 3 16 1 1249=true := by decide +kernel

theorem slope8191 : (Plane.mk 6528 0 0).check 3 16 1 8191=true := by decide +kernel

theorem slope16383 : (Plane.mk 7040 0 0).check 3 16 1 16383=true := by decide +kernel

theorem slope32767 : (Plane.mk 7552 0 0).check 3 16 1 32767=true := by decide +kernel

theorem slope49999 : (Plane.mk 7936 0 0).check 3 16 1 49999=true := by decide +kernel

end DoubleFactorial.Odd.Cover
