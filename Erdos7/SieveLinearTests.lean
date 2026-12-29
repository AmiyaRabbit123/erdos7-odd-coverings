module

public import Erdos7.SieveCorners
public import Erdos7.SieveFloor

@[expose] public section

namespace OddSieve

def linearTest (N : ℕ) := cornerCheck (divisorDepth 3 8 N - 2) (divisorDepth 5 8 N - 1)
  (((propose N).drop 2).filter fun a => a.e != 0) N

theorem linearTest_sound {N : ℕ} (ht : linearTest N = true) (r : ℕ → ℕ) :
    N < 5000000 * (TowerGrid.missed N (divis N) r).card := cornerCheck_sound ht r

set_option Elab.async false
set_option maxHeartbeats 128000000
set_option maxRecDepth 8192

theorem linear_1042 : linearTest 1042413147450675 = true := by decide +kernel
theorem linear_1311 : linearTest 1311422991954075 = true := by decide +kernel
theorem linear_1990 : linearTest 1990061463314925 = true := by decide +kernel
theorem linear_1849 : linearTest 1849442680960875 = true := by decide +kernel
theorem linear_1390 : linearTest 1390903173284625 = true := by decide +kernel
theorem linear_852 : linearTest 852883484277825 = true := by decide +kernel
theorem linear_779 : linearTest 779517163049625 = true := by decide +kernel
theorem linear_993 : linearTest 993502266631875 = true := by decide +kernel
theorem linear_840 : linearTest 840655764073125 = true := by decide +kernel
theorem linear_678 : linearTest 678322237217625 = true := by decide +kernel
theorem linear_962 : linearTest 962932966120125 = true := by decide +kernel
theorem linear_1130 : linearTest 1130537062029375 = true := by decide +kernel
theorem linear_1604 : linearTest 1604888276866875 = true := by decide +kernel
theorem linear_1095 : linearTest 1095751306274625 = true := by decide +kernel
theorem linear_687 : linearTest 687809261514375 = true := by decide +kernel
theorem linear_1826 : linearTest 1826252177124375 = true := by decide +kernel

end OddSieve
