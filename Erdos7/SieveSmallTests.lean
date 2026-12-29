module

public import Erdos7.SieveScan

@[expose] public section

namespace OddSieve

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem scan_one : runRank 1 = true := by decide +kernel
theorem scan_two : runRank 2 = true := by decide +kernel
theorem scan_three : runRank 3 = true := by decide +kernel

end OddSieve
