import LowBank
open C3Low
#eval (extra.map Prod.fst).forM fun m => IO.println m
#eval images.forM fun (m,d,_,_) => IO.println s!"{m} {d}"
