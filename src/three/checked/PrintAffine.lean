import AffineClosed
open C3Affine
#eval (extra.map Prod.fst).forM fun m => IO.println m
#eval images.forM fun (m,d,_,_) => IO.println s!"{m} {d}"
