import G7Part107
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (CertG7.loadProof "parts/108")
