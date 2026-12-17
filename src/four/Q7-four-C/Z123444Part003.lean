import Z123444Part002
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (Cert123444.loadProof "parts/003")
