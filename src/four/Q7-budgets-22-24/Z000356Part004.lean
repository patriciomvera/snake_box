import Z000356Part003
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (Cert000356.loadProof "parts/004")
