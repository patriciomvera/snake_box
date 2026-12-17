import Z033455Part001
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (Cert033455.loadProof "parts/002")
