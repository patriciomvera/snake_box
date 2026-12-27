import G25Part021
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (CertG25.loadProof "parts/022")
