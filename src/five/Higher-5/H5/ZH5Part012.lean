import ZH5Part011
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (CertH5.loadProof "parts/012")
