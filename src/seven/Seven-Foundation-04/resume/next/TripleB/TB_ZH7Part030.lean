import TB_ZH7Part029
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (TBCertH7.loadProof "parts/030")
