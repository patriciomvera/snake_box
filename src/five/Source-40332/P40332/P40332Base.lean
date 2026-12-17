import P40332Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40332.loadBase
