import P40351Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40351.loadBase
