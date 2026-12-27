import P40352Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40352.loadBase
