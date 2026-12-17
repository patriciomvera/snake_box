import P40334Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40334.loadBase
