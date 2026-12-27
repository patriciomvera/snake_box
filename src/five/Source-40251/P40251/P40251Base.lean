import P40251Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40251.loadBase
