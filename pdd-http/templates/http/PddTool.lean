import Config.PddConfig
import PddCore.Command

def main := PddCore.Command.dispatch (PddHttp.project App.Config.pdd_config "http-app")
