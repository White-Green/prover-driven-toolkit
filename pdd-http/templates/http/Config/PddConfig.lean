import PddHttpProfile.Config

namespace App.Config

def pdd_config : PddCore.Config where
  history := .none

def http_config : PddHttp.Config where
  openapi_spec := "api/openapi.yaml"

end App.Config
