import Config.PddConfig
import PddHttpProfile.Include

PddHttp.include_openapi_spec App.Config.http_config PddHttp.spec_recommended
