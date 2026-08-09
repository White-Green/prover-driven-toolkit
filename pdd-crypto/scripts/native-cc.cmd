@echo off
setlocal
for %%I in ("%PDDCRYPTO_NATIVE_CC%") do set "PATH=%%~dpI;%PATH%"
"%PDDCRYPTO_NATIVE_CC%" %*
exit /b %ERRORLEVEL%
