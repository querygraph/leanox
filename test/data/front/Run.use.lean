import Run

#check LeanOx.run

-- Call the rebuilt option parser through its public IO entry.
#eval LeanOx.shell ["-qDpp.universes=true", "--features"]
#eval LeanOx.shell ["-qV"]
