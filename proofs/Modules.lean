import Batches

/- A diamond of modules shares one checked dependency. The two clients
   have their own jobs. Their outcomes are assumed stable when reused. -/
namespace Modules

def independent (base left right : Jobs) : Prop :=
  Together (validJobs (joinJobs base left)) (validJobs (joinJobs base right))

def shared (base left right : Jobs) : Prop :=
  validJobs (joinJobs base (joinJobs left right))

theorem reuse (base left right : Jobs) (h : independent base left right) :
    shared base left right :=
  let hl := firstJob (validJobs (joinJobs base left)) (validJobs (joinJobs base right)) h
  let hr := remainingJobs (validJobs (joinJobs base left)) (validJobs (joinJobs base right)) h
  joinValid base (joinJobs left right) (validLeft base left hl)
    (joinValid left right (validRight base left hl) (validRight base right hr))

theorem separate (base left right : Jobs) (h : shared base left right) :
    independent base left right :=
  let hb := validLeft base (joinJobs left right) h
  let both := validRight base (joinJobs left right) h
  @Together.intro (validJobs (joinJobs base left)) (validJobs (joinJobs base right))
    (joinValid base left hb (validLeft left right both))
    (joinValid base right hb (validRight left right both))

theorem reorder (base left right : Jobs) (h : shared base left right) :
    shared base right left :=
  joinValid base (joinJobs right left)
    (validLeft base (joinJobs left right) h)
    (swapBatches left right (validRight base (joinJobs left right) h))

end Modules
