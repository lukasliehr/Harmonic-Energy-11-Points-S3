import N11.Valley.Table

/-! # Covering graph `Valley`: the tests, part 1. -/

namespace HE.N11.Dag.Valley

cover_run T ps r1 11406 "Certificates/coverings/valley.code" 4000 4000
cover_run T ps r4 11406 "Certificates/coverings/valley.code" 16000 4000
cover_run T ps r7 11406 "Certificates/coverings/valley.code" 28000 4000
cover_run T ps r10 11406 "Certificates/coverings/valley.code" 40000 4000

end HE.N11.Dag.Valley
