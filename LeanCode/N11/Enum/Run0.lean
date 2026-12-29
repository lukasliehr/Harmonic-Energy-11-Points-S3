import N11.Enum.Tables

/-! # The enumeration of the graphs, part 0. -/

namespace HE.N11.Dag.Enum

enum_run T1 (tgT T2 2) false l1_0 1 "Certificates/enumeration/P1" 0 1
enum_run T2 (tgT T3 3) false l2_0 2 "Certificates/enumeration/P2" 0 2
enum_run T3 (tgT T4 7) false l3_0 3 "Certificates/enumeration/P3" 0 3
enum_run T4 (tgT T5 13) false l4_0 4 "Certificates/enumeration/P4" 0 7
enum_run T5 (tgT T6 31) false l5_0 5 "Certificates/enumeration/P5" 0 13
enum_run T6 (tgT T7 75) false l6_0 6 "Certificates/enumeration/P6" 0 31
enum_run T7 (tgT T8 236) false l7_0 7 "Certificates/enumeration/P7" 0 75
enum_run T8 (tgT T9 829) false l8_0 8 "Certificates/enumeration/P8" 0 236
enum_run T9 (tgT T10 3799) false l9_0 9 "Certificates/enumeration/P9" 0 400
enum_run T9 (tgT T10 3799) false l9_400 9 "Certificates/enumeration/P9" 400 400
enum_run T9 (tgT T10 3799) false l9_800 9 "Certificates/enumeration/P9" 800 29

end HE.N11.Dag.Enum
