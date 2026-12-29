import N11.RootLoad

/-! # The graphs on 1, …, 10 points and the roots. -/

namespace HE.N11.Dag.Enum

word_table T1 "Certificates/enumeration/T1.bin" 18
word_table T2 "Certificates/enumeration/T2.bin" 18
word_table T3 "Certificates/enumeration/T3.bin" 18
word_table T4 "Certificates/enumeration/T4.bin" 18
word_table T5 "Certificates/enumeration/T5.bin" 18
word_table T6 "Certificates/enumeration/T6.bin" 18
word_table T7 "Certificates/enumeration/T7.bin" 18
word_table T8 "Certificates/enumeration/T8.bin" 18
word_table T9 "Certificates/enumeration/T9.bin" 18
word_table T10 "Certificates/enumeration/T10.bin" 18
word_table TR "Certificates/enumeration/R.bin" 38
cover_list rs "Certificates/enumeration/rs.bin" 14

theorem roots_ok : rootsOk TR rs 0 = true := by decide +kernel

end HE.N11.Dag.Enum
