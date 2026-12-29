import N11.Assemble
import N11.Split.Table
import N11.Cert.S010
import N11.Cert.S011
import N11.Cert.S012
import N11.Cert.S013

/-! The certificates s 010 to 013 as sources of the covering graphs. -/

namespace HE.N11.Cert
cov_certs s010_
cov_certs s011_
cov_certs s012_
cov_certs s013_
end HE.N11.Cert

namespace HE.N11.Col
open HE.N11.Dag HE.N11.Cover HE.N11.Cert

theorem S01_X {P : Conf → Prop} (hU : UB) : Got P Split.T 0xfc0000001fff861e0679ff9980181f9e01818661e067e19f8018cf0cccccc33c30033c3000003c00fcccc003f3f3 := by
  have h : Got P Split.T 0 := Got.zero
  have h := h.to (s010__cov hU) 368 [0, 1, 4, 5, 6, 7, 16, 17, 30, 31, 42, 43, 114, 115, 116, 117, 126, 127, 134, 135, 142, 143, 146, 147, 154, 155, 231, 232, 247, 248, 275, 276, 297, 298, 305, 306, 321, 322, 329, 330] (by decide +kernel) (K' := 0x60600060600001800000180018000000000000000000c0cc0c0c03c00000000000000000c00c00300f3) (by decide +kernel)
  have h := h.to (s011__cov hU) 368 [34, 35, 58, 59, 60, 61, 92, 93, 130, 131, 152, 153, 179, 180, 183, 184, 213, 214, 223, 224, 241, 242, 283, 284, 287, 288, 307, 308, 313, 314, 319, 320, 327, 328, 331, 332, 362, 363, 364, 365] (by decide +kernel) (K' := 0x3c0000001f87861e0601981800000186018180600000019800000f0cc0ccc03c0000300000003c000c0cc00300f3) (by decide +kernel)
  have h := h.to (s012__cov hU) 368 [8, 9, 14, 15, 46, 47, 90, 91, 96, 97, 120, 121, 138, 139, 158, 159, 163, 164, 175, 176, 177, 178, 189, 190, 191, 192, 193, 194, 197, 198, 205, 206, 207, 208, 251, 252, 259, 260, 281, 282] (by decide +kernel) (K' := 0x3c0000001f87861e06019e180018198601818061e067e19f8018cf0cccccc33c00033c0000003c00cc0cc003c3f3) (by decide +kernel)
  have h := h.to (s013__cov hU) 368 [12, 13, 38, 39, 44, 45, 84, 85, 108, 109, 217, 218, 243, 244, 249, 250, 271, 272, 279, 280, 285, 286, 291, 292, 293, 294, 323, 324, 325, 326, 366, 367] (by decide +kernel) (K' := 0xfc0000001fff861e0679ff9980181f9e01818661e067e19f8018cf0cccccc33c30033c3000003c00fcccc003f3f3) (by decide +kernel)
  exact h

end HE.N11.Col
