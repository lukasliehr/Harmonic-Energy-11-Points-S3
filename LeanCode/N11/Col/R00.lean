import N11.Assemble
import N11.First.Table
import N11.Cert.R000
import N11.Cert.R001
import N11.Cert.R002
import N11.Cert.R003
import N11.Cert.R004
import N11.Cert.R005
import N11.Cert.R006
import N11.Cert.R007
import N11.Cert.R008
import N11.Cert.R009

/-! The certificates r 000 to 009 as sources of the covering graphs. -/

namespace HE.N11.Cert
cov_certs r000_
cov_certs r001_
cov_certs r002_
cov_certs r003_
cov_certs r004_
cov_certs r005_
cov_certs r006_
cov_certs r007_
cov_certs r008_
cov_certs r009_
end HE.N11.Cert

namespace HE.N11.Col
open HE.N11.Dag HE.N11.Cover HE.N11.Cert

theorem R00_Z {P : Conf → Prop} (hU : UB) : Got P First.T 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  have h : Got P First.T 0 := Got.zero
  have h := h.to (r000__cov hU) 2431 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) (K' := 0xffffffffff) (by decide +kernel)
  have h := h.to (r001__cov hU) 2431 [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] (by decide +kernel) (K' := 0xffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r002__cov hU) 2431 [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r003__cov hU) 2431 [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r004__cov hU) 2431 [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r005__cov hU) 2431 [200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r006__cov hU) 2431 [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r007__cov hU) 2431 [280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r008__cov hU) 2431 [320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide +kernel)
  have h := h.to (r009__cov hU) 2431 [360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399] (by decide +kernel) (K' := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide +kernel)
  exact h

end HE.N11.Col
