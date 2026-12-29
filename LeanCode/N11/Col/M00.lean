import N11.Assemble
import N11.Middle.Table
import N11.Cert.M000
import N11.Cert.M001
import N11.Cert.M002
import N11.Cert.M003
import N11.Cert.M004
import N11.Cert.M005
import N11.Cert.M006
import N11.Cert.M007
import N11.Cert.M008
import N11.Cert.M009

/-! The certificates m 000 to 009 as sources of the covering graphs. -/

namespace HE.N11.Cert
cov_certs m000_
cov_certs m001_
cov_certs m002_
cov_certs m003_
cov_certs m004_
cov_certs m005_
cov_certs m006_
cov_certs m007_
cov_certs m008_
cov_certs m009_
end HE.N11.Cert

namespace HE.N11.Col
open HE.N11.Dag HE.N11.Cover HE.N11.Cert

theorem M00_M {P : Conf → Prop} (hU : UB) : Got P Middle.T 0x7fff7c03094c000000001e08387bfdf7fdbbf7c5cf7714ff7f7def79ddedf3dffffff7bfdffbf37fffcf7f1e7fdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff := by
  have h : Got P Middle.T 0 := Got.zero
  have h := h.to (m000__cov hU) 2963 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) (K' := 0xffffffffff) (by decide +kernel)
  have h := h.to (m001__cov hU) 2963 [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 84, 85] (by decide +kernel) (K' := 0x31ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m002__cov hU) 2963 [87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] (by decide +kernel) (K' := 0x7fffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m003__cov hU) 2963 [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 154, 155, 158, 159, 160, 161, 162, 163, 165, 166, 167, 168, 169, 170, 171, 172, 174, 175] (by decide +kernel) (K' := 0xdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m004__cov hU) 2963 [176, 177, 178, 179, 180, 181, 182, 185, 186, 187, 188, 192, 193, 194, 195, 196, 197, 198, 200, 201, 202, 203, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 224] (by decide +kernel) (K' := 0x17fffcf7f1e7fdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m005__cov hU) 2963 [225, 228, 229, 230, 231, 232, 233, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 246, 247, 248, 249, 250, 251, 252, 253, 255, 256, 257, 258, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270] (by decide +kernel) (K' := 0x7ff7bfdffbf37fffcf7f1e7fdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m006__cov hU) 2963 [271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 286, 287, 288, 289, 292, 293, 294, 295, 296, 298, 299, 301, 302, 303, 304, 306, 307, 308, 310, 311, 312, 315, 316, 317, 318, 320] (by decide +kernel) (K' := 0x179ddedf3dffffff7bfdffbf37fffcf7f1e7fdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m007__cov hU) 2963 [321, 322, 323, 325, 326, 327, 328, 330, 331, 332, 333, 334, 336, 337, 338, 339, 340, 341, 342, 344, 345, 346, 347, 348, 349, 350, 351, 354, 356, 360, 361, 362, 364, 365, 366, 368, 369, 370, 371, 374] (by decide +kernel) (K' := 0x4f7714ff7f7def79ddedf3dffffff7bfdffbf37fffcf7f1e7fdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m008__cov hU) 2963 [375, 376, 378, 382, 383, 384, 385, 386, 388, 389, 390, 391, 392, 393, 395, 396, 397, 399, 400, 402, 403, 404, 405, 406, 407, 408, 409, 410, 412, 413, 414, 415, 416, 418, 419, 420, 421, 422, 423, 424] (by decide +kernel) (K' := 0x1fdf7fdbbf7c5cf7714ff7f7def79ddedf3dffffff7bfdffbf37fffcf7f1e7fdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  have h := h.to (m009__cov hU) 2963 [425, 427, 428, 429, 430, 435, 436, 437, 443, 449, 450, 451, 452, 490, 491, 494, 496, 499, 504, 505, 514, 515, 516, 517, 518, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534] (by decide +kernel) (K' := 0x7fff7c03094c000000001e08387bfdf7fdbbf7c5cf7714ff7f7def79ddedf3dffffff7bfdffbf37fffcf7f1e7fdfefcdfc3fffffffffffffb1ff9f7fffffffffffffff) (by decide +kernel)
  exact h

end HE.N11.Col
