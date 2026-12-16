import Mathlib
section
namespace ProofMesh.Node_p1110_43_predecessor_padding_v1

namespace MeshP1110Padding

universe u
variable {α : Type u}

private def best (edges : List α) (cost : α → Nat) (cap : Nat) : Nat :=
  edges.foldr (fun edge rest => min (cost edge) rest) cap

private theorem best_le_add_one (edges : List α) (base padded : α → Nat)
    (cap : Nat) (h : ∀ edge ∈ edges, padded edge ≤ base edge + 1) :
    best edges padded cap ≤ best edges base cap + 1 := by
  induction edges with
  | nil => simp [best]
  | cons edge edges ih =>
    simp only [best, List.foldr_cons]
    have hEdge := h edge (by simp)
    have hTail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change best edges padded cap ≤ best edges base cap + 1 at hTail
    change min (padded edge) (best edges padded cap) ≤
      min (base edge) (best edges base cap) + 1
    omega

private theorem best_le_of_mem (edges : List α) (cost : α → Nat) (cap : Nat)
    (edge : α) (h : edge ∈ edges) : best edges cost cap ≤ cost edge := by
  induction edges with
  | nil => simp at h
  | cons first rest ih =>
    change min (cost first) (best rest cost cap) ≤ cost edge
    rcases List.mem_cons.mp h with heq | hrest
    · subst edge
      exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih hrest)

theorem padding_branch (edges : List α) (base padded : α → Nat) (cap : Nat)
    (unchanged : best edges base cap = cap ∨
      ∃ edge ∈ edges, padded edge ≤ best edges base cap) :
    best edges padded cap ≤ best edges base cap := by
  rcases unchanged with hcap | ⟨edge, hmem, hcost⟩
  · rw [hcap]
    clear hcap
    induction edges with
    | nil => exact Nat.le_refl _
    | cons first rest ih =>
      exact Nat.le_trans (Nat.min_le_right _ _) ih
  · exact Nat.le_trans (best_le_of_mem edges padded cap edge hmem) hcost

theorem padding_four_branches {a b c d p q r s : Nat}
    (ha : p ≤ a + 1) (hb : q ≤ b) (hc : r ≤ c) (hd : s ≤ d)
    (hmod : (a + b + c + d) % 4 ≤ 2) :
    (p + q + r + s) / 4 ≤ (a + b + c + d) / 4 := by
  omega

theorem branch_increment_bound (edges : List α) (base padded : α → Nat)
    (cap : Nat) (h : ∀ edge ∈ edges, padded edge ≤ base edge + 1) :
    best edges padded cap ≤ best edges base cap + 1 :=
  best_le_add_one edges base padded cap h

theorem branch_eq_of_unchanged (edges : List α) (base padded : α → Nat)
    (cap : Nat) (h : ∀ edge ∈ edges, padded edge = base edge) :
    best edges padded cap = best edges base cap := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    have hEdge := h edge (List.mem_cons_self ..)
    have hTail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change min (padded edge) (best edges padded cap) =
      min (base edge) (best edges base cap)
    rw [hEdge, hTail]

theorem padding_sum_le (branches : List α) (base padded : α → Nat)
    (touches : α → Bool)
    (h : ∀ u ∈ branches, padded u ≤ base u + (if touches u then 1 else 0)) :
    (branches.map padded).sum ≤ (branches.map base).sum + (branches.filter touches).length := by
  induction branches with
  | nil => simp
  | cons u branches ih =>
    have hu := h u (List.mem_cons_self ..)
    have hTail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases hTouch : touches u <;>
      simp [hTouch, List.sum_cons] at hu ⊢ <;> omega

theorem split_coordinate (c : Fin 4) (i : Fin 524288) :
    (4 * i.val + c.val) % 4 = c.val ∧
      (4 * i.val + c.val) / 4 = i.val ∧ 4 * i.val + c.val < 2097152 := by
  have hc := c.isLt
  have hi := i.isLt
  omega


private theorem min_best_le_of_dom (edges : List α) (base padded : α → Nat) (cap w : Nat)
    (hdom : ∀ e ∈ edges, padded e = base e ∨ w ≤ base e) :
    min w (best edges padded cap) ≤ best edges base cap := by
  induction edges with
  | nil =>
    simp only [best, List.foldr_nil]
    exact Nat.min_le_right _ _
  | cons e rest ih =>
    have he := hdom e (List.mem_cons_self ..)
    have hrest := ih (fun a ha => hdom a (List.mem_cons_of_mem _ ha))
    change min w (min (padded e) (best rest padded cap)) ≤ min (base e) (best rest base cap)
    rcases he with heq | hle
    · rw [heq]
      omega
    · omega

theorem padding_branch_of_witness (edges : List α) (base padded : α → Nat) (cap : Nat)
    (w : α) (hw_mem : w ∈ edges) (hw_eq : padded w = base w)
    (hdom : ∀ e ∈ edges, padded e = base e ∨ base w ≤ base e) :
    best edges padded cap ≤ best edges base cap := by
  have hle_w : best edges padded cap ≤ base w := by
    rw [← hw_eq]
    exact best_le_of_mem edges padded cap w hw_mem
  have hmin : min (base w) (best edges padded cap) = best edges padded cap :=
    Nat.min_eq_right hle_w
  rw [← hmin]
  exact min_best_le_of_dom edges base padded cap (base w) hdom

end MeshP1110Padding


namespace MeshP1110Frontier

private def slot (j : Nat) := (0x6d8134e0c31e8c0161fca032f4e8012eba80084ec80083de8004b448004aea8002e70800119c8000a5e8006b3070061b2700319a7002e707001e687001d5a70062c060061b2600291860028be60015c26000f6e6000c44600084260011f65000c9e5000c445000a5e50000e050011f64000ba2400098640008d2400087840008424000830400081e400080c40007d640007a0400091a30008d2300087830008423000830300081e300080c30007fa30007e830007a0300078e300091a20008ae2000878200086620008422000830200081e200080c20007fa20007d620007c4200076a200088a1000878100085410008421000830100081e100080c10007fa10007e810007d610007c410007b210007a01000710100085a000084800008360000824000081200008000 >>> (28*j)) % 268435456

private def refs (j : Nat) := (0x506000e0200a802600480506802900c53804e6001e00a0c0d00b920024011000c0140d008000700ac02100500161801600343402a00c00191a002801e0168022002004a600020028026300018036019004a00e80100118038012003034010006402f00a0016009801a0038017009c001003400b00300490125d805eb802e4a025b14c018a630018a600f18a630027cb7cf1898013e74b8d15e3866c54181a0264b890deb76cc98a7160274b7ccd880a12e44780fdd3462a8e0e013664b78c989801365bd78c4c00a32e1416ac4f80992deb262027ce96f19b130027cb8af9e3970c54181a0274b8d15f3966c5400a12e03f68c4e007ccd8807ac988082d589f00f9e313001e32626003f68c4e009b325c478dd9313001ebc626004c97121bd6ec98a700cd88068c4e009b2e2437af18a73001e33626003262025bc6298c006ac4f807ce59b15001eb76cc98a71601f3c72e18a8303403d6ec98a700f5e314e60033626003f74d18aa383803c6ec989800d18aa38380314e2c03362a003c70cd8a8303403b00c98a700c539800cd8a83034031506068094b804a00c9898012d8805c01880a94e94b78c4c00a74a5bc626005296f1898012de313001e3130018980060000 >>> (7*j)) % 128

private def offset (j : Nat) := (0x804dfe37f09fa27e09f537cc9f037b4deb279d1e437889e027789db37649d727549d327449ce37309c9371c9c52708dc026f89bc26e89b826d4db326c49ae36b09aa26a09a626909a2268099e2670999365c995264c991263c98d262c989261c985260c98125fc97d25ec97835d4d7235b916a459cd62556dd4ed50b13c64bf5278481d18844990a83fb0f4a3b20e843910df53694d553414c6a3054b7a2d0cb0429a8a15278c98625108e621a07d91dd87161b5065817d85961550514126047210d03f40e583450c4c2f20ad02830988242072015703d80a501900330048001 >>> (14*j)) % 16384

def roster (s : Nat) := let a := offset s
    (a % 16)+16*((List.range (a % 16)).foldr (fun j z => slot (refs (a/16+j))+(z <<< 28)) 0)

private def item (sc : Nat → Nat) (s j : Nat) := (sc s >>> (4+28*(j % (sc s % 16)))) % 2^28

private def g (sc : Nat → Nat) (s j : Nat) := item sc s j % 32

private def b (sc : Nat → Nat) (s j : Nat) : Int := ((item sc s j / 32 : Nat):Int)-1024

private def terminal (j : Nat) := (0x6107c10f8116c83d887b0ed61ae8add107a1ed431e843c956920f221e43ec87690d7215a424416b82c1056e083c0f6819b031e043c07980ed015a028c04473cee59dca53907711ce21dc3eb86b70a2e121c22b80063cec71d8b5b16762c0c56d8a5310761ecc34586830cd618ec239843b07d60f2c1d9835b05660a2c13d8222a645458a79d4f029ac5352a56d49c292b5252a489489a90751eca34546528c75170a2cd455a8aa514ea28944ea89a510ea1f5435a85950aca1454242840501288b10ff21e7435286610b5a16042b6855909c212b4226841d07b20ef41a28341066a0ca418e82cd053a09d4134825d043a07940ac8145022204140006990d2d9a2c33fc679ccf019c7336e66b0cd4999832d6659ccb0195b32b46558ca5193a327064c4c98192b32446460c89990e320e63d8c7798d131a06334c6518c7317262e0c5998ab315462a0c5398a3313a626cc4d189731266240c47188730f261d8c2c985630a26120c22984430826100c0698093000499092d922c23ce46dc8d611a9233045ac8b0115b22b4455889d1138226244c0895912922444460889910e220e43f087b10ef21a2433486390b9217042cc85810ab215442a085390a32144427484e109b2134425c8499090210e41f483c907620d6419c82c105620a2413482510442080403480490072000299052d8a34145827f84f389e0136e26d04d609a9133025c44b5896712c0256c4ad0956129424e849c0937126224c0495892212382460489890e120e23f047b08ef11c0237446b08d111a0233446508c7117422e445c08b3116222c045588aa1150229c45308a31140227444e089b1134225c4498890111c221c43e887910ec21c0435886a10d2219c430885e10ba216442c085610a2213c426884a109221204238845108821084208840101a20244038800068e0b9c16f026b04ce099012f025b04ae09401238234045808380ff01fd03d0079c0f201e003bc076c0eb81cd0396071c0db81b4035e06b00d48198032006380be817a02da05ac0b4816802ce05900b0015e02ba05680ab815202a0052c0a50149028e051409d813a027004dc0990131026004bc096012b02520488090011c0230044c088010e020e03e807680ec01d0039807180e101be037806e80db01b4035c06900d101a0033c06680cb0194031c06200bb017402e005b00b5016602c805880b0015802ac05500a90150029c05300a30144028004e009b0134025c0498090011c021c03e807b00f201d0039007000de01b4036006900cc018802f805900b0015c02a805400a60144028004f0098012c02500490090011c0230045008801080208040001a00240008000 >>> (15*j)) % 32768

private def pair (j : Nat) := (0x9a8df37c5743ee62dcab2d8ac904771b45769d634dd1e45113a759362add6218726894010033261339ad838e0585567741b4566d455d5549e3843cb064974a51924a127635854410f3f4fb3ee1c58cb24210458960a1e860600b994be3b8df01c0558d3c82a1198e0f4310758cf943c0569d0d6d14690ab98ee4137c269800297cdf3d2b49ca5e37c0637e383deb034aaf32eae322ad2fa3543eab3f2aa3aaa939ea839aa737e2096e5a5327058e542faa28fa0c20a6c09c2637c8978dde65594851279a4724e2688b6985414c8ad7c934991f078665962f0a24490f3ccd06f9a73ccd562d8565d925c1634890f300be2068810e0f5714c4da4f0bc2664a2a4de8290921404a73ccdc9021043e7d2f4b949caa5324c26a3e16e0c208800fa760ec3682e612f8572522f3424b4ba1149e5743cdf2025237c8e0f8368ea304963b2609447919725b4380df374d43c0eb21a62204470a426531073ee0720e2e2fa378b54c8aa363ce598a635922463ce5689a5524e349164449cf90ee510b21637c004c9272f8002fcbe4390b328be0b826615634de478a212886204ee128723f0a026495233b0df8e4722023324e061605785632486314d1272609324e102060f852112521d87a0c0c6165956343cf1358be8945788c265662c54d51671855e94c348be47a274591387e131a62419c650f6220f03b39a0521619340c618c5c1a21b81e051921a18c570ce180c6170c02682c265ad684f20a834be43cfb4a52781a090ee0e8202630cc2168570ac2a4c12d178570d4323a4e519c60384df >>> (20*j)) % 1048576

private def address (j : Nat) := (0x7b26b7e189c5ccc1c242840136e1a7439924b7e1abc3b7c13f611881bf42bc42cda1b7e19424b7c1838500007e26cce13f611881aaa3b3a1cb411881cb02a6e3c40251017be6bbc23f610d61bf82cd4189259ac166c8ccc196a4cd81b2e3ba82af230000a803cc61842500009524bc81c7010000cd61cd2182e5b7e1a0a4ccc1ad430d6136e1cd41c7420000cd61cc01afe300008245b7c299a40000ac23cd01c202188136e1be423f6184019aa492243f610d61ab63cd416bc8b7e17fa6cbc13f611881bfc2bd0298a4188136e1b3a1cb82cd81c842bd82c142188136e1bc02aec30000aa43cc219724b7e195a4b7c1cda1b7e1a9e3b7c1cda10000ab03cc41c442cd81c482b802c702b7e194a4b7c1c2c20d6136e1bdc29f24b7e18a65cca13f610d61c042bcc2ada3188136e1bb42ae63188136e1b3a1c1020d6136e1cd41ace3000092a4cc813f611881ac83bec23f61188136e1b3a13f610d61a923cd4196a4b7e1b283b7c19ea49ac1a324b7c13f611881a8c3bb023f610d61bf02bd42b0430000962491c197a40000b523ccc13f610d61a863be0298240000c0c2cca1ae0300009324cbc1c1820d6136e1bac29aa1188136e1bc823f61188193a4bb82c1c2188136e1be82cb82b7e1c802b7c1af830000a983cbe13f6118819aa1a7a33f610d61c002cd419a24c642c082b3a3b0a30d618ba591a4c1029c248ba1ca425d09000067c8b94264c8b7e18d85b96186a50000b223b9614ceb2f616069b961b5e3b103b403b9c21a52314f0a194e4b25312b5017f3001da2247924b643a62338ae1017231106f94b8b6e87a02481a5c9c29b248c45ba027a668f6574a76cc78885a642b6a378e68ce57ee68b05810503ba48cb15936ac83f6d1ed136ee2f50a1a490055be959a9ca0280a3c5c2a5c3c782a5e2c60280658745a582b1c37826c942b102c901b8c272076e82c4c2b701cb427864b583a56320f1522a72e7444cc9419b22c902b9025e29332f54aa0d37ca010061c5c2b842cb4290e2c7c2a50373c750ea2d503c2dc6c27ee29fa4b882c7825881c5c1a4a34a2b2f61536ab9429d24a522b1c390a45ac9704775874faa474c62a945cc350f12f56f6742ad6da7b4c355eab7633dcdc54284c565c87747c882c382a124b8829da429508e2527505f498565c502b7039e24572aa2a463c887e5588179a6a424860514617587a6833a6e9ba41c92ba429a24188136e1b3a1b4c29ca4cb029124c8c251017ca6cac27d66b163410dba427d669ac161894fa1c282c3c2b343ca41c701b7e1cd61b7c17127c302c682b701b4630000ca8200013f610d618ba1ca41ca010000c5c12741586ac34268c8b98269c8c3417667b982a3a4c3418ec50001c9822f61c5820001c9412f61c9012741c882b7e1c6822741c402b7e1c482b7c13f61000036e1b7c1 >>> (16*j)) % 65536

private def token (j : Nat) := (0xba2e7ae250090210641704c110340a0240801c01b92e34fed39fac052abd43eb549eb34feb299ea664aa65fea55fea4afaa394ea3402a02faa0b4a8937e7f36e7436674616709be6e43e664fe5d3fe5d92658926576d25464a549b6434023d2fa3d31cbe530bc504a358ca0b945743c572e0572d0572b4572a057280571c057a7c263fc262cc2628026230261442613826124262f8252f8202f81f37c1e37c1d49c1b37c1b2f81837c162f8152f8142f81243c102f8102f80f2f80e37c0b49c06aec0464803614034080308803648026140258c0249c0249c00280009f8b1b028d57ab76153fad585406b599d84a9ad228a8937ea1a154449e7f49eb69cdd0b8a5894cc09392729a4a4007e928be1fa4a9aa9f8dd3f43e37af0ae29d98648a249c9715cdf25c5737c7b15ec51e8572f87615cbe1d0572607215cdf1c4572e46b15cb51a85737c6115cbb2a42637c55098df15026b944f098be130262284b098df128262f84809ac4114262c043098b910826b9441098df0dc262f81c0326b0800b430be015632a8046d25b00d4cb3c02a12cb0094c9980243caf0094a43cbcb0e5c4f271ac66b23828a8185b248ca25924feb69ced65029c9cd0f3bcdf9ba532faa1985e069d9296192914ef9110fa5a958f66ab906d8f5922c4a88e1922a0a48e12724c758416e58e6437d2643cda2f9c6af281295c4631852890a414a7284b927c9615cdb2f87d15cde2f87315cb92546f15cbe2646e15cbe2685f15cbe2485d15cdf26c5915cbe27487098df2787f09ac422052098f237c50098de2f84d098b921847098be22c44098be2343409a6b0781c0310637c1a0194cafe4d016bea2823009e0a5e3c3ceda77ad1a64fbb662b85537482ac616c94048ca2562b1e64a7e6e779b48ae36969d069d7f58e5843cba2748f929e0502483be4693e649b48990d279b6a10be43532ba2685b8f592406b6a6e2f58ec524c7a84127288931d6109ac9924c6e841272fa7a17e096468e5ceca289a74f92c9f0a2b149c1e46c15ee92687117c5743e412685b15cdb2f8901182672575b566000dd05f2d758c0358d3bb34af0090f9348b15853a81d872575b554ca4e6b22c821126ca15925313baea7a9e67b37c91200479490b37c912384790d0f360be2685f8f6d6a70a2250758be7b3bec498c4583ee2b86e0a48af00e49a44c484c23009b45293947d1c45ebd621694e92046918ab1459bc822067782285725a752d40a690f979f67b5df77a978f25a7e1f7779d4746d69618552127a3e269023452253354be90206831ba6d2ce5e94e5354c7b9ed731c968a81289d05f57c5bed758ca27b1ea7a5d574149012975c63c3ceda08c0393cf03b0eb37c771c6e37b1ea7a5d574149502db6515b531314bd2e49eb15b16a5a53a4811a462ac53138495219a231a7e5e58e3a3e63023aa10a643a124c426cb2448011e33a328b3e69624e9581a0c69ec8b1cfe38a66b1802779cf739cb726d04f92ab3e498e8f9372309e2770b2756497a58ac73ee64870898fda75214449cf8a3e26902347d1ed7798451143a729b8bec24d20a49e30264941ba2f725a760a9ab48a220c438b983605273e0d52fa7a17e09779a3b455da66cc3b6d900d7756d565514c4c52f4b927ac5b4a313ba2cf93d4d1334c1a29a76458fa39735b9633f8e2999e9781a1a6a7e2908620c478bad15895c972863ee6488489881ed6468e5f57c5cd6fb5eca289f2741b169d3e8512c4ae7c289b36c1a7b41725b564b28aa012017d9c06fdb96e1b76dabb502db6168c4928b3ce1f8369624e958d1de70db48ad4850236a3e29a6e1da5d708f124a2cf334a9625295875fe7bdee7b5d6735cc725a2a04a269d8158cf4994d03324b8e47a1ca106d27b424fb3bcee81ce437e631160f7a5c871598a35785d55f57ad59800369e2bb0934b068035a269e0380c42d9d5a5925358e8fa3e4dc35e309e2770b2757b5c960d81a70f83d0d59cadc8946215db4a357a5794cafcf93d4d1334c1a280576667529394e11f4791c46d1945ebd00dde74284a0e2844a123c4ec8709a24e1e9e6017edfa7e5f07b5a467d9ea75922a0a49cdd051542a6a1281cdf210831003e88c3a099e0749d0672ce529474ed3947d1c446cda4ec37ddd0a419c6458fa397c5cd6e8f0fe97ce281602801f7719bc6edaf6b9ad6b1ab6aabca04a5779be6cdb26c1a7b417e5f21559a322c8aa28adb7e1f7789e1781a15d25c931033ee212448511e19805eda79d773dce72dc967a94b7d924fa144aa1177a67a3137491228a2923d691338c53120d304be781d0a417ab22874f1364cac13fa5f38a05b18027fdf671da760580855633d265340cc92e691e8728be007f5fc7ade976d9b6298961540b25012308310e2e7d9e7795e0729c9a41845214450e363e28f8a69b875f6781ba6d19c642ce5d97456959561525455053d4c725a66962bb09354d2c13ea8035cd689a780e0310b67580de9a79d067adf5d25ca0d20848f13b221b706819a1b7e5f7769b4565559ed033ecef3ba07390df2188311c458ba017de90b79855f23c4f1349c68035a29214840fc390e219779c4705b46497a5e55d532838a292b30f13b4ec8709a24e1e9e604a79d7725bf6e5b86d5b45f1708f137491224810f3d8f334ccf33ada7d9dd772676628d5ed745855f57a99afcf5a44ce314c4834c12f80500e047c5d7725a6695a0b79858f13c4d5349c4faa00d735a29214840fc390e219799e4741bd6c5ae6a5a869d74b215ca653d4f1364cd329c4fe3ece8b66c600e007d9e8a79c4709c16d19eb7d795d15d972834810fb30f13b4ec886dc1a06686e007d5f37a5e074dd27419d669906398db79866154a51d39b851d456e04491143e93b0c03 >>> (10*j)) % 1024

private def expand : Nat → Nat → List Nat := Nat.rec (fun j => [terminal j]) (fun _ f j =>
  if j < 517 then [terminal j] else
    let a := pair (j-517)
    f (a % 1024) ++ f (a/1024))

private def recipe (s c : Nat) := let a := address (4*s+c)
    (List.range (a % 32)).flatMap (fun j => expand 10 (token (a/32+j)))

private def steps (sc : Nat → Nat) (s c : Nat) := (recipe s c).map (fun d =>
    let v := d/2048
    let k := d/128 % 16
    ((g sc s v+k, (3:Int)^k*b sc s v-(if k=0 then 0 else 3)),d % 128))

private def scan : Nat → Nat → Bool := Nat.rec (fun _ => false) (fun _ f x =>
  decide (x % 2=1) || (decide (x % 4=0) && f (x/4)))

def ok (sc : Nat → Nat) (s x : Nat) : Bool := (List.finRange 13).any (fun j =>
    scan 11 (((3:Int)^g sc s j.val*(x:Int)+b sc s j.val) % 2097152).toNat)

private def core (s : Nat) := (0x7e57bfdfefffbff70fff9fcd3d896283 : Nat).testBit s

private def reach (e : ((Nat × Int) × Nat)) (c i : Nat) :=
  let k := e.1.1
  let a := (((3:Int)^k*(c:Int)+e.1.2)/4 % 2097152).toNat
  (3^k*i+a) % 2097152

private def rises := ([(1, 760267), (66, 1099962), (70, 183649), (83, 952473), (94, 1652841), (95, 760267), (98, 317491), (104, 183649), (116, 952473)] : List (Nat × Nat))

private def affected := ([(9, 205544), (13, 205544), (13, 598025), (32, 314639), (32, 392311), (32, 1712740), (64, 205544), (65, 205544), (65, 829821), (65, 1269964), (65, 1502981), (75, 943916), (75, 1176933), (76, 392311), (76, 1712740), (79, 829821), (79, 1269964), (99, 734596), (99, 1433647), (104, 943916), (104, 943917), (104, 1176933), (105, 1712741), (107, 1433655), (116, 205544), (122, 943916), (122, 1176933), (124, 106637)] : List (Nat × Nat))

private def touches (sc : Nat → Nat) (s c i : Nat) : Bool :=
  (steps sc s c).any (fun e =>
    let t := reach e c i
    core e.2 && ok sc e.2 t && decide ((e.2, t) ∈ rises))

private def uniqueTouch (sc : Nat → Nat) (sx : Nat × Nat) : Bool :=
  let c := sx.2 % 4
  let i := sx.2 / 4
  ((List.range 4).filter (fun u => touches sc sx.1 c (i + u * 524288))).length == 1

private theorem affected_bound : affected.all (fun sx => decide (sx.1 < 128)) = true := by
  decide +kernel

private theorem steps_target_lt (sc : Nat → Nat) (s c : Nat) {e}
    (he : e ∈ steps sc s c) : e.2 < 128 := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp he
  exact Nat.mod_lt d (by decide)

private theorem touches_congr (sc : Nat → Nat)
    (hsc : ∀ s : Fin 128, sc s.val = roster s.val) {s : Nat} (hs : s < 128)
    (c i : Nat) : touches sc s c i = touches roster s c i := by
  have hSteps : steps sc s c = steps roster s c := by
    simp only [steps, g, b, item, hsc ⟨s, hs⟩]
  unfold touches
  rw [hSteps]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨e, he, h⟩ <;> refine ⟨e, he, ?_⟩
  all_goals
    have heBound := steps_target_lt roster s c he
    simpa only [ok, g, b, item, hsc ⟨e.2, heBound⟩] using h

private theorem canonicalTouches : affected.all (uniqueTouch roster) = true := by
  decide +kernel

theorem oneBranchTouches (sc : Nat → Nat)
    (hsc : ∀ s : Fin 128, sc s.val = roster s.val) :
    affected.all (uniqueTouch sc) = true := by
  apply List.all_eq_true.mpr
  intro sx hmem
  have hs : sx.1 < 128 := of_decide_eq_true (List.all_eq_true.mp affected_bound sx hmem)
  have h : uniqueTouch sc sx = uniqueTouch roster sx := by
    dsimp only [uniqueTouch]
    rw [List.filter_congr (fun u _ =>
      touches_congr sc hsc hs (sx.2 % 4) (sx.2 / 4 + u * 524288))]
  rw [h]
  exact List.all_eq_true.mp canonicalTouches sx hmem



def coreBest (sc : Nat → Nat) (P : Nat → Nat → Nat) (s c i : Nat) : Nat :=
  ((steps sc s c).filter (fun e => core e.2 && ok sc e.2 (reach e c i))).foldr
    (fun e z => min (1024 * e.1.1 + P e.2 (reach e c i)) z) 100000

def coreTotal (sc : Nat → Nat) (P : Nat → Nat → Nat) (s c i : Nat) : Nat :=
  ∑ u : Fin 4, coreBest sc P s c (i + u.val * 524288)

def coreSweep (sc : Nat → Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ => 24000) (fun _ P s x =>
    min 50000 (coreTotal sc P s (x % 4) (x / 4) / 4 - 1291))

private theorem coreBest_congr (sc : Nat → Nat)
    (hsc : ∀ s : Fin 128, sc s.val = roster s.val)
    (P Q : Nat → Nat → Nat) (hPQ : ∀ t x, t < 128 → P t x = Q t x)
    {s : Nat} (hs : s < 128) (c i : Nat) :
    coreBest sc P s c i = coreBest roster Q s c i := by
  have hSteps : steps sc s c = steps roster s c := by
    simp only [steps, g, b, item, hsc ⟨s, hs⟩]
  unfold coreBest
  rw [hSteps]
  have hFlt :
      (steps roster s c).filter (fun e => core e.2 && ok sc e.2 (reach e c i)) =
      (steps roster s c).filter (fun e => core e.2 && ok roster e.2 (reach e c i)) := by
    apply List.filter_congr
    intro e he
    have heBound := steps_target_lt roster s c he
    simp only [ok, g, b, item, hsc ⟨e.2, heBound⟩]
  rw [hFlt]
  refine MeshP1110Padding.branch_eq_of_unchanged _ _ _ 100000 ?_
  intro e he
  have heBound := steps_target_lt roster s c (List.mem_filter.mp he).1
  rw [hPQ e.2 (reach e c i) heBound]

theorem coreTotal_congr (sc : Nat → Nat)
    (hsc : ∀ s : Fin 128, sc s.val = roster s.val)
    (P Q : Nat → Nat → Nat) (hPQ : ∀ t x, t < 128 → P t x = Q t x)
    {s : Nat} (hs : s < 128) (c i : Nat) :
    coreTotal sc P s c i = coreTotal roster Q s c i := by
  unfold coreTotal
  apply Finset.sum_congr rfl
  intro u _
  exact coreBest_congr sc hsc P Q hPQ hs c (i + u.val * 524288)

theorem coreSweep_congr (sc : Nat → Nat)
    (hsc : ∀ s : Fin 128, sc s.val = roster s.val) :
    ∀ d s x, s < 128 → coreSweep sc d s x = coreSweep roster d s x := by
  intro d
  induction d with
  | zero =>
    intro s x _
    rfl
  | succ d ih =>
    intro s x hs
    change min 50000 (coreTotal sc (coreSweep sc d) s (x % 4) (x / 4) / 4 - 1291) =
      min 50000 (coreTotal roster (coreSweep roster d) s (x % 4) (x / 4) / 4 - 1291)
    rw [coreTotal_congr sc hsc (coreSweep sc d) (coreSweep roster d) (fun t y ht => ih t y ht) hs]

private def diff0Cases : List ((Nat × Nat) × Nat × (Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  [ ((9, 205544),   2, (6, 7, 760267),  (0, 66, 1099962))
  , ((13, 205544),  2, (6, 7, 760267),  (0, 66, 1099962))
  , ((13, 598025),  3, (1, 7, 972806),  (4, 66, 1099962))
  , ((32, 314639),  3, (2, 7, 183649),  (2, 104, 183649))
  , ((32, 392311),  0, (2, 7, 882699),  (4, 94, 1652841))
  , ((64, 205544),  2, (6, 7, 760267),  (0, 66, 1099962))
  , ((65, 205544),  2, (6, 7, 760267),  (0, 66, 1099962))
  , ((65, 829821),  1, (1, 7, 98077),   (5, 94, 1652841))
  , ((65, 1502981), 3, (1, 7, 1651523), (3, 104, 183649))
  , ((79, 829821),  1, (1, 7, 98077),   (5, 94, 1652841))
  , ((104, 943917), 1, (1, 7, 183649),  (1, 104, 183649))
  , ((104, 1176933),0, (1, 7, 882699),  (3, 94, 1652841))
  , ((105, 1712741),1, (1, 7, 760267),  (1, 95, 760267))
  , ((116, 205544), 2, (6, 7, 760267),  (0, 66, 1099962)) ]

def diff1Pairs : List (Nat × Nat) :=
  [ (32, 1712740), (65, 1269964), (75, 943916), (75, 1176933)
  , (76, 392311), (76, 1712740), (79, 1269964), (99, 734596)
  , (99, 1433647), (104, 943916), (107, 1433655), (122, 943916)
  , (122, 1176933), (124, 106637) ]

private def checkDiff0Row (row : (Nat × Nat) × Nat × (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  let sx := row.1
  let u0 := row.2.1
  let w := row.2.2.1
  let r := row.2.2.2
  let c := sx.2 % 4
  let i := sx.2 / 4
  let iu := i + u0 * 524288
  let edges := (steps roster sx.1 c).filter (fun e => core e.2 && ok roster e.2 (reach e c iu))
  let hasW := edges.any (fun e =>
    decide (e.1.1 = w.1 ∧ e.2 = w.2.1 ∧ reach e c iu = w.2.2 ∧ (e.2, reach e c iu) ∉ rises))
  let onlyR := edges.all (fun e =>
    decide ((e.2, reach e c iu) ∉ rises ∨ (e.1.1 = r.1 ∧ e.2 = r.2.1 ∧ reach e c iu = r.2.2)))
  let otherClean := (List.range 4).all (fun u =>
    decide (u = u0) || !touches roster sx.1 c (i + u * 524288))
  hasW && onlyR && otherClean

private theorem diff0_row_0 : checkDiff0Row ((9, 205544),   2, (6, 7, 760267),  (0, 66, 1099962)) = true := by decide +kernel
private theorem diff0_row_1 : checkDiff0Row ((13, 205544),  2, (6, 7, 760267),  (0, 66, 1099962)) = true := by decide +kernel
private theorem diff0_row_2 : checkDiff0Row ((13, 598025),  3, (1, 7, 972806),  (4, 66, 1099962)) = true := by decide +kernel
private theorem diff0_row_3 : checkDiff0Row ((32, 314639),  3, (2, 7, 183649),  (2, 104, 183649)) = true := by decide +kernel
private theorem diff0_row_4 : checkDiff0Row ((32, 392311),  0, (2, 7, 882699),  (4, 94, 1652841)) = true := by decide +kernel
private theorem diff0_row_5 : checkDiff0Row ((64, 205544),  2, (6, 7, 760267),  (0, 66, 1099962)) = true := by decide +kernel
private theorem diff0_row_6 : checkDiff0Row ((65, 205544),  2, (6, 7, 760267),  (0, 66, 1099962)) = true := by decide +kernel
private theorem diff0_row_7 : checkDiff0Row ((65, 829821),  1, (1, 7, 98077),   (5, 94, 1652841)) = true := by decide +kernel
private theorem diff0_row_8 : checkDiff0Row ((65, 1502981), 3, (1, 7, 1651523), (3, 104, 183649)) = true := by decide +kernel
private theorem diff0_row_9 : checkDiff0Row ((79, 829821),  1, (1, 7, 98077),   (5, 94, 1652841)) = true := by decide +kernel
private theorem diff0_row_10 : checkDiff0Row ((104, 943917), 1, (1, 7, 183649),  (1, 104, 183649)) = true := by decide +kernel
private theorem diff0_row_11 : checkDiff0Row ((104, 1176933),0, (1, 7, 882699),  (3, 94, 1652841)) = true := by decide +kernel
private theorem diff0_row_12 : checkDiff0Row ((105, 1712741),1, (1, 7, 760267),  (1, 95, 760267)) = true := by decide +kernel
private theorem diff0_row_13 : checkDiff0Row ((116, 205544), 2, (6, 7, 760267),  (0, 66, 1099962)) = true := by decide +kernel
private theorem diff0_valid : diff0Cases.all checkDiff0Row = true := by
  simp only [diff0Cases, List.all_cons, List.all_nil, Bool.and_true,
    diff0_row_0, diff0_row_1, diff0_row_2, diff0_row_3, diff0_row_4, diff0_row_5, diff0_row_6, diff0_row_7, diff0_row_8, diff0_row_9, diff0_row_10, diff0_row_11, diff0_row_12, diff0_row_13]

theorem affected_partition :
    affected.all (fun sx => decide (sx ∈ diff0Cases.map Prod.fst ∨ sx ∈ diff1Pairs)) = true := by
  decide +kernel

/-- Closed sub-proposition 1 of 2: the 7 single-point inequalities on `coreSweep roster 33`. -/
def SevenWitnessBounds : Prop :=
  (6144 + coreSweep roster 33 7 760267 ≤ coreSweep roster 33 66 1099962) ∧
  (1024 + coreSweep roster 33 7 972806 ≤ 4096 + coreSweep roster 33 66 1099962) ∧
  (coreSweep roster 33 7 183649 ≤ coreSweep roster 33 104 183649) ∧
  (coreSweep roster 33 7 882699 ≤ 2048 + coreSweep roster 33 94 1652841) ∧
  (coreSweep roster 33 7 98077 ≤ 4096 + coreSweep roster 33 94 1652841) ∧
  (coreSweep roster 33 7 1651523 ≤ 2048 + coreSweep roster 33 104 183649) ∧
  (coreSweep roster 33 7 760267 ≤ coreSweep roster 33 95 760267)

/-- Closed sub-proposition 2 of 2: the 14 mod-4 residue obligations on `coreTotal roster (coreSweep roster 33)`. -/
def FourteenMod4Bounds : Prop :=
  ∀ sx ∈ diff1Pairs, coreTotal roster (coreSweep roster 33) sx.1 (sx.2 % 4) (sx.2 / 4) % 4 ≤ 2

private theorem diff0_row_ineq (P : Nat → Nat → Nat)
    (h1 : 6144 + P 7 760267 ≤ P 66 1099962)
    (h2 : 1024 + P 7 972806 ≤ 4096 + P 66 1099962)
    (h3 : P 7 183649 ≤ P 104 183649)
    (h4 : P 7 882699 ≤ 2048 + P 94 1652841)
    (h5 : P 7 98077 ≤ 4096 + P 94 1652841)
    (h6 : P 7 1651523 ≤ 2048 + P 104 183649)
    (h7 : P 7 760267 ≤ P 95 760267)
    (row : (Nat × Nat) × Nat × (Nat × Nat × Nat) × (Nat × Nat × Nat))
    (hrow : row ∈ diff0Cases) :
    1024 * row.2.2.1.1 + P row.2.2.1.2.1 row.2.2.1.2.2 ≤
      1024 * row.2.2.2.1 + P row.2.2.2.2.1 row.2.2.2.2.2 := by
  simp only [diff0Cases, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    omega

private theorem diff0_case_no_increase_of_P (P : Nat → Nat → Nat)
    (h1 : 6144 + P 7 760267 ≤ P 66 1099962)
    (h2 : 1024 + P 7 972806 ≤ 4096 + P 66 1099962)
    (h3 : P 7 183649 ≤ P 104 183649)
    (h4 : P 7 882699 ≤ 2048 + P 94 1652841)
    (h5 : P 7 98077 ≤ 4096 + P 94 1652841)
    (h6 : P 7 1651523 ≤ 2048 + P 104 183649)
    (h7 : P 7 760267 ≤ P 95 760267)
    (row : (Nat × Nat) × Nat × (Nat × Nat × Nat) × (Nat × Nat × Nat))
    (hrow : row ∈ diff0Cases) :
    coreTotal roster (fun t x => P t x + (if (t, x) ∈ rises then 1 else 0))
        row.1.1 (row.1.2 % 4) (row.1.2 / 4) ≤
      coreTotal roster P row.1.1 (row.1.2 % 4) (row.1.2 / 4) := by
  have hchk := List.all_eq_true.mp diff0_valid row hrow
  unfold checkDiff0Row at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hHasW, hOnlyR⟩, hOtherClean⟩
  have hW_lt_R := diff0_row_ineq P h1 h2 h3 h4 h5 h6 h7 row hrow
  unfold coreTotal
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : u.val = row.2.1
  · rw [hu]
    unfold coreBest
    obtain ⟨w, hw_mem, hw_prop⟩ := List.any_eq_true.mp hHasW
    simp only [decide_eq_true_eq] at hw_prop
    rcases hw_prop with ⟨hw_k, hw_t, hw_r, hw_nr⟩
    refine MeshP1110Padding.padding_branch_of_witness _ _ _ 100000 w hw_mem ?_ ?_
    · simp only [hw_nr, ↓reduceIte, Nat.add_zero]
    · intro e he
      have he_ok := of_decide_eq_true (List.all_eq_true.mp hOnlyR e he)
      rcases he_ok with hnr | ⟨hr_k, hr_t, hr_r⟩
      · left; simp only [hnr, ↓reduceIte, Nat.add_zero]
      · right
        change 1024 * w.1.1 + P w.2 (reach w (row.1.2 % 4) (row.1.2 / 4 + row.2.1 * 524288)) ≤
          1024 * e.1.1 + P e.2 (reach e (row.1.2 % 4) (row.1.2 / 4 + row.2.1 * 524288))
        rw [hw_k, hw_t, hw_r, hr_k, hr_t, hr_r]
        exact hW_lt_R
  · have hu_mem : u.val ∈ List.range 4 := List.mem_range.mpr u.isLt
    have hclean := List.all_eq_true.mp hOtherClean u.val hu_mem
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hclean
    have hnotTouch : touches roster row.1.1 (row.1.2 % 4) (row.1.2 / 4 + u.val * 524288) = false :=
      hclean.resolve_left hu
    apply le_of_eq
    unfold coreBest
    refine MeshP1110Padding.branch_eq_of_unchanged _ _ _ 100000 ?_
    intro e he
    obtain ⟨heSteps, heValid⟩ := List.mem_filter.mp he
    have hn : (e.2, reach e (row.1.2 % 4) (row.1.2 / 4 + u.val * 524288)) ∉ rises := by
      intro hHit
      have hYes : touches roster row.1.1 (row.1.2 % 4) (row.1.2 / 4 + u.val * 524288) = true := by
        apply List.any_eq_true.mpr
        exact ⟨e, heSteps, by simp only [heValid, Bool.true_and, hHit, decide_true]⟩
      simp [hnotTouch] at hYes
    simp only [hn, ↓reduceIte, Nat.add_zero]

theorem diff0_case_no_increase
    (hSeven : SevenWitnessBounds)
    (row : (Nat × Nat) × Nat × (Nat × Nat × Nat) × (Nat × Nat × Nat))
    (hrow : row ∈ diff0Cases) :
    coreTotal roster (fun t x => coreSweep roster 33 t x + (if (t, x) ∈ rises then 1 else 0))
        row.1.1 (row.1.2 % 4) (row.1.2 / 4) ≤
      coreTotal roster (coreSweep roster 33) row.1.1 (row.1.2 % 4) (row.1.2 / 4) := by
  rcases hSeven with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact diff0_case_no_increase_of_P (coreSweep roster 33) h1 h2 h3 h4 h5 h6 h7 row hrow

end MeshP1110Frontier

theorem goal : (
  let slot (j : ℕ) := (0x6d8134e0c31e8c0161fca032f4e8012eba80084ec80083de8004b448004aea8002e70800119c8000a5e8006b3070061b2700319a7002e707001e687001d5a70062c060061b2600291860028be60015c26000f6e6000c44600084260011f65000c9e5000c445000a5e50000e050011f64000ba2400098640008d2400087840008424000830400081e400080c40007d640007a0400091a30008d2300087830008423000830300081e300080c30007fa30007e830007a0300078e300091a20008ae2000878200086620008422000830200081e200080c20007fa20007d620007c4200076a200088a1000878100085410008421000830100081e100080c10007fa10007e810007d610007c410007b210007a01000710100085a000084800008360000824000081200008000 >>> (28*j)) % 268435456
  let refs (j : ℕ) := (0x506000e0200a802600480506802900c53804e6001e00a0c0d00b920024011000c0140d008000700ac02100500161801600343402a00c00191a002801e0168022002004a600020028026300018036019004a00e80100118038012003034010006402f00a0016009801a0038017009c001003400b00300490125d805eb802e4a025b14c018a630018a600f18a630027cb7cf1898013e74b8d15e3866c54181a0264b890deb76cc98a7160274b7ccd880a12e44780fdd3462a8e0e013664b78c989801365bd78c4c00a32e1416ac4f80992deb262027ce96f19b130027cb8af9e3970c54181a0274b8d15f3966c5400a12e03f68c4e007ccd8807ac988082d589f00f9e313001e32626003f68c4e009b325c478dd9313001ebc626004c97121bd6ec98a700cd88068c4e009b2e2437af18a73001e33626003262025bc6298c006ac4f807ce59b15001eb76cc98a71601f3c72e18a8303403d6ec98a700f5e314e60033626003f74d18aa383803c6ec989800d18aa38380314e2c03362a003c70cd8a8303403b00c98a700c539800cd8a83034031506068094b804a00c9898012d8805c01880a94e94b78c4c00a74a5bc626005296f1898012de313001e3130018980060000 >>> (7*j)) % 128
  let offset (j : ℕ) := (0x804dfe37f09fa27e09f537cc9f037b4deb279d1e437889e027789db37649d727549d327449ce37309c9371c9c52708dc026f89bc26e89b826d4db326c49ae36b09aa26a09a626909a2268099e2670999365c995264c991263c98d262c989261c985260c98125fc97d25ec97835d4d7235b916a459cd62556dd4ed50b13c64bf5278481d18844990a83fb0f4a3b20e843910df53694d553414c6a3054b7a2d0cb0429a8a15278c98625108e621a07d91dd87161b5065817d85961550514126047210d03f40e583450c4c2f20ad02830988242072015703d80a501900330048001 >>> (14*j)) % 16384
  let roster (s : ℕ) := let a := offset s
    (a % 16)+16*((List.range (a % 16)).foldr (fun j z => slot (refs (a/16+j))+(z <<< 28)) 0)
  ∀ (sc : ℕ → ℕ), (∀ s : Fin 128, sc s.val=roster s.val) →
  let item (s j : ℕ) := (sc s >>> (4+28*(j % (sc s % 16)))) % 2^28
  let g (s j : ℕ) := item s j % 32
  let b (s j : ℕ) : ℤ := ((item s j / 32 : ℕ):ℤ)-1024
  let terminal (j : ℕ) := (0x6107c10f8116c83d887b0ed61ae8add107a1ed431e843c956920f221e43ec87690d7215a424416b82c1056e083c0f6819b031e043c07980ed015a028c04473cee59dca53907711ce21dc3eb86b70a2e121c22b80063cec71d8b5b16762c0c56d8a5310761ecc34586830cd618ec239843b07d60f2c1d9835b05660a2c13d8222a645458a79d4f029ac5352a56d49c292b5252a489489a90751eca34546528c75170a2cd455a8aa514ea28944ea89a510ea1f5435a85950aca1454242840501288b10ff21e7435286610b5a16042b6855909c212b4226841d07b20ef41a28341066a0ca418e82cd053a09d4134825d043a07940ac8145022204140006990d2d9a2c33fc679ccf019c7336e66b0cd4999832d6659ccb0195b32b46558ca5193a327064c4c98192b32446460c89990e320e63d8c7798d131a06334c6518c7317262e0c5998ab315462a0c5398a3313a626cc4d189731266240c47188730f261d8c2c985630a26120c22984430826100c0698093000499092d922c23ce46dc8d611a9233045ac8b0115b22b4455889d1138226244c0895912922444460889910e220e43f087b10ef21a2433486390b9217042cc85810ab215442a085390a32144427484e109b2134425c8499090210e41f483c907620d6419c82c105620a2413482510442080403480490072000299052d8a34145827f84f389e0136e26d04d609a9133025c44b5896712c0256c4ad0956129424e849c0937126224c0495892212382460489890e120e23f047b08ef11c0237446b08d111a0233446508c7117422e445c08b3116222c045588aa1150229c45308a31140227444e089b1134225c4498890111c221c43e887910ec21c0435886a10d2219c430885e10ba216442c085610a2213c426884a109221204238845108821084208840101a20244038800068e0b9c16f026b04ce099012f025b04ae09401238234045808380ff01fd03d0079c0f201e003bc076c0eb81cd0396071c0db81b4035e06b00d48198032006380be817a02da05ac0b4816802ce05900b0015e02ba05680ab815202a0052c0a50149028e051409d813a027004dc0990131026004bc096012b02520488090011c0230044c088010e020e03e807680ec01d0039807180e101be037806e80db01b4035c06900d101a0033c06680cb0194031c06200bb017402e005b00b5016602c805880b0015802ac05500a90150029c05300a30144028004e009b0134025c0498090011c021c03e807b00f201d0039007000de01b4036006900cc018802f805900b0015c02a805400a60144028004f0098012c02500490090011c0230045008801080208040001a00240008000 >>> (15*j)) % 32768
  let pair (j : ℕ) := (0x9a8df37c5743ee62dcab2d8ac904771b45769d634dd1e45113a759362add6218726894010033261339ad838e0585567741b4566d455d5549e3843cb064974a51924a127635854410f3f4fb3ee1c58cb24210458960a1e860600b994be3b8df01c0558d3c82a1198e0f4310758cf943c0569d0d6d14690ab98ee4137c269800297cdf3d2b49ca5e37c0637e383deb034aaf32eae322ad2fa3543eab3f2aa3aaa939ea839aa737e2096e5a5327058e542faa28fa0c20a6c09c2637c8978dde65594851279a4724e2688b6985414c8ad7c934991f078665962f0a24490f3ccd06f9a73ccd562d8565d925c1634890f300be2068810e0f5714c4da4f0bc2664a2a4de8290921404a73ccdc9021043e7d2f4b949caa5324c26a3e16e0c208800fa760ec3682e612f8572522f3424b4ba1149e5743cdf2025237c8e0f8368ea304963b2609447919725b4380df374d43c0eb21a62204470a426531073ee0720e2e2fa378b54c8aa363ce598a635922463ce5689a5524e349164449cf90ee510b21637c004c9272f8002fcbe4390b328be0b826615634de478a212886204ee128723f0a026495233b0df8e4722023324e061605785632486314d1272609324e102060f852112521d87a0c0c6165956343cf1358be8945788c265662c54d51671855e94c348be47a274591387e131a62419c650f6220f03b39a0521619340c618c5c1a21b81e051921a18c570ce180c6170c02682c265ad684f20a834be43cfb4a52781a090ee0e8202630cc2168570ac2a4c12d178570d4323a4e519c60384df >>> (20*j)) % 1048576
  let address (j : ℕ) := (0x7b26b7e189c5ccc1c242840136e1a7439924b7e1abc3b7c13f611881bf42bc42cda1b7e19424b7c1838500007e26cce13f611881aaa3b3a1cb411881cb02a6e3c40251017be6bbc23f610d61bf82cd4189259ac166c8ccc196a4cd81b2e3ba82af230000a803cc61842500009524bc81c7010000cd61cd2182e5b7e1a0a4ccc1ad430d6136e1cd41c7420000cd61cc01afe300008245b7c299a40000ac23cd01c202188136e1be423f6184019aa492243f610d61ab63cd416bc8b7e17fa6cbc13f611881bfc2bd0298a4188136e1b3a1cb82cd81c842bd82c142188136e1bc02aec30000aa43cc219724b7e195a4b7c1cda1b7e1a9e3b7c1cda10000ab03cc41c442cd81c482b802c702b7e194a4b7c1c2c20d6136e1bdc29f24b7e18a65cca13f610d61c042bcc2ada3188136e1bb42ae63188136e1b3a1c1020d6136e1cd41ace3000092a4cc813f611881ac83bec23f61188136e1b3a13f610d61a923cd4196a4b7e1b283b7c19ea49ac1a324b7c13f611881a8c3bb023f610d61bf02bd42b0430000962491c197a40000b523ccc13f610d61a863be0298240000c0c2cca1ae0300009324cbc1c1820d6136e1bac29aa1188136e1bc823f61188193a4bb82c1c2188136e1be82cb82b7e1c802b7c1af830000a983cbe13f6118819aa1a7a33f610d61c002cd419a24c642c082b3a3b0a30d618ba591a4c1029c248ba1ca425d09000067c8b94264c8b7e18d85b96186a50000b223b9614ceb2f616069b961b5e3b103b403b9c21a52314f0a194e4b25312b5017f3001da2247924b643a62338ae1017231106f94b8b6e87a02481a5c9c29b248c45ba027a668f6574a76cc78885a642b6a378e68ce57ee68b05810503ba48cb15936ac83f6d1ed136ee2f50a1a490055be959a9ca0280a3c5c2a5c3c782a5e2c60280658745a582b1c37826c942b102c901b8c272076e82c4c2b701cb427864b583a56320f1522a72e7444cc9419b22c902b9025e29332f54aa0d37ca010061c5c2b842cb4290e2c7c2a50373c750ea2d503c2dc6c27ee29fa4b882c7825881c5c1a4a34a2b2f61536ab9429d24a522b1c390a45ac9704775874faa474c62a945cc350f12f56f6742ad6da7b4c355eab7633dcdc54284c565c87747c882c382a124b8829da429508e2527505f498565c502b7039e24572aa2a463c887e5588179a6a424860514617587a6833a6e9ba41c92ba429a24188136e1b3a1b4c29ca4cb029124c8c251017ca6cac27d66b163410dba427d669ac161894fa1c282c3c2b343ca41c701b7e1cd61b7c17127c302c682b701b4630000ca8200013f610d618ba1ca41ca010000c5c12741586ac34268c8b98269c8c3417667b982a3a4c3418ec50001c9822f61c5820001c9412f61c9012741c882b7e1c6822741c402b7e1c482b7c13f61000036e1b7c1 >>> (16*j)) % 65536
  let token (j : ℕ) := (0xba2e7ae250090210641704c110340a0240801c01b92e34fed39fac052abd43eb549eb34feb299ea664aa65fea55fea4afaa394ea3402a02faa0b4a8937e7f36e7436674616709be6e43e664fe5d3fe5d92658926576d25464a549b6434023d2fa3d31cbe530bc504a358ca0b945743c572e0572d0572b4572a057280571c057a7c263fc262cc2628026230261442613826124262f8252f8202f81f37c1e37c1d49c1b37c1b2f81837c162f8152f8142f81243c102f8102f80f2f80e37c0b49c06aec0464803614034080308803648026140258c0249c0249c00280009f8b1b028d57ab76153fad585406b599d84a9ad228a8937ea1a154449e7f49eb69cdd0b8a5894cc09392729a4a4007e928be1fa4a9aa9f8dd3f43e37af0ae29d98648a249c9715cdf25c5737c7b15ec51e8572f87615cbe1d0572607215cdf1c4572e46b15cb51a85737c6115cbb2a42637c55098df15026b944f098be130262284b098df128262f84809ac4114262c043098b910826b9441098df0dc262f81c0326b0800b430be015632a8046d25b00d4cb3c02a12cb0094c9980243caf0094a43cbcb0e5c4f271ac66b23828a8185b248ca25924feb69ced65029c9cd0f3bcdf9ba532faa1985e069d9296192914ef9110fa5a958f66ab906d8f5922c4a88e1922a0a48e12724c758416e58e6437d2643cda2f9c6af281295c4631852890a414a7284b927c9615cdb2f87d15cde2f87315cb92546f15cbe2646e15cbe2685f15cbe2485d15cdf26c5915cbe27487098df2787f09ac422052098f237c50098de2f84d098b921847098be22c44098be2343409a6b0781c0310637c1a0194cafe4d016bea2823009e0a5e3c3ceda77ad1a64fbb662b85537482ac616c94048ca2562b1e64a7e6e779b48ae36969d069d7f58e5843cba2748f929e0502483be4693e649b48990d279b6a10be43532ba2685b8f592406b6a6e2f58ec524c7a84127288931d6109ac9924c6e841272fa7a17e096468e5ceca289a74f92c9f0a2b149c1e46c15ee92687117c5743e412685b15cdb2f8901182672575b566000dd05f2d758c0358d3bb34af0090f9348b15853a81d872575b554ca4e6b22c821126ca15925313baea7a9e67b37c91200479490b37c912384790d0f360be2685f8f6d6a70a2250758be7b3bec498c4583ee2b86e0a48af00e49a44c484c23009b45293947d1c45ebd621694e92046918ab1459bc822067782285725a752d40a690f979f67b5df77a978f25a7e1f7779d4746d69618552127a3e269023452253354be90206831ba6d2ce5e94e5354c7b9ed731c968a81289d05f57c5bed758ca27b1ea7a5d574149012975c63c3ceda08c0393cf03b0eb37c771c6e37b1ea7a5d574149502db6515b531314bd2e49eb15b16a5a53a4811a462ac53138495219a231a7e5e58e3a3e63023aa10a643a124c426cb2448011e33a328b3e69624e9581a0c69ec8b1cfe38a66b1802779cf739cb726d04f92ab3e498e8f9372309e2770b2756497a58ac73ee64870898fda75214449cf8a3e26902347d1ed7798451143a729b8bec24d20a49e30264941ba2f725a760a9ab48a220c438b983605273e0d52fa7a17e09779a3b455da66cc3b6d900d7756d565514c4c52f4b927ac5b4a313ba2cf93d4d1334c1a29a76458fa39735b9633f8e2999e9781a1a6a7e2908620c478bad15895c972863ee6488489881ed6468e5f57c5cd6fb5eca289f2741b169d3e8512c4ae7c289b36c1a7b41725b564b28aa012017d9c06fdb96e1b76dabb502db6168c4928b3ce1f8369624e958d1de70db48ad4850236a3e29a6e1da5d708f124a2cf334a9625295875fe7bdee7b5d6735cc725a2a04a269d8158cf4994d03324b8e47a1ca106d27b424fb3bcee81ce437e631160f7a5c871598a35785d55f57ad59800369e2bb0934b068035a269e0380c42d9d5a5925358e8fa3e4dc35e309e2770b2757b5c960d81a70f83d0d59cadc8946215db4a357a5794cafcf93d4d1334c1a280576667529394e11f4791c46d1945ebd00dde74284a0e2844a123c4ec8709a24e1e9e6017edfa7e5f07b5a467d9ea75922a0a49cdd051542a6a1281cdf210831003e88c3a099e0749d0672ce529474ed3947d1c446cda4ec37ddd0a419c6458fa397c5cd6e8f0fe97ce281602801f7719bc6edaf6b9ad6b1ab6aabca04a5779be6cdb26c1a7b417e5f21559a322c8aa28adb7e1f7789e1781a15d25c931033ee212448511e19805eda79d773dce72dc967a94b7d924fa144aa1177a67a3137491228a2923d691338c53120d304be781d0a417ab22874f1364cac13fa5f38a05b18027fdf671da760580855633d265340cc92e691e8728be007f5fc7ade976d9b6298961540b25012308310e2e7d9e7795e0729c9a41845214450e363e28f8a69b875f6781ba6d19c642ce5d97456959561525455053d4c725a66962bb09354d2c13ea8035cd689a780e0310b67580de9a79d067adf5d25ca0d20848f13b221b706819a1b7e5f7769b4565559ed033ecef3ba07390df2188311c458ba017de90b79855f23c4f1349c68035a29214840fc390e219779c4705b46497a5e55d532838a292b30f13b4ec8709a24e1e9e604a79d7725bf6e5b86d5b45f1708f137491224810f3d8f334ccf33ada7d9dd772676628d5ed745855f57a99afcf5a44ce314c4834c12f80500e047c5d7725a6695a0b79858f13c4d5349c4faa00d735a29214840fc390e219799e4741bd6c5ae6a5a869d74b215ca653d4f1364cd329c4fe3ece8b66c600e007d9e8a79c4709c16d19eb7d795d15d972834810fb30f13b4ec886dc1a06686e007d5f37a5e074dd27419d669906398db79866154a51d39b851d456e04491143e93b0c03 >>> (10*j)) % 1024
  let expand : ℕ → ℕ → List ℕ := Nat.rec (fun j => [terminal j]) (fun _ f j =>
    if j < 517 then [terminal j] else
      let a := pair (j-517)
      f (a % 1024) ++ f (a/1024))
  let recipe (s c : ℕ) := let a := address (4*s+c)
    (List.range (a % 32)).flatMap (fun j => expand 10 (token (a/32+j)))
  let steps (s c : ℕ) := (recipe s c).map (fun d =>
    let v := d/2048
    let k := d/128 % 16
    ((g s v+k, (3:ℤ)^k*b s v-(if k=0 then 0 else 3)),d % 128))
  let scan : ℕ → ℕ → Bool := Nat.rec (fun _ => false) (fun _ f x =>
    decide (x % 2=1) || (decide (x % 4=0) && f (x/4)))
  let ok (s x : ℕ) : Bool := (List.finRange 13).any (fun j =>
    scan 11 (((3:ℤ)^g s j.val*(x:ℤ)+b s j.val) % 2097152).toNat)
  let core (s : ℕ) := (0x7e57bfdfefffbff70fff9fcd3d896283 : ℕ).testBit s
  let reach (e : ((ℕ × ℤ) × ℕ)) (c i : ℕ) :=
    let k := e.1.1
    let a := (((3:ℤ)^k*(c:ℤ)+e.1.2)/4 % 2097152).toNat
    (3^k*i+a) % 2097152
  let coreBest (P : ℕ → ℕ → ℕ) (s c i : ℕ) :=
    ((steps s c).filter (fun e => core e.2 && ok e.2 (reach e c i))).foldr
      (fun e z => min (1024 * e.1.1 + P e.2 (reach e c i)) z) 100000
  let coreTotal (P : ℕ → ℕ → ℕ) (s c i : ℕ) : ℕ :=
    ∑ u : Fin 4, coreBest P s c (i + u.val * 524288)
  let coreSweep : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun _ _ => 24000) (fun _ P s x =>
    min 50000 (coreTotal P s (x % 4) (x / 4) / 4 - 1291))
  let rises := ([(1, 760267), (66, 1099962), (70, 183649), (83, 952473), (94, 1652841), (95, 760267), (98, 317491), (104, 183649), (116, 952473)] : List (ℕ × ℕ))
  let affected := ([(9, 205544), (13, 205544), (13, 598025), (32, 314639), (32, 392311), (32, 1712740), (64, 205544), (65, 205544), (65, 829821), (65, 1269964), (65, 1502981), (75, 943916), (75, 1176933), (76, 392311), (76, 1712740), (79, 829821), (79, 1269964), (99, 734596), (99, 1433647), (104, 943916), (104, 943917), (104, 1176933), (105, 1712741), (107, 1433655), (116, 205544), (122, 943916), (122, 1176933), (124, 106637)] : List (ℕ × ℕ))
  ∀ d : ℕ, d = 34 → ∀ (s : Fin 128) (c : Fin 4) (i : Fin 524288),
    core s.val = true → ok s.val (4 * i.val + c.val) = true → (s.val, 4 * i.val + c.val) ∈ affected →
    coreTotal (fun t x => coreSweep (d - 1) t x + (if (t, x) ∈ rises then 1 else 0)) s.val c.val i.val / 4 ≤
      coreTotal (coreSweep (d - 1)) s.val c.val i.val / 4
) :=
  by
    intro slot refs offset roster sc hsc item g b terminal pair address token expand recipe steps scan ok core reach coreBest coreTotal coreSweep rises affected d hd s c i hs hok hmem
    have hfront : affected.all (fun sx =>
        let c := sx.2 % 4
        let i := sx.2 / 4
        ((List.range 4).filter (fun u =>
          (steps sx.1 c).any (fun e =>
            let t := reach e c (i + u * 524288)
            core e.2 && ok e.2 t && decide ((e.2, t) ∈ rises)))).length == 1) = true :=
      MeshP1110Frontier.oneBranchTouches sc hsc
    let P := coreSweep (d - 1)
    let Padded := fun t x => P t x + (if (t, x) ∈ rises then 1 else 0)
    let idx := fun u : ℕ => i.val + u * 524288
    let Touch := fun u : ℕ => (steps s.val c.val).any (fun e =>
      let t := reach e c.val (idx u)
      core e.2 && ok e.2 t && decide ((e.2, t) ∈ rises))
    let Base := fun u : ℕ => coreBest P s.val c.val (idx u)
    let Next := fun u : ℕ => coreBest Padded s.val c.val (idx u)
    have hcoord := MeshP1110Padding.split_coordinate c i
    have hrow := List.all_eq_true.mp hfront (s.val, 4 * i.val + c.val) hmem
    simp only [hcoord.1, hcoord.2.1, beq_iff_eq] at hrow
    have hcount : ((List.range 4).filter Touch).length = 1 := hrow
    have hpoint : ∀ u ∈ List.range 4, Next u ≤ Base u + (if Touch u then 1 else 0) := by
      intro u _
      let Edges := (steps s.val c.val).filter
        (fun e => core e.2 && ok e.2 (reach e c.val (idx u)))
      let B := fun e : (ℕ × ℤ) × ℕ => 1024 * e.1.1 + P e.2 (reach e c.val (idx u))
      let N := fun e : (ℕ × ℤ) × ℕ => 1024 * e.1.1 + Padded e.2 (reach e c.val (idx u))
      cases hTouch : Touch u with
      | false =>
        simp only [hTouch, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        apply le_of_eq
        refine MeshP1110Padding.branch_eq_of_unchanged Edges B N 100000 ?_
        intro e he
        obtain ⟨heSteps, heValid⟩ := List.mem_filter.mp he
        have hn : (e.2, reach e c.val (idx u)) ∉ rises := by
          intro hHit
          have hYes : Touch u = true := by
            apply List.any_eq_true.mpr
            exact ⟨e, heSteps, by simp only [heValid, Bool.true_and, hHit, decide_true]⟩
          simp [hTouch] at hYes
        simp only [N, B, Padded, hn, ↓reduceIte, Nat.add_zero]
      | true =>
        simp only [hTouch, ↓reduceIte]
        refine MeshP1110Padding.branch_increment_bound Edges B N 100000 ?_
        intro e _
        dsimp only [N, B, Padded]
        split <;> omega
    have hsum (Q : ℕ → ℕ → ℕ) :
        coreTotal Q s.val c.val i.val =
          ((List.range 4).map (fun u => coreBest Q s.val c.val (idx u))).sum := by
      let C := fun u : ℕ => coreBest Q s.val c.val (idx u)
      change (∑ u : Fin 4, C u.val) = [C 0, C 1, C 2, C 3].sum
      rw [Fin.sum_univ_four]
      change C 0 + C 1 + C 2 + C 3 = [C 0, C 1, C 2, C 3].sum
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]
    have hdelta : coreTotal Padded s.val c.val i.val ≤ coreTotal P s.val c.val i.val + 1 := by
      rw [hsum Padded, hsum P]
      exact hcount ▸ MeshP1110Padding.padding_sum_le (List.range 4) Base Next Touch hpoint
    have hSeven : MeshP1110Frontier.SevenWitnessBounds := by
      sorry
    have hFourteen : MeshP1110Frontier.FourteenMod4Bounds := by
      sorry
    have hP_eq : ∀ t x, t < 128 → P t x = MeshP1110Frontier.coreSweep MeshP1110Frontier.roster (d - 1) t x := by
      intro t x ht
      exact MeshP1110Frontier.coreSweep_congr sc hsc (d - 1) t x ht
    have hTotP : coreTotal P s.val c.val i.val =
        MeshP1110Frontier.coreTotal MeshP1110Frontier.roster
          (MeshP1110Frontier.coreSweep MeshP1110Frontier.roster (d - 1)) s.val c.val i.val :=
      MeshP1110Frontier.coreTotal_congr sc hsc P _ hP_eq s.isLt c.val i.val
    have hTotPad : coreTotal Padded s.val c.val i.val =
        MeshP1110Frontier.coreTotal MeshP1110Frontier.roster
          (fun t x => MeshP1110Frontier.coreSweep MeshP1110Frontier.roster (d - 1) t x + (if (t, x) ∈ rises then 1 else 0))
          s.val c.val i.val := by
      refine MeshP1110Frontier.coreTotal_congr sc hsc Padded _ ?_ s.isLt c.val i.val
      intro t x ht
      simp only [Padded, hP_eq t x ht]
    have hcert : coreTotal Padded s.val c.val i.val ≤ coreTotal P s.val c.val i.val ∨
        coreTotal P s.val c.val i.val % 4 ≤ 2 := by
      rw [hTotPad, hTotP]
      have hd1 : d - 1 = 33 := by omega
      rw [hd1]
      have hpart := of_decide_eq_true
        (List.all_eq_true.mp MeshP1110Frontier.affected_partition (s.val, 4 * i.val + c.val) hmem)
      rcases hpart with hD0 | hD1
      · left
        obtain ⟨row, hrow_mem, hrow_eq⟩ := List.mem_map.mp hD0
        have hres := MeshP1110Frontier.diff0_case_no_increase hSeven row hrow_mem
        rw [hrow_eq, hcoord.1, hcoord.2.1] at hres
        exact hres
      · right
        have hres := hFourteen (s.val, 4 * i.val + c.val) hD1
        rw [hcoord.1, hcoord.2.1] at hres
        exact hres
    change coreTotal Padded s.val c.val i.val / 4 ≤ coreTotal P s.val c.val i.val / 4
    rcases hcert with hNoChange | hResidue <;> omega
end ProofMesh.Node_p1110_43_predecessor_padding_v1
end
