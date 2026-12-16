import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace GoldbachFourPackedFinite

private def witness (data i : ℕ) : ℕ := (data >>> (8 * i)) % 256

private def Checked (data i half : ℕ) : Prop :=
  let p := witness data i
  2 ≤ half → p.Prime ∧ (2 * half - p).Prime ∧ p ≤ 2 * half

private instance (data i half : ℕ) : Decidable (Checked data i half) := by
  unfold Checked
  infer_instance

private def Verified (half : ℕ) : Prop :=
  2 ≤ half → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * half

private theorem witness_sound {data i half : ℕ} (hc : Checked data i half) : Verified half := by
  intro hhalf
  obtain ⟨hp, hq, hle⟩ := hc hhalf
  exact ⟨witness data i, 2 * half - witness data i, hp, hq, Nat.add_sub_of_le hle⟩

private def VerifiedBlocks (start count : ℕ) : Prop :=
  ∀ (j : Fin count) (i : Fin 64), Verified ((start + (j : ℕ)) * 64 + (i : ℕ))

private theorem joinBlocks {start left right : ℕ}
    (hl : VerifiedBlocks start left) (hr : VerifiedBlocks (start + left) right) :
    VerifiedBlocks start (left + right) := by
  intro j i
  by_cases hj : (j : ℕ) < left
  · exact hl ⟨j, hj⟩ i
  · have hright : (j : ℕ) - left < right := by omega
    have heq : start + left + ((j : ℕ) - left) = start + (j : ℕ) := by omega
    simpa only [heq] using hr ⟨(j : ℕ) - left, hright⟩ i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block0 : ∀ i : Fin 64, Verified (0 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 683126113577856896556391212869938149431357703421524156282597991404301599916571539077345647476812201340971015496015672120627610943368154343330342676594688 (i : ℕ) (0 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_0_1 : VerifiedBlocks 0 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block0 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block1 : ∀ i : Fin 64, Verified (64 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 159382017979216066337842784652057526916962194851284863965709245179812928297454242575185430739136099438049357724335196532968256610639431569822158227309331 (i : ℕ) (64 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_1_1 : VerifiedBlocks 1 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block1 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block2 : ∀ i : Fin 64, Verified (128 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 158558862858958481724682937132848974906025865753249284869095369661644727434925094656959840935186380279150202582900210889946069588271686483495338933159685 (i : ℕ) (128 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_2_1 : VerifiedBlocks 2 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block2 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block3 : ∀ i : Fin 64, Verified (192 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645095798168368333888228491915269462381905486218005547382224546343551103021094644425683471091403267021776581968496367257621796986206492118552083235589 (i : ℕ) (192 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_3_1 : VerifiedBlocks 3 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block3 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block4 : ∀ i : Fin 64, Verified (256 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645120869616144853907863538935730499345535880603500162314621445951704280218166616346318263514635501245444341546106114829399955657258363404130370127107 (i : ℕ) (256 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_4_1 : VerifiedBlocks 4 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block4 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block5 : ∀ i : Fin 64, Verified (320 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 262489014659660981736569363893711465734897959193627795364422812291090132015899205483936106336116945290111893519510393917783053307816454468413139141724951 (i : ℕ) (320 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_5_1 : VerifiedBlocks 5 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block5 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block6 : ∀ i : Fin 64, Verified (384 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645095797691653757946060854436279593984939730259799182943591687163397618782776956205669412347417915135282006714672131617242642256804071471242367143175 (i : ℕ) (384 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_6_1 : VerifiedBlocks 6 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block6 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block7 : ∀ i : Fin 64, Verified (448 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 158558862834476407907942464023969132887198069584016340641651275485923820035377420757070456421410573420490920924951025095784032107352103723599173543332621 (i : ℕ) (448 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_7_1 : VerifiedBlocks 7 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block7 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block8 : ∀ i : Fin 64, Verified (512 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 2151245104127182943205679235199266901501484227186120434674491625835798969039211184776233494824313872490159870023855003700096961437267729250552231989019907 (i : ℕ) (512 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_8_1 : VerifiedBlocks 8 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block8 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block9 : ∀ i : Fin 64, Verified (576 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 998618332241360513516505384027117208702768523809801550673812902450268823055590293074017264929999712757599846767490037672916475236161822500341470562812695 (i : ℕ) (576 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_9_1 : VerifiedBlocks 9 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block9 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block10 : ∀ i : Fin 64, Verified (640 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645139673846158454623781781223148905444625075139347680203292107049706119520834022842941829573776462085536635559498891718979670145877564067303706133251 (i : ℕ) (640 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_10_1 : VerifiedBlocks 10 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block10 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block11 : ∀ i : Fin 64, Verified (704 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 165925596257084912362387710591366225583351930778345122668775575308613996875722197329268377704429715353552046442947346663103090381066748595458932845251369 (i : ℕ) (704 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_11_1 : VerifiedBlocks 11 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block11 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block12 : ∀ i : Fin 64, Verified (768 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 262509843089172338739526528705544480580856358520289632573660026792527134798479368790976753821715243074546240001960379552471987974771253725982695852410629 (i : ℕ) (768 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_12_1 : VerifiedBlocks 12 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block12 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block13 : ∀ i : Fin 64, Verified (832 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 158148103160226950486622796544910187849290518383148892070661646223160762977378164791524817072304217417088279802026130478008166665379459570845622166946567 (i : ℕ) (832 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_13_1 : VerifiedBlocks 13 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block13 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block14 : ∀ i : Fin 64, Verified (896 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 262490619189734156153301905780900475490527499358840786417421500178400089953851942066387489914082834358212438945792976245810504907391831518397832391755011 (i : ℕ) (896 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_14_1 : VerifiedBlocks 14 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block14 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block15 : ∀ i : Fin 64, Verified (960 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645114625928134216366871180240780047392863069494230197452062207037448316696821182493545091860445075163844002149677684643551496557044321281080927398663 (i : ℕ) (960 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_15_1 : VerifiedBlocks 15 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block15 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block16 : ∀ i : Fin 64, Verified (1024 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 683129310248375028035435514377912714994415300834957065388903751779009798003156039856270030157422509198494538948197743611132644870100695783727064897358611 (i : ℕ) (1024 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_16_1 : VerifiedBlocks 16 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block16 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block17 : ∀ i : Fin 64, Verified (1088 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 262489014659660977369836842798369872423050738949092857974555555311725541499654177081579457729947256527298741351983716381991020657851982034718805328072983 (i : ℕ) (1088 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_17_1 : VerifiedBlocks 17 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block17 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block18 : ∀ i : Fin 64, Verified (1152 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645102065577788488951081614147747372114867987926399046691756200261853404648907542746401756743853824258095581121264790711281564858971511135012234398983 (i : ℕ) (1152 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_18_1 : VerifiedBlocks 18 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block18 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block19 : ∀ i : Fin 64, Verified (1216 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645089603066771696809408889279913851014029531062653081908285881746594744562078288540113405011144567927869160748266707987114161645841960860274215684907 (i : ℕ) (1216 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_19_1 : VerifiedBlocks 19 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block19 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block20 : ∀ i : Fin 64, Verified (1280 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 158558862858958477363650591019424924962028868297515362567501431259603631296162780241808641676458648077841035057304386536741537977501960425390437296440579 (i : ℕ) (1280 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_20_1 : VerifiedBlocks 20 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block20 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block21 : ∀ i : Fin 64, Verified (1344 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 578372812851521310181930443439674789727067682958569957106662693704147045498322121292680547088105004809326790582123840187275631690385944069491786676110085 (i : ℕ) (1344 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_21_1 : VerifiedBlocks 21 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block21 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block22 : ∀ i : Fin 64, Verified (1408 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 159791229290669619559585598154759363291503349428989671118517088758697330863952240966309536921555730861584613374912662716691847517763135631376396240097549 (i : ℕ) (1408 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_22_1 : VerifiedBlocks 22 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block22 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block23 : ∀ i : Fin 64, Verified (1472 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 158558862932412864250749634661269756102879841774453720369328847983423437245114723641429784192597679382833843974499966726803851476567002827224257535084293 (i : ℕ) (1472 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_23_1 : VerifiedBlocks 23 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block23 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block24 : ∀ i : Fin 64, Verified (1536 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 367645095797882190151430343452211944019019143532116425503053874621358898298849802734015558247898751024572797304361301279500569523868279157691718005229317 (i : ℕ) (1536 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_24_1 : VerifiedBlocks 24 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block24 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block25 : ∀ i : Fin 64, Verified (1600 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 158148103160224708808040134296471564691851437336798994078640635500721821631227120793072728554998098011503002723299775601767250097433036572027863329213197 (i : ℕ) (1600 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_25_1 : VerifiedBlocks 25 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block25 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block26 : ∀ i : Fin 64, Verified (1664 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 262498723371109084208070342135002057845022085550980847971452748439433545826013224802656535473842574223275732630912411884706715763685676439394065018193669 (i : ℕ) (1664 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_26_1 : VerifiedBlocks 26 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block26 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block27 : ∀ i : Fin 64, Verified (1728 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 580827855807920879849785017059818162537542565220059286454523603891301405074139920928290802650407558882037709029458718383127617988496342717542051908633351 (i : ℕ) (1728 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_27_1 : VerifiedBlocks 27 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block27 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block28 : ∀ i : Fin 64, Verified (1792 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 682301360097857986268089112441809187885804826638100621426692191027487286476762876981671822081308710610430990969053918216104725113588377803242872777278211 (i : ℕ) (1792 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_28_1 : VerifiedBlocks 28 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block28 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block29 : ∀ i : Fin 64, Verified (1856 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 262493834639422662394394321374863580549145920843736586986561805074593938706659008741465314574286961733784210114247281885602984843262226764515543305618691 (i : ℕ) (1856 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_29_1 : VerifiedBlocks 29 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block29 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block30 : ∀ i : Fin 64, Verified (1920 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 998603947223754852808422886817654843857859841613501441239398636110944461451759279876823079143062594390619337886574425614515526321825101589061006307037959 (i : ℕ) (1920 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_30_1 : VerifiedBlocks 30 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block30 i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem block31 : ∀ i : Fin 64, Verified (1984 + (i : ℕ)) := by
  have check : ∀ i : Fin 64, Checked 159791266751652220410023072883321703200359888036099817706619711305714277523453792146219959890824602810700763615408974397985912761278907031174087522452261 (i : ℕ) (1984 + (i : ℕ)) := by decide +kernel
  intro i
  exact witness_sound (check i)

private theorem blocks_31_1 : VerifiedBlocks 31 1 := by
  intro j i
  have hj : (j : ℕ) = 0 := by omega
  simpa only [hj, Nat.add_zero] using block31 i

private theorem blocks_0_2 : VerifiedBlocks 0 2 :=
  joinBlocks blocks_0_1 blocks_1_1

private theorem blocks_2_2 : VerifiedBlocks 2 2 :=
  joinBlocks blocks_2_1 blocks_3_1

private theorem blocks_0_4 : VerifiedBlocks 0 4 :=
  joinBlocks blocks_0_2 blocks_2_2

private theorem blocks_4_2 : VerifiedBlocks 4 2 :=
  joinBlocks blocks_4_1 blocks_5_1

private theorem blocks_6_2 : VerifiedBlocks 6 2 :=
  joinBlocks blocks_6_1 blocks_7_1

private theorem blocks_4_4 : VerifiedBlocks 4 4 :=
  joinBlocks blocks_4_2 blocks_6_2

private theorem blocks_0_8 : VerifiedBlocks 0 8 :=
  joinBlocks blocks_0_4 blocks_4_4

private theorem blocks_8_2 : VerifiedBlocks 8 2 :=
  joinBlocks blocks_8_1 blocks_9_1

private theorem blocks_10_2 : VerifiedBlocks 10 2 :=
  joinBlocks blocks_10_1 blocks_11_1

private theorem blocks_8_4 : VerifiedBlocks 8 4 :=
  joinBlocks blocks_8_2 blocks_10_2

private theorem blocks_12_2 : VerifiedBlocks 12 2 :=
  joinBlocks blocks_12_1 blocks_13_1

private theorem blocks_14_2 : VerifiedBlocks 14 2 :=
  joinBlocks blocks_14_1 blocks_15_1

private theorem blocks_12_4 : VerifiedBlocks 12 4 :=
  joinBlocks blocks_12_2 blocks_14_2

private theorem blocks_8_8 : VerifiedBlocks 8 8 :=
  joinBlocks blocks_8_4 blocks_12_4

private theorem blocks_0_16 : VerifiedBlocks 0 16 :=
  joinBlocks blocks_0_8 blocks_8_8

private theorem blocks_16_2 : VerifiedBlocks 16 2 :=
  joinBlocks blocks_16_1 blocks_17_1

private theorem blocks_18_2 : VerifiedBlocks 18 2 :=
  joinBlocks blocks_18_1 blocks_19_1

private theorem blocks_16_4 : VerifiedBlocks 16 4 :=
  joinBlocks blocks_16_2 blocks_18_2

private theorem blocks_20_2 : VerifiedBlocks 20 2 :=
  joinBlocks blocks_20_1 blocks_21_1

private theorem blocks_22_2 : VerifiedBlocks 22 2 :=
  joinBlocks blocks_22_1 blocks_23_1

private theorem blocks_20_4 : VerifiedBlocks 20 4 :=
  joinBlocks blocks_20_2 blocks_22_2

private theorem blocks_16_8 : VerifiedBlocks 16 8 :=
  joinBlocks blocks_16_4 blocks_20_4

private theorem blocks_24_2 : VerifiedBlocks 24 2 :=
  joinBlocks blocks_24_1 blocks_25_1

private theorem blocks_26_2 : VerifiedBlocks 26 2 :=
  joinBlocks blocks_26_1 blocks_27_1

private theorem blocks_24_4 : VerifiedBlocks 24 4 :=
  joinBlocks blocks_24_2 blocks_26_2

private theorem blocks_28_2 : VerifiedBlocks 28 2 :=
  joinBlocks blocks_28_1 blocks_29_1

private theorem blocks_30_2 : VerifiedBlocks 30 2 :=
  joinBlocks blocks_30_1 blocks_31_1

private theorem blocks_28_4 : VerifiedBlocks 28 4 :=
  joinBlocks blocks_28_2 blocks_30_2

private theorem blocks_24_8 : VerifiedBlocks 24 8 :=
  joinBlocks blocks_24_4 blocks_28_4

private theorem blocks_16_16 : VerifiedBlocks 16 16 :=
  joinBlocks blocks_16_8 blocks_24_8

private theorem blocks_0_32 : VerifiedBlocks 0 32 :=
  joinBlocks blocks_0_16 blocks_16_16

private theorem certified : ∀ (j : Fin 32) (i : Fin 64),
    Verified ((j : ℕ) * 64 + (i : ℕ)) :=
  fun j i => by simpa only [Nat.zero_add] using blocks_0_32 j i

private theorem binary (half : ℕ) (h₂ : 2 ≤ half) (hmax : half < 2048) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * half := by
  have hquot : half / 64 < 32 := by omega
  have hrem : half % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdecomp : half / 64 * 64 + half % 64 = half := by omega
  have hc := certified ⟨half / 64, hquot⟩ ⟨half % 64, hrem⟩
  change Verified (half / 64 * 64 + half % 64) at hc
  rw [hdecomp] at hc
  exact hc h₂

theorem atMostFourThrough4095 (n : ℕ) (h₂ : 2 ≤ n) (hn : n ≤ 4095) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  by_cases hsmall : n < 7
  · have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[2], by decide⟩
    · exact ⟨[3], by decide⟩
    · exact ⟨[2, 2], by decide⟩
    · exact ⟨[5], by decide⟩
    · exact ⟨[3, 3], by decide⟩
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨p, q, hp, hq, hpq⟩ := binary k (by omega) (by omega)
      refine ⟨[p, q], by simp, by simp [hp, hq], ?_⟩
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · obtain ⟨p, q, hp, hq, hpq⟩ := binary (k - 1) (by omega) (by omega)
      refine ⟨[3, p, q], by simp, by simp [hp, hq, Nat.prime_three], ?_⟩
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

end GoldbachFourPackedFinite

#print axioms GoldbachFourPackedFinite.atMostFourThrough4095
