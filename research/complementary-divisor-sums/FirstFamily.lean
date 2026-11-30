import OMAReductions.R_oeis_a128276_R1

/-!
A modular sieve with one bit for each possible value of the largest prime.
Byte-packed inverses propose residue classes. Each class is explicitly tested
against its linear form before the sieve removes it.
-/
namespace ThreePrimeSieve

private abbrev Pair := ℕ × ℕ
private abbrev Table := ℕ × ℕ

private def strike (p : ℕ) (inverse : ℕ) (de : Pair) : ℕ :=
  let j := (p - (de.2 * ((inverse >>> (8*(de.1%p))) % 256)) % p) % p
  if (de.1*j+de.2) % p = 0 then 2^j else 0

private def bad (cut p : ℕ) (inverse : ℕ) (ds : List Pair) : ℕ :=
  ds.foldr (fun de acc => strike p inverse de ||| acc) (if p ≤ cut then 1 else 0)

private theorem strike_false {p q : ℕ} (tab : ℕ) {de : Pair}
    (no : ¬p ∣ de.1*q+de.2) : (strike p tab de).testBit (q%p) = false := by
  unfold strike
  dsimp only
  split <;> rename_i h
  · rw [Nat.testBit_two_pow]
    apply decide_eq_false
    intro he
    rw [he] at h
    have eq := ((Nat.mod_modEq q p).mul_left de.1).add (Nat.ModEq.refl de.2)
    exact no (Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm eq) h))
  · simp

private theorem bad_false {cut p q : ℕ} (tab : ℕ)
    (nonzero : p ≤ cut → ¬p ∣ q) (ds : List Pair)
    (no : ∀ de ∈ ds, ¬p ∣ de.1*q+de.2) :
    (bad cut p tab ds).testBit (q%p) = false := by
  induction ds with
  | nil =>
    by_cases small : p ≤ cut
    · have nz : q%p ≠ 0 := fun h => nonzero small (Nat.dvd_of_mod_eq_zero h)
      change (if p ≤ cut then 1 else 0 : ℕ).testBit (q%p) = false
      rw [if_pos small]
      change (2^0 : ℕ).testBit (q%p) = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm nz)
    · simp [bad,small]
  | cons x xs ih =>
    change ((strike p tab x) ||| bad cut p tab xs).testBit _ = false
    rw [Nat.testBit_or,strike_false tab (no _ (by simp)),ih (by simp_all)]
    rfl

/-- Replicate one period by a single integer division and multiplication. -/
private def tiled (bits w n : ℕ) : ℕ :=
  ((2^(w*n)-1)/(2^w-1)) * (bits % 2^w)

private def geom (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^w*geom w n+1

private theorem geom_spec (w n : ℕ) :
    (2^w-1)*geom w n+1=2^(w*n) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,show w*(n+1)=w*n+w by ring,pow_add]
    have h : 1 ≤ (2:ℕ)^w := Nat.one_le_pow _ _ (by decide)
    calc
      _ = (2^w)*((2^w-1)*geom w n)+((2^w-1)+1) := by ring
      _ = (2^w)*((2^w-1)*geom w n+1) := by rw [Nat.sub_add_cancel h]; ring
      _ = _ := by rw [ih]; ring

private theorem tiled_keeps {bits w q n : ℕ} (hw : 0<w) (bound : q<w*n)
    (on : bits.testBit (q%w) = true) : (tiled bits w n).testBit q = true := by
  let b := bits % 2^w
  have hb : b < 2^w := Nat.mod_lt _ (by positivity)
  have p : 0 < 2^w-1 := by have := Nat.one_lt_two_pow hw.ne'; omega
  have eq := geom_spec w n
  have det : (2^w-1)*geom w n = 2^(w*n)-1 := by omega
  change (((2^(w*n)-1)/(2^w-1))*b).testBit q = true
  rw [← det,Nat.mul_div_cancel_left _ p]
  have bOn : b.testBit (q%w) = true := by
    simp [b,Nat.testBit_mod_two_pow,Nat.mod_lt q hw,on]
  clear on eq det
  induction n generalizing q with
  | zero => simp at bound
  | succ n ih =>
    rw [geom,add_mul,one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hb]
    split <;> rename_i h
    · simpa [Nat.mod_eq_of_lt h] using bOn
    · apply ih
      · rw [Nat.mul_succ] at bound; omega
      · rwa [← Nat.mod_eq_sub_mod (by omega : w ≤ q)]

private def stage (cut off : ℕ) (ds : List Pair) (hi : ℕ) (row : Table) (acc : ℕ) : ℕ :=
  let p := row.1
  let k := (hi+off%p)/p+1
  if 2 ≤ p ∧ p ≤ 229 ∧ hi+off%p < p*k then
    let permitted := (2^p-1) ^^^ bad cut p row.2 ds
    acc &&& (tiled permitted p k >>> (off%p))
  else acc

private theorem stage_keeps {cut off i hi acc : ℕ} (ds : List Pair) (row : Table)
    (unit : ∀ p : ℕ, 2 ≤ p → p ≤ cut → ¬p ∣ (off+i)) (le : i ≤ hi) (alive : acc.testBit i = true)
    (no : ∀ p : ℕ, 2 ≤ p → p ≤ 229 → ∀ de ∈ ds, ¬p ∣ de.1*(off+i)+de.2) :
    (stage cut off ds hi row acc).testBit i = true := by
  unfold stage
  dsimp only
  split <;> rename_i h
  · rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    refine ⟨alive,tiled_keeps (by omega : 0<row.1) (by omega) ?_⟩
    have hs : (off%row.1+i)%row.1=(off+i)%row.1 := by simp [Nat.add_mod]
    rw [hs]
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
        bad_false row.2 (unit _ h.1) ds (no _ h.1 h.2.1)]
    simp [Nat.mod_lt _ (by omega : 0 < row.1)]
  · exact alive

private def sieve (cut off : ℕ) (ds : List Pair) (hi : ℕ) : List Table → ℕ → ℕ
  | [], acc => acc
  | row::rows, acc =>
    sieve cut off ds hi rows (stage cut off ds hi row acc)

private theorem sieve_keeps {cut off i hi acc : ℕ} (ds : List Pair) (rows : List Table)
    (unit : ∀ p : ℕ, 2 ≤ p → p ≤ cut → ¬p ∣ (off+i)) (le : i ≤ hi) (alive : acc.testBit i = true)
    (no : ∀ p : ℕ, 2 ≤ p → p ≤ 229 → ∀ de ∈ ds, ¬p ∣ de.1*(off+i)+de.2) :
    (sieve cut off ds hi rows acc).testBit i = true := by
  induction rows generalizing acc with
  | nil => exact alive
  | cons r rs ih =>
    simp only [sieve]
    exact ih (stage_keeps ds r unit le alive no)

private def pairs : List ℕ → List Pair
  | [] => [(1,1)]
  | f::fs => (pairs fs).flatMap fun (d,e) => [(f*d,e),(d,f*e)]

private theorem pairs_sound (fs : List ℕ) : ∀ de ∈ pairs fs, de.1*de.2=fs.prod := by
  induction fs with
  | nil => simp [pairs]
  | cons f fs ih =>
    intro de h
    obtain ⟨⟨d,e⟩,hd,he⟩ := List.mem_flatMap.mp h
    have eq := ih _ hd
    change d*e = fs.prod at eq
    simp at he
    rcases he with rfl|rfl <;> simp [mul_left_comm,mul_assoc,eq]

private def tables : List Table := [
  (2, 0x100),
  (3, 0x20100),
  (5, 0x402030100),
  (7, 0x6030205040100),
  (11, 0xa05070802090304060100),
  (13, 0xc06040305020b080a09070100),
  (17, 0x10080b040a0e0c020f0503070d06090100),
  (19, 0x1209060e0f03080702110c0b1004050d0a0100),
  (23, 0x160b0f1109130d14051002150712030a040e06080c0100),
  (29, 0x1c0e130717180412101a150c14021b091108030d0b190506160a0f0100),
  (31, 0x1e0f0a170605161b18030e12130b021d140c0d111c0704091a190815100100),
  (37, 0x24120c0916061517040b0a03111d201e0d02231807050814221b1a210e101f0f1c19130100),
  (41, 0x28141b0a0822230509041a1116261e170c191c02270d101d120b0313180f2520240607211f0e150100),
  (43, 0x2a150e2011070610131e271921031408051f090f02291c220c262317280a12040d181b25241a0b1d160100),
  (47, 0x2e171f231c2714291a0e112b120a192c0b0d2a072620022d0f09280522240316251d041e2115061b08130c10180100),
  (53, 0x341a230d152c0f212f2518160422072b1c32272d050c170b240233112a1e2930080e03190a2e13311f1d10061426092028121b0100),
  (59, 0x3a1d272c2f312a160d3510360915370b34241f380e08291b2122182802391323191a2012332d031c170730042632052b062e25110a0c0f141e0100),
  (61, 0x3c1e140f0c0a1a261b060b050e0d04132b2c10031d2435212707092515023b28183436161c0819203a2d11122a39302f38323722172333312e291f0100),
  (67, 0x42211632280b131934140627242b3a2e3f1a070a3303203508123e371e1d361702412c0d26250c05313b0e234010393c29041509181f1c3d2f0f2a30381b112d220100),
  (71, 0x46232f350e3b0a3e3f073a413c05341f194338271b1d2544111e1526161a10332b300245171c14372d312132293603222a2c200f042e2813420b060d4008093d0c391218240100),
  (73, 0x482418121d0c3409083335061c1a22291e04173e423f1303230e1b0d051128392a0f190247303a1f102138443c2e3b2646360a070b32452b20272f2d4314164140153d2c3731250100),
  (79, 0x4e271a3b3f0d2d4523472b2e063e154a4139364b0f3d18173c03261f31321c2543480944201b024d342f0b46070c2a331d1e30294c13383712400419160e053a11492124082c0a2242101435280100),
  (83, 0x5229373e2145471f2e3a0f4c334d0b392717301d4f31122649432b50142f0846053d40354a18113802511b423b091e13164e0d4b243f0328100a2d41220436233c2c1a48062007441925340c0e32151c2a0100),
  (89, 0x582c3b16474a260b4f5008252913533244540e2848043a3f204138362e5642193e223d2a0c0749140d243c02571d354c4510524d2f1c371b4017032b232118391a1f5511314b0515270646303451090a4e330f12431e2d0100),
  (97, 0x603020183a10530c2b1d2c08525a54063946333f3c163b041f294f2d0a2a19032f4d24234c4a5c501a1e090b1c4e21025f40134556584347110517153e3d14325e483757341238425d264b25222e1b285b0d070f59354436550e51274941310100),
  (101, 0x643243191454483f380a372a1f244a525f1c5505184e4f15044256125e250d2934624b0e1e5d2c35200c36275c5a3a3d44026321282b0b093e2f594530390847571a03313c584007530f23615016174d60104906131b41463b2e5b2d261d11514c22330100),
  (103, 0x6633224d29112c5a50481c3c5f16302d06284124310e5e1e46633d0b47185d4a4e03321440544212054c5b07102f2e0f15230265445258393857600c1b6255251327533564191d0a4f205c2a04214909593643263f613a3751082b4b1f170d3b563e1a45340100),
  (107, 0x6a35475040593d285f2044624a5439142c652d1038225d314d25672a3b52450a5e1637681a4c60083c1c66111364424e185c5648026923150f531d2907585a054f2f630b1f510334550d612619304104461e3a0e49335b3e063f5732172109274b0c432e122b1b24360100),
  (109, 0x6c36241b57121f440c62630943461d222006563153685a3b3d5804230f45071121101c03352b5f4f656026342e2d335414552f2c25026b48413e1859193a403f39470d081e0e42386a515d4c5c66285e4a6915303213051a3c17674d4b50272a640a0b61294e5b165249370100),
  (113, 0x70384b1c2d5e100e194f292f1a080f075d456b602b4d3650090d2e044a40333c5967475b3a6e54300b4e155f051b0c28533d1f3f51174c026f255a203252341e4965566c125c2366411d0337162a0a18353e31276d436468213b244611062c146a62695742482258636113445526390100),
  (127, 0x7e3f2a5f4c15126f0e26174a27096e7770071413064b0b2542532f442337567b32381d43180a0d4960033e654f451b5239217a6973571e223151635b662b027d5419241c2e4e5d61280c16055e462d643a301a417c1f367275673c62474d0429485c3b502c3d5a7434796c6b780f0811765835685971106d6a332055400100),
  (131, 0x824157621a6d38311d0d77780a1c605a4d503e486a7d4a3c6e05610e0930262d7f6874282e1f2f24733543802025271e083771442a7232076c466f1849134f5802812b34703a6b143d177c5111593f124c7b655c5e6303404e105f5464555b0f1b04565d537a75227e15473906193b453336292367790b0c7666524b1669212c420100),
  (137, 0x88445b22527227114c2970391558494d082624590d3883617e4f472c5569356b53045a13251207710a4b561c468666757b3f5e6c1f6884160c6f4179805f327a3b6e5c02872d1b4e0f572a0910481a7d7305216a1d2b4a0e142303436d333e7f18827764762f85361e5420345d423a0b2806517c306563813c4031745019603d78621737672e450100),
  (139, 0x8a452e686f1777346c7d65512081251a313675845678066e321024867358820d505e871b0f8039423d2b2a3c6903443711196d0876123043277f6a2c29414b4c3e28382f02895c53634d3f404a625f210c64485b7915831e727a544788224f61604e49520b7c70042d3b7e09331805677b591d8513350716555a71660a6b3a260e1f5714741c235d460100),
  (149, 0x944a6325777c555d21861b3e7e758b79235b2f434e58881f8f3f0b8571901887095c117804622a6c6d27612c6044135a4c926f6a6850418d738365487f0c1a8e374f142e5f53803c64029331591542366781465e077b89164d3012220854452d2b2603493b82513569346e28296b33911d84398c0e7d0524108a5606760d3d4752663a721c0a2017577a0f743840191e70324b0100),
  (151, 0x964b32711e192b84430f60583a610a42476d8f537330692c061d7b7c1a057021206f4582669378755185071868806a1672034a5a5e898c3e620d574e63388b5c48100983236e11415b330295643c56862974148e874f3b0c5f3449408a35590b0e393d4d9425812d172f7f901246221f0431155228777627927d1b1c7a916b2e672444082a50558d365d3f378854136c7e7926654c0100),
  (157, 0x9c4e34275e1a70627a2f390d0c388831783d21668e6b745571065d1c5c445167133c946d8c5f043386474984963a0a79108728034d7d890e0b2e9522127798828058521e5b4a2a852b465a7e35029b681f435772187353427f4b451d1b05268b7b086f928f1420509a75168d24936307195456176a993e113009618a364c59418140972c4829320f377c60256c15659190646e233b2d833f76694f0100),
  (163, 0xa251367a411b5d3d12724a5f19804c7073093c391f2555810d5e0640762615384f8b9556161e756e9f614864867c34929958932f7b035020143b3a13085c771c05795a97899c652b600b710f7f8c213702a16c82172494329843783e071a0c492a9e872c479b9069688f8353a02874104b0a116f271d3f5b4204352e858d4d0e18546b8e7d2d639d4596224e7e846a679a303357238a4459319166468862296d520100),
  (167, 0xa6536f7d648b8f9225325b994d9b59496c667b199f811da0147a44a11780467856363e330991896039a342948d6287505c0a243d3f2255a4295f96403423353c952ba21b791f7f6d1058769c0d985d30867002a53721774a0f9a0b314f973a28882e8c057c126b7284736711487e035285686a839d4b5720451a1365046e471e169e746971512f61279006632d93078a26088e2c413b5e4e0c5a0e4c758215181c432a38540100),
  (173, 0xac56732b45904a6c60796e48852517363d305b938c370f2453992069a7626a1b987554180e8466a0874604727b5e5c123c804ea33e10168b58aa81311135a264a54c8e91052a860c6d078f42a4337f507e9a19237402ab398a94132f5d2e7a096b1ea640a12783a81c1f6108490b789c7c2c035522979d6f0a5f2d719b514f323ba967260d47299f9559381592434b06448d145a899e76211a527d7077968828653f344d41631d68823a570100),
  (179, 0xb25977868f9533439fa141a43773a77b15a971aa117a46528875359325ad7f978d642eae1d924e5530629a3daf236329544407941b740da39d6c5bb02c997da50ba00832531779574c6869495627918489184531284d487802b13b6b668b826e9b2a2f228c5d6a4a4b675c3a9c6081ab13a80e361a870358471610a63f981fac6f5f8a509004761951835e65219605854f261c34068e207e3e2b616d39a209420a9e380c407c0f72121470801e242d3c5a0100),
  (181, 0xb45a3c2d241e9b711412940fa7a80c93950a1309704a766298ae43549c0623a4aaa51f052c64745f80386525043b4d31304c6e578c7c662a7f4e2e03596c9e528e551bada06a825d77166f322f3a7e8a8f409d1c428d346d3d02b37848812873991875262b377b8683469f3e58334b15089a60276317495cb28767368b4f39295e47698584687ab190507d3556415189b096100b1192af196172071d533f6b45aca2ab2022a90d0ea621a3a1441a979188795b0100),
  (191, 0xbe5f7f8f269f6da76a1334af2c968cb392350a69641a53b75416634b4f469ab951493c7aa0058e94b132970dae8941bb982ab00b12917d8543877b23484d61bc2f8839849b1e4e3d22501c623e471d4a21b81719b6ab5a666757aaa4738002bd3f4c1b15685859651409a6a8079e75a278815da36f9d8271a1243b863790035e72779c44387c3a422eadb40f9527047e3611b2288d0e2b31ba1f4583766e06257970745ca96b086ca55b56b58a2d0c332993108bac55185220993040600100),
  (193, 0xc06040304d20371896872310597c5a0c224b84a493729708368d323ead2d38064c110b8649425e5250aab8391eac4e043f1b8ca78e19071f2cb79d77ae1c31035f264869b3666a4325851221052fab2951285d55545c7a7d0d0f7b5653274102bf809a6e6b46b2b44447656d6c649970981692bca0af3c9c7e575b0e58799b62be90a5134a240a95a2baa8331a35a682bd7315a3880917716f637f783bb6b075bb899414838f348bb92a4f2e1d3d769fb5674568b19e3a2ba98aa1749181610100),
  (197, 0xc462833176a41c7baf3bb3526a0e69a08bba72804bbc89293f357c07a3976c50bfa82d5db539654018888e5e23a758770482707d1a3e9a6626b40aae9b36192864c29354b1795691aabd157f6e95c0206b0cb2449247782fa674b8b6242c8d9e8402c341273899a10f0d511f964d7e338113b95aa505305746b0081b346f4c14713203619dac8f2a17bb119f5f2b87ab485543c14e6d1ea267373dad85608c1068981d0675592e22be4990869c3c097a45530b3a255cb75b73128a164aa9214f9442630100),
  (199, 0xc66342959f218eae16b3127499473557750bb2bdb409ad3abfb08c87307e4d8f069e6c692b5933c2a55a256854ba7f1d86c327580f467ba7c018ac3f898a3cab9603624f7c360e98a97982901f7d446171b6bb2d67761034262aa45d5ca39b72504302c58477552c246b6a239da193b751609a0c115666834aa837454e1e2fb9914b7865c4311c8b3d3e881baf07204c81b86fa00441aa480d735fa26d2205946e9c5e5b29c1387a4997403b17088d1abe130a15bc527092802e53b514b11939a6283285640100),
  (211, 0xd269469e2a231e4fa415737b920f0e913e526f740aa337a787497d71500722b2b31f062939a1773a24059dbb4b85cabd9bad5b8ecfa817a22528766d53119059c6c394799f03687e1a862dba89a5081d70123d6c8bb861c7408f33ac9865bfc857b782c05e977f4702d18c543c7513511c7c0b146e3b27a044930c721b486796c163b6cb2e4a19a64db9556bd0345a3f100d7a43c280665dabae31bc2b044578263816094e881836ceaf995c329aaacdb42021b1cc8362568a4c2c9c30c95f64819542c5c4415860be2f84b5b0a9358d6a0100),
  (223, 0xde6f4aa75925bfc3639c518278cf68d176a1b04e8a987e416b3c21d77b34bbd81b3bacc00658282757458c4c6d3fcc905ba5bc1e7a8096db85ad221a6acd2e6c187dd58d2a56c960a8036e2c8b14af830b9bb492ca46292605a6318fd366a948c89d09c2aa5ed20fce3d19402d4b02dd94b29fc6a211d00d81351dd642179736790c50ae39dab9b699154d2b44d45c30cb54b371dc377f1689b5520a62c773b11275c5bd325a04495f65c1233a844f13a07293539a88b8b787d91f33a4c40724ab6408bea3749e614755912f3e690e7710675d8e437c1c20ba863895700100),
  (227, 0xe27197aa88bda2557e44a5d0c051799c283fd72236c4946876602a9ab4aecd4e3714d6915cdd40119b1b5f62744ac634583b5930c515214ddf5a3257a0d81227dc8da60a7d6bd3bac72e73e03820cc7a0ebf867f08a13c31333ade2590632b1a752c5e8fda9e771893d4467cca82b69802e14b2d6119679d0f50cb6c45095485b76ec9b88053be05a9b0b2a742db645d24d56917c3ab0370b51c29107866d93d5607bcd10b438cb1890496c2ce1eb38aa88baf1d996f8184c848d2a30687520dcfac9516352f49b9836d7b4f1fadc10ca4bb476a9223133e9f658e41265b394c720100),
  (229, 0xe4724c39b726628fb2ce681358313dbaca590c676d34db7cae2cd48b9691605d6f659d9f6306b6a643a9d51aade0be3e0e57dc166c6accb8044ba3bb0f30bda19baa29a549c181c245a43a03715bc853939450c784dd320d12c94e70205f5e1f9007259e226e140bcd366b351566215c4d02e39889c47fd0b07aaf18dad177c347c0de55c68786c575971cd3d8b308611e955152921d8a74e2ab41a02364249c40bc3b4a4428b5d62a429ae12d197b79cf098ed7a7270538cb103ca23f2fdf82464880768885544f5a11b937690ab1787ed98c1b2ba8b48dd27d17335683bf2eac99730100)]

private def excluded (fs : List ℕ) (cut x : ℕ) : Bool :=
  let r := x.minFac
  let q := x/r
  if r ≤ cut ∨ q ≤ r ∨ ¬q.Prime then true else
    (pairs (r::fs)).any fun de => tables.any fun row =>
      decide (2 ≤ row.1 ∧ row.1 ≤ 229 ∧ (de.1*q+de.2)%row.1=0)

private def selected : ℕ → List Table → List Table
  | _, [] => []
  | n, row::rows =>
    if n=0 then [] else if n%2=1 then row::selected (n/2) rows else selected (n/2) rows

private def exceptions (off hi : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun x m => if off≤x ∧ x≤off+hi then 2^(x-off) ||| m else m) 0

private theorem no_exception {off hi i : ℕ} (xs : List ℕ) (absent : off+i ∉ xs) :
    (exceptions off hi xs).testBit i = false := by
  induction xs with
  | nil => simp [exceptions]
  | cons x xs ih =>
    have tail : off+i ∉ xs := by simp_all
    have different : off+i ≠ x := by simp_all
    change (if off≤x ∧ x≤off+hi then 2^(x-off) ||| exceptions off hi xs else exceptions off hi xs).testBit i=false
    split <;> rename_i h
    · rw [Nat.testBit_or,ih tail,Nat.testBit_two_pow,decide_eq_false (by omega : x-off≠i)]
      rfl
    · exact ih tail

private def blockSize : ℕ := 524288

private def tripleCheck (a b c selection : ℕ) (xs : List ℕ) : Bool :=
  let fs := [2,a,b,c]
  let top := 2000000000/(a*b*c)
  let start := c*c+1
  let rows := selected selection tables
  xs.all (excluded fs c) && (List.range ((top-start)/blockSize+1)).all fun k =>
    let off := start+k*blockSize
    let hi := min (blockSize-1) (top-off)
    let full := 2^(hi+1)-1
    let live := sieve c off (pairs fs) hi rows full
    (live &&& (full ^^^ exceptions off hi xs)) == 0

private theorem minFac_pair {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (lt : r < q) :
    (r*q).minFac = r := by
  have pos := rp.two_le
  have qpos := qp.two_le
  have pp := Nat.minFac_prime (show r*q ≠ 1 by nlinarith)
  have low := Nat.minFac_le_of_dvd rp.two_le (dvd_mul_right r q)
  have hd := pp.dvd_mul.mp (Nat.minFac_dvd (r*q))
  rcases hd with hd|hd
  · exact (rp.eq_one_or_self_of_dvd _ hd).resolve_left pp.ne_one
  · have e := (qp.eq_one_or_self_of_dvd _ hd).resolve_left pp.ne_one
    omega

private theorem triple_sound {a b c r q : ℕ} (rp : r.Prime) (qp : q.Prime)
    (cr : c<r) (rq : r<q) (abc : 0<a*b*c) (bound : a*b*c*r*q ≤ 2000000000)
    (size : 229^2 < 4*(2*(a*b*c*r*q))) {selection : ℕ} {xs : List ℕ}
    (checked : tripleCheck a b c selection xs = true) :
    ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e := by
  let fs := [2,a,b,c]
  let x := r*q
  let hi := 2000000000/(a*b*c)
  have eqx : x.minFac = r := minFac_pair rp qp rq
  have eqdiv : x/r = q := Nat.mul_div_cancel_left _ rp.pos
  have xle : x ≤ hi := (Nat.le_div_iff_mul_le abc).mpr (by dsimp [x]; nlinarith only [bound])
  have xlt : c*c < x := by dsimp [x]; exact Nat.mul_lt_mul_of_lt_of_lt cr (lt_trans cr rq)
  have unit : ∀ p : ℕ, 2 ≤ p → p ≤ c → ¬p ∣ x := by
    intro p two small hd
    have h := Nat.minFac_le_of_dvd two hd
    omega
  by_contra! bad
  have free : ∀ d e : ℕ, d*e=2*(a*b*c*r*q) → ∀ p : ℕ, 2≤p → p≤229 → ¬p ∣ d+e := by
    intro d e he p hp ht
    apply bad _ _ p he hp ht
    by_contra! hh
    have sq := Nat.mul_self_le_mul_self (show d+e≤229 by omega)
    have am : 4*(d*e) ≤ (d+e)*(d+e) := by simpa only [pow_two,mul_assoc] using four_mul_le_sq_add d e
    rw [he] at am
    omega
  have no : ∀ p : ℕ, 2≤p → p≤229 → ∀ de ∈ pairs fs, ¬p ∣ de.1*x+de.2 := by
    intro p hp hb de hde
    have he := pairs_sound fs de hde
    simp only [fs,List.prod_cons,List.prod_nil,mul_one] at he
    apply free _ _ _ p hp hb
    dsimp [x]
    calc
      _ = (de.1*de.2)*(r*q) := by ring
      _ = _ := by rw [he]; ring
  have last : excluded fs c x = false := by
    simp only [excluded,eqx,eqdiv,not_le.mpr cr,not_le.mpr rq,qp,not_true_eq_false,
      false_or,if_false,List.any_eq_false]
    intro de hd found
    obtain ⟨row,_,truth⟩ := List.any_eq_true.mp found
    obtain ⟨two,small,h⟩ := of_decide_eq_true truth
    have eq := pairs_sound (r::fs) de hd
    simp only [fs,List.prod_cons,List.prod_nil,mul_one] at eq
    apply free (de.1*q) de.2 _ row.1 two small (Nat.dvd_of_mod_eq_zero h)
    calc
      _ = (de.1*de.2)*q := by ring
      _ = _ := by rw [eq]; ring
  let k := (x-(c*c+1))/blockSize
  let off := c*c+1+k*blockSize
  let i := (x-(c*c+1))%blockSize
  have splitx : off+i=x := by dsimp [off,k,i,blockSize]; omega
  have ile : i ≤ min (blockSize-1) (hi-off) := by
    apply le_min
    · dsimp [i,blockSize]; omega
    · omega
  have ibit : (2^(min (blockSize-1) (hi-off)+1)-1 : ℕ).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  obtain ⟨xsok,blocksok⟩ := Bool.and_eq_true_iff.mp checked
  have absent : x ∉ xs := by
    intro hx
    have hh := List.all_eq_true.mp xsok x hx
    rw [last] at hh
    contradiction
  have all := List.all_eq_true.mp blocksok k (by
    apply List.mem_range.mpr
    change k < (hi-(c*c+1))/blockSize+1
    dsimp [k,blockSize]; omega)
  let hh := min (blockSize-1) (hi-off)
  let live := sieve c off (pairs fs) hh (selected selection tables) (2^(hh+1)-1)
  have alive : live.testBit i = true := sieve_keeps (pairs fs) (selected selection tables)
    (off:=off) (i:=i) (by simpa [splitx] using unit) ile ibit (by simpa [splitx] using no)
  have nx := no_exception (hi:=hh) (i:=i) xs (by simpa [splitx] using absent : off+i ∉ xs)
  have dead : live &&& ((2^(hh+1)-1) ^^^ exceptions off hh xs) = 0 := by
    exact eq_of_beq all
  have evaluated := congrArg (fun z : ℕ => z.testBit i) dead
  simp [Nat.testBit_and,Nat.testBit_xor,alive,nx,show (2^(hh+1)-1 : ℕ).testBit i=true from ibit] at evaluated

private def candidates357 : List ℕ := [18941719, 18651737, 18112301, 18085093, 17306927, 17207399, 17106989, 15758339, 15719471, 15126791, 14924519, 14808011, 14301197, 14159861, 13789229, 13716043, 13472107, 13344659, 13241537, 13091543, 13059211, 12750013, 12536599, 12529423, 12510521, 12389689, 12151723, 12016213, 11859797, 11518159, 11040901, 10560187, 10271629, 9826961, 9548543, 9373859, 9256351, 8920861, 8852869, 8815057, 8594161, 8468287, 7845347, 7747333, 7654271, 6675409, 6644741, 6294469, 5746217, 5655677, 5608573, 5432839, 5057959, 4888469, 4766303, 4632793, 4494649, 4307053, 3939287, 3725293, 3578249, 3553463, 3542851, 3478973, 3288431, 2695859, 2472493, 2422729, 2269787, 2231623, 2119987, 2064841, 2064089, 1534361, 1425671, 1389001, 888079]


private def constants (cut : ℕ) (ds : List Pair) (rows : List Table) : List Table :=
  rows.map fun t => (t.1,(2^t.1-1) ^^^ bad cut t.1 t.2 ds)

private def staticSieve (off hi : ℕ) : List Table → ℕ → ℕ
  | [],acc => acc
  | row::rows,acc =>
      let p := row.1
      let k := (hi+off%p)/p+1
      let step := if 2 ≤ p ∧ p ≤ 229 ∧ hi+off%p<p*k then
        acc &&& (tiled row.2 p k >>> (off%p)) else acc
      staticSieve off hi rows step

private theorem compiled (cut off : ℕ) (ds : List Pair) (hi : ℕ) (rows : List Table) (acc : ℕ) :
    sieve cut off ds hi rows acc = staticSieve off hi (constants cut ds rows) acc := by
  induction rows generalizing acc with
  | nil => rfl
  | cons row rows ih =>
    simp only [constants,List.map_cons,staticSieve,sieve]
    exact ih _

private def fixed357 : List Table := [(2,0x2),(3,0x6),(5,0x1e),(7,0x7e),(11,0x23b),(13,0x161b),(17,0x1a317),(19,0x30af3),(23,0x5335f),(29,0xc2edd6d),(31,0x6de3b84d),(37,0x9e9ffe9e5),(41,0x1ce7d5ff8e9),(43,0x7f9a3a3eedb),(47,0x7feafcd9eca9),(53,0x13df7173fbeff3),(59,0x7f6dde7f18e7fe7),(61,0x1afe9b6bffe6adef),(67,0x37beaf9fbf7fbfe5b),(71,0x7ffdbffefefceaef87),(73,0x1fdfd79bdbff5f7fde5),(79,0x5f5bcd9ffd7bf7ffff37),(83,0x6ec7bfa6ff77effff5eff),(89,0x1fdbeeffdff5feffdfbf0db),(97,0x1ddfdf7fdff9ffffff6bbe5b7),(101,0x17dfffffff2dfbaf36fbfff6ff),(103,0x37bfee933dffbfffffffdff7ff),(107,0x7fffff7fffffffcff7d95ffc5ed),(109,0x1ffeffdf7fd7f17f69ffffffdefb),(113,0x1dbfdf75bdfffffe3ffffeffedf6f),(127,0x7ffff6efffffffffefff6feefbf476ef),(131,0x7fdffeffffffffbfe7fefe5fbf7fec7f7),(137,0x179ffffffdfff7ffbee6ffbff7ffff47fff),(139,0x7def7f7bfdf6bffe7efeffffffffb7dffff),(149,0x1fffef7febffaffefdefffdfffbff7ffb5fdff),(151,0x7feffffefefffecf7bffffdfefbff7e77fdfff),(157,0x1f7fffffdffffe7fffffdffd7f7fddffdb6fff5f),(163,0x77ff7bffb7beeff7fffbf7fffffefdfff5ff7ffff),(167,0x7ffbf7ffffeff7fffdde7fdffbdffeffbf7dbfffff),(173,0x1f7fbfdefefbbf7fffffeffffffffeffffebff7ebfef),(179,0x7fbff7faffdef7ffbfff0ffffffdfffffffdffefff7ff),(181,0x1ffe7feefdfdffdffffff7fffdfffefffffb9bfffeffdf),(191,0x7fffedffffdfffffffffeefffbffffeff7fbd6fffb7dfbff),(193,0x1fffefffff7fbfedff37dfbbfffffbffbffffedfbffffffff),(197,0x1ffeffffbf7fffffffffffebfff5fffcfffdefbfff37ffdfff),(199,0x7feffdfffafffdffffffff7fffffbdfebfffe777fffffbfdff),(211,0x7ffeffffffbffffffffffffffffefffffeffffedd7feffdf7bded),(223,0x7fffbfffdfeffbfff3ffcffffbbfff7ffffffffff7f7fbf7ffffdfff),(229,0x1ffdffeffefddfbf7fbffffffdfdfffff7ffffffffbfdefffffbf7ffff)]

private theorem masks357 : constants 7 (pairs [2,3,5,7]) (selected 0x2ffffffffffff tables) = fixed357 := by
  decide +kernel

private def stripe357 (k : ℕ) : Bool :=
  let top := 2000000000/105
  let off := 50+k*blockSize
  let hi := min (blockSize-1) (top-off)
  let full := 2^(hi+1)-1
  (staticSieve off hi fixed357 full &&& (full ^^^ exceptions off hi candidates357)) == 0
set_option maxRecDepth 12000 in
private theorem s0 : stripe357 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s1 : stripe357 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s2 : stripe357 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s3 : stripe357 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s4 : stripe357 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s5 : stripe357 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s6 : stripe357 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s7 : stripe357 7 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s8 : stripe357 8 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s9 : stripe357 9 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s10 : stripe357 10 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s11 : stripe357 11 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s12 : stripe357 12 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s13 : stripe357 13 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s14 : stripe357 14 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s15 : stripe357 15 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s16 : stripe357 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s17 : stripe357 17 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s18 : stripe357 18 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s19 : stripe357 19 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s20 : stripe357 20 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s21 : stripe357 21 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s22 : stripe357 22 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s23 : stripe357 23 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s24 : stripe357 24 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s25 : stripe357 25 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s26 : stripe357 26 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s27 : stripe357 27 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s28 : stripe357 28 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s29 : stripe357 29 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s30 : stripe357 30 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s31 : stripe357 31 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s32 : stripe357 32 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s33 : stripe357 33 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s34 : stripe357 34 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s35 : stripe357 35 = true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem s36 : stripe357 36 = true := by decide +kernel

private theorem candidate0 : excluded [2,3,5,7] 7 18941719 = true := by
  unfold excluded
  dsimp only
  rw [show (18941719:ℕ).minFac=23 by norm_num1,show (18941719:ℕ)/23=823553 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate1 : excluded [2,3,5,7] 7 18651737 = true := by
  unfold excluded
  dsimp only
  rw [show (18651737:ℕ).minFac=13 by norm_num1,show (18651737:ℕ)/13=1434749 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 1434749))
private theorem candidate2 : excluded [2,3,5,7] 7 18112301 = true := by
  unfold excluded
  dsimp only
  rw [show (18112301:ℕ).minFac=19 by norm_num1,show (18112301:ℕ)/19=953279 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 953279))
private theorem candidate3 : excluded [2,3,5,7] 7 18085093 = true := by
  unfold excluded
  dsimp only
  rw [show (18085093:ℕ).minFac=13 by norm_num1,show (18085093:ℕ)/13=1391161 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 1391161))
private theorem candidate4 : excluded [2,3,5,7] 7 17306927 = true := by
  unfold excluded
  dsimp only
  rw [show (17306927:ℕ).minFac=11 by norm_num1,show (17306927:ℕ)/11=1573357 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate5 : excluded [2,3,5,7] 7 17207399 = true := by
  unfold excluded
  dsimp only
  rw [show (17207399:ℕ).minFac=11 by norm_num1,show (17207399:ℕ)/11=1564309 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate6 : excluded [2,3,5,7] 7 17106989 = true := by
  unfold excluded
  dsimp only
  rw [show (17106989:ℕ).minFac=17106989 by norm_num1,show (17106989:ℕ)/17106989=1 by decide]
  apply if_pos
  omega
private theorem candidate7 : excluded [2,3,5,7] 7 15758339 = true := by
  unfold excluded
  dsimp only
  rw [show (15758339:ℕ).minFac=29 by norm_num1,show (15758339:ℕ)/29=543391 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 543391))
private theorem candidate8 : excluded [2,3,5,7] 7 15719471 = true := by
  unfold excluded
  dsimp only
  rw [show (15719471:ℕ).minFac=71 by norm_num1,show (15719471:ℕ)/71=221401 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate9 : excluded [2,3,5,7] 7 15126791 = true := by
  unfold excluded
  dsimp only
  rw [show (15126791:ℕ).minFac=31 by norm_num1,show (15126791:ℕ)/31=487961 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 487961))
private theorem candidate10 : excluded [2,3,5,7] 7 14924519 = true := by
  unfold excluded
  dsimp only
  rw [show (14924519:ℕ).minFac=19 by norm_num1,show (14924519:ℕ)/19=785501 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate11 : excluded [2,3,5,7] 7 14808011 = true := by
  unfold excluded
  dsimp only
  rw [show (14808011:ℕ).minFac=19 by norm_num1,show (14808011:ℕ)/19=779369 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 779369))
private theorem candidate12 : excluded [2,3,5,7] 7 14301197 = true := by
  unfold excluded
  dsimp only
  rw [show (14301197:ℕ).minFac=14301197 by norm_num1,show (14301197:ℕ)/14301197=1 by decide]
  apply if_pos
  omega
private theorem candidate13 : excluded [2,3,5,7] 7 14159861 = true := by
  unfold excluded
  dsimp only
  rw [show (14159861:ℕ).minFac=17 by norm_num1,show (14159861:ℕ)/17=832933 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate14 : excluded [2,3,5,7] 7 13789229 = true := by
  unfold excluded
  dsimp only
  rw [show (13789229:ℕ).minFac=97 by norm_num1,show (13789229:ℕ)/97=142157 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate15 : excluded [2,3,5,7] 7 13716043 = true := by
  unfold excluded
  dsimp only
  rw [show (13716043:ℕ).minFac=11 by norm_num1,show (13716043:ℕ)/11=1246913 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 1246913))
private theorem candidate16 : excluded [2,3,5,7] 7 13472107 = true := by
  unfold excluded
  dsimp only
  rw [show (13472107:ℕ).minFac=11 by norm_num1,show (13472107:ℕ)/11=1224737 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 1224737))
private theorem candidate17 : excluded [2,3,5,7] 7 13344659 = true := by
  unfold excluded
  dsimp only
  rw [show (13344659:ℕ).minFac=3169 by norm_num1,show (13344659:ℕ)/3169=4211 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate18 : excluded [2,3,5,7] 7 13241537 = true := by
  unfold excluded
  dsimp only
  rw [show (13241537:ℕ).minFac=19 by norm_num1,show (13241537:ℕ)/19=696923 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 696923))
private theorem candidate19 : excluded [2,3,5,7] 7 13091543 = true := by
  unfold excluded
  dsimp only
  rw [show (13091543:ℕ).minFac=2897 by norm_num1,show (13091543:ℕ)/2897=4519 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate20 : excluded [2,3,5,7] 7 13059211 = true := by
  unfold excluded
  dsimp only
  rw [show (13059211:ℕ).minFac=11 by norm_num1,show (13059211:ℕ)/11=1187201 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate21 : excluded [2,3,5,7] 7 12750013 = true := by
  unfold excluded
  dsimp only
  rw [show (12750013:ℕ).minFac=107 by norm_num1,show (12750013:ℕ)/107=119159 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate22 : excluded [2,3,5,7] 7 12536599 = true := by
  unfold excluded
  dsimp only
  rw [show (12536599:ℕ).minFac=17 by norm_num1,show (12536599:ℕ)/17=737447 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 737447))
private theorem candidate23 : excluded [2,3,5,7] 7 12529423 = true := by
  unfold excluded
  dsimp only
  rw [show (12529423:ℕ).minFac=929 by norm_num1,show (12529423:ℕ)/929=13487 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate24 : excluded [2,3,5,7] 7 12510521 = true := by
  unfold excluded
  dsimp only
  rw [show (12510521:ℕ).minFac=17 by norm_num1,show (12510521:ℕ)/17=735913 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 735913))
private theorem candidate25 : excluded [2,3,5,7] 7 12389689 = true := by
  unfold excluded
  dsimp only
  rw [show (12389689:ℕ).minFac=13 by norm_num1,show (12389689:ℕ)/13=953053 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate26 : excluded [2,3,5,7] 7 12151723 = true := by
  unfold excluded
  dsimp only
  rw [show (12151723:ℕ).minFac=67 by norm_num1,show (12151723:ℕ)/67=181369 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 181369))
private theorem candidate27 : excluded [2,3,5,7] 7 12016213 = true := by
  unfold excluded
  dsimp only
  rw [show (12016213:ℕ).minFac=11 by norm_num1,show (12016213:ℕ)/11=1092383 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 1092383))
private theorem candidate28 : excluded [2,3,5,7] 7 11859797 = true := by
  unfold excluded
  dsimp only
  rw [show (11859797:ℕ).minFac=1427 by norm_num1,show (11859797:ℕ)/1427=8311 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate29 : excluded [2,3,5,7] 7 11518159 = true := by
  unfold excluded
  dsimp only
  rw [show (11518159:ℕ).minFac=73 by norm_num1,show (11518159:ℕ)/73=157783 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 157783))
private theorem candidate30 : excluded [2,3,5,7] 7 11040901 = true := by
  unfold excluded
  dsimp only
  rw [show (11040901:ℕ).minFac=11040901 by norm_num1,show (11040901:ℕ)/11040901=1 by decide]
  apply if_pos
  omega
private theorem candidate31 : excluded [2,3,5,7] 7 10560187 = true := by
  unfold excluded
  dsimp only
  rw [show (10560187:ℕ).minFac=11 by norm_num1,show (10560187:ℕ)/11=960017 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate32 : excluded [2,3,5,7] 7 10271629 = true := by
  unfold excluded
  dsimp only
  rw [show (10271629:ℕ).minFac=1451 by norm_num1,show (10271629:ℕ)/1451=7079 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate33 : excluded [2,3,5,7] 7 9826961 = true := by
  unfold excluded
  dsimp only
  rw [show (9826961:ℕ).minFac=9826961 by norm_num1,show (9826961:ℕ)/9826961=1 by decide]
  apply if_pos
  omega
private theorem candidate34 : excluded [2,3,5,7] 7 9548543 = true := by
  unfold excluded
  dsimp only
  rw [show (9548543:ℕ).minFac=17 by norm_num1,show (9548543:ℕ)/17=561679 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 561679))
private theorem candidate35 : excluded [2,3,5,7] 7 9373859 = true := by
  unfold excluded
  dsimp only
  rw [show (9373859:ℕ).minFac=11 by norm_num1,show (9373859:ℕ)/11=852169 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 852169))
private theorem candidate36 : excluded [2,3,5,7] 7 9256351 = true := by
  unfold excluded
  dsimp only
  rw [show (9256351:ℕ).minFac=13 by norm_num1,show (9256351:ℕ)/13=712027 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 712027))
private theorem candidate37 : excluded [2,3,5,7] 7 8920861 = true := by
  unfold excluded
  dsimp only
  rw [show (8920861:ℕ).minFac=19 by norm_num1,show (8920861:ℕ)/19=469519 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 469519))
private theorem candidate38 : excluded [2,3,5,7] 7 8852869 = true := by
  unfold excluded
  dsimp only
  rw [show (8852869:ℕ).minFac=17 by norm_num1,show (8852869:ℕ)/17=520757 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 520757))
private theorem candidate39 : excluded [2,3,5,7] 7 8815057 = true := by
  unfold excluded
  dsimp only
  rw [show (8815057:ℕ).minFac=79 by norm_num1,show (8815057:ℕ)/79=111583 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 111583))
private theorem candidate40 : excluded [2,3,5,7] 7 8594161 = true := by
  unfold excluded
  dsimp only
  rw [show (8594161:ℕ).minFac=31 by norm_num1,show (8594161:ℕ)/31=277231 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate41 : excluded [2,3,5,7] 7 8468287 = true := by
  unfold excluded
  dsimp only
  rw [show (8468287:ℕ).minFac=53 by norm_num1,show (8468287:ℕ)/53=159779 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate42 : excluded [2,3,5,7] 7 7845347 = true := by
  unfold excluded
  dsimp only
  rw [show (7845347:ℕ).minFac=17 by norm_num1,show (7845347:ℕ)/17=461491 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 461491))
private theorem candidate43 : excluded [2,3,5,7] 7 7747333 = true := by
  unfold excluded
  dsimp only
  rw [show (7747333:ℕ).minFac=11 by norm_num1,show (7747333:ℕ)/11=704303 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate44 : excluded [2,3,5,7] 7 7654271 = true := by
  unfold excluded
  dsimp only
  rw [show (7654271:ℕ).minFac=7654271 by norm_num1,show (7654271:ℕ)/7654271=1 by decide]
  apply if_pos
  omega
private theorem candidate45 : excluded [2,3,5,7] 7 6675409 = true := by
  unfold excluded
  dsimp only
  rw [show (6675409:ℕ).minFac=13 by norm_num1,show (6675409:ℕ)/13=513493 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 513493))
private theorem candidate46 : excluded [2,3,5,7] 7 6644741 = true := by
  unfold excluded
  dsimp only
  rw [show (6644741:ℕ).minFac=29 by norm_num1,show (6644741:ℕ)/29=229129 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 229129))
private theorem candidate47 : excluded [2,3,5,7] 7 6294469 = true := by
  unfold excluded
  dsimp only
  rw [show (6294469:ℕ).minFac=43 by norm_num1,show (6294469:ℕ)/43=146383 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate48 : excluded [2,3,5,7] 7 5746217 = true := by
  unfold excluded
  dsimp only
  rw [show (5746217:ℕ).minFac=5746217 by norm_num1,show (5746217:ℕ)/5746217=1 by decide]
  apply if_pos
  omega
private theorem candidate49 : excluded [2,3,5,7] 7 5655677 = true := by
  unfold excluded
  dsimp only
  rw [show (5655677:ℕ).minFac=23 by norm_num1,show (5655677:ℕ)/23=245899 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate50 : excluded [2,3,5,7] 7 5608573 = true := by
  unfold excluded
  dsimp only
  rw [show (5608573:ℕ).minFac=23 by norm_num1,show (5608573:ℕ)/23=243851 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate51 : excluded [2,3,5,7] 7 5432839 = true := by
  unfold excluded
  dsimp only
  rw [show (5432839:ℕ).minFac=5432839 by norm_num1,show (5432839:ℕ)/5432839=1 by decide]
  apply if_pos
  omega
private theorem candidate52 : excluded [2,3,5,7] 7 5057959 = true := by
  unfold excluded
  dsimp only
  rw [show (5057959:ℕ).minFac=17 by norm_num1,show (5057959:ℕ)/17=297527 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 297527))
private theorem candidate53 : excluded [2,3,5,7] 7 4888469 = true := by
  unfold excluded
  dsimp only
  rw [show (4888469:ℕ).minFac=17 by norm_num1,show (4888469:ℕ)/17=287557 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate54 : excluded [2,3,5,7] 7 4766303 = true := by
  unfold excluded
  dsimp only
  rw [show (4766303:ℕ).minFac=37 by norm_num1,show (4766303:ℕ)/37=128819 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate55 : excluded [2,3,5,7] 7 4632793 = true := by
  unfold excluded
  dsimp only
  rw [show (4632793:ℕ).minFac=11 by norm_num1,show (4632793:ℕ)/11=421163 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate56 : excluded [2,3,5,7] 7 4494649 = true := by
  unfold excluded
  dsimp only
  rw [show (4494649:ℕ).minFac=37 by norm_num1,show (4494649:ℕ)/37=121477 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 121477))
private theorem candidate57 : excluded [2,3,5,7] 7 4307053 = true := by
  unfold excluded
  dsimp only
  rw [show (4307053:ℕ).minFac=19 by norm_num1,show (4307053:ℕ)/19=226687 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 226687))
private theorem candidate58 : excluded [2,3,5,7] 7 3939287 = true := by
  unfold excluded
  dsimp only
  rw [show (3939287:ℕ).minFac=11 by norm_num1,show (3939287:ℕ)/11=358117 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 358117))
private theorem candidate59 : excluded [2,3,5,7] 7 3725293 = true := by
  unfold excluded
  dsimp only
  rw [show (3725293:ℕ).minFac=11 by norm_num1,show (3725293:ℕ)/11=338663 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 338663))
private theorem candidate60 : excluded [2,3,5,7] 7 3578249 = true := by
  unfold excluded
  dsimp only
  rw [show (3578249:ℕ).minFac=3578249 by norm_num1,show (3578249:ℕ)/3578249=1 by decide]
  apply if_pos
  omega
private theorem candidate61 : excluded [2,3,5,7] 7 3553463 = true := by
  unfold excluded
  dsimp only
  rw [show (3553463:ℕ).minFac=3553463 by norm_num1,show (3553463:ℕ)/3553463=1 by decide]
  apply if_pos
  omega
private theorem candidate62 : excluded [2,3,5,7] 7 3542851 = true := by
  unfold excluded
  dsimp only
  rw [show (3542851:ℕ).minFac=13 by norm_num1,show (3542851:ℕ)/13=272527 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 272527))
private theorem candidate63 : excluded [2,3,5,7] 7 3478973 = true := by
  unfold excluded
  dsimp only
  rw [show (3478973:ℕ).minFac=41 by norm_num1,show (3478973:ℕ)/41=84853 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 84853))
private theorem candidate64 : excluded [2,3,5,7] 7 3288431 = true := by
  unfold excluded
  dsimp only
  rw [show (3288431:ℕ).minFac=73 by norm_num1,show (3288431:ℕ)/73=45047 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 45047))
private theorem candidate65 : excluded [2,3,5,7] 7 2695859 = true := by
  unfold excluded
  dsimp only
  rw [show (2695859:ℕ).minFac=173 by norm_num1,show (2695859:ℕ)/173=15583 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate66 : excluded [2,3,5,7] 7 2472493 = true := by
  unfold excluded
  dsimp only
  rw [show (2472493:ℕ).minFac=1049 by norm_num1,show (2472493:ℕ)/1049=2357 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate67 : excluded [2,3,5,7] 7 2422729 = true := by
  unfold excluded
  dsimp only
  rw [show (2422729:ℕ).minFac=193 by norm_num1,show (2422729:ℕ)/193=12553 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate68 : excluded [2,3,5,7] 7 2269787 = true := by
  unfold excluded
  dsimp only
  rw [show (2269787:ℕ).minFac=13 by norm_num1,show (2269787:ℕ)/13=174599 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate69 : excluded [2,3,5,7] 7 2231623 = true := by
  unfold excluded
  dsimp only
  rw [show (2231623:ℕ).minFac=2231623 by norm_num1,show (2231623:ℕ)/2231623=1 by decide]
  apply if_pos
  omega
private theorem candidate70 : excluded [2,3,5,7] 7 2119987 = true := by
  unfold excluded
  dsimp only
  rw [show (2119987:ℕ).minFac=29 by norm_num1,show (2119987:ℕ)/29=73103 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 73103))
private theorem candidate71 : excluded [2,3,5,7] 7 2064841 = true := by
  unfold excluded
  dsimp only
  rw [show (2064841:ℕ).minFac=103 by norm_num1,show (2064841:ℕ)/103=20047 by decide]
  split
  · rfl
  · decide +kernel
private theorem candidate72 : excluded [2,3,5,7] 7 2064089 = true := by
  unfold excluded
  dsimp only
  rw [show (2064089:ℕ).minFac=17 by norm_num1,show (2064089:ℕ)/17=121417 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 121417))
private theorem candidate73 : excluded [2,3,5,7] 7 1534361 = true := by
  unfold excluded
  dsimp only
  rw [show (1534361:ℕ).minFac=29 by norm_num1,show (1534361:ℕ)/29=52909 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 52909))
private theorem candidate74 : excluded [2,3,5,7] 7 1425671 = true := by
  unfold excluded
  dsimp only
  rw [show (1425671:ℕ).minFac=13 by norm_num1,show (1425671:ℕ)/13=109667 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 109667))
private theorem candidate75 : excluded [2,3,5,7] 7 1389001 = true := by
  unfold excluded
  dsimp only
  rw [show (1389001:ℕ).minFac=1389001 by norm_num1,show (1389001:ℕ)/1389001=1 by decide]
  apply if_pos
  omega
private theorem candidate76 : excluded [2,3,5,7] 7 888079 = true := by
  unfold excluded
  dsimp only
  rw [show (888079:ℕ).minFac=19 by norm_num1,show (888079:ℕ)/19=46741 by decide]
  apply if_pos
  exact Or.inr (Or.inr (by norm_num1 : ¬Nat.Prime 46741))
private theorem candidatesOK : candidates357.all (excluded [2,3,5,7] 7) = true := by
  simp only [candidates357,List.all_cons,List.all_nil,Bool.true_and,candidate0,candidate1,candidate2,candidate3,candidate4,candidate5,candidate6,candidate7,candidate8,candidate9,candidate10,candidate11,candidate12,candidate13,candidate14,candidate15,candidate16,candidate17,candidate18,candidate19,candidate20,candidate21,candidate22,candidate23,candidate24,candidate25,candidate26,candidate27,candidate28,candidate29,candidate30,candidate31,candidate32,candidate33,candidate34,candidate35,candidate36,candidate37,candidate38,candidate39,candidate40,candidate41,candidate42,candidate43,candidate44,candidate45,candidate46,candidate47,candidate48,candidate49,candidate50,candidate51,candidate52,candidate53,candidate54,candidate55,candidate56,candidate57,candidate58,candidate59,candidate60,candidate61,candidate62,candidate63,candidate64,candidate65,candidate66,candidate67,candidate68,candidate69,candidate70,candidate71,candidate72,candidate73,candidate74,candidate75,candidate76]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem base357 : tripleCheck 3 5 7 0x2ffffffffffff candidates357 = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨candidatesOK,?_⟩
  have indices : List.range ((2000000000/105-50)/blockSize+1) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] := by decide
  have checks : (List.range ((2000000000/105-50)/blockSize+1)).all stripe357 = true := by
    rw [indices]
    simp only [List.all_cons,List.all_nil,Bool.true_and,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36]
  apply List.all_eq_true.mpr
  intro k hk
  have hk' : k ∈ List.range ((2000000000/105-50)/blockSize+1) := hk
  have ok := List.all_eq_true.mp checks k hk'
  simp only [compiled,masks357]
  exact ok

theorem first_family : OMA.R_oeis_a128276_R1.H1 := by
  intro r q rp qp cr rq limit
  have size : 229^2 < 4*(2*(3*5*7*r*q)) := by
    have h := Nat.mul_le_mul (show 8≤r by omega) (show 9≤q by omega)
    nlinarith only [h]
  have h := triple_sound rp qp cr rq (by decide : 0<3*5*7) limit size base357
  rw [show 2*(3*5*7*r*q)=210*r*q by ring] at h
  exact h
end ThreePrimeSieve

theorem OMA.solution : OMA.R_oeis_a128276_R1.H1 := ThreePrimeSieve.first_family
