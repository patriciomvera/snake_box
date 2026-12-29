import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7Rup
def Sat (f : Nat → Bool) (m : Nat) : Prop := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)
def outside (m a : Nat) : Nat := m ^^^ (m &&& a)
def other (k : Nat) : Nat := if k%2=0 then k+1 else k-1
def augment (a k : Nat) := a ||| 2^(other k)
theorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Sat f m) : Bad f m := by
  intro i hi he
  exact h ⟨i,hi,he⟩
theorem bad_extend {f : Nat → Bool} {a : Nat} (h : Bad f a) {k : Nat}
    (trueLit : f (k/2) = (k%2 == 0)) : Bad f (augment a k) := by
  intro i hi he
  simp only [augment,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hi
  rcases hi with hOld|hNew
  · exact h i hOld he
  · have hh := of_decide_eq_true hNew
    subst i
    unfold other at he
    split at he
    · have eq : (k+1)/2 = k/2 := by omega
      have mod : (k+1)%2 = 1 := by omega
      rw [eq,mod] at he
      simp_all
    · have eq : (k-1)/2 = k/2 := by omega
      have mod : (k-1)%2 = 0 := by omega
      rw [eq,mod] at he
      simp_all
theorem outside_bit {m a i : Nat} (hm : m.testBit i = true) (ha : a.testBit i = false) :
    (outside m a).testBit i = true := by
  simp [outside,Nat.testBit_xor,Nat.testBit_and,hm,ha]
theorem conflict {f : Nat → Bool} {m a : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 0) : False := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have t := outside_bit hi b
    simp [eq] at t
  · exact hb i b he
theorem unit {f : Nat → Bool} {m a k : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have z := outside_bit hi b
    rw [eq,Nat.testBit_two_pow] at z
    have h := of_decide_eq_true z
    subst i; exact he
  · exact False.elim (hb i b he)
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)

def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (w : Nat) := readBits 8192 w
def rup : Nat → Store → Nat → Nat → Bool
 | 0,_,_,_ => false
 | n+1,s,a,code =>
   let m := get s (code%32768)
   let d := outside m a
   if d=0 then true
   else let k := d.log2
        d == 2^k && rup n s (augment a k) (code/32768)
theorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (bad : Bad f a) (ok : rup n s a code = true) : False := by
  induction n generalizing a code with
  | zero => simp [rup] at ok
  | succ n ih =>
    simp only [rup] at ok
    split at ok
    · rename_i z
      exact conflict (h _) bad z
    rename_i nz
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
    have t := unit (h (code%32768)) bad (beq_iff_eq.mp eq)
    exact ih _ _ (bad_extend bad t) rest
theorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (ok : rup n s a code = true) : Sat f a := by
  apply Classical.byContradiction
  intro no
  exact rup_bad n s h a code (bad_of_not_sat no) ok

structure Step where
  word : Nat
  count : Nat
  code : Nat

def build : Store → Nat → List Nat → Store
 | s,_,[] => s
 | s,i,w::ws => build (put 15 s i (val w)) (i+1) ws
theorem build_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ws : List Nat)
    (hs : ∀ w ∈ ws, Sat f (val w)) : Good f (build s i ws) := by
  induction ws generalizing s i with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    · exact insert 15 h i (hs x (by simp))
    · intro w hw; exact hs w (by simp [hw])
def initial (ws : List Nat) := build (.tip (val (ws.headD 0))) 0 ws
set_option maxRecDepth 8192 in
theorem initial_good {f : Nat → Bool} (ws : List Nat) (hne : ws ≠ [])
    (h : ∀ w ∈ ws, Sat f (val w)) : Good f (initial ws) := by
  apply build_good
  · intro i
    cases ws with
    | nil => contradiction
    | cons x xs => exact h x (by simp)
  · exact h

def run : Store → Nat → List Step → Option Store
 | s,_,[] => some s
 | s,i,t::ts =>
   if rup t.count s (val t.word) t.code then
     run (put 15 s i (val t.word)) (i+1) ts
   else none
theorem run_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ts : List Step)
    (out : Store) (e : run s i ts = some out) : Good f out := by
  induction ts generalizing s i with
  | nil => simp [run] at e; subst out; exact h
  | cons t ts ih =>
    simp only [run] at e
    split at e
    · rename_i ok
      exact ih _ (insert 15 h i (rup_sound t.count s h (val t.word) t.code ok)) _ e
    · simp at e
def fits (s : Store) (os : List (Nat × Nat)) : Bool :=
  os.all fun x => get s x.1 == val x.2
def check (ws : List Nat) (ts : List Step) (os : List (Nat × Nat)) : Bool :=
  if ws.isEmpty then false
  else match run (initial ws) ws.length ts with
       | none => false
       | some s => fits s os
theorem check_sound {f : Nat → Bool} (ws : List Nat) (ts : List Step) (os : List (Nat × Nat))
    (h : ∀ w ∈ ws, Sat f (val w)) (ok : check ws ts os = true) :
    ∀ o ∈ os, Sat f (val o.2) := by
  unfold check at ok
  split at ok
  · simp at ok
  rename_i hn
  have hne : ws ≠ [] := fun e => by subst ws; simp at hn
  split at ok
  · simp at ok
  rename_i out e
  have g := run_good _ (initial_good ws hne h) ws.length ts out e
  intro o ho
  have z := List.all_eq_true.mp ok o ho
  rw [←beq_iff_eq.mp z]
  exact g o.1
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
def gather (ss : List (List Nat)) (is : List (Nat × Nat)) : List Nat :=
  is.map fun p => (ss[p.1]?.getD [])[p.2]?.getD 0
def indexOK (ss : List (List Nat)) (is : List (Nat × Nat)) : Bool :=
  is.all fun p => decide (p.1 < ss.length) && decide (p.2 < (ss[p.1]?.getD []).length)
theorem gather_sound {f : Nat → Bool} (ss : List (List Nat)) (is : List (Nat × Nat))
    (good : ∀ s ∈ ss, ∀ w ∈ s, Sat f (val w)) (ok : indexOK ss is = true) :
    ∀ w ∈ gather ss is, Sat f (val w) := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  have a := of_decide_eq_true ha
  rw [List.getElem?_eq_getElem a,Option.getD_some] at hb ⊢
  have b := of_decide_eq_true hb
  rw [List.getElem?_eq_getElem b,Option.getD_some]
  exact good _ (List.getElem_mem a) _ (List.getElem_mem b)
end Q7Rup

namespace U25NextBalanced
open Q7Rup
def ws : List Nat := [0xa3009002800c004, 0x10e004, 0x1680a404a005, 0x1a80a404a005, 0x1a80b404a005, 0x2a812408a005, 0x8b02580ac03600f005c024006, 0xa303180ac04e024011c084006, 0x1780a404e007, 0x8c016007002000c8058028008, 0x9402a00700300148098048008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0xae811400a, 0x9602b007803001680a804800c, 0x9602b00d803001680a804800c, 0x9602b00d803c01800b404800c, 0x9602b00d803c01800b405400c, 0x1780ac04e00f, 0x3780bc04e00f, 0x1f80bc05600f, 0x3780fc05e00f, 0x9a02d007803801a80c8048014, 0x9a02d00e803c01c00d4048014, 0x1a8074032015, 0x9b02d80ec03e01c00dc04c016, 0x2b80dc032017, 0x4c8164032017, 0x1b80cc04e017, 0x1f80dc066017, 0x3b80dc066017, 0x492018, 0x3c8164092019, 0x3c81640aa019, 0x3c81840b2019, 0x1e80d405a01d, 0x2080f406a01d, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0xb0038010006102f01600a0020, 0xb48144022, 0x1a80b4052025, 0x3280d4052025, 0x3280d405a025, 0x9702b80dc03e01800bc054026, 0x3380dc05e027, 0x3881a40ca029, 0x3c81c40d2029, 0x3881b409a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0x2080fc06e02f, 0x3f81c40de02f, 0xb802000e206e03601a00a0030, 0x3a81940aa035, 0x3c81d40aa035, 0x99016a035, 0x3c81dc0ce037, 0x3f81dc0ce037, 0xbc03e010007903a01a00b0038, 0xbc03e010007903b01a00b0038, 0xba817403a, 0x4081fc08203f, 0x4081f40e2041, 0x4081fc0e2041, 0xa203100c8054026012008a042, 0xbc8184042, 0x3a81640aa045, 0x3a81740aa045, 0x3c81840b2049, 0xae03700f806002e81680a804c, 0x7881c40d2051, 0x7881c40da051, 0x7882040e2051, 0xba03d00f807803a81c80c8054, 0x3c81dc0ce057, 0x3c81d40d2059, 0x3c81dc0ea059, 0x4081e40ea059, 0xc281b405a, 0x4081fc0e2061, 0xa401c2061, 0xc501c8064, 0xc581cc066, 0x3c81c40d2067, 0x7881c40da069, 0x7881c40de069, 0x7882040e2069, 0xc681d406a, 0x7881c40de06d, 0x7882040e206d, 0x7882040e206f, 0x542070, 0x4081fc0f2071, 0xc881e4072, 0x492098, 0x4b20a8, 0x4ba0ac, 0x414117, 0x410119, 0x414119, 0x408129, 0x410129, 0x414129, 0x41c129, 0x42c129, 0x37ae129, 0x40812d, 0x40c12d, 0x41812d, 0x41c12d, 0x42c12d, 0x37ae12d, 0x40412f, 0x404133, 0x414133, 0x40c135, 0x414135, 0x404137, 0x410141, 0x418141, 0x420141, 0x37ae141, 0x40c145, 0x414145, 0x414147, 0x40c15d, 0x41815d, 0x42015d, 0x418161, 0x410171, 0x40c175, 0x414175, 0x410179, 0x414179, 0x420179, 0x37ae179, 0x40a203, 0x412207, 0x41a20b, 0x42220f, 0x432217, 0x9704b0248, 0x522258, 0x542265, 0x6d43672317, 0x34a9a3f, 0x35b9ac7, 0x3615af5, 0x36cdb51, 0x37adbc1, 0xe005, 0x86005, 0x64012007, 0x64012005, 0xa4032009, 0x7401a005, 0xb403a00d, 0xbc01e007, 0x13c05e00f, 0x1e009, 0xa200f, 0x162031, 0x3e01d, 0x3a013, 0x3a00b, 0x7601d, 0xb601d, 0x13a01d, 0x8403a019, 0x4e023, 0x56023, 0x1c40a204d, 0x1c40a2049, 0x1c40c2051, 0xd6065, 0xe6065, 0xd6067, 0xe6067, 0xe606b, 0x1ce067, 0x1d40d2065, 0x1a40ca045, 0x1d40ca045, 0xda06b, 0xd602b, 0xea073, 0x1f40ea05d, 0x1fc0ee05f, 0x186087, 0x1860a3, 0x13e093, 0x13e08b, 0x17609f, 0x1b609f, 0x176093, 0x17608b, 0x1b60bb, 0x3c41620af, 0x3c41620ad, 0x3c41620a9, 0x1ca0c3, 0x1ca0a3, 0x1ce0c3, 0x1ce0a3, 0x1d60c3, 0x1d60a3, 0x1e60a3, 0x1fe0fd, 0x1fa0bb, 0x1fe0bb, 0x1e60bb, 0x1d60bb, 0x12e017, 0x16e037, 0x18a045, 0x18e047, 0x1ba05d, 0x1ea075, 0x1f2079, 0x6f041fc07e, 0x69c34862eb, 0x35edacb, 0xd09679415c02e, 0x6e541f0078, 0xd0b67a415802c, 0x6b2b4e22f3, 0x337198d, 0x66eb31a2cf, 0x337598f, 0x66eb31a2cd, 0x33cd9bb, 0x67a33762d9, 0x679b3722d3, 0xcf466e45b22d3, 0x33d19bd, 0x685b37a2d9, 0x67a33762d3, 0xd0b66ec5b22d3, 0x34259e7, 0xd0a679c15c02e, 0xd09679415802c, 0x34299e505702b005c02c, 0x34299e9, 0xd0b67a415c02e, 0x342d9e705702b005c02c, 0x347da13, 0x3481a15, 0x3485a17, 0x34d9a41, 0x69b347e2eb, 0x34dda43, 0x69bb4822eb, 0x3535a6f, 0x6a6b4da2f3, 0x3539a71, 0x6a734de2f3, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x6c2b5ba30b, 0x6c8b5ea30b, 0x6ce3616315, 0x6d43646315, 0x6d9b67231b, 0x6e4b6ca323, 0x3725b67, 0x3781b95, 0x81808802400a0030010005, 0x82808802400a0030010005, 0x6f5c08802400a0030010005, 0x8200a00300100038018008, 0x8300a00300100038018008, 0x8380a00300100038018008, 0x6f5c0a00300100038018008, 0x10302700b803c010007402800c, 0x10602700b803c010007402800c, 0x10802700b803c010007402800c, 0x10b02700b803c010007402800c, 0x8080e406a0330190084022, 0x8280e406a0330190084022, 0x8600e406a0330190084022, 0x10c03980ec06e034019c08c026, 0x8080fc07c03901a80b403a, 0x8300fc07c03901a80b403a, 0x8600fc07c03901a80b403a, 0x6e541f807c, 0xde06e4c1f807c, 0xd366954180040, 0xd376904180040, 0xd38690c180040, 0x1a6ed1f8bac180040, 0x1a70d208bac180040, 0x6f0772a0f3, 0xcc60aec124004, 0xa801e20b1, 0x1a6c16c82e8138022, 0x66e018609c, 0x33702cf, 0x33702cd, 0x66e013c09c, 0x33180a3, 0x663018600a, 0x66e013e086, 0x1b66d858c6c0cc064, 0x33c8022, 0xdb36ce34da31b1858bcc146042, 0x679b3742d304e021804401e, 0x6d441fc0fd, 0x12c050008203e01e00e0060020, 0x4c80e403a01b00cc044012, 0x19e6cdd0278138022, 0x1b66d858c6c1cc0e4, 0x372a322, 0xcc7007400c004, 0x3374023, 0xb385980db, 0x67981b6022, 0x6f5b7260db, 0x37adb67, 0x6bd46340e5, 0x6798144004, 0x1bd6db2eb741e40bb, 0x6c2f5ee0fe, 0x6bdf4822f3, 0x82816807403900f00740350120088028012, 0x13405a01d007803801a80b4028005, 0x1820b1, 0x33cc2d9, 0x6bd41b40a3, 0x66eb31a0bb, 0x347f9ba060028c084040, 0x33700bb, 0x6d446460f2, 0xd208bcc180040, 0x1bc0d85eb7464430a, 0x6bd74de2f2, 0x5e42d2, 0x198c179024811400a, 0x3374043, 0xb405880e406a019, 0x69c34862f3, 0x1a14cf3896016202c, 0xb60162028, 0xd20e6e8180040, 0xdebeb2b53a31412e09601fa0f906e02d01620a203880f005a02400a0030010005, 0xd7a8c6c628071034816808a029, 0x36cdb23d6ee9bc6160da, 0xd09679416202c, 0xd7aeb773782d2, 0xda86c2c14606b, 0x66ec5e62d9, 0x1a3f1910bcc1e40ea07303901b40ba, 0x36c9b0b, 0x3729addd378c2c5e60da, 0x6e535ea30b, 0x12807882c40e204101e00e005e02d014809001e00c, 0x4a41e20b10388104078038016809004000c, 0x7882b00e206901e00c005a0240100038018008]
def ts : List Step := [⟨0xf105602a00e203c01c00c005a029012008001c00c,15,0x120008011000d8022c045006700cc002c0b3009b003e02380308060⟩, ⟨0x19e8011007400c004,7,0x3b407280280274000005200a5⟩, ⟨0xcf404a41e20b405601c407003501800b404802000e8050010006,51,0xf002280db00820118025003a0088035c08c810c013005a008e813601b402e8055803000aa00c802d00310170036400b0017001c00400438113010601f803d807400d801c8046808c01140224034806800cc019405200a6014e02a004e8023⟩, ⟨0x19e807882d01580a803880e006a03001780b405201d,36,0x9402ec06d00ba0088005c08a810d010801d4046008b00dc01b40b40010015400bc02a802e0014002c0b4809e02ce00a404d80a80152006000f808e00c2018004e8023⟩, ⟨0xf105a02b8158071034810807003501800bc05a02200e8064010005,45,0x2c003a007005c80090232013002a0136009402ec06d00ba016c011000b0017022a0434042007500c601c8038808d0118022c045008900de01b8036806c00d6004002a80560148029805400a9003002740118004⟩, ⟨0xbc04b82300f105701e40e206802c00e006e03301800bc0540260100064028008,7,0x16c016003c003a007800480db⟩, ⟨0xb804d813207903a81c40d806802c80e006e030017809803200f,8,0x2a00d400c804e0036013405080d6⟩, ⟨0x2180bc05c026c12e08c03c415c09903e01e40ea07103601a007003701980c005e02600e806402800f,14,0x2e811d007802e400f016c001205b405300a70152028005d00db⟩, ⟨0x1e20b405702b013207103601a007003501800bc05a02200e806401e005,46,0x270009006a0070009816e026c012805b80bb01b402e80220016002e0454086808400ea0214041006300ec01c8038808d0118022c045008900de01b8036806c00d6004005200a6015002a400c009d004602800508004⟩, ⟨0x2b00e406a032010807803301800bc05a027012008803a00f,11,0xb409b011700e40224035800e00240290053009d⟩, ⟨0x347f9e816c85e416208001e00e004001d,33,0x930202058807f0123009e010801e813c02520530095012b01d400a00a58120004c042c03c00960116022004300a2028e029805380a8012404ec0a980e8⟩, ⟨0x148083010007c03b81c80d405802a014009803c010007402800c,12,0x4e014405e004601b2047008a008100fe029805380a8⟩, ⟨0x2900bc02000f807903501a00c8058028013008403c01c00d404401d00c8030010006,19,0x1806a804b0072002408c006400c4022c0b90037017400f001d80a3014802a400c00db⟩, ⟨0x5100c8054026012008a042,2,0x6b8041⟩, ⟨0x8280c8054026012008402400a0030010005,3,0x5d0086807c⟩, ⟨0x52017804001f00f206a03401900a004c02100f0070035012008803a019006002000c005,14,0x2300d9022801fc0458175004000840110173014e02a00548018⟩, ⟨0x347f9e816c88301e20b104001f00f00350168074010005,61,0x15901bc041c0a1813401a004fc08f00e002b6058c08280940126040c080810201fc0400091804f008400f409e0129029804a809580ea0050052c09000d9004c045003c00a2028e029805380a800b802a400c015400700240093801f011c018406380600190027401180920276054c0740004⟩, ⟨0x1a3fcf403c416203501780b403a00f,72,0xe036008d008d003c006808b0009016801100218005023004d80b8004a01b402e800b0017021a021003e807500e60190045817702ec05c401800590064016801880b802de05ac002013a013c027c05080a00148029805400c6011e017c0548018013a008c072813b02a603a00ab816a02a8007c047006100c000e0048005c024e032006380a2⟩, ⟨0x4140b403e01e00c805001c00d406002d00e806401c005,18,0x2201150094023006d00ba021a04440a30004013402a00548018013a008c03a8084⟩, ⟨0x1a3fcf40b6416208002800f007001d00c8038018004,20,0x25e04b007500280296009803c808c0222026409d00010144051c05400a901ca04ec0a980e8⟩, ⟨0xd1fe7a05b20f105881e00da06401a80b403a00e,22,0x45817902ee0288019009a02f4012002d005c004602740aa00380120049c00f808e00c2031c03000c8⟩, ⟨0xd1fe7a05b20f105881b40c804c01a80b403a00e,30,0xbb017b0008026804b817a02e2012002a803200b402e002e008f0152055001c0090024e007c0470061018e0180064009d004604ec0a980e8⟩, ⟨0x2d0158071036019009804201c00d406002d00e806401c005,22,0xba8044028c02b408a810d00ea043c046008b011401b8036806c0020001004d00a80152006004e8023⟩, ⟨0x66e0138086,2,0x97812c⟩, ⟨0x68ff3d02d907882c40c804c01a80b403a00e,59,0x124013011200f404fc0840058020c057808200930202053407f004f02c004a009e014a01cc0390029014b025a033c06700cc019400a00a880ea02fc026409d000102fa05f00510147014e02a002e00a902a800e00480127003e023803080c700c0032004e802301ca04ec0a980e8⟩, ⟨0x1a3fcf403c416204c01a80bc05a01d,53,0x35015c014001a00460236036405a803601760454040014501040230045808a011201b8036806c00d600400158031016002bc0bf80a4014c029c05400a900300274011813b01d0055c0b50154003e023803080600070024002e01270190031c0510178⟩, ⟨0xcc70074032009,3,0x4e804c809a⟩, ⟨0x34299e707882c406a01d,59,0x4c80278128027804200a500e601c8016009680ce00500544075017e000202e40020011002001b009f808a0224043c0c08030015806000bc015302760394074015702d4008c04e80f602ac03c007780a2014e02a0063005c0152055001c0090024e007c0470061018e018006400f3⟩, ⟨0x347f9e60a004a01e20b101a80bc03a004,28,0xae0098012000c0296002009d01410144051c02e00a902a800e0048012702a6055c0a4018101ca039c00f808e00c2031c03000c8⟩, ⟨0x4d02640b401e00e006c035012008803a014,6,0x9b00ba002c005c05200a6⟩, ⟨0x34280f105880d403a00d,42,0xc1807a00d404fc09c005802bc04100498101029a03f807d016002a203d806780ce0198032809980f201e20504000809d0138028c06380c60262013c09e80a7007a030409b813b01ce02a00c100a6⟩, ⟨0xa002c410004101c00d404001d,4,0x4c00900510147⟩, ⟨0x6b774de2f306d02a00e205a01c00c005202400a0030010005,19,0x500029015a005c002c083810e00d404140a68125012c040c09c810b02040588080004f⟩, ⟨0xd0a05001e20b102080d404801d,39,0x610019807400e403c8045008902ca0198032800b00ae061809a80a2018c0170054801802a800e0048012702ae05200c080e5003e023803080c700c00320098813b01ce06080c28024⟩, ⟨0x68ff4280f1058828806a01d,65,0x4a005e02dc05d80da0174002c022001700ce044c086008300e8022c045007800ee06200120123030e024c08080fe02a4038c00180e9028200a00510147014a029c02e00a90030055001c0090024e055c0a4018101ca007c0470061018e0180064013d017e03000c280fa007a030409b813b01ce02a00c100a6⟩, ⟨0x347fa1407882c406a01d,44,0x30603c80018029031001e8035013f027001600af0104012604040a680fe02c001080a580cf019c033006500be031203e80a380c7018c054c0ab81480262013c09e80a7007a030409b813b01ce02a00c100a6⟩, ⟨0x1a1407882c406a01d,25,0x16a01be057007b018a0262055c09d814801ce060807980a2018c01700aa00380120049c00f808e00c2031c03000c8⟩, ⟨0x67985e401d,9,0xbd026601080a880a3015004ec0a980e7⟩, ⟨0x69073cc0a803880e006a0300148074028008,22,0xc38003013805040a48103020404000c60093020203f407e003d018204dc09e813b01ce029805380a8⟩, ⟨0xdeb83c416204101a80a404801d,19,0x15c0c3000b00f401a8051005c0152055001c0090024e026c00f808e00c2031c03000c8⟩, ⟨0xdeb6b7417605a,6,0x820161009e050806980c5⟩, ⟨0x1b66d20e6e818601d,27,0x244083005300a402c4057805802700410049810101fa03f0027803d0278052807300e4025c033406580c9014a02980538095⟩, ⟨0xdeb690737401d,25,0x109027c053c027816102c602500818102020003f001e818f0126040407f00420320042c09f8096014c029c07c8153⟩, ⟨0x69c74dfa41,7,0x378071014402a0040c08100ff⟩, ⟨0x33740f105880d405201d,46,0xa5012e007a010806e8155032403ec07c00f50010003009d0057000600a40c3018e00f401a80c8815802a603940a380a5014c0318054818d013603dc0c581540070024000c001f011c0184063806000b8049c06400a2⟩, ⟨0xdebec2c1fc0fc07903c41d40b102080d405201d,31,0x16009800b301640178084810a023e037001f803e0054061809a818e0048028802e00a902a800e00480127003e023803080c700c0032003d0161⟩, ⟨0xd37e7a41e20bb05880d405201d,45,0x12001400380b380290046027407a00e101f004880ca010400e001a8027818f01a8034c06900d1018a02880a380a7018c0170054815400700240093809b003e023803080c700c003200c900f70316024c08080fd⟩, ⟨0x69bf3d20f105880d405201d,32,0x2c805940b38029013a03d0070802401f0049006e803d032a06480510147014c031802e00a902a800e00480127003e023803080c700c0032007b818b⟩, ⟨0x33d20f105880d405201d,29,0x16402ca059c014809d01e8038401200f8024203ec0cb00a2028e031802e00a902a800e00480127003e023803080c700c0032007b818b⟩, ⟨0xf105880d405201d,30,0x820194009e063c06a00d301a40344062803d01f80400081010302ba024c080814e01fc054407680eb032e064c0a380a6014e03e407b818b⟩, ⟨0x685b3762d9,3,0x544077015f⟩, ⟨0x34dc0f1058810406a01d,44,0x20001007080ea00b402700140186024c04b403d00700294064409d8199001a053006200c3007a03e007e00fb01440294053005c0152055001c0090024e007c0470061018e018006400f70316055c0cc0024⟩, ⟨0x1bd7d0b67a415c0ac036014007e03c018008003a008,7,0x500890011013a03d00708070⟩, ⟨0x6e540fc07c,4,0x1a0037008f010b⟩, ⟨0x1bd7dca69c34de2f316c8b4c15c0ac036014007e03c018008003a008,13,0xc20258013c07501630336040c07c010202aa040005380a8⟩, ⟨0x1bd7dca69c34df9ba16c8b4c15c0ac036014007e03c018008003a008,14,0x7c00dd033600f4075014a025204b8021019d014a02980540153⟩, ⟨0xd3869bc5b22d2,11,0x574076010301f004080aa810002a2024c08080fd⟩, ⟨0x66e81e20b102080fc06a01d,33,0x19e0338010002d0049007e061803d01810322039405100c600b802a40aa00380120049c00f808e00c2031c03000c80048067c0c900f7031606680ab8198⟩, ⟨0x1e20bb058810406a01d,40,0xb004c005980b201600178084810a023e0370020003f02c20618082007a009e063c06a00d301a4034406280a700b802a40aa00380120049c00f808e00c2031c03000c80126040407e819a⟩, ⟨0xf1058810406a01d,30,0x12807a034006440cc80f801ba00f40d08192033400900510147014c02a40aa00380120049c00f808e00c2031c03000c801ee062c0ab8198⟩, ⟨0x7882c406a01d,12,0x24403e00c90199024205600d10157033003dc0c58147⟩, ⟨0x331c12c09403c41580a803880e006002f01680a403a00f,14,0x780550024002c00500020274027804e809b003e02380308060⟩, ⟨0xdebe6381e20ac05401c407003001780b405201d,17,0x13a00100008006000b008e04480d200a9013a01a8038009b003e02380308060⟩]
def os : List (Nat × Nat) := [(359,0xf105602a00e203c01c00c005a029012008001c00c), (360,0x19e8011007400c004), (361,0xcf404a41e20b405601c407003501800b404802000e8050010006), (362,0x19e807882d01580a803880e006a03001780b405201d), (363,0xf105a02b8158071034810807003501800bc05a02200e8064010005), (364,0xbc04b82300f105701e40e206802c00e006e03301800bc0540260100064028008), (365,0xb804d813207903a81c40d806802c80e006e030017809803200f), (366,0x2180bc05c026c12e08c03c415c09903e01e40ea07103601a007003701980c005e02600e806402800f), (367,0x1e20b405702b013207103601a007003501800bc05a02200e806401e005), (368,0x2b00e406a032010807803301800bc05a027012008803a00f), (369,0x347f9e816c85e416208001e00e004001d), (370,0x148083010007c03b81c80d405802a014009803c010007402800c), (371,0x2900bc02000f807903501a00c8058028013008403c01c00d404401d00c8030010006), (372,0x5100c8054026012008a042), (373,0x8280c8054026012008402400a0030010005), (374,0x52017804001f00f206a03401900a004c02100f0070035012008803a019006002000c005), (375,0x347f9e816c88301e20b104001f00f00350168074010005), (376,0x1a3fcf403c416203501780b403a00f), (377,0x4140b403e01e00c805001c00d406002d00e806401c005), (378,0x1a3fcf40b6416208002800f007001d00c8038018004), (379,0xd1fe7a05b20f105881e00da06401a80b403a00e), (380,0xd1fe7a05b20f105881b40c804c01a80b403a00e), (381,0x2d0158071036019009804201c00d406002d00e806401c005), (382,0x66e0138086), (383,0x68ff3d02d907882c40c804c01a80b403a00e), (384,0x1a3fcf403c416204c01a80bc05a01d), (385,0xcc70074032009), (386,0x34299e707882c406a01d), (387,0x347f9e60a004a01e20b101a80bc03a004), (388,0x4d02640b401e00e006c035012008803a014), (389,0x34280f105880d403a00d), (390,0xa002c410004101c00d404001d), (391,0x6b774de2f306d02a00e205a01c00c005202400a0030010005), (392,0xd0a05001e20b102080d404801d), (393,0x68ff4280f1058828806a01d), (394,0x347fa1407882c406a01d), (395,0x1a1407882c406a01d), (396,0x67985e401d), (397,0x69073cc0a803880e006a0300148074028008), (398,0xdeb83c416204101a80a404801d), (399,0xdeb6b7417605a), (400,0x1b66d20e6e818601d), (401,0xdeb690737401d), (402,0x69c74dfa41), (403,0x33740f105880d405201d), (404,0xdebec2c1fc0fc07903c41d40b102080d405201d), (405,0xd37e7a41e20bb05880d405201d), (406,0x69bf3d20f105880d405201d), (407,0x33d20f105880d405201d), (408,0xf105880d405201d), (409,0x685b3762d9), (410,0x34dc0f1058810406a01d), (411,0x1bd7d0b67a415c0ac036014007e03c018008003a008), (412,0x6e540fc07c), (413,0x1bd7dca69c34de2f316c8b4c15c0ac036014007e03c018008003a008), (414,0x1bd7dca69c34df9ba16c8b4c15c0ac036014007e03c018008003a008), (415,0xd3869bc5b22d2), (416,0x66e81e20b102080fc06a01d), (417,0x1e20bb058810406a01d), (418,0xf1058810406a01d), (419,0x7882c406a01d), (420,0x331c12c09403c41580a803880e006002f01680a403a00f), (421,0xdebe6381e20ac05401c407003001780b405201d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 359 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2030fb87a63b51da0ec075e39c1c48e206ba3511a40cb465632917d8bdc5982b71530a74532284134898c4c424111f07f03f21f60f1870c3841bf0dd06d834817a0b585a023811908b84541b20d806b03541960a6052828813608d03d01d40d806803301940ae048 else (if page<2 then 0x4aca56123891548a244921e90e486a3cd1dc8ed47423991be8de46ea36d1b48d946c234119e8cd466232d1948a044fa268edc75a372173cb7e5bd2d916a0b4e59d2cc1658b285882c39608ab454928e1464a3051528113889b24d626992148e643d21e105c82a407 else 0x73ab8f9c70e307133835c18e096fe37ddbecdf36f637a5bd0de56f23779bbaddb6e13705b74da36cc365db2cd956ca3639b02d7e6bdb5ddae4d6f6b3b591ac2d4269f34eda56d18687b3d5804b3e594ac5d61ab0b5852c256109ac4d4a6a134e99a4cca6492ca95a)) else (if page<4 then 0x87bc3d61e70f087743b21d50e887243821bf0dd86e436e1b50d986c43521a70d2868c34219f0ce866c30e1830be85ec0ce05d02880cc022002fb77b23d89eb8f547a9bd39e90ef47793bc1dd8ee87653b21d8eec57623b05d80ea5751ba81cfae7b73cb9e1ceee76 else (if page<5 then 0x9a34ce66713349944c565f52f49794bae5bf2bf959caca53f29294049ce4e126d932498e4c525c91fc8f6457222910c88243f21e90748363e11ed8f5c7a63b71d88eb47363971ca8e4c70237b1bc8ddc6ca35d1ad896c49624511e88bc44a21910988243fa1f50f8 else 0x52e69714b7a5852b295149ea4e525292147fa3cd1d28e7472a38d1b68d1465a32518e8c545ca2dd15287943ba1cd0e286f434a1950c2851419a0b501e8053ef))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3390 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3390 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 23, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 151) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
  by_cases hh64 : i<64
  · have h := origin0Pg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · by_cases hh128 : i<128
    · have h := origin0Pg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
    · have h := origin0Pg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg151 : ∀ k : Fin 57, 3390 ≤ seedRef (151+k.val) ∧ seedRef (151+k.val) < 3790 ∧ seedMask (151+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (151+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 151 ≤ i) (hi : i < 208) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  have h := origin1Pg151 ⟨i-151,by omega⟩
  rw [show 151+(i-151)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg208 : ∀ k : Fin 19, 3790 ≤ seedRef (208+k.val) ∧ seedRef (208+k.val) < 4190 ∧ seedMask (208+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (208+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 208 ≤ i) (hi : i < 227) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg208 ⟨i-208,by omega⟩
  rw [show 208+(i-208)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg227 : ∀ k : Fin 58, 4190 ≤ seedRef (227+k.val) ∧ seedRef (227+k.val) < 4590 ∧ seedMask (227+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (227+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 227 ≤ i) (hi : i < 285) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  have h := origin3Pg227 ⟨i-227,by omega⟩
  rw [show 227+(i-227)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg285 : ∀ k : Fin 25, 4590 ≤ seedRef (285+k.val) ∧ seedRef (285+k.val) < 4839 ∧ seedMask (285+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (285+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 285 ≤ i) (hi : i < 310) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg285 ⟨i-285,by omega⟩
  rw [show 285+(i-285)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg310 : ∀ k : Fin 10, 4839 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 4976 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (310+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 320) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg320 : ∀ k : Fin 14, 5096 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5202 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (320+k.val)-5096) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 320 ≤ i) (hi : i < 334) : 5096 ≤ seedRef (i) ∧ seedRef (i) < 5202 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5096) := by
  have h := origin9Pg320 ⟨i-320,by omega⟩
  rw [show 320+(i-320)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5096 ≤ i) (hi : i < 5202) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5096) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5096+(i-5096)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5096) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg334 : ∀ k : Fin 25, 5202 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 5306 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (334+k.val)-5202) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 359) : 5202 ≤ seedRef (i) ∧ seedRef (i) < 5306 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5202) := by
  have h := origin10Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5202 ≤ i) (hi : i < 5306) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5202) := by
  simpa only [show 5202+(i-5202)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5202) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5306, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs285 : i < 285
  · by_cases hs208 : i < 208
    · by_cases hs151 : i < 151
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs227 : i < 227
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs320 : i < 320
    · by_cases hs310 : i < 310
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs334 : i < 334
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<63) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<63) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11]
  by_cases h : i<5306
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5306 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5306) hj
    change Sat f (wantedMask (i-5306))
    rw [q]
    exact outGood f good _ hj
