import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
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
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast




namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x31d4c784d55a0867fd35367e71fa15b936b15c05a016206324f031f9c71d5330bb930a0c343ccc6a93bc047d3bf4ea53a84e8139e49fc88c2208f523d2882cc7182920a68c620a703bd3d243b8221447007a45e718d010d18d45ee17ac006001c3d40f003bb0ee83a50e9039b0e68399 else (if page < 2 then 0xc92f224c7f71cb455d18b45e916f49cd2726121279c855d2c4389b3b5c8973d6cd5b2e5c85c053dd8ff054c95303dd5a013ee14fe3dc19fb3edd4fd3f6151b3dc9b163f5d51a6754fb453e59d4c92b230c88f1fcc729b1835b8d8735c0d714f89b374f753dcc88b1fbc725a7b67f8c71 else 0x93c32c0c9db25ac943229c808da87eab2a7ca53275c96724fc804cda3319f4226b236c26ac96b25aa0ba262c98a887a09a267a2e382b220e7d80650196df8dca4b273c7fc4ce14084e984df272c8971fe7b843680d703e7c9f01250499f857e01f2f012004a7cc1f1f7c75f187c5b256)) else (if page < 5 then (if page < 4 then 0x8ddd7735e417988c5d7729e397968c566fe5e326fd5e3e74e55ed5ce83cd5c99b895cb9be72c6cb072a9ca5b277c96f251c8ab203c746344490523448b52274a352924a3d2934a5b1c1c6c10e98bc25ee8c062ff93ea4f98bbf28c42ae5ae891a44588ae53c94f5069836902a90d902c else 0xcaaf298c9e725dc94f22cc8171d394a1bed6f91bdb6f49c18705a5409cbdc21951e72eca19aa26dc5b5a6d928bc6dba50f9c05b6aa17da769185a4d698e451a231a7491826ea69c245aa1732decb1f2c2cac72aaca5f278c973252c8e322bc8131d2606583a607d83160a98568de6372) else (if page < 6 then 0x1a0aceeb3aecea19f6bafaeb83feae7e6a8797a69879c26a3a0f1e729a9683e7a02841a57b2e9cb872cac97f207975dd077405cfe73e9d3e74e9d4b97e5d3b7509d3c750e5f297df2edcba32e0cb272c4c97b254c81b1d472d5cac7299ca096ee5b9cb771b2a636755cb9f2dfcb232c3 else 0x503aec1af26ec049392524ab2d164a9edc7b43ad0db7d2d11b6eedbab42ae05b44edbeb6f6d0b42bedc5af90ee53b98eea3c04ef3b062c15b03ac11b67ed9c36c2bc1b676bbdaef2d99b662d5b339ab4cb59ad5cad22b47b55ad55af6c77e1e0c7b21e249e2b3c05d91a0067faecc683))) else (if page < 10 then (if page < 8 then 0xb82ef80757ee0d7562f27756ef82b82af23bea6f7f6fe1bf470d5c3b70b9c34b741c2cb73add3bb82dcfb756ee3b74af5d6b95ad36b7aed3b69eda5bb3ed4965f99ba65fd98cb5aed70b5b987661e187abd2ef4a5ae56d052254ba522d49257e2eaf4e4940c5046bccaf2d40fbb16bca else (if page < 9 then 0xb49f073c0eed2ac23f03db497070c1bf039c2422b38b0220387821ca874ecdc89deffa85c216cc17b05d815e116bfd2ff0bfbf02caf59fc4af5302d7f0abd2af470207d5eb607d59f5cad79f5aad72b5bbfb2e1f7715de97741dca7725e897a3ee2d7a45e877a49e88b8c1e8ebf0dd10 else 0xbba6eeebbb704ac4aeef0bbbf04cc4d26d99a2e670b8d2e38c27ae3b981e60ab84ee0fc24e608c39a593b7f6dffc1dee01c33b0cdc1d652f9576de2c122dd9c32addac38edddc10ad9593064d5930a4ce9312db5b6d2416900a40cc01ad7cc2db0b58d6a3568dfe388b4ae383b493040)) else (if page < 12 then (if page < 11 then 0xbf26fcba916a41a902a3da8fefb9a986a66a66f0ffc406fb3c40f159c5b6953a54a950a53ef84a322f87a33af85a31ef86be22f8ca266f690006f6dbdc7132bdaaf6fbdba857bcea826a06a821a142853c29e851a14a8549e9ef2f9eaaf2cbccb09cc263137c26b1569c56eebbbc704e else 0xc62a984c5f3179a2d316fa1ef164c45a5e7c4125a194d64ebc3163988d822d1882f05b84cb038c07afe777b9d18be3dbfe6bf6f5c6739886bc6aed95316ebfb89cf2c36f4cebb426ce9afe037fcbcb305cc3aadfab6eadaab92ae5aba6aeabf52fd5bf63167ab22ac2aafaabcaaeb118) else (if page < 13 then 0x6180c7cdacc4b311cc3930acc1d300cbf92f98bdf2f04c5a2edcba42d78b562ca8ae6315cab028c06bf31404517a05e7779c5e567951b4d687957155595535549551554151e54094fa4209071405d0164048fda3f3cfbb3e34f8c3de4f7125d48ac22a085b211c61e180aae1c66aa55 else 0xacc2b2cabda861a17a85b897e25e9d826e79d2d63c858e1629d293f15011fb4500e6fb7d328679d5a6eb6825cc0681c8fa61388f853a88a153a1710233170e532676b735454773345374d7c5324d5d34c58f56374d2563e58b53614d08c152e44a672998bf42d40a0828045481490c51)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xbc52f16c1b3157bb57009c4b312aba2f06ac3070fec1a6dfabd9adf6bededf8bd96fa8bd92fa6bc3efaabd5acc6b386cd9baf6cd5bae6cd6bc4eeb3bc46f0dbae2b54bacab53bac2e04b3cad68b7d6cd2b1b6faeb34eb40b342ccdacfabc0aedabb4ae9aba4ae86b9dad36b4bacfeb35 else (if page < 16 then 0x61fc04c873402ca11d95609091df657abfb46556a91de879465b6834afe8ec2359c47fba5aaad5aae9c75b247931db51f1671599cafe5862b1f6bfd92ae4a13b6d063b278fb64824cad6e8ac7f486120ab2853095322669522a8100c71ddf880af58c312f59c5a307fc1fb15bc557153 else 0xa0a14bd5ba547032e476f6648f438775bcf7b9e85a77667266711960527a06f3b7cf0cac9ec8fb2ae7f751d946e1e3424ea00ea33b1f947a77a21e5a94ece30b4cefd099149a8201b70b85ae1e45891baadd57e07691dcd682ad4b1df0f74adf9de423665868340ea5aff11945905860)) else (if page < 19 then (if page < 18 then 0x5d06dc3520ee86a8f8ebc6c054de1e92c44b9dceefa78dbc2ba2ac40978071e813dacda7d2a386e9258b819a9c4a72277776f1b9570a586b61c961c4cc44ba9b41c537aa656dcd9b361cd4b34bcd0a38a601479db2f688433617dd13f2cbc76a945a8220fc976fe7e8ac2c78a65dc247 else 0x1e8ae70656eb1e3bde9ceae329c14594e5939611c0a836b441d959bfac6202e3b069ef4612491a06d1fc65bd1cca7ad8509295bd0473aa22a7d6b1c5b464bea0527f39019b0948191ee77314791de4f18a6f925dba3a7d45f1c738b1e2c853bc9b031736a6cac3ee929f9a5d8b0ccf12) else (if page < 20 then 0x3d3e6c49b2ce96a8e4887b6f020d48a46c7779a92eb1599381b14c831e8dfce1c7dc4aba5c6d01b567a10cde47b96b2b298145dc07b98e75afc8ec61d82889a0a520d328e80249eaa8d7d4cf036f16b84728ab1f66e130ca219bb7b172a0ba83dd944506b3c813a04c5272444483aac7 else 0x81f1ddc696088960e1da8a02cf24769e6f32220f258d24e87768e71b768207a8a42c9c3989da55c9eb91ac64e4c1dce6ef1ddcf1e1d19da13c748c8add225ca35ab1d094aaac6dbc25a47bd2811965364aad5dbb1eda30e0df5132a066e51b942abb5bf9a5649f62b86051de387e634e))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xa87c767a7cea2d47920356c01f2b46059851b88303818e1a5a7029d6acdc87f07d8217665ddd6b868f003bac701a8b2a4ebca6b3aa3ce9f9acd825c5192c47ad9ab21bc2ae99aa6118639ad12192b04f01b94f0f9c50257525d9d06b06a00821c87c07eae62beae4c952b1ce15f79dab else 0x291cbc0122514e2c602992a14c2f21c0c4130a0b452b891492ea4bab30a4ba704a4c3209255202ff8aa12a8c6ad2b7d1162e15adb1a4cb1a2dc0b741a90af38832f682c158031a7cbef74a8b901e7e9ab6034af104a15002298c6f0b794726920ecf767983609969d4af5e415a89176e) else (if page < 24 then 0x1a28bc42e8cb963c5d9f42d68b022c74a073030b112dfcb335fbca4a2e7c7f0310cf0a2ae8b211f04a2e2e78b882df0b803098a245384a4c28d4a3929588773034c3430f45f92e6cb82297ca602b3518f2de8279142c2221a75dc42c507f53084a1128587c91fd87c514aca382d30a4b else 0x22bcbd22f20b732a6cc0b2da8b6b2d4ca630e58ac93100a6f2b44a702fcccba3170c5d317848b4eccc162ba4a3f1ac4bbd29ac77628d8bf12b64a981abcae72a9a8f79fb0a9796c8bc730687c3464ccdb1ae46952e68a6e2ab0ad72fc06ae2a58a692b14ac62e0cc206f599ad2f5086d)) else (if page < 27 then (if page < 26 then 0x2f70a721230c1430912192de0b2f2db28802dbda659bc8c5f2accaa209f4b862fa8c1e2b8cad8ae623434df688f2d1cac222c4b2921d8c5b0eacae42b947d71ad46b32a70ad32c9ca7d2a00a9e2b80ab86eecaaa4c5ca9f4494ade2df93152ae53c52dde5aa2a40b512df4b842a74ad2 else 0x2abca04280cb75601e135674db343164aa42e1e9925c2db0c2b00b382ebc5dda4a0bb42b04bcc31242142f14c222ec0a0f2c00af05c307c82bbca482d0c27a2e06c8976b02812280b3e0eb0a092828a8a2fa07ef21c4a2f28a08693094f2b2f76b6e29dcb1b9b3ca941ad0ab72ab8aa7) else (if page < 28 then 0xd3759401f34caf294cb35285ca2b2ce5cd82da4ba01bbc7fe2b3eb6428b4a3130ee6d2047288180e4a25289cf16201028e6f7cb251780b361786af92cde7102b6825e2ef87e11ff0ab42c7cb8b0a14b8928dcb2d23b8adc2b54ad45280b650894a7e1f38b8f453ca6a1f7c26a2b20adb else 0x3518d1cb46fd1c7461d1d3435d3d3473d12f478d2174cfd223481d1d742bd17f416d08f4ebd21f47ed14f47dd15746dd043441d06b499d103460d333422d077479d2fb41bd17347cd153462d073482d1db445d1a746b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5809601100a101e800802140fa03600fa0204082037403300a404d00b801101980fa01a0079003c04c03e80fa010003a00ac0fa028c07c00c80fa03e8092029003103280fa03e40b203680e600480b1020007d010c0500344056001c0cb0260057000008b0218041015404200d4022 else (if page < 2 then 0x3e805103e808801cc01a022802c03e805e00f8067017c02f01fc0fa035c0d003e80c403e80e303e80fa02e806002e40fa03e80f002800b002f40f103e80fa000c054002c078033003700300ec03e80cf03e80fa03000eb013803b02ac0fa03bc0bf021007b02cc0fa008401c016409c else 0x3e80fa03b80fa03e804703e80fa03e80d4017409f01240fa03e80a502380fa03e80c703e808703e80fa03840fa03e80fa03e80fa03e80fa039400502e00c903e80ad03e80e801b00fa00d0061030c0fa03e80fa03e80fa026c05803200ae02a400603e80fa038800103e80fa01d80c1)) else (if page < 5 then (if page < 4 then 0x3e80fa03e803c014c0e003c80f503e801701dc0be03e801b03e80fa03e80fa01700fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e801e03e80bc01f80aa03e80fa013c0fa03e80fa004c0fa03e805202640fa03e80fa00fc02003e80fa03e80fa03e8038 else 0x1c006303e80fa03e80fa03e80fa03e80fa03e80fa03e804801a40fa03e806403e809a03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa01880fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80c2012c0ce036c01001180fa03e800403e807503e80fa025c09e01c80fa02240fa) else (if page < 6 then 0x3cc074024c0fa03e80fa01ac0fa03e802d03e80fa02a00fa03140f703e809d000801403780e403e80c603e80fa00d801f03e80fa03e80fa01140fa03e80fa02ec0fa009c0fa03e80fa02b00fa03e80fa03e80fa03e80fa03e80d603e80d503e00fa00380fa03e80d303b40fa03e80fa else 0x900fa007403d03e80fa019409503e808300240fa02d40fa039c0fa03e802a03e80b403e80fa03e80fa03e80a203e80fa02300fa00a00fa02d80b702500fa00600fa03e80fa03e80fa03e80fa029c08d03e80fa03e80fa03e80fa02bc0fa03e80fa03e80fa037c0fa03a403903a80fa))) else (if page < 10 then (if page < 8 then 0x3e80f603e80fa00980fa03e80fa03e80fa03e80fa03e80fa03d00fa03e809003e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e805a03e80fa03e80fa03e80fa01b80fa00340fa03e80fa01bc0fa03e80fa03e80fa023c0a600c005b03e80fa006407101b40fa else (if page < 9 then 0x3e800a03e80fa03340fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e802503e80fa03e80fa03e80fa03e80fa03e80fa03e80dc03e80fa00540fa03480fa008c0fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa01a809103e80fa03e80fa03e80fa03e80fa03e80fa01280fa03e80d9)) else (if page < 12 then (if page < 11 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa) else (if page < 13 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else (if page < 16 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa)) else (if page < 19 then (if page < 18 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa) else (if page < 20 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa) else (if page < 24 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa)) else (if page < 27 then (if page < 26 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa) else (if page < 28 then 0x3e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa else 0xfa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa03e80fa)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9a02d007803801a80c80480149a02d00e803c01a80c8048014b503a80d404b6a07501e80d6d40ea03901ada80e406a025b501e80e406b2f08ccb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f01f80bc01fbc07e02f013ca423329088f903480e40532803400e006002901300900112805401a007003001480980492805401a007003001480900115202901380264e109fc06e02f013c9814c06601700a004e0220035380dc05e027a701b80a404f9c06e029013d380bc052027dc05e029013d08184082021a1030808402384082021008d08184042019c20410108067080840320118c84463005801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e003201600a002264072019004cc80e4042019990108064013840a2021008c40120050018008002200e006440120050018008002200c00448808402200fde04f017803e1c08e02700b803c00f005001a3c09e02f007c780bc02200f9e02f008803e1008802400a002000900300121008802400a0030009003001224092029004c4812403200989014806401324052019004c480a402200992029008802624032011004c900c804401348064022009,0xf540ef00e8c0e5d0e2e0dff0dd00da10d8b0d270cc30c5f0bfb0b970b690b3b0b250b0f0ae10a7d0a1909b509860970094308df08b008810853082407f707c80799076b073c070e06e006ca06660602059e053a050b04dc04ad047f041b03b70388035a02f602c70298026a020601a201730144011500e700b8008a005b002d0000) else (if page < 2 then (0x282135a084a682119a084468008002080f80780380180082800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008304082039010c081040720218102080e40638204101f80867e127c105f810407f3e05f01f808003f01d00b803d7e07f01f80dff80fc06e02ffe04101f80befc08203f01bff02080fc06f0407e037017c081e4082039f20390148067c8104072019b902080e4053e4082039014c101c80a40337207901c80d7c80e406a019f203901a80a7901a80a4033e408203901ac101c80d403304072035014f901c80dc033e4072037014f20370148067c81040720378203901b8066080e406e029f203901b80d7901b80d4033c80dc06a0298203901b80d66e1359b84be6e1299b84666e111f207701c80de6c0b601f00e006e032013005a6c0b603b00f8070037019005a6c0b603b00e006e032013005a6c0b603b00f806e032013005adc0ee037013db81dc07e037b701f80dc04fdc07e037013cd42533508ccd4223ea0b503a80d7c81d40720359a01d007803801a80c8048014,0xc6e0c580c420c2c0c160bb20b4e0aea0a860a570a2809f909ca09b40985092108f208c4089608670839080b07dc07ae07800751072306f506c60698066a063d060f05e105b305850557052a04fc04ce04a004720445041803ea03d403be03a80392037c034e02ea0286022201be018f01600131010300ed00d700c1009200640000) else (0x1e40c205902bd5c2ab570a0d5c26f5709ad5c2535708cd581ac07602f01600ae05200b7702f815c08f550a6d54293550a0d5426f5509ad542335406a01d00b805802a81480295406a01d00b00550290110029d40ba055022e881840a2011d103881840a3c40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026e10288134093840a204f008f1030814409f840a204f024e1028813c09b4e06701b80bc050027812808d7c09e047007df027812c01f7c09e04b023d342934d0a0d342334c06601b00a004d02501100194c06601b00b805002681280194c06601b00b80500268110019ac09e04d025d2428349094d242334806401a00b005002481180894806401a00b005002481180114806401a00b00500248110011a40a2049004d1c28b4606301980ac048023810800d4606301980ac04e023810800d9c0ae049023e3813c092047ba0550268116880c403201500900450210012880c4032015009804502100132815409a045c502a812408b940aa049022e28134092045aa04d024811682137,0xc990c6b0c550c3f0c290c130bfd0be70b830b550b3f0b290b130afd0ae70ad10a6d0a0909db09ac097d094f092108f308c508970869083b080d07df07b10783075506f106c3069506670651063b062505c1055d04f904cb04b5049f0489042503c1035d032f031902b50251022301f401c6016200fe00d000a10073004400160000))) else (if page < 5 then (if page < 4 then (0x3c40e206f028ff037813c05ffc0de06b017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fef03881bc0cfc40de067017ff03881bc0cfc40de06b017ff03881bc0d7e40d2049014f903881a4053e40e2069024f90348194053e40e2069032f9034819c053e40e2069033d842af610aad8429b610a4d842836109bd8426b61094d8423361088d801c008003081780b80580285801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500106102c8144043840ba059010e102f8144043840be059010e102f81740435f087d7c2135e06f01f80be05a02b013803dfc0be057027ef81fc0c205fdf030817c09ffc0c205f027ef81840be057fe06102f815f0817c0ae04fae851eb80dc03e01740b40540260073740fa06102efd030817409bba06102e8157081740aa04d8103c81840b3b20790308167c81840b2019f206102c8126c8154092019f206102c8156c815c092019,0xbce0b9f0b710b430b140ae50ab70a880a5a0a2c09fd09cf09a109730945091708e908bb088d085f0831080307ed07d707c107ab0795077f07690753073d072706c3065f05fb05970533050504d704a9047b044d0437042103bd038f03600331030302d402a60278026201fe01cf01a101720144011500e600b8008a005c002e0000) else (0xbc8536f2149bc8506f2137bc84d6f2129bc8466f2111bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103c8164073e40ea05901cf903a81a40b30207903a81a7c81dc0ea039f207703a8167c81dc0ea069bb8516ec0f603f01dc0e406602b00dbdc0f207701bf903b815c06fe40ee06701bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819fc81dc0e6037fe07903b81cfd40f207501afa81e40ea055f207502a80d7c81d40ca035f20750328157d40fa07903afd03c81d406bf40f207502afd03c81d40cbe40ea07301af903a81cc0abf40f2075039dc42c3710abdc42ab710a7dc429b710a4dc42837109bdc426b71097dc42537108cdc42237004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206c0340140061e207102880c7c4102071028f881c40d2051,0xbcc0bb60ba00b8a0b740b5e0b480b320b1c0ab80a5409f0098c092808f908cb089d086e0840081207e407ce076a073b070d06df06b006820654062605f805ca059b056c053e051004e204b304850457042903fb03cd039f03890373035d03470331031b030502ef02d902c302ad02970281021d01b9015500f1008d005e002f0000)) else (if page < 6 then (0x2bc12208f007e782bc12208fcf04f824411f5e09f048823e4411e087007d7824411e0879f048823c10f520910448026a4122089043c04102079030c081e40c20418103c81c40c30207d0388106040fa079030c081f40f20718103f81c40830207f03c8186040fe079038c081fc0fa0418103f81f40e30207f03e81e6fe171bf8586fe157bf84defe119bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03eff03f817c07ffc0de05f01fff81fc0ee03fff03f81dc0bffc0ee05f01fff03b81bc07ffc0f605f01fff03d81bc07ffc0f606f02fff03d81dc0bf7d0bcdf42e37d0b0df42af7d0aadf426f7d09adf42337d088df01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7e81f40ea05dfa07b03a8176f615fbd8427f41f607d03dfd81fc0f606bbc85c6f2161bc855ef2155,0xba20b730b440b150ae60ab70a880a590a2a09fb09cb099c096d093e090f08e008b108820853082407f507c607b0079a0784076e075806f40690062c05c805640535050704d804a9047b044d041f03f103c30395037f03690353033d0327031102fb02e502cf026b020701a3013f011000e200cc00b6008700580042002c00160000) else (0x5782a414e027e705782a414f5e0a9053821edc15e0a9053f0028413c09c04c0240041c00c00508278138090010708304142021e10608284123820a104c8087841820a104cf08284132091c10508264123c20c105082770414209d048f0828413a099c105082741334209d04c8247841820a104fe0828413e091e1050827c133820a104f82668413e099048ee02f014009d04a0230039820b90508267601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c0280132094044006364172099044ec8284132089a104c82541134209904b8227641ae09904bdc82dc132097d604f026012e092043005b5c16e097043eb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c132097b905a826412ba80b404e025412408400a6a82d412a085d505a827412baa0b504c825754132095042da826412a085d504e826412b6a09d04c8257401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488230110010a10488224023a20cf048823f3815c09e048023c11400ecf047821c01f5e08f043803f3c13e08f043e7824411e00f,0xe570e280df90dca0d9b0d450cef0cc00c910c620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09a9097a092408ce0878082207cc07760747071806e906ba068b065c060605d705a80579054a051b04ec04bd04670438040903da03ab037c034d031e02c80272021c01c601700141011200bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0xff05f82dc13ffe0bf05d82dffc1820bf01fff830417e09fc105f82bc07ffe0c105f82bf0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760b7f806002e416c0b405400e3e01720b605a02a0130038f905c82a4073f20c105c80e70417209901ce082e4152039c105c82a4133720b504c80e6e416a0a904ce082e416a099c105c82d4153720b70548267041720b704ce082e416e0a9b905b82d4133820b905b82d7d817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705f82dc14f7e0b7053825edc1660a704bdf82dc1660a7f405e02e016a0b20520252f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d3d416a0a504afa82e416a095f505a82cc12b740b605a02cc1440920197902e81680b30510248065e40ba05b02cc1440920197982dc16a0b3bb05b82d41677c0b005782a814c08e0177702f81600af055023805d700b005482981480880147402e01600a90530290051d00b005482981480880147402e01600a90520220051d20b905480a7a41520a7052f302d815c0a7051021804d6e0a7043809edc15e0a7013db82bc14e087e7054829c10f6e0a9053809f9c16e0a9053db82a414e087,0xecc0e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c980c420bec0bbd0b8e0b5f0b300b010ad20aa30a740a450a1609e709b80989095a090408ae0858082907fa07cb079c074606f0069a064405ee05bf05900561050b04b5045f0430040103ab035502ff02a9025301fd01ce019f0149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x3c41a20cd048f883841a20cdf10688334193e20d10678247c41c20d1067f8834419e0c9d10678334123e20d10678337841a20cf066e8833c19a0c9f1077834419fbc0d0067832818c08e0277703781a00cf065023809dd80dc06803341940c40267603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099ba0cd0628237741a20cd026ee834419a0c5eb067832c0979e0cd065812fac19e0cd065ed833c19a0cbd8068032418c0c40440123a41b20c9024f483641920c5e9068832418bb20d106483177c1ae0cf063f3835c18e087d7067831c08fae0cf063821f9c1ae0cf063eb832418e047d7064831c10f9e0c9063821f5c19e0c9063ea831410a045e506a831410b9a0c504281175419a0c5022ea833418a085d5064831408baa0c90628217341920c5042ea83341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820a1020c041820b9020c041820b9050c041820bd020e082f414204180830417e041c105f82840830106082fc143820bf05c8106020ff06082fff81800bf05d02b813c03e,0xdee0dbf0d900d610d320d030cd40ca50c760c470c180be90b930b3d0ae70a910a3b09e509b609870958092908fa08cb089c0846081707e807b9078a075b072c06fd06ce069f06700641061205e305b405850556052704f804c9049a046b043c03e5038f033802e1028a0233020301d301a301730144011400e500b5008600560000) else (0x3a41ca0c9054fc83a41ca0a9f10748394153e20e90728327e41e20e9072fc83a41ce0a9f1074839c153e20e90738327e41e20e9073fa03b01d00e506202900c90007083781b80d80680182000e106f03601a00a00307083641a20a1e106e8364143c20dd06c8347841be0dd050ff837c19e05fff06f835c0bffe0df06b827f7c1ae0cf04fff837c1ae0cfdf06d835c0bffe0df06d835f801ba0da06a033013805cfd06e833413bfa0dd06a8277f41ba0d5066fe83841ba09dfd07083741abfa0dd06d8357741b60d5066fc03801b20d606a03200b1f20e106c8167e41c20d904cfc83841b20c9d906a8324133f20e106c8357641ae0c904cfc83841b20d7d906b8354133b20d706a8327d81bc0d806b834818c096de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f606f035c1a40c604b015bdc1ae0d304bef835c1a6097f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a0153d41b20d5062ee83541a6095f306b83541a7b60d706a834fc01c00d10670330190050f006883381980c80480143c41a2091028f883841a2051f10708344123e20d10648147c41a20c9048f883841a20c9,0xe320e030dd40da50d760d470d180ce90cba0c8b0c350bde0b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b10982092c08fd08ce089f08700841081207e3078d075e072f070006d106a206730644061505e60590053a04e4048e043803e203b30384032e02d802820253022401f501c60170011a00eb00bc008d005e002f0000))) else (if page < 12 then (if page < 11 then (0x1fe0fb07782fffc1f60f705fc001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0f506e82f6020fd06e81f6020fd07a81f7f41f60db03dfe83ec1d60dbfd07d83cc1b7fe0fd07d82effc1fa0fb06dff83f41f60ebff07e83ec1e70007c83d81e80e805c01e2000f907b03d01b00b803c4001f20f607403601700788003e41e80e806c02e00f1ee0e706b82dffc1ee0b703bff83dc1ae0b7ff07b839c0efee0f306b82dfe41ee0b703bfc83dc1ae0b7f907b839c16ffe0f907b82dfd41aa0b503afa83941aa0b5fd07a835416bfa0f507282d7f41f20f505afe83e41ea0e5f5079835416bfa0f507982d7e41ea0f305afd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2020f106881c6020f107481c6020f10748347c41da0e9038f883bc1d2071f107783b40e3fe0ef05781bffc1de0e7057f883bc19e06ff1077833c15ffe0f107782bffc1e20ef067f883bc1ce0cfff07883bc1cfe20ef075833ffc1e20ef075fc03c01d20e607203200d1e20e906482a7e41e20e9054fc83c41d20c9,0xe190dea0dbb0d640d0d0cb60c600c090bda0baa0b7a0b4b0b1c0aed0abe0a8f0a600a3109da0983092c08d508a608770848081907ea07bb078c075d072e06ff06d006a106720643061405e505b60587053104da0483042d03d603a603760346031702e802b9028a025b022c01fd01ce019f01700141011200e3008d005e002f0000) else (0x3f60fafd81ebf20f8fb83dbee076fa83d3ea074f883c3be0deef817bba0dcee8173b2058eb815baa0d4e9814ba2050e7813b9a04ce5832b9604ae483238e0c6e2831382040df80fb720b8dc80e36e036da82d36a034d980cb5e0aed482a352028d3829b420a0cc80632e016ca805322090c7823b12088c48022000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b834c1a00cc06583281900c70622020fe07e03e01e00e00404041fc0f807803801800808083f01f00f007003001010107083041030107883041030107883841030107c83841030107e83c41830107f83c41830107f83f41830107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1de0df,0xe160e000dea0dd40dbe0da80d920d7c0d660d500d3a0d240d0e0cf80ce20ccc0cb60ca00c8a0c740c5e0c480c320c1c0c060bf00bda0bc40bae0b980b820b6c0b560b400b2a0b140afe0ae80ad20abc0aa60a900a7a0a640a4e0856065e0466040f03b803610331030102d102a102710241021101e1018a013300dc0085002f0000)) else (if page < 13 then (0x9801e6005e046effe03f004ff00f8013f803c004fc00e0013e0030004f580ac013d402a004f3809c013cc026004f20090013c3009c3009e001000276c036009da00d00275c02e009d400a0027460138c02730018009c8004c021160139802ffc1fa0c103f81f4083fa0f706081f40ee041fd07883040fa071020fe837c18207d02f8107c41be0c1038817c083fe0c105b81fc082037fd06082d40fa04101aee832415205d02480a7f41820a903e8104053ee0c105481dc082029f506082a40ea041014f8830415207102080a7bc1820a90378104053820b7054810406e029c105a82a4082035014db82d415203701a80a7d41e209903a81c4033e20dd04c81c40ba019fd06082640fa04100cfd830413207b0208067c41820990388104033820b704c810406e019f105a82640e203500ce082d413204101a8067f415209903e80a4033f60a904c81ec052019c1054826408202900cda82a41320350148067c41920910388124023820a90488104052011b5054824406a029008f8826412207100c8047041320910208064023820a9047810405200fb504c823c06a019007c02080ff83fbfa07c,0xd340d220d100cf80cd60cb40c920c700c4e0c2c0c0a0be80bc60ba40b8f0b7b0b590b370b150af30ad10abc0aa90a870a650a500a3e09f509ac0963091a08d10888083f07f607ad0764071b06d20689064005f705ae0565051c04d3048a044103f803af0366031d02d4028b024201f901b00167011e00d5008c0043002c00160000) else (0x95044821634112085c205102481140860427b03b81cfd81d40e7dc0ea073fa06d026f10368137e81c40dbc40da065e206d035fb03580afd81ac097bc0d604bde06d035e7023809fb819c04fdc0ce047de067013f7034819fa819408be6073eb035f28197e80f406bf408203d8203d01af101880478810406304062011e2031014e2029008c101880a7880c405f880bc0230406202fc405e029ed036de80f768037680f7d006ed012ca00df404b88097680afd015d6025ab015eb01780ae9404ba80a404b6c027d804fe013e804e9804f3009dc0275009c680366804401b26013,0x70006de06bc067306520631061005ef05ce05ad058c056b054a0529050804e704c604a50484046304420421040c03f703e203c103a0037f035e033d031c02fb02db02ba02990279025802380223020e01fa01e601d301bf01ac019901860172015f014c01370116010100e100cd00ba00a800960082006f005d004b003600150000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0xeb06582afec1d60abef075832fec1de0ebe9073829fa41ca0c5f50748397b41d20e5f207503981c80c20517d836c197f60db069fd837c1b7be0db065fe82f413bfa0bd05ade82d413bfa0c105ee082f413b820bd05afe82f41777a0bb05ae082f4177760b3055fd82fc1777e0bb059f602f01600aa0520233b411b7a08ded052d28236f414b5608dbd055d58297ac1760abeb05782af9416a0a5b50528217941520a5a90528216d41520a5bf050827e8413e08fdd04e82577414209da104e82376817409e04e0248115b60bbcd04e82367411a085cd04882367412208d9104682169c12e087c7047821e9c11e087c7044821e9c11208797044821e3c112087c504a82169412a08595046821714112085,0x880085e083c081a07f807d607b4079207700727070506e306c1069f067d065b0639061705f505d305b1058f056d054b0529050704be04a90494047f046a04550440042b041603f403d203b0038e036c034a0328030602e402c202a0027e0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 16 then (0x1f60b60598288124032d5066829012808c0440214009d80dc067833418808c0266a01f40c205d01d007800c004f781fc0e3e80bc05c02d413208501a5c4150090034014005202601000440116007002000fa06102a8140092020f406a82f01700b504280d3241840a20490244114089f007002000fe07103601840b804f0180083b819e0c205f02d41600af052828812408a01768033c1840b005102801240910450220021da0a00488238110010f405c02d412808d01a4001e20ee07403400e1840a9051024812208a044ec035c17009904a022010e018d8067832418e0c205c02d816a0a204f026412408a00c005bc012008003881b00a0049014808002200cfd07c83d41d40e6061028a000ff07d03d819e0be03f5f02c015e0a6047023405d0007f83f41e80ec05e027813809204501f3b817c0af053023805da00a00488238110010b00578280132091046021c0216007001f40e206102f014009a020f407282f01700b505900d3d01700b50590250069840a204c824812208a044f902f01740b805b02d41480a204a0248068032ff07d83ac13c09c049022b241840a204c8248114089f606f03601ae0cf06102d41440a104c825412408a02b7b03781b00d7067825810e056d806b83081700b505102801320920450220031a809c04c025412408402a8067f41ba0da06a82e813c0920455e01f008003c81a00aa03801a8066c00e003f81e40c2058028013c0413405a01d00700350190052f00f804001e40ec07102c0124071fe0fd07d82781380920455801c008003081780aa0500105801c008003f81840b00500278083f41c20dd05d027812408a94030417209903400e00600290130092500a803400e006e03501800bc05300070836c1b00d00500183c41920b005482981480880144001e20e807083341600709402a00d003801480980110006082f816a0a90206e034019a0ca0620133cc1a60b3fb079834fd41e60b3f707a83cff41da0cdf10768337f41e20edfd07683afc41da0eb,0x16e5169c163915e31580155d15071489141813c2136c12e2124b11c11178112f10e5108f102c0f6e0ee40e8e0e370de10d560d0d0cc40c610bf00b9a0b510afb0a640a0e09b8090708a4080d07aa074706d60665060e059d054704e30472041c039e032d02d60273021c01c5017b0132011000ee00cc00aa00880066004400220000) else (0x10007883a01a00bd0387402e016e0af0548290051dc0be05802bc14c0a50177402e016a0b0054821c051f00d404001e40e806802c01540a404401c0053401600a0048823010e010f405e02e016a0a904a00d2c00e004001f40c20550280080033e20dc06a833419208c0265541f008003c81d00d005801c53019805c0280134094044e860f20397c83c41820bc05c0280081700a905302200f2071034fe83cc1780b705a82a4069fa0d505e02e016a08501a7402e01520a604400a3c41d00d806a83341920880246c035c1aa0c205c02881400990490228110018d806b830417009f04c8220031aa0c90558264110085ff070837c17409c049022ba81740ae0558288115fe0fd07883a01600af0387403081700af054828812408a04400a3a01700b0054829010e028d006782bc12208c04400438012008003f81840b005002780c005e0200088023f41e20e806803041600708003f41f40e106682f00f9fe0fb07982781380920457403081700b705802a41440920450220051c20c105f02f01700b00207603841b60d0067833411804c8003f41f40f406e01f37817c0a004f825811d2805401a006a0300148064011b00b5050026412c08800c5e418009004001400820380100044011820b50548298110028d8068032418c0c40548123781b00d706903180f207701bff83f41820be05a82a4141fe0fd06082f81780b805802838018008003081700b005002080f007003001050018008002080f8070020c6053025811c088043fc03c010007903b01d00e206c034014007003080030416a0b00500264081fa0f906082e01600a00204001820b8058028007a035f406082e016a0b20520253c419e0c205802881400920488228110010bc03e010007903a012407002900ceb832414c099047022010f0007f83041780b80578103b81bc0d0067832815c09e048022809c02f008df01f808003e81e80e805ce406a032018a0c20420154093700b5050026412c0880428063081520a204c8248114089f007002000fe07103601840b005002780c0041e80d506102f81780b805a82c015e0a204b825012408a01a00ba000fd07a03b01780b805b02d41480a204901f0068032,0x18f918af1859180317ad171616c0166a15f915a3153f14e814c3146d141713c1136b132212bf122811c5117c112610dd1087100a0fb40f5e0eba0e640e0d0db70d2d0cd70c740c2a0be10b7d0b270aa90a600a0a09a7095108ee0857080007b7072006c90673061c05c6053c04cb0475041e0387033002cd026a0214017d00b20000))) else (if page < 19 then (if page < 18 then (0xc105e02e01600a003f80fc05f0007f83041780b705802801336e0b005782a414809904400a3f41ea0ea07303541840a2ff07e83d01d80dc05e01f35c1920a004c825011008700c7c038010007903a01840b805802b814009e03801be9c05e029ed06802801220880087e83ec1e20e9064830814409e04e0248115e40f107503a41920c20516c02dc14009904a02200310007e83b01aa0c505e02540f97807c02000fe07903401840ae038fd07d83981c80db061028bf41f60e607203081660a204f027012408afe07d83801be0ce04f017a6411204800874035c1a00cf0648264110048f607982dc16a0a604c825806d0007e83bc1d80e607203701840bc05101f2000fd07d03b01aa0bc03e7c038010007903a01a00c205e02e01600a00388003f41e80ec07003501980bc04e01f00b9d00d5068032418c0880247f83f41e20d505e027813809204501f3fc1fa0f407882f013c09c04902280f9fc0ef072833815c06ec105e02dc16a0af0500102000f806082f01680b0054028013004001c6082e40f20399a83c80f407603a01cc0a4032bc83c80f407603a01cc0a4032b883a80f406e03601ac09402ab883900e806c0340194088024b881b00780300150090019d08e060e607201980c9980c6e0ba01d68a3308308085b6c1b405adb46b3d6468bc6c60fc1c5d3af8555de06d03601ae0d4063030812c09202b014bc01c007f03881b00c205c02c014009e030cf06482bc14009104400437016a0a004e8264119780b805a829012807d03c81d6a80d403e81d00b00550268124029f00f004001e40e807103601a00b005001c00c2980cc03e81b00aa0500268124019fa0d5050027412808cf907883041780a004c8103081700b705802a41480a204902281100840147403601ae0cf0668324188048bc03e010007d03c81a00b003500cc001fe0c105e02bc140040f9078838419a0a90386b832418e0c20510248114084f1064828012208c0440043d01780b5054826412803494044015009003401400700300148080022008,0x174016dd1679161615c0156a15071463144013f7136d131712c1125d11ec1196110c10b6108710240fc10f360edf0e480dbd0d670cea0c6d0c240bce0b430b140ab00a4c09e80984092d08e108af087d085808400828081007f807e0075606cc0676062d05ca055904c20451040803b2031b02b8024701f001a7014400ee00980000) else (0x1a00bd0500244110010fd07d83bc1cc0e406102ec145fa0f905a826410a034c405a8264122088042eb83541700b704c82501100188003fc1fa0f4078835413c09c04902280f9ae0cf0530258122088043c001fa0f9076035417e0bc04f027012408a03e70030010006102f01700a004101e00e0060020f406c03541840be05e02e016a0b00578288132092045022006802e00c7a03601aa0c205f02f01700b505802bc14409904a024811408801a00b8031c00cc06001e40c2055028013408804101c0082000fd076036c1aa0bc05a81f3b01780b505802a8122085d0058029c12208c044021c021fa0f305c02dc16a0a401a6a8324148099046022010bd00d706a834019208804381235c1920b804c825011008700c7f83f41ea0f1077830816a0a203e50018008003681040700300106f03601ae0d204b01fc0f207702b7f83c41d80e806802c00e16007002000c205e02c0134041e80d505e02dc16a09904680d3e01c008003c81d00d006102a814009a0380107f83f41e20ef07303901840b505101f2b8150041018fb03781ae0c904c821c0ad6107c02000f20740340160071f00e004001fc0f2068030815c09a0380104001fa0fa07983b016a07cff07e83c41d80e607203701840bc05101f31016a094048822010bfe0f105f02c015e0aa04700bb6c1b00d706a833c18c09602b7f83f41e20d006782c00e1fe0fd07883401600af0387e836c1b00d706a8310128054bc03e010007903401840ae03801bd801c008003c81840ae0500278082c00e004001e40c20550280134041fa0f106082e01600a00207883241840b805b82c01520a20490228110028cf06483081600a2050024812208a0440043601aa0c2051028013e099049024411e08a00c4001fe0fd07a035417409e04e024811407cba457d05102781380610208088043fe0fd07d83981c80c20514001e20ec0740324122070a003000c204101f00f00700308003c41d00d005802801220880380043ec1b40bf04f027012408afb06d030417e0af04e0248115ae0b8050026412808800c7c038010007f03c81d00c205c02c014009e03801bd3819c06e03581780a004f026803a000ff07e83d81bc0be050027012c092048822810e07ec40520250118088042ff83c81e20ef07203081450007f83c41d80e705802a40e1fc0fd07a03b01c00df06e033817809e03e017bfc1fa0fb07603a81780b0057029014408c0456b83241700b70500264110018,0x1bed1ba41b411af81aaf1a4c19c1196b18d3183c1757166515ce156a151414b1145b140513a2133f12cf126b11fb11a5114110de10470fca0f9b0f450ee10e570e000d760d2d0cca0c670c110bbb0b580ae70a760a0509af0918088e07f7076c06f906a3064c05e8056a051404b1045b03b703460294024b01f5019100fa00630000)) else (if page < 20 then (0x160091047023011006101080678181c80d406603274238181a80cc064f807003501900b8050026412808802c0062000fd07a03b01b60bc03e4001820bc05c02c013206101080475419a0c105e02741331004801400400110070022c00e003e81840bc0580280082701320800380120030010ff07883041780b805b82c0081fe0f907883a01b00b805b81e36817e0b304f027012408afc07c03901a80bc05c02d413208503a00d2700e004801c0060021f80b404001f40e806c02e00f00700350120053c419a0a00488220021d00e406a03401980c9061028812408f04502201080550268123a01b00cd06483081440a004902441140480085e81fe09e04e024811407e03d81c80d405a01d7903c41da0e6061028b601a00c205a828814009904902441140880420060021b00d006102e01600a205002641240910450060021e20ef03f81be500a803400f40700290047f03d81c00d806b835419c0c604f02580bc056f106a833419208c03e81840bbda0d50648264110085f1074035c19e0c904c8220091fe0fd06082bc140040a603300be05c028013c09a0470227c03541920c0050026412208804280e0031d00b805a82c01520a60446a830416e0a004c822010e018b0050025c12208c044021c021aa0bc05c02d414809903e81e40ebfe0f1074034019e0c10385f41c008003f81840b80500278082680b403e81e40700350148053fc1e20ec068033c1820b00384001fe0c105e02c014003f010c001fe0ee07503901bc0d706102f814407ed505202641180880428117601aa0b5054826412c08800c5e01f008003c81d00d005701c6b832416e0a6047022010f7c07a835416a08003e81e40d805c01e6a832416a0910440217541780b805a82c81480349a82a00d003801800a404c024b805a82c812807d03c81d6f00f804001f40f20680308154071b40c105f82dc13c09c049022a000fd076035419a0bc05a81f2000fd07603701aa0bc05a81f2000ff06d03041780b004e026412408a0207f03bc18008003f81d80bc04101c00bc041fa0ec05a82c015408c042f403541a00cd0648264110048d506803341920c604c8220091e20c905c02a414c0880147e83b01a00cd06202300c205d02ad801c008003081700b004f0104001fe0fa074839c1bc07e,0x1a0519a219631924189a184317d21789173216ce1678161515b2155c14d2148913f213a912de124711af116610b510110fe20f8b0ef40e910e480de50d9c0d2b0ca10c4b0be80b850b150abf0a4e09ea098709230898084207df077b072506a7065e060805a4054e04dd047a041603b20327029d024701e40181012b00bb00570000) else (0x1d00d806b83541a00c906102881320920450123f41e20c105f02800817c04001f40f4079036017006bfa0f106082e013206101080478185c01e008003f81e40e407102800c3fc1fa0c105b82801320408003c41dc0ec06482c00e1ae0d505c02dc14009904a0063fc1e20c105b8280132040e0607d03901b40cdfa0f106082e01600990308084023ae0d505c02d414009904b00638185c01e008003f81e40e407103501900a1e80dc06c03541840b8051028013209404902280a8018ff06082d41600a004c81038181e40e407103501a7041780b705802bc14009902074035c1a00cd0648308144099049022809101078837819e0c604701c409dfa0dd06682e813c0920457e83e01c00c805e02e016a0a004c822010a05801a0063f41f20c10580280132040bf03f810007f03b018409e037017e783341600a0048822010faa0cd0520264118088042f0028412202100c6783081600a2050024812208f0450220021c0c0fa07903a81a80cda00c205782881400920488228110010d706483081700b705102801320920450062000fd07a037014009104702200f8010c105f02d41600a004c81035c1920c205c02d41440a004c82481140189702b80e204f01f00c005e02a008e802bc140091046022010fc0c0e406d0330136000fd07c83d01b80d806102f01700a905101f00f1aa0c40548264122088042f8030012008003881a00a004101c00c00400110047f83d81e20e106782f80fd0007f83b81bc0be03c81dc06fc009003e81e40c205802801340600200088022c00e003e81e40c20580280134041800a104881040435e06f01f80be056027012c01f2805401a007a03801800a404d0007f83d81dc0db05f01fa000f906082dc1600af0500103c419e0af0500244118010e0607203881bc0c804fc8054026012008900450010004101e00dc06a0300178082000f1076039c1a00b00387c83c81d40e906102a4145e40f107503a41840a90517f83f41ec0ee06f02f80fd4006001e40c204101e00dc06002fbc03e010007903b01a00b00358003041780b80580264080021ee06f033c19a0c6047013ae00f003e81c40d006102800c3fc1fa0c105e02e015e040dc06783341880ab0265c01e008003881b80d0050,0x198518ee18a5184117de175e170816b1164e15f815b9154914e6145913a81352130612a3121911b5115f10ae10580fe70f910f3b0eff0e750e290dac0d220ca40c4e0bc40b530afd0abe0a1909c3091f08c9086507ce075d072106bd06590602059e054804fc04b3044203eb0395033f02e90278021401b0015a00f600a000570000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x7e83e41d80e106e02d40f9a00cf05802441180880438042000fd07c83981c80dc06d83081780a203e4001fa0f406a833417807cb003c01c00d506683201880a504802000c20580280130041e20e806c035419a0c90438122f00f804001e40d005702480e006fd80dc06a833c19a08c0260116800c003e81840820380180083d01780b705a8290128034e805782a4140091044021c0500109402a00d003701800a4048008d806a833c19a0c90630220091d60cf06683241180850264001fe0fd066830417e0bc04f027012408a03e4001fa0fa07603341780ba04f024811407cd906203081520a2050826412408c0450216c00e004001e40c20570278080023900c105481a00c2058024811008202900880300111007083041420500088038011e80c105a82a41280348003fc1820b705a82800810007f830416e0b50580283541700a004c8258110018d8060826412c0940440062700f20700308164070010fd07d03d01aa0cd05e01f3fc1fa0fa07a03b018207cff07d03b01d60ca057e683241840b5051026412408a042c001fa0f907b035417009903c4001fe0fd07c83981b80c205e02880f9880c2054828813209404902301140858802400c204d0180080022008b805782a414808804380a3fc1f60f507303901840a204f027012408ad506683081520a204c82481140880436a83341520940440217fc1f40ec075836c19e0aafd07903b41cc0c20514001fe0fa07b037815e07ea003000fa07902080e0060020d806102f01700b705a82a414e0a204c824811403400c50018008002080d40600290107b03781ae0d506483141840a204c8248114056a603c019807d030814009a0440067403081700a905102801240910450220050010d5064830416a0a004c8220031f00f007483981900c503444012004d02480c00400110045b82d41600a905302200517807c02000fe07903a012407003701afb02f81700b7054826410e036fd07d03d01b80a503e74035c1aa0cf0668324188048b0038010006102e0160092020008c4012006102481040600110060023d41d40e606a830816a0a2fa07703b01d60cf06682efd81bc0d706a831812c056f106483081700a9052028812408a0145f81fc08003f81d80e206102780fbe01e008003c81d80e206c03401600a00380184001fe0c105e02bc132040,0x1a931a3d19da194f18f8183917d617651702169e164815d81574151114bb14231398130e129d11f91195114c10f5109e10480ff20f9c0f460ef00ea70e370dd30d550cd80c740c1e0b940b170ace0a780a2f09d8097408c3085f07c8075706c0065d060705a3054d04cf046c042303c0034f02de0288023201dc015f00ee00570000) else (0x4001d00e106a82d407202800c804fa01aa0d006682640900138802400c204902080a402200ca0030010007902080d4060020a083a01b00d506802641200790308134082029009c44130058010006402c0140046a02600e806102e00a404001380037019a0b503e01d4027f00c004802000f207403401600a004902080a40400118003d01b80cd05a81f002700074038419a0b0038004ee00f003e81a00c2050018004fa01600a60520220050013f806002000f206802c01540820350180083f01a80790388184082013ed06a03340f2061020804e000ec0740340160070009fe03500f206c0308104027d80dc0680334192085026001a000f9076037017807c03a804f0015009004001e40d005002080c00520200088022f00f804001e40e805802480dc05300076037017807903a81540271804c01e40b0041010004f801a8080030816009a049010004f801a80d0058028012208804001fc0c2058024804c0216e0b5058022010e028009d0010004101f00e00600250105e01fe0f807b82dc10006803080e0027ec0be05b82d414c09601b4d41f00d006483001680a004401c40d004f02080e0060027012004c02170068832412207902080a402718060828412207902080e00273405c02d01600a90530220082038009c6019a0c906082c011007902080e00260109b02d808203801780a40276007002000c205702a814009e04dfd07a03a01ca0d506482d6e20a8048823c10e06802080e006e029009dc01e008003881a00c204d0185001a00c004402000fe04101e00e00600130086482c012208c044021c0e2061028804efc16e04101fdb02d0082039009e683241600a004882200210007e83ec1f20ec07303901780bb04381f2e00f003f81c40d806102780c26c0b601f00e005e029009c68214098006a003000c204101f00d40532805401a009204101a80a4023f00f005a02000f207403881a00b005001c00d406002400a78030015008003881a00a004101c00c00520200047c83c416a0b0054821c0517c07e01f40e206102a80d7541920b705a826411008700c6082dc16a0b004f826408170074832415208003881b00a00308802400e204d0100044011fa0fa07a03b019a0bc05d027812408a03e7903c41de0e4067821fd01b60d806b835419a09402a4001fa0fa07c83b016a07cb803c0100071036014009e02f,0x1adf1a6e1a1819b4195018ab184717e4178d16dc1685162e15ca157414ea1494143e13e71391132e12ca122611b5115110fa108a0fd90f830f1f0ea10e4b0d650d010c9d0c1f0b940b3d0acc0a7609eb098708ef08720843080707b1072606c2066b063c05e5058104c3041f03c90372030f02b9024801f10167011e00bb00640000)) else (if page < 24 then (0xd806a82e01600a004c80a00300130085501a80610268124027fa0e105c02c0140040009fe035010007403601840b003c009ff83f41f60d806a83081440a004e026412409104782280317807c01f40f20680308160070035be03f00f206102680d40272804c82240d004901c00d4052013b803c00fa0680308124052013ab03580fe07903081600a4016009d501a807d03c81840b0013e1050026411004101c80a4027f00d404001f40d006102c00e00279c0ae04b823c114086017804ee00f003c81c40d8061024810406118030812408203801480640270007882d4140099020004e800c003e81840700300098047e41c20cd05a81f0027b00d705a828013e0990440063e010007903a01a00b003c01c00d4048013ff07e82c015e07903480a40271803c81840700290100064026011d805c02dc16a0a004c82200300138002d41600a004c81000273605b02a414e07601c004f5016807902e0160070013bc03e01bc0c904c821c10007f03401840b0038009d701fc0e206f009ec03081700a2050026412408a04401580a8018009dc01e007903881b00c205001800a7e41d80e106082fc17807c01c80a4032013a804801a00b005001c00c005202000c804ee00f004801e40c202901000640270007c02e01600a004c82000f206802c0100032013f004802000e2050027813405e020008d581920c704381840b0013f706b81e40ee013ff078835417809e04e024811407c009e7023c05e013007f403541600a004081e40c2040009fc02d010007903a01a00b0038009fc02d010007d03c81a00b0019009fc02fc16c08003f81e40d005800c804fa017e0bc05c02dc160034014004e800c003e818408203e0180082680b403c8154070013b804401e009003c81840520200098022980cc03601ac0b8050027813401936094040016a0a003c810007002900980400110005001e40d20290098042000f906082d41600a00207082840f2039014804e000e907082840720310098047a40d2013bc03e01e80d506482e016a09904402000f206803080e0068018009de01f00d506482e016a099044021c1000790340184070018009ca015006801a80c0032013008f48324062013008c600c204901c0080032013008cd0168038009803620090030813405202000c804e680b401c00c40270007403841aa07801c80a4032013,0x1ac41a4719fd19a719371879180817b1174016dc166b161415b1154114de146d140913b2134e130512a2121811b5114410d4107d10260fd00f2b0eef0e4b0dda0d500cc60c550bb00b330adc0aa00a2309e7097709070897081a07aa074606fc067e060d0575051e04c7047e041a03f8031f025301ef01b3014f011200ae00710000) else (0xa403200d006102c0124088029008da82c013208803c81a4092013aa03f41ea0c505a81600920139a02dc1680b004c822010e04101c004ff81d80e8067833418009103c81c00c204801c00800275406482d413209104402140b8058009cd013209104402140f206102c81040700139a032413209104402140f206102e8104070013aa03b01b8099048822010a07c02c0124068013c003c8184032013b003f41e80d806a825010a080030816009a02000c804c022009b804d01700b4053022010006102080e0060028009ff83d01e20e907302f015207c009de02c015407e83e01700b504c822010a08003c81840b003801a00a00400139b02e014e0a4044021c082038014004ef01600aa04d81f00b805a825011007d03c81c40c205802080e0050020009e601c40c2051009fe83e01ba0d404001e40e806803081600aa05201c0053c2013f4804eaa004e400f206102800e0060029010006402600ca8053828810e029013fe83d01d80bc03f01f00c205d009c001fe0fd07402d816007002080f807003001500a4027fe0fd06482a413007003080e0040019009f883081600a2050024812208a0440138026010a905002200e2061028812002740060026411006102080e006a0300140080027e20c906102bc1440a0049024411408800846016a09804401840900380148080032013af05002200e2061028804f2416a07f02080fc050013bc05802000fd07c03c41920b505802000f807903881a00c205801f80e0040013c906102c01440a00490244114088027004c021f20c905a82c0050013b003241600a004001fc0c205802780800270007c83a81b00c906102dc16a0a203c7f83f41e20c905802bc0e1780b003e01e20ec06482c015e08003f81c00c205c02c00fc070020009fe83740c205df105802801220880308144092013ce03f81840be013a803c81a00c203d01c0080032013008f8038010007103401840b005502680c00416106a01d00b805802a81480299a0c905482801100130087403081700a9051028012408a04400a0026010ff05f810407e013bc05802a80f805a82a413208504001e40e206102c00e0068028010004ec0154054825011008503e81e40e206102c00800276a0a904401fc08203f014004f241520a004401c40c2051009e482a4140088026004c021f00f006a02f016a07c03c81b00c2058024810407e038010004f0016c08002080f8070026010004ea414e037013804eb814e037013804fe016c0a905382000ec06802c00e0027c2061009cdc1f008003c81d80d005801c7e835416a0a904c80d3b01b80cd062023009c04c009dc415c090037014009e0300178098040011,0x1e4c1ddb1d781d141c961be51b671adc1a4419ac197018a417ff178f169c161e152b14ef143e1428141213fa1370132712b71205117b10e410810fe90f5f0ed40e7e0e280d280c910c480bbd0b3f0ae90a0309d40964092808ab082107bd076706d0069405ae050904a6044303ed032202b20276023a01bd019b013700ee008b0000))) else (if page < 27 then (if page < 26 then (0x1920c205a82881320920450214098013c005b020008203801800bc052020009de418c0b704c8240110087034014007003001480900400130066a01e40c2059009e482dc13208703f81c40de013ab838010007f03081600ae0500107c02d010006802c0154070013c005b02a010006802080e005e013c005082440f206102080e0027fe0fd076037017807c03c81d66c0b603f81e4082038009f0303c81d40d406601af0303901c40da066ddc013b605401a008203801b80c005e029012004fe41d20e1066028013208903601a0082020009f083201700b7058028013209003c01b4068030010004c0113405a01b4070013b803c010007f034018409e013b8034419a09104001fc0d0061009db82d415e088014004ed411007f02080fc050013cf06482dc15e099044021eae0e004001840bc05c02c0143c015c08003881b80a003e01e80bc04dfa0f503c81d6e00f006c02d410207f03c01c40d8050018004eb806e029013804fc019008003881b00b00500248118052011c105f81f805c013f004801c40d0050027813405e020008ed03381980cb009f402e016a0b00248064026009e805a82c0132028009f402dc160099014004e000ff05b82640c20210098047401600a004882200e206f0098042e00cd050026412208804382000e2068028004c02141078030016a0a904882100f20710308124070020009cd816a099048821c082038014004e6c0ee06482d814c099047022010e07902080e005c013b883241800a8048022010e07903401840a003801b80a4040013c906002d816a0a904c824011008704001e40e206c02800e0052020009e002dc16a0a1044021c0f207103080e0040013f105b82d4110087014004e500c605b829c13208804381a0070030012004ef00f805f02e016e0a604b02000f206803081600ae038c9063821c10007903081600a0020009ca018c0b7051026411c08804381a007003001480930014209103c8184070020009f8038010007903881b00c205c02c01400600290105b82d412208804380a0027fe0fd07882f016a09e04e02000f807903401840b0038009ca015007703400fc07003701800a40494006002f014209103e01e40e206c030816409003f01c00d0048013f807802000f207103601a00b005001f80e006e030013ff83c41780b504f027013209104402000f807903081240700138003f41f40f403e01840bb700a0030013c09c04882200f20610280124070030010004ef00fd07c02f81780af04c82000fe07903401840b003801b00d0027fe0f107602f016a09e04e02000f807903401840b0038009de01fe0ec06e02d413c09c04001f00f206802c00e002741078830013c09c048822010e0790308124070020009cd81700b0054829011008702080e0050013,0x1f891f0c1e8f1dc31d871d241cb31c501be01b7d1b1a1ac31a771a381a20199618ff1841180417a0172f16e61690163a15d61559152a1492145613cc1390131312d71274122b11e2117e110e10690fb70f460e940dc80ce30c4c0bf60b5e0aac0a2f098a09270883082d076f06f106180567049c0445038602ad01ef013d008b0000) else (0x5081040420139b02d815c0a9053810407003701900580273605b02a414e03e01c00dc064016009cd01520a502080e0027c0c2e008003901c40d8068032014009e030e06072033019009e04d025f030bc03e010007903881b40d006601c00dc06b0007f83d81dc0de057810407e037b1009ea02000fa0740308140092020009d0416806d01c004ffc1f60ba04f027012408a03ddc01e008003881b00d606801800be6e0f804001fc0f206802c00e006fe00b405402000d005001c00c0052026009dc02680f005a02000e206802800e0060013e805b82641020780388104027fe0ee05f029805c013008803ffc1f20e806c03041700b703c7883a01c20d805b82d4102078020804e6c0b603b00a404c013aa03500e805c024804e000ff07d03e41ea0ee07483981c20b705a827813807e009dc415c090037014007c030017804401c008ab03580c20580278124027f20e105a81c40da013d805c02dc16a08103c01c4082013fd078032416e0a004c82200f206803081600a004001780600272907802d00f206102800c0052013b605a02a00f206802c80c005e029009dc01e007f03c81c40d806801800bea012007903881a00c205801800a4032013008f802d8150079030815c0a003001780a40275009003c81a00c205802800c0052019009f803500fa07903401840b0050018004e520f004801e40c2029010004c011f80f806a02000d006102c00e0027b40c105f82dc1380920457f83841820b704c8103c016c0a804001e40a003001780a4026008f006002a010007103401840a004902080e0060029008f803501000680308134092030009fc03c01a808003e81e40d005802480e0060013004f003501920c005b82d41420990480158040018009ff83801920c005b82d41420990480158040018009ff83f41e20e8070032418009003c81c00b005702a81040700300178080027fe0f10778138027a80c003e81e40c205801c00c0026011e006002400f206102b814009e04101c00c005e020008ec02dc16a0a004c8220030013ff07082e016e0a004c8158030013f004802000e20490148094040011cd064830816e0b5051026412408a03f81c40de013d706a82e016e0b50500264031920c205a82881320920450218098013cd064830816a0a204c8248114086c005a020008203001480800273405a0104052013e0607f03e81ec0cc064c005a01e40c205502080c0040013a0048822010e07103081440260109403d818c0b805b826412c08804381a008203f01c00d8060024009ec02e016e0b504c82200c2041010804ec00e006602000f206102a8140040013,0x1dbf1d901d051c871c3d1bb01b571abd1a4c1a3719c7198a192718b6184517bb173016cd166a1607158a154014f6143713ac1355130c129c11d1116010e310720fdb0f510ec70e4a0dd90d690d130cca0c400b8f0b1f0a7b09d7093308410805078806d706740604059404f0048d041003a0033d030002b4024401d400fb007e0000)) else (if page < 28 then (0x1e80f306e03601ae0d50620153541780b805a82140ea034f006002d413208003e81e40d00380140080026011be82d00fa07901c00d4064014f805a02000d005501c0064027c0c2f017009a03e01e00b404001fc0f207503881a00b003801a80c0027f00d805b82d01520a004001a0070018009ec02dc1520a003c8164030013f005a02000fa0790340140070030009f030bf05e01fc0f804001fc0fa07903701a00b0057024811c07df00b604001fc0d005802080e0027e20e105a82a4140040009ff82c015e0a6050024411c0880170043f41c20dd06a01b00b0049022004c023f00d405a826410007d034016009204101c00a0027880c205a82881320920488228110086d805c02d414e0a004c8220030013d7064830416e0a004c8060027e80f107483981780a903f01f0027c0c0fe07903b81c80d4064be05301e40ee07303300fc074036017009c04401e0034001fa0ec06e02f00f807903aeb83541a00cd064830816a0a204c82481140880245c02dc16a09904401580a8018009eb82e016e0b504c82200a8018009eb83541700b705a82641100188003fc1e2051024804c0230007f83c41c20d8068032014006802c015c0a00130045e01fa0f807a82000f206802c00e3e01e00e904c82240520138f009804401f800b604001fc0f203c01c00c00275e08f009804401fb00c205c02dc1440a004c825012408a0440213e01e00d606002000fe06802c0140070030009fc03c01d20c805401a2000e80708264080028009dc022009004001c40dc06802800c00400110046102a4144092045022409001394026411207901a80a4026011f807802a413008904000e00260119804882240f206801800a40480138c02600f2049014804e6c0fe05f82d80f2038009db02b815006801f00e006e02900980226c0bf05b01fc0f2038009c600f204901c00a4040019009f883bc19e02e009dc010007103701a009a030008c641d00b605a02200f206902080a00273607402d81600a905202200f207503480e00500139b03a016c0b0054829011007903a8164070028009f4030416a0b00548220051ac07903b80dc027e009004001e409a03001480800260110046002d810007f03c8104070029010004fc018009004001a009204101c00a4040013008f401e4082039009cdc10007f02080f00700370180083a0170088040010407003701a80c0050020009dc01e008003c813406002900980478185c01f00f005402000fe079038816009203801800a4022008e806002d8168088040010407003001780a0027fe0e805b02d015e08803c81c40de0640278104050013,0x1db11d4e1cf81c541bf01b8d1aa51a1b19b8193b186d17fd17a7172a16ad1609158c151c14b9144913f0133f12db123711c7115710f4109d0feb0f7a0f240ef50e850e490db20d1b0cd20c7b0be30b800b1c0aac0a3c09f2099b091e08c70863082707c3074506a005fb05a5056904df046203cb038f031e02870216014800b10000) else (0x70830416a0a104c024009203800c804c022008e105000e0027c204801c004f84132038009f080e0052013f007080e0027f20e106080a4032013004c001fa0f907b03a01820b503c7083000700138c83300fa06c02a81340920118003e41b80b505482040e2041009ff83e41cc0e106e036014007c009ff83e41ce0d805c02a4102071020ff83f41c20df05e804ffc1f20e105a82640f8078038804fe01c2038009c401e20e1068824006002000980226c10007f83c41d20c105a82a4080038014804e6012005001c00c004001300600223209002681240600200088022000ff07e83c41de0ec07483401920c205a82c014407c038708200027fa0f10680304160070034804e3009802480e0040019009f883b01c20c404601f40ba055009fc82fc1780b805b02d414809401c806402736080030417e0bc05c02d81520a702000e0027d20d4064031411a04c009801a000f907883841b60d806403041700b705a828413009003f81e00d004901480640260118c83841820a1028004401c008a002000fe07b02f810407803801800838183381980c805a02b812007f03e814007c03c01a80c806002f0148090028013008cd81fe0c105f82d8070029009f702dc1600af05502980fe04101fe602400fa055026812406002000880235819007f034016009e0130088022000f907b03601700b502c815c0920138003fc1ec0f106f02bc08203f01bc001c20dc06c83501680a104f027013009003881600a003501900c004001900b00500260110047c83241700b7014004e000ff07d03d817c07e027004e000f906c030417e0b805b02d414807802c8124068019009f0828012204101c80a40277105f02dc1540a804801a00a002e01480800260110047c83d40ea013a905381fc08203f009f802d013008003c8124070013008f082840f203901a804e6c10005f82f01700af03c8100070013,0x158714f014c1149214631434140513af134b131c12b8124711d71167111e10ae107f100e0f760f060ea20de30dc10d5e0d070c970c0d0b750b1209f809940916080707a3073306b6064605c80557042303da037602b7026101af0180013700c7007e0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1841 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<13593 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<13593 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<13593 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<13593 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<13593 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<13593 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<13593 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<13593 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<13593 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<13593 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<13593 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<13593 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<13593 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<13593 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<13593 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<13593 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<13593 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<13593 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<13593 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<13593 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<13593 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<13593 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<13593 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<13593 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<13593 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<13593 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<13593 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<13593 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 49, refAt (1792+i.val)<13593 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1841) : refAt i<13593 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<13593, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1841) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<13593, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1841
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d703b9813d415f501558054819840416035d0340838dc0ce60265016c819dc0c9e0019032e82dac0186065300568197c015606590058819d407c60d6f03af820fc07d207a307098199c06e2065100aa8000c0d92036701b9816540d0e06890345812fc096e0e14816dc1ab400f902d7832781a0401520661010580d9c06ba0019032e82dac0186065300568197c015606590058819d407c60d6f071b819cc04ca02d9033b81d7c107e03e9039181e8c0b2a0665032b8155c0ab2053902a382bea04cb00a903308082c06ce035d000c8197416d600c30329802b40cbe00ab032c802c40cea03e3071b816541ade066503448193c0d02068b032b819e407e20545041f81d0c0eaa085502c38210c0f7e03a7050a80f1c1ab6084d025980cda04170019032e82dac0186065300568197c015206610339802ac0cb200b1033a80f8c1c6e059506b7820740832067701f880b640cf100c38054819840032065d033982dac015606590058819d407c60e3702ca835bc0cca064f03408195c06da04bd06db8201c103a0417020c813d40cee0743016c80e6c0cf20d3301fa8197c0cb600ad002680d1c0e2a038e8054c00640cba067305b5802ac0cb200b1033a80f8c1c6e05950604835bc0cca064f03408195c01da02e70170802fc01520677033c8194c0cbe04bd04038357c1c260545072482e4c09fa066702ad8247c0fae0783006180dac06b2036303288055404160ac1039f81d0c0e9207590723823ec0736072302c3813ac0b16065b01c082acc077e077b037d819ac091a034903838330c08c1020b8058819d40cf20545071b816540c9e068100fac1384029f07a3006ac0ff40b0d00c3833b802c40cea0657033282dac0156065901f18194c097a0e3702ca815140ab607d703c182b0c0d02064f0403835bc0d0e034501a38392c0e520327038280cac0f4605710381802f60e76074c800cc19cc1c6e00b1033a8165401560d6f034381a2418720d4d0333802dc0cc20b9901b980dc406da0651032981b2400060155000c819e405b20bdb03348332c161500198339802ac0162067506b7830e40cce00b70330838dc0b2a0b9901b88194402aa036d03298000c0d92036701ae80dcc0cb2079503ad835340e5e0b6b01f181a1c0d12064f03408204407e203eb032d838bc0e460855005e82e4c018600330109800dc04160b0b056c807d403f20669000c819ac019f046f0065c114408cd00c385b58197c015a00ab0058819d41ade0c390333819640e5e03e3071b81654097e0e0e805ec194c01560659039782dac0162067501f1838dc0b2a0d6f034082dfc072a066d037f81ed2016f00ab0058819d41ade0c390333835340cb2072f05b580f8c1c6e059503328193c0d020657017380b841c9a067705ed819e4098e04c903b1814ec0cd20e4503368194c030a0103005f802cc1bca03b1032f819440f6a0d4b03ef81c5c09ca04e30187402c60156065905b5838dc1ade00d5033080f740162065d00638380c015e065305fd8197c0cee0d33016b819e2016300b1033982dac01560659071b803540cc203dd02cd809941ade0665034381a240c9e0681032b81d6c1bd20795039780dcc06e2036d01ae80d9c1c060a8703288194c0cce00bb00018197c006609eb01f482e9c006e0679039182e5409e604fb054e80b5c0cd2067704718211201630b6b0055819641c6e00d5033080f741ade02e3016e819dc0cf2075f05fd820fc06da03f10329802ec0cbd00ab85b5838dc18120d6f0672819ec0d0e064f034081a2c029e0597040f819d40162066101f0802dc0cba00c3034b802ac0ca6065f01b6812f414aa08930699810641442081b033b81d740eaa067901f780fcc0cb60723035b81e74090e0481023e811dc09120e230328402de16d6081f033a802c40cc203e1071b8053c0b2e0d6f033f81a1c0d12064f034081d6c1732083f01b980dc406da035d01b3819440ca606c10000802dc0cbe09eb01f4819e40e4600bd05c9814040cce00cb025f812dc096604e50273800cc1c360037033582a740cd207870228820f41c5604648065c207c0cea014f005e814040cce0b93032781a0401620661071b8165c1ade0b9901b380d7416d603e103ad820fc06da0653005b8197c07d2072304f5819e406e20e290328402f61c6e014f00588198416d6081f033a80f840eb60d6f02cb82e6406da0653005b8197c13d60679005e80b6406e20651000081b0406e60665032b82e040cda07990334838740cce04bb0240830d40f020b5e805ec02c40cc20e3700a78165c103e067506b782e6406da065305b580f840eb6083f033b81e14178100b1840f819d41c6e014f02cb82dac0cca064f03408195c019600b1005e8194c0cbe065d025e8356409de04f7027480d64019e02db033b81e1412f60763057f82c0c0df60b2503d14033e16d600cb0329813a406c60359040f819d4029e0e37005e819740162065f025e8356409ee04ef00678165c0cca064f03408195c0cf2054502ad814cc1572090906a9413a6103e067500a7838dc16d600bd032e802c40cbe00cb0329812f41ab20501033382e4c1c6600cf0076803ac0b2e0c0906b78383417d2065100048337c19c20bdb023e81e1c05b604e90294819e41a36058106e5838641b91081f85b580334172d014f85b5838dc1ade06870344819cc0d860e3303308166c172e067501f08207c0ca60e55005b8030c0cbe065d03ad82e641a9a083f01b980dc407e20651033c80b6417b6066905858053c19970211001b8332c097e0032840fc38cc172e0675071b819840b360b6b06b780db414aa081f033b8197405b200ab033c834cc0cbd0b97871b819840b360b6b06b78034c018a0b97032982f3c0cb90e3385b5838dc019600d5005e80b9c05c20653033a819741c8a067885b5c38dc1ade0e4302ca839441cae0e59032c8140c1cb60653072e8397c06e60371071981944006e008900018398417060b87054e8008c0cd2020305b5439861cba0e5b0329839441cbe037103288000c1cc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb3032e8197c187200b70420835640cce088903ef8003c097e06690328838ec006500a98058819d401560659000c8140c16d60d6f065e832ec1651001985b5802ac0cb200b1033a80f8c1c6e059506b7819940c9e0681032b819cc0032065d0054819840186065300568197c0416035d01b38099405b2067703af820fc07d207a3039180554146e) (ReplayFast.packedGroup 0 0x1530d6f033281a1c0d12064f03408195c01d600ed00548194c017e))))
def a0 : List (Nat × Nat) := [(12,0x3c01c2013), (84,0x7c83c41d00e105c02a410207802080e4050013), (85,0x384052013), (88,0x3840f2013), (94,0x3b01d60bc05d82c014808c), (101,0x7703781b60d0067833411c04e), (103,0x7703841bc0db067833411c04e), (106,0x8003fc1f40f606f02ec16e07e), (167,0x10007f83f41f40f607083781ba0b704f024811407e), (250,0x10007f83f41f40f6070837416e0a104f024811407e), (365,0x9a02d00e8035019009002800d), (1461,0x384070013)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x675033980ba403c206ef03288055c040e028704cc819b41262066f025880c840556021503ad819940cfe064f03408195c03020acf019881bec0e6a089d0133809b4030e008d03338016412be0697058f8080e0fc6019304d1406060ca2067303328193c0d02065703de800240cce00b7868c8015a015b001903388010c0ce606ef036681b1c05d200ac8008c19d40ce601e10058800440cbe00b50363800640ce202e906b7803b4043600eb059c833ac0eb60cc50210402c60cea065f005a819cc0dde06cd0363800640ce202e9033281a1c0c9e068103458195c0162065901ed8201c07ae0dc1032e819e4046a07ad010c803fc17c60bdd05778283c0cce065100218196c182e08a1010380824161a00b68058c19d40cbe00b5033981b1c01620d0d00548086406a200ec8058c19d40ce601e1032f802d40dde06cd0363800640ce202e901ea80f5c06520cf1032d802c40cea067300f0800640ce202e906b7819940c9e0681032b803b4043a028705ee82664126206510336819bc0f860a47025883104106a0331037d82704127a042b038b8123c05fa03148008c19d40cbe00b5033981bbc0d8e00190338819940d0e064f034081a2c0cae001100c081964100e0203032e808d40f5a0219005382f8c0cce020b00ab8305c0ca2041506774082e0ce606c7000c819c417c60667032c8197c016a02e9033281a240c9e068103458195c040e0b0d04328213c1af9020383408195c0c9e0665032f80044030206590403819d4016a00190338819cc05d20d6f065e81cbc1726039b00c28377c0086041500d3c37ec193a065080c2c197c0cea001903388062c17ce0c0b02588365203030675005a819cc0d8e018500768060404320d0c80c2c19cc0dde06cd0363800640ce202e900218105401590181833a819cc03c200b50363800640ce202e903328193c0d020657007680854050e00eb04cc824c4081e066d033780c84147e0a69019d80d140cce070b00c382fc40df6015586fe8099a01db067300f081bbc003206710174835bc17860bef01068055c02b208dd065b8194201d70675000c819c40cca064f03408195c043a028705ee82664126206510336819bc0f8603210489400460cea065f005a819cc0d8e0019033880ba41ade0665032781a040cae041302cf816740ada056f000882e4c01d60659040380f5c1bde015700a88052c0ca206670334833bc164d00eb85c9819d40cbe00b5033981bbc0d9a06c7000c819c405d200a906e280e4c06520db906788196c01620b93033981bbc00320671033a80ba40cca064f03408195c18820207010e80a1c17ba09990328819b4148e04b9005fc112409310011833a8197c016a0673037781b1c003206710174835bc0cca0687032781a040d160657000881964197a0807032e8360c046a065b03d68086401fe0be305ee82bbc0cce065100218305c114202070104802de0cd601db06c0400460cea065f005a819cc0dde06cd0363800640ce202e9005480044016300430056c327401e20651010e8055c178500a9833a819cc03c206cd0363800640ce202e9032e8343c1bde0697011a806dc17ad0011833a819cc03c20019033880ba40d8e06cd032f802d41b8206ef01eb80ca419e2065b00088062c06860be70620812c41b2a0a828008c19d40ce601e1005a81bbc0d8e0019033880ba40cca064f03408195c01520011033381ef406960c41010380a1c133209310336812740932066f024f81284154d0011833a819cc03c200b5037781b340d8e0019033880ba419ca067b03328193c0d02065700c382f8c02a20d2b0008822641506021d01a5808cc0462022b01278094404a6091b024e812640cde0c1f024f8124c06620a11043481bec0a320431045b402a60cea067300f0802d40dde06c7000c819c405d20665032781a040cae00a9033381ef418820207058b8085404420287001f8015c1332065104ed81aa40cda04990334802ae08520aa48054c0784016a06ef036681b1c05d2018705f180544042a021d054181e5c00ef008d048d400661ade0665034681a1c0d12064f03408195c1c6e0b6b0055819640162067502ca80f8c003205030054819841b6e0653003b81974015a065f0709821040cce07df000781944016e037301ae80d9c017e067703c281d7c107e03e901f6825c40e4607a3032d819b40aee0b59035d806140eda0033001b8058c153a0e4100af819a402120792805fc02a40cc200b701b981a0401560659032b8193c0cca0d6f0058819d40032050305b580f8c1c6e059506db8194c00ee065d00568197c108207df03288384c0cce000f034381a24017e0889033481bcc01d604bf025b800cc1c9e066c8075c35bc01620675071b8165416d600ab032c80f8c003205030054819841b6e0653003b81974015a065f005b8030c0cf2037307098199c0d02064f03328195c1082000f034681a1c0d12055702ac81e2c0a92054b02a38275c0cde0b5f00c0811dc0066066b00b98069c02e100c384f5827a409ce087e805fc02a40cc200b701b981a0401560659032b8193c0cca0d6f0058819d40032050305b580f8c1c6e059506db8194c00ee065d00568197c108207df03288384c0cce000f034381a24040602d9033c827ac07e2054504f481d0c146204bf043e819ac0066065b000b8389a016f06810055819640cae064f0332835bc01620675000c8140c16d603e3071b8165401520db70329801dc0cba00ad032f821040fbe065107098199c0cc2068704338207408320743033b80fc40732067901e080b640aba05590444821fc1c1204bf025b819a40912066d03418226c016706f300b68225a00ef00ab071b802c40cea0595032c800640a0600a906db8194c0cc20b6b01f1835bc0cca068703448193c0d020657061c82c540e5e0b7f06cb837a40eb60795033381bec0732066d000780dcc0dfa0701037f806141c5e003305d380f0407060163003b8394c0aba0d55033b814cc13ae0e308054c02c40cea00ab032c800640a060b6b01f1802a41c6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67101748078400220d0d0054837bc0432008900ab803b4167e06508008c19d40ce601e100588197c016a06ef036681b1c003206710174819940c9e0681032b80044008600ad03ad80da40ca20157010380874050e02ab007b826641262066d033780c8409620265040381cbc0c7609a9044e80a5406620193037d80b5e156a06688132c00640ce2) (ReplayFast.packedGroup 1 0x26586248082a01530681032b8193c0cca06590403835bc197a072f05c980e6c030a0dde8008c19d40cbe00b5033981b1c0032))))
def a1 : List (Nat × Nat) := [(8,0xf807802d813207d02080a4030013), (12,0x1c2013), (59,0x2800c003b818408203c01c00dc060027), (84,0x7c02e016c0b5050026410007d01c00a0030013), (85,0x5301e00d5066032418a07d030814009a00c), (86,0xf006002840fa07902080e0052013), (88,0xf807802e416c09903e8104030013), (89,0xaa83300fa055028013409200c), (91,0x2500f0054024010007103401240700300148080022008), (95,0xf407483701b00d50688324128054), (97,0x2000ff07c83c41d00e106082e016e0b005081e00e0040), (117,0x5c41f00c005c02d414009904001f40d003801b80c0030013), (118,0x170078028013207d03c80c0052013), (170,0x17807c03541780b805a82141000790340160070034), (192,0x12807802a013209004482000d003801800a4040013), (194,0x3e01b20b6054829c13208003e81a0070013), (211,0x1e00c005a828413208003e81e40d006101c00a0040013), (257,0x2f80d505c02d412808d04001f40f206c0308134078034), (261,0xb804d81e00b805b02200f206c0280104050013), (306,0xb804d81e00b805b02a414008803c81c40d80610240104050013), (363,0x3541520940440214098013)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d800c819c4007e0675033980ba403c200ad0008819dc0ec606c703338061c1b1e060f06028295c196600f1007981abc1825036b81b3800640ce20675033980ba40cbe00b500f0802b40d8e033b032d82ce40436010105988283c0cd206af061182f8c0ccd0367800c819c40cea067301748197c016a01e1005680d0c0d8e0665032781a040cae0cf1032d831040676003f06978199c06c70a3f0337805fc12620251013d8255c1505033b8339800640ce20c4101a1819d403c206c70174819940c9e0681032b81944148e033b059882d040cd20667038d832d4030e035d837d81cd4063a0a4f04fc40cee0ca20675032f802d40ce606c7000c819c405d20d6f03328193c0d020657014380cec1262031d0190819bc0df60a3f03e58199c0e3603598696819a2015b0665032781a040cae0807005640d0e0cea067300f08197c016a06c7000c819c405d20665032781a040cae03d501eb833c40cb600ad01a18010c193a0d910328819e402ae0d2f0182c199c068e0bc30598828040d5606af0358819a40a3600f10562803f4020200f9037d80164004a0c530182832ba068700190338819d40ce602e9032f802d403c203d501eb802b419e2065b019481b1c18820343001f834bc0cce0359010a80864043a028701a3803c401e60931035781a9c0cde005900db8324206b300190338819d40ce602e9005a8078407aa03d7005680ca40d8e0665032781a040cae0bc3059881abc0cd200f10562809ec0df60931047a819ba068f00190338800fc0cb600b506b7819940c9e0681032b80844042a021d0114832b401e200f3037d81a9c0d5a00db056280164004a06690025836fc125a039f042b819b2068700190338819d40ce602e900f080f540cbe00b501eb833c40cb600ad062080ca40d8e0ce5033d819940d1a0687032781a040cae0651052380cec17860b31050082d040dda0669033381c6c196a047300c381bec0cd60735049e810bc149e0a1d0336808b410ed033b8328819d40cbe00b50008819dc00320671033980ba40cca064f03408195c0432021b011280a1c19d60931033c819bc036e0267066680cec11ea06fb0638831d206770681032b8193c0cca06510523819cc003206710620819dc0ec606c70174835bc0cce033b0696819a416c2071b047b81f2c08b20de0819dc194400320d6f03328193c0d0206570258820d4066206fb049e81c5c08560337818a80c9e0616048e80dbc00640ce20665032781a040cae018706398199c01db08f5037d402b60ce606c7000c819c40cca064f03408195c0f8607bd03288199c02ae0d2e8008c19cc0d8e00190338819d405d20d6f033281a1c0c9e068103458195c002200ad032c832ec07a20b930076819740182023506f781eb4175a015700ac8022401fe018900c5806dc0ca209d3059f82de201db0d6f0008802b419760b93032c80f440d020657032781994100e06730377819d40032067105a581bec063a0327010d80894045202870076803440312003b0630403b60cea06730377835bc002200ad065d82e4c0c9e0665032b81a040cb2080705a581bec064e0229011280c741536072f01e8800640ce200ed00608069c008600f5060d81d6c03160aaa8193c19cc0d8e0019033880ba40cca064f03408195c17c60b31067f8199a01eb001903388010c0c9e0665032b81a040cb2080706b782d2c0df6031d036681b1c05d2021d0112808a401ea0c1b066a8061c02fe0183033c8199c0cda09a106934069e063a0019033883474069a03bd01db81f140e92076304858125c16c500ed8327819940cae0681005681964100e0d6f000882d2c0df6031d054d832ec172603d1033981bbc0d8e00190338819d405d201a7068e80d34031603bd05f38266c0972089900a88199a015b0011033981bbc0d8e00190338819d405d20665032781a040cae00cd00f0803b4008600ad01b480f3c0ca201570103837bc04260215011480a1c17a602e30173c201c030102e3800c819c40cea06730174807841332066d01908055c0dde09770337805fc134e0bf50134827bc046e0b9100b780b8201db0675033980784019a00110363800640ce202e903328193c0d02065700768084c043202870686826640796066d019080b8c18da0189001d82f4c17c2061d03ad8099c0cce08dd06fe812e41b7902e3833a819cc0d8e00ed010c83434019a0019033880ba403c2028704cc819b40642001101e5808a4044e06ef03328193c0d0206570538819bc02fe09a705fa809a4046e02dd00ab800fc193609ef00ca805bc14ca04b90170c331c0ccd02dd819081f8c00320671033a819bc02fe0d6f03328193c0d020657032881f0c061e0b91018a8199c0616026586a7819aa002306730363800640ce206750174819940c9e0681032b8197c016a00110636809940cb203db040380b84034e02dc8170c00640ce2003b033a80624016a065d05d582e4c1b1102dd83408195c0c9e0665013281964100e0675000c819c400220c6d01ed819cc0c4e0b6300c48197c016a06ef036380ba41ade0cbd030e81cbc0eb60831019082e4c1106089d03bb8150411320c170283409960cea00190338819cc00220c6d031382d8c00760189032f81b1c05d201e1030b82eac07aa075b019080994177a0369007640996016a06cd010a80874050e00f70133809a4113a008d0058c1a6400b10011833a8197c016a06730363800640ce202e9033281a1c0c9e068103458195c01620011032c8201c04ca004300d381974046a0d8903d682e4c01fe0def05778055c05b3036903284069e00320671002181a040cae064f033281964100e0673037781b340d8e06750174835bc197a072f05c98069c0eb6036903288055c040e021b014380aac19020999037d819b4063a0ab5044e819a403260295031f83012034f0d6f065e82e4c00320671033980ba4034d026583408195c0c9e0665000881964100e00b1033a8197c016a0673037781b1c00320671017481a1c0d1600a9032e808d40f5a0219005382f8c04c9) (ReplayFast.packedGroup 2 0xd19069c82ba206770675032f802d40302067300f081b1c003206710174835bc0ca2033b032d8338c167206ab010d808341786036780ac832da0303067300f081b1c003206710174819940c9e0681032b81f0c0ca2003f0004834e40301036381a1819d40ce601e1032f802d40d8e0019033880ba40cca064f03408195c06ce036b00ab800fc06c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36301a1800440cee076300f081b1c05d20d6f03328193c0d0206570550828fc0cda066f00c1834fc1bd60371832d819e407ea082881b5c19cc03c20019033880ba4000e) (ReplayFast.packedGroup 0 0x6e7))))
def a2 : List (Nat × Nat) := [(8,0x1f00f004c81f4082013), (86,0x1e00c004c822410006802080e0052013), (88,0x9402a014a06801c00c0052026), (118,0x6b83241840a205002641280920450220108018), (122,0x17106002dc16a0a104c81f40f207102080a0030013), (192,0xf0054026411207902080e0052013), (211,0x2e016e0b5053829014009904402140f207102080d0030013), (219,0x13406b828013209404882200f205902080e0030013), (306,0x5581ac0ce0308160092013), (364,0xc10508264026010), (366,0x1780ab03e01e80d606a82e016a0a004c82000d003801a0060026010), (368,0x3c019008003881b00b005002300a4026011), (369,0xbc05801f00f005c02dc16a09904401f40700290100060026011), (371,0x9403c01840a204c824812008a04482000d003801800a4040013), (386,0x1fe0f0061030016c0b505782a0144099049024011408804001e40e2068030814009004101c00dc06002e0148080026011), (403,0x7803801a20cc064024411e050), (411,0x7803801a20cc06402c014009104602200a0010), (413,0x7c03c016c0b505402801320410148060026010), (417,0x1f00f005c82d816a09902080a4030013), (419,0x5c41920c005a82a013209004402000f2068028010406e03001700a4026011), (428,0xf006a03301000680308124060013), (430,0xf807003341900c205c02d41440a004c824811808a04402180b0018), (433,0x3e01e00c005b02d414009902080a4030013), (435,0x1600a004882200e206f0308144026010), (437,0x3c015009003c812406e0300148080026011), (438,0x3e01e00c806002e016a0a905002640820380148060026011), (440,0xfd06082f01700b005001f805c013), (441,0x1f00f006482d816a0a8050026411007903881840a004101c00a4030013)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4300ed80f2c0cea0673017480784015a0c6d019780d3406320ad106818062c04d2003f0328800440cee06c706b78193c0d0206670260834b4176a066903c481c6c0f960315038880bcc078603c503a782cac08020a5906424024e0122009305128246a03b706730363800640ce206750174819940c9e0681032b8197c016a033b032c8201c06e2065d00f682e4c03b603db06c4800fc00860c2080edc19d406760681032b8193c0cca0659040380dc403da046503398077c0cce01db05c9819740cbe00b50363800640ce20c47001f8010c06e6040c8232c2e4c0cba0659032f802d41ade068703458040401fe07ad06bc8366a081b0673000c819c40cb20c17017481b1c0cbe00b506c18196c0cba06cb06e0819e40ca20c230450819a40cd606f106c08082203db0371032e81b2c0d020657032781994067606590403819d40cbe00b50008819cc0d8e0019033880ba419ca067b02328010c08ce035102068105406ae0361020480da40ca20157023e8081c140206b1066e8029c04ee00ff0043833ac1ae60a190012819e4049e01ed05e68357208fb065d032f802d40cee00190338835bc0d0e064f034081a2c0432021b011481eb4167a0ceb066682f340cf2025b03d4806e408ef0c2f02bc4119e003206710021819740d0206570327819940cb20807033981b1c05d20c9d062381944043a00ff00ab8358208cb0371032e81b2c0d020657032781994067606590403819d40cbe00b50008819dc0ce606c7000c819c405d20ce5033d81a240d16046501ed8119c08ee045900ab8081c14020cdd0053809dc1ae6024f036d8025a08ef075f032f802d41ade021b010e833ac01ee046f833c8039410510467833a8197c016a00190338835bc0d12068b001f803a408b20219010d835ec1679046581b8819740d020657032781994067606590403819d40cbe00b5033981b1c00320671017480dcc08b20157001f8081c1ad60c46822cc00640ce20675033980ba40d8e0b310334819741ade0ce5033d819441846071b033380c54061e018700a882f8c06160bad050081bb40cd6044981178287206e700190338819d40ce602e9036380dc40cba06cb032f802d41b820679063681a040cae064f033280cec0cb2080706b780864043a0ba306238283c0cda003f032d81944148e0c41020981bec138203728209c0dec05ea0de681b9c19440d020657032781994100e001906b780c7c0e2e0ab5019b40dc60d020657032781994067606590403819d40cbe00b50008819cc0d8e0019033880ba41ade0cbd01eb81cbc1726039b01b98010c0826041501b48194402ae03e1010d808940452028701b8832040312061d060e81bea07c3067703b18197c00320671033a819cc05d20ce5033d82cc4040e0669035a826540cda018301f08302a06e300190338819cc06e6041301b48194402ae036101ab810540086033b06b7832f40cb20681032b8193c0cca080701eb81cbc0736077705c9819d40cbe00b50008819dc0436037106758141c0cf2077103b9810660f520ac88209c00640ce2037300218197c0676065906b781a040cae064f03328201c07ae072f01cd8303c197a077705c9819d4016a0011033b819cc0d8e02e9033f8304401ae065b055d81bec063a03fd81fe82cc40cd20b1f05628103e153e090a81fec196407ae0681032b8193c0cca0807033a800640ce2021d0112808a4050e0c4706328301419f10373819d835bc197a0b930008819dc0ec60659033a8197c016a06730363800640ce202e9032781a0406e60c6d00c4800ec0c3a0deb0602819e40cda058f04158309c07f203eb03348296415c603e3838f8227a06e7033b032c835bc0d020657032781994100e03d7039780e6c197a0b93033a8197c016a06730363800640ce202e90672819ec1bbe018b060580914049e02510673819bc147e0913033380c7417c606fb010d8320206770675032f802d40ce606c7000c819c405d20d6f0672819ec0cca064f03408195c03c2033b032e83434043200890053809dc16620b3903348196c00920d73010382f8c02ae015903338194411ba0a47059d833ba0093065f0127801241aad033b833a819cc03c2065f005a800440cee06c7000c819c405d20d6f03b180cec18da0189001d8185c07aa0deb033c8163c0686042101b4835040ca10343832f8039407ea0e21032d8040416920ce2819dc00440cee0763033a819cc03c2065f005a81b1c00320671017481a340d0e064f034080cec0086034301b98105406ae03610317830140cda01830613837ac0cd2067903c481ea40af60577031b8317206e7001903388010c0ce601e1032f802d40d8e02e90672819ec0d12068b064e8194402ae0a33002a80dcc043a010105e18025c07c306eb037680f76048a03938127827f206e700190338819cc05d2065f005a8194403c20d8f03338055c0d020657032781994100e06c70554803c4180a06af0336832ac03060c27068940d0e00320671019d8010c06860011033b81d8c0cea067300f08197c016a06c7017481a340d0e064f034080604060a041501ab80d8406d2065101b58055c0cce0371059882f0c0cd206b504ca819b403060deb033c81ea40af6057706668317206e30675032f802d400220677033981b1c0032067101748193c0d02021b011480a1c19d6067903d480dc40cda01830613806e404ce066900c882dc206e3067703b1819d40032067103328193c0d02065705c78235406c709c9037d40c160cbe00b500c0800640ce200430339807840d8e02e903328193c0d020657064e833f41b22065106c78196c0cf20157018240cee0cea067300f08197c016a0011033b81b1c0032067101748193c0d020363019d818bc180a066d00c1837ac0cf2058f041580fe407d60e21010d809e41662026703348296416e1033b81b180d0c0022067703b1819d40ce601e1032f802d40d8e0019033880ba41ade033b00ab80dcc0cce01870003837ac1a62037081b9c00640ce20673019d8055c0cea065f005a8060406e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c706b7819940c9e0681032b80854043a022901438099c04d20ccd0049807b40df60735018e824f40e2e07f5018a80c3c047a030b00ac8111c0cda0a4f0247407b600320671001f8194400860675033980ba403c200ad06368076c07960d6f03328193c0d02065701978341c15a2066d00f682914164e09270337819a4166e066a80f6c00640ce2) (ReplayFast.packedGroup 1 0x6770681032b82cc40cd20b27038d8199c02a20cb501ae4024e00320671033a819cc05d201e100568076c07960d0300c5800fc0ca200430008819dc0ec6))))
def a3 : List (Nat × Nat) := [(36,0x26c0b603c819c052013), (73,0xb883e01e00c005a82a013204101c00a4042013), (237,0x1f00f005b0264082013), (246,0x2f016007c03c01800b504c821c08203801b00a4042013), (386,0x3c01800b605a82a014209903c8104052013), (413,0x2e00f807803801840b805a82c0140099048822811008003881a00c20580180060026010), (417,0xff06082fc16c0a804001a008203801800a4040013), (433,0x1da0d506483081440990490228110086), (457,0x1c0c0f207703901a80c8037), (494,0xe0607903b81a80c8037), (496,0x2e010007c03c016c0b5054829c0f806802800e0060013), (497,0x1b80cd05a828013a099), (510,0x3f41f00f007483981840c005a829014409904a024811408804282000e206803081040700300140080026006), (519,0x3e01e00e90730320148094046022010a068), (521,0x1fe0b005782a4140091044021c05c010), (524,0x1fe0fd07a03b018209e04e024811407c), (548,0x38181e40ea071037819009e035), (556,0xb803e01e00b4054828011006802080e0026010), (562,0x14105b02d01100790348104050013), (563,0x3c01800b405082640f206802080e0050013), (567,0x1fa0c105e02e01600a003f010407e013), (571,0x8003f41f40f405e01f00c205d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77701c28122402960b31010e807e408960651033c80da407f90489818e82e4c0cca067f032781a040cae0669058f82b14153e0abe80fcc00640ce2067300ab80c9c0cb201db06b781a040cae064f03328201c15360385066b8196c19760b93007e8024c002206770363819d405d2021d01438112c0cf203f102c782d1c07fa035701b080da40f5207d502c4819ac03f20c008225c196c0cb2067303638306403e203738667803da064f009300ed80f2c00220677033981b1c00320671033a80ba40cca064f03408195c03c2032700c08122402ae0373030b818c40c5e06110206830140cda0c2703348125c082a035701b08102408960207050081aac0d6204a1056281bec19420cf7054b833ec168e06788250c18440cea001903388199c000e0b7b056d8070c04e2049f80dc8127602ba0266824bc00440cee048901b98024c0c5e0c05033681d8c03b60863033a806040c2e040d000c819c40ce60157019380784079606c70174835bc19ca067b034681a2c07fa0679024b8081c14ee06af0121808b404d20285013d822fc1c4a01ba824bc19d400320671010f808a4050e01b904728099c02ba066f04808123618fe06668244c19d403020327033980784012601db01e5800440cee06c7000c819c405d20d6f03328193c0d020657032880da407fa0679024482cc419b606690335833640fcd0489832880da40cea018103398078403b60019033880ba41ade0665032781a040cae0213011480a1c11ca066f0199812240cce0ddd049380624186e066a8244c19440302067300f081b1c003206710174835bc030e015105f0806ec15a201a1069682d34090f066b0239819a206e7067500c080c9c0ce601e100498076c002206770363800640ce202e903328193c0d02065700ab80dcc082a035701b080da408960b31010382804177a0669035a81aac0d62040d023e8199c158a06fb0650833dc19f606790133812060f520ccd0564411f60d8e0b7b002f8102a089700190338819cc02ae067500c080c9c03c201db01e5800440cee06c701748193c0d020213011480a1c17a6040d00dc8099c185e0ccd05b6820ec0cd207a90613819e40cda08e50223c0c8412ee066e8206c0f2c0032067100bf8060c1ba1040b8003802da06e700190338819cc02ae067500c080c9c03c2009300ed800440cee06c70174835bc0cca064f03408195c07fa067901b982cc41402066902008345c0ccd0401800c819c40cea06730174833940cf6018700038361206e70d6f01fe819e407960675000c819c404260215010f808a4050e0bd30472834740cde018b0480806e406e6026681fec163c15a50373800c819c40cea0d1d00c581d8c07960665032781a040cae0667058d831fc14ae015d037d826f40cd9018183328193c0d020657040380602064f0675033980784012601db01e5800440cee06c7000c819c405d20665032781a040cae003f0021800ec0ca207c306818062c06760213011480a1c04ce0269066680ff40cce032701b981bec0c62063904de82a5c1a5a040b01f780fa40cd20a5905b640ff60d0206570327819940ca207c3000c819c405d20d6f06ee82a84167609270337819b40cd2066b00cd8063c029601c081b9c19d40ce601e1000c819c405d201db01e581a040cae064f0332800fc0ca207c306818062c0d8e003b002180cec050e0267013481bd4042e00930074835bc19ca067b033380c9c0df6032f04de819b409820d2d011c82ed40cd2071b052881f2c062a066b032d82ccc0e2202f7050e8236400ce0069043481b7c06db069b04fd40c9e0032067103398199c02a20681032b8193c0cca065103e1835bc0e6a031d038b827e403db031501878293c064d009380ed800440cee06730363800640ce206750174835bc0cca067f032781a040cae0093032c832ec100e072f05c982d2c153606fb03bb80c7407fa00fd8327819940cae068106b78076c0cb2080705a581bec063a0cbb054d81ddc172603cb000c819c4007e0d030328824f408960a9e8049c19d4003206710636800440cee076300ed80f2c0ce606c7017480784015a009301ae8347401fa018b00f680cec043a0aa90078803cc180a06af03368304c184e0c150333407b600320671033a819cc05d201e100568076c18da0011033b8024c06ba0d1d00c5803f40ec603cb0363835bc0cca064f03408195c02ae036d0522812e40cde0dbb0336819e4184e066903c482b140df603810650826fc03da0b0d0357803c4104e027b00c880dc619da026681aec00640ce20673017480784015a076301e581b1c0cca064f03408195c193a0ca903288363c0df60157033382b140cd20b31010e808a41552092d0430819b201fb0093000c819c40cea0673017480784015a0c6d0008819dc0ec601db01e581b1c0cca064f03408195c1a3a018b007e80cec042a021d014382aa401e200f30133809a40d4e0b2b00488333400b207f5037d80cbc18a603c3065182ed40cdd00fd800c819c40cea0673017480784015a01db0636834740316009301e5800440cee06c703328193c0d02065700ab834bc0cce0a45025c819bc1b76066d033c8309c0cd20789056281bec065e0ca101a680c6403da0207035581abc01e2082700e6803f404f60191056e8327c190a03030335407b6065e0675000c819c4042a021d0143803c401e6093105a381a9c1a090093800c819c40cea0673017480784015a0c6d00ed80f2c0d8e0d6f03328193c0d020657001f8010c1a06065100c580cec0452028700498099c06ba062d011e807b40cda06fb0190812e4156a0717033380c54061e0151019340d760cea067300f0800640ce202e900568076c07960d0300c581b1c18da003f002180cec050e0267013481bd40022067706668024c04320d790114819440ec60d6f0672819ec0cca064f03408195c180a07f501da819b40df603a1011c807b41262024f0337827f4120206d30333834b40cd20789038d81d340f960852819dc194400320671033a819cc05d20d6f03328193c0675) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66b058c828040dda04488049c076c00220677033981b1c00320671033a80ba41ade0665032781a040cae0093006883634018200cd05c98196401fa0807060282d2c1536040d033681bec0eee0c2702444024e03b60011033b819cc0d8e00190338819d405d20d6f03328193c0d020657004980c9c0cb20cbb007e8201c17260b4b066b82a6c0df6) (ReplayFast.packedGroup 1 0x7ec0ba40d8e0b3103348197401820d6f0672819ec0d0e003f0021819440e360b27018a80c3c0cce030b00ac8061c17c6))))
def a4 : List (Nat × Nat) := [(73,0x1f00f005a8264082013), (126,0x17007c03c016808803c81c40d00610208090042013), (192,0x78026411207902080e0052013), (246,0x1e00e006a83201600a4050026412208c04402140a0010), (413,0x2e00f807802e016a0a004c82200d00580180060026010), (430,0xfd078030016e0b505082640f204101c00a4040013), (438,0xe84703033019005e02b), (440,0x17807f83f41f00ec06e02f010007c03c81a00b0038), (441,0x2800f005702000e206e028010407c03801800bc04c020), (510,0x3fc1fa0c105b82d41600a0), (512,0x5c01f00f005401fc09203801800a4026011), (517,0x12807802a012008003881a009203801800a4040011), (518,0x5b82d413208803c8164030013), (547,0xd505c02dc16a0990440158030013), (574,0x1e00a804802000e20680308124082038014808002200c), (576,0x3fc1fa0ec060827813809204501f00f2075), (579,0xd10488138098013), (580,0x1f00f0074839816a0a904c8214098013), (582,0x14806401a00c205802200a4026011), (590,0x2f00f804001e40d005d02c015408a038), (591,0x2f016007c038010007903401840b00550280114070020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b06ec819e20027001103308010c0d0206570327819940cb208070418835bc197a07770397819cc0d92001903388055c050e022901108086c04220029033a8024c0eb603d50174833940cf6067d033f81a240d16065f05e68093c1262024b01228303c19ce066f033c8026c14c603fb01b4810740b1e067704cc806140cda0321044e822640312018704d48199c066206fb05628257c0912068505858064c0f9200250009804bc09ba01ab0147c04ec144d0043833981b240032067100ab80a1c0452021f010a8084c005206750049800440cc2075b01ea80ba41ade0bd3002180da400c6028f0171810340cee01b900dd809a404ce0327033c82394034201a50126819bc0cd6033301fb812d4096206670336810c602ba0c7e81fbc19bc0cca064f03408195c0f760ace8193c0fc405cf058f020e40a3e00320671033a819cc05d200930014808540d92001103308055c0086036900318084c17a60287010d8084407aa0d6f033281a240c9e068103458195c0cbe028f06d28092c04d2009906ab8061c030600df00258199c0cda065b05c781bec0e6a095f042b81a14073e0dbf001240a3e0cea0673004980a1c0032067101748197c1262066f0014808540d92001103308055c00860369003180d8406ae021305e980aac04520221010d808440eb603d506b7819940d2a0693032781a040cae06790710810740b1e06770377826640cda0321025880d24066206fb039a822741132082100c3809140cce0ac504af819a40d0a019303e480094101a012f026e804ec0dce0a2701478276200c70665032781a040cae02e68021c00640ce20213033a82f4c050e0229010f8086c0cc2075b01ea835bc0cca064f03408195c083e0a63033c8369411ca066f01998291414d2066703368061c093e0c7e8014c19d40ce600930008819840eb603d5000c819c405d20d6f0672819ec0cca064f03408195c06de041f0531819e400520cdb03358010c0ca207c3052581f9c062a015903a281c5c14020063037d807c414ee0307832d81b0c157606588021c00a40022066106b780dbc14c6067903ad80f54083e067503398024c003206710174833940cf6015703648018c14ed0029800c819c40cea06730174800441ade066101b782f3c14c605a1033c81d6c07aa041f0049833940cf60665032781a040cae0215010b8086c050e02d500218369411ca0651052f80fcc0cde07c3007e809a404ce024301238333419ce01db001480c1c0cb20c99054d81cbc0df603bb018e82062060f067903398196c03e206bd019981a040cae064f0332819440f860019033880c1c0c36072f030a80ed40fea0c0501dd81bec0cda09730683819ac034208a30162830bc031e0619033480c2e0f1205748183c19cc0cb606bd03408195c0c9e0665032881f0c0032067106b7820dc00ae079703fa81a7c008e06fb0034825cc1a0e02f7018a81f34102602b7838d8123a03b70681032b8193c0cca065103e1803f40ce6065b00f881af406660093000c819c405d20d6f0672819ec148a0a690333819b41a5a0b4d011c8006e0cd2047304fe81c6c0cd6069b018a8006c00d100fd800c819c40312040c8049c35bc172601e1065e4018e0cea06790121800440cc2036f000c819c40ce602e906b78280403e2065b052f80fdc1b4a02cf013c809a404da01b1037b80b1a008700190338800e40022066106b780dbc14c6067903ad80f54083e067503328193c0d020657010d8369400860659040382d2c153606fb01df82022008700110330835bc06de0a63033c819cc0eb603d5020f819d404360da5052f8196c03e203f302e6816fc050e0229010f8085c00320671001c816d402ae05df036481fdc05d20bcf02d08180c0b6e05c902e7818140be205fb0672819ec0d1a05e10343816c40d1205b303458170418b60c5903328193c0d02065700f0823c411ca05e5033780ccc148a0a6902ea8199c0bc6066d00c38001c1a5a0c7f04cc8179c04d2026702d48176c0cd206d70084805740c0206f501268092c048e0ccd011e817440bd201c102fc8171c19ce09fd02fa81fd40b8601a100d280abc0da6069b045e81bec0bba066b02f7817f400d20455021f80084060e05d902e9816bc0b5a05a28008c00640ce20675033980ba41ade0665032781a040cae06c70008819dc03b60093032e8030400c60659065d8201c07a20b930021803f40ca202b3022c80da408cd02b383408195c0c9e0665032c8201c0cba06cb000c819c41ade0219010e82cf4188e00f7070381d7c06d2046e807ec010c1ade01db0031832ec17260681032b8193c0cca065904038024c0cba06cb033a8030400220677033981b1c0032067101748055c01fa020705008337404ee00ff0623803dc0ebe00e500fc819e40b1e0b47047e80d5c06c207a900fbc1f540b1201f70335407e600320671033980ba419ca067b034681a2c14ee02b3015b81b54045e08c0807ec00640ce2067300ab8010c1ade01db0031832ec1726065901e881a040cae064f03328201c0126065d0365819d401820011033b81b1c05d20219010e80a1c17460c79059e8311c01ee066d037d80de40ebe00e5070380c7c156a065b033c819a40b1e0b47047e80d5c06c2036903d482ee41c21004386b78076c00c60cbb05c98196407a20681032b8193c0cca0807033a8024c0cba00c1000c819c40ce602e9001f8010c00760651022c837cc04320ba3063c82cf40cda06fb03bb812e4146a043102834018e0126065d0365819d4018201db0008819dc0ce606c7000c819c405d20d6f00f0806041a1a0697010c8022c04ee00ff004382cc40cd200fd0687803dc079e075f00728018c0ca20369038d81084061e058f066c819e200c700e5034b819d40ce601e1006081b1c0032067101748055c040e0a0103588018c00b206110319800940c120065032d8023e06f207ce8031c1bac00320671033a80ba419ca067b032a81a440cfe0693004781b6c00c60ce706748196c04da038b06eb403f600320671033a803f40ce5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bb037d80c74077100438328800640ce20d6f03328193c0d020657061b830ea002702ab0143808a4044a0029033a819cc01260011033081d6c07aa0019033880ba41ade0ce5033d819940c9e0681032b81b2400860659065e8201c10620777000982d2c19ae00fd037d8196c04d20267060e812240dea0079011d801ec0de20bf30341822e4064e) (ReplayFast.packedGroup 0 0x87004303338368c197e0659054d82d2c0722))))
def a5 : List (Nat × Nat) := [(8,0xf80780264082013), (9,0xb883e01e00b504c80e0026011), (13,0xe0612e06882c015c0a004882200e406e033019009803e01800bc026010), (20,0x3e01e00b504c80e0042013), (33,0x2c011807a030817e0bc05c02dc16a0b00510280132092045022010007f03c816007002000c804c020009), (49,0x9403c013209004482000d003801800a4040013), (71,0x3b817c0b705782a411c02e), (73,0x16a09903c81c40d2013), (126,0x2dc16a09904401e40b2013), (237,0x25c0f006b82e016e0b5057028013207f03c81d40e406601f0060026010), (251,0x10007f83e81ec0be03f01c40de013), (252,0x5c026a0f003f81e40de05001f80d4060013), (327,0x5781bc07e02f815809600f), (345,0x17107e82e0168099048820008203801800a0040013), (347,0x7803801a20ce064024411a050), (371,0x7f83f41820be05e02e0160040), (387,0x5c029011008703880c405c013), (389,0x3f41f40f406e033417807c), (403,0x7f83f41820bc05c02dc160040), (507,0xf606f036019e0c105a82841320960440158030013), (536,0x52019007503401840ba05802a8124052011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30f00a8833640596067880f5c19740d2e067500f081b0c0cc2065101b481a040cae064f033281f0c003206710174835bc0d0e068b010a8085c0432021b011180a1c174607ad04d9801fc0cda0241033b81acc0d420035033c823940cde04b100f580f3c14be0333020f8216c0cb6034f01f780fa407e6018900f880c6c063e07230134801b400d206fb026281244049a0047017b812a412e607e500d28241203d7067500f0800640ce202e90472819bc0d0206570327819940ca207c306b7833940cf6068903458197c00920da501258025c19d20269004c80144009601e500c38196c0cce0c4105938249c03560669033580bfc0342090e80c2c004c0cba00110330800640ce20675033980ba41ade0ce5033d8055c0d92018500f580f3c06fe0cbb05c9837bc040e0677066e81d7c064e0277033c829dc0486022f013640dfe030a06730364800640ce20157000981974002206750174833940cf601e105e180b2c140206eb0376833740cf201e90674827f404ee02430136407ae030a06730364800640ce2015700098197400220661033a80ba419ca067b033281a1c0d12064f034081a2c0cae065f00f5819e414ee024b011781eb4014e0277004b8026404da0a990028807840cce065b032c81ef406fe03db0432407ae0cbe0185033981b240032067100ab8004c0cba00110330819d41ade066503438193c0d02068b032b80b2c0cb2080701ed807ac17260865042780e540cb6074703a181ccc0e6206fb01c380e7c0cee058f048f8107415920e2d066680ee6014e07ac81cfc197c0cba00190338819cc05d20ce5033d81a1c0d1606ef011a808240f5a01e7005382984048a0bcc81c8c107c0806041681bdc19840032067106b780dbc13ea0403020f407ae0cba0661000c819c40cea06730174833940cf60def05008081c0cee0cdd03af8281404ee065b00f5835ca0597065d000c819c40ce602e900f08351c1786069706f7833740cee00a7001a406160026065d0008819840ce6067506b7819940d0e064f034081a2c0cae0219010d81eb4030a0659040380f6c05960b93012c8219410820bcc8165c004400260675010c82e8c0cda065d034381a2c0f5a0235012081984030a065901ed80afc0cf20681032b8193c0cca0807033b81d7c170e028701148084c042206730364800640ce201570174835bc11ca066f00da80b2c06660cbb017180da40046002506e180dac0df60381041180c1c0736044303998141a06d704b103408195c0c9e06650403800640ce2031f055a825dc0cd20189063540c1e070208128171c00640ce206750472819bc0666066100da812c41ade0665032781a040cae041f042d80d3c07de03e900c482e240636031f0391806ec0cce06fb026a82f220597001103308004c0cea021905d1819b40d020657032781994030a0659040380f6c0cba0687034581eb4046a0241015f819e4050e00190338819cc05d208e50337806d40cee075f066e82e1c0436021103648055c1ade0689032f836940496041f054180264179a036900c38037c004a0667032d836fc035502bf8330819dc0ebe0d6f032781a040b1e041d020b80fe407d603610491406160cea0013032e81a1c0d16021903d6808d40cee0ba3033683374170e0287010d8085404260211033981b240032067100ab800440cc202e903328193c0d02065700f081a5c1b620035033c823940cde018501e780ccc036a0bd30568825dc06d2031f03ec800940df60667021c8370c193d01b58258800640ce20665032781a040cae036f001c8216a030b0013033a808641746066d033980784050e0019033880ba4002206c9010a8086c0cba0687034581eb4046a0677034b800d40cf208e50337812c41b62066103af8090419ba0b87016a80884042201570672819ec0cca0689032781a040cae065f06d28012404960ce90541802641aae01e500c38037c00960667032d8061403560dbf001280bf405ea066b037d81fac063e042700d8c30bc093101ab832d835bc0cca064f03408195c1026039f042b81bea030b0679033b800640ce201b500d880b2c051206e70565804bc0cd10035833081d7c1ade058f001a80f3c064d0035833082a040cb60d6f032f83884008a07a1020e400a60cc200190338835bc06de0cb907108106a002700110330800640ce20675033980ba41ade0665032781a040cae03d500498004c0052065103e180da414c60679066d819ac149607e7018a8056419b20745038b828040cd206fb00f880c1c166100298009819d40ce60093000881984003206710174835bc0cca064f03408195c02ae06c9050082cc416d20669003d819e403e2065b001481964197a0807041880dec0eee0489037d400a60ce60013033a8024c0032067101748055c14020011036482da416620669003d819e403e2065b066d819ac040e06ed0672819ec0dc60a670121807cc0d620029033081d6c1ade0035052f80da4030a00fd013480a1404e201bb05d080094034a019d0003836fc1412066f021a8199a030b06730364819940c9e0681032b8201c0f7a04010333400d60cea06730049800640ce2001301748004402ae06c905b482cc40cd2007b033c8336c0cd602070376833940cf60a0103718299c04860029033080f540d12068b032f800d4030a035701b482ef4035602690142809e4037601db815f80262035700190338819940d12064f03408195c030e018300c58199c0cda07db0573406160cbe066103ad80f540cea00190338835bc0cca064f03408195c083e0da50050809e417a609310134819bc031607b6803dc19dc0cc2075b01ea835bc0c9e068105318163c00f3035701b08010e15c6041c801ac19cc0d920665032781a040cae07c3040381ef406d606668009c00a40cea06730049800440cc2075b01ea800640ce202e906b7819940d0e0689032781a040cae0213010b8086c045202870009819440f86036905e78107c14c6067902d08369411ca00fd052f80fcc0cde026901338090c048e0ccd00ed8010c0069) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x219010d80a1c174607ad0336808d404820677015f81d7c0cf2041f04728369407de03e9033780ccc09620ad101a7806240636031f013481c8c0df6024d026281244070204a901cd825cc034a08df054a407ae0022066100c28194406d20681032b8193c0cca07c30009800640ce20675033980ba41ade06c300f0807ac16620669059381c6c0cce) (ReplayFast.packedGroup 1 0x5ff0661032c80f6c06d20681032b8193c0cca07c3032e819d40032067106b781a1c0d16))))
def a6 : List (Nat × Nat) := [(9,0x1f00f005a8264070013), (20,0x4d82000ff05e02640800380148084026011), (26,0x9b04a01fe0fd04c81a008003801800a4048013), (33,0x2000ff07e83341820bc05c02c013c09c04902280f8040), (60,0x2000ff07e83341820bc05c02c014209904902280f8040), (61,0x3fc19a0b504c81f0080013), (194,0x1f00f004c80e0026011), (213,0x1ae0d506482f814c099047022005c013), (216,0xfd07a03601aa0c404a01840ba054), (218,0xd706a83041700990440084026011), (237,0x26c0b603f81d80de05f01c00dc064016), (245,0x1f00f004c80e0052013), (351,0x7f83d01aa0b804c81f0080013), (357,0xb803fc1e00b404c81e40a004001c00c0052013), (369,0x5e02c011807c03541780b805b828013208804001fc0d005002000e0026011), (383,0x5c41f00b404c824410006802000e0050013), (387,0x6b832416e0a904c8238110087), (437,0xb003f41e80d706a82e016e0a904c8214100079010004c022009), (445,0x7f82f01700990200084026011), (456,0x3fc1820bc05c02c0140040), (476,0x4dc16807401c00d4064014)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67100ab8004c07be02e9034481a2c0cbe00bb005780274181e009501fd810740b1e067703778057404de018700bf8060c0cce066f033680c84133e0ad704ad81e340ffe03a5054681bec071e072105628272409120ac703418064c025e04570660405760032067101318227406420bea8023c19cc0d92001903388055c00220661000980f7c0cea02e906b7833940cf6066503468193c0d02068b032b802e4018a005d032f819740eb6004706c38280416d20669033b801ec0cf20cdb053b807c403e6066b036a8090c0cb60a5f01f681fa40082015d007e8079404de0285045f80ac4037501e5832e83334045a03b10190819b202bb00110330835bc0cea00130062819740eb600b9032f819cc0032067100ab8017405d20047050081b2416d20d870334801ec0cf201f1032d8297c06d2004101f681a0419b6066b032b807cc0c9e066503f4833940cf60a770121819dc0f7a0009019f8199c17420aed00c3809c4022f0ccd01374011e0cea00130062819740172065f002e8034c0ce606c9000c819c402ae0011033080f7c05d20ce5033d81a340d0e0211010b8087c044a0229014380b54008e0679008b803f403ca015d01378090c049a024701248339c0cde033306e6819b417d6015f00b08063c185e066903c4807ac0376080500d2819ac06fe066706ee812d407ed037f8003804240ff6029b834281c6c004501eb800c819c40cbe0dcd03368063c0cd20789061780ccc0cf2066103ad835bc161e0ce5033d819940c9e0681032b80dbc035e0a41052f80d34147e03e901f98196c0632031d033381c8c03e206fb008380b1413fa056b034d815d400da03ab01c680f1202bb00c5032e802e40cbe00fd033c819840eb6005d0069819cc0d92001903388055c07be02e9033281a340c9e0681032b80974199a01eb03fa81bec065e029b0020806e403760c2f00d080694033a066b0337810fc1b9a066d0613805740cd2078902ba80b24096a08a503b5812aa059300190246819c2053700fd033c819840eb60d6f0587819cc0d92001903388055c05d2064f03408290415a20a5f01a680fa407e6065b018c807c41a92072301648199c0ad60d2d033481e24161101e5833a8004c018a065d005c8197c022e00fd0023819e4045202250008819840eb600d3000c819c40ce6015701ef80ba41ade067702d082fac13ea032100dd825dc0333019d03374045e0ce60047033c81fdc05560287011480894043e02110008819840cea00130062819740eb605c3005c8197c0b8e00d302da801740d92001903388055c07be05cb0174817c40bf60ce5033d819940c9e0681032b81f0c100e07bd0004816f40baa066700c3831fc0bce011702f9809bc0486024d0123809240bf20ce702f2819bc06660199014d8178c0cda0d2d05f5835540212010702ed819a40c020c2f02e8827f40f1205eb00f280dfc0046080503428300a06ff05a902d7819e40c0602d5033081d6c0bbe05cf0302800640ce20d6f0346817840d0e05b10344816cc0d1605c1062d8316406de01af02db8290414be05ed01f9816fc0cb605cd0162823c41aa20017037380a241b8605dd02eb817fc05ff05ad02d240a6e0cde065d000c819c40cca064f03408195c10c20a69025881bec0082070f00dd807a6034a04a480ccc33940cf60675033c8090c0ce60247067381b240032067100ab800440cc2001301ef80ba41ade067702d0827d4004601bb03568065e055e029a808bc00640ce2067503408195c0c9e066503de8199c030e05e70009801740ce6015700048087c02420c7f02d481754100e05bd03e1816bc008e0679016a808a4044a00110330803140cba075b02e1802e40cbe05c7006981b2407be02e902fd8198c0cfe069503478097403d20ccd02fa81fd40df6070b038781c240e1a05d302d6816e403d60601017f8364c0fe601b900dd81b84185e015d00d080674022e019900cb40bfe0bee0673033c81fdc0c06066103ad816d40032067100ab8177c0d9205cb02e7818140be20d6f0346817840d0e05b10344816cc0d1605c1062d8316406de05b705208297c07e605bf032d81734150a01f102ee819ac058601af00d2806740bd205ef02f2819bc14d205e30336834b4021205db03348174405c305a70149c176408aa05d680f5c19cc0d92001903388055c05d206ef05f580a4c06420c9b00e080dbc033a0a710337407a60d0206570327819940f7a00190338819d40cce0187010f8004c00ba0c7f000481f0c008e06790112800440cc200c5032e81d6c0172065f033981b2402ae03df0174835bc0cee05a1037782fac046e09f5019082bb40fc60d93064d820140e8e066900ca82bc40cd500478143808a4044a021f0008819840cea00130062819740eb600b9032f8017401a606730364800640ce2015701ef80ba41ade0665032781a040cae037b0193819dc0dde0047007e8326c03760a2b05f5806540cd2032104bb819bc15ba066b00c2809bc02de01e905888344203d300190338819cc02ae02e080c2c197406420669007e800640ce20665032781a040cae0543044e837f40fc60747037d81fec1622042d02464011e0ce60d6f000881984002603df033a803140cba075b005c8197c064e067703778298c06d203f101bd80a1c04520225010f8084400ba06c9000c819c402ae02e903328193c0d020657040381ef40012033f019e8199c1b2609f103f98061c198e0c7f03348326c03760beb021680654027a0af70335822741406026f07058154c008e03c28009c00440cc200190338819d40ce602e906b7833940cf60665032781a040cae0013032e806140ca207c301b4807ac0cb203db055182e4c05fe037f01c8819e419b6066b03f38249c02b2066705008061c03ca01e9067482eb206ff00190338819d40ce602e900088004c030a065100f581a040cae064f0332819640f86066101b480f6c15460b93017f819741ade067d0348819fc0d260687035981d7c12fe067700ac81bbc140e0235035282eb413c2018900c582ffc0ff1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6fb03368122404c70183061340796008e0d6f065e800440cc2065903408195c0c9e06650403820c40eee075b0114800640ce2067300ab8004c07be0675017480dec03ca00fd05a580c9c037206fb033b8064c091101e58023835bc197a00110330819640d020657032781994100e083103bb81cbc0cea0673004981d6c050e022501108086c0032) (ReplayFast.packedGroup 0 0x563))))
def a7 : List (Nat × Nat) := [(9,0xf80780264070013), (35,0x1f00f004c80a4026011), (139,0x17807e83e01ea08003c81d80d0058), (174,0x5501780b805a829013207d03c81d4072013), (194,0x5201b80d506782f01700b704c82200fa07903a81a00980340148060026011), (203,0x2f80fc04001fc0fa07703a01b00be03c), (204,0xd603f81840be013), (242,0xb883fc1f00f005a8264026011), (244,0xf606c035c18c09603f81840be056), (245,0x5f825c0fe07e83d81ae0b805a826411008003e01c80e206602e81140800360180084030013), (305,0x3c01c008003c81c40d006102a8134060020), (329,0x72c19e0cd), (333,0x88033411a0500180080022008), (344,0x1f00f007483981c00d406102d41520a204c824811408604001e40e206803080c0040013), (356,0xa403200d005802200a4026011), (368,0x10007f83f81f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c7062019e0cd), (383,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c40e006f83701b60da06c835c1a80d306803301960ca064031008e), (447,0x2200ec06e033c19a055028013009204501800a4040011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110329831b407920013002d8194400ea0673017481b0c03c20b31033481c6c0eb600d300c4835bc0cca064f03408195c03d6015100ac805140cce03130187819ac165a02fb020880d940df6073504d08109417ce090b033b80eb40f1207d080f5c07ac0cbe0013033a800640ce200110329831b40eb6067300f081b0c01a601890174835bc19ca067b034381a240d16020705b4819dc0b1e0ce70122809a404e6027900188026404bb003d04d7407ae0cbe0675033980784002206530069800640ce2018901748093c180e0048803ac19cc03c206c3000c819c40cca064f03408195c1b5a07ed03558199c02a20bc2802dc19d40ce601e10361800440ca600d3000c819c4031202e90672819ec0d0e068900ab80004040e002f03558018404e6005b01338010604d20021836f8006e0dea0ce68009c19d40032067100088194c18da075b0339807840d8600d300c480ba41ade0665034381a240c9e0681032b8084c044e028706d5800c4005e02690333800ec0072003d000681944124e0b270335819a4028a06f1000980f24083e039101f7819e411ca024d00d08228c0cde018f0336812bc134206fb05db80cd4139900138339800640ce200110329819d40312068703448034c04260031001c800bc001a003d06b7836ac0cce06510593819a40de20681032b819940c9e0927033580514007601e1017480a1c04d2026701148089c0442021b063681d6c0d860ce5033d8197c0092024b04988094c0cf2066f07108106c0b1e0677069d8064c149204af04d080704025606fb026e804bc176e068504dd81292002300190338819d40ce602e906b7819940c9e0681032b800440cc2001301ef800840ca207c301b4801040cba00af00638020c018a065f065d82e4c00360075033c8336c0cd60a4b03f380c5402b2074905008297c178d007586b7832ec1726065903308194406d20681032b8193c0cca07c30339800640ce20391053a81d0c12fe0677047d80564140e06bd032d4006e0cea0661032880da40cb2004706b7832ec1726065d03408195c0c9e066503e1800640ce202e90672819ec0d1a0687010b80864044a02870155801d40ebe0327020f8297c0cf203f3032d81af403e20a0d01218091c0492066f01998377415a2066703368057c169a0bfd00838006a008f001903388062c1be100418008819840042065101b481a040cae064f033281f0c002603df000c819c40cea06730174835bc01260a410531819e4008e065903978019c19b6066b052581f9c062a0159038b82804008206fa8033c1a040cae064f0332819440f860659041881cbc0eb6036901ef835bc042e021b00398335c169603f301c280eec077e065b037d81af403e2031d038b8019c069a03b7030380c5200e7068903458197c013a0c0f007080252008f00190338819d40ce602e90008819840042065101b4835bc179e0a6302d0819e41482009303408195c0c9e066503e18004c07be0ce5033d81a340d0e00d3005c803140d86065f007e80fcc06760217011280a1c05aa004701378090c049a024701248339c0cde0dcd0489837740cda0beb00af80c740cce01610088807ac0df6015103348201414a2066a8023c19e40ce6009303ad8194406d20681032b8193c0cca07c301ef800640ce202e906b780974199a0a8503fa819ac0df609270528826f406b206668010c00440cc2001301ef800640ce20675033980ba41ade0665032781a040cae015703648011c0cb208070010801cc0cba00af032f832ec17260a0105b4819dc0ebe0327033c807c403e6065b01f6806be06f2087b047d401ce00420681032b8193c0cca0047032c8201c0ce606c9000c819c402ae001103308004c07be06750174835bc01260cbd0397820c414020b3105b481ddc0cd20489003d81bec0cf20041855d82f1a00430681032b8193c0cca0047032c8201c0b7606730364800640ce20157000881984002603df033a80ba40be205fb06b7833940cf6068d033f81a1c0d160211010b80864044a0229014380aac05aa007302e281974015e00c700418171c0cbe05f3065d82e4c00ea075f0193819e4008205e705068090c049a02470124817e419ce05e5033780ccc03ca05e3033682fac02be0161030080444185e066902f581e24004201bb0402806940cd60109037d80e04152e043f01e280fa40946079101d340426163e042f03fd40086022205db033c81fdc0c0605b503408195c0c9e06650403816ac0032067100ab8177c0d9205cb03308173c0c0a0d6f0672819ec0d1a05e10343816c40d1205b303458170418b60c5901b7806bc0b6e041f052f837740bda03f302df8196c0baa066702e6807c4020e01090162827f40ba206e7037480a240bae006d0034828f40bfe038500108370c0bba05b902d780bfa03cb066f0199819cc0d92001903388055c0cca064f03408195c12ee01b5025880c7c03760805037d806940f72066a8020c19740d0206570327819940cb20807000c819c41ade068703458061c02fe018300c5837c40cce066f03368010406d20977018f81bec0702030701cd8370c0d3202db0012401d60cba0681032b8193c0cca06590403800640ce20d6f034381a2c0cee0bf3058981b3c0cd2066d003e81a6407360381055b401ce050e022901128086c0d020657032781994008e06590403819cc0d92001103308004c07be00190338819d405d20d6f0672819ec0eb60093065e820c40eee01e5033c80ac419ae00fd05a58196c0df60489037881a0c070e039f00638020c00e600750506822e404860247012481a6c13fa066f0368822ec02160dce81cfc00640ce2068d034381fd4180a0ccd033680e36031e016081c3c00640ce2067300ab800440cc2001301ef819d405d20d6f033b8168413ea0a2a8158c19e4008e0d6f065e800440cc2065903408195c0c9e06650403820c40eee072f033a819cc0126075b03648004c07be0019033880ba40d12068b032f802bc013a0c0f004a8038401be0a41020e8196c008205a1055d830140561) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64f03408195c03d6015100ac805140cce03130187819ac165a02fd001e81bec0cb60c4304d08028417ce0b39071080b9c0ced0289833a800440026005b0328801d400320671033980ba40d8601e10598819a40e36065300698062418da0d6f034381a240792065f0144819e404960cd9013480c3c05b702730158c00f400610289833a800640ce2) (ReplayFast.packedGroup 0 0x3d700d300c4835bc0cca))))
def a8 : List (Nat × Nat) := [(8,0x7c03c0132013), (9,0x2e20f807802d4052013), (13,0xe0607703a81c40da066), (16,0xe0607703a81c40da027), (32,0x38185e01f008003c81d40e206d0340160070027), (35,0x2dc1520a003c8164030013), (45,0x2e00f807800a4026011), (51,0xb8830417e0b504c81fc0f207101c80a0026010), (57,0x13605f82d81520a703f81e4072013), (58,0xb803c013009104481e4052013), (132,0x76037019e0cd042813008a006), (215,0x1dc0be05b82c015e0a904c822005c028), (242,0x16007b03c01aa0c105c02dc13208804001fc0d805802b0060026011), (245,0xff07c03c01820bc05c02d816a098048823011008003c81c40d00610148064026010), (302,0x10007f83041780b003080fc042019), (324,0x1f00f005c82d4052013), (344,0x11805082600c205801c006402c014), (365,0x17905082600c205801c006402c014), (454,0x15406a01d00c205802a814809a014), (463,0x15407e82f01700b5054826410a07902c0134068013)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x391033b800f406b60365037782fac1a7607f901198083402c60281015280544101a01e70019809bc002a06f90105c0a3413b101f3832c80f4c0eb606530339800640ce20d6f033281a1c0d12064f03408195c02ae06c9001c8280416d206770193819e403e201f3032d80fb419ae037903e781f7c000a0dc305ba827c200d7067500088194c0ce600190338831b40026010f002d802ec0cbe00c70068819640e5e03d303ad8062405d20d6f03328193c0d020657010b808a4044606790105819440fbe0c9904188335c0df6038301c28196c0e2e06bd00f880d6412c208610558819b412ca069d0035801b411fe003d0613819a4074e066b00a281e92074f030101c3c11cc06250359833a800640ce200110329831b40026065903408195c0c9e066503398043c00b600c7005d8197c01a20223033c8082c0ca207df0418808940e5e03d303ad8062405d20d6f033b8168417d6041d0192c0eec133d020b81148084c0cb2072f000c819c40ca60c6d01e981d6c031202e906b7819940cfe068703448193c0d02065700ab800e4037201bb001980684000a00030335820c41696066701c181bec0416067704b082184185e0ab10336824b40cd202db823682d6a041700190338800e40452022500c48082c17d5022381148089404260659000c819c40ca60c6d01e981d6c03120d6f033281a1c0d12064f03408195c064e0391033b800f417d600330105819440fbe0c99037d80c941835020b832c800640ce2018906b7819940c9e0681032b8055c000a0a2b05a5819a40263013f037d4043e0cb20d6f03328193c0d02065705c98077c1b660d96802dc016c00260659033a800640ce2001103298062418da06730174835bc0cca068703448193c0d0206570087804c40cf20cdb03358082c0ca207df064c820c419ae06fb01c28196c0e2e06bd06a1807c40d460a0100ac80c4c061e0301001e801ac00e200308105c04c40cf2010f002d8004c0cb20011000c819c40cea067301748055c1b5e0a01066b82f1a0263010f002d8004c0cb20675000c819c400220653063680f4c0eb60189033980ba41ade0665032781a040cae03f10098819440fbe0c99066b81bec0cb606bd0598819a4027e0be7033b820ac064e0789001e80d6c06ca0b5103d4809cc1b8e0ac8809fc0c9415690131802d819d40032067100088194c03120c6d033980ba40d0e068900ab81b2400720b310503800c40cd2067700e2809cc0b1e01b901338046e185e0b708087c004c0cb20675000c819c400220653063680f4c0eb60189033980ba41ade068703448197c05b6010e808cc09cc0061010f832f8016c00260659033a800640ce200110329831b407a6075b00c4819cc05d20d6f0672819ec0cca068703448193c0d02068b032b819e4021e065103ef820c418160c0f01228093c04a60ce7008c800f406b6036500188028404e6009b01fd8046c0cee058f03d4810740faa020b00a2819aa023700190338819d40ce602e900088194c03120267002d8004c0cb2072f063680f4c0eb60ce5033d819940c9e0681032b82f9c17ea0a4906fe81bec1576065b035e8359a023303d303ad800640ce206730174835bc072206c705f183124040d010f802d8004c0cb20675000c819c4002206530636819cc05d201570364836bc16d20831033b8163c07c1005b8009819640e5e0675000c819c400220653063680f4c0eb60189033980ba41ade0ce5033d819940d0e0689032781a040cae0213010b8086c050e0031001d800e4007a0651020f8105c072207df02d0819e41546083106d282e4c06f2038501dd80fcc04ce0269032d83334048e06bd00f880ed419d20055834d801b200270675000c819c40022065300c4831b40ce602e90672819ec01a606c300f08004c0cba0df705d582eb40482066d033b808bc0ebe005b03288015416620669026582be40f12071b02c7819e419b20a77022f8054408460666802ac19d40ce601e100088004c0cba069703618016c0ca20dad000c819c40ca60c6d00c480ba41756067703af8034c175a022f011d835bc19ca067b033281a1c0d12064f034081a2c0cae0213010c8086c050e0dab0018800bc1a1a007f01348199c007a0b270493819a40cd6014b050e8043c00aa0119020f80e440cf20ba901f680fcc199e065a808cc19d4003206710329831b4079a03588087c33940cf60673033a8004c0cba0019033880ba403c2001103298062401a60bad0117808ec0d020657002d819441ade06650109836ac0cce06970361836b40c9e06870344800c4007a0927033582874164e066900a580a1c04d20219066e82e1c1a1a02230110831b41756067703af837dc0cda067d0331819fc118a0d6302c781b7c0cf209fd00d0823940256013f0337804c40876042900878046c02310359800c819c40ca6003d033a831b40ebe00d306b781a240d16065f01f28092c00aa0679004d807ae0b1e09ae802dc00440ca606750069800640ce20189034381a240002005b003ac084c005d0013833a819cc03c206c300088194c01a6001903388062405d20d6f0672819ec0d0e0689000982cc40cd2005b032881c6c00ea01eb033c8336c19b2066b01878212c007a065b00188350c04e6033b813380bee04d206f50144c091c19cd01eb80f580a240cea001100098016c0ca20075000c819c40ce602e903618078416620669038d8194c18da075b0069806241ade0665032781a040cae033b00a880564028a0667018980c3c0cd60b2d017d800f406ca06fb06218268404e60be70133819dc199a078902c781f420677001903388194c18da075b0339807840d8600d300c480ba41ade020705b481ad40cee032701fe800ec16a2035b01b28071404e60c85017ec30bc037101eb8144819d40032067100088194c18da075b03398078401a601890174835bc0d0e0689032f807ac0cf202db812582ea41bd60269016d8107a03d70289033a800440026005b0328801d400320671033980ba40d8601e10598819a40e360653063681d6c03d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x717035e82cc40cd20223066d807c41a86066b050081bbc02a2067703338258409fe0ae503b74088e0026065903408195c0c9e0665000c819c40cea06730174800440ca60c6d00c48043c00b600d1005d8197c00d601f3032881f7c193206fb066b8196c0d7a0b310334804fc0cda03d303ad835bc0cfa0691033f81a540d2606870344819e4064e) (ReplayFast.packedGroup 1 0x16e021e005b0068802ec018e065f0035807cc0ca207df064c8365c10620cd7037d80e0c0cb6))))
def a9 : List (Nat × Nat) := [(9,0x7c03c0052013), (42,0x9702b80dc06b01f00c005e026), (45,0xf807803081820b805a82c01520a4051026012408a04001e40e206102c00a0032013), (58,0xb882600b003800c8058028008), (135,0x30416a07903881a4050013), (140,0xbc82600b0038010006402c014), (141,0x10007e833416a07c03a81840ba013), (152,0x1aa0cd06102d41520a20490228110086), (159,0x1aa0cd05a82a4110085), (245,0x7f83f41820bc058028007e021), (261,0x8483fc13c09c04902280fc07b03901a80b403a), (324,0x1c0c0fe07903b81c80e206d), (365,0x76037019e0cd0648214098006), (381,0x38185e01f008003f81e40ea07103681a00b0038), (382,0x16007e83801ba08003081600a0020), (402,0xd505f82f01700b705a829c148034), (413,0x1c0c2f00f804001fc0f207103681a00b0038), (451,0x6783341600910470230110010), (467,0x678334160091046022002000f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67703348164c16d90209800c819c40cea02e900498099c0eb603cb0008835bc0cca064f03408195c0cf209eb01f882d1c0b220643047e8161c0b0a035701b08210c0a3a090903d48321c0e6e09b905b14081e050e02290109800440032067101b7829e4007e0a6f033b819e405c60be680f9c1d6c0d92001903388055c0cea0093017480a1c042a02110008819940c9e0681032b8201c0f7a000903338015c030e069903548099c00260a79033b826e417cd01b78364800640ce20157033a8024c05d2028701148087404220011033082f74007e00f3033b803c40f0a076303568004c01fa02670134806e403760ccd015c83142002b06750049800640ce202e90143808940436001106b7819940d12064f034081a2c0cae065f0498819bc002a03d503ad807bc02ae01b7032c832f4100e051f029281414106209f503338303c179a0187004d8092c0cf203fb0028407be07aa00190338819940c9e0681032b819440f86036903db828fc0962066705fe8079e13be066880dbc00540eb603d5032f819d401260019033880ba4050e021b0008835bc02ae01b701348092c0cf2059107108107413ea0b3900288075e0a26065a80dbc00640ce2067501748024c0cbe001501ea81d6c0d860157009580a1c1262066f010d8084400220d6f03328193c0d02065700c38060c03160667033681edc171e01b501b481bec0e6a085704af81a14004a0dc300ac819e41b4a0ceb020e814940a4e0a7e80acc35bc0b220e21020e82ce41276065a8095c0a1c042a0211033a800640ce20665032781a040cae07c3040381ef400120667002b8061c0d520269000982dec0496037b033c400560cea00930143800640ce202e9032f824c40cde021b03328193c0d0206570330833ac0cf20015032881f0c19de012b032c832c407ae06fb018e8244a02570661000c819c40cea065f010d833ac0cf200150328833bc0d0206570327819940f860093014380ba41262066f01128088400220049059c8196c18820a470241811e408fe06670335819a4030e0b5505fe80c840962054301a580cc4065a06fb039a81c5c135600e7033b81d8c112a08ca8073c19a4003206710672819ec03260a49004bc04ac10d50015833081b1c0cea00930143800640ce202e90498819bc043a001100ab800fc17ba0b790412819dc01b600d702c68196c0a26005100c1800540cda005b86028196200a30287000c819c40cea09310337808a404d201bb0027c1374145d00158108819840d8e001903388055c007e02e9010e803c40d5a001304128035c0d4e06af035982f740cee0b79004980864030e01830333819b406420c0501a38324c036d001383328193c0d02065703e18201c00460009032c400460cea00190338835bc0cca064f03408195c0ce600110329831b400260659002780f34002a0b9300ef836cc108100158009819640cea00190338800440ca60c6d002780f34002a005b032e8031c031206730174833940cf60665034381a240c9e0681032b837dc17560bad0336819dc045e024103af807cc0cf20cdb0335801440ca207df004b800c40112027305c1837d2012f00510328800640ce20c6d033980ba41ade0ce5033d819940c9e0681032b800ec007a041f03f380fb402b2065b035e829da00a300190338819cc05d20ce5033d8055c0d920a768027c00540cea001103298016c0cba00c70009819640032067100c4819cc05d20d6f0672819ec0cca068703448193c0d02068b032b8197c03ce065103ef8081c172601df03338013c049600e7001e800c4011200a105c181eb419ba0bcd004b80264045e0b2301cb8014414ee066b03a28196c02b2084a8073c1a040cb206570327819940ca207df0339800640ce20d6f04938305c1846066b0334807bc0de20209058082e0c0cb600a7057582f340df600e3839880e5a009f067300ef8199c03ae0b930340819640cae064f0332819440fbe065f032981974018e001903388062418da06550348819fc0d260687034481a2c0cf2021700188022401420d9d03d680964179a0097004c8014407f6004f00738038a042f0681032b8193c0cca065103ef81974018e00190338831b40ce602e906b781a1c0d16003b001e8249c182e0c230335819a40de20b01032d82714041b067706fc82fca040f06810009819640cae064f03328079c0ca207df032f800540cea001103298016c0cba00c7000c819c403120c6d033980ba41ade0ce5033d81a1c0d120df705d582eb40cda022f0120807cc0cf2024b0134809cc04ee003105c183374007a020d01b3829da03e7067703af8194c0ce60019033881a1c0d12058f057c819a4166206c7035e82e0c0cb6008901588271203cf0015033a800440ca6005b032e8031c00260659000c819c403120c6d033980ba41ade0ce5033d81a1c0d12068b00ab81b241c0a003906d78199c006201c5004480284037207ad066e808d4045e0241010382c340cee0a77012c81d7c185e067905e6823dc00d7074701cb400560cea001103298016c0cba00c70009819640032067100c4831b40ce602e906b7833940cf60665034381a240c9e068103458195c04260217010c80a1c00620b8303d6800ec0072003d011a808bc04760651033b81f7c0ebe001501e6821040722041f05c9819e407da03f301348196c048e01f104fe81a6c00da006901c280e6c0e8a073104ff8014e05ee06fa800ac1a0400260659032b8193c0cca00190338800440ca6067500c481a1c0d12005b032e8031c04260031001c819440fbe068b010c81eb40482023b0117808d41746066d001e800ec1706002f01438086c042e0c6d033980ba40cfa0655033f8197c00d6026905e68025c013201d700ef80144002a00530027401ae0cee075f0328835bc19ca067b03328193c0d02065701258093c0cf209fd02c782714083609af032d80fe407d601e7034d8248c00d204cd05218292c1761005b8009819640cea00190338800440ca601890636819cc05d20d6f03328193c0d02065701e981cbc00b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f38143800640ce2067501748024c002a0681032b8193c0cca01b7032881f0c01fa026701e58089c17ce0bf5011b8373405b901b7800a80f2c0cca064f03408195c036e02070403807cc0cb10207800a806dc0eb6001903388055c07960675004980ba4050e02290008803f404ce020700dc806ec041208e50337837340cda0be70496808fc0322) (ReplayFast.packedGroup 1 0x20784548081c11a20bfd0104c1c64110a06668103c00640ce20c570453819540cae0ad1026680cac1241))))
def a10 : List (Nat × Nat) := [(8,0x3e01e0013), (9,0x11004c82240a0030010004c02200c), (10,0x17107c02d816a09903880e0030013), (39,0x10007f83b81ae0be03c81dc0be037), (40,0x2e210007f83e01dc0be04001a00b005001c00dc040013), (41,0x610288124091047822810800f), (45,0x3f41aa0b504c80d0050013), (53,0x3b41d00b00548298110028), (75,0xa603300d605c028013c09a044), (113,0x3a01600a9053022010a028), (115,0x2980cc03e81e40ea066028013c088013), (149,0x5c41f00bc05c0264112080034014007003701800a4026011), (172,0x9b03fc1e20c105e02e016c0aa04700e0052013), (219,0x17107c02d413207101c0060026011), (235,0xff07883bc05c013), (243,0x3c41400910440130026010), (247,0x154078835c1820b504c8060026010), (249,0x2e20f805a828013207d03880e0030013), (259,0xc1c15408003f41e80f107603801ba0cc05e02e016e0a004c824411007c030817009a0410108060026010), (260,0x78828013a0910440120026010), (262,0x1f80b403c818409a03801a80c8028013)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xceb05204069e0eb603d5032f835bc0d12068b02c88298c084200e50075c388407ea009b032c8303410610051803381d6c07aa065f010d819d40032067106b7803ac00a202eb016f80bb4041206788028c069c0cbe006701ea81d6c01d6021300db80a1c044e0225010d800440cea00190338835bc0cca0689032781a040d1606570028819e41b4a0ceb01588092c083a0269004c809ac0b260c7d006f819dc0cce065b05f5808dc046a04b504b6401460cbe006701ea81d6c01d6021b0008835bc0b2200510104c10741c4206590716820c200a30067000c819c407aa0d6f03ad800440b2209f500d38197c01d60015010d81a240d160657010481964197a08310397813cc1726050506078318c0cce009b01c78054c07f6051300284082600220591032f808a404360675000c819c41ade0e21059c8196c0a26020905c982f540a5a07e1033b81e1c02b60a2b033440826050e0675000c819c4126202690028819bc145e0147026b819aa034f065f003380f540eb600eb0109806dc043602110008819d40032067103328193c0d02065700c3805fc0306018b0333819bc0cda07b70190806d406d2095b037d81cd4158a085704af819a40d0a014d009581b04004a0dc300ac819e41b4a024b06ab80114009601aa8095c19940c9e0681032b82a1c0cb100eb810a808440cea00190338835bc0cca064f03408195c0f86080703de819640cce06c100048078c02a60057009581aa405da09f500114019e0cbe0015010d819d4003206710330831b405d600b50675819e400ce065106778069c0412076303b0819dc13da00a900f181afc01d5020980d3800540cbe06750330802d404360ceb033c8019c0d0206570327819940ca207c3000c819c419de019100088277c05d60c6d0143835bc0412067702c68088c047f0b9305cd832f204470011033b81e140cea00190338819940c9e0681032b824c404ce066f066681edc1226057304fb812c406320221861781342041301a7000a8197c0cea0661005a8086c19d60679003381a040cae064f0332819440f8600190338833bc0322001104ef819a405d60c6d015580894043a0d6f005482fac0d9a0193037981afc1672032105688246c134600eb032d8307c17aa0bf304014069e002a065f033a81984016a021b0675819e400ce0681032b8193c0cca065103e1800640ce20cef00c88004413be06690175831b4050e022701128088407ae0329032c801241672065b05238120c091604790333819ac03c60b5505fe8353c09620835019880cb40df60979038b8041401ce067703c281d8c112a0c8680c8c194400220675000c819c4030e02090566403d60e3208848033c19d40cc200b5000c819c405d6021d0008835bc0d8a003f05ee820940cee0c1f006b816340cb608510619824d40a260b9303338056c030e0050800ac089c044a021b0008819d41ade0665032781a040cae001501ec806440ca207c3007a81d6c06d201a7007e807c40cf202b100f78034401a60067020f407c60b220ad280d3c19d40cbe00b5011f403d60d0206570327819940322065103e18005407b200190338819d405d202290112800441ade066106368033401820d8d005a819640a420505032f81cbc0cce0c99007e82a6c02a206fb00d38293401ea01b9033b830bc18dd0191800a80f640cea0093000c819c405d20229010f8086c0422001106b7819940cfe064f03408195c02ae06c90111819840eb6023f04f5819e4032201890069800ac005a060d032c832f4037201bb055e8201c0a4205050314806840cd20ca70333819ac0df60109008f406460022022303308005407b2075b06b78086c047e09eb033c82c3c0032067100ab819d405d202290113808940cca068d033f81a1c0c9e0681032b807c401fa02b106e6819b417d6067702c981e1414d60417020e806e40376092d01b080da407d203ed00c8806940342066903918196c0aee057305a9819ac08e2045102b3814f402be0109040780b56160e06fa8158c00640ce2068d034482fb203e30011011181984002a03d903ad835bc0436023f04f5819e4161e06c9000c819c402ae0675004980ba40452021f0108819940c9e0681032b81f0c100e07bd032c8199c001201870090807c413e20abd00dd8370c027a066900ce806940cd6047103378110408d20a5b022880a36082e041d012cc0d84132d01f1833a8024c0032067100ab81a040cae064f033281ef40cce0187010f8201c0cb2000900908004404460661000a80f640eb60d6f010d808fc13d60679017480b54050e02250672819ec06de0a79020f8231c0cee03f3032d82fac03e203210538837b40cdd023f833081d6c07b20011033a835bc0cca0689032781a040d160657032f802e4013a0659065e8201c0a4a0831020e8303c00e6009501fd819e20447001903388055c002a03d9033a80ba4045202250008835bc0cca067f032781a040cae00cd0060800fc1b1a00b5032c814840a4a065f040381cbc01fa0ca700dc81bec063a0c1b033b81d8c10c60c2f01cf8284c0aee0b1f00f9c1df40e990015833a8024c00320671017480a1c0426001106b7819940c9e0681032b8005418da0189030f8188c07aa075b0133818ac036e065103e180da41776041f05318164c0a4e0679033b80c3c1752094f05f3406de00220675000c819c41ade003905e982e240cb20cbd02828199a002b06750049800640ce202e901438089400220d6f03328193c0d020657000a806dc0ca207c3007e809a4044601ef01b4819bc03e60249033b80ff40cf10223833a8024c050e0019033880ba4002a0681032b8193c0cca01b7032881f0c01fa0269013380f2c0452022500088198419de09df03348052c03e6067703c281d8c199a02170337809240cf208f7010380bf2042f03cb000c819c40cca064f03408195c1b9a0a4505fe8199a040f067703c2819440d0206570327819940f8609df0334800640ce20663034a81a4c11ee058d0617815ec13ee05650458822bc115a08b3045a822ac040d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x225010d800440cea00190338835bc0cca0689032781a040d160657032f8019c07aa075b0028802d40172009d032c832f4100e072f05c9814141062066706078061c012a02dd033c80b7c00e6026f020e8057405c70593033b40b760b22020981fd8107200a30067010d800440cea0d6f03328193c0d0206570028819440f86036900d3819e41b4a) (ReplayFast.packedGroup 1 0x21b86668256404ce0b930296405760032067106b78260c0372066b00ad824da00cf00190338819940c9e0681032b81ef400260153033340146050e))))
def a11 : List (Nat × Nat) := [(10,0x2e20f805a82640e2013), (40,0x2e20f805b02d4132013), (51,0x880264112030010004c02200c), (117,0x13607f830417e0b605a822007c03801b80c802c013), (122,0x3c41920a004e8244110010), (149,0x1e20c905c0290050013), (174,0x5801fe0fd07882000e005c02c0080026011), (200,0x7c028011007002c80e0026010), (211,0x4d81fe0f106082d816a0a004c8220070013), (219,0x8c03e016a09901c0064026011), (248,0x3fc1e20c105b82d41600a0), (249,0x3ec1d80eb05e02c014808c), (259,0x5501fe0f407882f01700b705002640f80410108060026010), (260,0x8003fc1820bc05c02c008003f), (267,0x2a80d705b82d41400990440134030013), (269,0x5e02000ff07e83e01ea0f1076030816a0b005102000f80790380160070013), (272,0x7e83801ba0da06a0330138061), (273,0x2f010007c03301780b805a828013208804001f00d005801c00dc030013), (287,0x10005a82c014009903c81a4026010), (300,0xda06082fc16e0a104f026412408a), (326,0x8003681820bc05c02dc16009e04c8248114040), (344,0x2ac0d603f81e40b0013), (362,0x1e40f1077839019e0c20510248114084), (366,0x7f83c41820bc05c02c008003f), (369,0x10107883040f8013)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3d01b7829e414d20d36810bc19d400320671033780ac4050608e4808dc19d40d0206570327819940f860807032881964001207bd03338078c0032067100a9801440eb60187036080044007e011101338046c0cee059303c2833340ae60c2f010ac06e4027b01c300e3822020237009f03408195c0c9e066503de8199c0cea0807032c8078c0f8606510004800640ce20153001f80444023606790472819bc0666018701348093404960267002881d6c07aa06c1069e82f9c17ea0dfd053481bec0812070d01e14046e0d0206570327819940f860807032881964001207bd0333819d403c6001903388054c007e0111004f801440eb603d500c3800441ade01f101ab80d84067e033d009e800640ce20b4700088164407e20675013381d6c0cca064f03408195c17ce0bf504cd822741bfa03a101d181cdc0df60723048481c341446064101e14027e0cea0681032b8193c0cca07c30403819440cb2000903de8199c03c6001903388054c00a2075b01ea81b041ade011b017580b7c05da02e5033c827d4083a007b0710819a4013e0a9c808dc197c0cea0681032b8193c0cca07c30403819440cb2000903de8199c03c6001903388054c00a2075b01ea8061c00220d6f008d80854022202690125819e40b220811016e8369a042b065f033a835bc06de037b020f819e41aca0da4808dc19d40d0206570327819940f860807032881964001207bd03338078c0032067100a9801440eb603d500c381b0400220d6f001f837ac0cf2059101a18108406ae0361019f804440236013d864b819da0237067501338197c0eb606590008800640ce20665032781a040cae0be705fa837f4113a06fb039e81a640e120ae9005180562022306c1013a809c4110100518328819640d82001903388198405d6003f05ab4005600220675000c819c41ade0665034681a1c0c9e0681032b8089404520015002880f2c042e075b009e803f4042a028704f582c3c0cf202df008d819dc0b26078505358107417be03e901b081c8c12ce09f70336814f4199a015f00b080444185e066902bb8238c142e015b0238830ac0375011b833a8089c00a2013d007e80044042e03cb03ad835bc050e09eb033c80ac400320671016f80854023602290112819940c9e0681032b82fac06420dcd00da8034c0cb20cbd0653814140df60667010d82a42050f0215008d819d400a2013d007e8085c0eb603cb011480894002200190338835bc0cca064f03408195c05d600d1001f8033401820d8d032c82a6c194e072f0279813ec0a0a06fb033380c7402a603b700dc80e8c077a021b04eb80d340cee035701b081054185e021f8470815da042b06750028804f401fa021703ad80f2c045202270112800440032067106b78194406d209df00f8819a40cf202df0158807bc033e066b00a080684037601c1001d8064c05c6041680cfc19441ade0665032781a040cae0816808dc19d400a2013d007e8085c0eb603cb000a80a1c044e02250109800440032067106b781a340d0e064f0340806dc023609eb0587819e405be02b106e6819b417d6067702c981e14083a0bdf01f480d840e4609f706668099c02c20b93063e8063c108e0667023d819a20237021300db819d400a2013d007e8085c0eb603cb000a80a1c045202270112800440032067106b7819940c9e0681032b80bac007e019f033c80ac406660dcd033682fac0cee0593008d8199c096a0349018e81bec042a0b9304238056c08f60d00810ac00440f0a0675000c819c404ce0bc905a98069404230c2f00df4046e00220217000c819c4044a06750028804f401fa03cb0109806dc044e019f033c80ac41b9a0beb033b8164c007e02eb0143808a41ade0c7d00a982ff404ce01b9008d819a2033f00190338800fc0cea02eb0109806dc00a2013d007e8085c0eb603cb000a80a1c045202250008835bc0cca064f03408195c0b22015d05f5837340cde0add033581444033e0667053982c4406c5019f8008800640ce2003f0114819d405d6005101e5804f4042601b70112803f4050e0015010b81d6c02ba0beb06e6819bc15ba066b02888089c0562059101f8835bc18fa015305a3806ec033e0584809ec085c0eb6005101e5808a4044e0225010f8085404220011033a800640ce20d6f03328193c0d02065703e18201c0f7a0651032c8199c02a606c100048078c030e0121008f834f406520685035481a0c00ae0669006681e1c13d60679016f80ac406660359033b8164c14d6099500dc806ec13e2066d0617804f406fe066a81acc19a40ca20019033882fac14d2042d01b7806e4037609f100ca804f41805032983408195c0c9e06650403819640cea07bd03338078c0032067103e18194402a606c100c3834f40012021703ad801440796022701128084400220067054780dbc14f2037b033b819e405570beb068a80ac2042f005101e580aac045202250008819d40032067106b7819940c9e0681032b8198418da02eb010b8033401820d8d032c81414100e0667007e82a6c194e06fb018e80ca40cee0beb03668086c156a066900a4828ac0de60d7f04d180d34068f03bd03e240ca60c9e0665032b81a0400a2067503308085c019a0011032c8201c194e06fb018e835bc153600fd06c6814140cce072f0060800640ce20c6d01e5808940cfe0763052b80e7c15da0aab058f831ec15bd02f7833b81e140cca0657049f40b5e123e0576810dc00640ce20beb00c980b5a042f0675000c819c418da0661002880054044e02250008835bc0cca064f03408195c0436065103e1833bc01fa09df03348085c043a0d4f0625408760ca20667007a8278a04370675000c819c40cc202eb063680144079600150143808a4044e021d0108800441ade0665032781a040cae06c5001f82f7416f200f10079819dc0d6606ad05958019c01fa015d033c80ac401b200dd06e68196c19120b93063e8199c148a09c7064e819ac15ba0d2880aec00440cee0785033a800640ce20d6f03328195c0b1a015d06178086c11ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f03ad835bc023609eb033c8061c0436011101348093411ca0267010b80ccc161e06c1069e82f9c17ea02370190812c414d20dfd03e280d840df603a1039181c3c044b049102534086e013e0681032b8193c0cca07bd0333819d4100e065900f1800640ce20187000881f0c0ca2000900a98014407aa075b06b78046c13d60679010b80ccc0d82) (ReplayFast.packedGroup 0 0x2278327819940f860807032881964001207bd03338078c0032067100a98014407aa))))
def a12 : List (Nat × Nat) := [(10,0x17107c02d4132013), (40,0x6002a01200790340140026008), (79,0x3e016c0b504c8224070013), (136,0x2f20a804801a00a00380148080022008), (141,0x7c02d41320890400104070013), (158,0x58415009003401400700300148080022008), (174,0x2f016007f83e01780b504001f00e005801c0080026011), (207,0x1e20cf0500220026010), (264,0x16007e83801ba08003081780b0020), (266,0x38015009004001a00c205c02c01400700300148080022008), (267,0x7c035810007f0340160070013), (269,0x7c02d413208904000e0042013), (270,0xf105002200e004801c0060026010), (271,0x4001fa0ec07303901b80c205e02cc14409e04e024811407c), (274,0x7b036c1b00d706a831812c056), (275,0x7c03c416a0a204c824811208003e81e4070013), (341,0x2ac15405c02dc16a0a004c81fc0fa0790308160030013), (363,0x4001fe0fd07603981c80dc06102f014407c), (379,0x7f83c41cc0e406e02f00f8013), (419,0x7a02e016e0b5053825c128034), (428,0x5802a8110076035c1820b805a826412c09004602000fa07902c01400980470228060026008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x190338819d402760661035f8039c0cbe00b50556805a417d6032100808004405d60d91033c833f40cb6051306368027c0cca064f03408195c066204b9041a80d1407ae035901c1827040df60715017a832ba070700190338819d402760661035f8039c0cbe00b50556805a417d60331025c809ec039a02eb067e83644013e001101c182b741262066b05c9811d410ba0b77033440e0e0cde01a9000e40d66066200190338819d402760661035f8039c0cbe00b50556805a417d601cd036680bac013e001106b7831f402a600070413828ac00a2034180ca819a4067b071b043740cc600320671033a804ec0cc206bf00738197c016a0aad00b482fac06420129013d807340d9a02eb004f835bc0cce0c7d00a981fc416aa093101648209c145602370337806540cd202ab8258804d6085a04988073c04ec0cc20675032f802d4003206710175831b4013e001106b7835fc007e065104ef819a401ce0659065e80f5c172605050054837ac0cce0677033c804d40ec6058d05fe80a04044500e7800c819c40022009f0330800fc1afe019f03358194413be066900a0804ec0cea065f005a80bac1ade0ce5033d81afc01ce027f063e804d40cda0bfd00c78040c02ce028100b68012404d2026704358091404720d74813fc00640ce20011004f81984007e0d7f00cf819ac0ca209df0334805040cea02eb0636800541ade020f833380874090600930378832dc041d0135833b814fc0ec6001103c28027c0cc200190338800fc1afe019f03358194402760675032f802d405d60c6d06b7831f41bd60679047b81334191e0135013ec12c417b100e7833081afc00320671001f800441afe009f03288277c0cd2013b033a8197c016a02eb036681bcc1b820679007382f9c16ba013782c682e6a01cf0661000c819c4007e065106bf819d40cbe00b506368027c00220665032781a040cae00e7025c82704090609d48073c0044013e0661000c819c4007e0d7f00cf819ac02760675032f802d405d60d6f0333831f401ce013583378353c0227028305794039e0cea0d6f004f8199c18fa0321000c819c40cc202eb032f802d40d9a0dc1033c800fc00220d7f03288277c0cd2019300cf819ac0282013b0636819940c9e0681032b812c41226083501eb80cc4065a0cf1037d8196c0e6a09790289810cc04fa02690133804d4049e076103ab8039c0e460137026981244024601130416409f60cce00190338819a402820285013e809fc038201ad84e18048a026b0675000c819c40cc202eb032f802d40d9a0dc1033c819a403260141034081a2c0cae0269013382fd4176a024f011b80ecc01ce07ff00e8804d40382091b026e8036c0b05013b8008819d40032067106b78061c0cce013b032c814141979013b804f819840cea065f005a800640ce201870333805fc0cde0183033680c84055602eb0008819940c9e0681032b81afc1b220cfd032d804ec0ca20cef0622404ee00220679032d8144c013e00190338819d4030e017f03378060c0cda01a9033380c84055606610175819940c9e0681032b804ec193a001d033b81e140ec6058d029f823540ae6056102b28157c099a0923047581cb409b60b3504d6406a60cce0665032781a040cae047b06e9400760cd20683000e404ee0cf2009f000c819c40cea01870333805fc0cde0183033680c840556018b033080bac18da001103328193c0d020657041a823d4065a06fb039a82704158a095f03a481a140e3a0bb3000ec00640ce2066900a6819e40cde0661032681a440cfe069505ee81b34032606f3007c804d412de012f0012813741b86013b00d4806b4003902ab833a800640ce20c6d0330819940c9e0681032b835fc007e08f50328827040df5009f8008819d40032067106b7819940c9e0681032b81f0c100e07bd0328819640cce06c100048078c030e0153002880f540eb6009f005c803340cbe09eb0587819e405be02ab019e819dc0b260785020e82f7c07d203ed01b081c8c0cb6096704fb821240cda0b4f029e819ac0cd204710228829640f260701040540cf60cea0019033881a040cae064f033281ef40cce018703e18194402a60011040381964001201e3002880f54013e00b9032f81d6c1ade00cd04f5819e40556038f016f82c3c0d820d3d0516819a40f0e02ed0190827cc05220341019e80e0c050a0271013e80a0400460c7f009081a1406b1038f800c819c405be066f067a80ac2070b01d500dd40e0e00220675000c819c40ca20a2d033481e1c05be065f032781a040652026f01268092406f203e901f681c8c0cb604910424812a4094e0445033540de60cd2065f03328193c0d02065701e380f0c0742070d039181bec09860491037e81c0406cf04a9019fc1d9c08c10329832781a04046e023304cd80e84160a07228148c00441ade09eb033c819d4083e03f3053880ac4050602908176c00640ce2066d0119835b205570011033a81a040cae064f033281f0c100e0651032c800240f7a066700f1800640ce20153002880f54013e00b9032f81d6c1ade00cd04f5819e4030e06c1069e80dbc14f20677017680a04050602aa8176c19d40d020657032781994100e0659004f802e40cbe07c30328800240f7a066700f1800640ce20153002880f541ade00cd03ad80dbc083e03f30008829e40cee09eb033c80b7c030e06c1069e819f40d22067f034980a4406660a69033682fac0ff2023300e980a94038202e3840680b46055e026e8148c00640ce20675033c80b7c0cde02b101248067403aa02d10137809660382011b814880b1a013f067503408195c0c9e066503e18201c0ca20659000481ef40cce01e3000c819c402a6005103ad80f5400220d6f004f8046c044f02eb016f8086e13d60678808dc027c0cea0681032b8193c0cca07c30403819440cb2000903de8199c03c6001903388054c00a2075b01ea8061c00220d6f008d82c3c0436011101338089c0cee059303c283334083a0bdf04fb80962050f036103914089e0022067503408195c044d) (ReplayFast.packedGroup 2 0x66101758039c0cbe00b5035f833f41b22013b004f800441ade06cd05568073404f600f900b482fac068a0c9d032880e0c06620c7d00a980d6416f609310413828ac0c7a0685043780072068b0661035f8039c0cea065f005a82ab4039a0019033880bac19fa065b009d8027c00220665032781a040cae034503288277c148e06690245828aa068b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65f005a836440cf2001103c281d8c0a7e08f7061781afc19fa065b06b782f540276082700dc81a9c0d9601c700e680a14180a00f30198c325404d100f9833a800640ce2) (ReplayFast.packedGroup 0 0xd160ce20675033080bac01ce))))
def a13 : List (Nat × Nat) := [(14,0xcc060024010007e03e81580700300170080026011), (79,0xf805a8264112013), (115,0x3e01800b605a8264042013), (124,0x7c030016c0b504c81f4052013), (137,0x15707c02000f206802b8124070037), (141,0x2fc0fe04001fc0fa07603a81780ba03e), (154,0x7a03701b00d506682500a8045), (155,0xff07e83c414007903480a4026010), (157,0x3e01800b605a82640b2013), (212,0xf106b835419a0b504c8220090013), (214,0x14c0a4033019006802f81700b00500278134092044), (263,0x2e00f105a82c0140099048822010007902801340900380180060026010), (269,0xf106082f01700b705801f8080013), (275,0x1e20c105e02e016e0b004081e40c2013), (300,0x2fc16007f038010007f03e81d80ea06102f01600a003e), (318,0x6b835416a0a004f8264110018), (319,0xf806002d413204801c00c0042013), (323,0x6d03041740a104f026412408a), (328,0x7c03541820bc05c02dc14009904a01f40d00580280100030013), (341,0xf406e035c1aa0cd04c82500a8045), (360,0x2f00f804001fc0f607903a01a00be058), (369,0x17c0bc03f01f008003f81f40f2074034017c0b8058), (374,0x6a02000fa0790280124040013), (404,0x1b00d706a83341700b705a827813809403e81e40ea013), (408,0x2f012807c02a0100079034016007e03801b80c0052024), (414,0x3c41b80d5066832412204c), (415,0x76037c1b80db066831011804c), (416,0xf106a832412207d0308174098013), (418,0x7e83e01c00d506002d816a09903e0140052013), (435,0xf607603701b60d806b834819a0c404b02300ac04c), (444,0x7b03b01b00d706a82f81700b504f027012c08902b013006c013), (450,0xab838010006102f01600a0020), (455,0x3580fe07902c0140040013)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x669033580504041e001903388050401fa03cb05a7837340cde0d4f00ea824ba01e30661000c819c400af06cd00c98209a00a300e7033a81984019a009f000e803f4079600190338831b400220d6f03328193c0d020657007c819dc0f0a005103338015c19de04830522803c4172601e104a9819e4071e014d00a3819a418ee066a802bc01440cce00570336803e40cee00e7033a81984019a06bf004f8007401fa03cb000c819c418da001103328193c0d020657007982e4c03c2016b019982914096a09c7069480d240cd60319018e8051c1a3e0375037d8196c0e56030381c48269202d7001103c2819d400320671033080bac1ade066f00b5819e4071e024900ce8056c028e052b03358263c1b41016b8330800440cea001906b7830cc1a4a065a8079c01440cce0057007c8039c0cea0661006681afc003a0019033880bac18da009f0008819940c9e0681032b803c41a52016b00a68056c028e01570334819ac038e0ac5033c81bec11ca0cd3013d8196c01ba00f280b5c03c400a20667002b803e40cee07630073819d40cc200cd004f8007401fa0019033880bac00220665032781a040cae016b023d82b140df60ca900e3819e405e708e5013fc0674040f028500dd4071e0cee078506b7819940cae058d04a9805b61c72052880b5c19b40022067703c2819d4003206710334825341286018f0666819e411ee058d009cc1c9c11a100f180288199c01f20677033a81984019a009f000e803f407960019033880bac18da001106b7819940c9e0681032b82914042e067900788056c028e0157049b819aa01e30675004f8007401fa06610066800640ce202eb03408195c0cca005103338193c07960c6d05228085c0cf2066f007c819dc0ec6001103c28039c0d7e0139056281bec065e0ca101a680c64190e03ff00b58071c039a028500788328c0d4e0ca480b5c00440cea0019033882b740376066b026f81444027703030504404e601f206770008819d4013e001d007e81984019a0019033880bac0d0206570332801440cce064f01e5831b4148a0217033c816340d7e00e7002b819b416ca076303c2819a4129a018f0666823440fea0319037d804a6065e034c8028c015c002200f9033b81e1401ce0675033080334013e001d007e80f2c003206710175831b41ade0665032781a040cae0c7d05a7819a400a20cef023f8347402520a4502268184c042e0953033c404a600a20011000c8015c0cea0671033080bac013e001d007e8039c169e0669023f8033419de0d6f038d80c5c0d7e066d063e82d9402a600f9033b81d8c07960c6d000a819940c9e0681032b827e414ae0319037d80bcc19060c8a8028c19d40cc206bf0073800640ce202eb004f8007401fa00570336835bc18fa0b6500038054c01f2067703b180334079600110672819ec0cca064f03408195c16de08330028808b4199a023901348218c10d207f5037d80e04137e04fb0279822dc18ce0247033c4015e01ce0675033080334003a03cb000c819c418da009f03328193c0d0206570190804a401f20677029f800740796009f033a800640ce20c6d06e681d8c00220785007381984019a06bf007e80bac1ade0c7d00a98001c042e0679047b830bc104e01b9035381b2c038e0c05002b403e601ce06750330803340d7e009f000e803f4079600190338831b40cca064f03408195c1a420321007c804a60cce04b9058882f44069206fb064e80cac0e6a010384af81c9406e900f9800e80f2c013e0675000c819c418da0661035f803f4019a0d2106e6819bc01ce0aad0094809ec039a02eb06b7831f402a6000701348099c17ea01bb00b7808dc172201208073c19d40cc200cd035f8027c003a00fd01e5800640ce202eb0636800441ade0665032781a040cae0d7f001f809fc033e0651063e819ac13be0c2d03348039c0cda0bfd00c78040c03a6016b00b6805f410d601c106a7804e4148a01228073c0044013e0661000c819c4007e0d7f00cf819ac1ade065106168277c0cd200e7033b81d8c0cea0c7d000e803f4079602eb0636837340a7e021706a7819e402fa02068073c19d41ade009f063e8007401fa03cb000c819c40cc202eb063682f9c03260dcd03378353c03360cd0800ec19d400320671033080bac013e001106b7819940cae065f005a804ec01ce00f9032c832f407ae072f027982e4c09f6039b06f58303c1816067906088094c01b600d7032d8144c003a067702c68042e123e0588800ec198401ce0675032f802d4003206710636803e40cb203d7004f804ec05d60d6f065e82e4c0e5e039b0605809440cde064f03328195c0d020c0f06088035c0cb60abb037d80c7412260c9d032881b14002205050333837ac1bc6013f000e403e601ce013b0330819d40cbe00b5000c819c405d6009f0008819940c9e0681032b81afc19fa065b01a2803e40ca20cef04ef8291c0cd2048305a78199a01f303450336819d400320671033080bac01ce065f005a81afc19fa065b06c8819e41ade00f9033b82f540022058d03b181e140a26013b000a819940cae03530333830cc02ae010b023d814bc09f204f1048f80bdc0757057b01cfc30bc07070ccd0097c25140371010b800c819c402ae0661035f819d40cbe00b50175833940cf6066904b48063c0d060d9f0378824b4129a010b00e580744045a0049009780d660dca09fc81a9c0d1401f2067703b1819d400320671033080bac01ce065f005a81afc19fa065b06c8819e40276009f0008835bc0cca068f032781a040cae0b4f033480d6419de047f038d80c5c147602f9037d8323c063a04cf01a940d66000e001903388054c0cea0661035f8039c05d6013b032f802d419fa065b06c8819e41ade00f9033b82f54068a066d05b2800440b1a076303c281a040d16065705b780144199a03d7039782002068b0675000c819c40cc202eb00738197c016a0d91033c8004401f2067702c681d8c0f0a0c6d04ca814fc0cd208f7026680d14029a014900a5827b2068b00f9033b800640689) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd01e5800640ce206610175831b41b9a053f010b8376a01cf0011000a819641ade0cbd02828199c0032067100a981984007e009f000e8335c0cb606b90327819940cae0681065381bec17260675007e80bac1bc600f10028c04fc0cd10015800e819d400320671033080bac18da009f000a800441ade06bf00668039c00a2065106778277c033e) (ReplayFast.packedGroup 1 0xf38079819b4169e0b65058f82bb4157e0ccd0436831ea01e7067703b1800540cb2001106b7832f409e60b93033a8027c003a))))
def a14 : List (Nat × Nat) := [(10,0x1f00c005a8264052013), (14,0x1f00c005b02d4132013), (40,0x35416a0a90440214098013), (43,0x70030010007d03081600a004d02080e0060020), (115,0x7c030016a09903e80e0026011), (120,0x18008003e81600a004d01c00c0040013), (121,0xfd07c03801840c005e02dc16a0a90520288132094049022810a08003e01e40d006102c01240820380180080026006), (129,0x7003541920c0052028413c099048022010a020), (133,0x4001fe0fd07b03b81cc0e406102f814407e), (148,0x5c02dc14009904a022010e018), (151,0x7c038010007903a01a00c205c02c0140070020), (156,0x8003f41e80ec07003741a80cc05e02840f805c), (157,0x77037819e0cd063027c10e04e), (182,0x2000ff07e83c41d80e906803241840b505802880f8070), (227,0x7f83c41a00c905a81f00e0013), (259,0xbc838010006102f01600a0020), (319,0x17907002000fe06102c015c0a0020), (377,0x7c038010007f03c81a00c205802b8140070020), (385,0x35c1920b70578238110087), (428,0xe0607203781980c804b), (449,0xfd07c03d41c008003c81a00c205c02c0140070020), (463,0xfd07c03d41c00dd04001e40d006102c0140070020), (469,0x10007e83e81f00ec070037417808003e01e40d006102c0140070020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x675000c819c41ade0665032b80bac0d8a015903368073c0cee059303c28076402b6015700a9814a416be0a17033382e4c09f2094b06f5819e203b30011033b81e14002a0593033a800640ce202eb00548197c0eb601d90151819e419d6024b0195c072c04f2026b00dc80c66185e0b528151c005406c203570008819dc0f0a059303ad819d40032067106b7819940c9e0681032b8232c190e095905c98024c0a5901d9800881e14002a0593033a800640ce202eb00548197c0eb603d506b78048c084201cb0080809e401ca01b9007b830bc0d420b5301358099c04960b930049819e4189e0cbc80e7c05640cea0019033880bac01ce00a9000a800440cfa0691033f81a4c17d607f905f38074c02ce098305c98024c03720ceb03358056c136e067880acc19d40032067101758039c0152001503ad800440c9e068100e780d5c06c2041500ac819dc0f0a053f046682be40ae606790334830bc19d6014d00e5806e202b30321033a800640ce202eb0073802a4002a075b01ea8027c00220d6f03328193c0d02065700ac81964197a072f05c981414113a066701338054c050a0279051583204044606fa80acc0054039e040901b480c840d8a00e7005481d6c07aa009f0008819d400320671015181a0c029a01d90515818fc0a7e01c300e580ec4004a0ceb039e8370c02b206788151c0c84013e00190338819940c9e0681032b819a4044606fb01518056c028e015303358199c062f043704c440a8e0c9e0665032b81a04013e0321011181bec0cd20675000c819c405d600e7005480044054602b58333811ec194209888151c193c0cca065703408027c06420223037d819a4002a01cf01b481b140cea0019033880bac01ce00a9032f80f541ade0c7d06f5819e4053a066f011f8185c1a79029d8003819d4003206710175800441ade0af30142804440c6a0299056e819aa05330787014ac11c41361023f825881f7204470669033e819fc0e6a0b1f03fe407660d9a03210362800640ce202eb06b7819940c9e0681032b81a0c029a01930379828b418aa0a2b00038072c05520667059c82fcc134604b904b58196a039f0321033a800640ce202eb032f8005407aa009f06b78048c0142027900db82a84122606670337831f415e50123800a8027c0022067500d3833ac0cf100e7800a80f54013e0011033a800640ce20665032781a040cae018900c3805fc0306018b00c6800740cce066f03368216406c201a90190819a412b6014d037d81cd4084e00e700e78048c0ced01cf833681d6c1ade064f03408164c0a7e0933020e8279c10310123800a81d6c07aa066d0190819d4113a0011004f806a40cd2001903388064c0cce012b00548197c19ca067b0091819e4049601cf013682e4c03b201dd04e38342c0cd609b504064073e0cbe0019033881a240d160285013c80ab4037a009900b4c0ad410190123833680c84002a075b01ea800440cea00190338835bc0c9e068103458195c0b22041d04c880fac1c42049101518126c17e6053703e04039e002200190338819d4030e0667000a80f540c9e0665032b81a04013e018900bf819bc0306066d01908256c0df6073500958272410ae01a90334805340d06001d01b4806340152075b034581024082a00e70089819dc0a7e08d503ff8206202270735019081d6c07aa06cd00c981bcc113a09a3014a818fc0fe900e78360800440cea0d6f015180a7416720ceb00128196c0cf20dc3049d402a6002a0011033a835bc06de00e70054819dc0b26023f0008800540152067702c9800640ce20123001d819d405d6009f01ea80dbc003a00e703288277c0cbe075b06f58088c0cf2027900d3402a60cbe0011004f8005406de00e700cf819ac02460113000c819c400760675017580f54003a065104ef819a4015206f305f382d740b260b9a8091c19d4013e001501ea80dbc003a001903388039c0022065104ef819a4033e066b00a081d6c1ade0417020f8298c0b320593033c819dc1b4a01a100c98072c038101138190819d4013e001501ea80dbc003a00190338835bc05d6003b05508244c0cce066f06a7831f40225001d800c819c40312001c8073c005406de075b01ea8027c00220675000c819c41ade003f053c800e406f6041f033b819e41b4a016700bc8007417d601b50158400760032067103328193c0d02065700bf8060c03160bc4800ac027c00220675000c819c41ade0665032781a040cae0661063680bac003a03cb007e800540cb20cbd066b8329c0e5e0505037d8199c063a00e7032881c5c041e0a29064e80d5401820123033b81e140ec6086104b082634076e0b4f050981dfc0ea60669052c811fc08c501238330819d401ce065100088027c0032067106368007407960015066b8329c0c9e0665032b81a040df6031d0107828a4193a00c101aa80d7c12f2065b035c819641ade0cbd02828199c09f60b93007e80bac0cfa0691033f81a4c0d9a0123033682fac0ff202ed01198074c050201690152806fc0286048b00a8809bc174a066b0595833540cf205530288824dc09be09e5014c8160c0eae0d688091c199c01fa03cb000c819c419ca067b06e6804fc08660c050337819a402920a2b00c981bcc039e01d1015480a5c10d60295009181bdc0dce0231008ac045413f9020f8327819940cae0681037d819440e2e065b06b78067c069a0be5018a4039e0c9e0665032b81a04003a009f000880054194e06fb018e819641ade0cbd02828199c0e5e0675007e80f2c00320671033080bac0cfe003f00a98039c0182016b033b81e140ec6086104b082bb4169e0a13033482c7c157e074d063d81df40efe01d300dc830bc0aee05230231405ae0032067100a9800fc063a072f017581b3405da013f033481a0c145601930379807440552012d007cc268c01e707e304d54039e0cc200190338800fc0c9e0665032b81a04003a009f000880054194e06fb018e8335c0cb606b9032c835bc197a0505033382e4c0e5e0675007e80bac0cfe00e7033b81d8c01e5) (ReplayFast.packedGroup 2 0x2e501908056401ce00a9032f800540eb603d5004f800441ade0665032781a040cae0591016e8107401d601cb0050809e4145601b703348088c0df6023f033782b741262066b05c98024c08e209b68075c197c0d12068b00754073e02b200e70054800540eb603d5004f819d41ade041f0531819e41b4a038f0050806dc122501598073800540022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2690139806da068b00190338819d405ca0321000a81d6c07aa009f03328193c0d020657051580714050a02a900db809ac17e6023f011b81fbc0df501d9800c819c40cea) (ReplayFast.packedGroup 0 0x1a4c31f4047e))))
def a15 : List (Nat × Nat) := [(10,0xf806002d4132013), (14,0x2e014009904401e40b2013), (84,0x3e016c0b504c80e0042013), (115,0x7c02d816a09902c80e0026011), (117,0x26c0ff06082fc16c0b504400f8070013), (121,0x3d01aa0b805a8290132094044021408a034), (124,0x17c06a82e016a0a404c825011008504001f40f206c02e0114078034), (137,0xbe03541820b504c821410007d03c818409a041), (138,0x1c0c0e406a032015c092047), (145,0x13607c02d816a0a004c8104070013), (172,0x7c02d816a09902080e0026011), (180,0x17c07e02000fe07d03a017c0b803f), (181,0x1700b5054826411008503e81e40b004902080d0026011), (231,0x1f00b605a828013209402800e0026011), (236,0x3fc1f00d505b02d413207d02800e0026011), (263,0x3c41700ae05002641280880430060026010), (273,0x35416a0940440214098013), (287,0x6b835417009904a022010e018), (330,0x7f83c41d80cf0668304160070), (332,0x3fc1e20cf0668304160070), (334,0x7f83e019a0c104801a00ae05002481040700370148080026011), (337,0x1fe0f805a828413208003e0160070013), (346,0x1e20d5066826411008704001e40c20580280120040013), (395,0xd5068033c19a0c904c822010e048), (396,0x2000fd07602f00f207503081740aa013), (405,0x13708003f41f00ec07002f010007903b01840b005502800e0040013), (418,0x3f01f00d706a82d413207d03b01600a004d01c0080026011), (420,0x1f00d706a82e016a0b004c825011008704001e40ec05802480e0026011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x593003981d6c07aa0d6f032781a040a7e096702b98133400ba065101b48024e1a6a0420802ec00640ce2067500088005400e600070016819e405be067703ad8164c0f0a053f02b9830bc0642009f007e80f5414f2038f00dc825dc038a01b68016c19dc0eb6059303c2814fc0ae604cd06b78193c0d0201f10015c0d5c11950007800a8027c002200190338800ac0246002b000c819c40cea009f0039803f4005a0beb00be8074c0cfa067f034981a440ff200070172800540eb603d50008835bc0cca064f03408195c02a6002700a68024c0cce01bf0334827ac158a0679037d80ac4033a01a505a58251c00ba0bb500d3400ae00320671033a8027c00e600fd001682fac054a017d01408074c0cda0233033e819fc0d26069103fc8001c05ca001503ad80f5400220d6f00dc8070401de036f0015827ac082e067902c980ac4101a0ddd01578199c18fa026e8016c0054013e0011000c819c4024e0321000c819c40cea02e5004f801cc01fa001501ea800441ade00b501908001c0cea009f0039803f4002a075b01ea800440032067106b7819940c9e0681032b8024c13d60095033c80e3c0666097702588034c005a034f066b8329c06d2065b037d81aec145a02228049c001c0cea009f0039803f4002a03d50008819940c9e0681032b8033401820d8d032c8329c0a0a06fb00b58199a000f00190338819d405ca009f0039803f4002a075b01ea800441ade0ce5033d819f40d22067f03498001c0cda0beb03fc82f9c046601d30140805f4054a0b930049831f404d60cbd033381b6403ba018502428211c101a0d0b037c819e414da0b5d04f5406160cce0675004f801cc01fa00150008800640ce20d6f00dc8070406de01f1033c80ac40342017584e3819aa000f0015004f800440032067100038049e068a0123832880da4017309df00cf819a40282066a8003c0c8400320671033a80b94013e0073007e8005407aa001106b78001c016b065101b4807c413be019f033c819a40cd6019300d08070403aa02b10054c0ccc013b04b101a74001e064200190338819d405ca009f0039803f4002a075b01ea800441ade000704f582c3c0cf2009501c780ccc12ee04b100db80d3c038a027301b0828ac0cd201a90194831f404cd00958190819d4013e0073007e800540eb603d5000c819c41ade036f001c80a4415420c7d03334001e064200190338819d405ca009f0039803f4002a03d5001f81b140d9a0007033c80e3c12ee01b703058071401f6009504f7803dc057203488003c00640ce2003f0190819d405ca009f0039803f4002a001106b7819940c9e0681032b807c406d2009503348088c0df602b500398193c0cca065703408027c0642001506b78004403e20369004a8088c0df6032f05a5819a406c2035701f881b1400320671001f819d405ca00fd03ad80f5418fa0007004e802a40aa603c701e182a5c07420c5305df804440e46079706e682fd404ce012700ba8353c098601850335402a6013e0d6f00398193c0cca0657034080c84044606fb05a58001c0cea0c7d033480054002201f101b4800640ce2003f007e809a40692028300888353c0c6a02990335402760cea0d6f004f831f4002a00110039807c406d200190338800fc07aa0621014e8111a012b00190338800fc0cea02e5004f801cc01fa001506b7819940c9e0681032b81a0c145601c300e280aa4036e0113037d82d2c16220b7b0333401ce002a075b01ea8027c00220675000c819c41ade068903458197c015200b9005a802bc013a0659065e820c40a0a0c0f03338048c0cee0c05003980b7c0cf202dd003d8025402cf066900b382ff200e70011033a8197c015200b9032c835bc197a05050333800640ce20015005a8048c0cee059305ef80da40ca2015301b7802bc180a066d03ad80f54083a078500c382e4c013e0831004e82d3c0cd2007b033c801cc0396027900dc80c6404dd0123800c819c40cea0011032f802a40172065906b7832f40a0a066700c3813cc09f60b93039780274015e001503ad80f54013e0665032781a040d16065700d380c84133e0123056b81ffc0f1a014900a182a3413ae03a503348088c0cd606fb058382a2a034f00190338819d405ca066d05f5808cc02b3028101374048e00320671033a80b940022065f0054802e40cb20d6f065e814140cce0187000a8027c10620c0f05c981cbc013a00af005d802d40eb603d5033281a240c9e068103458195c0642099f056b822740f1a026f01d280a1404f2074f004a8290405ba036f033c828ac071e02230073c08fc0df500a9800a81d6c07aa009f0008819d40032067100548039c0ca20369000e8277c033e0669033580504024601cb0515819dc0b26078505ef80bac125a01b90336830bc13250123800a8039c0ca2036903ad80f54013e0011033a835bc024601a706d48107a01cf00a9032f800540eb603d5004f800440cea00190338835bc01ce015900e7807640cee0593020e82f7c0e5a036101a9819e405be024b06d280cac04f2015b00ab838d404d1035383ad835bc0022067702c9810740f0a066d033a800640ce2068d03438193c0d0202dd046581ea401d60ccd02bb8059c185e01608195c004402b20015032f802a401ce01cf00ec819dc0b260bdf03ad835bc07aa041d03c2819b40cea0019033880a8c0cf2024b01958369203b3066d004f819d40032067106b7819f40d22067f034980b9417d607f905f3808cc03a6028104c182e4c18fa01b90135819ac0cce015b01288236c0cdd01cf80ac800540eb603d5004f800441ade064f034080c84068a01cf00ec80d5c06c2067702c980d360f0a08d504b38245c083903458190800640ce20665032781a040cae014d00ad8051c02a606690111819ac0cce0317037d4076600320671033a80b9402b200e700548197c002a075b01ea800441ade01d9033c8092c071e0349051580d140396059306d28107206930321000a80f54013e0011033a835bc0cca064f03408195c0cd2022300d480d240df5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x271013d80a040f4e0b89007b8057c03420a450365819ac14ae012781bf8329c0df500b5833a8027c00e600fd000c819c4002a00110003819dc07aa0a79004a819e4071e02df002e819b4169e092d033380714036e0ddc804ac001c0cea009f0039803f4002a075b01ea800440032067106b7827ac03e202eb01514017600220007033b81e14002a) (ReplayFast.packedGroup 1 0x5ae16a60bdf007281b14013e00fd000c819c414f20095033c80e3c05be0665034681a1c0cae0c7d013380a1404e6))))
def a16 : List (Nat × Nat) := [(3,0xf805a82640fa013), (21,0x7f83f41e80f106082f014209c04c824811407c), (22,0xff07883541820b705a82640f8013), (46,0x3e01aa0b504c8140070013), (57,0xf805b02d4132013), (73,0x4001b40c105e02e016e0b0050027012408a), (74,0x1fe0f805a8264070013), (78,0x6b83541700a004c8258128088), (84,0x6b83541700b70500264128088), (90,0xf805a828013205002680e0026011), (92,0x7882801220880308144026010), (115,0x6b83541840b805102641280920450220108018), (145,0x7883041320880308144026010), (147,0x4401e20ec06e033c19a0c205b82d4144092045022010805502801300920450180080026011), (172,0xaa83e010007903b01d00d0058), (179,0x26e0d40660184092013), (181,0x4001fa0f807883b01b80d4066830417e0bc05c02dc16a0b0050026412408a03c81540a004c02480e0026011), (186,0xf1074035c1920990440138090013), (211,0x3e01a807d03b01a00b0013), (422,0x4001fa0f106a83041780b805a82c013c09c04902280f8040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d04f08065416b50015832f8001c0cba0011033a800640ce20d6f03328193c0d020657033080bac0d960015032881f0c19de09df00cf819a40cd6005b004f819dc019a067902c6805c401de074903b281d64110a03150333805ec12460ccd05d682e4c02c1017b800c819c418da066103328193c0d020657017c824940cb604b10039805ec1a9d0171800c819c40cda018f05e5403be000e00110330800640ce206750328833bc0d0206570327819940f8609df03348067c0cd6009f033b816340f0a065d036580bac11aa056102af803bc17260a13032c834340d7e06970045809dc01fe0331048d40236011a02688077c0044000e0661000c819c40cea0651067781a040cae064f033281f0c13be066900cf819ac013e067703c280bac18da065d034681a2402c202410077823dc0cde0c2f01288066c0382016b80ea805c202c30661000c819c40cea06510677819740d9602eb0008835bc0cca0687032781a040d16065703d682eb401fe0073032d82144148e012380ef8120c0ccd00ef8258819dc0022058d03c2823540d0206570327819940ca207c30003819740cea0d6f011d8090411ee04cd046580cb409b6092501a580c541072031f0473812540e8a057d037d813b4095a0443048f403360cba06610365800640ce202eb067583704014e0b82804fc19740cc206cb033a800640ce202eb000881a1c0d16023500c981bcc0f5a091104798072404ee00ff0150819e40cde01c1013582fcc14f604dd05da8163405160aaf032d801ce0d720a0e802dc198400320671033a833bc0d0206570327819940f86000700088061c02fe018300c5800740cce066f033680f9c0a0a002d8241829fa002b0007032e819840d960675000c819c405d6065f0008835bc0cca0687032781a040d160657001f81b141a1e0d0905bc837040cb2066d0080809ec01fe06790403835e40f5a0465011a8090412620677033781634002a076503ac8248c09b6002d041382834185e0bb5041d815840abe0a1306c182d9c0cb60c0f0289835c41821002d832c800440cea00190338835bc030e025b033382f340f350015833a800640ce206610175837040cf20011033b816340f0a065906b7819940cae057b047b815840abe0c2f050983664104d00078008800640ce20d6f03328193c0d020657004f800540eb600730003819dc0b26078500168017402a6014d00ad8051c02ae005b0333819a40cd60a1705af814a409f200cd02858235c0ede0b0f02678025611da0940802ec006402460670802dc02540cf2002d000a80f540eb60073005a80044000e067703c28164c0cea009f007e800640ce20d6f03328193c0d02065700a98053402b6014700ab8199c0cd20b5f0294819ac142e0ac5027c82e4c0a1608d703b781bec042e04cf02a682504065e0439025a823b40f1e04d90256400b6002200150003819dc0b26075b01ea835bc00ba002d00778282a005b0675004f8005400e600070008819dc0b260785002e8016c07aa075b005a803f40032067106b7819940c9e0681032b800b40cda00e503348033413d60b0f020b810740cf2036101f980fa407da038f052c81c8c0cb6033302bb82db40ad6056903b581da40ace053d03b78155402d607a7016980b1c058a024900fe8058202d70019033880684033a016183358049e087a04a28066c0044000e067703c2800540b260675004f801cc01fa075b01ea800640cca064f03408195c01a200cd0060836340cb20ca703978141409f604f3037d80c7414ae03b701ab80d84074208e10570403960cda0019033881a340d0e018f0612824b2016b0011033a800640ce20d6f01134016e0cee075b01ea835bc0cca064f03408195c01060ccd03fa827dc0df60b4b006682c3c0519002d802e8001c0cee0675004f801cc01fa001501ea800440642002d033c80e3c12ee00d300638016a00bb00110003819dc0f0a001502c9819d4013e0073007e81d6c07aa00190338835bc0d1a0687002e819b4012a0679016f802d40ca2036904ef8067c17be04210334819ac01ca03ed00c7806840cb601c100fe8074c03aa02d301628058405620ccd00f7818940af500b5804a819e400220007033b81e14002a0593033a8027c00e600fd03ad80f540032067106b7819940c9e0681032b829e4071e00b501ab80d8402fa066900c28107407d20a5902bb8049c0cce047b00b54049e00e6001503ad835bc07aa00110003819dc0b260185020e80fb40cb606bb033a81e1400ba066d00be819a40d0200b501ab8193c07d20a5905a9800640ce20a79004a819e405be009f007e831f4128a012680c2c05f40cd20015005a80da406c203570039819d4013e00fd000c819c400220007033b80f5414f20095033c80e3c066602df03c28164c0eb60d6f03328193c0d0206570362806140cce04b50562811ec14ba06fb05c98141411da0b4b065082efc1282057b02bb8113c159e08eb052c81174075e00bc80c2c0054016a04090362805f40cd203570039819d4013e00fd000c819c400220007033b80f5414f20095033c80e3c066602df002e819b40f0a059303ad835bc0c9e0681063e8049c050a0267013482d4c0496024d052c8057e074203c68093c19a400320671033a80b7c0cda001103c2819940d1a067f03438193c0d02065700dc81e9c185e01a105a9819ac04ce027101408057c0212012680bec0054016a036101ab819d4013e0073007e800640ce200110003819dc07aa0a79004a819e4071e02df002e819b40f0a059303ad819940d1a0687032781a040cae018f05a7824b40cce01d300b08333416a608d102bd8116c02d708ed052e402d60cea009f0039803f400320671000a80044000e067701ea829e4012a067901c781e140b26075b06b7819940c9e0681032b82f7c084203e901f7802d40cd20a5902bb82db40a6a016b03338377408f60a5d04758188c0ef2052880b5c00540eb6067500088001c0cee059303c2801740cda007306b780f54084203e9034080fbc0c9e00b503348296402d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65900268261a019b0d6f01c88106c07b60e21032c4027e0d9e065f0008819d40032067106b7800fc0d8a0ceb050c8191c0cf20c33032d4016e0cce065d0008819d4003206710672819ec0cca067f03438193c0d02068b032b819dc046a06cf03d6809dc05420bf3033481e1c10ba0423023d82e4c0a0a044f01368196408720245012781a5c0df6) (ReplayFast.packedGroup 1 0x17b86d28058614fa0351020e403be0d0206570327819940f7a065f06b781a240d160a81032d8033406a2041d016e838840136))))
def a17 : List (Nat × Nat) := [(3,0x7c02d4132013), (10,0x3e01800b604c8140070013), (22,0xf107403601ae0d506483081440990490244114048), (45,0x7e03e01b00d706a82d011008002400e006e013), (46,0x3c41820990440144026010), (57,0xa003000f206102080f006e02f), (70,0x2f00f804001e40d005801f80e006e027), (74,0x4001fa0f307883b01d20c906102d414409e04e024811407c), (79,0x28013607e83e01920c105b02000fa04101c00d4026011), (90,0x3e01820bc05c02dc102013), (102,0x4d82000ff06082f016c0a004c8100070013), (114,0xd404001e40e80580280134040013), (119,0x9b04001fe0f106483041780b604c8100070013), (145,0x3c41a209103c81c40d2013), (147,0x7b039c1bc0d7069033c12c056), (175,0x7b02f81760b805b82d412c036), (176,0x10007e83c41820be05e02c0132040), (181,0xb083580ec05e02c015c0a4016), (184,0x35016807902c0134070013), (189,0x26c10007e83c41820bc05b02c013207f03c8100070013)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6770025808d40cd207ad002d8040603920277007f806ec04d600e9815c803da01b300190338819d405be0007032e835bc0cca064f03408195c18da0d0f068482de40cb20cbb03368040404f600ff01e8835e417260c81047281bec0cde00cd818f825da0053001300038197400220675000c819c41ade06870345800a40cc203cf01f88164402c206770172808d4019a07ad004580632005300130003800440cea00190338835bc0c9e06810175800fc0d8a019b001480f3c07e20591006681e140ebe08fd01ab80d840f5200d9007482354030a05768074c00440b220675000c819c405d6065d034381a2c046a064b03d68072404ee01bb0135819140c920586806cc004c0cea0019033880bac079e001102c8803340d020d6f03af823f406ae064f01b081ea407e20007032e81a1c0d16017f00c18016c0cde066d033481544119a023503258064c0f5a058700e481374037900cd8003819740022067506b7819dc00960235033481e1c00b60bad05c9832ec03c201e305af811ec0ccd005b8008819d40032067103328193c0d02065700c48061c02fe018300c58199c0cde066d0211811ec12ee044f018f8221a00530007032e81b2c0cea0019033880bac0026001106b7819940d0e068b032b8343c16f20659065d803fc0a0a04fb027981eb40cce023501208061c0cee082702c680056123e0c8c8009c001c0cba0011033a800640ce20d6f03328193c0d020657032f800540026065103e180da413be019f0334819ac0096002902c9819e401de02df01258016c02c20da5007080b3c04f20a8500c88283200b70675032f819e404960019033880b7c0022019f0335833ac1bd600d9016782a1403210029800a819d4000e001300088194406d20681032b8193c0cca07c304ef819a40096075f03c28164400b6002900538033200b70675000a8004c0022059100778001c0ca2036903408195c0c9e066503e18277c0cd2004b03af81e14033e066b032f819740032067106b780bac00b6017105d6808d4048208d504fb823dc0ac2056502af830bc099a072300db80fe4039200a7013b81084037201c1050680f6c01d201a3032c82c8403ae0a2e8077c194406d20681032b8193c0cca07c305c982e6c0cb203db05514016e00220591033a8001c0ca2036903408195c0c9e066503e18277c0cd2004b03af81e140032067100c48061c0306018b00c88199c0cda064704428120c11aa071905fb81f320097065d000c819c40d0e068b01064004e002a0011033a835bc00b600ef0009819e402c20da50053819d4002606790025835bc00220015002d803bc02c20da500bc80ac403960019033880b7c0cbe024b00d481d7c0f0a05930003819740d0e068b05d181eb40cda023501208235413ee057306178133403720a6b00e780f6c0cb1016183af8164c02c101cf833a8197c0cf2024b000c819c405be0007032e800440c9e068106d282454059e0279032d8283414a60b9300e1c078c0cd609c70333406a6000e065d033a819940c9e0681032b8201c0f7a018d032c8199c04ea01e305064004e01de0015002d81d7c0022078502c98012c0cbe0007032e819d40032067106b7819940d12064f034081a2c0cae0a81032d81aec002600290053809dc019a035101ab80d84083a02dd04c881ea41b4a0e21004c8026c0cb202510129801340cde085f05c98134c0b1604fb04c082fd411ae08cd00c2c30bc1795002983af819741ade0687032781a040d160ba303d6819b4046a024104fb823dc099a09908009c19740cca064f03408195c100e018d032c8017c011600a3001482e1c002500ef832f8001c0cba0675000c819c405d606cb001f81b14030a0007032e81b2c0cea0019033880bac00220015002d8164c0096065f00d4819b41746023d00e4809dc01fe026b01288094c01dd01a980038197c002a004b002d800640ce2003f0362806a40cea019b032e81b2c05d6075f000881e140b260665032b823540ac2055f00db8072404ee00ff00dc830bc0ae60ccd047c809ac0a9e02510077c03bc0cdd01b7832e81b2c1ade0665034381a2c0cae0d0d003f819640d3203db050980e520353065d0365819d4003206710175800441ade06870345808d40c8e07ad05d6803fc17260a1904288196a0337065d03328193c0d0206570403806340cb2008b06864016e00960015032f8001c0cba0011033a800640ce20d6f034381a2c0cee02e5011a81b3c0f5a0bad00e48022c014e0277007f805941726026b05f58092c04a20253033c819bc0b2204b100778063400b601e3032c80f6c072a085f03a18063e1c5a041c80c6c19940c9e0681032b8201c1b6206588077c00640ce2003f03628286401ee01bb032d813741c2d004b800a8197c000e065d0008819d40032067106b7819940d0e064f034081a2c0cae018700bf8060c0316018d0333819bc0cda07bd002d8164c0f0a075f004f82354009600ef033c8063c06a2035701b0810741b4a0751005381c8c0f5a024104fb4063e0032067100c1819b40ebe08d5032e835bc0d0e064f034081a2c082e041b01ed836940cb200a7036081eb404c2024106a2827dc0ae6065b02668245201df001102c981e140ebe08d50003819740cea0d6f03438193c0d02068b00778158c014e099103d681334048205728025c19d40032067100c68197c000e065d0365800fc0d8a004b00c2c19e402fb0d8b06754012e0cea001903388060c0cda0007032f8061c0316018d00bf819bc0d0206570327819940cce07bd002d80044002a059303c281d7c013e08d500c4815840abe08eb042e829fc0cd2048303418012c003a085900bdc0d840f51004b8362800640ce2003f03408195c0c9e066503de8197c0cba0d6f01ed810140cb20d0d034b8022c014e0087059c800940cb60dc305ea806ac00960058804fc001c0cbe00190338819d4030e018b00c6805fc0cde0183033681a040cae064f03328199c0f7a005b03af800440b26065d06b781a1c0d16023503d68029c01fe009f0077805ec0cf1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6870345804040f5900258009800a40cf200190338800fc0d8a067500038066c01b203cf032e81b2c05be0d6f03328193c0d02065700c48061c02fe0183000e8016c0cce066f033680da40812066904bb81a0c063e06fb063c803fc010e00f70012803741b86065b01c4806aa02f30013006c80f3c000e065d0365800640ce20675016f81a1c0d16) (ReplayFast.packedGroup 1 0x4b00d901e7805e40b26078503af80094010e02350120815cc185e01b9011480724039a0d0d0634803dc1c0e06588043c19740d9600190338819d405be))))
def a18 : List (Nat × Nat) := [(9,0x1f00b604c8140070013), (10,0x4001fe0fd07a03981c80c205101f00c205d), (18,0x7c03c41c00b705a026411008003f81e40c205002080f00700350180080026011), (20,0x3fc1f009902800e0026011), (37,0x1f80b403c8134070013), (45,0x7c03341700b704c82200b2013), (79,0xf806082d813207d02c80e0026011), (102,0x6b83541700b704c822010a018), (116,0x28008003f81dc0be04101e00e0060020), (119,0x40018209903c81a4026010), (176,0x3f41e20c105f02c0132040), (189,0xff07e83ec1820a104f026412408a), (190,0x2d810007f03c810407803801b80c0040013), (198,0x4a013208903c80d4026011), (199,0x9b04001820bc05c02d81600a90538100070013), (205,0x2d013208903c8104026011), (225,0x1e20e806b82641100790348138052013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66703de8009c019200c50057819641252065e8013c009c0022001903388004c029a066903c38054c0cce015700ad800fc1ade0665032781a040cae008b002d819dc0b26075f00b08211c142e052901f480fbc09f20067852c8235a00b7001903388004c029a066903408195c0c9e066500a98199c0f7a008b001f80f3c00b60675000881e1c02ae0d6f00ad8051c0cd609b1033c80b7c000e0067032e4022e004e0011000c819c40026014d033481e1c02ae0d6f001f8056c028e066b04d8819e402a606670003819740cea065f0045819dc0b2601610423814a41b4a0b93028282e2c0a2a00a3032c81e7c0cb5008b833a80044003206710009805340cd2078700ab835bc007e015b00a3819ac13620679032f8092c05be0007032e81a1c0d160235004f8020e0f5a007d813b809aa004f00190338819d40022001300a6819a40f0e015706b7800fc02b601470335826c40cf202df03408195c0c9e066500a98199c0f7a0027000381974018206cb03628011c079e005b003e819dc0b26075f04238285c0a520b93027c8235c19e604cb0336401f6003206710009805340cd20681032b8193c0cca0153033381ef40cea0027000881e1c02ae0d6f001f8056c028e066b04d8819e4000e065d006081b2c0d8a004701e78016c05be0067834381a2c046a07ad05d68059417260b7d05f54011e00320671016f805f40cbd003f80098001c0cba0011033a800640ce20d6f03328193c0d0206570330831b40182003f032881f0c19de0c2d04ef8317c0439003f833a800640ce2066101758004c000e001100a98009c029a015b03628066c0cce0d0f0684819a40cb2066d0012c1414131500138003819740022067506b78004c019200c10330800fc0ca203690495800fc0022065103408195c0c9e0665033a8001c0cba0013006281964100e00c1033080da413be06690041800640ce206870345819dc004a0bf3036780a8400f9003f800c819c40cea0011000381974002600c5032c81a041ade0657032781994100e00af032f803241082050503338061c09e604fb05c9803040cc200830063800fc0b26078503af8058414f200b504f58105c07d203ef033c80d84071e072301998238c00be02ed0023812c4092201c9013b806ec141a019d00d28255200bf001903388193c0d0208d502bb82d3c14b206688023c1a040cae064f033281964100e065d06b781a1c0d1606cf0176801f412ee0699018f82242007f00190338819d400220007032e8004c018a06590340835bc0cae064f03328201c015e065f0064821040a0a066700c382e4c018206610041833940cf606870345819dc05ca06cf0012801f40392027700b2805dc05420a0d05f582fcc0cd2003f033c80ac4048e0243002f400fe0d020657032781994100e065f0330835bc07e209eb02a981d0c0e920a970014c293c0df500258003819740cee06cf000c819c40cea02e500088004c018a06590340835bc0cae064f03328201c015e065f0064821040a0a066700c3803040cc20083006381aac0d320bf901cd80e040df6031f055a825dc0cd20bf300c980aa4054e01b9015880dbc14de06788009c001c0022067506b7819940c9e0681032b8004c004a065103e1800a40cc203cf01b48277c0cd2092b0025400a60d020657032781994004a065103e18004c000e065d0008819d40032067106b780bac005203cf01b48007413be06690025805c40b26078503af803bc08420bad01f480fbc046a024102b9827dc0f6500298003819740d960675000c819c405d60681032b8193c0cca0025032881f0c0026001106b7831b419de019f04ef819ac0cd2002900b8800fc0432008b007f805dc00ce0ad101e88011c0cb20679035f81a5c163a0b2f01588037416560b4102588196c0cce08e900f180c7c00b206fb01c5801fe0f9602f503e94019e0cea00190338831b40d0206570327819940f86033301978353c0df609c103334011e0cea00070012800440ca20681032b8193c0cca07c3000c819c419de09df03348012c0b1a02eb0009800a418da0171001f8072404ee004700bb803fc0116021900cf819ac0cba0ce5033d80f4406720659035f81a5c163a0b9b002c82cac168e0bad013481b7c045e023b012080af41472006706a7835dc0439006782c681a040cae064f033281f0c096208e9018f80c6c0df6090d026d825d2008f06750003800940022065103408195c0c9e066503e18277c0cd2004b00cf819ac0026065d000c819c41ade019305fa80704172601a1065d804dc0cf1003f832e81b2c0d0206570327819940ca207c306b781a1c0d160d0d063c801fc0cb206fb034c80f44063e08fb0107400a600220651000c819c40cea0cef00cf819ac18da065d00c380644008e066703638196409060d0d034b807841686099c8012c004c000e065d0008819d40032067106b781a1c0c9e06810345800a40cf202df001281984079e003f00338164c0f0a075f00b0829e4082e03e901f780fb406c2036903918021c071e017904fb833340f5a0bad00e482e4c03760cbb00d08070a02f30013033a800640ce20025033080044079e0067053c800a40cf2003f06b78058407de03ed02c981d7c082e0369032781a0406c203e903918021c071e0333016f8001c0cba06870345808d40f5a01c9013b805940376026b05f580674034a024d0080c12c401b3049102544021e0cb600190338819940c9e0681032b80624030e017f00c18062c0cce066f033680ccc09220977018f81bec087204a7049c80f040cd609a5000b80c2200cf002503308004c079e003f000c819c40cea0029033c80b7c000e065d0672819ec0d0e068b033b8012c046a06cf033481eb400b601c9013b8059402ee02a105d6809ac17d602b1012181b6400bf01b505368065c0375003f80038197400220675000c819c41ade066503438193c0d0206570403806340cb2005f004581b04170e09b30033829ac0ced0025800c819c40cea0029033c80b7c00260007032e800440d96003f03628066c0049) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x669033a800640ce200070329831b40cba075b00c481a1c0d1200390018800dc1ade0665032781a040cae00050186838f413e2068506e18357410de039d03868286c0e7206fb01be8004e151a07ee8003c00440cca064f03408195c0026003f00038009e0ca207c3002e4001e00260007032e800440cea00190338835bc0cca064f03408195c02a6) (ReplayFast.packedGroup 1 0x16e0ca60c6d02c880bac03120d6f0297814b408f606430333828bc0f55003f80088196c0a26))))
def a19 : List (Nat × Nat) := [(3,0x3e0132013), (9,0x1d40e606a83081780b805a828810a034), (18,0xf106a834019a0c90548264110048), (19,0x1e20c206082881320920450144026010), (20,0x35419a0c205202881320920460228110086), (31,0x7f83e01b80d505f02e0142089028013007003401800b8026011), (35,0xb603f81e408203c01c00c0040013), (45,0x17807f83e01e20ee07603a019a0be04c01e40c205f02080e006e013), (47,0x10007e83e81d80bc05d027810007c02c0124040013), (51,0x4001fa0ef07603981c80cd06102f01740a204f024811407c), (62,0x9a83e010007903b01d00b0038), (63,0x17c0b00578298140099048821c05c010), (65,0x3e016808003c81d80e805801c00d4064014), (67,0xdb05f82e016e0ae04f026412008803c8164026011), (108,0x7b03781b60d806b835412c056), (128,0x7b03781b60d706a826412c056)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e9016f819e407a6072f03ca8035c13d60e2d006d83884073200dd0334402160cb206c105c6400260cea001903388001c0ca60c6d00c481a1c0d120031013982fd40cee075f000881e140b2601c500dc8099c185e008502b940006000e0653033a800640ce20189034381a240072003100b98058c18da001106b78000402a6014d00ad8051c02ae06670334819ac0532067901588002417260847033b82fac0117042305494002600320671033a835bc002200070329831b40002015700a6819a4028e066b014c819e405be0009032e81d6c031206870344800e400620273032781a0404ce026901258197c0792008b033b8164c082e041d05b881cb4018b03e9052c4022e0cea0d6f0008800640ce200070329831b40002015700a6819a4028e066b014c819e405be0189034381a24007200310139809a4048e026700b980ac402a6066700b18071419ca067b03328195c17d60999011b8292401160423025781b4c037e088f00ca837fc11d50001832e8001c0ca60675000c819c4031206870344800e4006201c50636800441ade00c5033b8164c0f0a0001033c80b7c037600c900d082e4c009e066b04238037e08d6052c8000c03140012065d00038194c0cea00190338806240d0e0689001c800c4006e00d7000082e4c009e00af006d819a20003001903388001c0ca60039033a806240d0e06890018800dc0cba000900628035c18da075b006480ba401b606690057803740cb20001032f80f24016900dd8008819dc0f0a0675000c819c4000e065306368164c0eb60d6f032781a040f2a04fb048380fe407d60a59017b40006000e0653033a800640ce20189034381a2400720031001b8032405d2065d00628002401ae00db0334802bc00220c6d033b8164c0142006106b7838fc0d820001069e81e5c08fe0045049a8196a01b7067700038194c0cea00190338806240d0e068900188058c006e001105fe8199c189a01c7032c8120c170900d78008819dc0f0a0675000c819c4000e065306368164c0eb60d6f032781a04132a053f0334815cc099a08cd01fc81e540836065901ad82e12019300110062819dc0f0a0675000c819c4000e065306368164c0cba075b00c481a1c0d1200390018809cc038a01bb00dc8099c01160c2f05a9819b2018b0675000c819c4000e06530636819740eb60189034381a240072003100b98058c0142003700e2800441ade0665032781a040cae02e504f7828ac17d6066903c38022c1726004f0057819e4056201a10335811c40a56051502878142c0cb60a8d004c80f240fde06fb00628078c10f206588062c199c018304af057a402660d12068b032f8092c01be00988057c00440f0e001903388001c0ca60039033a831b41ade059104a980a640a5a047b023f819ac0a260667032d8000c002f001704f84022e0cea001903388001c0ca60c6d032e81d6c031206870344800e40062027300b9819940c9e0681032b8099c04d2008b033c80ac40342019d00d28092c049a066b032f80f241bfa06fb004fc0cd40123043f05444022e00120675000c819c4000e06530636819740eb6001106b78022c079209ea8045c001c0ca60675000c819c4031206870344800e400620273013480aec00220c6d02c88197404ce0543000481d6c01420d6f03328193c0d020657032f824c404a6066f026e8022c0cb203d303ca821cc082e0dfd016e80fe4064606fb007580bbc06ed008b832f800440cea001903388001c0ca60c6d02c8800240cba0189034381a24007200310050801841c42000103ca816140f2e05130664400fe0eb60d6f032c80f4c0e5e0795071680e620013065d00038194c0cea00190338806240d0e0689001c800c401f60c6d0008835bc05d606c5001f8054c029a015b00a38055c0cce0669033581e1c053206790004819dc0b260847029482e4c0a0a051506148196c00b700dd007b400260cce067500038194c0032067100c481a1c0d1200390018805cc1ade0011063680a640cf202b1021a8028419d60787036280bac04e60163007d80184038a06cd05f5803dc084604af006e830fc111e0ae704178196c00120b9303cb830c40a2a038b04e581d041c3d003f833a800640ce202eb00038194c18da065d03ad806240d0e0689001c800c404e601c50008835bc037601b9001f819dc0b2607850617815cc0a7e0ccd00728099c0cd20b9300278057416be06790238830aa009f0675000c819c4000e0653002d831b2007f001903388001c0ca60039033a806240d0e068900188071405d601b900dd81b140cba0273007d831b400220d6f03668064c01ee066903c3800fc0cf201a1015c803740cd60269032d811c417260515002d814aa007f0011000c819c4000e0653001c819d4031206870344800c4038a02eb00dc8064c0cd20787032e831b41ade003f002782e4c00ca01e300f08199c08f609528032c35bc1b2e06588027c00fc0032067100038194c007206c5033a80bac031206870344800c401f606cd007b80714037602c100dc8064c0cd2087100b182fac18da065d002780f240eb602730092800dc00220d6f03328193c0d0206570133809a4168e06f50118837f4012206fb05a58000400ca029b04e5401960cd2067d03318199c023e01210216804340dba016f012b80952007f0d6f0008819d40032067100038194c18da065d0027807c4007206c50175806240d0e06890018803ec0d9a00f701f9807140372019303348065402c60beb01e4800dc04260005001f80c341c7a09f103428005c00ca086f03358199c053201df06da4013e0032067100038194c0072067500c481a1c0d12003100e280bac037206c5063681d6c04e600a10008833ac0cf2004f033b805740f0a0c2f047b8333404ce005b80f08043a009f0011033a800640ce200070329831b4031206870344800c401420ceb033c816440cbe01c50175806e403760273007d81b34032600f703348036c01ae065b02898016c1726093101348013c0cdd005b800881e1c0cea001903388001c00b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c50636800441ade066503458195c17ea067702c981e140ebe0085006482e8c170e07ad066e819b404760241046a82be40ae606690617806e4025a02e9016f819e4189a055f02b08241c0cce076f05098041401bb07330276403260cea001903388001c0ca60c6d00c481a1c0d120031013982fd40cee075f00088164c0142003706b78002405d6) (ReplayFast.packedGroup 1 0x160cb20065000281f7c004500ef80008001c0ca60675000c819c4031206870344800e40062027300998022400c2))))
def a20 : List (Nat × Nat) := [(0,0xf801c00d0026011), (2,0x8803a01840c105a828812408a02800c005002000c804c02200c), (4,0xf805a82000d005001c00d4040013), (11,0x8802400a004f0178080022008), (31,0x26c100074030416c0b502000e0050013), (39,0xf805a81c40d2013), (45,0x14004001fc08203c01c00c005e020), (50,0x1d00c105a8220050013), (66,0x4a015006801a8064026011), (69,0x3a01ae0d50678334192048), (72,0x7b03781ae0d5067825810e056), (76,0x4d816c07f03c80e005e013), (79,0x7b03781ae0d506782dc10e056), (87,0x11007f83e01d00cd0380140026011), (96,0x7883a01ae0d5066832410e048), (98,0xfd06e83341820bf05b827812408a), (100,0xf805a82a40d005001c00d4040013), (107,0x11007f83e01aa0b503e0100040013), (109,0x1fe0f806a02d40f807002680e0040013), (110,0x3d01d80e80728310152064), (111,0x8003c41d80e8068833c160070), (119,0x1f006802800e0026011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68b032b800f40076004503d680724014e027700b280a8404d60beb0027819640fbe0aa304ef8067c079a066903358197c0096019303798244411e6025301228164c14fa0a7b00e0819e40cde03f501fd80fac051601a3032d8026c0752058b0026814340a120397047c81ccc1212006f8249814c2009f0b93033a8078c03c2000e8022c2e4c0cea004f00018078c001d00098005800040ca20675000c819c4000e065300c4831b400220d6f034381a240c9e06810345801140cee059303c281d7c00da003100e28022400120ba303d6819b404820573061781334037202eb016f819e4119a003781fc80d6c0835000980038194c0cea00190338806240d0e068900058011400da0031001b831b40cee075f000881e140b2600010328835bc0cca06570064800240cb202eb017480b7c0cf200d703368036c047a066905b981c6c08fe0c2f04c28211c142e052903ba8235a00db0675000c819c4000e06530636819dc0ebe001103c28164c0002065100c4835bc0cca064f03408195c007a003b000f823140fbe09df0334805c411aa006d016f82ebc0cf204fb02798247a00db0675000c819c4000e065306368004400760677001e829f40b26078503af8007c03120001032881a040cae064f0332835bc118a07df04ef819a402e208d503a88105c079a0bad05d4809040cf2057304fb80fe40f6500458005800040ca20675000c819c4000e065300c4800440d0e06890172808d40d9e0bab04468002417ae02730156800f4003e0697001782fcc0cb202f100f34002e00020651033a800640ce200070329831b40022065d0005819dc0b260785002282e4c00c3004f00018247403c606668022c00440016067703c2819d40032067100038194c18da0593032e81d6c0002065100c4835bc0cca068703448193c0cae001f0018800dc008a02eb017480b7c0cf200d7006d819a40e36047f050b814a4126a094b04ac8142400b30737048182b22008b00070329819d40032067100c481a1c0d12065d0005819dc003e00310139807140022078506368164c0eb601b9001cc099c00670c2f06ea4007e00220675000c819c4000e065306368164c0eb6018906b7800f400760005053e8105c0cf203c9016f82ea20017065d0000819440cea001903388001c0ca60189000881a1c0d1202e5000582e4c009e000300f18199c001e003d00188071402c601b9051580d0417d5000f8340800040ca206570327819940cce07ed00088120c0cea001903388001c0ca60c6d06b78277c061e091904778067c0f9a0a47033481c5c0b22052b037d819e413a208c903898233c13ba066c8005c00640ce206750172819740002065100038194c03120c6d0008835bc0cca068703448193c0d02065705f38007c006201c50092806e414560195033481e1c0e36047f04e58117c0cce042b021681bec023e000f000580c4c0cb200238388820c2003f00190338819d405ca000703298062417ce0c6d032e81d6c0002065106b7819940c9e0681032b800f400760005033c8007c0cb203d3039781f7c083e099f041880eec1751001f832e800140cf2001903388001c0ca6003d033a80b9418da075b0000819440312001106b7819940d0e0689032781a040cae001f04ef81c6c08fe000d03f6821d4005e0667037d809cc102a0735037f809a4046e0aed01258197a003f0005033c800640ce200070329800f4000206510008819940c9e0681032b819a4004601a1000f819ac0fbe019e8011c19a40de6001903388064c0cea02e5000081944000e065300c48004419ca067b034381a2411a601c100e280744050a002f06d5809a4001a066701238067c110a0a49033581a14173d001f8379800640ce201930002819e4000e0653001d800f40cea02e500008062418da0011034381a240342066b00cf80034005e00610050809cc053e09cf05ce809a40b260013815780a5a000b00070329800640ce2003b001e819d418da075b0000800441ade059104d780e4415aa088b01e98197c0cb60659035b82c84008a00a3005281e5c00b2000d034f8067c00da006f000f819aa000700010328819d40032067100038194c18da0665032781a040cae065903ef8019200030675000c819c4000e065300c4831b400220d6f0672819ec0cca068703448195c0072000104618031c01a200d3005d819740cb2065f03ad81cbc016a09eb0095819e40cce01530001800cc038a01250139806e4000a067702c981e1410c60c2f020e815cc174e053f066682e4c1426066d01378047c0da6024701218041c13f90005800c819c40022067500038194c18da00010063819740eb608c30068835bc0176065f04f5819e4016a01890069819640e5e012b03338054c0072068703448000c006601c500dd806840cd601b900b1804940cca064f03408195c14560beb00ca819a4133e0787023880e8c000a011f05c98043c0a56084d02858143c002606fa8002c19a408e20787032c835bc0cca067f032781a040cae042d008481e4c0df604530509821320003001903388001c0ca60039033a8062418da001106b781a1c0d12003100308058c02e6027300008001402a6014d00ad8051c02ae06670334819ac05320679016f80ac400460677042382e4c0a0a00848011c199c0cea001903388001c0ca60189044682fac1726008a8002c0004000e0653033a800640ce20189034381a240072003100448071418da00110345803bc000a067702c981e140ebe0023007dc1eb404be0241007bc06e4015f0c2f02b94008e00220005033b81e140cea001903388001c0ca60c6d02c9803bc17260189034381a240072003100e2835bc009e08470296811ac0cd6002303d7819e2004700ef0027819d40032067100038194c18da0005033b81d7c17260189034381a24007200310139800dc038a00af00ae819a405d600d7006d4001601de0b9300008001c0ca60675000c819c4031206870344800e400620089001b831b40cca064f034081a2c0cae0235036781eb4010206a5035481a5c0009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57f033c83694049600e100d082744010302cf01614013e172600010328800440cea0d6f02978048c0a59004d800482e4c00160675000c819c4000e065300c481a1c0d12068b011a81b3c009a0031004481eb4010206970001401360cea000b011a800640ce202e5000482e4c0002065100038194c03120c6d0008835bc0cca068703448193c0d02) (ReplayFast.packedGroup 0 0x9b801d8011414fa0417046280f340fbe065f04ef8067c0cd2066b00b882354175e))))
def a21 : List (Nat × Nat) := [(0,0x3e0026011), (1,0xf807402d4050013), (2,0x3fc1f00b503400e0042013), (4,0xf80340140070013), (5,0xf802800e0068013), (7,0x1f00e805001c0090013), (9,0x2f80fc04001fc0fa077036017c0b803c), (15,0x3f41f00b503400e0042013), (17,0x30416a0a9047822010e028), (25,0x10007e83b017807c03c81d40c205d), (27,0x8003fc1820bc058027c122040), (28,0x2f010007e83e01d80bc04001f00f206803081740b0038), (34,0xf805a82800d2013), (38,0xf803e8140070013), (39,0x2000f807703b00d2013), (44,0x3fc1fa0f407603a81ca0c105e02d41600ae051023011407c), (48,0x2000f807883b01d00b504881e40d2013), (54,0x3e00f806801c00d4042013), (55,0x7d03d81e80f306b8354164072), (64,0x9b83f810007f03b01b80bc03e), (77,0x4001fa0f807883bc1d80e806103041780b0051028013009204882280f807903481840b00380108064026010), (87,0x8003f41e80ec05e01f00c205d), (123,0x16008003f41e80ec07002f010007c03081600a0020), (125,0x58026810007e83b01c00bc05a01f00f206903081600a003801a80c8040014)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x26903d88333416a602390116815ec185e098300df819ac009e0529050b80a640a2e0515033c8196c048e02b9004c827f40792069b001d80d6c14b203a103e3825f20077065b033a800640ce200070329831b40ebe001102c9800040ca2048b06b7819940c9e0681032b800ec082e031103ef8252400d3030100344013e003206710002819dc003e067500038194c031206870344800c4038a0c6d03af800440b2607850004800bc0cd209950336809cc04ce0b5306178260c0cd60001032881c6c00e2048b06b7819940c9e0681032b8054403fe0205033381fb4165a0c3d042580e9c0df6065b003481a7412c9002f8008819dc0f0a0675000c819c4000e065306368164c000206510245835bc0cca064f03408195c0292014b00a08199c108e0529050b819ac0fda04f902858067c0ede035b01b280252000b00110000819440012048b033a800640ce2000703298062418da0d6f0672819ec0cca068703448193c0d020657017282eac17ce075b0002800c4038a00a100b9809cc17ea02670134808ac0462002f0027819e4042e08e501238092c049a0a49032f81b4c07920dfd037d80cd40146066903c381c6c013600a703868258a014f0675000c819c4000e065306368197c0792075b0008800040ca200090245835bc19ca067b03278195c078a0b4501d080e8c0812040707008214c10d20a1703a6802960e6e08b68051c00640ce2014904a88199c034a04af05db81292009f00190338819d405ca000103288001c0ca601890636800441ade004f033481c6c0136029903358050c130609cb03334026e0032067106b7819940c9e0681032b805440cce07ed04d080186165a06fa8027c0044000206510245819d40032067100038194c18da0d6f03328193c0d02065700a48052c02820667033581fb4134209b1037d81d2c15f9004d8008819d40032067100038194c18da059100008194409160d6f0026819a40f0e0b5f0297805141a45004d8008800040ca2048b033a800640ce200070329831b40296014104db819aa005f0675000c819c4000e0653063681d6c0022000103288002409160d6f03328193c0d020657001d81fb40cce015100a48050c0cd2066b038d80a64143e0875033c8196c0df600990006c0f241bf900058004800040ca20675000c819c4000e065300c4819940d0e0689032781a040cae003d0002800bc0076000d03ef8196200770001032880044003200b9033840016000e0653033a800640ce20189017282eac000a0679001d800240366003d063681d6c1ade0ce5033d809cc059a02670134808c4048e024b05248342c0cbe03c904638107c0cb603f30005c07ec05890009833a800640ce2000703298062418da0011034381a240d16000b0004801340cee059303c281d7c009e003100e28022401f60b9300008194400220061033a4013e00120011033a800640ce200070329831b4009a067702c981e14009e075f05c9800040ca2018906b7819940c9e0681032b800f40135) (ReplayFast.packedGroup 3 0x2b104d0825740df500058008800040ca200090245819d40032067100038194c03120c6d06b7819940d0e0689032781a040d1606570002819dc0b26078503af8007c0cba006d0018802240f5a0ba30120819b40ae6057b057c813340cd2014900a5805040cce0847033581fb411da035b00cf4007e0cea001903388001c0ca60c6d0002819dc0ebe001103c28164c0002065100048122c1ade066503278195c005e0669038d8007c05d202df02948285c0cf2050902898252c12b20058800fc0044000a067703c2819d40032067100038194c18da059303af80024005e066904ca819b400020651038d806240d0e0689000f800c404e600a100388071409160d6f0672819ec0cca064f03408195c04ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6530636800440002065100048122c1ade000505c980804108e06770026819e403120665034381a240c9e0681032b801140006003d00f1800c40cce016300b981fb417d6) (ReplayFast.packedGroup 0 0x2f808e8003a003f0675000c819c4000e))))
def a22 : List (Nat × Nat) := [(2,0x7c01a0070013), (4,0x7c0140070013), (5,0x17e07f02000fe07a035817807c02f), (6,0x6a83041780b705a82140ea034), (15,0x7c02d4070013), (23,0x7c03a01400700348144026009), (48,0x1920c20580288124091046022811008403881840a2013), (52,0x25c0cf057024411e06e01f00c005e02a), (77,0x35416a09104601c40a2013), (82,0x1d08e060e605a82940cc064)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<1841 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<1841 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<1841 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 58, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<1841 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<250) : outRef i%2≠0 ∧ outRef i/2<1841 ∧ newAt (outRef i/2)=i := by
  by_cases he0_2 : i<128
  · by_cases he0_1 : i<64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases he2_3 : i<192
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<250 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<250 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<250 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<250 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<250 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<250 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<250 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<250 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<250 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<250 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<250 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<250 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<250 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<250 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<250 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<250 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<250 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<250 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<250 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<250 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<250 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<250 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<250 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<250 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<250 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<250 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<250 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<250 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 49, newAt (1792+i.val)<250 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1841) : newAt i<250 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
