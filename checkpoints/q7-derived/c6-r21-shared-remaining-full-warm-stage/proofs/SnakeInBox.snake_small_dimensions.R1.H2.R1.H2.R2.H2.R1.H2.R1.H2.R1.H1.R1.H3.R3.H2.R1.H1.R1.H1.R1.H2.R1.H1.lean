import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4f00616c7e71c70bb82f44c282f80c343c74ebc3ca4ed13bf4ea53a84e8139f4e7b1a91b0482d20af1c63fc8f470a482940a68c620a70ff30ef4f4e3d24f480ee01c5071c1d011c01e90e8463417dc5f1043463517cc5ee17ac3bf0ee439800103c00eec3ba0e9c3a50e9039b0e68399 else 0x61252767001d2549e527870092716ffdd2c5d09b3b5c8d73d6cd5b2e5c84f763fc4ff054c95303dd4fb83dc19fb3edd4fd3f60f726c58fd75468fb453e59d4c92b230c88f1fcc729b366c4cd6d35b8d8735c13dd4f73222c7ef1c931c4c7531e19ff4d499f9c72056e4dac58818c8617) else (if page < 3 then 0x82b620f825f24e8b95f60170465b193a144c9cf258c937226c7ff1cd133850213a614084df272c95f24cc8971fec7320bc7b843450d443680d720b87e1c3dd7c25f9b7e69f867e15f7e7df5f2f7cc5f307c7df1d7c61f16c95b24bc8931fdc72d157456d7cb462d17a45bd280613d273 else 0x55e55ce83cd57557220ee55d95ca83c230493f62f18bc224c912a22c9538e7c41be0de40bd05c40aa0c6419502c834d05990ae0c4cb03276c96b250c8a7202c740d9636a0d98366f2aeca9f294c96724fc8a3201330ccda3319f457d0e4337cfc9ad25b20be25ac98b258609b267c968)) else (if page < 6 then (if page < 5 then 0x6d69b6e943e88e6929a4e699245269da4616935a63a231a7491826ea6931a71916da70a1732c7cb0b2aaca5f278c973252c8e322bc8131d2606583a607d83160a985e8de63729cae3719d8a3768dc271f9e4278c5dcd78d5e623175dca78e5e5a3155e3230f9bf578f8c4674e9c8d57b else 0xc81dd0773f9cfa7509d4e74f1d43752679197e2792cba32c4cab327ac95322dc81b1d472d5ca6725dca0a62e754a632863cb9f2c8cb0f298c9e725dc94f22cc815bc994a1bcb6f6dbd270665439536549a23654b9cca731a1f5c21a1f28bea2e9b5c6dca5116d6db6c6d65b6b6dc6510) else (if page < 7 then 0x4ab12a5b4592a8b71ed0eb7d2d12b6eee05b452dbeb726be43c88f013bcd099423d093b036d5236d2bc1b68ad9daef6bbcb662bbbad32d5cad22b47b556b46b45c77e1e0c7b21e249e8b332cfe1756bb5b3aeceaaebac2379f5e6d79c1e79a0f1e7279ee83e7a02841a57b2e9ca6b25f else 0xb73af60b74eee0b75aee4bdf6f5ebdeed946bc5ad36b79b79b6a1b82b6baed3b69db7fbb42da5bd52ecfbd8597e66e998c61eaf4ebd2ef4ab3916b95bb56bd5b416c4b3e6ecdb3e2ee6afc148952e948b52495f857d6c1fbb2eec44e453925049411bb32bcc503eec5af2aec1bb02e31))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x872a1d3bfe3061c17b05d815e0678186c2d84561107f11fbdaf4b0257f06bd1c081efd7d5df55ad76b5cbfc9f59bfb2e1f7741dca7725e867a1de887431d11b826f24b81ef26bc89d5fb835d58bc9ee08756ef82b82af237576fa9bc96f7f70d6dd170eedd7bb96dd070e2dd470caee1 else 0x9826e12c39f092982f094c396594974ae01972edfcc1ea5ceb7fb0cec1da5d0c3ef078c3330f39576de2955addbc1230cac10f0e3c11b0c6c3864ceb6e30c8908a416b5de38f8e42392c2db0b58dfa388b4ae382b48f040b49b073c0ead29c23f03cc1be2ca8ace2c0c1c620387221e0) else (if page < 11 then 0x9e1677a9de67a39e9e7abbcbef31c26ef2c9ec2f32c272f2ec2631379ebaf30c26b1569d12715bbb2eebbbc704ebba6eeec12eeedc12b12bbbaaef0c136eefc1331349bd668b99f267399c266db8dee34b8f2e35c28ae38c27ae36c28ee39c27ee3bc2865dc981260db856606b843096 else 0xa68299fa686fb3c40f159c5b6f8ea56e953a54a94da54294fa5baf94a5d2972c3d3141a5c2f96a5cf0f5c50af9bc3df140a2b28ccbe2e8c7a32ef86be230e9a346f8cc3b713abe2b0ebc5ac001a2728a0bdaef6cbdc70d4bdbf0d3bdbb0d2bcea826a08681da136851c296852c29b13c)) else (if page < 14 then (if page < 13 then 0xf72ae1c66b18dc62a95da2d316fc5925e7c3bf0e0c3163988d8220b823301ebf3afc2be3dafd67398865beeed94e6925c3cb0dbd33aed091772bf8ab92fcfabaafd0c47f120c48b121c48f124ab22ac2aafaabdaaf2fc4bf16fc6bf27119bf2f11bc586fb5a916a41a902a3fa97f10a else 0x2f7cbc13168ba42d78b562ca8ae6315cab028c06bf3140451a0ee5f5941df4d79b9e557945e2d7821b686d29a6c687179d5ca55de5769554554553f54513ec421103940790174055014404900d400d0003f44fbb3e2cf8a3e20f7c3de4f6325208c322b085e216c84c211c83b20d4625) else (if page < 15 then 0x9b9e74b9d413f15011fb47ece6ff500a6e4a19e7569c126eb6825cc0681c8fa61388f853a88a153a1710233170e532676b735454773345374d7c5324d5c53358dd34958f962d4d853464d08c152e44a672998bf42d40a0828045481490c5106180c7cdacc4b311cc3930acc032fe4be6 else 0xb7eaf66b7dafb7b7e2f65bea2f64be9af12beaaf56be96cc6b386fbcb366ebdb356eb9bc5ecd6bc4eeb3bc36f0bad52eb2ad4eeb0b83acf5b3d2da4b68ed68b1b6cd0b336b3eaf3ebc2af02bb6aed2bb1ae9aba4ae86b9dad36b41acfeb35acc2b2cabdab0ea18685ea16e25f897a760)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xadb199cafe4d68b1f6bfda370edb9e6c7b332b6c7fbbf223360b1ce2a055b3a99de63bb286a3799a43724640878a0416e30c71ddf880b16cc5ab168c1ff130c1fb15bc4bb07dc557153bc5af15c1b3157c54aed4bb5f037bb5b036c4e2ed5c4d7009ba2f158c4e7136c3fb069c1a30fa else 0xb4cefdb0e6bf5526a08007cd1ba76dee1b5de6b757691c7c7735a0a6092931b52eafbadf9de4618e93e0d5c8d9b27e586b9a6bfc08496a6b16a8f9619187fac2632021a886ca11c242574ebfb91b281765b6e66651e834afe847fba5ae64746eaadb96e8f89ed8e5a5b247938bd28db) else (if page < 19 then 0x33604fc82d1ba007ec966258ddaa81e5dbf9901db69a1a6879fa1465ac2d7cc98e08ed65dc83e17a8ec9a0a26303e854bd11eced7a4fdcaa52b9992ba229099fd1ee7a16a67a7766726a90949eb712abf78dec8f9fdef353c6947651b878da00ebfe801ea33a9cec7e51e9de88796a53 else 0xaee2b0fba4a7e65d1964a360edc3520d6be1e92c44b1eae773bbee8a8178ea6ad5dacda7d2a38a7129c89189dd86e5444210f443361cd86f58516114cc44ad12c44ba8e55f777451bfa5ed25329c64dbb9b266d0cd07340cc73318ab81143a1fa63687a07be0acc8a5210a8849954ec4)) else (if page < 22 then (if page < 21 then 0x6bb45969ff59591b4cf111b567a10cdc7a98629dc0afca8027d4cf03ae12b1f9fc59b816428866cc9d96b2129fb6b3c71ca88c5673abc7a2656ec42ba72b1e6a3e417a7053783c15d4fa71a81ead12b18a7be81ba7ae4a57f52b1ca0527f3b19945f1de67deba52e8e1c6ae901ce2e78 else 0x1d187b5a55cf1da9348c83b215d280ee04ba35ab1daab28d3aace0965cb08c90b061af1e867fbaad5dbb1ed94af76ba30e3c7266551b6819b946e504e349a8aaee2b8778e34e5afe6c4a8e420d228c32720b8d6c77996f37c0dca8651292e6516c569f8ce7f31f4c833b7873e6816e97) else (if page < 23 then 0x36b826ca842be0bca6b99acea8f3a7e6b3609651523ce4c6ca68d1340d914aab11ee99a84a79eaa61186a4b56d79a10ea890ba9f839ad121a47512a5b653061b961eb527c257525d1896b0454d9f454acb2fe662777280b3c926f33c95a663a2207a76a5da5a872d46903c7773b85ddb else 0x2d90ab12bc41283bed7d3b382bee07321d53c181e50b682e551ca64779d2925657c8da3b70995594826508f44a1af10771a452095667e812137a02186baa2481ad76e61f114ba944ef9a87d14451c693608557fd20bc258999a65181006e2a3ac3039382063a5529bb085d997a48ee1a))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x30e07c42f0114e2ffcb3c313ca053634aa030bcb592ba0da51ff4cb030a2be82b8914930a4b9504a4a88362290230c8b972ab4bfe2a84adf2fddadb3154b740e503952bce9272fe069a27f06991a7c69e2d28a9a3150a5e1a9a622b2446a274a8a8b2d54ad6307182f3304c3f2c28b0f else 0x1f08b062ad46aa28b8b9e2e20bbf2f94b5b2df06b81aeca1a28357092854c272d3468c28d46bc4e542e11ad8a4011dc28b17e829b2e08a5f2b34ba22dec5d82a66e672de8bd82c1cc421a74391771069c0e4829609eec2e2f84b10286c7f530847c90b5052b2b30a462d30a4b30dca47) else (if page < 27 then 0x2a94beba3a83ab2cc4ae42c04b262c396f13618ae51ad4ad32b80ade2b48b722f48c402cc0c5c31753b32ba4add14a87d22e3a9112b9e916a3de7ec2e64a022e68a692b14b83308051f1ae8a2c2e8cba11adca1830c0c312c08b032afce672c44af72c78324652cc432f6a9d72c5ca0c else 0xa40ca723090b122cbcb6f6994b0c317cb6e1fc480a2acc8e61fa4c3e2ca07d42d60bd32850aa28e2cc1b2e18bb66b10ad830b0b982c54d8a1f6caff2f34b04ae60b162bf98082becc2d2be59ab66be88f3020c0a454ccd53668b402cfcacb2b1cc092e48b933114bee2d8cb2c2eccc5b)) else (if page < 30 then (if page < 29 then 0x2bb0be22c889fe2c64aee1f982211f1c7e02020b5f308810c1f687ee2d84c055c301d61f00a2a76b0c122bb4b412eeca202de4a2928bca5b20081f90744a2827fca003a40a22998c26721a4bd51fa82241f4c86f1f587d8086cafc220e0b52870a779928b1b21b8b5c2a3dc889b3cbe3 else 0x2838be708b0ac3b6fdb34316690720147d91fa022323c0abb201caf409f07ed0a00f541f768ef2ebca1d2e507e3308c5dd31607d56198bfc08b6928b9a8bb41f8883d1f9c7ff2bd4c351f797daa468b712878afd29707e50a3cb542b047eb2f30ba52ee8af62ed487431242890850286) else (if page < 31 then 0xa10b8b09fddbd2e246962b3a7f02b2869b2a38bc31ab06a828dca6c08a82db08a47d01f3ca623010bf51fc94a099d4a6db86484030a8c0708942660a0c28229f82281f38b8f2f5ca132f2c7f429a82261f7cc1309ccb1c1aa4a1f2b20a0b6cc664c2abca032dd46941a946bd84d6a74 else (if page < 32 then 0x1f707c628b4b2429487e42c80a6529508342ec86ab2c2c540200cc331f302872dd86a12f80a061a8028d2f088333158a912bacc532cec22b2d823e9288422e201028e0a28aea6f7d8252cd85e12fd8832202428831347fa1fe0b8a30b8ada2c2425e2c207e12c8c7f72d2c6a32a1cb1f else 0x340e1f2c7fb65007f931188012864b8c28407cd3130bde1f28a332fa4a532ce4ba01fb0a711ff8acf049c47c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x29404f0428017006010a03340b404280e3042809004280fc02fc10a04280aa042802a00c00c2042810a03700ea007410a004810a0428092027009300b400a01cc097032410a03ac01c021001e0190060014c105042808f04240440150007018800001c80650014078018c0660148026 else 0x37c011041010a01540c50030015029c0d1042810a04280e9038804e039000101bc0ae00bc00400e002e030408600b0098013401400a006a031c01900dc07d042810a042810a0408051042810a042810a01d404702f810a042810a016010a039c034028001f00c410a042806c0120074) else (if page < 3 then 0x3f408d03bc10a025810a00c810a04280bc029010a042810a00f0013042810a03cc0e604280c6022803f03c8020034803d02b409904280c0029810a042800f015c0850200027040c077008c00b01c4079042808c00f807c002001603a0091042810a039410100a4010042810a0428045 else 0x428100042810a042804c03f810a025410a03ec03503e410a042810a012807601400b1027408e04280f0042810a028c10a03e80d301a406b00180cf02f410a02dc0b2034010a02e40b803fc0d9042810a042810a012c05d006c08201b410a04280b5042810a042810a009010a042810a)) else (if page < 6 then (if page < 5 then 0x42800e016406e042810a04280af042810a042804601000f601780d8042810a00ec08b021c0e0042810a02a4022042810a035810a042810a02c00f5042800903d010a042810a042810a042810a017c10a02d810a02cc10a042810a042810802880f7042810a036c0a1041c0ec037410a else 0x4280ac02ec089020c10a042810a0428061042810a042810a042810a04280020428039042810a042810a04280da000c10a03e0056037810a009410a0428070042810a01f810a022005a032010a04280ba042809a027810a00680a8042810a04280d5042810a042810a042810a042810a) else (if page < 7 then 0x42810a042810a042810a042810a042810a042810a042807a042810a04280ee042805c042810a042810a042810a042810a0428081038410a042810a042810a042810a042810a04280f1042810a042804900cc10a04280ed042810a042810a042810a042810a042810a042800d042810a else 0x42810a042810a042810a042810a042810a042810a00d810a042810a042810a042810a042810a042810a042810a042810a0428106042810a042810a042810a042810a042810a0428067042810a042810a042810a042805b042810a042810a042810a042810a042810a042810a042810a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x42810a00e810a042810a042810a042810a042810a042810a01ec10a0428041010810a025010a01fc10a042810a035010a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a010c10a else 0x42810a042810a032810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042809f042810a02ac10a04280d7031010a042810a033810a042810a042810a042810a042810a042810a042810a0428068042810a0428021042810a) else (if page < 11 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a033010a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a026c10a042810a00ac10a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a)) else (if page < 14 then (if page < 13 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a032c10a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a) else (if page < 15 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a) else (if page < 19 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a030c10a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a)) else (if page < 22 then (if page < 21 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a) else (if page < 23 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a) else (if page < 27 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a)) else (if page < 30 then (if page < 29 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a) else (if page < 31 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else (if page < 32 then 0x42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a else 0x10a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1bc07e02f013fe02f013803e521199484465006801c00c00520260120022500a801c00c00520260120022500a803400e00600290130092500a803400c00520260120022500a803400e006002901200239014809401352069014809f9014809c013520a7014809e9c06e02f013d380dc052027ce037014809e9c05e029013e701780a404fb80bc052027908426400a0030008403c01c00c004284042019008c1010806402319088f902c80e40330407202100cc600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c008003201600a46013005801c006402c0140044c81640720199901c80640133205901080666407202100cd901c80840333202100c802620050018008002200e006002220090018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c0040011006002288084022009de04f017803e4411e011007d1027804401f0e047013805c01e007802800d1e04f017803e3c09e011007c780bc02200f9e02f008803ec8124032009e4052019004c20190088026100880140060020009003001224092019004c480a40320099202900c802624092011004c480a402200992029008802624032011004c900c804401348064022009,0xef90ecb0e9e0e880e720e0e0daa0d460ce20c7e0c510c220bf50bc60b970b680b3a0b0b0add0ab00a9a0a360a0709d909c3099509670903089f083b07d707730744071506e606b70689065a05f60592052e04ca04660438040a03db03ad0349031a02eb02bc028e02600233020601a201730144011600e700b8008a005b002d0000) else (0x18204101c80c70408203d010e0810407a039c1040810407f8204101f80860408203f010e0810407e0398203f01c8086080fc07a039c105f810407f7e07f01f80befc0fe03f01bdf80fc06e02ffe04101f80befc08203f01bff02080fc06f0407e037017f901c80a40337204101c8067c8104072019b902080e4053e4082039014c101c80a4033e407203500cf20350148067c81040720358203901a8066080e406a029f203901b8067901b80a4033e408203901bc101c80dc03304072037014f203701a8067901b80d40530407203701acdc26b37097cdc2533708ccdc223fc0ee03f01bc101f80e406f3603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d8070037019009802d6e03f01b809fb80fc06e0279a84a66a1199a84466807401e00e006a0320120052680b401e00e006a0320120052680b403a00f006a0320120052d40ea03901af501c80d404b6a03d01c80d65e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc04c00ede03f017803f780bc04e00f,0xcd10ca20c730c440c150be60bb70b880b5a0b2c0afd0ace0a9f0a700a420a1309e509b70989095a092c08fd08cf08a108730846081807ea07bc078e07610733070506d706aa067d064f06390623060d05f705e105b30585052104bd045903f503c603980382036c035602f2028e022a01fb01cd019e0188012400c0005c002e0000)) else (if page < 3 then (0x1c40a204f024f1028813c09b4409e04d024d3c26bc40de051027d3819c06e02f014009e04a02353819c06e02f014009e0460075f027812c01f3c096047007df028813c0974d0a0d3426f4d09ad342534d08cd342234c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199606b026812f5813c09a04ba4850692137a484d692129a4846692111e20690288126900c803401600a00490230112900c802c01400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220023481640a2049d2059024811e4811c08a009d204902381171c0ae04f023e702b813c08f8e057024811f3815c092047ce04f024811eb813c092047ba0550268117140aa04d022e502a813408b8a055024811728154092045c5026812408b5409a049022d0426f4109ad042534108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c004182081020808704102041018e08104072021,0xd390d0b0cdd0caf0c990c6b0c070ba30b750b470b190b030aed0ad70ac10aab0a950a3109cd0969093a090c08f608e008ca08b4089e0888085a07f60792072e06ca06660638060a05dc05ae057f0551052204f404c60498046a043b040d03de03b003810353033d0327031102fb02e50281021d01b9015500f1008d005e002f0000) else (0x1c40d2049014f903881a4053e40e2069024e90328124053c40d2065014f10348194093a40ce049014f1034819c053c40d2067024ef81fc0be04fdf03f817c0afbe05f02b813ff817c0ae04fdd03e817409bba07d02e8157e81740aa04df906c81e40b35806c01e00c005902b0120031b207902c8067640f2059024f902c8124033e40b205500cd902a8124033e40b2055024f902c815c033640ae04900cf902c815c093640ae05500cf902c815c0ab640ae055024d5c2ab570a0d5c26f5709ad5c2535708cd5c2235606b01780b0057029011802d5606b01d80bc05802b814802d5606b01d80b0057029011802d5606b01d80bc057029011802d550a7d5429b550a4d5426f5509ad542535508cd501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402c01540a404400a6a81d40aa045d502e815408bd40ba05902add02c815408ba20710288047440a2049008e881c40a2049e205102480478814409a011a204d02480478814409a049e205102780468813c092011,0xbed0bbf0b910b630b350b070ad90aab0a7d0a4f0a2009f109c2099409650936090808d908750846081707e907bb078d075f0731070306d506a70679064b0635061f060905f305dd05c705b1054d04e904850421040b03f503df03c903b3039d0387032302bf025b022c01fd01cf01a101720143011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xf207702b80dff81e40ee037fe07903b815fe41ea07903af5032815406bf40ea05501afd03a819406bf40ea06502afa81e40ea035f503c81d40abe40ea05501af903a819406bea07d03c81d7e81e40ea035fa07903a8157e81e40ea065ea07302a80d7e81d40e6035fa0750398157c81d40e6035fa07903a81cee2157b88556e214db88526e2141b884dee2135b884bee2129b88466e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030f104081c4063e20810388147c40e2069028f882040e20698103881a40a3e208103881b6040e206f028f103781a40a30207103781a7c41de071037c081fc0e206ffe06f02780bff81bc0ce02fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067017f1037819c09ffc0e206f033f103781ac05fc40de06b027ff03881bc0d70207903881a7c81a4092029,0xb980b6a0b3c0b0e0adf0ab10a830a550a2709f809c9099b096d093e091008e208b408860858082a07fc07ce07b807a2078c07760760074a0734071e070806f206dc0678061405b0054c04e804b9048a045b042c03fd03ce039f03710342031302e402b602880259022a01fc01cd019f01710143011500e700b9008b005d002e0000) else (0xbf8466fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81dc0de03fff03f81ec07ffc0f605f01fff03d81bc07ffc0f607701fff03d81dc0df0207f03b817e040fe077037df42e37d0aadf429b7d0a0df426b7d094df42337d088df01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e4081fc0fa07bfb03e81ec0d7f607f03e81eff81f40f6073bc85c6f2157bc8556f2149bc8506f2137bc84d6f2129bc8466f008003c81d80e806802c00e2f00f804001e40ec0740340162f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f205901cfc81e40d2059f904081e40b3f207903a8167e410207903afc81e40ee059f903c81dc0d30207903b81a7e40f207703af903b81d40730207903b81d7e41ee07903bc081fc0f2077f703b815c06fee07f03b80dfdc0fe07702bff03b815c06fee07703980dfb81cc0ae037fe07703980dfdc0f207701bfb81e40ee057,0xc700c5a0bf60b920b2e0b000ad10aa30a750a470a1909ea09bb09a5098f09790963094d09370921090b08a7084307df077b074c071d06ee06c006aa0694067e06680652063c0626061005fa0596053204ce046a040603d703a80379034a031b02ec02bd028e025f0231020201d301a401750146011700e900ba008c005e002f0000)) else (if page < 7 then (0xe10608284043c20a10488087841820a1048f08284132021e10608284133c20a104c8247841820a104ef0828413a091e10508274133c20c1050827f8414209f048f0828413e099e106c8284133b00b8050026412c0940446c02e014009904b0250031b00b8050026412c08800c6c02e014009904a0220031720a104c80668413208900cd0826412a0199904b82541134209904b82575816c09e04b824810c016d705b825c10fae0b704f825f5c16e09904beb826412e087b704c825c10f6e09f04c825e7c132097043ea82d412a085d505a826412baa09904a8216d4132095042da82741320959d04c825410bc20d10508246c01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208c04400428412208f008e8824411e08def06782bc11f9c09e048023c1140860076782bc11e087cf04f824411f5e09f048823e7c12208f043f483241520898082040f20418103c81c40830207d0388106040fa079020c081f40f20718103f81c40830207f03c8106040fe079038c081fc0fa0418103f81f40e30207f03e81e6fe171bf8526fe137,0xcfc0ccd0c9e0c6f0c400c110be20bb30b840b550b260af70ac80a990a4309ed09970941091208e308b408850856080007d107a207730744071506e606b706880659062a05fb05cc059d056e051804c2046c041603e703b803890333030402d502a602770248021801e901ba018b015c012d00fe00cf00a000710042002c00160000) else (0xb905a82a4133f20c105c82d7041720b504ce082e416a0a9f905c82dc133f20b905b82a7e41820b905bfc82e416e0b5c105f82e416fec0be05c02dc1640a604b7b02f81700b7059029806dec0b805b82c814c09601b7b02f81700b7053025806dee0b704b80dfdc16e0a704bfb82fc16e037f705f82dc12fee0bf05b829efc16e0a704bfb82dc166037f705b82cc14f6e0b3053825fdc17e0b7059df82dc1660a7f907a82e416b780b805a82c814809401a7a02f01700b50590290069e80bc05c02d414809401a7902e816c0b30510248065e60bb05a82cfcc16e0b5059dd82dc16a0b3ee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef057829c11fde0bf057829efc15e0a7047fc83a41720a9e805c02c01520a60520222e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a404400a3a41720a9014f482a414e029e9054829c1137e0b7057829ee416e0a9053f302d81500a7051021804dcc0b6057029c1440860137382bc14e027b7057829c04fce0b7057829edc15e0a7043db82a414e027e705b82a414f6e0a9053821f9c15e0a9053db82bc1520a78083841820a1,0xef40ec50e960e670e380e090dda0dab0d7c0d4d0cf70ca10c4b0bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1096b091508bf0869083a080b07dc0786073006da0684062e05d805a9057a054b051c04c60470041a03c4036e033f031002e102b20283022d01d701a80179014a011b00ec00bd008e005f00300000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xec06e03341940c40460133b01b80d0066831011804cdd066832c18bd60db066832fac19e0cd065ed833c19a0cbd8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41b20c9044f48344192049e90648314093ae0cf063811f2418e087023eb832418e087e706b832418f9e0c9063811f3c1920c7043eb833c1920c7e406a03301900c506101135418a085022e4831410a045e5064831410baa0c90628217941aa0c9062e6832418a045d5066832418b0006082f81780b80580282000c105f02f01600a00204001820be05c02c01400408003041780b80580280081820b905081070417a0a1020e082fc142041c005f82e816c0ae04f00fbf81800bf05d02d813c03eff05f82bc13ffe0bf05b82befc16e0af04fff82fc1760afbf05d82dc15ffe0c105f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bf0417e0bb01fff830417e0bbc105f82ec15f820bf05d82dfe41720a901cfc82e4152099f906082e4073f20c105c8267e41820b9054e082e4152099f905c82d4073f20b905a8266e416a0a901cfc82e416a0a9,0xd980d420cec0cbd0c8e0c5f0c300bda0b840b2e0aff0ad00aa10a720a430a1409e509b609870958090208d308a408750846081707e807b90762070b06b4065d062e05ff05d0057a052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfe106f836c0bfc20df06d833f841be0db06bfe03741b40d406602700b9fa0e106e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337841ba0db02efe83841ba0dbe106e836c19bc20dd06d8356020f90708367e41c20d902cfc83841b2099e106c83240b3c20d90648267e41c20d9064fc83841b20d5e106c8354193f20e106c835f841b20d7064f083641ae0d5e106f83641afec0de06c035c18c09602b7b837c1ae097e106e83641abe80dc06c03541a40c402a7a03701b00d506902500a9b20d50628257681ac0d40698308124052f206b03501a60c2049014bc81b40d60698308124052f306b83541a7b60d706a834f841a2091028f883841a2051f10708344123c20d10648147841a20c9048f883841a20c9e10688334123e20e10688337841a20cd064f0834419e091f1070834419fc20d10678327841a20cf066f703781a00cf065031809dbc0d0067832818c08e0277703781a00cf065023809dc20dd0688337b01b80d0066832818804cec06803341940c40460133b01b80d0066832811804c,0xdbc0d8d0d5e0d2f0d000cd10ca20c730c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098a095b092c08fd08ce089f08700841081207e307b40785072f070006d1067b062505f605a0054a04f404c5049604670438040903da03ab037c034d031e02ef02c002910262023301dd01870131010200ac00560000)) else (if page < 11 then (0x1fc0f007783a81cc0ce0377f03c01de0e606702b80ddfc0ef075039819c0ae03777833c15e06fff07782bc0dffe0ef06781bffc1de0e7057ff83bc1d60afff07783ac19fe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067ff83c41de0e7f107783ac0dfe20ef07582bfc41de0eb067ff83c41de0ebfa07703b01d60ca05501abe01e00e90730390190068f90748324153e20e906482a7e41e20e9054fc83c41d20c9e90728324153f20e907282a7e41d20e5064f883a41ca0a9f10748394193f20f10748397a41ce0c9054fc83a41ce0a9f9074839c193e20e907382a7c41d20e7064fc83c41d20e7f607703a01ce0c6053019a000e106f03701b00d00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20d1050f083641a20a18083841ba0a1e106e83441430107083741a3c20dd06c8287841ba0d9068f0837c1a20a18083841be0d1e106f8364143c20df06c8347841be0dd050f0837c1ba0d1fe06f83681ac0ce04f017b7c1ae0cf02fff83841be05fff070837c13fc20df067817f841be0cf04fff83841be0cf,0xd9d0d470cf10c9b0c6c0c3d0c0e0bdf0bb00b810b520b230af40ac50a960a670a380a0909da09ab097c092608d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e0058a053304dc0485042e03d703a703780348031902e902ba028b025c022c01fd01ce019f0170011a00eb00bc008d005e002f0000) else (0x1fe0fb07981eff41f60f303dff83f41f607bff07e83ec177fe0fd07d836ffc1fa0fb075ff83f41f60f38003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483640f3f20e906c82e6020f907481e7e41ea0e903cfc83d41d20d98083e41ea0e9f907b83640f3f20f706c82e7e41ee0e903cfc83dc1d20d98083e41ee0e9f907b83d4173f20f707a8367e41ee0f5074ff03dc1e40e606b02d80edfe0f706b81dffc1ee0f305bfc83dc16e077f907b835c0eff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc16ff20f7079835ffc1f20f7079fe83d41aa0b5f907a82d40ebf20f506a81d7e41ea0d505afc83d41ca0b5fd07c83d416bfa0f907a8357f41ea0f305afe83d41e60d5f907a83cc16bf20f50798356000f107703b01d00d00584001e20ee07603a01600708003c41dc0ec06802c00e10007883b81d00d005801c3c41d20d1038f883b41d2071f107683a41a3e20ef07481c7c41de0e9068f883bc1da0e9,0xda10d720d430d140ce50cb60c870c580c010baa0b530afc0aa60a4f09f809c9099a096a093b090c08dc08ad087e084f082007f007c107920763070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a50276021f01c80171011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0xf906082240f2041004c02080ff83fbfa0fcfd83ebf2078fb81dbea0f4f883c3be05eec8363ae0d6ea8353a6052e881439a04ce481238e0c6e083037e0bedc82e36e036da80d366032d780bb520a8d3809b42020cc80632e016ca805322090c7803b120888083841820818083c41c20c18083e41c20818083e41c20c18083e41e20e18083f41e20e18083f41f20e18083fc1e20e18083fc1f20e18083fc1fa0e18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0ef06f82fffc1ee0df05fff83ec1be0bfff07d83bc17ffe0fb077837ffc1f60f705fff83ec1ee0dfff07d83dc1df0007e83e81e80ec06e02f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41ea0dd03efe83ec1ea0dd,0xa3c09f309dc09c609b0099a0984096e09580942092c0916090008ea08d408be08a80892087c08660850083a0824080e07f807e207cc07b607a0078a0774075e07480732071c06ec06bc068c065c062c05fc05cc059c056c053c04e5048e043703e00389035a032b02fc02cd029e026f0240021101ba0163010c00b5005e002f0000) else (0xcc026004f20090013c3009e001000276c036009da00d00275c02e009d400a0027460138c02730018009c8004c021160139802fec1f20f103d81e40e3f20f106f81e40e205ff9078835c0f207102bfc83c418a0790388117e41e20c103c81c4083f20df06081e40be041f106e83040e205d020fc83441820790288107e41920c103c8124083f20f105b81e40e2037f906082dc0f204101bfc83c416a07903880d7e41820b503c810406bf20f105781e40e202ff905b82bc0f2037017fc83c415207903880a7e41de0a903c81bc053f20c105481e4082029f106082a40e2041014fc82fc15207901f80a7e416a0a903c80d4053f20c105381e4082027f907882640f207100cfc83241320790248067e418a09903c8114033fa0c104c81f4082019f906082640f204100cfb83041320770208067c41820990388104033ba0c104c8174082019c9060826409204100ce383041320470208067e416a09903c80d4033820b504c810406a019f905482640f202900cfb82a41320770148067c415209903880a4033920a904c8124052019c1054826408202900ce0829c1320410138067e418209103c8104023f20a904881e4052011c10548244082029008fc826412207900c8047c413209103880640238a0990488114032011c104c8244082019008da826412203500c8046a41320910148064023f20a904781e405200f,0xfd80fb60f940f7f0f5d0f3b0f190ef70ed50ec00ead0e8b0e690e540e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 15 then (0x710368197881b40d7ec0de06bce047013f7033809fb819c08fbc0ce047ee06f033e9033809fa81a40cbe6073eb035f3819f940cbf407a035fa04101ec101e80d7880c4023c408203182031008f101880a710148046080c4053c406202fc405e01182031017e202f014f681b6f407bb401bb407be8037680965006fa025ac01be80aeb012d580af580bc0574a025ca029012ea029012db009f6013f804fa013a6013cc0277009d40271a00d9a011006c9804e600798017811bbff80fc013fc03e004fe00f0013f0038004f580ac013d402a004f3809c013,0x6b70696067506540633061205f105d005af058e056d05580543052e051904f804d704b60495047404530432041203f103d003b0038f036f035a03450331031d030a02f602e302d002bd02aa029702820261024c022b020b01f701e401d201c001ac0199018701750160013f012a0118010600ee00cc00aa00880066004400220000) else (0xfd05e8277f417a0b5bd05a8277f41820bdc105e82770417a0b5fd05e82eef41760b5c105e82efec1760abfb05f82eefc1760b3bf05e82efb01780b00550290119da08ded05ede8237b414b4a08dbd052f682aeac11b7a0abab052f582bc157760af055da829410bca0a9052d4829410b6a0a9052ef82fc13fbe09f047df827c11fbe09f04bdf827c12fba09d04aed02e813c09c049022b3412208d9d04882364411a085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087c504a82171411a0859504682171411208595044821634112085c20510248114086042438217d81dc0e7ec0ea073ee075039fd0368137881b409bf40e206d,0x860083e081c07fa07d807b6079407720750072e070c06ea06c806a6065d06480633061e060905f405df05ca05b505a0058b056905470525050304e104bf049d047b04590437041503f303aa0388036603440322030002de02bc029a027802560234021201f001ce01ac018a01680146012400db00c600a500840063004200210000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x1840b5051026412a092045021bd01700b50590250069840a204c824812208a044ec03581700b605a828013a099049006002dfe0fb075827813809204564830814409904902281130007f83e41ec0de06c030817c0b805a82880fc078d806b83081700b505102801320920450220031fe0f907b03c41bc0be03f01bf8419e0c1058024411c08c0084d016807401c00d4064014ff07e83ec13c09c049022be817c0bc05d82c8155c80d4066031418408402a8136e00f004001fc0e206b02800c2fc0fe06f82000fe076037013c07d0007883b81d80e106782c00e10006082f015e0a003f80fc06f0007083701b60d806b82800c10007c83841b80d006082640c1fa0e106e82e813c0920454001fa0fa07a03841aa0bc03e4001c20db06c0340140060a403200f206802b814009e04900450018007f03e810407c03001044012004f02680bc0400118003c41d00e106682c00e1dc0da05f02c015e0a604f027012402e9402a00d003801480980110006082f816a0a90206e034019a0ca0620133ec1ee0f3fb07a83cfdc1ea0f3fd0768337f41da0e5f10768337f41e20edf10768397b41d60cdfd07683afc41da0ebfb07582afbc1d60abef075832fec1de0ebef07683af9c18e0a7f7073829fdc1ce0c7ef073829fbc1ce0c7f7077839fa41ce0a7f7074839fa41ca0c5f207503981c80c20517983afcc1cfd60e7fb06f836f7c1b60cbdd06d832f7c1ba0db,0x10550ff20fa90f530ec90e730e1d0d780ce10c7e0c1b0bc40b6e0b250ac20a5e09ed0989092508c1085d080707a3074c06db0677062005c9054c04f504ab04620440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000c700b2009d00880066004400220000) else (0x9402a00d003501800a4032008d805a82801320960440063fc1fa0fb07082841240910457c83c416a0a905302230416a0a90530220051b00d006483181880a90244401c20d106480c00400110060022800c0040010407c0380107c83c41820be0548280081e20e106082f81780b805802833815c097047822810c04f017e3029812c08e044021e000c105a82c01400990205f01f808003e81d00b804d01e7e83e41820b805802800810006082e01600a001e80d66a0f004001c40d806802800c3fc1f20f407883a01700b703c7a03041700b505902901299809c0480234114084d7064829813208e044021e000ff06082f01700af0207c82f01740b805b02d41480a204a02480680328003fc1f20e706c0324170078a403200d00570280124088008ee06f034019e0ca057027812008a02700bc023c20dd06a82e813c0920455f01f808003e81e80e805cff07c83dc1ea0f1077830816a0a2c2054828813209204502262009002800c004a0110070023b818e0be057821c05d0007f83f41f20e106682d413c09c049022a000f907503a01cc0d806102e016a0a203c7d83d01780b805b02d41480a204900d0065f60b60598288124032c7061029c1440920450213f81e00ef076839819c071027f802a012008003881b00a004901800a404c020008f802b812008003881b00a004f01800bc04c020008fbc0fe071b882a012006802800a404c0200088023601a00c906302200e2069014e483081440920488228113dd03e8157e41e20ee07603641a00b00387a02e016a09404680d3e41ea0f107683981840b50514001f20f407983601780b805a82900f00348003c41dc0e806801c3081520a20490244114089f004802000e206c02801240520200088033f41f20f507503981840a2f907a83a81cc0c205a828a000c105e02e015e04001fc001fe0fa07b033c17c07ef207883bc1c80c2057828a000ff07c83a81cc0e406c03081700b505101e2000ff07c83c41dc0e806c03081700b505802880f0070ee06c030817c0b805a82bc1440a004c82481140880170063b817c0af053023805da00a00488238110010e606b033818e0c2043015c09f0007f83e41c20d806b830817c0b805a82880fc078,0x194018dc1886182317da1791173b16ca1673161d15ba1557150e14b7145313fd13a6134212df1289124011ea119310fc109810340f9d0f470ef00e800e2a0dc60d7d0cf20c670bdd0b940b3e0adb0a370993097008f2088f0839081607b3076a0707067c063205dc055204fc04a6044f03f803a2030a0258019a0151010800a50000)) else (if page < 19 then (0xaa03500fa07402c015409a04900a53019807d03601540a004d0248033381900c7061029c10c04f024de01f008003e81e40d005502480e29011006402400d0050027812c0920440180044018008a603300fa06c02a8134092011a603300d805c02a8134092011f907883041780a004c8103e41d00cf06683241840a204c82481140488003fc1820bc0578280081f20e106e03401920c10500183e41c20c105e02a4140040ff07c83841b80d8068033c0c10007f83841b80d8068033c0c1f20f10708334152070e805782a414808804380a35c1920c7061028812408a04253418008002080f80780380187f83c41c20dc06b8280132060b803c010007103601a0092030008fa02f016a0a904c825006940060020008203c01c0064023dc0be05802bc15404f017004401ff20d805b82801320880438062000f1074034017a070f907883841b80d805002440c140060020008203e01e00c0033d00b805b82bc1520a401444012005002480c00400190088033e41c20c1050026412808700c4001f20f407883601920b803c5f01f20f506a82000fa06c02e00f3a01920c205c02dc1600a90510248114028f405e02e016a0a904a00d3fc1ee0ea072035c1840a28003e41e80d806482e0152078ff07883b01d00e105802bc0e14c06601700a004d0250113a183c80e50007f83e41c20dc06b82800c1f20f106082f01700a00205c02a414c08803c81c40d3fa0fa07a03b01c20bc03e7402e01520a604400a3fc1f20c105f02f01600a004cc001fe0fa074839c17c07ebe03f00fa07903601700aa041ff070837c17409c049022bfc1fa0f107402c015e0708003c41dc0ec074038419a0b0f906c035c1840b505102801320920488228031d00c205c02bc1520a20490228110028e805c02c01520a404380a34019e0af0488230110010fd07883a01a00c105801c3241840a90510248114089e806c033c19a0c904402140910007e83e81c20cd05e01f2000ff07b03981c80de06102f815e0a204f027012408a03f7f83ec1e609e04e0248115d00c205c02dc1600a9051024811408801470830417c0bc05c02c0081d80e106d834019e0cd0460132000fd07d03d01b807c,0x18dc186b17fa179717261674161015ac155614cc1475141213bc135912f512ac125611f3118f112c10bb106510010f910f2e0ee40e810e1d0dc70d560cf30c8f0c1e0b940b3e0ae80a840a2109ca09a5094108eb0895083f07f60793073c06d80682062c05c8053104b4045e040803b2035c02f902a201e3018d010300ad004a0000) else (0x37817c0a004f8264122087c40520250118088042ff83c81e20ef07203081450007f83c41d80e705802a40e17e07f02000fe07602f013c08202ffe077030016c0b0057829813c08e01f00bbf816c08003f81d80bc04f01c00dc05e02900b4001fe0c105e02dc1600a004cdb82c015e0a90520264110028ff05802bc1540a604700bbb41a00a00488220021fa0fb07883a41920c205102781380920457e83ec1e60da04f027012408af207883a81d20c9061028b6016e0a004c8250110018fd07d83981c80db061028b601ae0d006783241880880246c031414009904b022010a018ec06282f01600aa042fb03cc16e0b5053026412c0368003f41de0ec07303901b80c205e02880f90007e83e81d80d505e01f3fc1fa0f106a82f013c09c04902280f9fe0fd07a03c417809e04e024811407cf905e02d415209403e81d40ab0007f83e41820bc05b82800810007c03041780b405802a014009802000e2f60aa03500e805c02b011002ab20aa03500e805c02b011002a1e0aa03500e805c02b011002afa0f203d01d80e807302900caae0f203d01d80e807302900ca6a0ea03d01b80d806b02500aa320ea03d01b80d806b02500aae20e403a01b00d006502200922206c01e00c00540240064d40d803c01800a804800cb881b007803001500900190c88120d20294081ef831808def0ed417c03eed07160b801c71435f05902c00640308b843306c01624d11741d0068c3812c016e060ea07303900d406603274238183981c80660324ea261cc224debc337cd861f3ac200080a0030008203e01b80d40600208003e41d00e106a82e00f0075e106e035c19e0cd05002640c1ca0dc06a834019a08c0266e03401840c1051028013a09100846013005702480e006e01900a0022500a8034012407003501480468010006082f01700b0050020007803800c8046f01700b505202500fa07903ac001fe0e106e033c19a0a00306c02dc1520a004c822010e018,0x164e15f815af155914f5148413fa136312ff129c124611fd1173111010ba1064100e0fab0f480eff0e9c0e110dba0d3d0cc00c5d0bf90b6e0b0a0aa60a4209de097a091608b2084e07f707a00749071706e506b406830638060605d405b00557050b04f304db04c404ad0488042403c0035d03070297022601c2012a00c700630000))) else (if page < 22 then (if page < 21 then (0xf906b82f81700b7053026406d2e05701fc0ce03e01800bc05200eff07c83c41d00d005781c3e41e80bc05a826410a034f906c03401840b5051028013209204882281100180087c83601aa0b50500264110018d806803081700b005102801320920488228030010f107781fc0df2805401a007a0380148023c41c20c205102641240910460228021d80e1068033418808c02e8133fc1fa0c10578280081d00b805a82c01520a60447f83c41d80d00678304160070d505202641180880428117601aa0b5054826412c08800c6b832416e0a6047022010faa0c905a8244110085ff07883b01c20d005802bc0e1aa0bc05c02d41640a401a4b815c04101b80c005e02a014803ae016a0b204a01f40f2075ff07702c015e0aa053010407e0378003681820bc05802bc14009c0490228081b40c105f82bc1380920454001fa0fa07503981b80d506102880f9d40e9072030817c0b805b82d414c0a204b00dba01b00cd06483081600a204902441140880240043fc1fa0fa07c83b016a07cfe06002b810007f03b017809e041017808001df20d805a828013208804280634017a0a00488220021fa0f905a826410a034fd07d83981c80c205e828813c09c049022be41e40f107503a41840a2c405a8264122088042ff03d81800b805b82b814c09e04b00f806de80dc06d83601ae0d504a0152000fd07c83b01aa0bf05e027813809204501f25c0ae03700f807a030017809be41b00d505a826412c08800c4001fe0fa07b03ac15e07e01fff83f41f20f407602f013c09c04902280f9fa0f907883a01a00b00387602f016a0b0055024410baa0c90520264118088042ff83f41ea0f1077830816a0a203e7f83c41d80e806802c00e1fe0fd07883bc1cc0e406102d414407cf606f035c192099043815b5c1a80d00660324184099044021c0aa04d0246202d41280910440217fc1fa0f1068033c160070ff07e83c41a00b005781c35c1aa0d305d02781380920456102e01600a9053028812408a04402180519e0c906102c01440a004902441140880084001e40f107603a01c80c205802bc144070ff07e83ec1e20ef0720308145fe0fd07d83981c80c20517403601aa0d006483081440a004902441140880240043fc1f20f707503901840a28003c41d00d005802801220880380043e41e40ea07483241840a2,0x1a841a2119b0195a1904185317f0174c171d16c6164915e6159d154714e4148e142b13d5138c132912d31262120c119c111110bb103d0fa60f020eac0e150db20d690d200c960c400bf70b6d0b0a0a720a0e09ab094708bd0867081107bb074b06f506780622058b054204ec0496043303a9031f0294023101db012a00d400560000) else (0x2000fd07a037014009104702200f8010e106782bc1400910460043fc1fa0f907b03a01b00d503c6b83241840b805a82881400990490228031fa0f907a03b01b80c103e4b815c07102780f806002f0150047e41920b7050026411008700c6c03401920c404401c40d2029e807083241880990488220091f20f106803241880990440122000fd07c83d01b80d806102f01700a905101f00f1aa0c40548264122088042ff83d81e20e106782f80fd0007e83e81f20f607a03a01c20a103e01e2000ff07d03e41c20d705f01fa900c8034015c0aa0500278134093cc0b6057029c14408601b80bfb81a20b005782a814c08602780b80236c0a803b00f807003701800a404c02400b0023841a00cf06682f416a09e04e024811808a0267083341600a004882200210007883b01c20cf05781c2000ff07b03b81b60be03f4001f20c105b82c015e0a002078833c15e0a00488230021f20c906102f41700a90510248114028ff07c83041700b0050027c081c0c0e4071037819009fb00c205c029c1440a004c825812408a00c4001c20de06a8340140060b805802a414808f04380a2000f1076039c1a00b00387c83c81d40e906102a4145e40f107503a41840a90517782d814e0a2047821804da209e047821809e011ff07e83d81dc0de05f01fbb81bc0cf066831811c04eff07e83041780b80578102e00f004001c40dc0680285d82dc1600af053023805dc0c0e406a0330192000fd07a03b01b60bc03e440120050010004401c0089402a00d004901b80d40520119402a00f204901a80c00520088003841bc0d806800840320119b03dc16c07f01c00dc05e02600b7f83c41820bc05c02dc160040ee07682f81600af05300ba000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303901c60e006f83701b60da06c835c1a80d306803301960ca064031c1880225f01f20f505a82000fa06c02e00f3e41d00d806a82e016e0b504c825c0f0034ff07c83c41d00d805c02dc0f10007c83601aa0b805b82d413209703c00d36817e0b304f027012408a8003fc1f20f707903c41d00e406102c0144070f907883841920c206082881320920450220090018fc05a02000fa06c02e015407803801a8090029f80b404001f40e806c02e00f00700350120053e41b00d506102dc1440a004c824811408800c7c83c41d00e105002441100700085f02000fc07c83d81d00d806a82000fa06c02e00f006be40f107683981840a2,0x1c1e1ba01b4a1ae71a5d1a071996193318d0186d180a1765170f16b9162e15ca155914f6147913e2134b12f5129e124711e3118d111010ad10610fd70f800f2a0ed30e7d0e270dd10d880d320cdc0c860c2f0bd90b9a0b430aec0a880a2409c0094f08ec089606ab063a05b0054d04c2046c03d4033002990202016b00fb00490000)) else (if page < 23 then (0x2d8130097049023c10c016ae04801fc09e04901f00f405e0110047e83e41d80e106e02f016a07ce106682c01400910470223fc1f40ec075832815fd00b805782a4148088043e683241840b5051026412408a042c001fa0f907b035417009903c4001fe0fd07c83981b80c205e02880f9880c20548288132094049023011408588024009e04d0180080022008a001fc0fa04101c00dc060020a003000fa07902080c0040019c005a010407c03801a80c805202000a4001fe0fd07d03cc19e0be05e02ec0fc07ca0030008203701a80c005e020a403200d0055028012408c008f9064830815e0a9051026412408a0147f83ec1ea0e6072030814409e04e0248115fa0f207683981840a2fd07d03941c20bc05a81f2000ff07d03d81d60de03f01be000ff07d03d81bc0af03f50018007d03c81040700300107f83e41d00e106c02e016e078ee05f02f415e08e0177f83f41c20de06c034019a060d805a82a413209604402140317807c02000fe07903a01a00ae0558003f41f40f907303701840bc05101f3601840bc05c02dc16a0a9053828813209204500d003140060020008203501800a40410007e83e41ec0d805c02d40f14006002000fe04101b80a4041dc0ed05f02bc11c02e9402a00b204901c00c00520260127403081700a905102801240910450220050010ec06e034019a0c40488132dc16a0af054822005110048013409203001000440116e0b505802a414c0880147c030010007903b01d00d005802080f80780300107b02f81700b7054826410e036a082b812006e02800f806002f010004401dfe0f1076038415e0910387883241840b8054829014409204500a3841b80d505e027413208c8003841b80d806782800c1fa0f106082f81400408003c41dc0ec06482c00e1ae0d505c02dc14009904a00638181f40e406d0336b83541700b5050026412c018e0607d03a81a80cc035f906e03541840b805a828814009904902280a8018e806b834019a0c906102881320920450122000ff06082dc1400990207e83e41820b005002640810007e83b01c20d505a81f38419a0c10500274129f20f407083701aa0c404a0153401840af05102801240910450220021f20e1060826412c0910440062000c105f02e0140040,0x19ae195818db1878182217d91783171316af163115b4155014ec1488140b1380131c12b8123b11b11168111210ae10570ff30f900f470ee40e810e100d920ce10c7d0c190bb50b6c0afb0a640a0e09c50961090b086708040779072306a6065005f905b0055904f604b704540408036402da0283022d01d6018d012a00ad004a0000) else (0xfe03b815c06e013b605a02b80dc03e01c00c004c024009cd816c03e01c00bc0520138d042813000df20e1060826412808800c50017e0b7057820008203c01c00c3e41e20ee074038419e08df907882dc1600a905302901111007f83b01980b00480124082030017004401c00c0047e83841a00cd0620230099c20c906082e01320960440062200d0058028011808802800c0040011006002300150080034010407003501800a4040008b8830015008003401040700300148080011f20f105a82c01520870147e83e41c20cd06482800c1f20f607403601700810388107f41f20e806c030416a078f906a82f01700b504280d2e00f004001c40d004f0178047841ae0c205c02d41440a004c824811408800c5c01d20c905482000e204d008c001820be057829814008e02000ba2009003881340400110044401a00b0050022010a0500128080022008d406601f40f207102c01540a004d0220050019b40c105f82bc138087e106682c01400910438043e41ec0e806c035416e0b503c7603a41b80cd0648230098049f907a02ec16e0b504a00d2000f107603ac1a00cf05801c2980cc03e81c40aa0500268110019b00cf06683241880880438123841aa0cf06683101820ba050827810e04c8003f41f40f907602d40f9f20f1070832418c0880245c01e008003881b00a004f017fb82e816c0b305102480654006001e40e204101a80c00410007e83e81f20e106a81f3e41ae0b704c8250110018fd07c83b01c20dc05a81f2800c0040010406e0350180083e41d00b505802a410e0288003e41e80e806c02dc0f110048014009a03000880380117007801c40dc068028013406140060020008203801280640234904801340920300100044011fa0f907083541a00a00307e83e41c20d80678334140060d806a83341920c60488220091d00af054828012208804380a00210007c83d01b00d705b82640f12805401a006e0300148090011ec0de06e83601ae0d506303140adb00d506783341920c60440123e41ec0f407403601820788003f41f20ec05f82f016a09e04e024811407c8803841820a1028004401c008f406082d415209401a4001f20f606c03541820b503c4001fe0c105b82d41600a0,0x19441908188b1834180517af173e16e8168515d3157d151a148213f8136d131712c1125e120811b2114e10b710530fe20f8b0f000e690e200dca0d670d040cae0c4a0bd90b760aec0a950a3f09db0985092108ca0874081e07ba0764070d06a9064505e1057d052704c4046103f1038d032902b9025602000168010400bb00570000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x2000e807083541700b503c004e3005802480e00400190098047a01aa0d00668264090013a0030010007902080d4060020f907a81d40aa013b803c00f204d0248104060013e906a032018a084009cd81fc0f705f82d807003701900580273605f82d80fe07601c00dc064016a804c02400d0058028010404001380037019a0b503e01d40270006e034013c09c03a8154098035009fc83a4192028009d581ac05e02c015c0a404f024805ad015006802481040260119a02d00e806d01e00d40640148003a01c20cd05801c0027f20e805802a414c0a404c8223a01600a60520220050013f806002000f206802c01540820350180082000ec0740340160070009fe035010007403601700b003c009f603701a00cd0648214098006f907b835c18008001480800274105b01d807c03801b80c802d0007c83d01b00c905a82a40f10007c83b01b80bc03e01d4027f804101e804e300e105082440f2058010004e000ec06e02f00f207502a804e3009803c8160082020009db82d416008804380a0027c20dd05d027812408a02a004fd817c0b705a829812c036ff06d02fc16e09c009cd01700b405802a414c08802080e0027800b705a02a410e07902401040700130080027e410804800980400133605b010407002f014804e000f907b03a01b00b503c7c83d416a054009c001f20e106002d811008704001f00c004802080e005201300846013005801c008002c014009d001f20c005b82601100840240104070036014804c02140068030011008003f8104078038018004c021a00c20510280124091045022005c0130085c01fe0f0070832412208704001c40d8068018004f5813005e02c0118070020009fe83ec1f20e90648278138013d602c81540320138003fc1fa0fb06c032411008103001040260108003fc1c20d806802e814009c04902280c1fe0fd070837c17a09c049022ae00f906c034014008804382000900300098042fc16e04101fd001f20ec07303901800b504001040700300178080027f20ea07303901780b805b8290068013f906482e012208802080e4050013fd07c83541920a004881800273507802000e206e03601400611906a01700b005502901100290007c83b017e0bc05a827813807c009cd81fe0f905b02d416004001c00a40273607f830417e0b605700e0052013,0x1a761a1219ae195818f418b81854180b178d171c16ac165515d7159b152a14d41470141913b6136012d6127f120f11ac114910e51081101d0fee0f8a0f260ecf0e790e160dc00d770cf90c620c190bc20b6b0b2f0a6309ff094d08b5082b0786072306c0068405ec056104fe04660437038503080298023501d1016d00ef00710000) else (0x8c016008202901000640260119a04001700b4058028006e029009cd02000b805a02c01400380148090027c20d806a03241600a00440120026010d805c02dc16a0a004c82200300138002d41600a004c81000273605b02a414e07601c004f841aa0cd06482d4132097024004f841a20c9027004e000ec070835417807903a80d4027a80b403c81700b0038009f0832414008e044004c021c20c905782801100130084001f20d8064828013207802080e4030013f906c028013208802080e4052018009dc01e008003f81c40d805001800be6c0f906c02d414009904401fc08203800c004ff815c071037804f84140041018804f841920b805802801320180098042a012006802c01400700300148080032013e106682c014008800980431c16c0ae053828804d1906002a010006802080e00600290100023c41c2099042804c021800a804802000d00500208080032013a604401c20d106481bc0d805c02800c004001300880338185201cc0e407083541900c604b01e40ee07503401600a004f024804c0115c08f027804c01f7104c016004001900b0050011f00b404001e40e806802c00e0027f00b404001f40f206802c0064027d00bf05e02e016e0b001a00a0027f20e105e02a4140040009cd01820bd02a80e00279c0bf053823c1140860075302800cc06002000b80500220104070020009ff83f41f60f5073030816a0a29a02d00f205501c004e000e807082c00e004c009cd816c0ae01f00e00520138003d01c20cd05a81f00270005001e40d20290098043e41c20d505a80a40320130080026000f906082d41600a00207c838414008803481240520130087c838418202900c804c020009a0826007002000c8058028008b404c01f40520200098023841920c20580288140092048823811808a8003c41d80e105781c009c0139a04001f20d506682d0070029009f08284080018009c001d20e105080e4062013008f481a40272805401a006a03000c804c0233505401a006a03001480640113405a00e002600dbc04001f00e906f02d416009e04e022010007902c010407e03801880a00270006c035416008802080e4050019009cd0168038018804e000e807083540f003901480640270007403841aa0b505481e00270007403841aa0b501c80a0032013,0x1a1c19b8194718c9184c17dc1785172e16be1682161115bb1565150f14841407139612fe12c212861216118c113610ed106210190f9c0eea0df50db90d550ce50c750c050baf0b650b0f0a770a1409ca0973091c08c5086e07fe07a7073706d40670061a0590052c04bb047f041b03f90395033102f402010183014600d500710000)) else (if page < 27 then (0x3c01ac0cc04801fc0ec071034015c0aa0500278080027fc071037813c0270007c83a01aa0b504c81e3a01700b50580124032013004c001e20e807083581a20b805a81fc0f0076037015c0a002f009f402d4160099014004e6c0ff07c83dc1dc0b805b02d41600af02080d00520138003e41dc0be05c02d41600af04f027011c07e01a00b80270007f83e41dc0c105b02d01600a004c81d8070029009f702f817a0b0057829805d3505b01d807c03801b80c802dd00b70580264050013d0058028012208803881bc0260109b02d41320910438104070028009f882dc16a08804380a00276e0b5048822010e028009cd81700b0054829011008702080e00500139b03a016a0b0054826411008702080e00276a0b004c82200f2069024804ffc1e80f107483981780a903e004e6c0a9053821c082038017804fc2013f4804ea014e0a204380a404f0007f83f41d00b605801c008203e01c00c0054029009fc82d4160048014004e320b401c004c01b10067024009a02f010004c0233607c83dc1ae0a905380e00270007f83e41e80c905b82d40f1f20c905a82c0050013ff07c83d01e20e805b82d40f10007c83a81b00c906102dc16a0a203c7f83f41e20c905802bc0e15c07f02080fc0273605b00f80700320130058027fe0bf02080fc027800b6040010407c0380130080027520a701b809c027f00b6054829c1000760340160070013e1030804e800c0040010407001900880378419a0a90500220026010d806a82e01400990478220030013fd07082e01600a0020004ff41c20b80548280080013f1070828011808800980426c0f906c03541840a90538288140099049022811007903a80e00300138003f41f20ec070833417807c03a804e000f907603841aa0bc03e01d40272804c82240d004901c00d40520139403e41e20e907082e01400990340124070035014804e680f907a8354168024009c001f20d806a82e016e0b505002640f003400c70828013208802080e40520139403e41b00d505e02d4140099034012407003401800a4027f20e106a82d413206902480a40272807a02f01700b505902a00d003801a00c0052008fd07c83841aa0b504c81f0069f20e106682d40f8013f907082d40f804c009fe83d01d80e106e82fc17809e04902280f93407c83841b00b8058028013208802000a40273609a03e41b00b8050026411004101780a4030013,0x1b421a911a5519fe199b18cf188617d417151663160d15a9156014f0147f142913d3134812bd125a11ea11861170115a1111105f10160fd90f750f110ead0e640e010d830d2d0cf10c8d0c510be10ba50b280b060aa20a4c09dc0986093008da07f407760705069405e2058b04f3049003d1036102bc0259021001c7013d00a50000) else (0x7f83f41f20d806482d4152078c005b020008203801800bc052020009e482dc13208703f81c40de013ff07e8324082039014804f0016c0a804001a0082038017804e6c0b603f81e4082038009f0303c81d40d406601ac6013005802480e0052013ddc0139b02d80fe07602080e0027700a003e41e00c005a82000f806801c00c0026011cc0388144026011b605401a008203801b80c005e029012004fc018008003881b00d004902080f80780380180046000f907a03841800b505782640fc07801f80e005c013008c001fe0f907b83d01d80e106802f016a09903e004ffc1f20f207883a41cc0b605802bc08203f017004e800f907a038416a09903e81e0082038010004c023f20f404c82240d004101a804eac0ff070837c1ac076024804e6c0f907a03841b00d505d02d41600aa050026412808902a0104070018009fc83a41c20cc050026411206c0340104040013f607903681b00d706a031818409604901580a5f20d805002440e206d030004e680b403680e00273407c82e4132041009fb02f81700b7057826410e036b504401fc08203f014004e000fe07e83d01b00c005a82640f8078038804e000fe06c030016a09903c01c407c0139b03dc16c07f02080f80520139b03dc16c07f01f00e006e03200b5c01f20b504c82000fe07103601240600280098046ac11008003601ac0d506802640fe0760248104060029009d581ac07602f01240273403e8154082035014804f3c1920b705782641100878003d81b00d006002d413207f03e81e00e203e014804e8010007e03e41b00d4068030013208003e81d00d806002b80f8060029009dc010007f03881b00d005002780c3e41ee0d7060020007c03c01800a40270007f03601a20c005a82640f0071009fc83601800b604c822010007601f00f0060029009fc83541780b50520264069f20d505a82c8132034fd07a81e40eb0006c03441800b504c81f40f007102b804e000ff06c034416a09903c01c40ae013a0030010004101e00dc060020aa03500b805802a814809a04900a5582000ff07c83d01b00b803c01600ae052023005ae00f005c0264100071036014009e049018004ee00f005c0220100071036014009e049018004ee00f005c0220100071036014009e030014004fa01840b8054828812408a04400b8050013d106482d4132078038815c027f20f505a82000fa06c02c0134078013be03e41ea0b504001f40d804d01e004ffc1f20f7073039016a07c009dc01f20f007483241000710360140027e80d806082e00f007702b80dc027fe0c105f80b80270007c83981b80b504081c4082013da0670330196013,0x1def1d8c1d0f1cac1c561be61b8f1b431aec1ad41a7d19d8199c1912186e17af170a166615c1155e14fa1407137012d91276123911ef118c1136109e10200fbc0f4b0ea60de70d9d0d460cf00c3e0b4b0ada0a5d09df093b08e5089c086d07e207640700068f05ea055204ba04220398033502b8023a01d7015900e900ad003c0000))) else (if page < 30 then (if page < 29 then (0x2e210007883841b00c0054024010006802480e006002f014804f841be07e027004fe41c20c005a8260120071014804f5013005c02c01540a404d02480e0052014009cc02400e204d02080a402771070830016e0b50540260100078034012406002f014804f0015009804001a0052013008dc41c20c005b82d415c0a804c824410007803881a0070030014804c020008f907803841800a8050026410007103601a006002f0148064026011f906c030016c0ae04c822010006801800a4026011c905b82d415e0990388144026011a083f81dc0e1068033c1920b6047013808203801b804fe41c20b503881b40274c08e033013806c02e013808803c00f005001bc01c20c005a82a013208003c01c40d806802480f007003701800a404e013008ca41f20f006002d410007103401240700300098047841b00d705c02d40f004101f80dc027a807902c815c0277007801fc0f207103601a006002f980480140070030010006402c0140088030011c20c906082d415009903c81c40b002f0148060026011e106082d413208803c8164030013ff070830416e0990205501ba0d403e81e40b0013f006002a0130079024810406002f014804e000f407803841ba0b504001f00e206802c0124060013c9063815c08e013e8070835c1a00c905b82d413204800c004f581a80b403c81700aa038009ff83841920b705a82640ac018009ec02dc16a0a004c8220030013e8070834011007902c8120032013ff07e82800c0051024804c0239009003c81a00ae050027812406002f00880300114904801400600110070030011fe0e105c02dc14009902b00600275407c83841ba0d405a81f00b00550290124028013aa03f41c20dd06a03300b00550290124028013f606f03601ae0c205c02dc1440a004c824811405600c5b82d414009903c8164092018009ff83c41c20d806782800c17106002a0120080034014008203801800bc0520250088023c012008003881240520250100047e41c20b503c81d40aa04c009dc01e00a003c81a00c004902080c005e013008fc83c01800a803c810406002901200800260110045c02800f9078030016a08003c81a00820380180080026011f0060024010007103401240820380148080023b00b705a8264110041010804c023f20f006002a00f204902080c00520240098046900c805f02dc16a0a004c81f80f206802800fc05c02700c004c01e008f906c030016c09904402000fe07902080f0060029009ec02e01320940440104042011e6067032018e0c2044813c093560a004d82500ff07c83841b00c005b02d41500a004c82201000790340104030013c005a020008203001480800270007f83841b00cf06482800c13405a0104052013b8830015009004001e40e205002080c005e0290100046f80f907a83a41920be05c02d415e09904001f40d803c01b004e8010107c83840f204101c00c0040013e0617c07e02000fe07d03601980c805501e70303f81f40f606603264830816e0a6051026412408e045021c09c013,0x225a218e215220e2204b1ff51f361ed31de01d081c641bf41b421af91a62196318be18411805179416fd164c15dc1593153c14b2140013c4133a12d71267120411941131108d10290fb90f140e7c0dcb0d5b0d050c460bd60b730adb0a37097808e1087107da06f4064305e0057d0470040d03a9036c02ba01ee017000e300970000) else (0x2000ff070835c1aa0a905001e408202900c004fc41c20d1027004e800ff074038416a0a805002641000700340140082038017004c022008af05380a404e013ff070830416a0b005782801330007f83d81dc0de057810407e037b1009ff83e41d00e106c02dc152078a603f41c20dd0360154092013008cb82000e106c02b814007d03881740aa03e01800bc04a013008cb81d80dc06202b811807102600f806002f015004c023680980480140070030010006402c01400980440117007802000e206e02680c00233407c83d4168038012004fe41c20c906082e813c09903881440260118003a01b00b805b02d00f003801780a40270007f83e81ec0f005f024010007e034014005e0200098022e013407802d010007103401240700300098046e210007083601740b4057028013c090037014007c030012004c0112805401c409203801800a4048019f107403841800b705a02a013207801800bc052013008ff83e41d00e105b82640f1d00b704c82040f0071020804fa01c20d806482e014009904402140fe0710378120030013be03f010007a0388154078013b405401c4092041014804c02398071036804ffc1dc0be05300b8026011007ff83f41f20f507782bc0273508003f41dc0e806c02d815e08103f01e00d806a03401980c00550268104070024010804c0237a09a83fc1fa0f203f01f00ec07403981a80b405201d00ca000d806482800fa06002e8154027e00e807083601920c105b82d413007803701980c80300098044011fe0f907403601820b805b81e3fc1f20f507883bc1840b50517883a01c20d805b82d4102078020804f0013008001e00a40260118c830010004101e00e0032011e106002dc16a0ae04c81e00e0069014804c023f20e804c81c40a204800980466c0f907b82d807002f014804fe41ee07e03b804ed813004101780a4026011a003000fa07102080f8070030fd07c83a01c20d805c02d40f13607b82d80fe04101c004fa01b00b505002640f007102400600270107c83841b00c005b026411008003881980c805001e00c00520138003e41b00c105b82d40f005902480640271804c0104052013008d201c20d8064030416e0b503f01e00d00500098023e41780b505202640a8034009cd816c07601480980277008003c014009904001b00d006001800bc026011aa03500e805c024804f601920c105c02dc16a0a004c81240820138003841b00be05c02dc16a07e03c012408e0139b02d808202f014804ff81f8081020804ff81800ae04001fc0ec057027810405e020008c001fe0fa07c83d41dc0e9073038416e0b504f02700fc013d606401a00bc058028012408c0130045c415c090037014007c030017804401c00880038416e0b5054028013208903c01a008203d01c00a4026008,0x1fa21f0a1ece1de81dac1d491cd81cc31c601bef1b231a7119cd19691912188817fd173e16a615cd155c14ab145513f2133412d0126d123e11db118510510f920f210e490de60d830d060cb00c4c0bb50b520aee0ab20a5c09f80995093e08c107e8075d0713066e060b05c1051c04d2044803b00366032a029301d4015700cc0000)) else (if page < 31 then (0xb883841680a004c01e40d004001800a40260089b03f817e0b603c80e0027fe0e105e02d815006802000e00520210098023fc1c20c105e02bc1400409b02fc16c07f03c80e0027d00e106803040500130085a82bc110036014004ffc1e20e807083401600af03874030016c0b4057022010004101c00c00500138003c41d00d006082a4140041014804c021700a003c01c20cd06002000f207703a81a008203801800800274806b0350190068028013c09a049009f403841320480098043a01c20d806803241840b0051028012409104502200900130084600f204901c00a4040019009f403081700b0054828812408a044020008203801a80c0050020009d0022010007883a01c20d004802000fe07002080e004001300880228012805402000d004101f00e00600290100022200ff07883a01c20d004801c00600200098044011d00e1064830016e0b504c02000f20410148080026011e105b028410007f03c8104070029010004c023fe0f1070832414007902c8064027fe0e106f8158027fe0fd070836014006002b01500277008003fc1e00e807303841b00a004402181000720320120060013008f4030416a0b00548220051fe0fd07083781b00d50500183a01c20c904c82000f204101800a0040013ff070830416e0b505802828010006082dc16a0b0050026410003c01c0064023fa0f107403841a0070009e701fc0be057009f8024010007902680c005202000980440117104801c409a0200088023fc1c20c105b02a014009903c81a008203801800a4026008b605401a008203801b80bc0520130046002d810007f03c8104070029010004e200cc04801240600200098044011e00c004802000d004902080e00520200098047a00f204101c804e000f10740384160070026004f8416e0b505002640fe07903b80d8030013b705a828013207902c81240277007802000ee0720340124060013008f402e011008002080e006e03501800a0040013ff06002a014009904802000f2060024810405202000980440117007802000f204d01800a4026011aa03f01c20dd05d027812408a03c81600274806401a00b00550268124022008b803841b00cd05002000fe071034014009e049014804fa01c20d806483081600a2050024812208a0440120026010ff074038419a0b40500264090018009f4030016c0b4044020008203801800bc050013e806c02e014009904400a0030013ff07702c015e0a6052810407e037ff07883841bc0d806482800c142041010804e6c0b6054829c07c03801b80c802c0139a02a414a04101c004ffc1ec0e807082bc1520a004c01f80ac049014004c02170070828011008003c81c409204100980438419e0a0044004c021c0c0e4066032013c09a04b8003fc1ec0f507303901c20c205f02e814409e04e024811407e,0x20041f6c1f151e7e1e281dd11d7b1d321ccf1c381bad1ae11a631a1a194f18eb1813173a16a215fd154c14b514451409139912b3125d11fa1170111a1075101f0fe30f590f020e440dc70d4a0cd90c420c060ba20b180ab50a3709a008d5086407d9076806b605f8057b04e40474040403a1037202f402aa01f9016e012500cc0000) else (if page < 32 then (0xf807803a41920bc05a826410005802a813408203801a00a0026011f807803a41900c005a826410005801c00a0032013008ec02e016a0a70500264110018009fc0384100029009f0837416807902600e0032013b404c0104052013008dc41c20b403c8124052013ab03841be0cf03c80640277808003e01c20cd05a82000aa03800c804ee210006082f01700b0054028010006801c00a4032011be03841ba0cd03c81c4082013e106482e016a0a004c81200260109b03fc1c20c105a828013204101c00a4027d80dc068033418804c006c001e20e106f81e40ee051024804c023ac07f03c81dc0274806703200f206802b8124032013008ff83841820b5054028013207903401040700290098023e01680800340154092038009c001e00e106c032414008003401200600130085582a810007f83e01c20d90680320140098026804eac0d606701780b0057029012402c013a0034018008804001fc0fa04101c00c00260108003fc1e20e106c03401900a0034016009a0130045201ac0c803401540a004f02681240271906002a010006802080e0052019008c001fe0e106c034019a0ba050004f741a80c003e81e40b00380180080027fe0ee07302ec16c0a801700a40270007f83841b00d506802e813c09c009c001f00f1070830016c0b504001fc070030009f083001500a104c82000d005001c00a40260110047f83e01c20df0400124070037009fa03701b00d5066830816a0a2049022810c054b705a826411007902c8124030013a4035019007903401340920130088022000ff0788144092013008c001fe0f107083601a00c805001a00b0057028004c011ac0c803401780b0057028013c09201300477039817c0b605502a005c029009de01fa0f807a82000f206802c00e26e0f004001c40d806802800c30016c08003f81e4078038018004ebc11e013008803f601ae0c406102e016a0a2050026412409104502200a8013f0060026410007103401400820380148064023fe0e106482d415e0990388144026011c005b02a010007f03c81a00520130047c03a01c2080009c601e20e807082a413007901c004c0231804c01e40920380098046680f1070830416807901c004e000f107082fc1780b805a829013c09403c81d4027000740384132040014004e6c10007082d414007902000e0052013b8044012008003881b80d005001800800220089b038417e0b605a82800f204001c00a40272804c82240f2035014804c0233408003c41c20b403c80a40277007802d013008003c81a00920380098046e00f0070834419208003400c00277007803841920a004001a00600130084601d00e104c02440f2029010004e3009803c8124052013,0x1eb01dd81d271cb71c7b1c181bcf1b781b211a9619e4198019101885182f17b1177516f7164615e3154b14a61428139012eb126d11ef117e1101109110130f7b0ed70e670dd00d600ce20c8b0bd90b4f0adf0a6e0a0a099a095e08a00809078c070f06d3065505fe059a04f5049e0420038802fd0299023501aa013900bb004a0000) else (0x1fa0f807803841aa0c005a826410004101c004c023f00f0054828411208001c0064026011f8078038416a08003e80e0026011d505e02e016a08503a80d3e01e00e105a82000b20380098047fc1e80e607203841b80bc03e004ee00f807803841b00d706a82000d80480098047e01e00e104000e0030013f8078038416809904000e0027f00e106a82d410007c01c00c0030013f006002d413208003e81e40d00380140080026011f80708280100013f107603841b80c404601300278008002c012407803800c804c023c20d505b82a4140018009d581fe0fd07083601aa0a0048816009e013f805a02000d005501c0064027e00b404001f40f206802800e0060013f107082d41520a0020004fe01e20e106002d413008002080e0060013008ff030016c0b504402000f204101c00a0040013fd07083741a806c02c0124088013008fc035016a09904001f40d00580248104070028009e2030816a0a9051026412408a042813000d1004c82400b2050018006402200c,0xba90b050a880a1809c2095208e2084a07f4079107140670063405d10561050b0480041d03a0034a02b3021c019f00fb00710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2073 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<13327 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<13327 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<13327 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<13327 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<13327 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<13327 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<13327 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<13327 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<13327 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<13327 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<13327 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<13327 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<13327 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<13327 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<13327 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<13327 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<13327 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<13327 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<13327 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<13327 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<13327 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<13327 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<13327 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<13327 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<13327 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<13327 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<13327 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<13327 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<13327 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<13327 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<13327 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<13327 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 25, refAt (2048+i.val)<13327 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2073) : refAt i<13327 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<13327, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2073) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<13327, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2073
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf8703a481c04120606fe8141c3e7c1ff206f1037e80c740de60c9303848091c058e008505a38006c0e0a070102618124413bd0267837581c1c0e36071d00c58000c198a0ab08132c1bc4080607c503838324c0e120ef3037d81c6c0dce071503778030c019a00d9037b81bac06ce08c501d483104102a0b4303c781f7c0ffa033d05a482db40e16034d040881c140aaa0b730228811540dfe0703038b80624038e0bcc8084c406c1ff206f107cf81c2402120551037e809940dd2037b01be80dd40df206eb00eb8311c01360115013381bd4190e0c788133c3e7c1926070907fc81bc402120551037e8406c04ca06e901ba81bac03ae037d062380adc055a037b037c8045411e2036b01b881c540dde06e7037d8226c1de60dc90386818b404ce074d064581bcc1f7e0f728133c1be40a720b51008381c2c0e8e0da506ac409961ff206f107cf804240aa206fd080d81c2404ce06f5013281bac1f360055004d80454190e0f99063c81be204cb0f9f064983fe40de2010902a881bf404ce0fdb038181bd40a720545080d81c240df6071b037381c540e3e06ef01bb80de406d2036f037c81d6418f2011904358099404de070b0318820d409c20901051e833b204cf0ff9037883e7c02120551037e8406c19260709077981f1406960267037c81fd407f2063901bf80dec06ee0905037583e6c00060051005880534056e02ad015780d640de6074f059881bfc05060fef038140d660df208d5020e83df2050706e7037d81bbc0e2a07f5031c80db41f2e034303c780ddc0dd60373037e81bfc09320837026f833b414b207e90141813040966070505dd83f7a050706e7038a81edc1a5e053107e2813cc1fc2070c8133c0d2c1ff206f103e283e7c02120551037e814e40a8a101b064981c241a5e0ef3037d81b9c0e2a06ef03ac83c3c04ce07f501fc818e406f60377021e81bac1f3600030028802c4029a01b9015b82cc4055a02af037f81264106e0fef0381833b409be102b03c78357c073a079f03d180a0c0a6204c10382809fc050203e7037b40a0e0dfa000306f781c3c1fe20fe3066481c0204cf101b078781d6406960ff9037883e7c02120551037e8324c0e12100b01ff8099c202e0c7d01ac81d1c0ec2075f015b824f41f5e070a8133c3fe40de20ef3038a81bbc0dce06fb046281f1407fe03a9080d80dbc06d20367078783e7c02120551037e814e40a8a0c9303848099c0e061005062c81c2c0ffa063105a183f0c0dee0d31038680a0c143e0fbf01aec21a40c4d026787fc81bc41de60715037781b9c0df608c503e280ffc0752101b01b780da406ce0f0f07cf804240aa206fd064981c240e3a0a61080f80d040f560b51015f80ab412f2026704c2829540fe203d503db8232c146a035281a5c3fe40de207c507cf804240aa206fd029c8151420360709077981bec0dce071503778075c03b201cb00e881bac0e0a070301bb8231406f2036901b780ffc14c206f907dd80ea406960759037b8407c1a660b5103b0834d4072a011b07d58038c19e6070d02e2818b4040b04fb04854042620360ff9037883e7c19260709069781bec0e36071d037381c540e3e06ef03838408c021206f50810840440e060205037480dec06fa0337037c81d6c18f2024d008a8046c023201c10623801241b9e086b00ed8075c039e0237011e809940dfa070500bb81c2c0e0204e107f88116c0a6208f50314811440e1a078f061b837d2040b0f9f06498408c021210110381840840dea0707080d83fe40de207090697837bc0e1e071b038e81d7400aa035d066183304008a070b01218026c037202b707c48373c055e06fd011b808f4098e0bd507c38060c0ee206ff0380837cc1fe2020505a581c3206bb0ff903788406c2046102f07cf8324c02121011038181bd40e1206fb038d81b9c0e2a071f03778076c03ae01cf037e81c140a96053f02d481c2c09c2044b0124821ac1b4a035d037c80db406e6038103fc824040c0a09e104f382d6206bb0f9f06498408c02121011038183fe40de2101b081781c2403b601d700e781c140b52070b02708112c06ba06fd029f801540e0e075d037a831e407020441021f82492089706fd038381d741ff206f107cf8324c0df60713037381c540dde0bd5081283e1c0dfe074902258314c12af095f0239424960e0604e1037a81bc41de606fb038d81b9c0e2a071f0377809240496086b07858357c1b4a0ced03c782d640c1704510255c12ac096d05a9881181c24039e070500eb8076c1f3e0c930084840440e0606f5038381c6c0e3e078101328409408c70249043540d762046070900e781c1403ae01db07cf8324c0212101103818093402320dcf0812404260e0e101b07fc81bc41f3e0c93038481bec0dce0715037780d740dd2037b044d80df406e2036b037c81d6c08c60c47012180454056e0b5100848041c055a02af0385837240e8e074306d283dac0e1a0237037f818a41a6e086900be818240c16092503808215c16c60b588231c406c06ba06e901bd81be406fa071507fc81bc40dde06e7037d8226c2046070707cf81c241de601db00eb8073c03aa06fd038281c0c0a96053f052e81e3c1882046305cb81bfc0f060957038581ff409c205a908138402212af0707080d80dec0df2075b01be8408c1f3e0c93038482d9c0ec2024d07d58308c0e19035d881181c1c20360ff9037883e7c19260709038d81c740eba00550814840b40e16035d037c80ddc07020957002240d76205a070b08148406c20460055038381d741ff206f107cf8324c0e12035d01bb80e0418860957812180adc055a02af03c3836941e520cad037e82f540dfd035d87fc81bc4203610230817840b40e1607fd0814801540e0e075d03e283e7c19260709077981bec0e36071d037381c540dde0de9002280d6406ba0ffd081881c0c18b2095707ff836940dfe02ad05b980af41abe078e86f4c406c20460055038381d741f3e0c9303848090c022a02b704aa80ab4055e074307b5837a4046d10318816840c40e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc968141c0dec06ea06f9006c81baa04cb010907fc81bc4080607c503838406c1f3e0c93038483bcc0df606e7038a81bbc0eba0265037c81fd406fe037701b680dcc120a06eb006380344009e06f7021181084083a0415038681bcc0f6e0213013381bf4063a08f7062080e2c07a2078f052c80f340796079b03cb81c0c04da0283072d82f6417aa) (ReplayFast.packedGroup 1 0x1a5c1c2c07aa03db01a680f8c14aa087d038280abc0e1a062d078040c7616b606228157c039404f60b2c8156c033401a2))))
def a0 : List (Nat × Nat) := [(132,0xf80708200070013), (258,0x8003fc1ec0e607203841ae0c205f02bc14409e04e024811407e), (306,0x3e01e00e105a8200026011), (307,0x1e009804001b80d00580248080026011), (321,0x1c20a104881e4072013), (342,0x1c20a103c80e406a013), (343,0x1f00c004001fc0f207403401600ae04101e00c005e020), (398,0x4001fe0f607a83981c80de06102f814409e04e024811407e), (421,0x7e03e01e20e607203841840c005d02e016e0b5053828813c09c04c825c12809204502000f206802c010407803401800bc040013), (428,0x26c10005f82f01700af03c8100070013), (430,0x4001fe0fd07b03b81bc09e04e024811407e), (561,0x5c416807401c00d4064014), (597,0x7a03cc1b80d806b8354188054), (773,0xf407983701b00d706a832410a054), (1195,0x6c035c1a00c906203081440920450220108048)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3706b282d9c069502a1851f81c2a04cb06b500eb81c540dde06e7037d821ec080a013f042881acc023a021d87d381c1203bf06e901ba83fa40df9010983748013c05720ef3037d81b9c0e2a06ef037581344080a0375043d8336414e60ad7048d83c1414ea06fd025381bfc0e0a0701038183c1c049e0ae0802ac013c0e0e02b9073383bcc0e36071d03ae8042407fa063503fa8087404ae01df01328329c120a005500228090c0162095901ac81bf40de60d43072d80a0e0e1a04210601409961de6004f012b818d40e0e075d015c8399c1a5e005306218090c037202db04ac808dc0dfa06d500c18062409960701037f83fc41fd6053080efc3bcc009e0109010e8095c0c6a070703ae80ae41cce0d2f038d81c7403be01d700ea81bf40e060d43000080a0c194e005501bd83cfc009206ff0121806e4092e04df0132808da0507004f07798075c0dfa0d4300ef8095c0c6a070703ae80ae41cce0d2f034983a741cee024300dc80b6c0dfe023707c383fac04cb0183029883fc40e010257831a80ddc0d5e08e6810ec04240fea004f031a80ff40e0e075d015c8399c1de606fb037381c540dde06eb01bb8239c09a20449010e80acc0de20257037e8395c10ea06f3077b81094082e070d077183eb419bd0257808481bac06ee021d015981bc4009e063507798239c0d9604d103fa81c1c0eba02b907338062c12b200070369809140496024f016383f741a22013f038681c0c023a0df5037f81b3c1e5a0d09013180ad2043b004f03758134402120377031a83bcc11ce070703ae80ae41cce06fb037381c540dde02a1072a80874118a067f037e81bc41fba0959071881c3404960dec8084c1c1c0eba004f015c8399c0df20109012b8014c04ca028306218090c022a0e22815cc3bcc03fa01fb06a640a0e0df20053077981a340d3e037906a6409960df200530378807f41f9a0cfe812bc0424009e0707073383bcc055201d700e781bf40e0a0d43012b81a7c0d220e7a812bc00040df20053038381d74009e0e73071280994173d0109837c81c1c0eba004f073383bcc0df606e7038a81bbc0dd6010901418231405660f0f01ba80de40dfa0d4302a9807f40d760257075880ae4046e070b0125828fc1aba078e81bcc1c540dde06e7037d823140f8a0405037c81c1c0eba0ef306ad825641c42024b0126840741abe0bb101a5c0a640e1502b3838a81bbc0dd606e7037d823140f8a004f0202813440e0e075d073383bcc14ea0e43043883fec0e0606f7038283174125a03a9013f8154c0dfa095900038093c058e0f1f071480ad205070109037581be40e0e075d00278399c0df606e7038a81bbc0de201fd014181bf410ea02b3078780dd406d2036f012b81c0c0572070b068481ff40b3e06ff038b83c8c031202410122809341c16002f05a08041c0de60fa9051f81cec0f1e007306a88235c0e0a02c5038683d5c04f60d7f070040b160de6070b077981b9c0e2a09ed03eb828aa05730703037e81c1c03fa004f026881be40eba0d2f013182d441f92024d015f80994046e0f87015a81c141d620183013d8177c0e020965038640ace0e2a06ef037581b9c0df60283037e821d40e0e06f100fe80424009e0405026881be40eba0af9072181c140dee027f015c834240dfe0f2301228092c049a0255015940ae6009e06eb0268829d40e060e43037881be40ec20263070c80ad40e1a02b9015e80afc058a0e128141c1c1c0de201fd00848013c0dd604d1037c81d741cce06fb037381c540dde018b04ac839841c3a000701258093404aa0aa5042383f0405060875072180ace19be0e13038640a0e0df2024d039d804340dd606f1000383f040e7a072f017380b1c049e024b01208013c09a206fb037381c540dde013f014181c0c1e3e06ff06848098c056a009f037b8390c1e5a0c13043d838b41c3600308141c1bac09a20ef302d1829d406820da903e981ff40fe2070b06eb8065c12450109802781bac080a070703ae8399c1de606fb037381c540dde02a90150804240de20d4303e2823140dfa03a907dd8256404960cf28084c1bac02120375037c83c3c009e02a9038381d741cce06fb037381c540dde0f33037e821d404ae070300e381c1418a2026505a881c2c1a1206ff014182d0405330a3f03c740a0e14360519050e409960dfa004f026881c1c0eba0d2f012680b84046e0f87079183ac4030606ff02ef81c041fd60261827c814c204af0715037781bac0dce06fb037e821d4009e04d1037c81c1c0eba0a2f067881bfc1e46024d05a082d441a16070a8084c013c0dd60405026881bec0dce07150377808740dfa01cb008481c14118a0bd6810ec1bac080a06fb037381c540dde0af9043a81c1414ea0e5c8084c1bc4009e02a5015481bac080a070703ae8399c0df606e7038a81bbc000e01d104ac8398414de0703058980b9c09c204e5016881c2a009f0d2f077981c840e36071d037381c540e120f9f064983fe40de2101b008480a0c0dd202ad037a8100c04ca0551037e80d2c0fea063901bf80ddc06da0373064a81bac01b200c700278000c120a06f7002381084082a005100d080adc0e1a07b7059881bfc09320837026c808740566027b0382813cc0a6204c103818066c02460485023e811d40e32070100c0800b2043b06e7038a8406c0696037301b6804240e12037703758031c0dee02ad037a81fd41de60ff903788100c01b20905020a81edc05060f9f0374809940c720c9502a881bf406fe0003002781c6c0e3a0047002882cc40dfe04d9041b81264083a06f3021081c3405fe0423029c815140f8a0d2f06f781c3c0df606ef014c83e5c188a0c6b03818098404ae0a5901e182af41266047904d08210c043a04b3017c813dc0a61034b87fc81bc41f3e0709080d80424050606e9015681bd404ca0551037e814e40a8a040303e28324c1de606fb037381c540dde06f903ac8030c01b20f0f037b81bac06ce08c501b480dbc07520fbb06b182ccc1686078f037981d1c0ffa07f1019e80d2c1691) (ReplayFast.packedGroup 2 0x343050c8115c028e012b0382824c409f60b8e8132c1c1c0df2075b037481bec0dce0715037783e0404860f07011b808f418ea089b00bb81bfc1c9e070103da82bf40de501df8383801540df2010903ad81ba4009e02b9073383bcc0df606e7038a81bbc09a20405035180dd410f60ad7078281bfc0e02017d011b8092c049a024f00ef80994001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x52f081382d640e1a05fd06e48084405f701ed017d40b1e030a0715037781b9c0df606f1044d81be40eb602b9038d83aa41b92070d00a381c0c0567026304bf4051e1a5e) (ReplayFast.packedGroup 0 0x1a5c182416f6))))
def a1 : List (Nat × Nat) := [(39,0x7c0384100013), (42,0x78038416a08003c80e0026011), (132,0xe105a82000f20710208060026010), (163,0x14808003fc1f20f607083601aa0c806302d414009104402140d0058028013c092013), (239,0xf0070830016a09904001e4070013), (270,0x3601880c205c02d41440a004c824812208a04401580a8013), (299,0x7c83841820b505802640f2019), (304,0x8003841b80d806b834019e060), (306,0xf0070830014009804001e40d806802480a4026010), (321,0x4d81f20c105f82d416007e02000e0052013), (332,0x1fa0f906102d4144099049022810c034), (336,0x3e416a09904281f0068013), (345,0x15406a01f40f205802a8134092014), (348,0x1f20b503c81c40d2013), (354,0x3fc1f20f405e029813c09c04701f005c013), (355,0x1540a405002000f907b03841b00c8063030016a0a004882140fa079038816009e04d02480e0050013), (381,0x17e07f037c10007f03d01b809e03e), (421,0xbf04001fa0f907a03981c80e106e03601840bc05a828814008804001f00e20600278104050013)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x707002780154021206e9015280dec01ee025900ef807f403f6045f037e4096606f60635077981bec0e3a06e7038a81c7c0dde075703a88321c0de206f3005b825a40816089b056881f64160206f701d4810a41e1901df807b804240dd202a501bd8013c0c6a0055038381bec0dce0715037780b1c04b2039d0378825a4113607f900ef40e760dd606f5077983e040e56007b004d83b6404d3040b067d4096601ee0109037480a9406f6004f031a801541de606fb037381c540dde040d0586821ec088601df838582904094e100e807bc04240dd202a501bd801540e0e075b007b81bf4058e049f00fe8324c1ee900f7837a81d7c0eb606e901bd8013c1de60def038781bec0e3606e7038a81c7c0dde01df0375810fc03ae06f102058226c1e0e0f0501218091c0492024b03808310c10d60095061c803dc05360259013481cd40d720cf301c182b24010e06f280efc1ba406f6004f037d81b9c0e2a06ef026881abc10f601df078340a96021206e9002a81bd40e0e004f038d81c7c0df2075b03af80e7406fa037500838045402320c430152821aa073b0109037481c1c009e0ef3037d81b9c0e2a06ef01ce807f4192601fb037881bf4122204cb078d40e7600aa06f5037c81d7c0e0e075b008481ba4009e0ef3037d81b9c0e2a06ef016380e740dd601d7021f81bc411360d2b078383c140dfe024901258093404aa070100c2832cc021a100f038181c2c099210130386837d401ca03f5037980e0c1871043f87068026c1f01039d837a81be40ebe075b03748013c1de606fb038d81b9c0e2a071f03778134410f60f07066a809240496024d012783fcc03be06ff0659802541b9a0bb103788075c0d6a0185038181cbc006e013f06af81acc15d2078e8084c01540e0e004f077981bec0dce0715037781d740212063501ce80dfc06f60377037580f9c0dfa04cb021f811040de2055304888102c159a0919048380e8c12520905037981bdc0e5e0065007382ff419a602170677811c2088306eb038381d740e36071d0000801241e7e009b037f832cc1932070281f3c1c1c03f60f89012183e6a073b010903838013c073a06fd01f38117c03fa0440822fc1bec0dce0715037781bc408af0969020582b3208830457022080f9c073a06fd008481c1c0eba00550027834bc00020f7f07c383c8c1fee096a822bc0f9c009e039d037e8132c02120635038381d7400aa0d2f077981034161a0443058081c2c0fce100f00c883b8c089707c302954110607ce039d037e8013c02120635038381d7400aa0ef3037d81b9c0e2a06ef0375821d4081a0b0d05f58110c1602070b03f381eec1dc6100e81f3c013c073a06fd0265804240e0e075d002a81bec0dce07150377810fc0dd603e7043a8103403fa0c93078a410fe0dea0ef3037d81b9c0e2a06ef03578014c1fea06f102a98244408160f6081f3c013c073a06fd0265804240c6a070703ae801541a5e0ef3037d81b9c0e2a06ef03758077c10ea040d07c382fdc17d60859029581ee4100207bd03db81fbc08920a4f020c810540de6070d074a837d4016e0dce81cec04240e0e075d002a8013c1de601fb00c58403c0e1607f901ce832f4161a06f107f983e22073b01090383807ec0eba005500c58403c0e1607f901c08013c0c6a06f5077981bec0dce0715037781d7c18c606c102058261c0dd604d104628077c1e2a0959063a817740e920dcf037f82bdc05be0fea8084c1c1c0eba0055002781bec0dce0715037781be4021206fd0265810fc0dd60875022083c3c073a01fd064980f9c0de10441837c8013c1c220c6707a4410fe0dea06f903af8013c0e36071d038f8014c12aa0e11008a804640de2086b02a980a941e92004481cec013c021206fd026581bec0dce0715037781bac10ea039d0201c1bc40aa603e7820883c52073b0109037e81c1c0eba004f002a81be4099601df07c381bac1a5e0e0d079180b7c0dfe0feb05f0814a40e1605df07588403a03bf024900ef838340de10109802a81bd40df2075f038381d7403f6038104aa82ec41e1e010881c0c1c1c0eba024d008c83b7202130715037781be40e0e01fb002a8318c0dce06fb037582314009e0411026881d740316100f0385818bc1a5e0361008483c540bba0549029e8077c12b20c7503a48373c0dfe02df07f5818141202052f03ff81fcc13c2026583de81eda03bf0715037781b9c0df606eb0462810440dea0ef3038d81c7c0492024b0659821ac18720d210381404260df2070700fd8015418c6018b037a81d7c0eba004f0697838340d220007039583fcc013a0119004c801dc12b20e2705588043400ce0745037981b0c0d7a003103408221a00ab0707002783bcc0e36071d038f8399c0572005503748077c07fa063503fa80dec08920ca7066d80b1c01da06cb00848075c04ae026507c08010c0de2067f06bc81f1411ee0f0702ee81ae4049603cb01e8834e204cb0cdb0027818d40e0e0d2f0121806e405b60237063a81b5402fe06ff038083fac1fe2052c80efc01540dd2004f038380ae41cce0d2f037d81c840e36071d037381c540dde06f903ad8042403be0265037e8132c093e08a9016383c3c07020c47012180454034201b9011b808f41c0e0b6700bb81c2c1a120701037f83fc40a6204e1027781c0c033a019f014d8049c08e6045b022f806c40e090381838a81ba40dde06e7037d81bf41152049f002783bcc1a8606f9038d81c7403aa0e4103818154c19520379866880122058f0715037481bbc0dce06fb037e822a4093e004f026583bcc1fb20cf902ef8281a04cb01df0383801540df2010903748013c05720e67077980de404ca0d43016340de603ae0707037c81d6c1e1e0c4701218045418ea034b85b38341a058f0707002a81be4021201d700ef81d6c0dd2004f015c8399c1a5e0ef3037d81b9c0e2a06ef013281bc4080207c5044d80ea41a560f05078382cdc102a06ff03808092c049a024f012980c140bc605d302ee8177c0a920d5f03c7825ec058e070b072681ff40695) (ReplayFast.packedGroup 2 0xcdf07fd81e3c1cda033b038281c340f4a062b04f6836840f9a0c18807bc001c009e0405026881c1c0df2075b073382564049e024107308062c00aa0ef3037d81b940dda0725038981b9c0e2a06ef043a823141a36006f05378211c0e7a0e2d06f28398c006206f3037b83ea407220c1301de829fc0fa60705068881c0c16be077900958399200ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe6704ac8062c00aa06fb037381c540dde0fa50084821ec01ed010980278101409a2024b012481be40eb60d2f077981bec0dce071503778290c11fa0cf701af82f5c1a02) (ReplayFast.packedGroup 0 0xefc1e3c12aa076103af80a8201ef0707037c81d6c009e))))
def a2 : List (Nat × Nat) := [(42,0x1e00e104001e4070013), (123,0xf0070830016a0a004c82000d004901c00a4026011), (132,0xb883841800b5050026411008003c01c40d00380148060026011), (239,0xa003e41840c005a8288132092045021810004101c0064026011), (300,0x1f20e106082d012207102000e0062013), (306,0x37c1b40ba04e025c12408a), (308,0x9a04001f20c105a02c01520a001c00a4048013), (421,0xa003e41c20c005a81e40980410180080032013), (444,0x1800a804c02000d004101c00c005202000c8058028008), (448,0x14107802d010006802480e0026011), (499,0xf005a026010007902480e0026011), (513,0xf906c032414009904400a0030013), (543,0x2d01300790248104052013), (549,0x8003841b00d005f828013e060), (555,0x7c83841920c206082a41440a00490228080028), (559,0x7c83841920c10500100050013)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70300d8816dc028d039f8386818ac0df606ef044040d46005606e9038381be40eb6004f069783bcc0df606e7038a81bbc046e023d00c6805fc030a0d67038081bfc113607b5057e81bcc1bee0213010d81c340c5605b502808260c0c3e04e901a7c136418750343803581bac001a004f03838399c005606e9037c81d6c00aa06fb03778090c048a024d0173837c409a601cd00e981c140e0605a3029c83c140a7e045901a1804341d5207470385818bc09c20aea81a1c1c040e0605a3038383bcc0df606e7038a81bbc1cbe06f70609816f4178e05eb029e80e7c0c560c3d01f581c34069e035101e080f0c01ca078f046582afc0de6034303e782864096a03bb0254822d40f6e07fb04ed411660dd6000d01228093405ce004f0121837c409a601cd03828074c0e06053f0374814e40b4606f9037d81b9c0e2a06ef0037823fc14de084703968043408b206f7073a8304c0b7a06f302f582c140722051f061e80fac069e035101e081e3c06860bdb02a5c12d40ff60a12829fc1be4009e040101f8801bc14de0847037b81cb408b2010c829cc013c0dd6024306f88074c0e0605a300e681c1409a602e7012680914001a06f9037d81b9c0e2a06ef044d801bc14de084703968043408b206f701f8839d4182605bd037980e44187a03eb03cf80d3c0782078f0465813de0f260795058341166009e0d2f06f781c3c00c200e3007081c340c5604fb049882b8c1e9604e5038580b4405aa07890166c0b341559006b802781c1c1cce002b037481be40eb60055077981bec0dce0715037781344080a087b066a83c140dfe070100c2836640496024d0127801ac043a06f106a1835d41aca054903c7828e4023e045902d181304020e074703af829e20983003d001b803da043b004f077981c540dd206ef037381bec10f60cd5037f80614049e006b0126809141e0a07010202813440df2075b00068087401ee0699067381bcc1ce20df6810ec1be4007a01d3008382d040e0607470688403de0e2a06ef037381bec10f6013f00a080474023e012b010e401ae0e2a06e9037781b9c0df6087b078281c041de60cd5037f8101409a20cd9048d829d41ed1002b838381be40eb6004f077981bec0e3606e7038a81c7c0dde00f7037a81d7c00560c93025d81bf40996006b037583fd400a60955037880934023601190488821ac1e16076d062d80e8c07ea06f7078b833cc1a6606f303c3834d412c20385007081c340c560f4e8035c013c0e0e00f70015812ec0dfa044102658324c0df206f503af81d6c00aa06fb037381c540dde0eb10192821d41c220e0d00fb807c400a60249005b804640472010d026181bdc1d4204c100708104400d6070d02f3816dc1d2d04c3838a81bbc0dfa06e7037d821d4099603f7057983b540f1e0ed10386413060df20e0d005b81d6c1c220053037a81cac03e201f7038a81bbc0dfa06e7037d821d4009e0c930758811040996075f069783bcc0dee0e8d07508038c01c206f3038683c641c1e0577037f81c040e2e09b703998294c076e0fb103d3816c41042061f04558141c157104bb864981be40dea075f03ad81c6c0e3a01ff019281bac00a60003065082552064b06f1037c83bcc0df606e7038a81bbc1ad208c5020883c5c1b25002b837c803dc0dea075f038381d6c009e0ef3037d81b9c0e2a06ef019281bf409960441001581bac1fea095503788093402320553048883e1c046e0f0b02388060c03120c5b038081bfc0f5e04b3848781e3a005706fd038381be40eb60ef3037d81b9c0e2a06ef043a800ac0de20b5d02a981bcc1ad20f168015c1bf40dea0707037c81d6c1c220e0d039580924013a02370758800ac090b05530037411061a5e078303c081bfc17c2070a8192c1be401ee06f503af81c1c0eb600550027834bc1bde070f037d81b9c0e2a06ef00c58318c07020955008681bac09a208c5020880d7c06c20325078a815240a7a039d04ac82ac40f06078103be81dfc1b9e06ff0385806f409ce0b990317814bc0e020bd90108808340de6070d04d1824c41412050906dd816dc1459039d820881c540dde06e7037d8231409a206f5069783bcc0e36071d038f809240496025106e7821ac1e160c3906af81e3c067e0703063b809d40e16062f0777817ac0a5e04bb01f180d160f7a03528192c318c0e0e018b037a81d6c009e0d2f07068001c0e560249004e8026400ee095905588019c00fe074503c181e041ba206f3001881bfc0e160fa905cc81c041e3a02190386834dc110d00f7837c801540e0e004f069783bcc0df606e7038a81bbc01ee0c93015281bf41a8604cb019281bac1d3a0eb7073d8014c022a016303b08127c1152070b068482bc40c5e0b9b037f814a40e06018902778049c196d0325802781bf409960ef306a181be40eb606fb037381c540dde0405043a83ac41d460ea70029800040e16076104aa804540226016b067f80b1c0dfe071705e8823cc0d0a0aef05f481a240fbe07db05df83a62058f06fd037d81b9c0e2a06ef024b831ec16220c1d038140a96192606f903ad83bcc0df6071b038e81b9c0e2a06ef00c5807fc0de20d75020081f14074606eb044d8001400a6004900288045402130d2d0016403de0e0e06f903ad8013c1de600f7037e8350c02120e9d075b8090c022a076106f540426009e0ef3007b81bf41a860707073381be40eb606fb037381c540dde0109002983e940002019107588060c03120553038081bfc1cde0be5068482dcc0de6023d03b081e3c1cd60fa30192815e412aa0e69037b404260e2a06ef007b81bf40dce06fb043a8013c080a04cb07798350c0e0e0e67037c81d6c00aa01090521823f419ee0ffb075183624047a078f037b839b40aa6018307d180d140f4a0df7038081c340af202a18070827d201ef004f03838399c0df2075b038d81c7412b20243007b807ee0dd6005300efc000c009100f7838381be40eb6004f073382564049a024b077981bec0dce0715037781344080a00f7037881f14118a03a906af8077c1ff5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34303788092c0e2a002b037481bbc0dce06fb044d83bcc080207c506af8350c07520f050380825ec19aa06ff00c281e3c04aa024f0126801ac0dd6075b002a8051c021a0ea903a381d7c0e160bdb03178167c0e060aeb00e983932028f0715037781b9c0df606f1044d810041de60d43039081c741b92070d0315834dc073e070500e682b840256) (ReplayFast.packedGroup 1 0x1ae0dce0715037780d44049e034303788350c11360cd5078281bfc0e020185003581166099204c507b4401ae0df2004f03838399c06a2))))
def a3 : List (Nat × Nat) := [(21,0x7803841800a004000e0026011), (53,0xf907803841840c005a82c014009104001c40d806802480e0026010), (123,0xa403601900b805a828013209103401600a004f0268124026008), (132,0x140088030012008002801040700300100064022008), (163,0x1560a403e41c20d806302d414009104281e00d0050027813409204101f80a0032013), (239,0x11804c012407002000c8058028011), (253,0x11804c012408203800b0050026011), (270,0x5c41c20c005a828013208003c01c40d004901c00a4026010), (336,0xfe077030016c0b0057829813c08e03f810406e02e), (338,0x1f20c005a82000e206902480e0026011), (355,0x74038419a09902c8120032013), (358,0x1c0c1f607d03d81c80cc064), (402,0x1f20e806002d013208001c00c0050013), (418,0x37c1ac0b604b824810c016), (423,0x7f83841ba0cd05f82dc138013), (424,0x5c01e00e1060028010006c0340124070013), (462,0xb883e41c20b4054828013209704a81e009204101c00a0026011), (463,0x1f20e106c035c17c0b805a81f80f0013), (544,0x3e41c20c905001c40da013), (556,0x5201f20e106c83200d00500278134092013), (578,0x2500f907483240d003801800a4048008), (601,0x74036019e0cd0648308144092045022010c048), (605,0x1f20c005a02000e206902480e0026011), (608,0xa403601900b805a8280132091034014009e04d0248084032013), (609,0x7c83a01c20b705002640f00710378120030013), (635,0x7c83d01c20dc06a822410a054), (677,0xf406e03601ae0d505e82e816a09e04a0248114054)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdcf043583c2c006e0207037e807a409790207837881be4009e0ef3037d81b9c0e2a06ef02a98244418b603a301cc833cc0dee0d33069a80eb406a101e9838381be40eb604bb04ac400ae0df20013078781c1c0eb600550027834bc1de606fb037381c540dde002b064980bb40dfa0d430265807a40dd20337045482bc411560207005880454020e07610385818bc0b3e0ba502f783a94185a081d038681e3c08a60d8a8103c1c540dde004f0383800ac05da06fd064981bec1de601e903748132c0dce08a9052481bfc1a860013019b822ac15e20055037c81d6c1e1e037107b380dac08ba06eb00f8807dc1cce0def038781c6c0e3a00450024830d4195204530381807240e0a0c51022d811840e02017d011c8081c0432021104d181c3410ee062b0196c13ec0c4d01e9802781c1c005602ed037e8132c1de60d4306498004c0df2075b002a807a40dd60e7b075b83a740002032d01b880dac0e8e073b03b0801ec0162070b03178167c174a0c4d02f781bdc1d560ea5003a8018c058a070c80f4c1c1c00aa06f9000983c3c009e002b017681bf402920ef306a1807c403ee04cb06498399c0eb60d2f06f781c3c0df60721038e81b9c0e2a06ef0202821d41d620ea7011c81c2c0ec2010700e080b84091a0d7b02f28179c0e060a9906c6831441d9e01e3037f81c140ef6049704b782ab411560531038081e2c026a01e900d7412360df2070b03b081c540dde06e7037d821d40e0e01f100fb8013c0996075b06f781c3c0c560527075081c3415e20dfb043181e3c155a0451016483b3c0e0502ed864983bcc0df606e7038a81bbc03fe02a5037881ba4080207c500bbc226c0745002b802781c1c1cce06f9000983c3c0eb60055077981bec0dce07150377800ac0dfa0d43026580bb40dd2037101b580cdc06ea08a9022e808dc047a017703808123400f601150083823c40e7607610385818bc0b3e0c4d0537801cc186a007f03d88145e122a06f28246c1c040dd60715037e81bbc0dce06fb0374822a4009e04cb07798350c0df2075b069781c6c0e3a00450024830d4195207b1038182454039206f30382837f40426021b022d813e407e2070d01cf8123412ce0803061d411760dd6004f026583bcc1a8606f9037d81c6c0e3a06e7038a81bbc0486024d002280124020e08f1065481d1c0ec207030385807240c5e059f0382831440bde05eb029d8307c07e20bb905a281bdc0fae0b59042b8038c078b03c5043340bb6009e002b037e8132c1de60d4303838399c0df20013078781d6c00aa06fb037381c540dde014907c3808dc047a018300c481c040dfe0d0903b083adc020e037501b4821d416e6011b017081e3c08ba0bbd05c681c0c05da05170386837141bf602f706f64145e031206ff00c181c0409960d2f037383e8c0a02096702ba81bcc08f7047b046640bb6009e062f031583b3c0e1a02ed06fd837b20293004f026583bcc1a8606f903ad8090c049a0e9d0083810140ec2070b03178167c1d4e05eb06e3814ec0a8e0d8a8015c1be400260f0f038d81c740292002b025ec1ba406ea06eb000cc0114003200488015c013c0df20013078780524076607070733800ac0de2040103ad801540df606ef04ac8093404a2010703a381d840e16062f02cf80a2415d503b3838d81c7409a204d3061540a261dde04e10381400ae0df20013078781c6c0e3a002b037480dd40dd6000d002440526009e0707073381be400260f0f03ad8090c022a0237008380614015b07610683400ae0df20013078781c1c0eb6095907108090c06ea0e9c8009c1c1c0df2075b002783bcc0df606e7038a81bbc005606e900098324c00d601ff00fa807bc029206f1002c8226c166e0325066a83c1407ea06ff038083c5c0f0606f3058282e540f1e07c703d88316c066a03af01d9802b4099204d502ea8144c0e06011d0144808e40422061f038640a260dfe06f506f781c3c0e36071f012480944191a086b00af8097c1e0500ad838a81ba40dde06e7037d81bc411360ef305ca81e3c0f8e0c5b0383833540dfe0783002782cdc07ea06f7078281c0400b206f50035801541bde070f038d81c7c015a02390564808440e1a02890679802dc10d6025f025e81c0a0513070d037880a1c05120f08825ec18ac1a5e0037012e817bc0e160baf025ac18441e9500ad837b834cc0dea071b038e81c7c0492024b0435833cc014e0037005680d460e1a062b01a1c16dc0bdd006b837483bcc0df606e7038a81bbc0dfa04cb024f822a41ec90059837481bec0dce0715037781bc408020057844d82cda0027002b037481c1c0df2075b002a8013c1de606fb037381c540dde0343003581bd40ebe04b503788226c19aa0f05037f81c040f06018501a8809240496024d01278094404aa010700868004c099604588009c013c0e36071f037a821ac006e06f9037883c2c0e2a06e9037781b9c0df6089b078281c041de60cd506978004c00ae0b37061c8357c0aa6078f04bd81ec4065e0059019a400de18ee0036802cc0eb40e1a062b037581c840e3a005900e6804ac1b3503ad8072803840de60383037b401660e0a005906a3817aa00b30705038e81c540c56051702e781c34097a00e505bf80e0c0de50057838a81ba40dde06e7037d81bc411360f05038083bcc19aa06ff037c8013c07ea03ad037b83c5c18b600e10379833cc0e1a0ce702db818ac1e1205ef0570800de0b4a07028009c1be40de20f0b038d81c7c0dea086b064681bfc0e2a06e9037781b9c0df6089b077983734064a0d5f02a981e3c0f6203350009800f4006e013f008e8298c0e050013837f81c540dd206ef037381bec0de2089b038881c940e26072306948015c0e060059008e8004c027e019500ad412d60686006b001581ba40df207070027834bc1c1a0249004d80d441ba204d10254c134c1be10343801581ba40e0e06f903ad8013c0df606e7038a81bbc0dfa04cb07ec83e14093e08a90317818ac049a070b07e981c3200d7004f03838399c005606e9077981bec00d5) (ReplayFast.packedGroup 3 0x6a3000303438261c01fb07410016400ae0e0e018b03ae8013c1cce0013031a801541de6071b038e807fc000e023701208090c048a024b01268093c05ce002b065380dfc06ee00490375400ae000e01ff00c581d74009e0635074e80ddc09a20fe70386800ac0e8200fd053781a3c0059002b877980ff40fea04490003807fc0316075d06f781c3c0df606e7038a81bbc130e0cdf043a823141a36006f0423834440e5e072d038182d7c0ef2002b02cf83b3c1c06070a8015c17ac079603d307524004e00aa0707002781c6c0e3a071f037c81d6c00260f0f001581bd41c22075f03788041c049a0115008d804640766))
def a4 : List (Nat × Nat) := [(9,0x1e00e10600200070013), (12,0x8c0260092038010006402c014), (21,0xf007082d410004901c00a4026011), (27,0x7c83d40ea013), (43,0x3a01840b805482881400920488228050010), (44,0x3e41d00b505000a0026010), (53,0x3e41d00e10500120026010), (86,0x3e41c20b5026010407a013), (126,0x8802400a003d0180080022008), (164,0xb883841920c005a82000f007101c0080026011), (187,0x3a01840b805802a41480a20490244114028), (244,0x5c01f20f006002d010006c02480e0026011), (259,0x13607a03841b00c9060029010007801c00a0040013), (324,0xa603f41c20dd0360124026011), (374,0xf906002d41000710348124070013), (406,0x8003fc1f40f607703841ae07e), (417,0x8003fc1f20f407403600f0077), (424,0x28011008003041780b8058028013208002801240820380180080032011), (470,0x1520a703f810407e013), (473,0x4601f20e106c80e0040013), (482,0x3e81e60be05e02ec16a0aa), (573,0x1dc0de06e834019e0cd06282b813c090045013805e011), (596,0x11807c83841b209802480e0052013), (602,0xff07e83ec1ee0e106c0354140060), (651,0x68033c12208c04400b8026010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f0222811241abe07df065d81e3c066a0703019f834a406ca06ad01f1833ca08bb0013000581ba406f6002b037a8013c0c6a0707069783bcc0e36071f03ab81cac08ba06eb0651811841b9e0095067d81d8c0816070b047f8091400f6023706f8805fc030a04d3038082e640dfd0461822e81bac005606f5039581c1c0eae0013000581ba406f6004f069781bec0dce07150377809240136009d06f883b6409a6089b06e883c14046e017f038041176005606f5039581c1c0eae0013000581ba406f6004f031a834bc1de606fb037381c540dde04d10206821ec1ba20cfb066a809240dfe007f80c2808da0017002b0009801540e0e071b038e81d740316007f00058324c08ba037f01bd80ddc0dd60003077441176009e06f1020581bd40c6a0ef3038d81c7404d206eb000180c8c197a0b0103ec80e9c0703035102698132400860703004d832ea06a306eb037a81c6c0e3e05e502f3800dc07ba086b037b8026c016e098b01a8833ca064706eb000181bc41de606fb037381c540dde01fb00298014401360c8d0785805dc0059026983788013c1de606fb037381c540dde04d107ca823141ad20f15037b8014c1e4d000b838381d7400560013038d81c740016037f01bb81bac000602688005c00ac0702004f0009801fc0de2040b03838062c0eba0635002a834bc1de6000b04ac82ac40e92078303c08373c0dfe070b004d8139c0ff208e303038112403f604d105cc814bc0e02061906be4002e009e0635037a81bc408160ef3047081bec0e36071d037381c540e3e06ef0121809240496086b004a800dc0e5e0323065e82c04197607030264817ac073e03a90005823140dd6004300e681c140b6605bf02de81c3408b70c6f037b40e7e081603dd037b833cc073b0d8701a8c16fc0e090323838d81c7c0dea0249004a81cbc009e086b001b8092c048606f10779807ec1bb604d101d4817ac0646011101d681c340b6a05b7067940c8e048601fb026881bc400a60e1701ce80d8200ff070703ae800ac0026071b038e807fc000e007f01bf80ddc0dd6026980248090c01360edc803fc01fc0e0e01ff03ae800ac0dea004f0009818d404d2095903c08373c0e16009d03fc825a413110269837a81cac1de602450124809a41311007f8383807fc0316075d00158013c00260635069783bcc1fea0e0d01bb81344081a024904ac81d240f060781037f81c2c0ff20b9902738181c089207010297818641e3a070c8015c013c00260635038383bcc005606e901bd8329c0eb6007f037e801ac099602ff864983f6200ff070700278004c0c6a0ef3001581ba406f60ca703ad80ff40fea0449073381bec0dce07150377801fc0de207c5044d833541e0a03a9037f81c04030a0d9501258357c0f1e07b1019a80ebc198e0cb8803fc1c1c009e0013031a83bcc005606e901bd8329c0eb603fd03fa811241cce0055069781bec0dce07150377807fc00fe0237011e8063402fe018506b381c040dfe0bc903da81e3c10da0afd03c980c8c0de60b09010981c34130604190163c13640f6d007f8027818d41de606e901bd8329c0486024b003f81bac1be204d300e68074c0e0a070305c18089e0b6605bf02de837b40e19007f8127809340496024500ff8013c0c6a0ef3037480dec194e03fd03fa8112401da075b037d81b9c0e2a06ef0268821ec1fce0cd5078281c340dfe0701066f806140d4e06970651813041eb9002b800981fd4009e03fd031a801540e0e0ef306f781c3c0e36071d03ae800ac0dfa0d430265801fc194e090501bf80dec06ee06eb00008012400a200b1016d80bfc17a206ff06848125c058e0c9300fb807c418fe0bdd02f3817940e06035103a0800b4044e0ebf037b8300c0e1a0e03007480bf6051e02fc81a8c013c1cce0d2f06f781c3c15320ecf00f18380c0a62061b038640b1e005606fd00098013c0c6a0ef3003f8329c06fe070701bd8350c06ee06eb000081c6c0e3a0049002882f440dfe0497003d8090c06e603fd03fa824140996075d073381bec0dce07150377808dc047a0183038080d440e0206e7038a801bc108e073d0019802040de60a4f07d4815e408ea04f50244401fe009e002b037e8132c1de60d43038381d74002603fd0733818d400aa0d2f06f781c3c0e42071d016380dfc06f60377021e839dc0dd60e9d037f8000404860051003d80454037202db06848125c0ec20111003f8324c03ee01f1063f82f740bce05e5038182a641d9e01e30701814c40e1a039f0284816dc0e0a045380e4806ca00ff0ef3037e8350c0e0e075d037d81b9c0e2a06ef011b808f403060701003f80d460aa6091102388243c116e0a66803fc01bc108e073d003f800cc0de60fa902bc83be4110d02c78027800ac0dfa04cb07798350c002607f501fe81c1c1cce0635002a834bc089202c701a88324c18fe0bdd02f281c0c0e1605a703b083b0405a202db017083a74130e0ea281a8c013c0996070703ae818d41a5e06e7038a808dc047a0f8700c18062412d6052b038081bfc09d204d902808293c19b902c7802781bf409960ef306a181fd407fa0635037d81c6c0e3a06e7038a81bbc04820243012583a741fce087503868337c0d0e069700008014c1fda0bd100258324c03bf02c7037f400ae0e0e075d000981fd4009e03fd0733818d400aa0ef3037d81c6c0e3a06e7038a81c7c0dde018b001581bc40f8a01df04ac808e419260f4d05d3835d418fe03a7044d8002c0f1e06eb038181e4c03a6004300288026c022a035106538241406fe0b31001681bfc0e7a074106848273c012e0cbf01ccc0f340fd208d281a8c1fd4009e03fd031a83bcc0e36071f002982cc41552002d037f81cf40e820d0904c380444139e036d01b9810f4075a0083004b81c340de6057707d4835c203bf004f031a83bcc0e36071d012180d44194e037f01bb8077c0dd503518121807ec06ee035080fdc1c6c0e3a01fa81a8c0934048206f103fa8013c07fa0635077981bec0dce0715037781344118a08f707fd8014c06a1) (ReplayFast.packedGroup 2 0x25881b2c1ba406f60715037781b9c0df606f1044d83c140e020ef3066a81bfc08160b3702a9818d40dea08e1038d81c7c0492024b01278095410d60095001b81cbc075203650375811640bd6039f0222811860e42071d011381c14039a012b00da806c403ce0eac81b2c1bc408160ef3038a81ba40dde06e7037d8226c0752037b031a813440bd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5503838013c1de606fb037381c540dde000b037480dec04b2039f03788102c11360b37066a83c14192606ff038081e0c030a036506ca40e7e0e0e01ff022e409660eb6) (ReplayFast.packedGroup 0 0x12cc1034192206ea8005c00ac0026))))
def a5 : List (Nat × Nat) := [(5,0x1e00e10400124070013), (21,0x1e00e105a8200070013), (63,0x17007802000e206c0340134092030), (239,0x7403841320590260120032013), (253,0x46013004902080e0026011), (275,0x4d81f20f706b8104070013), (300,0x2500f906082e415006801a80c0026011), (308,0x10007403841700a004c820007003501800a0026011), (355,0x70837419a0ba04f027012408a), (382,0x17e07f03dc10007f03d01b807c037), (383,0x8003c01d20e106c032414008002400c0026010), (401,0x7402e0168098028012408203801800a0026011), (424,0x4001f20e806c02fc1700b4054829c13007802480e0026008), (448,0x8003e41d00e106082fc17a0b805a02a414e09803c012407001900b0050026008), (460,0x7c82fc1780b805b02d41480a204a0248068032), (462,0x1f20f707a03601820b803c01dc06e013), (553,0x15606b01d80bc05702a8148032016), (557,0x13605f82d80fe07601c00c802c013), (560,0x2ac13607c83dc09e04902080e0032013)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25507158001c1d9e012d017780bcc11660dbb01d6829fa05ff004f037381c54117e02f5076740bde0df2075702d1817ac172605b502e0836b41b79025b838683a3c0b6a0b5f010ac30bc0bd50197837c8004c1e1e004f00058034c0dd604d10383803240dea0e67005f81bdc01ae00d503ab837bc0e1e06fb039081b9c0e2a071f0377818bc0c56070b038681d84032e0c9300ff807dc03e20eb1037e8380c10ea0199038183b3c05ce02e10431808e4109e0aad017b81dac04b609c280cbc013c0c56070d031781c2c00260527037c83c3c0e0e000b006481bd41cce00bf037b8034c0dd600d7006a81d5c032e06fd010a839ac0de602f9810980394047a025981268213a042b0715037781bac0dce06fb037e821d40df2004f031781c2c0ec2062b038681c1c0dea0e67037b808dc049a0251012a80b9c109e0c13007281bcc03be0e0902e78372c0f1e07cb05b980cf40dfe08a304fe81c5c144a045505df81c0a03bf0715037781bac0dce06fb037e821d4009e04d1037a81c840e3a0e49023881c1403320703076780bbc05e60e4b00d740666152e0a2e80cbc1be4009e062f038581d840c56070d00098148c0a4e000b006981bac06ea0f0f026881c1c019206f50733802fc0dee00d7006a81d5c0df606e7038a81bbc12b2018b000380904049a0255017382aa4005a0b31042781c640dfe0c13007281bcc1f5201df00cb806640e06087505b983b3c0f1e02ef017980e3414be0dba80efc1bcc0dfe062b03868148c0a4e036f01b481bdc0dea0707077981bec0dce071503778173c0bb20dcb03c780cf414f20bc303f081f4c169a0ad903db81204077a081b010a811e40afd0199838381d5c12b2024100038062c155200e5037983ea41826002d038c82cc41c56070b03b081bd41de606fb037381c540dde01970381804b4116608c501d68299a032f06f3037f81bd41de606fb03778369c131e0bc701e180f5c0b76088701de804be1052080e8009c013c001606f9006981bac09a20707006481bd41cce00bf037b8035c01aa0757069783bcc0df606e7038a81bbc19c60875043d80024118a06fd00ff825640316024101268094404aa02e70009801c4025e00f100778304c1baa0e2b045682aa41a12007d037980e441f520a7f055780ef40e0a07d303e88368c1b52052907e581c0c0512012d0386404be009e06eb02688399c0eae0d2f06e2816d41c7205eb06d08167c0b4605a706d981c2a00e3004f02688399c0df20ea702f28179c169e070b02d3817040b7a070d06e281d8405ae02f306dd4004e0e0e0757038a81bbc001606f9006981bac0dce06fb00278134419c60875037e807fc019206f507338256405ce024f01228062c118a0009005f81bdc01ae062f031581c2c0e1a07610009801c4025a070302d18065a025b070b01738093c0dfa0def038782d7c1d9e0779070181d94024302710090826ea002706f90027818bc0e160761031581c340e0e0757038a81bbc001600d3037581b9c0df604d10671821d40dfa01ff006481bd41cce0959018280b9c049e018b0004821ec017e06f7006b803541bde070f0396838ac01e2001302e781764032e070305af83b3c1c06077303ba804bc025a02f9038281c040a160e3280cbc1c2c0dfa004f0375813440dea06fb037381c540dde0341058d80d8c1786070501a38233c11960b1300c8c0664032e02d08009c1be4009e062f038581d840c56070d037e807fc0dd604d1037a81d5c1bde070f0009836bc0e0a002b038182d7c1d9e005580978380a00570341054b80d8a0027070b037e8013c09a20e670697837bc0e1e0bc702f481c0c15320d8d05af8078c1d9e06ff0701804bc025a070504c881c020017004f077981bec0e3a06e7038a81c7c0dde00550009818d40056000b037e8132c032206f102058154c122203a30483824640bca05e7049481cbc0dee06f30772834cc016e00a3055083ab20323004f000581bf409960013031a81c1c0eae0191037480dec05fe006a80c8c00ac0dea004f0009818d40e0e071b038e81c7c0322037f01bd80ddc0dd6000100248327c00a2009b038582f4410d607f9037f820ec1a3d019183838096403e201f70649800ac0dea072b03ab8013c001606fd02658004c0c6a005507798110409120191011c80e7c0bca0cfb02f3800dc013600b7004c80b7c097a01df07fa412f6009e0635037a83bcc11c204cb0697837bc0e1e071b02228349c0e160a89016b83b041c0607030386813940523061b02974077e0c6a071b038e80a440986068700008014c17a201df002540a46044e0705077981bdc1d1a0ea5014881bcc0e1a057706b740e7e0e0e001300158002c0dfa06f503958064404b2004f02058103407e606eb07fa80004097901918027811040dea0d2f038d806440312096b037f82f8409be04eb01cf412f60dee06eb0027801540026063500158002c0dfa04cb0649812240e0e0441037a81cac0eae0d2f038d81c740dce0715038f808e4097a009b004e802dc0086007500318016c0de605390380812441c1e0b21029581c340a0604f90382807240516070300528232c0fde085c829cc1bcc1de60211010c81c340a3f0f790260c109c1ad904bd8027801540026063500158002c0dfa04cb0649812240e0e07570220808e403e201f7037a81cac1a5e0def038781c6c0e3e086b004a81d8c0e16048d0380812441c1e0b9b038681c0c10c604bb812f82ab2091b070705da808440de60a690386412260dea072b077981c6c0e3a071f01248092c1c1a0095077281d1c0ec60b8b05d28111c0e160eaf037b81bcc14d2045d8214837040e190259801581bd40e56070703ab8013c001606fd02658004c0c6a0055038d81c7404b2037f01bb81bac00020049003d8026c11fe0ee50205824e204b3002b037a81cac0e0e075700278002c0dfa04cb0009818d41a5e071b022080964046e0f8700c18062412d60701037f813ac173204df01cfc1c2c0e06036583b182a2a04b306f5039583bcc048a0249067d8102c04b1) (ReplayFast.packedGroup 2 0xd5104018209c109206f2812dc002c0df200bf037b81c1c0eae01ff0027803240dea0e6704ac8093400260f0f006981bac06ea018b044c81d0402160c1301208001c166206ff038c8035401ae025500cb80b9c00e2024f01b780da409a2025b017b81c0c05fe0dad0182828fc18e60bec8182c1bdc1826070700c5822640e82075700ff8256405ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6e7038a81bbc03fe095900c58001c0482024d012a80b9c11320b310554801c40e320741037f8042c1826025b069f8154c08d6046905b9820c41166048303c782f1400fa) (ReplayFast.packedGroup 0 0x1c60df6))))
def a6 : List (Nat × Nat) := [(5,0xf00708200070013), (9,0x7803841800a004000a4026011), (21,0x7c83a01b00d505c02dc16a0a004c81e0068018), (42,0x38181fc0fa07b032015c092047), (56,0x10007c83c01c20d806002e016e0b5058027813809904802000f007103601240820300148080026011), (144,0x17107201f40d80680328154092024), (150,0x5c41f80c804001fc0e206c03401540a003c0138090026008), (151,0x3c81de0e607203081560a2), (200,0x17c07e035410007d036015408a03c), (203,0x8083c01c20c004000a4026011), (204,0x7c83a01b00d505c02dc16a09904401e0068018), (239,0x2f815607e03a01c20d005c02dc10007f03c01c409003f01e00d0030013), (266,0x10007c83d81b00b805a81e00a8013), (300,0xb883000fe07d02080f8060020), (328,0x10007f83dc1c20dc06c02fc140060), (380,0x78030010007f03e81c40d806802080c005e020), (434,0x3f016808003e81b00b805501c00d4048014), (558,0x9b03f81ee0c105f82d815e03801b80c802c013), (582,0xb803f41e00c105002000de06c028013c080013), (605,0x1c0c0ea06a03301900aa035), (608,0x7f83b81820bd05802bc14c02e), (655,0x1fe0ee07083041600af053028008002e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63503838004c1de60d43037e8062c0de207c5073381d7400160413037d81b9c0e2a06ef01bb813441aea08e704628324c020200f301d4808dc1ff6024101238093c01b200c10343800fc0d2a06f7001683a6c13de07390379801a604260086800bc1c1c0026004f07798350c0dfa018b037881f141cce075d00058104c0df6071b038e81b9c0e2a06ef037c8005c0dd6004d00608000c0dee006902698011c04860051008a8256404720c9301d182524113606f30554800b4010600c383a08252a00d306f900058005c0dd600c1037b8004c009e0ef306a181bf4000600d90026801a40de207c503838399c0eba0413038d81c740156004701218045412b20c93075382d3c074e070b038680eb4109d00ab80e68074c0e0a070302de801b60b4605ea800bc01a40df2070700098013c1de60d43037e8062c1cce075d03788002c0df60713037381c540dde04d106ba823141926023701278005c01820041001f832240dee013f0381831040246011d080181e3a002f070700278399c0eba001307798350c0dfa018b06ba8324c046e025301268002c0de2041303e281c540dde06e7037d8231407520549029e8134400d206f9069783fec1e1e0375003681bdc13de0c4101c581bcc0f1e08b1019e82d240e020bad01ea80f8c0e0a007102f58167c0b4605a7038581c0c1d26076106d18078c002e09670386401c6019a05dd043e401b60df200c300558367c1b8a076106c582cfc0e150069837c81c1c0026004f07798350c0dfa018b037881f141cce075d00058104c0c5e04d5031581c2c0e1a0761000b81bac018206f700348256404720c930109825240de50069837c8002c009e0707000981bc408260e67026a818ac0e1a062f038581d84002e06eb006081bdc1de60d43037e8000c009a075d037d81c6c0e3a06e7038a81bbc0482024301268011c021601cd00e98304c1b9203ad038281c0c113605bd02d182f44187a06ff03cf8137c1f790017837c83bcc1a8606fd037881f140eba06fb037381c540dde08c506df80ea41b92024d00858252c1e1e0ffa8009c002c0e0e004f077981bec0dce0715037781d5c0026063502078005c0dd2037b00118329c1a4e06f503858033c0f0206eb066c8134410f606fd0539832941a0604a7046f4008e0df606e7038a81bbc01a606eb043d8344a002f000b00278004c081e0635038381d5c1de606fb037381c540dde0023003481bac01ba00c5000b8033c0dee06f503fa8329c120a037f01bd80db406e604150210810740f6e070d03798084c00da06fd0265834fc00e20f3d0773401c610120769038681c1c0de60213069781bfc092e04d9023c820c40a620481027a8201c0faa057d02ab401b60026000b003481bac018a06f700278103c1de60023006781bd40fea0905021081c340e0e041d03798084c0c6a0ca701bf8037403fe0267026983a7a00d3002300058013c0026040f031a81c1c0eae0ef3037d81b9c0e2a06ef01bb81344161a0ca70221811140e1606f503f781e04017606f705688394c083e06f303868084c00d206fd043a83b8c18120d028034c004c0046000b0027818d41de60377065381bd4017606f7072981c340e0e0ad103798084c081e0445020f8108c0e560b0d038581e04088607ef026881d5c0df606e7038a81bbc03fe095900c58001c04920edb043d8340a0047000b00278004c081e0635038381d5c1a5e0ef3037d81b9c0e2a06ef006a8040401e600fb00648034c017e06f5037581bdc1cce07f501bb81344170204490671833940e1a041d043d80024118a06fd0379807fc12b2018b07158084c115a0241074182f44003606ff038082c84173204df009681c0a0027000b037d81b9c0e2a06ef037c8034c0dd600130374821ec06ea0d128009c013c001606f9006981bac09a200bf037b803240dea00d7006a81c1c1bde070f037d81c840e3e06ef00cb801c40dfa0d3f03b48203400260c9300fb807c41d4e05e502f382d3c155a070b02d3817040e1a0dad06e280b240ec209c104e18077a0027004f000581be401a606eb026881bec0dde0197005f81bdc01aa00c9037a801c40dfa0d3f000980dbc06d20f0f03838399c0eae002300c1806241d620e6b038081bfc0de60d09017c820240dce071503868351410ee056f07434008e00e206fd00cb81be400260f0f00278002c01a606eb026881c1c019206f50733803540eae0237012d809340046084f06e2837e40e15002383838013c001606f9006481bd41cce0757011b80b9c04aa025b006a8034c01ae06eb005f81bdc09a20197038a81bbc0dce06fb003881bf410ea02f703818199c1a7e080d04048004c06de036901ba83c3c0c8e065300778304c01ca06f303e780bfc0aa603050036801a40c96002303fe8167c147e0c1f05ac817ac1726078f0306817040e0a0db70273835fc0e010023837e8154c0c9a06fb037781bdc1a7e06f9007281bcc0f9e064f0609819640e0e08af0173809540cc60769038a81b9c10ea063d032f819040c92066b032b819540cea065b0337819f40e420665038d8190c0e3a0645038f819441aaa0d53033c81c2c1d9e08a7070480b2c05ea02ef0179819c417260677033d836b40ce6066d033481c14035e0023033081bfc16e6078f01a480e3408ca08e9032e811cc1f52044d031f82a6a0047070b037980b9c04820def038781b940dda0725038981c9c0e2e01e10017826d405a20fa904e2809c400460133070140c160de60241077982aa4115a0fa901c880ef205ff004f0375813440dea0ea705a7836b403bd02f78549828ba04b7070700278002c0df200c9037a8399c0eae023701268034c0dd604d1037d81bbc032e00bf037b8035400e206fd069f820240026036f01b480dd41e1e0d2f037381c540e1a0df9076a839141a8a05b5043b81c2c1b2205a302d383a1c1b66057102b78304c0de60701076f801a41161007180cb8002c0df200d303758004c06de036901ba83c3c009e04d10383803240dea0e67005f81bdc01ae00d503ab83bcc00e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24304ac808e419260ba701d182524197e078f0379811240f260213010d81454170a070d02e58187a01af008303758002c018206f7006c8005c01f6010100098013c1de60d43037e8000c0c6a0707073381d740de2041306f781c3c0e36071d00558011c048602db04ac8324c03ea01ef063f82f74169e0703038583b3c1c06070c8041c013c002e) (ReplayFast.packedGroup 0 0x1af06f7006b8134c008e))))
def a7 : List (Nat × Nat) := [(9,0xf00708200052013), (11,0x3c01c20c005a8200026011), (17,0x38414009102080e4052013), (52,0x12e05701fc0e203e01800bc054026), (54,0x8003e41ec0d806a82e016a078), (56,0xf907482e016a0b204a01e4082039), (65,0x3c01c20b504c8200026011), (85,0x4001f20d805c02dc16a07802c8124032013), (97,0xa0030010004101f00c003200d), (107,0x10007c83c01c20c206082f01700b505802a41480a204c024811408003881b00a004902080d8068030014008003201600a004c022008), (379,0x8003e41b00d505c02dc16a09904401e0068018), (386,0x2e20be05b82a8150090034014005c029010004c022008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f7006381bf4031600d100658020c0eba0ef304ac808e419260b4f03868084c0de60949020e81f64120900cd804781c1c009e0013000581bc408260017037a800ec0dd600bd037b8031c0dfa018b00658020c0c6a075d07798349c088a0ad10385810840de60781067081c32011f003b03758013c0026000b03788104c002e06f5005e81bdc018e06fd00018032c01060635038381d741de60721038d81c740dce0715038f8090c048e0249012980b9c011e04d302648011c0e06037f04708349c08860445056881c2c0fc207df03fb81fbc083e0423037981e0404ea07b7004980b440336097f039a8137402460eea8063c1bc41de606fb037381c540dde0553049f4023e0492024301208002c002e06f5001d81bac017a06f700688013c01060635038381d74002606f1020981c6c0e3a018b00018023c06fe037b0023800b4039a01d3039e81c140e0605bd068b817aa011f003b03758000c0e0e018b01248091c00160017037a802f40dee00d100658013c0106063503ae8004c0de20413077981bec0e3606e7038a81c7c0dde08e106938110c088a0ad1038581f640fee07ef020f8108c084206f303c081edc0e1a021300478226c0752038b01ee8021c0bd60735012d4023e0de6070b017381bd41a5e0edb07418023c003602d10380813741641003b80278020c0c6a0017038381d74002606f10005834bc1de6037702688031c1ad20c9302a981bf40316003b04ac82ac40f060781037f81c2c0ff20b9904f8835f40e01003b837883bcc1ad20553037e8062c0e2a06ef037381bec118a04d101bb818d40eba041301208091c019a0443022282b44161e07d903ef8108c0de6070d01d48084c071603db00428021c06c2001b039c800ec007e070100168125417d100cd812980924048e06f10779835a40aa606fd031a81bd408260377047081c540dde06e7037d8231409a2075d038d81c7c01e600cb006682604202a036103c781c0c0f8e09ef01d481bcc07c603db02f581124006e07f9004983a4c1dda070a8063c1c540dde0013037881b9c0df608c500278134401060377031a8005c0dea070703ae8002c08260d2f077981c740dee00b9005e8117c1f2a0d2702218111406be0361037e8324c0e1607d903fb81fbc0f76078101d481edc12b207ab012981e3c06a6033f027981c0c0a5e0275026e83a4a01070017037a81c1c0eba000b00278004c0de204130779837bc0e1e06fb037381c540dde06f9006580334017206eb037b81344118a0d6906498154c0a7a0549037e8062c010600c704ac82ac40e92078303c081df40efe06ff03858139c01ae036f01388082c0426021104d181bcc0e0209ef0247811dc055707db0240409c60e1606fb037381c540dde070d02da82dbc141205eb03f98225c12420b54806bc1c1c0eba0ef300098005c0dea000b037c8032c0dd600b9037b835a41926004f03788154c0dfa00c704ac81e040e160783037f81c540dde06e7037d8231409a20d2f04c082e640f1e070103e382f6413de06f28063c020c009e0017037a8002c0df200cb037581344017206f703af803340e0e075d000981bc40826071b038f80924049a025500638042c03be070d006b816d40e7e026782f58096e006e009280efc1bdc182606f10779835a40aa606fd038a81bbc0dce06fb046280394075a06f301d4829fc0fa207c7038280eec077a078f019482cac0e0205c1009cc079c1b7500d780058005c0dea06f9005c81bdc0e0e075d03af80934009e001300418031c02160c13012a8094c04920241037883bcc019606eb06b48154c0dfa018b02a4814f40e2a06ef037381bec118a04d100668104c0e36071f0386816d40bd60b2b001b81e3c012607c704f780ea40de6038b006b804e406ea036901b7822c416b60197844881c020273070d038a81bbc0dce06fb0375823140e42071b038e8405406be0361071c81c0c0672034d01a38071416b6019b0311804e40267050900da4035e0e7a0ef30016800d406ea001b05e7812540e0100c7812980924048e06f1077981bd4019606eb005c81bdc1ad20553037e81c540dde06e7037d8231409a2075f006681d7408260d2f039081c6c0e3e0f0f007882604202a036103c781c0c069a07c70382827bc075201c5037980f8c0bd60037004983a4c03360735008e82bd40dfe0701027582c820107004f000981bc41de60017037a8002c0df200cb0375802e40dee0d6902a981bf419260715037781b9c0df608c5026881d7c0e0e075d0209818bc0c5605cf038581c340f020959012380924049a008300858304c075a0b2b05084020e0e2a06ef037881b9c0df606f5006581bac118a00b9037b81d7c1de6071b038f83c3c01e20981080a81e3c0e0607c7013a827bc07520093037980e2c0e6a0068800bc1c1c0eba000b00278004c0de204130779837bc0e1e06fb039081c6c0e3a06e7038a81bbc1cce0d4303e281bf403160017031a81fd4010606eb00018035c194e037f01bd8031c09a604c9026281494008e070303828090c00a201a100dc80b6c12b2023905e8800b4192601f500f781bfc0e32074105d380e8c1a12078f03ca81e4c17da09cf07678066c0ef60137055681e2c036100c7800b8013c0c6a0ef3006b8329c06fe00130378821141a8606fd004181bac0006070700c58399c0eba000b020981c6c0e3a00c7020e810840de6070d0109808e4048600470155802aa018f00170027818d41de600d7065380dec06fe00130378821141a8606fd004181bac0006070700c581f141cce075d00058104c1bde070f038d81c740dde06f70063802f40202004701218014405b6095905e8800b4192601f500f781bfc0e820ba7063f82f740bce03a7068481c0c1d9e081f06998380c072a012d821381c32020307f5038a81c7c0dde01cd00e981c140e060b83052c816b401df07e901e34035e0026004f07798350c0dfa008303758000c002e07f5031a81c1c031606f103e28399c0eba000b020981bec0e36071d037381c540dde010100608032c01ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x635001d81bac017a06f7006381bf403160003006680dfc06f6036d01b98035c011e04d302648147401e70525002381c0c00a2009b001682f440e7a074106348024a01af0635037a81d740e36071f03a481cfc0e86074503c181e04005a06ff0385802640ff204e706258024a011f008f03838013c0026000b03788104c002e06f5001d81bac017a) (ReplayFast.packedGroup 0 0x1dc1bd40106))))
def a8 : List (Nat × Nat) := [(11,0x1e00e105a8200026011), (29,0x3e41e00e105c02d010007101c80c806002800b0050026011), (99,0x1f20c905c02dc050013), (107,0x7c83841820b404801c40da050010004c022008), (119,0x3c817e0b60598288124032), (121,0x8003841b80d906a02d014209e04e026012007102c014006a032018008003201600a004c022008), (128,0x4001f20d806082fc1700b605a82900f005902480d0032013), (150,0xc105f82bc0fc013), (153,0x2ac0ff070837c1ac05802b814808c016), (156,0xab03580fe07602b813c092013), (203,0x8003fc1f40f605f01f809c013), (239,0x2ac0f905c02640fe04101f80d8050013), (307,0x26810007c83d81b00b805a01e00780350190090028013), (341,0x3b01b80d0066832814a04c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89f051d4094e0f96033d01b181eec087207f10127c1fa407990247837b80384009e000b031983bcc18be05e7063f83a9c0bca06ff06e181c0c0e1605a700d3807841d250241837b81c740e3e084700598029a047b06f7038680384009e000b0319834bc0df606ef02b2829c40aba056d044a81c040bca05eb02c18370c051e052b01808218204170715037781bac0dce06fb043a81bf40012087b0027813440dee06f903ac8002c0c660d2f071783edc0e02020b037983a34003600af005a8295c0473073900184082e0e2a06ef037581b9c0df60875037e8023c009e04d100418002c0c660ef302b48051c04160c93011bc08041115020b804181be40dee00bf0027837dc012e020b006c4051e0016004f031983edc0dd604d1004181be40dee00bf03ac834bc0dce071502188038c086e01470295814bc09320857046581bfc0e160703038b81e140ec2095d04be4082e0e2a06ef037381bec10ea06fd00058013c0c660fb7000481bdc017e07a100318211c072e0117029a83bea011f004f037581344010606f9037b802fc0eb2000b031981bec0dce071503778023c06c20ffb052181e3c0f4a07ad007f8001c05da0e6d06fb8082c0e1a0fa10070837120417000b02b48082c110d00ff80058013c176e06fc8047c013c1cce06eb026881be40dee00bf03ac8002c0c660d2f037d81b9c0e2a06ef043a821ec001206fd00c580bb41bee06f3007f83e8401c20dc50717815a40e02008f06d8403fe009e06f9037b81bac017e0715037781b9c0df60875037e80bb4012e0df70379800241cce04d100418002c0c66070d0105803fa012f0715037781b9c0df60875037e802fc0e36071f039581d7c154e0ddb004e8169c012d020b80278399c0dd604d1004181be40dee00bf03ac8002c0c660d2f037381c54086200e3021b8051c0a56052f024c8215c119606ff038581c0c12ea016b80b583aa2028f06eb038e81b9c0e2a04fb043c8248201ff06f30386815a40dee00bf037d81b9c0e2a06ef006c81e8400c6078f042380e5c147e00b3016e816c40e160e970312814d40bce0761014d81b8c05ad00d9837983bcc0df606e7038a81c7c0dde03bb044381f4c0fa207cd03ce821fc11a5008f837c802fc0eb2024101228093414de084700378043400c6073d007183b2400610083837c81d64009e008f037581344080a0083078783842011f06f9037b802fc0eb2000b002783bcc000200530708837f408020405037983adc1ce60e9d039d81d040ec20c930028801ec022a0075038583424167a08f10031820d40dfe070d0071824dc031205690764800d2010706f9037b802fc0eb2004f0005818cc1de606eb020283734082206f5004e802dc0232072b03af830cc021a06f30071803840e1a056900098005c1d9a00070553801d4192600418031800fe153a0590800bc002c0de6056903758013c1a5e06fb038e81b9c0e2a06ef037e812741e220bb705768141c09f608c103c780d4c13b900138379815a40dea072b005f81d641de606fb037381c540dde0875000481bf41722007507668324c00c60a9d049b4002e009e0ef3037d81b9c0e2a06ef00058004c0de20413000b81ba411360083031a80dec1e0a07010047800fc08860445056881f640fbe06f301d480cd400420387065c400fe009e000b00098005c0106008f037881c540dde06e7037d81ba41136041301bd82cdc0aa606fd038383bcc19aa06ff078281c0402fa07830649803fc1b2e024f022c800fc0dd600cb006c81bd41ac208f7059980e2c0081008f837881c540dde06e7037d81ba41136041301bd82cdc0a7a0635077981bdc00760ca70221811140dea07d903ef802f407520335037582c0c1a6607ab01d780e5201070715000981bc40dde06e7037d8005c0dd2089b00058013c08260707077981be40eb60c0d037e800ec0dee09070649814f40a9200830268813540ba206eb006581bd41cce07c506b082ccc0f1e06f303d88023c046e023d00c6805fc030a0213010d80cbc0e0206ff038680dc406d60515056c8189c10ee0c0e8047c005c0dd206e7037d81bbc0e2a001300278002c0df2003b037b81bc411360083026881bac019606f506b081e3c0f620b33037983bcc165e038b0026813140e0a04c903818104c120e05db02e88135419260c0d038381d6c048e024d01278023c06e2036b028e81454028e004f02a4814f40df206fb037381c540dde070d010581d8402160c1303118084610ee0909055f4082e0e1607fd08134023e0dfa06e90779833541e0a032f037f81c04094e0ae08041c1c541de6000b00278004c0de20413037381bec0dde001703748226c0df2003b037b8241c19260c0d037e81c1c0eb60d2f001f81bac019600d9037a8399c1ac20b3303c781bcc0f620083011b808f4031a017f00c28084c065e0701037f81c3406e2050104b3818ac0b6a034f04394020e002e06e9037381bec0dde071500098013c001606f9001d81bdc0de2089b001f81bac019606f506b081e3c0f620b33037983bcc165e038b006c801340826090702a4814f419260c0d037e81c1c0eb6024701268094c0082037101b58020c191200ab00478051e1b9202130066c28c41295008f838181bec0e42071b037381c540dde070d02da817ac0b3e05a7044a82d6c0e160e9300cd83a1c12fe01e300918209c10460085823f81bfa010706f90317818ac0e16070d06e48213a0083025501278091c0dd206e7037d81bbc0e2a078f03d881bcc0dfa075b03788226c1de60cd5078280cbc066a06ff0380825ec094e0021010b8051c0109003f838a83bcc0016004f000981bc4082606e7037d81bbc002e06e9044d800ec0dee09070649830340dfa070703ad834bc06ea0dd1066a83c140dfe070100c283664049e00830020800fc019600f7037a4020e0dfa101501b081c0c069a0fce801dc1c540de206ef037381bec113604130779802e4018206f5037581f1409a2037507fd80ea2002f000b00278004c0de20413038381c6c0e3a071f03ae8005c0075) (ReplayFast.packedGroup 2 0xd980478013c0dd604d1004181be40dee00bf037d81b9c0e2a06ef043a81bf40416070d0129837dc01b206f28129c324c04020246806cc1be40dee020b0386803840e2a06ef037581b9c0df60875037e80024011e004f02688020c017e000b031983bcc1bee009707d0808f404820063006c8091c0a6a025303c781e74077207d303e881f3c112a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc9306ad8082e0bce05e504638222a028f00d903758013c09a2008301b081b9c0df606ef038a8290c0f1e07ad007f81be40dee00bf03ac8002c1cda0df702b48051c1111) (ReplayFast.packedGroup 0 0xa3c03fc011e000b031983bcc028e))))
def a9 : List (Nat × Nat) := [(5,0x780384100013), (9,0x4a01fe0f107082f81680a804c822408203701700a4026011), (11,0x7f83841b00be05b028011008002400b8030013), (29,0x7c838412204101c80dc050013), (31,0x2000f107703a017c0b005782980e002e), (32,0x8003c41dc0e805f02c015e07001b80b8052027), (65,0x7083001720b604000a4026011), (66,0x3b01b80ca0620230098013), (71,0x70830016c0b505402801000710148060026011), (75,0x7c82d415009904481a008203701a80a4026011), (102,0xa004b81800ae04001b808203e01800bc04c019), (108,0x70830016c0b505402801120800148060026011), (127,0x1c20c60440200090013), (163,0x7f83e41c20d806303081800b805b02d41500a205002641100800148060026011), (181,0xa683000fa07102080f8070030), (261,0x10007f83e41e20e806c03081700b505802880f0070), (264,0x3fc1f60f907483081520a204f027012408a), (283,0x8003fc1f20f107703a01b00c205c02d41600a203801a4092029), (284,0x8802400a0030015804401c008), (286,0x1fc0ef07083601700b605a82bc14008003c0104052013), (288,0xb605401a007c0380148098026008), (291,0x1d00e106c02e016c0b504001fc0f00700248104052013), (295,0x5f82f01760b805a8290128034), (297,0xe106c02e016c0b504001fc0e00690248104052013)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cb024c8124c094a06ff038081c5c043e0e3d06bb40b2e009e000b031983bcc0b260c5705388399c04b7018b011f402a60e3a071f002d8211c016600a880a5c1c540dde06e7037d8013c09a20e43043a81bf40296025a804bc1c540dde06e7037d8004c009e04d10721821d40dfa03f70005818cc1de600970152808040bce05e502dd816bc0b4202c3854082832012f0715037781b9c0df600130027813441c860875037e80024002e070d01fb8002c0c660ef3004b8096c0b7605bd02d782a040e0a02150380809f4039601c5014fc31fc0e05027d838281bf403ce018107d94096e0e2a06ef037381bec009e04d10721821d40dfa03f70005818cc1a5e05e702f883cac1e5a027902cf8168c056a070b038180b0405860f1f072881bfc048f049902944025e009e000b03198265c133e099d04d381c540dde06e7037d8004c09a20e43043a81bf4002e070d01fb81be40eb20ef3039081c740e3e009700708052c0b7605bd02d780f8407ca03d9054081c14134a036306d382664067a070302578266c0f1e01c504d581e8c135209ad04d9826bc1362012b011bc1c04042b04930103c15b40b25014b802780fdc09a2000b031983bcc0e3605e702f883cac04fa06d1013c8167c0b460c5f015a81c2c0e0606ff005cc0b0c12fd001780098013c07ee04d1037c81d6400160633069781bec0dce07150377816d4002e06f3005c8324c0a9a06fd000383edc046e0e2f0721838e40e02087b00958030400360141008dc053c029608c30037402e6009e001302da80fdc09a206f903ac8002c0c6606fb037783b540be2011b02cb816841e1e09fb012381bf404020236800bc013c002605b501fb8134400160633069781bec0dce07150377810d40ad200b906e581e3c067a001707178390c1c720363008d81c0410ea000901a68324c0dfa0fb70095803041d0a01e702848187a002f0017012d4046e009e000b0319813440b6a03f702f88168c0e06059f038583b5404f20d2f037d81c6c0dce07150377838bc1c860e390380821d4001201c7037e83edc0402085107da806a40932097f037f402e6009e001302da80fdc09a206f903ac8002c0c660d2f005c8324c0a9a06fd000383edc046e0e2f071c81c04025600c100a08053c02aa0a6f042380284021900c180e580714042900b98005815a4086a004f02da80fdc09a20633077981bec0dde0ed502f881b440d8e0597049b81f5c1502008f81c780eea002706f903ac8002c009e071b038f81bdc002606f102a78020c0dd600c100298023c0dea0ba9008a8046c023201fb01d983e7410d60f0b037e800dc040d008f837c8013c0eb206f700098002c0de2054f004181bac00a600c1077981bec0dce071503778350c080207c5037e835e4074601fb044d80144022a0b31005682552010706f90779835d40dea00b901924004e0dee06f903ac8002c009e0715038f81bbc017e008300098014c1c220dfd03798023c0f8a029f075b81d1c0ec2075f03858167c106a08bb049540a7e0f8a004f00058153c0c660ef3037d81b9c0e2a06ef034d813440d3e08c5062e8179c0bca0385041e831440d3a05a105478171a011f06f903ac81bdc017e00130029837f40de60e1100008002c009e0ef3037381c54011e0eb7073983a740e8e073b03b08324c00f6011503858342400ea0b3d04788167c106a0b7b027681bfc00c6070d0071828ac126e0e7702b480c840769008f837c81d640dee00bf00098014c1bfa06f300008020c009e000b0319813440536070d004780d6c04b5029b837c838440dee00bf06f781c3c01c20b3d079b834d4022e011b003083a941bda05e702f580a141926053502a08165c12660b910129c1cb41341008f8027813440df2075900298384400160633069783bcc0df606ef02b48091c0dfa008f025181a2c164e068d07b8820cc105a053504464023e1f6e06f903ac8014c1c220001077981bec0dde0ccd07928324c04a50013804181be40dee00bf03ac8013c00160633077981bec0e3a06e7038a81bbc0dd604d1000983c3c06d20e1106fe81bcc011e054f046281f1414ce0b75003381e3c1a6a0b49007080d4c0e1a05b3027d809c60ad20ef48047c1be40eb206f7005f8004c1e1e0dfd037983844009e06eb02688020c0016063306f781c3c011e025b038683d5c01c20b3d069a8045c023600610752837b40bce05eb01428324c0a9a053502a08165c126606fd04d08001c0e5a0b90812dc1be40eb20f0f07088013c09a2000b031983bcc0df606ef02b48091c0dfa023706498356c04a702a504454091e0df2004f0005818cc1de606fb037781534093a058d02c98399c10660835041b820b40e1606ff050281d840be20107017083632046f004f0005818cc000e0fb707e04023e0df20759037b802fc00260f0f06fe81bcc1c22004f0375813440106000b0319837bc0e1e06fb037381c540dde0875000481bf4002e070d07ab80384167a0dc5069a8045c023602530123801841d4a0ded05c8814d40a8205eb014281cb41342059704994005e0e2a06ef037381bec10ea06fd000481be40eb20f0f07088013c09a2000b031983bcc0ad20fb707e08324c054a02368009c013c0dd604d1004181be40dee00bf03ac8002c0c660ef3037d81b9c0e2a06ef004781bd41c1a072b03af80274016e01190619804340de600e3007081c340ad2001302a782314002e000700a38019c19e60077014f809560b6e05e680a3c3c4c07550013800581bdc017e0e0d005b830cc0de600e10386815a401c6009d037a81cac009e06eb026881d641de60013000b83b34000e0c63003a8324c00c60937006cc1f5c14a5008f802781bac09a20083000583bcc0df606e7038a81bbc011e054f046281f141ff603aa8047c013c0dd604d1004181be40dee00bf03ac81bec0dce071503778023c01b20361052182f5c0f1e070503d6803fc000e014703868038419be02530145802cc14de0daa80a3c03640dd6004f02688020c06c206e7037d81bbc0e2a0a4303c781eb4028d) (ReplayFast.packedGroup 2 0x5a3038581c0c16a201c7010fc0afc0569009780278002c0c660ef3000383f0403160187065840026009e04d1000981bec0dce071503778390c10ea06fd004b80024054a0201075940026012e06f3038a81bbc0dce06fb00098013c09a20e43043a81bf40012087b000b81c3407ee06f903ac8002c0c660e7f00a5816ec0b8205bd02d782a040e0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xaed072481c14057e05bb02d782a0418ae0593073383ac40446023f0126809440292010705a881b740e8e070b068482dec09de0cb6815fc1be40bce05f1013d809e40b3e) (ReplayFast.packedGroup 0 0x25e1de606fb037381c540dde0097037e8127410ea))))
def a10 : List (Nat × Nat) := [(4,0xe8070830016a0a805002641000380148060026011), (9,0x1c20c005b0200026011), (11,0x7f83841800b505402641000380148060026011), (65,0xf9074030013208001b80c0050013), (71,0x77039c17c0b705802bc15402e), (75,0x8003e41e20e807083601800b805b82d41500a104c82000fe06802080e00600290100060026011), (84,0x15007603400f807003701780a4026008), (92,0x17906a01f40e805802a8134092014), (96,0x2000f907b03601700b502c815c092013), (108,0xff07703b41600af053010407e037), (141,0x5241500900340140070030014804401c008), (163,0x7f83b81d00b805802bc1520a6044010407e037), (165,0x3d81d00e105b82d414009904001fc0d003800c004c022008), (259,0x8003c41d80e8068033c1600af), (266,0x8003c41d80e8070833c1600af), (271,0xa082000f207603a01a00b0038), (283,0x10007883b01d00e105802bc09c013), (291,0x8003c41c20dc06c0334140060), (297,0x1d08e060e60720198052025), (298,0x8003fc1f20e806c02e00f0077), (301,0x17004001c40dc06c0340124060011), (312,0x10007f83d81e20de057810407e037), (318,0xd606401fc0d0058027804c022008), (333,0x4001f20f106c03001700b605402000fe0300148080026008), (335,0x8003a01c20b805a81e00a8013), (353,0x4001e40f107403981c80c205802bc144070)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9802781344002606f90005818cc1de606fb03778002401aa00c90069805cc0a9a0535037e8001c046e05b502e0816f40b5e070d0382828ec150200f1078780dd4036e06f30072837141d120701024982f0205b3001b0522406de0016004f00b9814d40df606ef0009816bc15020a3b02de81c140b6a070d02e0817240a9a06fd02a080fdc09a206f903ac818cc1de6088f03e7809ec03760dc502c782b5409320701037f8079c16d601b706dd409ee0df606e7038a81bbc071a03d703c780cf410f900f180058013c02e60535037d81bbc002605af0540828ec0b7a070502da81c340a9a06fd064980fdc09a206f90319834bc1de607150721806b404f6070300e2809f40e02049305908156c0a56085302c78140c1cce0dc500788304c01ca0dd5037980a7e09d20848813dc0fdc1a29023780278002c0df20009006a805cc0a9a06fd0003814d401a6001301fb813440eb20633077981bec0dde05eb02cb8167c0b4605a7044a82a040e16076101718025c1e1e037501b480dbc04f606f3011b8163c0ab2055f02ad81c340e0200e500c08006c02170b290085408de009e04d101fb8002c0c6605eb02cf81c2c0df20585011b803941b69027b800981be4001200d3006a805cc009e000b02a681bf4000e04d101fb818cc0bd6059702cf8168c0b4e0535037d81bbc112a070b03b080b8c012e036f01b480dd41e1e07030540815041926075907798223c0f9e058f07338062c046e0db5060980394076e030507d4808fc155202f1016c83b3a046f004f0005815040a6a0633037d81b9c0e2a06ef038682d6c1d0d0097838181c2c0016004f029a81bec0dde0a8102a681bf4192603f70268818cc1a5e0ef3013d814a40a56085302c78078c012e055b074981c040352018100c3c04ac16bd017380098013c07ee04d1037c8002c0c6606fb037782a541d4e05e702f281c2c0b7605af02d081d8415020173024e80b8c0df90173838681be41de606fb03778315c0b260dc50447834ea00130013002780fdc09a206f90005818cc0e36071d00048000400a601730649815341f9a06fd002583d8c01550173837c8014c0026004f01fb8002c0c660ef3037d81c840e3a06ef000b816d40b7605c102de816bc0e1a0a810382804e419fe011500dc823c4036600e500f3808dc0de5013980e780724053d00178027813440016063307798179c0be206b702cf8168c18be070b038181bfc0ec201d503c28363a00130013002780fdc0df207590005818cc1de606fb0377800241926054d029a81bf4000e0017078783f0417ce018f00c580604030e0701037f83424106e076102c782b54020e055b03798045c147608950423816bc0786005b002f821f406aa03e8800bc013c0016000902a681bf4000e0541029a8324c002e070d000980fdc09a206f903ac818cc1a5e06fb037381c540dde0e43043d805cc0ba605c102de816bc1d020705051d82a04035a0139037980b9c01ca052b0086807ac038301c106dd404e60e0a070d0027813440df2000b031983bcc0df606ef044781f3c03760dc5008682b54038201390380406ee182600e501dd406b60df606e7038a81bbc07c60ac680b9c004c009e04d107218002c0012054d037e8001c0a82053506498005c0e1a03f7037c818cc1a5e0ef3037d81bbc03760e8102f58165c0b3e05a302d3822541502070b0381809ec05c6052902958163c10a601e305388223c0ab60097074981bcc0e0201eb0095806b40036018100b940b8e009e05a303818167c0e16000b024c812940dfe071703c28363405c6097c813dc1c0c0e16004f0005815340dfa053501fb813440c660d2f07338162c0a52052b04298078c012e00c1062a406ee0e2a06ef037381bec0026004f02688390c10f6000b0004815340dfa000702a0814d419260017038680fdc0df20759031983bcc0bba0ddb00dd81bcc1cfe02a5013d80b9c0b1e07dd03f0820b4181d02e7837c81bcc01ca0759000581264092604a5037f81c040e2e0b7d000d80b76021a02cb8089800c204f706f9000b81c34037606f300728004c009e04d1072180024192605dd06ed8002c0a9a06fd0003814d407ee0633069781bec0dce07150377829c40b06052b0165820340786057b043e813e40a060357038282b1c04f600a9051b40b2e1a5e004f0005818cc09a205830429814ac0a9a06fd029a8324c0e1a001301fb81be40df606ef051d8025c0ab6027b00f581c0413ee0181015fc0c0c10a102a580278399c031602138109808fa037700130027813441c8606f900048324c0bba0ddb0005815340dfa0f2b0003815040a6a0017038680fdc0eb20633069783bcc0df606e7038a81bbc037602a5040680f0c10fa033b019e80d5c0f1e0ac703ce8276407da06c70217810cc0f6e085302c180ee40fa607d1060740a960026004f02688390c0016000902a681bf4000e0541029a8324c002e070d01fb81be40eb20633077981bec0dce07150377828ec1502088f03e782b540b1e0701024c809f40dfe034d056380d8c162e033d038181e3c1e3e079d00a780554077e024d853782fd20377004f02688390c192605dd06ed80fdc001606fb037381c540dde06d10796806ec0786087d01ab82b1c13b101bb80278002c1a5e04d103198162c0a5606e10294820040d92058502a681bf41e560535064980fdc1de606fb039081c740dde0a3b03e78025c0dbe01b300dd8070414de084705fa80e4407750097872181bf40df60721038a81c14069a04f9058b81c041c2a0dd28004c005c0e1a0013002780fdc09a206f90005818cc1de606fb037381c540dde0009078780dd4012e024d037e8127410ea0bb70152816ec0b5e0a81062b8164c03fa0dc5069f803940aba06f28152c3bcc0df606ef02f3817c403fa0597062b8227410320a808126c004c009e03f7026881be40eb2000b031983bcc000e0d0f0152808040e060c5f075381bfc0e1601618598805260f0a016104ba4025e0df2000907878005c0e1a0013002780fdc09a207590005818cc012d) (ReplayFast.packedGroup 2 0x1a500de803c402520ed7054a8179c0de6070d02dd817040b7a05af038282a04042a070100f3836ec035e06fd009a806de10ea0bb68094c002c009e0c9302a6834640df900f1837a8013c07ee04d1000581bec0e42071b037381c540dde0f8d04a882a1c13c6036103c781c0c069a079b03cb809ac0e0a01c706758066c025206ff024c820dc14d5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x70b041a82dec051206fd026583d641d4d0009800981be40eb2004f0005818cc1de606fb039081c740dce071503778134407ee0009037a838441c1a00c907878014c013a) (ReplayFast.packedGroup 0 0x4d602c6))))
def a11 : List (Nat × Nat) := [(4,0x70830015009904000a4026011), (11,0x1ec0e807082e016a0990400104032013), (75,0x3f01ec0f207583a41c20d406802dc16a0a004c82000e803c00c004c022008), (120,0x2a812807082dc1680a004c82000f20380148060026011), (133,0x1800ae04802000dc05002080f8078030017808002200e), (148,0x4a01d20e105c028013208001c00d4052013), (154,0x4641f20f107403841800bc05c02dc16a09804001f00d80410148080026011), (156,0x10007403841700b502c815c032013), (164,0x44419807d02a8134092011), (176,0x19809003e815409a0490180080022008), (185,0xe8070830016a09904001e0026011), (195,0x14806401a00ae055028013c092008), (214,0xf706c02e016e0a70500264030013), (219,0x3e41e20e106483181840a204c8248114048), (221,0xee05b82c015e0aa05301fc08203f), (224,0x2820d603b0178092013), (265,0x17004001fc0e206c034014006002f), (294,0x14009402fc16e0af05402000d004101c00c0052008), (317,0x1ee0f405c02dc16a0af0538264068013), (335,0x7703841ba0da06682f81600af053027812402e), (338,0xb8038416a08003f81c40d004901800bc026011), (351,0x17f06401e40d0057028013c092008), (357,0xa082400a00300088038018008), (364,0x7f030015c08003f81d80bc04f02080bc040011), (366,0xc004802000a004101f00f00700300088038018008), (369,0xf5070834416a08002480f0026011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115002881bac01a60053000081d540012004f0005818cc0d2606db006a81bf40a9a049d07ad83d7c0e1900d5802780024001606db036581a4c0d8200bb000983a7400f6005103758034c00a607f501fe800040eaa0633077982cc4040201d7037f831b400de0499041b8317c0302072f05608163c0a82070102ad8303a01770013074e802c4013606eb00698013c001203fd000583aac0de600d5005d81bf40a9a04cb00278002c0c660c7f038183bcc0df606ef02f383a9c0bca0ea503858165c0b42070d06dc8223c1ae500bb80048004c0dd600d3074e804541d5606f3005d80dec0dee007b00288014c0002075500278002c0c660ef3059881bfc1a120499041b82da40e1a0fb7052d800b40d7e073d076c403560012001303758034c1d3a0115075581bcc0176043d01b980db406f600b1002780ff400160633077981b9c0e2a06cb06fa81c340ad20d7306b882b4c15ce0fa9019381e9c109100bb800481fd4009e03fd000981bac00160633077981b9c0e2a08ed04c381094012f07610385820d416f60093827682e220027000900278002c0c660ef3037d81b9c0e2a06ef01bb81344081a001303788153c118a0f9506ba83c540eb206f50065809a20027004f00048103409a203770005818cc1a5e0ef306f781c3c0e3606e7038a81c7c0eaa0013037a81cac11c20097005d8349c0886044505688394c0e1607f703f78108c083e06f3038681edc10a604a3024e81264092604a50045c1bf40dfe0701000381c5c0f0a001b00188022c013209b9053e8024c01930731058a402ee012e0013037a8013c0012040d026880ddc00160633037d81c840e3a06e7038a81bbc1c1a00c9004e806f4025200bb075e8179c0e1a05c102de81c14017e0dbb00d781bf402a606a500db402fe009e000b0319834bc03ce01eb03808124c0a5500bb800983834034a009d037a80324012e000901bb8013c0d5e00f0804bc004c0dea004f00048103409a203770005818cc1de6071d038f81bdc19fa00bb004e802dc025200970222802b40e1a0f770074837040bcd00ad821383002012f004f000481034002606f5037b802ec06ee0ef30005818cc19fa009d009481d5409a2001702f381b040d5e0153000382a92002f06f5037b802ec1de6040d067e802dc186606f3075281c340b6e056906b74004e0eaa004f00048103409a203770005818cc1de60ca7000b8001c017e0013004b8034c00a602570343802ac19fe0051008a82cc4015a0f44804bc002406ee004f0005818cc1de6001702688329c017e001305c081c34081a0e9103fa823b4082a041f0003834bc0dce0715067b8035402e60c93004b817240b7a03df01e98376c0e0a036306d380cec0e0607b700e28214c04fa0efc804bc013c00160173029a80024002e0633077980ddc194e040d026881bec0dde0b8302f58071c0b2e059f02d3822540b06070b03b08025a02e7000907798013c081a000b01bb81fd411da0415020f8005c0c660ca70268834bc0dce071505ee82e940bce070b01ef81d8406c602e3019d8052e10a607b6806ac013c09a2000901bb8005c0016063307798329c017e00130206833dc1702070d074881fd411da0415020f8001c1a5e06fb037381c540dde00d5036581b3c0db60201079583cb40296053502e98177414f2078f03d080d24128a09d9019d80d0415020c0503db81c0c04c60853015a8126405820f1f037f4052e0012037700278002c0c660ef305c081c3409a200170653810341d2206fb03778052c0b7605bd02d7809f41502070102498315a017f040d037d81b9c0e2a06ef034b823141ff608f8800bc013c00160633077980ddc194e040d026881bec0dce0715037781bf402a6054d024e821d4176e0017012b81aac18ae081d0450817920027004f0005818cc00120ef301bb8329c0dee00bf020681fd411da00ed03aa813440e2a071f03778001c02e60c93029a8090400b606f3077b8105c0e1a0013011e8071c0b920dc30059804a41722072f05d980f2a038f004f0005818cc00120ef301bb8329c081a04d1069781bec0dde0b8302f581c0c0b2e059f02d382a040e1607610171821640b1e01e3073383a4c035b02e5054c4004e0dee000900278002c0c660ef301bb8329c081a07f50476803b4017e000700b98324c0482005b0379813441a5e06fb037381c540dde06cb0009817740dfe0a79024c81e3c10b20853027482f2a02e7000900278002c0c660ef301bb8329c081a07f50476803b409a20d2f00b982f7418fe05e502f381c2c0e0605a703b080b8c10b2052b00f18186c1d26070d00d38370a02e70ef3002780024081a000b01bb81fd411da0633065381b6c00260cb080a9c002c009e06fb037381c540dde06fd009ac21d415190013836581bdc017e07f503aa8134406ee00070369808041e76070d07bb802cc02a60d1107dc400260016004f077981be40026000903788153c07ea0d69006381bac0dfa0135037a8032c0ebe0eb500fd404d60e2a0ef300098013c001206f101fa81b9c0df606ef00058153c120e0d690375800140df20053006381bf411360759031981c6c0e3a0be303e281e3c074e079103ca80e24026a0c8303818074c008e0051008a82cc40dfe0d09024c820dc0906091d03b08209c1296089501d6835040e190135837c81bac00a60759079883e6c00a20115059880d2a00130013037c8013c0016063300048153c026a06eb07fa83adc1d3a005303a381d0c0ec2016303858167c106a0b7b014481bf409960f590626404d60026004f000480fd40016054f037c81d640c660ef3037d81b9c0e2a06ef026882314026a06f507088383401920f0f002980274034a0951007881e3c0bce07c700d682fc2026b07150377800240dce06fb04628013c09a2001301fa8002c0a9e06f903ac818cc02e608f9070f81aec0d3e00d5034881b1407060b4304b181bcc0e8e094f037f8041c0926011306a440026002606f900058013c001206eb07fa83adc1ce60e9d002980fc40e8e074303b08324c0269) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2430029800040eaa004f0005818cc166206ff0684820dc0ec2011100948324c0a9e006f042381cf40066002d003e8062c03020c9b0379404a600160755000981bac00020b31037f820dc009e063307798317c123a018b00ff803c604460f90804bc00240fea004f01fe8004c0dd6000b031983bcc0dce071504768261c083e0096806ac004c1d3a) (ReplayFast.packedGroup 1 0xb9c1c0c0e1a05c102de81c2c18ae070503b083b3c027201b300a9c0bcc0221009780048004c0dd600d3074e804540176009701bd801ec00a2))))
def a12 : List (Nat × Nat) := [(4,0xe10600200026011), (9,0xe104c8200026011), (11,0x8003e41ee0f106082d81680a004c8104052013), (69,0x70306703301900b405702400fe07d02800f807803501900c005e0290120050026011), (73,0x10007e83e41d80e106e82fc1780b504f024811407c), (75,0x7082d410004902080a4026011), (86,0x9b03fc1820bf05b00e0052013), (93,0x7082d816a08002080a4026011), (95,0x70836014008003f817c0ae013), (100,0x1c0c0fa07503300d405e02b), (106,0x7082d410007902080a4026011), (120,0x17008803c41de09004001c40d00500180080022008), (148,0x5c02200e807082401000490148080026011), (154,0x7c83c41c20c906103041440990490228090018), (165,0x4001c20d806802e814009e04e0248114060), (169,0x28008003f81ec0be04101e00e0060020), (185,0x2f81560a004001fc0fc07c83dc1d80e807083501a00b805b82d41600800290104070030010006402c013), (214,0x15507c83d416a08003e81b00b803c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f0005818cc001200130375802ec012e06f102a783d340dce06fb037781c5417c6078f03ca81e44000a089b06a181bf408160759059881bfc1a120499041b8317c0ec2047d073381b6c0dae01b7854c817920177037f00298329a012f001303758013c0e36071d00008025c0dea00cf005d8132c09a606fd00db8010a0177004f0004802ec07e6001303758025c0dea00cf03958000400160633038d81c740462037f00248026c036e0f8b07728250c0df90231802780024017603f3000981bac012e06f5006781cac1fea000103aa8002c0c660d2f077981b9c0e2a092f067d8111415a207f703f780264083e06f303db8214c094604990249812940dfe0701038b8035600360030805dc004c0dd60097037a8033c0e560ff5000080024009e000b031981c6c0e3a00bb037e815340996049d006a8102c04620049004d83e2c1dca05e48118c004c0dd6000900278002c0c660d2f037381c5406fe0aa304b48214c11de01fd83fb81fbc038f07c303db40356001600bb037e81274009e054d037b8004c0dd60097037a8033c0e560ff5000081d5400120633077981c6c0e3a071f006a8327c0092070b0028801ec0136083503fc828a400de0075064683b9410d60c4b01188016c005a0aab037980dec03f900d5800981d540dd60001004b80354001600bb037e81274009e04cb037a8033c0e560ff50004818cc1a5e0ef3038d81c740e3e037f0551825ac038e070d00c78010c013600b1004a802b40e8e044680e3c34bc009e000b03198132c093a085304b5815340dee06f5039583bcc0e3606e7038a81c7c038e05ef0129802540e8e0763022381c2c0f86083506824094e0dee028f038e81b9c0e2a071f004e802dc00ea0eaf00528018c0de600e9042e82f4c047b07f703f7808de0f8207b680e3c34bc009e000b03198132c093a085304b581bd40e56003707728027405be006f003a81dbc00b606f300fe81c2c0ec601c703818137c09ca06ff0111c1e14128101fd837381c54163e01f382768293a038f06f506f781c3c0e36076307608180c151201b3846480b241631018f877981b9c0e2a04fb028381c1403920703046581fbc08320446806ac1bac0dea00cf03958013c00160633038d81c741f16009b004e8010c0552006e805dc1bdc002606eb004b81bd4019e072b07fa800040012004f0005818cc1de6071b038e81c7c017601b70024837c41316037f02698074c0e0a0703006a812640dfe01b302a78102c11de018f067d8179c0e1a00b702df831ba0367004f000981bac012e06f50067806dc1be204d3038d81c7400020049037b8262c0e0a01d30381803540e5607550005818cc0e3e01b3064982e440b0e009d00b28373c012a086b03a381d8c0e1602890625406de002606eb004b81bd4019e072b00048002c009e071b038f8026c02c60dcf004a83b940ec6070b041a80a2415ed01b3800480dfc00260097005d81bdc0dd606f5006781cac1fea000103aa8013c00160633037d81c6c0e3e06ef06f88262c03a60705038180354094604990249812940dfe0701038b8063c0e1a01b302f7816b40b720a8100db8025410d6074703b183472036f06f7014781d540e3a071f004e802dc01320075075780294006200630379803a4003e0bd280d9c1bd40e560def0387800dc1a2e059d004e80b7c0e16006f03b181e1403f201f300d7c380c05ad018f837a8013c001606330697816cc12620b8b057d81394006e0d17038580b7c0ec608e4806ac002406fe001303758025c0dea00cf039583fd4009e000b0319834bc1de6071b037381c540e3e0aa302948214c173604fd04658138c0e1607ef03b18111c012a00c585278106c016e0cae805dc013c0016063307c08026c1f150097800981bac0002000900278002c0c660ef3038981c6c0e3a06e7038a80ff40fea009706538241406fe036d01b9802ec153e0415038681edc01aa0c9302a681bf4018a04d30264813140a3a0525002381c0c04fa014d078f81c040dfe0475041b81204108600dd85fc831ca018b004f0005803540a9a06fd06498004c0dd600c5006e81b9c0e2a0009031983bcc012e0ca701b980db407fa07f50482802ec082a07b7054f81c3406f6017381bf800040eaa0d2f038d81c7401560047002882cc40dfe0499026c814c409ea04f3009cc09f40e0100d5800981bac018a00dd00048013c07fa0ef303fa8025c120a00bb020e81bcc00160633065380dfc000206fb038d81c740dde0c850381803540dfa04cb024e834fc0bce082d02de8164c18ae070502ad804e40e020047000d8060c0253005105c3403560012037b01bf8004c0dd60001038d81c7403a60047012180144025100c580048013c07fa0ef303fa8025c120a00bb020e81bcc00160a9f0386818cc194e037b01bf8004c0dd6000103aa81c6c0e3a004901218014400f600c506498153c0a9a053502a0801bc11fe06fd039781cf4054a0c0f0019800b4105a001b00c78163c0ab607008062c004c0dd6000900278002c0c660ef3004b8329c06fe071b038e80004009201b900d0801ec00a20243037381c5406e6036d01fe81fd4120a00bb020a81edc153e070d01bd81d540df607210377804a40dfa04cb024e803141a7e05e70416817040b7a059303828156c02720f4100d9403160016049d00278132c0c660ef3037d81bbc018a05f102dd816bc07a60a81062b81b1403fa06cd0686403160016049d00278132c0c660d2f039081c6c04f2059f02d181c2c0e0601d500cd806741ca201e1029881bfc100a044d0421402ee0012004f0005818cc1de60097065380dfc07fa07f504828004c0dd6000103aa837bc0e1e071b038e81c7c0dee00c50024801ec016200ad038683ddc01d200a5005380a3c0eee028b014281c14098a05e702f58324c0a9e053502a08165c00de093301294025e009e000901fe81d54002606eb0005818cc1de606fb039081c740dde0053074e8034c022a01b9016d802ec01aa0097037e815340996049d069f831fc1d7a05e70753820b402e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc5f03b08273c08fa0bed073381b5c18a90231800981bac0e36071d07798025c0de2000900278002c0a9e0f4d0002818cc017600490058801440e2a06ef037381bec1136040b03e280e9c1a8606fd03fa808c4108a0263065f8252407ba06f302f381d3c0d9a0b3104b181bfa04c7071d038f81bdc1a6600a700738224c0de50231816d801441de6) (ReplayFast.packedGroup 1 0x134c153c1e9a00050319802ec00920051037381bec0dde071505f181e3c0f2a079103c98226c1a8606fd03fa81d64166206ff068481264106e))))
def a13 : List (Nat × Nat) := [(75,0xe104000a4026011), (93,0x10007c83841820b50580084032011), (98,0x9a83681820bf05d82d813809204500e0052013), (106,0x110048014009e0300178044018008), (110,0x7483501900c50468130026006), (148,0x8c83841820a1028004401c008), (156,0xd606703200fe06802c004c022008), (185,0x2000f907883841b60d806403041700b705a828413009003f81e00d00490148064026011), (199,0x4001fe0e106f83741820a002c8100032013), (215,0x1c0c2f80fc04001fc0fa07403601980c803c), (217,0xe0617c07e02000fe07d03a01b40cc05c), (219,0x17c08003e41d00d805c02d410007d03c01b00b803c), (227,0x37c1b40bf05d027012408a), (249,0xfd07083741b40c105f82bc12408a), (254,0x37c1b40c105f82f412408a), (273,0x17c07c83d41aa08003e817009a03c), (280,0x3841b00b504000e0026011), (283,0x37c1b40ba04e024811e08a), (286,0x37c1b40c105e824811e08a), (297,0x26a10007c83dc1be0da06082d81500a003f81000700300148090026008), (305,0x9b04001820bf05e02e016c0a90538100070013), (308,0x7c83c41c20d406082d41600a904c02000b005502080e005001900b0050026011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7038d81c740dd206f9002c8008c0086014d00d0806e4017a0097008a802c400f60cdb00058128c0c6606fb037381c540dde0d4102f681c3408c205bb02d781c0415020f05062b8085403fe06f300728043411360a6e805ec1c0c009e0009003580164022e000b03748128c0c660d2f039081c6c195600bd038083fc40a5a0e51071b402f6009e000b031983bcc10a2017f00bd83cba012f011700238013c0012006b0779835e403ce071b038e81ba40df2005900118004c09a6004300dc80534022a00b1026281c140992070302658336c00160633037b830cc0de60097005f817b4017a059f06248252a017f004f0004801ac0dd2000b023083a940e02070d02b382fcc159d0097861981bcc0dee004f026281c1409920703026581c740e3e05d7013f802f40149001380f38011c009e0009003583bcc022e0d79037481be400b200230005818cc1a5e094d0118817940be20295000983e040b7a05b500dc81c140e1a00bf06dd4004e009e000b03198011c022e0009003581ba40df20059001183bcc1af201e7069782534046205f102f280a540df606e7038a81bbc0dee009700098226c11f200b10679408c60e42071b038e8167c0b4605a7038581c0c03c601d300ce808760342004280f3c00240dd206f90027801640046006b008b8336c001604a3077981bec0dce07150377821ec150a0cd50782832941cce06b706b381bfc0e02021d00bd808fa022f000b000481ba40946004f037d81b9c0e2a06ef03758035e09a200d1843d829da008f06f9066d8002c001206e902518013c0c660d2f01f88101c0802040501e781bdc0de206eb00688324c0bc2054d04a6814ac0dfa000d0030801ec022a01b90423829bc021a00e1004f8011c0e190061837881bac001a06f7037c8336c0016000903748128c009e0d2f06f781c3c0e36071d00218262c03a607050381813ec173604df027281c340e1606ff007081d840f0a0241008680184022e02e105c880b540e5a0e028068c1bac0de206f7037c8336c0012004f0005818cc1de6071b038e81c7c00d6000d004b8132c09a604c9026281754008607030382801ec0162011500a6830cc0de600bd00528252c0516073b039b81d840e1a0ed906a781c2a017b000b000481ba40946004f0071803840e1a0ae7053d81c0403fe017f00c34025e0de206eb00278002400d6000d037b81be4001606e90251818cc1a5e052b0009801ec0162011500dc802340bde0ea50230839f2011b06f1037b81be419b6000900278002c0c660cab06fa829bc108e070d00868027c008f04fb06ec400e6039a01d703828089c0bdd001386978013c00160633000481ba40946052b0375801ac001a06f9066d81c6c0e3a004307c08262c03a605ef038281c0c09f60b9b038681c2c01c2076106d7400260016004f077981bec0e42071b038e81b9c0e2a06ef00048004c0dd6009703788153c0816008d037a808c4017a06f7048380014007200d1026981324008e070300d08035c0fc207d903ef81fe4122e070b03c7809d40f2a027900ce4035e002606eb001c81c541de6004f00048025c0de2040b037381bec0016054f0377802340dea0231005e81bdc120e0005038d81c7401a204d300238068400a204c903818226c018e06fd0065818cc0e420443048280db406e6051d0292810740de6074f059881bfc18d20837062f8066c0316012307f2800b201a30039000981bac0e2a0ef3002780024012e06f1020581b9c0df6000b02a781bbc011a06f50118802f40dee090700028226c018e06fd0068818cc1a5e071b038e8179c0bca0ebd02de816ec0b8205af001b81c340e0a0a8100e68011c00a2016300dc80b6c1b7601e700f581c0409260c57029881d74031600d705e880a24005a06ff038581d04054b04eb0168400e6009e0009004b81bc4081600130375802340dea0231005e81bdc018e06fd038a83bcc0dce06fb00058153c0dde090700688032c0c66071b038f80dfc0072092f04708349c088a07e103ec81f7c0e1603a7048b80f740f1e05e702f681e54099200370381809e41d260c5500d28318204f301e300f0840620463008d002780024012e06f102058002c0a9e00130375818cc1de606fb038d81c740dce071503778024404620279004d802dc00920003000281bf41252090705668098c1209027980058013c0c660013004b81bc40a9e0009020580234012206f5077981c6c0e3e0f990435800dc132605e50381832ec04ea0443038581474106a0af68118c002c009e063300098025c0de2054f00048102c011a0091037583bcc0e36071d01bf80054125e0445022f81f640dfa03a701c0804461f3600fb804d83e62012306f5037881bac1de606fb037381c540dde0759002980244000a0f608048c1bd40ebe06eb002981d640de20ef3037d81c6c0e3a06e7038a81bbc00920051004d80454191a0f0b008880e9c07460b2501d68226c0dfa070d07db800b2011b004f00048025c0de2040b00058153c002606eb031983bcc0df60721038d81c740dce071503778350c0fea0be303e283d340dfa078f01d3800140f26079103ca802ec04620c8103818074c008e01a1007d8329c108a0269065f80e2407ba03d100488023401a205e7046d8066c05c6051d02cb8047404f10269838a81c7c0dde06f7005e80e6201f70013037583bcc009e000b0319800240176009703788153c1e9a0005038d81c741a8606fd0118832040e0601d300238068400a206e7037d81bbc0e2a0be303c781e540f220793044d81f140fea040b03ac8032c01f60b3101e480b8c0dfe05a7041b8317c1d2606d7023e408c61de6004f0005818cc001200130375802ec012e06f102a783d340dce06fb037781c5417c6078f03ca81e440f260005044d8102c0f8a03a706a181bf40fea071b038e8012400a200b10118809a4194e0845028e8149404c6094901c480f440de608db03a78165c166202798540811f40dfd02698027808c40992070302698004c0dd6071b038e83bcc012e06f10004809a40015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87b001e833541e0a06ff038083f4402f600f703868053c02aa0a6f06134004e022e0047037c8002c001206e902518013c1de60721038d81c7400b2006b0011835e403ce00130269813240086070300d08025c0b3e05a7011881c2c0336097f009181bfc017f0837059a4025e008e004f0004801ac1de6011706bc8004c099604d30264813140e0a) (ReplayFast.packedGroup 1 0x12f011702a681bf4001a0c93037c80134008e0cdb0251818cc1de606fb037381c540dde))))
def a14 : List (Nat × Nat) := [(4,0x708200026011), (9,0x3a01c20c005a8280100013), (28,0x9b04001f20f407403600b204902080e0032013), (35,0x3841800b905a8280100013), (48,0x2300e106f83741800b605402801300800340124070013), (70,0xab050026c128070837c1800b6054028010007902480e0026008), (72,0x8003c41d00b805a026010004101c00a0026011), (75,0x7c83c41d20e106c030016a0a805002641220800148084026010), (94,0x5582a814807403841a80c805a828010007902c015c026008), (95,0x3c41b80d0066831012204c), (104,0xf906c03401840b505102801320920488228030010), (107,0xf907083401840b505102801320920488228030010), (125,0x8c83c41c20c105a01e4070013), (136,0x1e20e106082d013007902480e0026011), (139,0x1c20b50500200030013), (270,0xaa82600b003800c8058028008), (280,0x1f20f506e82d413004901c0064026008), (308,0x3e417e0bc05c02d816a0a404a00e4032013), (316,0xf1076038418808c03e81740aa013), (338,0x2f80fc070837419a08003e81d00d803c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff038581d241be204d300e9800e4129a070300f28250200bb00130005800240dd204a3002781bc40a9e0f748026c013c00160633000983bcc001206e901bd8329c008e004d00658068401190047800481ba40026037b00058011c009d004d801e8004c009e000906518002c0c660ef3037480dec194e03fd03fa823b401da0cdb06f781c3c0dce07150065801ec016201b9016d8036c09a604c9026281c0c0e0a00e1020e82e04082a041f037981c34017a0857002681c2c1926054f00378211c0e7e072d002e83812017b0705000481ba40026037b00058128c009e0633069781bec0e42071d037381c540dde098d029681edc03d604f507ea40136001206e9000980dec009e00db026281c14007a0ca302658134c099200cb00dc80534034200bd0005818cc1de60ca7025183db407fa07f50476803b4016200e105c081c34083e041503818026c00f6004d066d81c840e36071d037381c540462085702f681c2c07a6028d00f1836e4079601b100cf81cbc026e006e8070c1c740e3e06f7005682ffc014900db8065801ec007a00130027800241946004d037480dec0016063307798329c19b603fd03fa823b409460d2f037381c54129a08530295808c40f8600db06498153c11fe006f039780f24079607b905484036e1de6004f000980ff400160009037480dec0fea08ed0697818cc0946052b03e18214c037200b10653800f40be205e501138186c1fe206d902864032e009a0ef300278004c07fa000b000481ba406f607f50476800f409460633069781c740dce071507c0837c409a601cd00e9802ac129a0853029581c140e0606f7027c813fc09f60b83027181c040e1a028f0527827cc0de5004d87798013c002603fd0005800240dd2037b03fa823b40c660ca7001e8128c1a5e06fb037381c540dde0ccf0268821ec14da0859035081e3c10a60cd50442827ac0fb607b3035480c7c180a0da90358813c2007b000903748004c06f6000b02518013c1de606fb037381c540dde06eb001dc1344081a0a728009c1be4002606f5001d8032c0df2003b00098002c001206e902518013c0c660ef3037d81c6c0e3a06e7038a81bbc007a06f102a78226c009a0f0f01ba80dc406d600a1002480ecc008a0019061a81bf401fe046f03c681f1c0f32045101d18316c0666070301fa82084039206f70382834cc1a6a0abb01d68038c0b26070d057182424150100a1837c81bd40ebe009b008a8321c020d0019838d81c740031004d838a800240dd206ef037381bec007a06f1044d8013c0016054f000981be409460cdb059b82c1407ea0f6e801ec004c0df2000903748002c009e0753070880df4007a0047837e8153400d5003d801e800240dd20013037c81d4c1c22037d070680b7c023200b7004e8026c0dea072b001d81d7c001604a30027818cc1a5e06fb037381c540dde000d06f88134c039a01d304a6814ac0e0a07030113813ec173604df027281c340e1606ff061381e1411360a830649801ba007b000903748004c0df20753070880df41c1a01bd008c80924007606f503af8002c0946004f0319834bc0df606e7038a81bbc199e04d1043d800f40f1e052b07828309c182a070100aa81c320077000b000481ba40946004f077981bec0dce0715037781bac199e04d1043d80dd40f1e0a7305828254408220dcd037981bc4016e0e8c8009c1be4001206e900058013c1de606fb037381c540dde004d00098034c01b6003b037881bdc0a9e089b04834004e009e000b000481ba40df20097000980dac06e203750023818cc1de606fb037381c540dde00a1037e8350c115200e5008a823c4020e074703b081c2c0b3e083505bd82ee414560857038681fb401c20a27061481bda01cb004f005081bf40996000b02a683bcc1a86000903748004c06ea004d0023818cc0e36071d0024801141f060ca90381807240e0a0c51061840286001206e9000980dd4009a0047038d81c740032004f0005800240dd206f9004b8011c022a01a100468041a012f06fb037381c540dde075303a681bc40de6054f044d810041231008d80268013c00160633039081c6c0e8e0761038583424106a0b7b05858018609de06ff03818074c1b39001380268011c0df2000903748002c009e071b038e8336c00260c9302a7815340de206fd00118003406f206f9066d8013c0016001302a781bc4001206e900118324c008e004d02a681bf4001a0be702a0814d4094606fb038d81c740dce07150377821ec14da0a410582827ac0fb606f306d4830440e0601150025c074c0095004d800481ba40dd60375008b4011e0df2000903748002c009e0ef3037d81c6c0e3a06ef01be8336c008e01170009801341926054f02a6814d40a8206f1037e8003400c204d10269813140ba20043003d802c4022a01b900378211c14de073f039a81cb4021a008d060980284012e00e5037980e4407d603c3051d805b6111e009f83e7806ea012f01b900a681c140dfa004f0005818cc1bde070f037d81c840e3a06ef038682b9c0e02015500958187c10de062300a0806c4036a09fb02ac805b40eee05ff04de8268a011b004f0005818cc0dee0c3300708027c0de6070d06dd815a40a120ef48030c013c00160009037480df40026054f03788045c0a9a06fd00068324c0df2004d00238336c094606330697825340a56009701188018400f600b1008a8068403720847053780434011a017b02f5811840b8205bd0380814141b75017b80508304c0dce071502e98075c1fe2070100aa81c3401ca06f301c8830f407d607bd01e08215c1e410155839081c7409f60509063281c12011b06f9066d8013c0016054f03788324c14de010d0697818cc001206e90251814ac0a9a06fd029a83bcc0dee0c330046803840de605eb0386803de0b560dde8030c025c1a5e0009037480df4009e000b03198128c0a56094d00098153c0de2011702a681bf4001a0c93037c80134008e071b038e8010c1f0200ab00304025e009e000b000481ba406fa001302a78025c0de1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6e7038a81bbc10f60a4104b8400e600ba004d037a800f40026004f00048328c0dd2037b00058336c1c1a009d001c802f61926008d82a7823fa0073005d00268383405be00b7004e8026c0dea075f000481ba40026037b066d81cac007a004f06518011c001604a30319834bc1de606fb037381c540dde0f6d047f83b64194a084b04898315c10f6) (ReplayFast.packedGroup 1 0x62c1b9c0e2a071f02698073403a6094d0429814ac0e0a0703027e82e6c09c608cb038581fbc0ec6044302238025407e600c48065c1ba40df6))))
def a15 : List (Nat × Nat) := [(9,0x708300100013), (12,0x46013004901c0080032013), (28,0xe10400104070013), (29,0x1f20e106803081820b005102801320920488228030010), (30,0x708200030013), (35,0x708200090013), (37,0x11802a812407002000c8058028008), (38,0x1c20b504000e0052013), (46,0x708200050013), (48,0x5501fa0e106e83501980520248064028013), (70,0x2500f907883a40d003501800a4032008), (75,0x3e41e20b50488104062013), (79,0xee07582dc1600af05301fc08203f), (80,0x4641800b404000e0040013), (94,0x2500f907883a406a0300148064026008), (98,0x10007c83c41c20d006082d01600a004881800b204902000e006a0290120064028013), (101,0xf907883401820a004c8100026010), (112,0x13606082fc16c05701f00e0052013), (123,0xff07c83dc1e20e907302d81600af02080fc05c013), (170,0xab03fc1c20df02c013c092013), (182,0xf207883ac1c80c205b82c015e0a605101fc08203f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71f0294814b4097e0501038281c0404fe017b00aa406a601c60709000480c4c0e1600cf018681c3414d206f303a8818ec1de607f902238349c07de06f70216837bc0e1e071b038f802b400b600b700d481bd410d6072b05fe8072e041e020906f9406a6019e0009031d83bcc01c60709018981c2c0ff20447069380fbc061a070d0056802d4016600b1053481bcc0dee005b03a8810b4040603f901fd8211c00e606eb07c081cd40002000f037e8021c0dd2049f06b34038e019e070900098038c0de2003d01bd80ddc1fea06e88071c033c00120709018c80414062a070b018781c340e0e001307cc8026401c607f9041a818ec1de606fb0377827e403520545037e82824026e06068071c1c1c106a0009031d83bcc1226084b049b8128c092606ff0379835240dd100cf8384800240e3606e7038a81c7c0df20319018a80c3c06360707038581c34002606f503af8041c0de201a9037e804dc01c60f0f00e580cdc09320493028c81ba40dfe070103ac8033c06d2036f0434824041b4a086b008c80264021e084d069b81bcc03a3056903104072e1e1e0009018c80c540e1601a9037e804dc0e0e0835018d80c3c0e1a0ef304fc8004c0dea0d2f037d81c6c0dce0715038f81bbc1e86058f02a28282c13f609d70480816640ffe07f306d281c0c1242086b00e8814c4013603670621406a60e0e049d02a883d0a01c706f9066d800240e120319038380c540e160835018d80c3c0e1a0ef3008381bc413f20013037a834bc0df6071b037381c540e3e06ef00718128c09320493037f81c04019e013704ad81c140396012b00d48324c0b0605450504824040c0e0da503ff81fcc10d60921015d807660c4e01b5814080ac2035307050083800240df20319038380c540e160835018781c341de60721038e81c7c126e0d69037981bdc01be027f00d8805ee037e00a4809bc004c0012031503858138409de070300e8833aa01c70009037c80c640e0e03150385820d40636030f038683bcc020e06f104fc81bec0dde0f4302c78038c0a8a05590505804dc09720a4c809bc038c03b20009018c81c1c061e070d077980c540e160a1703808004c06360d2f0381833ac196604ef00de805540a590107837c8004c0dea0009018c81c1c062a070b041a80c3c0e1a031b077981bec0e3606e7038a81c7c0dde0f8b005b800f41e1e0b65069b8041c0dfa049d058e834f41e86055903798150c13ca0e8d05058170c0c460511008bc181c021b07ff060b4041e007a0f0f000480c6c06320707000983e2c0132009d037a81cac0ea603150385820d4061e070d0779810fc04020375037483edc000e0aa9003b82cc400fa06ff0379803fe09320a5a801ec004c00120319038380c540e160835018d83bcc0df606ef001e81bf4093a0b1d07a182b040a8600e3026381334099e046d07fa833ac0dd20a410076c13bc13ad00e3800980024061e070d018a81c2c06360d2f0294814ac09c204ef027d8391c0e05003d800480c6c06320707000983e2c034a0151004c802740ea606f5018781c34062a070b0697810fc04020d1b001e8128c093a04990249812940dd206ff03808001c18c607170428800b40e0a005304ad83bfc09de0703013583a4a007b043f000480c6c0632070707c580694061e070d018a81c2c1de606fb039081c6c0dce07150377800f401c60ccf053683354110a0a4103c781ecc0dfe031f04e9827440e060da500e880474033500e3801e8002406360319038383e2c016e0ef3018781c34062a070b050a81bcc1d1a0a17038083d0c0402043f00a8834bc1c7e0007063181544074206830428838e2007b0009018d80c640e0e0f8b005b83bcc061e070d018a81c2c142a06f307468285c0e020f430100810fc02a20099069781ba41c7e000706318006c0aa203a105548214400a60e388009c002406320707018a81c2c106a030f038680c6c1de606fb037781ff4002606f104fc800f401c605210072c1814196a06068071c002406320707018a81c2c106a031b058581c0c061e070d002e81bf4002606f1001e812640dfe011d025181ba41de609f903e2807440ffa06fb039081c6c0dce071503778336c019e0d7501ff823141926054506ac80ea414120da503038066c0a3601a907fd8034e00060f1e8067c1ba40dd60f9b00018014c018b00510598400f60e0e070b041a83bcc13f207fd037d81bbc1e86058f05118356200270009018c81c1c062a070b041a80c6c16160703018781c3400ba06fd00e881ff41de606fb037381c540dde07530100800f41e1e00130251823ec1582058f05ab8287a0027005d037e81c1c0e160835058581c0c0dd20fb700038004c093206ff0023c2e741e3d003d800480c640e0e03150385820d406360b0b038180c3c0e1a005d037e807440ffa0ef3037d81c840e3606ef001e8128c008e058f07c08288c034206050656838d200bb07070385820d41de606fb037781274163a0f430027c2b04009b0543050f4011e0e1607fd0383820d41de606fb037381c540dde04a3043d83d0c1582058f050f8288c10220b570302828e40c2a061702fc81e3c13fe0856801ec080400120319038380c540e160835018d82c2c0e0601d103a981ff4061e070d069781c840e3606e9071f8001c0026049d024c81bfc023a0f1f00d48067c033604ef06224004e0e160707041a82c2c0e060013037483bcc0df606ef050a8285c1582058f037981c04143e0a23000d8150c195a06ff001cc1c5c1c760f1e8009c1ba40e0e083507798212c1e860937037f81274092606f3038b83c7c0e02000b800d838ea00130ef300278002c0c66000903748004c06f6003d002e800e401a600cf065381bd20073003d00098013c0012005d06518011c0dd2037b00058128c0c660ef3038d81c740e3e004d037a81cac007200cb00628010c00f6009b0643833ec012a040b03b1829bc1db2070b006dc324c122500c5801c80174009a06f503958011c007a000903748004c06f6000b02518013c0c660d2f077981c6c0189) (ReplayFast.packedGroup 2 0x7510101805ec1f36018d0374812540936020f838081bfc0413021705d04079e0dea06f7038d81c740e3e024901258079a03d706f5037b81c6c0e3a071f004d802c403cf086b014b8029202f70709006783bcc01c60009018981c2c1a4e01a90378810240dd601d7018681c340c7607f90223810ac0e2a06e7020c8215c07de06f70216834bc0e3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6190021801140c0e001504f581ba2047f000903848033c0c760ef3007181c1c0626070b03fc8111c1a4e03ef018681c34085a01a9037880fe403ce01eb0204829a40de6) (ReplayFast.packedGroup 0 0xac34bc0e36071d0294814b4099e))))
def a16 : List (Nat × Nat) := [(4,0x384100013), (5,0x149048014009e0300178044018008), (9,0x1c20b503c8104070013), (10,0x11808003fc1fa0e106e03401920bf05e028013008803e00e0032013), (28,0x6402400d005802a814009a049018004401c008), (30,0x38414007902080e0052013), (35,0x32012006802c015409a0490180080022008), (38,0x3fc1fa0f107783a41cc0c906102d414407c), (39,0x4001fe0fd07883bc1d80e906803241840b505802880f8070), (46,0x8003fc1c20c905a81f00e0013), (98,0x8c824009a0490180080022008), (103,0xf80708300070013), (105,0x14806401a00b00550268124032011), (109,0x7e83c41a00c105801c00d2013), (113,0xf80708104070013), (114,0x4001fe0fd07603981b80c205e02d414407c), (118,0x8003f41de0ec07303901c20c205e02880f805d), (127,0x7f83c41d80e106682c015e070), (131,0x1c20c003c80e0052013), (134,0x3fc1fa0e106f82f412408a), (139,0x4001fe0fd07d03b01c20df06e024811407c), (155,0x3841ba0790248104070013), (189,0x7c03841a00a00388124070013), (212,0x3e01c20a003880e0052013), (218,0x17807c03dc0f207403401600ae038), (229,0x1c0c0f207503881bc06a02f), (232,0x8003fc1f40f106f02f815e07e), (236,0x2f010007f83e81f00ee06f01f80f207403401600ae038), (243,0xb882d816808103c80f8070013), (245,0x8c82d816808103c80f8070013), (260,0x17007801c40d0050027813406002f), (263,0x2e00f006703300e206802800c005e013), (287,0x3e01e00e10500124070013)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f5077981c6c0e3e0b650017834dc12a500e3801281bf40e0e075b000480c5c0e16031103868001409a20319000781bd40e560e0d01248027402ce0715037781b9c0df60875069782f840dfe071703af81104136e073300398127c0c6e0e0f0380805f4034a0099005b837bc0e1e0721037281bb40e520727038d81c7c09b604e10277836040e06015b00ae8049402ae00e30649807c41da60aad037b83a340ed6025f04e382724033a100100ee80a1c1d8500e3838b81c1c02fa0167004c8092400120311038680c5c0e16075b0002837bc0e1e06fb0377808ec042e0219010682b24199606f303b58038c0a8e053b05008282401f70b5905bb4038e000a04d1000480c5c0e160311018c818dc1a5e0ed30762401ce1a5e00090002818dc0dfa0e0f038081c1c17c206ff00be811041de606fb037782e6c0a52052b0381813bc09f6015b03828049c08de0af102398154c0a76023b0441801cc042e021903d483544077206f28012c00140e0e0009018c80c5c0622070d000783834037a01a500b380544013a0249037a813440e16075b031b834bc1de606e7038a807fc1a3600250374833541e0a0dd1037f81c04030a023b06b38127c019e0931029781c140a0e0ae1038181674175e0aff043480cac0ffe0b228067c37bc0e1e04e1027781c0c1d26005d812f809dc15910025800480c64062e031103868003c09a2070b031b834bc18c60411000e824c41642052f038281c040a12015506dd807140b6e0b7103814007609ce0ecb01444003e09a2070b0004818dc0df606ef03fe8167c080a0ea702f58204c0b6605ab038282d641b420de08002c00241de606fb037381c540dde07090067818ec01c6000f01bf80dec06ee036d037481bac039e00250378801740dfa001900888000c003a0051004d802c40fea084501fc81c34000a0359018383ddc0de6070b020a81d3c106a085700168315c1582058f02a28275a00bb002503788073c019e000f01bd81ba406ee0709077981bec0dce071503778154412220f9d07a6803ea003b002503788073c019e000f01bb81bac06f606e901b980dfc01c60009031d81c240df6071d037381c540e3e06ef000c804441f6e000300eb801440162014d042281f1407f20aa90210810b408320427059281bdc014a0921037980a7404fe074f000d8007402820705059881c0408ce06ff0019c159c1569002580e78033c001e0377037580dec0dd2037301b680dfc0012063b038481bec0e36071d037381c540dde075500008012400a2009b00a680adc1f16000503fa800b4004a070d014980c1c0e16083507a182c2c1926070300ea80ac404da092b0656827a40dfe0f1f037e400b60dd2049d024c83cd40df9002580678003c06fe0377037581c6c0e3a037b0374800040092009b0002800240c7601cf038483e2c037200b1003d801440eaa037301b68038c1de606fb037381c540dde0f5b06498076c00de073d0016800cc1f6e0025037e81c0400ba053707f8829940ace03070540824240c4e062102e1802b203b707f5077980e84108a0a9f00564073e019e000f01bb81bac06f606e901b980db406fe0009031d81c240df6071b038e81b9c0e2a06ef03838080c0626030d03ae81c2c0e1a07f90434824340dfe071700c481e0c002a0003037e800140492009b011d80114039e01d500ed81c140e0605190248827540e02082f041c8086402f7093b031340016019e00e3000780db40e120009018980c340e1a0373038a81c2c0dce086901bb81bac06f606e901bf81d740ff2063b048681bfc0e2e0189000a80004000a017b037a81c6c0e3e086b0659809bc10aa070280edc0024061a070d018981c2c1a5e01db00e7807540e0a0703027d806a609c2053080bdc1bc40e1607f90004818ec1de606fb037381c540dde0845047b82d5c1e9a0419040a8215c0c0e10270010c166c16b10015837581ba40e36071d072c4003e01c600090067818ec0e12001500bd81bf4093a000f0378840340aa20f9907ca83dd401360f9c8007c005402f606fd024e8038c001200cf031d81c241de6071b038e806a400420f99004d802dc0402070d010781bac1eaa004300008003c0dd20a030520808fe0aa209ca8107c033c002a0709001083e64016e02010386805ec0dfa049d0071800240c760d2f077981b9c0e2a0e530266802b41e22085302238141c03d707f700f3c1fbc0f6d002180d48005402f606fd024e8038c001200cf031d81c241de606fb038d81c740dce0715037781fd419ea0f93022381bac016202bd001081c34052603070385820d41e860b0b05608163c1926054303818275c03aa04ed002180ac40002000f0136833a4125607bf04f440086019e0009031d83bcc01c607f502238110c07de06f7038483e4c016a00b30058833d40dd600150806805ec0dfa06fb038d81c740dce0715037783d5412da042d002181bcc0002000f03a58016c0dd20cab06748283c00e60701039a800840111017b800a8033c0e1201e70107804440dd204a3000a81c24019e01e70107804441de6071507cc802dc0402070d00f581bc40dde06e7037d81ba411360cd5037f806f4034a00e30004818ec1a5e017b07ba827ac1482055102c78111c0c3a0fd702954083e019e001503848079c1f3200b7010081c3403d606f10071800240c760ef3037d81c740dce0715038f81bbc118a0e53020481bdc0886044503ec810b41e1a03a88100c005401c600cf0384800241de6030703858349c163e03ef07bb407ae0e12020100678005403ce0f99004e81bd401360f81068d802dc01c60009031d83bcc1ca606f7005682c04088e040903ef82a9c1a4501e7800a8038c001200cf031d81c241de607f50806833d408860447037880fbc1f0200b107c74005601c600090067818ec0e120ef3037d81b9c0e2a06ef03838080c0626030d038581c340ff20d2705348111c07de06f30216810ac08320751042b806a40de2040901fc807ac03ce023f037e82444002a0491024b81284041d00158375800540e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d1001281bf41c1e0701018b81c2c17c206ff00be81c540dde06e7037d821d40882031900078383402ce00b7004e809240dea072b03af81d6c1de6071d038f81c5c136e073300398127c01c6052f009282dbc0ece05b1029d83b4c0dee0e8d0379815cc005e00f5005380e4c15ba09ed03d4814ca024b06e7038a80432005f06f3037c838340132) (ReplayFast.packedGroup 1 0x17c1c540dde0025037e821d4005e06e90605833e2005f0d2f0004800140c6e06f9038380c440e1a))))
def a17 : List (Nat × Nat) := [(2,0x7c0384070013), (7,0xff07c838416a09903e01e00e2013), (10,0x980480140070030010004c018008), (14,0xa603f41c20dd0388124026011), (16,0x3f41ea0ed073030816a0a2), (18,0xf0070828013204902080e0052013), (22,0x11007883841a20900180080026008), (23,0x7e83e41e00e106c03081800b0050026411406002080e0052013), (25,0x7f83c41bc0cf066831811c04e), (46,0x1c0c0ea071037815409e035), (103,0x2a80fd07083740e206f027812406a013), (125,0x1fe0fd07d03c81d60e6065030815e0a2), (146,0x1fe0fd070837c17a013), (189,0x4001fe0fa07703a81c80de06b830814407e), (212,0x8003f41c20de06c03541a0060), (237,0x9b04001fe0f1074830416a0a902000e0052013), (243,0x3681820bd04f027012408a), (245,0x1b40c105e827812408a), (287,0x10007c03c41d20c906082f01680b00500260080038)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x721038d81c7c10d60151001b81c0c120205ef02fb817cc0bea05b3025682814037b044f025b4066e00a60f0f0035405fe0df20009038380c5c0e1604e1038180014005e06f1008f81bf40aa60319018881c3409960ef1037b83bcc1a8606f5038a81bbc0dce06fb04888038c0dd6075b031b81c6c0e3a0151004d802dc0232004504ca807241a6e0705011382b8c02b3060102f7405460dee06f5037581bc41de6071b038e81c7c1e16086b062d800dc1a6605ef02d9816dc0e0a00a300e4802c40089011f807181bac005e06f1037c800240e0e0311038680c5c0e16075b0002818dc0e3606e7038a81c7c023e0f0f000c80144013601a100308070c0dea0c8d0435800dc120208fb0374804c6031609468030c1c840e3604e7027080182023f00e30375800bc0de206f9000481c1c0622070d018b81c2c06320005031b834bc1de60def038781bec0e42071b037381c540dde01a7049881c14039a01c3037a806f4099604c903818047c0dd2089b0782833540e0206ff00bf81e0c023a013100a88059c034a045900cd8089403de01f5001b8097c155a090103b48055c0bf609bf00a2c1ce402bd0131838a800bc0de206ef037381bec0dd2089b0004800140c6e06f903838070c0dea0311038680c5c0e160ef3038d81c7c1e16086b001b8240415fe05f302fa817e4157e0b37062d8175407ea07a7037b81e3c1a6607b1055d80cbc0a260ab7069b81efc075e043a808fc001400120319018b80c440e1a06eb00d3818dc1a5e0931038280734038601bd026481c0c099606f5038581d6c1de60def038781bec0e42071b037381c540e3e06ef00fd838fc00a6000300288026c029a016306e78323410d60015001a800dc04be0277044d8009c12020b7902fb81bfc0962011f078f8051402be01ef0095804c4155a070100ac812540a02048a80dec1bd400120005031b834bc0e36071f029782c8403ba070102d8814f402aa05ef00de800dc10d501c3818881c34062e070b018c8167c08020d8302d8814f40bd901a7800480c5c0e1603190002818dc1de606fb039081c6c0dce071503778139c09c204ef037f81c0c0f060185008e8074c200e019f03748069c034a01ab00e18226c02b60f05038c832340e02032f02cf8100408c2051b02f54038e005e06f1037c800240e0e0311038680c5c0e1603190002818dc1de606fb037381c540dde04d1000781044118a00cf01ba80da406de06e9043482ebc0e06020102908139c01c606ff037e8154c0746046f03e481f1c10c90201837c800240e0e0317038581c540622070d00178033c06de06e701b4821a41e1e000503788134408220141018c8003c0dea075f037781bec118a075b031b83bcc0e36071f05b7824040fb20125001b80e8c10d605c9008c8188c1a6e010e8067c0024000a0707018881c340de204d10208805040e2a06ef037381bec118a0319018b8003c0eb60637069783bcc03ba00cf037e8383c16ba0553006381c040de6092901d181bdc042e072f006f834cc17f901dd8385800240c6e0d2f037d81bbc0a5e01d7809282dba028305b1029e82f7a019f000503838002406320317018881c34001e06f5038a81bbc0de206e7037d82314082204d1038581d6c09ce04e1027781bfc0e06078300c28047401c606e9078282cdc0e020c9300a080924034a00cf011d405060e0e06ff03c181bd41bde070f038d81c7c191a086b00ad8097c04ee0251009fc2b24047500e3800480c5c0e1604e7037f813840e06011d03c181bd406320005031b81c6c0e3e02890803805a402ce01c5043581c14006e022702f5400be0df20009038380c440e1a03170385800140df6071b037381c540e3e06ef0017804fc1e1e016f037e8132c03ae06f5070683fd416ca00b70374834dc11f6036b019b822a401c6014080ebc001402de06fd0265804fc0df20009018881c34062e070b018c81d6c0c6e06fb037381c540dde07fd02cf839ec1bfe0d45047d81bdc148e0b570304820bc0a220a0503118189c16a60ae5069b81bcc19260c33002d8086c1bce01d5805a805f60e6a008680b7c1be4027e0f0f0375800240622070d018b81c2c000a0637037381c540032009b0706834240ffa059f073d81bfc11f601cf0304404fe0dd606f9000480c440e1a0317038581d6c000a0637069783bcc0df606e7038a81bbc027e06fd02658110417c20e0f037f81c041cee017d04548127c18160529029581c0c19f204ef027d814241d3a0053000081c5c0e0a005100b1800d402ba01c900b783082027f06eb037c800240622070d018b81c2c000a0d2f009f807541c1a009b06f88134c03a601cd07a8407560dd206eb0006807fc00120311038680c5c0e160005031b834bc0df60721037381c540dde0d0902cf81bfc030a01cf06c1824c41202080b0382817dc095a01cd06f880534023e08cf0265822a41835011f808e8047a039f06eb039081c6c09c204ef00cec1c0c03a60e78809fc1bac001a01ff037c800240622070d018b81c2c0eb60005031b834bc1de606fb039081b9c0e2a06ef07fa807ec1c7e0053068481ff40b3e0e67073d80144029a0163037f80a240e2e0d83049882dec12020035040581c140fc605f7001380734095a0c9d078f804fc023f0703008f801ce099204b68017c1be400120707018881c34062e070b018c800140c6e06fb038d81b9c0e2a071f037781344001e06f50706802dc005e0f0f01ba80da406de0b650434834dc00e606fd043a8038c12020141028c818840c460ec702da83abc0de50141837e81c340e160009031b834bc0df606ef02988049416de05b1029d8189401eb081902384038e0e1a070b0004800140c6e06fb037381c540dde0511042b818840c4607f3040b816d40b560eaf05ac81bcc1d8e092a8039c00240622070d069b81ba41c1a0167004c802740dea072b018b81c2c0eb60005031b807fc1d9a000700c58007400ee0aa904808019c00fa06f3076383b22005f0005026881be400120707018b81c2c1a5e0ef3037d81b9c005d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x317018881c2c0e1a002f03788038c0dd6011f037e8132c1a86091102a983bc40dea06f700cd805fc02a2009b005b80464008a099505b0834dc0de6091900fa816741d8e05cd038182adc03920f5280fac1bc40e160ef3037d81bbc120205ef02fa816dc140a0cf300f7c1f240749015187798350c0dea06f102a981c540dde06e7037d824440e16) (ReplayFast.packedGroup 1 0xec047402ce001d00ad81ba40e320a6c8017c1be400120005031b83bcc0df6071b038e81b9c0e2a06ef038381d6c0632))))
def a18 : List (Nat × Nat) := [(14,0x4d41fa0f107083741980c2051026412408a03881b00b80550280134092013), (23,0xf00708300070013), (48,0x5501fa0e106e8124032013), (57,0x7c83d01c20dc06a8348188054), (103,0x78038414009902080e0050013), (122,0x7783a01ce0d80680324110048), (152,0x11004801c4092030010006402200c), (159,0x1c0c2e00f003901c40d8068032014009e030), (160,0xff07c839c1b00b805482040e2041), (162,0xa603300d8050026812808802b), (172,0x10007e83ec1f20f607403741b0078), (183,0x70830013007102480e0052013), (190,0x9702b80dc03e01800bc04c025), (205,0x7c83a01c20480208084032013), (206,0x35013005c02901340920380148064028013), (211,0x1c20dd05482800e204902080e0032013), (222,0x7a03941b80d806a8348192054), (225,0x10007c837016a0a904081c4082013), (231,0xfd070837413004d02480e0052013), (234,0x9b82b80dc03e01800bc04c025), (235,0x8003fc1fa0f907303841be0dc06102880f8013), (238,0xff07c83981c20dc06c02800f8013), (247,0x3a01ca0b00548298110028)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb038d81c740dce071503778212c0dfe078500f28017c0de20113077880fd4120e04d302648226c00220043038181ba402c7016304ba4044e0de206f9000480c2c0e1a03170017800140c6e0ef3037d81b9c0e2a06ef037b8044c0dd204a3044d828840b1a07dd03f18316c06660d33008ac1e9c157501138779800bc00120005031b81be4062e084b037f80c2c0e1a00a9037581d6403f60003002983edc0e2e0115000a82d8409460a7b03794017e0df20009018581c34015206eb0017800140c6e0d2f0006838341fea007d064f8026c0dd204c90787837c40946052b00e683d4a006b06f9000480c2c0e1a0317005481bac005e0005077981bec0dce06ef00898324c0a9e0541037880034004e06e90251800d409a604c9028e817841be20703003d802c403c60847003e81bfc106e0bc903da813a409b208a5059380cc40ab20567037981c0411d60e8d002d8017c18760a4a801ac044c004e06e9005481bac000a002f02a781bc4001a06f9000480c5c0616070d029a8150402e20c93018a818dc0df606ef001a81f5c106e082d02c081bfc140a01e502f580fc40dee007d079c81bc40dce0715037983ec41f8e017e803ec1bac0e42071b00ce400d6005e04a3037c81bc40ea60009018581c34062e03150002818dc1de606fb03778163c164e056b02ac81bcc140a05eb01f881bdc1d1a0de7002d8037c03a90027805481bac000a002f02a781bc4001a06f903a98324c0012030b038681d84062e06370779807ec00a60fb70028801ec022a006f04238043c0e7a0d37000a800d409460027003e81bcc14b601d782b482cea022706f9000480c2c0e1a0317018a802a40dd6002f0002818dc1de606fb039081c6c0e3a06ef042581bfc03ca01130378810041906020b06bc81c0c09a6011d808e8301c00850113837c800240616070d018b80c54015206eb0017800140c6e0ef3037d81bbc001a023106a08041c0dd204a30510829ec1066082d037982814186605ef0058812a2020f00a90375800340df207530779800bc00120005031b80c5c109606ff018581c3400a60fb7038b83aac002a06f3025183dc20153002f037c80024000a0637069783bcc0df606e7038a81bbc09a200a9008381bf40a9a049d043a808040a6204710385820d41452059301888206403ae070c8083c34bc000a002f0054807140dd206f9008981c2c106a0bab010681be4000a002f00fa802a40226070b041a82eac1c1a0099005b834bc038a06e900038041c0ea604d10004818dc1de606fb03778083c1452084b02c88124c094a06ff038081c5c0062001b03798247c0aba056503868225c0bde0ba507524083e03ea0e0d004e81bd40e56070b000381d4c1de606fb037780c44045e0ecd0386801dc1a36041100a08019c16de015b83ec8317202270d2f0002800bc015201c5037481be402b601130106c324c0a9e0c6280e2c134406ea094c8089c0014005e015b02a0814d4192606f9000480c2c0e1a0201018b802a403ea0637077981bec0dce071503778001c1f6e01c5078780dd406d2036f00898165c0b920b5b0540827ec0c4e0203828c8163a02270005020281be40012030b038680c5c005e01f5008381d4c09a20637077981bec0dde05eb06ee816ac02260a8104fd800b40b1d01c582028134400120637069781bec0dce07150377838bc1262052f038081c140a12012b074280734038a0b1303814056e0df20009018581c34062e00050017807d4020e07530268818dc1de606fb03778212c1daa06ff03c28049c0dea0e0d039580274016e009900b383a340de60f71049b8128c092604a503eb820cc105a06e9038082814000e071704ba817bc0bce0031038181044003e0595003a827b407260a808093c3bcc0df606ef02028082a01530005037c800bc03ea01070268800241de606fb037381c540dde00a9037e81534093a087507b3811bc0402070b02738138409de0a29037f81c0c0622022b011981c5c024e070d00ad8003c02ce0e0c8100c00bc093a000502a681be403ea01070268800240c6e0ef3037d81bbc062e030b062b816340e1a08330416815a41daa0a0503798179c186600b706e6407d61de606fb037381c540dde06f102a781044118a03a300cfc2464125207c7078581bcc0f1e0137805b8355a015306f9009b8001409a2002f0004818dc0e42071b03a9800740152070b02738138409de06ff03818047402ca06f5070680274016e01a507498067c006e01c503828089c0bde0c9302a78262403e9016583858139c0dfe04e103818047409da04ef041a8001409a20009031b83bcc0df606e7037781ff40b3e040505dc817ac1d4e084106498153c0a9a0a3b0412820ac0b1e04a30249812940a4206e903808001c00f20d190037828fc0e5e014f846c81f9200f30717003c8053c02ca01bf84bb824d2015306f9009b800bc000a00a9037a83834013a00b700b3806fc1926054f0631807d60dd20375001781ba409460c93068d81be4000a06fb037381c540dde0d1901fb83a34184901bf800480c2c0e1a001d031b83bcc0df606e7038a81bbc10960ed5037f83a340f0a01e5037983dc40ad2093702518143c1066082d03748281412e60b53030f81c0c035707eb00bfc10dc119500a9837c800240616070d0002800bc026e001d0268818dc1de606fb0377810140416053502a0805c40bd600a902d581c04150209fb042f405c600120637077981bec0dde059702d18169c150209fb03818163c03c604a3024c83a4c0dd206ff00a8c06ac023f078504ba402a6000a002f020281bbc0df20009018581c340df60637009b800741de604d10105815040a6a054f0649817ac0b6605b502db816ac0dee0a8104fd8163c09460499025281ba40dfe078500f2802a401be0de30379402a60dd206ff038b8001c0dee0753077981c740e3e00a50054802bc02d201bf05f78057402e20dba8071c3aec0bc9001d800481bec0dce0715037780c5c0622022b011981c2c0e1a04e70270813bc001e06ff0381800741c19) (ReplayFast.packedGroup 2 0x6ff00548017c0992010783818078400f9005f837c800240616070d018b80c54005e0005031b83bcc0df606ef010583ae4079e010702f781ba40b5605b1025182a0414410035805481bac005e06f90002800d40dea005f06498153c0de207530006805c6191e0e0c802fc00d40dea06f9000480c2c0e1a0317018a802a40dd6002f0002818dc1de6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa90375800bc000a0637077981bec0e42071b038e81bbc109606ff002f81bc408020c830105835e40e0604d300f08047200bf0ef3001780024000a0637037c80c5c1096) (ReplayFast.packedGroup 0 0x17e062a))))
def a19 : List (Nat × Nat) := [(14,0x3e41e20e106e82640f00710248104052013), (19,0x74838418007d02480e0026011), (26,0x3841ba0c003e8124070013), (47,0x7f83a01c20c005a82040fa0700248104070013), (60,0x2520cc06402400d005c028013c09a04902200c0022008), (62,0x6a02600b804d02480e0052013), (84,0xe10600264070013), (113,0x8003fc1f20f107783a01b00c205c02d4144078), (131,0x6a02600fa04d02480e0052013), (137,0x1d00e106002d80fa04901c00d4050013), (138,0x1de0b6053828811e026), (143,0x53019807d02a8134092011), (147,0x4001fe0f907883a01b00b504c81e00e0013), (155,0x9a82a414e08702080e005e013), (167,0x1d80cc05e02c01540a404e0240114084), (168,0x55419807d02a8134092011), (173,0x7c83a017a0b00548298132088), (177,0x8c83300fa06c02a8134092011), (178,0xf1070837416a09903e01e00e004901c00c0052013), (184,0x1680a8034010406a0300148064026008), (191,0xff07083741aa0bf05d02bc12408a), (207,0xe806102e01520a5051024811408802080e0050013), (213,0xff07d83841ba0d505f82bc12408a), (223,0x14c0a404401980c804801a00b805002781340920440180044018008), (226,0x3e41e20e106e0264122060), (235,0x3fc1e20ed05f02bc11c02e), (250,0x3e41e209902080e0050013), (257,0x10007883b81d80e106f82c0142070)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9038d81c7c02de0c93001281bac01520081038581fe4000606f500068090c013601a10643821ac1b9e0061001b82bdc1072083b037f806140476022103868409c029a053d0378400360e0e002500b7802a401020003037a8009c0e1607f903758324c000a000906978006406fe0cbd037881d5c001a014306f8823fc0e1a01d30122802740442070306e7808ec031a0b9a8001c1bac004e00090002818dc1de60ca7068480dfc06f606ff000c81ba400a2000303ae82cc20103070700b780094015206eb06498009c00120005031b837bc0e1e0721038d81c740e3e0313018481c34010206f5005381bc408160549029e80674013600b100dc821ac006e0273013a809740e0604c902f5816ac0b6605b502db824cc0e0a06f7005182684039a077900d840676000a002703788102c0dd60009031b83bcc0e36071d037381c540dde001901bf832f4088a0acb03ec81f7c0fee07ef02108109c124206f703798062c00860003000881ba4066a03a9056182b7a03170009031b834bc0dce071502698074c187e052e8053c1bd40ec60009018481c340dd600270002818dc1a5e0ef3038d81b9c0e2a071f03ab800340e560c9f004a80dfc0136009d06f8823fc039a01d30205832f40e0a0703056581fbc119609308040c00240e0e0309038681e0402de0025005481bac192600270002818dc1de6071d038f80ff40fea0ca704828235406fe037b0210810b40de60019037481bdc0ea202430028802c40006018b005382aa40102023a8054c1bac192600270004800140c6e0ef3037d81b9c0e2a071f03778040c020a03170188800640e16070d003d8026c034207f9003082dbc0a7a06f10706800341db203fd06848167c11fe072f037f8240407960e77047d83d1c1171002583838009c00120005031b834bc1de606e7038a80ddc09a2040d0054800940886070b047381fdc0fde0309037a81c341596092103db814bc09ae04dd0381809d4197601a50749405be0e0e002700028017c0e1600a903758044c0246016f03788102c1a4a037f01bd800640dd2009b000181d740339016f83838017c0e1600a9009181bd4022606eb0013800140eae01ff0006805bc11fe040b069280dfc06f6001903748026c033b018b00cdc32340029016f800481c1c00be070b00548044c024606f503ab807fc029a070d011081bac004e0005031b834bc048a007b004e8068c00320df106e78018406fe04d3011d80556031a052880a6c1bac004e07f9000283bcc0286040b069282acc120a037f037981084085a0019005882fea028706eb00068009c00120005031b823fc00f6001901bf827341ef50123808981bac00be00270004800140c6e0ef3038d81c7407fa0ca70684835e406fe037b037f801240dd20119802882f42022706eb00138017c0e1607f90004800140c6e06fb038d81c7c0dde0105018c80c440032070d004d8068400c20b6f02d88043c0dea0e0d043581bc4006e040b02f64043e07fa00df82cf817b201530027000283bcc06ee0b0d0012c0094019d005f801380024000a0637038d81c740e3e0313018b80c240e1a002f03758017c0dea00a903788037c09a604c90381809d410d6009b00d2800640086097f01bf8000c00220d2b037f4037e0de2040b037a81bac0e36071f075e817940bce06f7001b816cc0b6e086b03828026c016e098b067980044125100a9800480c5c0612070d0189800bc00be06f503b181bac004e0005031b83bcc0e36071d038f81d5c0e5601ff00068327c012a037f004d80274016e0043047f8134c08160ef1003ec02b40889005f83758009c00120005031b83bcc0e36071d038f80ff40fea0ca70482835e406fe04210216801240dee00b106018029c0de20d33001ac1f14074d002f801380024000a0637077980ddc09a2040d047383e541ca60445077083612004f00090002818dc1de606fb038e81c7c0dde06f90017802a40dd60027037e815340996049d00cd800d40e16083505148164c0eb60319018881c340ad2055902b081bcc112e05ef05d28183c0b6e06f704958037c0e8e0c4f0087400d6000a06f9005481bac004e002f037e815340336049d0265800240c6e0ef3037d81c6c0e3a071f037780c54062e030b03b08315c0b1a070d0419820b413f60569050281bcc0bde074d02cb800dc0b2a083f037a821ac0e06009b008c80114021e01c9069b82b8c0e090027805481bac005e06f900028009c0e160835001a8324c0a9e06f103a98003400a60171037a4014e0e1600090002818dc1a120b0b05d581bfc09de007c801ac00bc004e070b041a81be400120005031b834bc1de606fb037381c540dde0113001a8128c14520593018881c340ab20561044b82dbc12020125047d814b2006b00a90013800bc0e160835001a81bc400be06eb037c8001400120ef3037481d6403f600030029801440136002d0646828a4046600148089c00d40de200270385802a40dd6002f037c800140e36071d0270801840e0601a100e98006403f60043078781ba4002201a705424017e0e1606eb0004800140c6e0ef3038d81c7416160bab020081c0c00c20d7900e980872006b002f001381c2c106a00a9037c80024000a06370779805bc10960a29037f8128c039e06e905d583fd2004f00a90375800bc0df200090002818dc1de606fb038d81c740dce0715037780c54062e030b03868009c1096005f037f81bd4006a06f1008983bc407ea0907046e8134c09920011001b8010c0e06011d80d0825fa006b0ef3001780024000a0637037c80c5c004e084b037f8017c01520ff5008381ba40992011c8013c00d40df20009018581c34062e00a90375800bc000a0ef306498153c0a9a0027037881ba4001a04a3008e8134c099204c506f881c0c0e0a014d008381bfc106e07b50452811f40ace01230380804ae02560142808ec00bc09460035037c800240616070d005481bac000a06370697825340a6209670787813ec0e0200190382806e4039a0154802fc1be40012030b038680c5c00bd) (ReplayFast.packedGroup 2 0x6a8051c1c2c07fa0bdd02cf823440a8e008186c5817aa004b0005000681bf4099607070013800240c6e0ef3037d81b9c0e2a06ef01bb8103410ea002505868111408be070b068180c24016e070d0729802b2004b002701bb81c1c00120005031b83bcc0632031701888033c0e16070d03fc8003c13e209270706802dc0159000d83838009c000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x707018c80c5c0622070d0051803e4004a0ef3037d81c740dce0715038f81bbc019e0ff503788102c1de2091105ef80e8c0dee05b706b583c2a019f0027000281ba406f6) (ReplayFast.packedGroup 0 0x287))))
def a20 : List (Nat × Nat) := [(1,0xe105a82600f80710248100070013), (6,0xf00708124070013), (18,0xf00708264070013), (19,0x708300070013), (23,0x7f83a01c209903c0100070013), (26,0x3a01700b505802a414c028), (41,0xec07082d413007c02480e0052013), (47,0x3a01c207d0388124070013), (62,0x9b04001fe0c105c02d81600a002000e0052013), (64,0x8003fc1f20f407303901b00b805a81f00f0013), (81,0x2000ff07c83601920c105a81f00f0013), (83,0x38416809803e81c40d004902000e0052013), (84,0x7483841300710248104070013), (103,0x1d00e102400e0026010), (111,0x8003f41f20f607402e016a078), (135,0x8003f41f20f6074030416a078), (137,0x7403841300710248104070013), (140,0x4641200710268080022008), (142,0x11906a01f40e805802a8134092014), (145,0x74038416a0980388124070013), (149,0x14806401a00b00570278124088008), (161,0x10007c83c01d00e106c03241820810240104070013), (170,0x10007083701b00a003881800a2049), (197,0x1f20e106f02e814009e02c8124032013), (205,0x2680b404c02400a00380180080026008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x215025181c040dd2001f05d1402ce000a000703758009c0002071b038e8026c008604d3000480a9c016e002f031b83bcc030a000703758009c000a0001038d81c7401360043005b8027400ce06f5039580114005e000d0004818dc1de6040b01f981bdc015a044703f08253c126e049d037981bf40e96005b059c4019e1de6000d0004800140c6e0045042581bfc005e0027000381bac000206fb038d81c740dde03fd065380dfc06f600490374801440eaa0b6b001682cc40e02091307ad8315c0b1a06fd038581c34105a0563026580c1c11790045801380014000e06eb0000800340012071b038e808d404660045003380dfc06f6007780248352c0029006780138019c0e1607f9002281bd40e56000d0004808bc046a002f00028001c0dd60001031b83bcc0e36071d038f82c7c1a4e0cbd01f7823fc0dee007b004e802cc00860f8b0772802b409a60c7102f74019e008a06f50395800bc004e0005000381bac0002000d0004818dc1a5e071b038e81c7c0ec60c9f01848017c012a037f038681bf4013604cb024e83c440086018f04b5401160012000d0119808bc046a002f001380014000e06eb0000818dc1de606fb038d81c740dce0715037780ff4194e012301bf80dec0dfa0049000a801ec0e7a006f003b81f141222003d803380eaa005f002700028001c0dd600010006800241de6071b038e8040c020a004900288026c1c1a0025001781c2c145204a30016400be1de6000d0004800140c6e0007001381bac0002071b038e804140092009b070680094109606ff000980ff418fe06fb037780c2c020e070d037e8132c04150025800980014004e03fd000480c5c0226070b037e8132c1d4d000780068009c00120005031b834bc1de6071b037381c540e3e0377026881034004a0b0d0473825c4088a070b037a81d1c0fee07ef039580254016e009900b3800bc1096094f037f8128c093a0493025281e140dd206fd038081d54000e071704ba800c40e06001b037982b44085204250527803841196085b0382400be1de60005001380ddc161a070b000480c4c0612002f038640096000a002702068134406ee000d0004818dc1de606fb03778040c020a003d02f28179c107a002500228005c1c1a05bb004c82a0418ae04a3024e800b40dd20007037e40116000a0027020681344001a0009031b83bcc0df606ef010583a9c1d1500258002813440012063700138103406ee003d02f380034062e0ed3038583a9c002d000d8013800140e36071d0383800340dfa00250375805bc0dea004506498154c0de2075703958000400de00cf003d80dfc0091000180008328a019f00cf038680024000a0637001383bcc0286018d038581fe4088e0d2701f981bdc01d20707000681bf40882022100b781bd4008a0553037881cac0eae0c93069781b9c0e2a024105c88016c048a06f3011d8105c084a04a1042b825aa019f07070002800340dfa004502a981bc40eae053b02a38009c031a070b03fc8050c004a06eb0004818dc1de606fb03778282416de090d037f8033c088e037f01bd81ba400020189038b80052019f06e7038a802be08560065820c8215a008b002700c681c2c0ff2016f037a8050c004a06eb0002800340dfa04cb0383800240c6e0ef3037d81c6c0e3a06e7038a81c7c0dde00cf03ae805740de2045f02058244406fe036d01b98031c07460905048c824a40dee07dd039781bcc00ca026305198039c19a600b10057802dc02d2070305fe811c4008a0c8d04358373c032a02290665405760e0e000d006781d74004e018d038581fe402de06f500a1800940dd60005037e8132c00120637069783bcc1bde070f038d81c740dce0715038f81cac00020183038680c340342009b004e802dc02ce0049002180dfc08820d2705f0832f4088e03f3037f801bc00ea06f700c481c5c03ee01f1002d803a40de600a5020b81094050a028f042b82ab417160b2102ce81c040e06015700af8064c02b901a18383800240306070d0186800940dd6000d00678000402de06f5039581d74000a06fd02658009c0c6e071b038e832341dca05e502f782e94081601a101bf80dec00920015003d808b400dd01a1838681bdc051e016f037a81cac004e018d038581fe402860005000681bf409960009031b834bc1de606fb038e81b9c0e2a06ef0223803a415b6005b03798105c084a0857057b824040a5e0b210417820e41082080703808203c03da05b902864060e004a06eb00068033c0002016f037a81cac031a070b00a18009c1de6071b038e806840136009d005b802640092037f00c18349a0343002700c681c2c0ff2016f037a8050c000a000d037e8132c00120637077981bec0e3606e7038a81c7c0dde086b077280a8c0bde05ab02d882d6416de092b02768184c10d2036d02234063602de06f5001281bac001a06fd03838009c000a071b038f81d8c031a0c9302a981bc40eae072b004a8027400de0c9106514063600120707018481c340626016f00a180014001a06fd02658009c0c6e0ef3037d81b9c0e2a06ef00c681bc408160ef1048880e8c0bca0acd049481cbc1dca090500cec02dc04c5018d80068033c00120707018481c3402de06f503b180c4c028600250375800140dfa04cb0013818dc1de6071b038f81cac00020095064f80274016e009901bf8060c030b0ebd003e4060e0e0e0d2f000681bf400120005031b8132c1c1e070100c1800940dd6000100b781bd40e56075d00a18009c1de606e7038a8102c07e60075037b802b400c6005b022381bcc0fa607f703f7827b41242001f0295814bc090e049f05d181bfa02df0143001281bac001a06fd03838009c00120005031b83bcc0e36071d01fe81fd4194e0d43048280dfc06f606e900008012400a200b105e881bfc1a12030901414050e004a06eb0002800340dfa04cb03838009c00120637008180c64062e031103868028c0dea014306498154c0de20ff5070681cac1946014d804e801ba028700050004818dc004e000d037e8132c0285) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3705c54007e0de606f7005981c34000e06eb0013800140002071b038e8026c00860179004c802dc1de6000d0004818dc008a084b037f800bc1bde070f038f8262c03f2013d009d81c14003e00e9020b81094014a018b017480bac050a04f9055681c04019f015700ba4007e0de60ef3000680024000a0637042581bfc004e044705e981f84129e) (ReplayFast.packedGroup 0 0x7e0ede0063002d8007c0dfa049d0489825ac10a6052b00f28094c05a6))))
def a21 : List (Nat × Nat) := [(0,0x3e41c20c10148064026009), (3,0x1d00e104c80e0052013), (6,0x780384070013), (15,0xbe04d42000f907883a01c20d806082d81600a805001fc0fa07a03c01c00d8069030013408003c01c00dc0600290138090026008), (18,0x74038416a0980388104070013), (23,0x1d00e102080e0052013), (30,0x7402e01600a90520220052027), (34,0x1d00e103880e0052013), (50,0xff07e83841ba0c105f827812408a), (51,0x1d00e105a80e0052013), (59,0x5a026012005001c00c004001900b0050026008), (87,0x7f83f41c20dd06082fc12408a), (89,0x9a83fc1d00e105000e0052013), (103,0x14e06701b80d605e028013c09a046), (166,0x9a82a00d003801800a4048008), (206,0x9a84001820bf05e02e016c0a90538100070013)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf348001c0034004e00090002818dc1de6000706498153c0a9a053502a081bf400060013037580004003e037f01bd800640dd20051003d802c40eaa0b3100168324400de06ff037a81cbc0e7a0d09041b80ff40fea001502c783edc0302070d038080c2c15aa055b048281bcc181e00eb05fd4007e004e0005000981bac0002000d0003815340dfa054f064981c6c0e3e001f037a81cac00520c87004a83b9411fe076300d181c2c106a0061057b400a60012002700038324c000a000d02a78004c0dd60001000f800a40dea054d037e818dc1a5e0ef3037381c540136009d06f8823fc131204d300e9807340e9606e9038181c140de604a304a68138c158a04fd02798232c149e07ef0223400a60dea010300b84007e0026000500068001c0a9a06fd0013800240c6e0ef306538007c0e1a030b0385820d400a5001f800280034000e054d037e8004c0dd600270004818dc1de60ca7008280064016203fd03fa811241e8e00ac8009c0014001a000702a681bf4192600270004818dc1de6037702068007c004e0377000180014001a000702a681bf40012063707798329c00260103001481c340616070b00b2800be106a0baa8014c009c00120005031b83bcc06ee0ca7007c8040c081a07f5022481344001a000702a78324c1a5e09f107f3838bc084e06f7005a81c040de60de7002d81cd4003b008900148021a0007000500068001c0a9a06fd02a78324c004e0009031b83bcc0e36071d011a808cc003a06eb005480004005e03fd06538000c06fe037b018980c2400920cd70386802c409a600ab0601400be004e0005000e81bac0002000d0003815340dfa00a902c480024046a054f064981bd4014e072b047f81c2c013a01a3003083b9415ed001d800280034000e054d037e8324c004e0009031b83bcc06ee040d000e8007e0dea072b068c8027419f5001d80068001c0b160d2f0002800240c6e0027042c80ddc0a9a06fd07798329c0026001c8003c009c000a000703758000400ce002f064f80dfc003d002f803381bd40e560ef3000680024000a063700228212c0dfe0027000381bac0002071b038e81c2c106a0a29024e81bf4039e0af70772816740136070300e98010a003f0067037a81cac1de6000d0004800140c6e0045042581bfc005e0027000381bac00020d2f038d81c740dce0715038f81e140ec60095004d80b7c008602a70269802cc0e1a02cf00358007c125e08e30222817940fee07ef04a7800dc093a02d3037e80794039a052f0382813cc038d006b80028001c0dd60027000081c6c0e3a0067037a81cac0e3e0763004a8026c008604d30779800340012063700228212c0dfe002f069781b9c0e2a075503a581ba400d606f3025182534020e085304a78018e09c60a50800fc0014004e03f3037b8102c00120067038d81bd40e56071f03b1802540166070d01678001c0dd60001038e8026c008604d3015380b7c013a0ef30006818dc008a084b037f81e14005e0d2f047f8007c00e9) (ReplayFast.packedGroup 3 0xef3037d81c6c0e3a06e7038a81bbc000e092f0471811140fc207d9038580e8c074e005f044d8004410960c5702c881ba40dfe0493025280ec402220717038081bcc06a2074f000d8134c0062002980288010a004b000500138000c0de2040b00068153c0df606e7038a81bbc0dfa0b25048881f1c176e08b704944007e004e000900828040c002606eb00028000c0de2040b00068153c0c6e0ef3037d81b9c0e2a06ef00898006410960051004d81bfc1e1603a3044d80044166206e88009c0014001a000303788153c0012063700fa83e52000f000500068000c0de2054f0013800240c6e0ef3037d81b9c0e2a06ef0653835d41a86005907a68040c020a0025037581bf403f6089b00088212c00a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x40b00068153c00120637077981fd4108a07c5009180e9c10960263037f80e6c1662074f03794001e004a001f000981bac000a0027000181bc40816000d02a7800240c6e) (ReplayFast.packedGroup 0 0x6e06fe0011800c802c400a2001f00028000c0de2))))
def a22 : List (Nat × Nat) := [(1,0x7080e0052013), (3,0x708280070013), (8,0x70830416a098048012407002000c804c022008), (9,0x708264070013), (13,0x70830416a0a104c024009203800c804c022008), (14,0x9702b809e03e01800bc054026), (18,0x708120070013), (20,0x8882600b003800c8058028008), (23,0x3f41f20f1070837016a07c), (49,0x10007083741b40d506082f01600af0500248114040)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2073 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2073 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2073 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2073 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 10, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2073 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<266) : outRef i%2≠0 ∧ outRef i/2<2073 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<266 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<266 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<266 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<266 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<266 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<266 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<266 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<266 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<266 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<266 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<266 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<266 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<266 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<266 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<266 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<266 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<266 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<266 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<266 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<266 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<266 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<266 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<266 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<266 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<266 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<266 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<266 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<266 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<266 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<266 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<266 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<266 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 25, newAt (2048+i.val)<266 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2073) : newAt i<266 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
