import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1ee0f6d22e3cd07985d12329180b89458dfc4b625a9360de24b026d1364de64b111d0a505266ff37e984851c6103311980cc616733219842be61f05b9854c220b3307947033e1a20d28c283663aa13f8ef87963ba1db0ec474a1470a2050c28200214102040fe12d else 0x7b83e0306e120c0dd35bccd9a02583481a00ce0650326eff754407a1d18fcced54b30d1510a85546aa08e907385c79cdce86c1c5c01cd56ff77eba9a3f4c9663631f99d1242b33bb9dd497205d54651758bb68e45982cb1654b29ba8a3b06fa38d1c20f792383d0) else (if page < 3 then 0x83bbd6e220f638399db4f0476c75a41b5d4e78186cc360ca268480c5e08bf65b72d2168dd3c5ad2d63d60b30e9374916ccb64fbbbabb8047363f11f80fb87daedebc95e2ef03776bab0d086a034676db79c5c8edabaa898c544eb87513a7053cde36f13771c27761 else 0x57e2c1d5fd0008012c6954caae558aad5fa6aa5920aad1fa51f6558487d27aec275f47a5d811f4bd85ea2f2978cbc25ddeeb4fde43721a50c485c43da1f21e97993eb3f2a1c2fc18a69fb5f927e87e34378fd50dd7e0444ae9c7a53dc3d7224c7bc7b61eddece7b9)) else (if page < 6 then (if page < 5 then 0xbaeb2a5962cae65532b225b2d5895ccea4472c099c327622b7bbbdc5ed6f65796bc75e1aef3768bae43b18f2c75638b1b59110fc64243ea1f70fd909313d87ac4e61e4b998990e5624caf65acbaf5dd2e8975cbb88422edd76d7b7bd6dea6f2b78dbc2dde2ecf75b else 0xa255126a8944830218c281262fa96519090c4892e50e8c7f63faa2251047f343ea1e8a8e9114819fed0de392d6b8e74aa1af71c06b935f63871cb95147123992a4954df02f7f7bdbdd5e62f2175e89e33519a4ccf666c5562a32e98a95efaf797b9bd9deaef45787) else (if page < 7 then 0x6ccd666c92cffac433e6c1558367e58c6b0b606b205822c5f5675fe3146bb954caedd3b94a4a6952a53eabb09664bb259e9175cb48424d926745549ad1512695d4a29d74d107561a83555eab67aaa369b24dd66cb36b9b44f367943cb9e4ea5752932a1a2aa8e687 else 0xb3c407eda36d07f9c026a19008a85d426d25691a855a52d276907d7be99fad502b5ada729bef2a7983dd9ef4f797743b9ad3747d73bb9e1cf2e7f73dbb45da0ecdb38da0acdd66db40380dc5d688716d166d06e2ca2c5a05b96dfea0ab7f6cdf59169c3525a78d97))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x90b57a2bcf5e5af5579abd91a58d946aa3511d98edc50e28313f8ab455ed756ed8ac5af62b911a88ec47227157f89a5ab226f57eb705aaedbf6de8834406ad9569ab755aa17d0bf865d546aa9060827415e09f05384654e212753ca9bd9f211b53aa9b59e6a736d3 else 0xb2e5962cb765db2f4ef678d64eb28cf26799650b29dc1e79b734b244e1a70537f9cbce6ee637039a04cfe683645b1dcc725c32e09764bbec6b633b1a5bbe5e56f2b8fdbc6e732c796d4b66dc56e6b72db925712989484a4a46924f929583ac196129274946c2721a) else (if page < 11 then 0xb9948eae41205b84c6f2e09144b80447ade96ea86bc196d9f0157fadad1f6f6a5b4c5a3dd1567f703d9b1a9b64d66d58f2c5cc0cb135869651602537a5e6ba490bacb21c8ddf54232d54a0c0d504a778e928fc272be0df16f917cb9e84f567af656b2ccf62caf65a else 0x6b9b5a1ac2d5a6a9b54167ab3b54f2a7125a78e3c69e2cefe77d3ba1dccee076f3b49d8cec47603af9d74eb675a3ac1d5cea274a3851c20d006263129620af052b26993449a04cc26593189824be1f7dd2a7a57499e25d1671d74499add0e645742971dcf2595735)) else (if page < 14 then (if page < 13 then 0x51da8d1466a3151728b1454a22510230d1848c146022f917a8bc45da2e91908b745aa2cea3c46d23591a08ce46022f91688a244d21e90d086442b2058c106063021808bfc5fc2fd17e0bee9a230917b0bd45e94cc462d32060e2ec763bb15d88d8e6c335f9af8d77 else 0x92ec96a4af16a8b3c58a2c30aa853428e13b09981a40ca0530247cbbe55f26f8e7c43e01efaf0c784bc1de0cf0177b3bc1dd4dbf6deb6f1b76db86dbb6d9b64db05efaf797b4bd65e9af45798bcb5e52f116c4b615b02d716b4b595ac2d596a6b4f5a5a8fd47ca3d) else (if page < 15 then 0x58a238d43aa184712879426a1147403091688b21e61f7622cc9e3f79fb06d008e1ac8d601182f317584d417208604106401b574cba5dd22e8f810c04dd06e8180fc045ba701d662b30e03700f5a2ad0e03300d573c05e016a7f53ec02602b005801bfc4d0e5f32f7 else (if page < 16 then 0xa8bd45860d4d2a67d31e98d456a26512e88b443a204f828af447a1e504e80f4019f5ad01ee6f7291447ae438a1a50e286e44092f8fbc7d5bed2c191236e917f113888bb7d7287b465aae4d722a1750aa858ad4b152b4a9f4aa0a7c91732f86cecbc1b2239d638362 else 0x1e533324811855d2a5c49e4a665c33d36db9624b9d5b6ad676b1b955a8ee595ddaf0577eb6d66bb3559a6e3769fb50db62ccf666b32d992c9557ab1f578e9b54ecb2653aaba34e7ae7d802b9d5fbae6d046b13549a9ad5de94d643a69d342a4158eac3d32e99551f))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x93925825013a34b0b522718bd41a8ba1e094284826800092b41f56eb50172b3e7a18d08e62b4be99dd27232e823435937de5af36429cabdf7c83f4120db892885d585336deb34aa18b1249f868471a40d32956e3862c1bea948c338deae14bdb4adaf73d81984b05 else 0xbf55fa2fcf7ddbe8df42f9d321577925c7771947a6311097238a83acab084b20c36e2b69eaf4d6a90c8b609696274b1674b18e5c3a0258d828d337d6aba5b72b03245158cb171a72eed3828c0db3657c492b686fc199b1cc81c9687401b0cdbd3068c255827f34b4) else (if page < 20 then 0xb7454caac559ba97d5905ba89d44d226512e895481a82c66e32f1988cc066a32608401700c0066033c04dc0ac5663e2c496230f2507c89ccb230c3e71f2d15e7ad01100e81df2a08eec7be3cec93536b6a9b511bb885c4360c93c39c6dffeffb7fcbf8dfbefdd7ed else 0x828427e177052a14d09582c84c42212026995b8933d6e5512c107b49b8d52935faafae29ccf3614b22956b670c09c043a2de6c0f63a4204bb34c3993cd818cd498adad24d1d6e6f73930e5f9046f9b356de6fb11973f4d4276c8b6b9f566ae8d660b73d97ee7f53d)) else (if page < 23 then (if page < 22 then 0x5cf2bd5a88fec8ee147c3b085f9722fecc66401230a548d8c357452a238bb4bbb6eab99a49712381990ce7f6c8d7308114d6a86a6ea0d118d0cde9f0a349a3f4b7a57cdadcdae58734b32577284faa42cacda542a9a6cdb10906a83641ac9630e73948ccd90930b2 else 0xa6bb381442bed84dcdbdd02c545dabf2c1894d88d033155b6ae16963a0d758b0c7ed1481fd20a1903348dd04f8f64bb4a51e4b326d302a151ed425d6d078d88b7b04c4fcc6a47070fd21156cee6a56f25b9a60196654514119a19aa3087512bc7f65c4809120cbab) else (if page < 24 then 0x1ec9762bea1a9730397a62215760706464534b25f5600cf06a35195bf300fa60e89086b9cf931f85e94424767061c009cd0ac7c636b1b3086f379b0207f114c80863b25709da95b4b6d25a7e95f60a725b170f5bf7230d2d8c058f45109d8be4c181a49080b38b84 else (if page < 25 then 0x6970c68a336968c8aec17e143582123e25a85b01fbb05625082298d195971ca7969f07be7e24f11d10c64c74aee530be28930af197e4c1e2da0fb2f01b6a6e01b2a351afcab25b13e12c2c42848ca279b06740feb74742f1cb45913818ecca4af669c3aa8c0e6e7d else 0x109c9b4636e7692f0dc8f810ab7582c04646bee7c49ba8518feaa4abe5a7855a32872502a675151698b080384a20008b101e2d9f7d03d4631c2f8a17b9ea60ad3707087ed0c33046392051a5a863861b23da774266a38d4e9ba1f23008c4d5b318c8c515986161da)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x8580ced7b2c03521b0092a04e283c25a5e3c3f85d53e683d68874a1070a5ce3bc78fcbee73a4f08bb13e4764371a2f943d2b346c2e3bc8463e32071b84f43bef1379121904340e557033189c314fa6688080a00dc28113d619b3925e94d157cd16c81b3ac45062ed else 0x562ac10e7aaa980a14241cee362b423c154252729331046588f361400a40d83187372b8a47e5b46e01f25b4800810ed6bdaf43ab77783f00a8f7e5390ed404b0ad863b11d27455a612304550295a47ab04a6db364425cce49dc1e4182c2bc9f009c76301bc9c0be0) else (if page < 29 then 0x550228e0b803483811e6294af6a6a956d1f90947d1a065f068fb272063612c50d2861445a222f2023808e4227469533da056c2b772fcd3e6b22180e286484e82bfa57087a62409a7b52135ed60be6bc1ea41ec7a074fac5d7b8c3819c2f21cd840d39823d870d41b else 0x7f20b1527332671dae5e79c41020620b0adae4f22a2d8c83e456557a344c165fc68ba0b49f82b815ccc95724973a629aa4f201b79f21089636739a16a0ed0df27c18e432407e5f59260db150e05502920c9514f8b8a323e88993540a117bd9674c981c2c7a47ae4e)) else (if page < 32 then (if page < 31 then 0x67b4fa52cb14735c3c9e38c94739da8dc478b4d68abc442b87053550220bc8a863f8af6e6848ef414a3e43141540c7979ca5e02e6f500ec1260944abada8ffb5905dea031f0a82b8128e60c7331306b97c2b250a84a541c6494314273987882240f242904c82555d else 0xc4ae61330d8d1c66e4c31ff865c506437331997ccd648727b870c37e1bb16199bc5de7473919c5c64e483165999cdbe3df0d18f8c43e68f3798a6cdd619b061851c22e4270899b9c56e2161170370c72009e06abd560906483441d0bd46fd58444b292178ab045ce) else (if page < 33 then 0xd566d8f4b1abad4e6e0b551a9dd4f6c3b541b13d51ea6f463a70cfd67fb5a5a97d1ce797563b79d286d573c9a98d09688f481a90c6a604f14f8e9c75642b05986bc3be60f02b87ec16e2230339a0c94e36324b863c3fe397123892cac65f703591ecd9e2972858d9 else (if page < 34 then 0xd49ebbb609af2d79eceb581b53d466bbf50da3ed36e9e35b7a3dd1d6d8b69bab7d476a3f5d9a75d90eb876bdaadd4969236a1a6bd08692f46fa7ddaa6d2f689b60d3d6aaf4bdb36cfc680f4f7ab8db3ebeb5b1ad9d52e9a7549a41d5b6c734aba3bd72e95b555a57 else 0xdc3e85742daded5decb7573ac2d41eb434a9a09))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x5a065044d5254ab405214003e3e9cc6bd6341ce0258b92cc481685028c4f390c305d08274321a8402791373cea12da396d9e3c1ea598e6525732443b26c151561c0c1872402e0a07e11c6003c670d41c else 0x499724e4a61b2087b8a23a0981e8b83d1220f02d434682304a22c3716c19251827b1ed785033c9d44190966414014a5914221c04e06a3b8b11c7488d97a580b0d70351220c520bcf3020773b47c2c916) else (if page < 3 then 0x17451188d34f55625da17f1d36b5ef758f96182a2f0d953174414164960e1acd1358a02911f31a0f000230040303053798881640e540540808e1e0c25a89f32d486b857378ec5c4183a52b1799f480d4 else (if page < 4 then 0x325ca201358b466270070ea0c1f4262641024d8d5b95a800253687551d518c9c76acf87019862033475aa04ccf1580b7346d4c4388a8db0e47f1cd0460d7d2c4ca5040a95cf5790d80921185e0900a12 else 0x3dd81249e946db46c44153dd522a4778a24170bd131e53d881745b643cb44f804024ee59c9a9682931cfe23e2b018120d02706ceb12431078ff3214a2a42b2bc1f0847b108580fc61898fd5e52e4ec1d)))
  (v >>> (10*(i%64))) &&& 1023
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x838da8071083dda6d63550003197008a280b23820e04d872c240078c3d1d8c54f16216938644e00008b954d08612aa81c5c6ec687af201a58969b6d32a4a457c46cb7264e3053a9f else 0x69019ea42851d6809122501d54068d028057a0501b07b53886806e013e87d40a02f60c04a020d7f31348ad2f084536c1a944d1217c2a1415a812f0d9b22a2c02d028140a04267020) else (if page < 3 then 0xa050260afa05005c74a05028128169059b4086d0281401d5021f40a01f0b4a3149e280a44707c46f907c89e6765c8bc766778cf422098ea48a06d35cd68098a0502814024d0258fd else 0x8947a0940a00d564e49fcb59073231868017a049086888b0710a77a00528027a05028030a022681406a3ad5cc62629478805e5014d406e502814046b31ff118fa868140132428140)) else (if page < 6 then (if page < 5 then 0xa049d774080d00fb40a0501f940a0501af40a040a8140425028140a01fd5340a01c8708151501be529dd028140a010281400f12a814094d00df40a0500bc241897d56d0315007237 else 0xa05019d40a05020740a050280ac091f90f40a03be8140a023e803f918568140195028140a05028140a03ba8140a02ea8140a0501d0959bd0280ada0440268c74d028140a05019740) else (if page < 7 then 0xa05028140a05028140a04aa813aa0502734019a2d6b4072b7a8140a050281400d5017140410628140a0500bae2a05028140a05028140a0501e140a050280e1052c681406799a7d40 else 0xa050280b7a05028140a05028140a050281405a1e4c865a005a7940a02665cc7a04ccc740a05028140a05028140a02ce6c605b14657400ed01b234a03fa8140735028140a050280e3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa050281402a5028140a05028140a039e8140a0501f6538e3568140a04168132a05028140a0502800ca0502814061d028140a03018940502a280f6a0501847aa05028140a050280ed else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a013e81400cc86804e64d028140a05028140a05028140a050281409a500b340a05028140) else (if page < 11 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140)) else (if page < 14 then (if page < 13 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 15 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 16 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 20 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140)) else (if page < 23 then (if page < 22 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 24 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 25 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 29 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140)) else (if page < 32 then (if page < 31 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 33 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 34 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2bc05e02b007ef01780ac01f5e02f015809ef015809c01f26053019805c028013808800d4e037013801e9c06e02f013e701b80bc04fb80bc04e007c2041010804708104042019c202100c804608084032011c202100e80470808403a0198403a019008e1010807c0230404201f008e1010807c0330807c0320118c016007002000c80580280089902c80640133203900c8026640b202100ccc80e40420199902c806402b3201900a80266404201900acc816403201799010806402f3209700c805e5c06e017003d701b807c02f5c06e01900bee01900b801e540aa03500ad501a805400b5406a01d00ad501a806402ba806402a005d403a01900ae102880840231002800c00400110070030011100480140040011007003001110048014006001100700300111004801400600200088038019100480140060020008803001122021008803e8804401e00991047804401f3c05e01f007c7813c02200f8f017804401f3c05e011007de01f008803e3c02200f003cf008803c00f7804401e007f804401e00784022009002800c002400c00492019008802648044012005c8044012005c8044012007,0xd360d070cd90caa0c7d0c190bea0bbb0b8d0b600b320b040ad60aa80a7a0a4c0a1f09f109c309950968090408d508a608770848081907ea07bb078c075d072e06ff06d106a306760647061905eb05bd05900563053504d1046d040903a50341031202e402b502870258022901fb01ce019f01710144011800b400860058002c0000) else (0x51818c056027012008e04200351818c066027012008e04200363812408e007c702b812408f5c092047003d14213920c50248116880c40320150098048022810a880c403201500900450210013140aa045002e2813408a005aa04d0228016a812408a0059a049022801682135a084468008002080f8078038018008304082039010e0810407a039c105f810407f7e07f01f80befc0fe03f01bdf80fc06e02ffe03f01b80bff80fc07602ffc076037017f902080e4033e407203500cf902080e406b0407203500cf901c80dc033e408203901bf901c80dc06bc80dc06a0198203901b80d66e1359b84466c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00e006e032013005a6c0b603b00f8070037013005bb80dc066017b701b80cc04fdc07e037019cd425f35088f903a80e406b3405a00f007003501900900293405a01d007803801a80c80493405a01d007803501900900293405a01d007803801a8090029d406a033012f501e80d40676603701a80cf980dc06a033ec06e035019cbc2232e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e03f017803ebc0de02f013d780bc04e00f,0xe630dff0d9b0d6c0d3d0d0f0cf90cca0c660c020bd30ba40b760b480b1a0b040aee0a8a0a5b0a2c09fd09ce099f09700942091408e708b9088b085d082f080107d307a50778074a0734071e06ba065605f2058e05600531050304ed04d704a9044503e1037d031902eb02bd028e02600233021d01b9015500f1008d005e002f0000)) else (if page < 3 then (0x3e81840ba055c205d02a8137e81840ba05bc205d02d8137081740b6055f20590248067c81840b2019c20590248067c81840b2049f206102c8157081640aa049f205902b8067c81840b2057c205f02c815eac0d603b01780b0057023005af81640ae017be05902b814eaa135aa03500e805c02c0154088014e2061028804788144092011c20510248047881840a2049e205102680470814409a011e2061028813688134092011e205102681270814409a049e205102780470814409e011e2061028813e9e111a703380dc05e028013c094046a703380dc05e028013c09400ecf02f813c01fbc0be04f007e7813c09600fde04f025803f7817c09e04ba685069a137a684d69a12fa68446980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340ba04d025dd026812c08b4a06501a80b404e0258108015ac09e04d025d242234806401a00b00500248118011920690248027240d2059024e481a40a2049c902c8144093920490228027240d2049022e48164092045c9028812408b92059024811e8e117,0xc9a0c6c0c3e0c100be20bb40b860b580b2a0afc0ace0aa00a720a440a1609b209840956094008dc08ae08800852082407f607c8079a076c073e071006e206b406860670060c05a80579054b051c04ee04c004aa0494047e0468045203ee038a032602f702c902650237022101bd018e015f0130010100d200a30074004500160000) else (0x2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3c40e2069028f881c40de051e206f02880c7f81bc09e02ffe06f03380bff81bc0d602fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09ffc0e206f033f103781ac05ffc0e206f035da01d007003481980c80480147903881a4093c40d2065024f903881a40cbc40d2067024f903881a40cf610aad8429b610a0d8426f6109ad8425f61088d801c008003081780b80580285801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500106102e8164043840be059010e102f81740b35f0a2d781bc07e02f81680ac04e00f6f81fc0be04fdf03f817c0affc0be057027ef81fc0c205ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813ff81840be05bae8426b80dc03e01740b40540260073e817409a01dfa05d02a8137740fa06102efd030817403bba06102e81370817409a01dfa06102e8137081740aa01d,0xd060ca20c3e0bda0bab0b7c0b4e0b200af20ac40a950a660a380a0909db09ad097f0951092308bf089108630835080707d907c307ad07970781076b0755073f06db0677061305af054b051d04ef04c104ab0447041803e903bb038c035e032f030102d302a402760248021a01ec01d601720144011600e700b9008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x17d088df010007d03d01d00d805c01e5f01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e7e81f40f605dfd03e81ec0ebf40f607502efe83ec0fa07bfb03f81ec0d7f607f03d81cfec0fe07d03dff03e81ec077fc0fa07b02dde42e3790b0de42af790aade42837909bde426b79097de423379088de01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40d2039f903c81a40b3e40d205901cf903a81a40b3e40ee06902cf903b81d40b3e40ee075034fb81fc0ee037fe07702b80dfdc0f207701bf903b815c06fee07f03c81dff81e40ee037fe07903b815fc81dc0e6037fe07903b81cff41ea07d03afd03a819406bea07903a80d7c81d40aa035f207503280d7e81e40ea035fa07903a8157e81d40e6035f207503980d6e2161b8853ee214db88506e2137b884d6e212fb88466e2111,0xbc90bb30b4f0aeb0a870a2309bf099009610933090408d508a608770849081b080507ef07d907c307ad07970781076b0755073f06db0677061305af054b051c04ed04bf049104630435040703d803aa037b034d031e02f002c2029402660237020901da01ac017e0150012200f400c600b0009a0084006e00580042002c00160000) else (0x6b826412e087b704c825c10fae09f04c825e7c132097043ea02d01380950490210029aa09904a805754132095042ce826412a015d504e826412ba00b0050024411c08c04458028012208e0460220021a00b0050024411808800868824411e011ce057027812008f045003b3c11e087007d7823c10e00fcf057823c10f5e09f047821e4411e087007d7824411e0879f048823c10f52099044802724152099044d48264122089a904c822410b52099044821e020810388186040e2061020c04102079030c04102079038c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40c30207d03c81c6040fe071030c081fc0f20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe141bf84defe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03eff03f81ec0bffc0f606f02fff81fc0f6077fe07b03b817efa179be85c6fa161be8556fa14dbe8526fa135,0xc2f0c000bd10ba20b730b1d0aee0abf0a900a610a0b09b5095f093008da08ab087c084d081e07ef07c0079107620733070406d506a606760647061705e705b80589055a052b04fc04cd049e046f0440041103e203cc03b603a0038a0374035e034802e40280021c01b80154012500f700c8009a0084006e00580042002c00160000)) else (if page < 7 then (0x2020c105f8106020c105f8286020c105f82f7fc1820bf01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15f820bf05d82df041720a904cfb02f81700b7053025806d6e0a704b80dfdc17e0b7053df82dc14e097f705b82cc14fdc0be05802bc1540a60475f02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805dde0af053823fbc17e0af053dc02c01520a60520220051d00b805802a414c0a40147402e01600a90520220051d20a90538227a41520a7052f302d815c0a7051021804dce0a9053809ea414e087013f382a414e087b7054829c04f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829f04142099010f08304142099c10508264123820a104e82670414209f04cee02f014009d04a0230039b00b8050026412c0940445c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20a104c80668413209500cd0826412e0199904b8254033b209904b82568413209704aeb02d813c097049021802dae09904b805f5c16e09904bcc825c10e017,0xe5a0e2a0dfa0dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b110ae20ab30a840a5509ff09a9095308fd08ce089f084907f3079d076e073f06e906ba068b065c062d05fe05cf05a005710542051304e404b504860457040103ab035502ff02a9025301fd01ce019f01700141011200e3008d005e002f0000) else (0x3741aa0d3062ed83541a6053f306b83541a7b60d706a834fc01c00d10670330120050f106883240a3e20d10648247841a20c9028f08344192091d10668324123e20d10668327841a20cd064e8833c192091f1068833c193c20d106783274419e0cd064f703781a00cf065023809ddc0de067832818c08e0276f834419e04fdf068833c11fde0df068833f7c1a20cf065f603701a00cd0650310119d80dc066832818808c0267603701a00cd0620230099a20cd0468137741a20cd026e8833419604deb067832c097d60cd065812fac1b60cd065f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d80680324188088024748344192049d90688324093a20c90628127a41a20c9062f483441920c7e9064831c18ba20c906383174419e0c9063f303581900c7061021808dae0cf063811f9c1ae0cf063eb832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087d7067832418fc80d406603141840840226a832418a045d5064831410b9a0c906281175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820bc05c02c0140040808304142041,0xe820e530e240df50dc60d700d410d120ce30cb40c850c560c270bf80bc90b9a0b6b0b150abf0a900a610a320a0309ad0957090108d208a308740845081607e70791073b06e5068f063905e305b405850556052704f804c9049a046b041503e603b703880359032a02fb02cc029d0247021801e901ba018b013400de008700300000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3a41920a9034fc83a41920a9f10748324153d20e506482a7e41d20e5054f4839c1920a9f9074839c153c20de06e03601a00a00304001c20de06e03601400608003841bc0d806802800c10007083701b00d00500182020e10688186020e106f8187f81c00df06d035813c05efe070037c1b40ce04f017bf81be0da06b033813c05edf067827c0bfbe0d7067817ffc1be0d7067ff837c1b60d7e106f833c0bffe0e106f833f841be0db02ff003741b40d406602700b9f80e006e83681a809c02e7e03801ba0da06602700b9fa0dd06a8177f41ba0d504eee835419a05dfd06e835419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0dd06d8357841ba0db06afd03781b80db06903280b5b20c904c8167e41b20c904cec8354192099e106c8354133b20d70648267781b00d7069031812c056f606c035c1a40c604b015bd81bc0d806b831812c056d7069831c12fbe0d7069825fd01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054d506282540abea0d50628257d41ba0d502afa83741aa095dd06a831412bea0dd06a8317541a609502afa83541a6095d5069831412bea0d50698317741aa0d304afa83741aa0d3,0xeaa0e7b0e4c0e1d0dee0dbf0d900d610d0b0cb40c5d0c060bd60ba60b500afa0aa40a750a460a1709e809b9098a095b090508af0859082a07fb07cc079d076e073f071006e106b20683062d05fe05cf05a00571054204ec04960440041103e2038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0fd060c001fe0fa07b037817c07eff06f82fc0fffe0ef06f82fffc1ee0ef05fff83ec17e07fff07d837c0fffe0fb06f82fffc1f60f705fc041fe0ef06fc041fe0f703fc041fe0f7077c001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8083f41ba07d8083f41ea07dfd07d83d41db0107e83ec1bbfe0fb07581eff41f60eb03dfe83ec1e607bfd07d83cc1770007c83d81e80e806c02e2000f907b03a01b00b803c7f03e01ee0f207302d80edfc0f807b83981ac0b603b7f83dc16e077ff07b835c0effe0f706b82dfdc1e60d705bfc83dc1ae0b7f907b839c1affe0f907b81dffc1f20f706bff83e41ee0e7f907b83cc1affe0f907b83cff01f00f50790390168074fd07a83540ebf20f506a81d7e41ea0e506afe83e41ea0d5fd07a83cc1abf20f50798357e81ec0f407983481640728003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ec0740340160070fe07783a81cc0ce05701bbfc1de0af037ff83bc19e06fff077833c15fde0eb06782bffc1de0eb057f883bc15e06ff1077833c0dffe0f107782bfe81dc0ec075832815406a,0xe430e130de30db30d830d530cfc0ccd0c9e0c6f0c400c110be20bb30b830b530b230acc0a750a1e09c8099809680939090908da08ab087c084d07f6079f074906f306c4069506660637060805d905aa057b054c051d04ee04980469043a040b03dc03ad037e032802d1027b022401ce019f01700141011200e300b4008500560000)) else (if page < 11 then (0x7bc1ddef0377a41d1e90347841c1e103077c1bddf02f7741b9dd02e7641b1d706b75c0add502a74c1a5d30297440a1cf06773c09dcd06672c195c9064724091c706371c08dc5062704081bf05f6fc07db905c6dc16db701b6d4169b30596cc065af0576bc05da901469c14da7013684141a10106640319704b65c02d9504a6540299104863c11d8f007624111890044001fe0fe07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e3071037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d406983401980cb065032018e0c44041fc0fc07c03c01c00808083841820818083e41820818083e41c20c18083e41e20c18083f41820818083f41c20c18083f41e20c1,0xdff0de90dd30dbd0da70d910d7b0d650d4f0d390d230d0d0cf70ce10ccb0cb50c9f0c890c730c5d0c470c310c1b0c050bef0bd90bc30bad0b970b810b6b0b550b3f0b290b130afd0ae70ad10abb0aa50a8f0a790a630a4d0a370a210a0b09f509df09c909b3099d0987078f0597039f01a70150012000f000c00090006000300000) else (0x1fa0e106081f40c2041fd06f83040fa05f020fe835418207d02a8107f419a0c103e8134083f20c906081e4092041e106483040c2049020fe835416607d02a80cff419a0b303e8134067fa0cd05781f409a02ffd06082bc0fa041017fe833414e07d026809ff41f209903e81e4033fa0f104c81f40e2019fd07082640fa06100cfe835413207d02a8067841aa0990308154033fa0c904c81f4092019f906482640f204900cf0832413206102480677419209902e81240339a0c904c8134092019ff06082640fe04100cfe830413207d0208067e418209903c8104033ee0c104c81dc082019f106082640e204100cf0830413206102080677c18209902f8104033ae0c104c815c082019d506082640aa04100ce4830413204902080672417e09902480fc033aa0a704c815404e019c1053826408202700cfe830412e07d020805ff418209503e810402be20c104a81c4082015fd06082440fa041008e4830412204902080472414e091024809c023fa09904881f4032011f904c82440f2019008fb826412207700c8047841320910308064023be099048817c032011c904c8244092019008e0826412204100c8046fc13209101f8064023fa0cd04781f409a00f804201008203fe0feff81fbfa0fcfe81f3f60fafd81ebf20f8fc81e3ee0f6fb81dbea0f4fa81d3e20f0,0xf450efc0eb30e6a0e210dd80d8f0d460cfd0cb40c6b0c220bd90b900b470afe0ab50a6c0a2309da0991094808ff08b6086d082407db07920749070006b7066e062505dc0593054a050104b8046f042603dd0394034b030202b90270022701de0195014c0135011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0xf005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d980ae02600bab808602eb605700d805d680ae01a00bbf80fc023fc03e008fe00f0023f0038008f800c0023d602b008f500a8023ce027008f30098023c3011db00d804768034011d700b804786093fe04801f8021f809003e0043e01200780087802400e0010e00480180021ac09002b00435012005400867024009c010cc0480130021200430085b024006c010b404800d00215c090017004240046010fe03f002ff00f800bf803c002fc00e000be0030002f580ac00bd402a002f3809c00bcc026002f0c1178600bb601b002ed006800bae017002e8c1171602393045c9802e4002000bfd07c83240fa079024fe83c419207d0388127e41e20c903c81c4093fe0fd06081fc0fa041fd07b83040fa077020fe83c418207d0388107e41e20c103c81c4083fa0ef06081f40de041,0xa540a2509f609c709980969093a091808e908ba0898087608540832081007ee07cc07aa078807730751072f070d06f806c9069a066b063c060d05de05af05800551052f050004d104a20480045e043c041a03f803d603b403920370034e03390324030202e002be02a90294027f026a024801ff01b6016d012400db009200490000) else (0x1fc0f003f01c3f01e007c0387c03c00f0070fe07001f80c1f80e003e0183e01c00780307803800e0060fe06b01f80adf80d603e015be01ac07802b7803580e0056e006b01800adfc0d403f0153f01a807c02a7003500c0054d606a01580a9fc0ce03f013bf019c07c0277c03380f004ef006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267803300e004ce00660180099ac0cc02b01335019805402667033009c04cfe03f010ff00f8043f803c010fc00e0043e0030010f580ac043d402a010f3809c043cc026010ff816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b5b010c06dfc0b403f00d3f016807c01a7c02d00f0034f005a01c0069c00b403000d35816805601a6a02d00a8034ce05a0138069980b402600d2d0086034b605a00d8069fc0ae03f00bbf015c07c0177c02b80f002e,0xb310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af0580055e053c051a04f804d604b404920470044e041f03f003c1039203630334030502d602a702850256022701f801c9019a016b013c010d00de00bc008d005e002f0000)) else (if page < 15 then (0x1e80c71012ed015fa02bac04b5602bd602f015f602f015d28097501280173011d6023be01f007df010807f6c0b77603b9f00fdb00fc680366803400b3402200de804401b10068016b005f802e3802400f1402a0058a009002d401200587003c28016e956d2101aa55348406ea573a0fdaa954e83f6ea574b552aa5ba55be83d6a954fa0f5ba55ced52aa76a7547a0d5b9d5bedd4ad24183552a49060dd4ada6aa54d36d2b41050d34a9041436d2b49a69524d24a8f4133692b41a49520dbead0412b4faa4104ad3ea8f6d0567bc08ddfbb8db7a68d0ffc0fc03f01f3f81f007e03c7e03e00f8078,0x7390726071306ff06ec06d906c406a30683066e064e063b0628060705e605d105bc05a70593057e055d053c051d04fe04eb04da04b90498047704580443042e040803e203bc0396037d0364033e031802ff02e602c002a70281025b02420229020301dd01c401ab0185016c0153012d010700ee00d500bd00a5008d005e002f0000) else (if page < 16 then (0x4b824e541271600bcb045d5822e3c1171a08bc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c2051024811408604261821e4c10f16087c3042c982162c10b0e085f6073019fd0368137881b409bf40e206de206d032f103681af5812c057ec0d602bde06b015fb03781af7819c04fdc0de067ee069033e90328117cc0e7d606bd6043ca023f605f02dfb02e816ee816c097f407a035f406a01dfa04101ec101e80d7d01d80d7d80ec057d80cc057f80ec057c4062011e2041018c10188047880c405f880bc0230406202fed036de80f768037680f7d006ed012ed018e200d,0x727071206fd06e806d306be06a9069406720650062e060c05ea05c8057f056a05550540052b0516050104ec04cb04aa0489046804470426040503e403c303a203810360033f031e030902f402e002cc02ab028a026902480228020701e601c601a50185016501440123010200e100c100a0008b00760062004e003b002700130000) else (0x26c0b603b00f8070037013007c01f7107f02000fe076037017807d7c0b005782a814c07f03881be000f907083701a00c104c81835016809c04a824810805501af883241600a304c80a220090027813405e020008f7036817c0b0057829813c09c04900baf00f804001fc0f207403400dc06bb80d0066832818804cfb079834fdc1e60b3fb07b83cfd41e60d3fd0768337b41d60cdfd07683afbc1d60cbfb07783af9c18e0a7f7073829fbc1ce0a7f207503981c80c205179830fac187ce0c3eb073ed834c197be0db065ef836c1a7a60c3cb061e3830f14187fa0c105ee082f413b820bd05de082c4153d80bc05802a814808ced046f682f6f411bda0a5a5046de8297b4157560a5eb05d82af941520a5a905282177c17e09fbf04f825f7413a095dd05082776817409e04e0248115b60bbdb045dd822f6c127b609fbb04fcf822e74117a6093,0xa3209c1095d08fa0896083307ea0793071606a5065c063a061805f605d405b20590056e054c052a050804e604c4047b04660451043c0427040503e303c103ac03970382036d034b0329030702e5029c02870272025d02480233021e020901f401d201b0018e016c014a0128010600bd00a80093007e00690054003f002a00150000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x3c41d80e806783241600af0387403081700af054828812408a04400a3f41e20e806803041600708003fc1ec0e607203781840be057828813c09c04902280fdd00c205c02dc1600a9051024811408801470830417c0bc05c02c00810007e83e81e80dc03e7802a414e08703800da980cc03601840b60500278134019b00d006483181880a90247e835c1920c304a0153a01b00c906303101520190088027d01b00c304a0153f41f20c105f02f01700b005068030c14008e04400431814c096047022010ff00f004001e40ec07403881b00d005001c00c3f41f20c105c02c01400408003041700b005000f406b9809c0480234114084df068833c14c096044021f5c1920a604c82381100878003fc1f20e706c0324170078e106e835417409e049022bf41f609e04e024811407beb06d02ac13c09c049022a000ff070836019e0cd0500183c01c008003f81c40d806102c014009e0300105801fe0e006f833c10006102e0140041e00ae04802000e206c028013c06002f0130080023d80dc067833418808c02676037019a0ca06482300996007002000fa06102b81540a0020f781fc0e3fc0f607003601ae0ce063027812c07f02b013ec00e004001f40c20550280124041e00e004001fc0e206c030817009e0300105c415c090037014006002f013008002200eed050024411c0880085c41c008003081700b00500105c01e00ef04001fc0e206c02800c2000c105e02e015e04001ff002400e2051026fe83ec1d609e04e024811510048014007e03000f8044019a00a00488238110010e606b033818e0c2043015c09f6007001f40e206102f014009a020be83300d805c028013408800ca603a01b00c906302200d805c02a814009a0480067f83ec1d609e04e0248115e00e8070036019c0c906302401100500247f03e010007f03c81d80dc06802f016007c038b0038010006102a814009a02000cfe83741aa0ba04f027012408ac105e02e01600af05001fc07e037bf03f81be08003f81e80ec06e030de01f007f03c81d00d006101b80d6680b403a00e006a03200a7f83f41f609e04e0248115f40be05e02ec1640aae406a033018a0c2042015409b7e07f02000fe076038817809e03eb803c010007f03881ac0a0030,0x198e192b18ae18581799170f16b9166f162615b5155f151614a6146a140713be137512de1288123111e81192113c10d81082102c0fd60f720edb0e5d0db90d630d0d0c9c0c790be20b710ae70a5c0a1309af093e08e708ab085507f107a8074506d4067005cb057504eb045403e303800310029f022e01d70181013800d500640000) else (0x6102eae0e2e9e0c2e8c9a22ffc03b9d886779d0c4fb583e00f1e00e003f81c40d806102e01600a004f01867832415e0a00488220021a80ce057015002200fe106e035c1aa0cf06682800c1b80d00618132fc0fe04001fc0f406e02f00de8010006082f01700b0050020007803500c80465c0ae03700dc06002f015003af80fc04001fc0fa07402d8157041780b8058028010207d038e082fc1200360170042e01600a9052021c0f2071034f083541700a004e8264110018f807802000f207403881b00d005802800e0061cb0278137f41aa0a004e8250119c20dc0528274132094f006601f40dbb80d806a830c128054e805c02a411a0880147483301900c5061021009a049a603300fa06c02a8134092011a603300fa0500218047a01ae0d506483101100870245e01f008003e81e40d005801a8066fc1700b005782a414808f04400a2f00f804001e40e805802b80e006ff20e106082f01520a00207703841ae0d0067832411c04ef006602000fa068030810c0615406a01f40f2061021dc01e008003e81c40d005001878832414009104602200217007802000e206c0340124060011a603300d80500218047fc1c20dc06c0340140060b882d00e803c01c00d4048014ec06e03541a00cd06503241199a0c9058028012208e04602235019807402e01600a0043be03e41ea0d504001f40d805c01e6e03601aa0d206202500fa06102eff83dc1d40e406b83081456007002000c205e02b8140040019a681b007803001500900194107c02000f207603a0160071520a704800dc04e010e805c02a414c0880147883a01b00d50668324110048d806b83541840b805102801320920450220031b00d706082e013e0990440062000f907b03a01920c104c81e2000ff07083701ae0a004c8183fc1f20c105f02f01600a004cea83241560990440217fc1c20df05d027012408a,0x155b1543152b151314fb14e414cd14b61491140713b11368130512d6127211da1176111210af106610030fa00f090ee60e9d0e540e250ddc0d930d300ccc0c820c1f0bae0b3e0acd0a770a1409b10967090308ad083c07f2079c073806d50672061c05ab053b04e50474041d03b90370032702c4022d01ca01660102009f00560000)) else (if page < 20 then (0xb9c5be2a714f80f506adbe2d014f8a4006a826412b6d0b4053429001820a104cdb42d214d0a480608286d21678a4851e0284132095b485a029214800a104cd501c80d4066032010807402e01580880155303901a80cc064021008a8e07203501980c80420115140e406a03301900840229381c80d406603201080451703901a80cc064021008ae20e603b01b80d0067023009afe0ba03d00f807803b01900aafa06c01e00c00540240064d40d803c01800a804800ca081b007803001500900193703600f006002a0120032e206c01e00c005402400653413805c01e008003a01400644410c046013005801c008003c441080440120050018008002cd41080440120050018008002d841080440120050018008002dc41080440120050018008002c3420583480a50287c20c602377038d05e02e0078038ee071e0b801c71c36505800c38c1b182c006117886a0d802c6c833b05500aa4d83b00d9890b5412c016b5011c08c0070032ea16a414409e011007ae9169c14409e011007ae916a4144022b5057f04e0072bf022810c08400500180095501140840050012aa022810c00a00374307801c38183a81cc0e403501980c9d08e2e0ea07301a80cdc58dda0e403266031b82e8075840ba60ae01768a3308308085a18cba0c20216ef0700183761b0c1b405adb60da02d6b306a0153b583f80fddac1f807cdb46b3d8469bd6468bcb8635c70611c6c60fc6860d,0x1068101b0fc10f670f1a0ec00e730de90d920d3b0ce40c8d0c360bd20b6e0b170ac00a690a1209bb095708f3088f082b07c70763073106ff06b406830652062105ef05be05990568052a04de04920460042e03d503960357033202d9028d025b022901f701c50193016e013c011700f200cd00a80090007800600048003000180000) else (0x4041fa0d806a834818809402a7f03e01cc0de06c035c18c0b604b01d80adb60d806b835419e0c604b015bf41b60d806b835418809402a67832414c096048822010f8c0b7054826411c088043de01f008003c81a00c205701c00dec00e004001e40c2057028013c0416007002000f206102a814009a020cf06483081600a2050024812208a0440042000ff07e83d01aa0ba04f027012408a03e7f83f41f60e607203081450007883b01d00c904881c3fc1f20f707503901840a2bf03f810007f03b017809e037017fc038010007f03c81d00c205c02c014009e03801bfe83d01b00d506202500c205d026eb83241700b70500264110018c105e02e01600a003f80fc05ffa0fa07a03b01aa0c505e02540f90007f83041780b70580280133b301b80d7d41d00d806a832418c0950440122000fd07d03541a609503e5b82c015e0a90520264110028ff05802bc1540a604700bbf41ea0ea07303541840a2ff06c035c1a40c604b015bfc1fa0f4076037017807cfb81e40afdf07f835fe01c008003c81d00c205c02c015c0a004f01c00dec20f804001e40ec07402c00e3c01780b804c82140f20750380157e016808003c81d00d005801e00e006a02400a7d82b81560a20457f03e01ee0f207302d80fe0798003f41d80d506282f012a07cbc03e010007f03c81a00c205701c7e83ec1cc0e4061028813c09c049022bf41f60e6072036c1840a2fd07d83981c80c2059828813c09c049022bf815c08003f81d80dc05e01f00c005e02a01374035c1a00cf0648264110048d806803241860880245f81fc08003f81e40dc05e02080dff81ac06102f813e881200860420042000fd07783b01cc0e406e03081780a203e7d83c81de0e607203081450007e83e81d80d505e01f2000fd07a03b01c00d406602f013807c02e7403541a00c90630220091fe0fd078835417809e04e024811407c8003fc1f40de06b82f816e07e9a02d00e803c01c00d4047750b9c5542a702020fd07add42d21550a480808304143750ba45542a902020fdba85b42aa14d0101060dd22df1548a7c07e83d41ab748b6855229a02020fd060dd22e71548a9c07e83d6e71678a9c51e03d41aa095,0x18db187717ed178a172716d1167b160a15991528149e141313bd13661310129f11fb118b112810c510550ff10fce0f5e0f070ea40e4e0df80da20d4c0d290d060c620bfe0b8e0af70abb0a5809f40983090608b00826078f072c06e30672063605fa056f051904c2043703e10364030002a9024f01f501a8015b010100a7005a0000))) else (if page < 23 then (if page < 22 then (0x17c07e02000fa06c030815406b7007801f40e20680308140061fe0fd06082f01700af0205c01e008003881b80d0050e0607203501980c90006082f01700b004c81840420118802400a002000880380116007001f40c205e02c0140041fc0f703f01e40efe60be05c02dc14c09601b4d81ee0b603f80e006e02f013005a700e004800c0043041420990300043c01700b005302901100700145c02801320930440062d50270120084026804001b6ac1840a204f01080456ac1840a202100e8045f80b404001f40e806c02e00f00700350120052000f907403601aa0b803e81d406bd00d806a832418c0880240117a01aa0cd06482641220880247883bc0fe06ff106a833419208c03e81840bb0107e83601aa0c404a01f40a97807f03e012008003c81d00d003701a8043b41aa0c904c822010b8e418405a02100ebc41d00d806783241100870246201c80d406603201500900450210088009aa0c105b82801320880438062fa0e004001840bc05c0280083601aa0d00648318110048022d3019807d030813c09a0440065e01f008003c81d00d005701c7f033015c04c02080ff0816608a0430212680d505a026412a07401e00e006a0248003fc1b40c105e02c01380990490228081fe0da06082fc1380920456d030417e0af04e02481150007e83e81d40e606e03541840a203e7403541a00cd0648264110048e806b8340192099044021c091aa0d0066832418c0990440123f81f008003f81e40ec07403701a00bc05801f7e83701b00d506903100f207501ad801c008003081700b004f01065c1ae09904bfd02f81780bb05500dc06a033d706a82e016e09904a0220031ae0cf0530258122088043c001fa0f9076035417e0bc04f027012408a03e4001fe0fd07a03981c80dc06102880f96007002000fe079030815c09a020d806102e0144099045022010c08400c6c02e013209304400635c1920b804c825011008700c53019805c0280134088031e806803241860880247f83c41d80e806802c00e1fa0f307603701aa0bc03e01eec00e004001840bc0580268083d81bc0d7064826410e056,0x180917a5174116eb1694165515e4158d152914ed1497142613ea13ae134b130212a9125d1211117a110910a6104310140fb10f4d0ec20e790e3a0dd70d4d0cea0c860c230bbf0b5b0b120ad60a5809cd0977092108a3084007dd077a06e30673060f05df057c051904c3042b03ad033c02bf0276021301bc0173011d00ba00560000) else (0x1fa0d5050027413208cf0054829c0fe07002080ffc01520a703800d805dec0be05c02dc15209904380dbd81e00de06c031812c07002b7e83e81e80dc05281f35c1a00cf06483101840a204c8248114048fc07c02000fa07a03c81d80e806c02c00f0071e40f005b02d01660a204901c006b7007802000fe071034018409f3405a01d00aa03c01c00d400bc20dc06a82f013a0990464001c20dc06c033c140060bf03f810007f03b01c40c204f01f7c03c010007903b01c40d806802c0140070030fe07802000fe07603881b00c204f01f00c2000ff06082f015e0990207403601ae0d506803241840a204c8248114048be02000fa07a03c81b00b8035e0617007802000fe07903901c40a0030b0038010007d03c81840bc0550287e83c41820b805802640c2021008f030b803c010007f03c81c80e206a0320142e206c01e00d406002a00880178181e40e407103501a7041780b705802bc14009902074035c1a00cd0648308144099049022809101078837819e0c604701c409d7e07f02000fe07903981b807c03b8003fc1820b705002640812e05701fc0e203b01800bc04d820bb05c02dc14c09601b00cf1c830813e042cc06401b00d005c02c014009a0490088016fc0fe04001fc0ec07102f00f805f0006082f81700a00205f01f808003e81e40d805c01ae802bc140091046022010ff20d8060826412c0910440062bf82d0069100480140092030010004400baa0c40548264122088042d3019807d036016c0a004f02680326c0b603f815c07c03801b8098033c009003e81e40c205802801340600200088022c00e003e81e40c20580280134041cc0b605a02b814e08601a70835419a0c90630264110048f807802000f207403881b80d806802c00e0061f20c906102f41700a90510248114028ff07c83041700b0050027c081550220090045014006002f0100044014008be03f010007d03a01b00b603cde05f029c14009f043ff02d010007f03d01e40e805e01e00ec07003701a8092aa044012008a028013c0600200088028011c20c9058028012208e04602224010005002080f8078038018008002200e0045c02c01520a4047821c05140040010407803701a80c005e020f205b02d01660a204900dc06b55011400a0030013bc16c0a7051023c10c026bc03e010007903b01a00b0035,0x1a811a3819e21999193618d3188a1800176916f91695163115db15841513147c13f2139b130412a0122011af113f10b2104e10020f9f0f150eb10e400de90d850d220cf00c660bf50bab0b470af10a8e0a690a0509af093e08cd083607c5076f070c067505f80595050804a4045b03aa031d02ba022301cd015c00f900ba00640000)) else (if page < 24 then (0x17007802000e206c02800c005e02b007cd016807401e00dc06a02400a7d03b81d80eb06d83341555c071028013c07c03001780980400110060023a01c20d806783241100870246c035419e0cd064822010e048fd07c83a01b00d506082e00f1100480134092030017804400f7807c02000f206802b8124070037aa8110048022809e030010004401800a0047f03741aa07e03881b7841be0cf05d027012408abe05c02dc16408f04380dbb51c0fe01ac06102c8067c01d40e606702c015e0aa05302380dc02ee006602000fe07d030813c09a0440100033f81c00df06b83541a60ce04f018409f4c07803300fa0610280134018009002ec03541700a004c8220030015f006601f40e006102ec401d00d8067832411008702801200600200088030011b00d506783341920c60440123e41ec0f40740360182078ff07c83601ae0cf06302580ad6007002000f206102b813c040011f007782bc0fe070037cd816c07902b80f807003701300665c0ae03f813c06e030017809801d55011401900880280136007002000c205b02c0140041980b4e0db05100e804401ed505c028013209604400636018209904b02501100189c03c81c00c205901c0043f41f40f406a833417807cfa06082f81760b2057c4012006102680c00400110046ee2bf83081440420115000fe07d02080e006e0300105e01f00f006b02000f207403801a0071700af05482901100870146602400d805c027813408802f0100046e01600a9052025c1100870147c83241840af054828813209204500a3fc1f60f507303901840a204f027012408ad506682a4128088042ff83e81d80eb06d833c15510048013c09a030010004400fde0e705c02a4110028fa07902f81780bb05b02d01540a204900dc06bfa0f207683981840a2f007403601a00c604c81c00914c07803300e006c02e013c08800cbc03e010007d03c81d80ae05501c5301e00cc03e818409a044008eee2bf830814409e04e010804555011404900880280134107e02d010007d03a017007803801a8052f00f804001fc0f207402c00e006f4c07803300fa061028013408800ce806102e01520a2050024812208a04400a00214c06601b00c205502681240237807c02000fe079034016006e035,0x19a1192318bf186917d2176f170c16a9164515d4154714fe14a81452143a13fe137412ea126d11ef118c11431091102e0fd80f750f040ebb0e4a0dd90d8d0d290cd00c7a0c240bce0b780b2f0acb0a7f0a1b099d094708ca086707ea0760071706c1065d0614057d053404d1046003ef038b032502d9024e01dd016c00d500710000) else (if page < 25 then (0x3fc1c20c105b8264081c009004001e40c2057028013c06002f0100044019b00b804c825011004101080478a0d5064c001fe0e106c033c1920a003070303c81d40d406601afb02f81700b7057826410e036cf06482dc15e099044021fd01b80d80498153c015c08003881b80a003e01e80bc04dfa0f503c81d6980f006a83301920c503e818409a011d706482bc14c099044021c01f7107c02000f2068030815c070037fd06e81840bbe00e004001c40d006102c015409a0300107f83e41e80e806c02e00f1ac0bf053825c12408600b5e01f007d03c81a00c205801c00d6e00f004001fc0e206c02800c005ffa0e106082e01600a00206602400d805c02801340880300100044011aa0c90548264118088042f80240100071028013c09a02f01000473817e0a7047822810c00eb804401e009004001c40d805001f80c005e0200088033e016c08003c81d00b005701f00e006e02600b5c01e008003881a00c204d0187f83b81820b005782a811c02ede068033c18c08e03f81c40de04ecd06482c01400910440042e00f003f81c40d806102780c2bf83e010a078afe0f806102880f15fc1c0085030468214098006f805a01f40f207103401600700350120053841920c105c026412c08800c7e83cc1d80dc05f02f01760aa03e4401a00b00500230110050018008002200c0046803341820a00488238111c20c9061030416e0a204c824811408700c5c01e008003881a009e02f008dc01d20c905482000e204d008eee2d3830814405a02100e804401eb803a41920a904001c40d80500184401200710268080022008e1064830412208c0440043681820bf057827010fb00b8050026412808700c7f03e414208703f5841e008003881b80d0050ec074837019a0c90460130093ec0e106c035c19e0c604b015b6019e0cd06483101100870245301fc0f006601f80fa0610220046c20b403e81540700350120067f819c07e017804401f2e05701b809e03e01800bc04c011fd07c83b01aa0c103e01840ba04dfd07c83b01b80d506081f2e00f004001c40d805002780be2208402200900280110040017a01b00cd0648318110048,0x186e18251781171e16fb1697164b15e81592155614d914aa142c13c913581329129f124911f31182111110bb10310fdb0f5e0f080e560dbf0d5b0cf80c880c320bce0b9c0b5d0b2b0afc0a720a0f099f090708b1082707c3075f06ec067b062405ce0585052f04f3049c043903d603730302029e025501e40174011e00ba00560000) else (0x3c012008003881a009a0200088022bf83c01840a2038780240100071036013c06002f0100044019d00d80618220091e008604201c2200900388134060020008803b1c169c16c0a204f00d804401ede06c030c12c08a04302100ad7807c02000fe07903a01a00ae049a083c010007d03881a00a0030b882700fa04d01e008003a0140064041fe0ef05c02dc15209904380dbf81e00e606f034019e0c605702380dc04ed805c028013209300c7f024811407e02480440134107802000e206e0340143f41f60f207303901840a204f027012408afe064831c10e07e02757f07f01fbc81d40e906483081520a2f006b033815c09004001c40ac05002680800233208902400a2d25480a3c04c8256bf15541254b02d00e803c01c0055501a80b403a01700ac04401e00e002ad2042011002800c004b0055504902400211004802100a0044018005002400c004fb03f81ec0e4066032010807402200f00700151604b015803c01800b801aa40d203901680a80530217703781a00cf045813abf8330099fe0e106c035419a0c90500182980cc036014008800bcf06482bc14c096044021fa01b00cf064831c1880880244001f20f4074032418209903c7f83e41820b805782800815408e035013807402e015808803c00f005001b541980c906282400d805c02801340600200088022820e004001840bc0580280083fc1f20e806b832418209903c4d41f008003c81d80e805801c50010007f03b817c08203c01c00c0041fa0f106082f81600990205e41c008003081780b00500107b036c1b00d706a831812c0568483fc13c09c04902280fc07b03901a80b403aff06082f01700b005001035c1920b7054826411c088043ff83f41820bc05c02dc160040a603c01aa0cc06483140fa0610280134019d80eb05e02ec1600a40466602400fa05502681240600200088022a80d403e81e40b005502681240291004c82400b2050018006402200cf807802000fa07903881a00b005502800e0061fa0e106c03541a00c10500183f41c20d806683241820a00305c01e008003881b809a030008cd4120050018008002200e0065c415c090037014007c030017804401c008,0x18c618561817178d1751172216be165815f51584152014af143e13b4136b131512be123411eb11c6117010d910aa106a10450ffb0f7e0f340ef50e780de10d8a0d330cea0cc50c620c180bc20b5f0afb0aa50a0e096a090608a3083f07c1076b070706a4060c05b6055304f00465040f0392032102b0021901b6015300ef008b0000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0x6b0218108056fc06602000fa07403601700a004d02200f0019f00a905382100f0036afe0b6051027006d5c08604200babf830816c0a204f027006daa0c905c02a413208804281a4051e00ae04802000e205002780bc04c020008c001fa0fa07603501980bc03081740abce0c905c02dc15208801476037019a0c904581333c1920b7053026412408a043803ee20f804001e40ec06802c00d73810c084027780240100071034014009e02f0100044011bb8b4e0c2051016808404101f80bc045c20d506482e01520a4049022010c08402600a3c012008003881a00a004f01800bc02200c0047b82dc0f2077ae04f024011e08a043804401fc20d5064822c099f008604201e3f810c08403f7802400f2071028013c09a02f0100046000ff07083701b00ba050027012408a0307e03c019c0cc057024812008a04202000e204c0180080023f80ce03e00bc02200fe906482a41200800388134060020008803b841920a904c824411c08c04478033815c0900450218108080038814009a020008e883241700b7054826411c08804380a3601700a004c824c1119c0ae04f024011e08a008f603701a00cd0458132200c605b82bc13208804381400600200088032200af048023c10e050018008002200cf007403801b00cc064831012008802801222009002800c0040011006001ff41c009903e81e40c2058028013406002000c8044011980860420133b01aa0d00458132c00e006a834018608003e81e40c20580280083e01e00cc04802000f00710340080022008f00480220100071034014009e04802100c005e0280110080030011005001bf01e008003e81d00e206802e0140078030fe07802000fe07603881b80d005e02800fbc015c09004001c40d005002780bc04c020008ff837c0c205fec05e02c014808bb083c012008003881a00a0030010004401198092045021009800488024011005002401080600280110080030011007002800dc00cc04001e40e206102a8134088020008f8038010007903881a00c205702780bc040011ff07b03601ae0cf06482580adfb03f81f7801520a7042018006df808604201f2d810c08401b700218108060d404302100a9ac0c8063830814e08602b81262c032011004c40120050018008002200b,0x19cb199c190518bc187d184e17f5178516fb167d162715de156e150a14db145113d1133a12a31274121111d511a6117710fa106f0fb10f680ede0e7b0dd70d5a0d110cbb0c720bda0b5c0ad20a6e09bd098e095208ba0830073e06b4062a059305640528049d04540395030b0274021101ee01a501760147011800e9008600570000) else (0x1f00f004001fc0f207103601a00b005001c00dc0617007803381980ae04001c40d00500187e03e010007d03c81b00d005c02c00d40339c0ae04f024011e08a02780be000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d00e707303941c80e307103801be0dc06d83681ae0d406983401980cb065032018e0c4014bc01c00d506602a413208804281f40e20680308134092020008f803a41c00cc06482a412008803e81e40e20610268120084028011008002200a0037c83c01d00e0066832414e099049024011408804201400917007802000fa0710340184060011fe07802b810007f03881840ae05001b80c005e026fe07803981bc0cf066832418c0ae04701c409c02ffe05702000fe079030813c06e02f0130047f815c08003f81d80c204f01b80bc04c011bc03e010007903a01a00b0037e006602000d806102e01600a004d0220080019fc0f005702000fe07603881780a003e01800bc04dfa0f107402c010c084038010407e0378b0420018009e00ae04202000e206e028011007c030017809802800c004001620090037814006002f015808002200ce8070835419a0c904c8220091fc0f004001fc0f407603881b80d805001f00c2f81540a9047021810807f03881bf3813c090047821809e01186042010ed3830814409204302100fe07d03d810804401ec6e0da06102e80fe07d03d810bf81f40f6042011007803800a0030013c015c09004001c40d805002780dc05e0110044001fe0fd07a03b01cc0e406e03081780a2fe07c02040f0071020eee2d3830814405a02100e805e022008803fb01a00c2051024810c08402a0133f010c07c0037e021c0f8004c9063829813208e044021c0ac04ef807802000fe07903a01c40d806801c00dc06002fd7064829813208804380bc02200fd602d015808403a00f007000c004f606c030c12c086042015bfc1e60d806b835418c09602b78038418c09904b01e40ee07001bf0835419a0c905c02a41480990438130090028b803c0100071036013c05e011bf03f810007f03d01e40bc03e01bfc03c010007f03c81c40d0058028013c070037f807802000fe07903881a00b005001c00dc05fc20cd05c02a4148099048822010e028fe07802b810007f03c81d80e206802f00f806002f0135e01f008003c81a00ae05501c00debf83f01840a203e7e83d01d80e6072036c1aa0c205e02880f9e00e004001fc0e206803081540a004f0104001fa0f4076037017807d03dff03c01c00c2051024812008a04001c40d006002480bc04001197044015c090037014007c0300178098040011004548264124089005fb03781b00d20630218108056fe07e03c015c09004202000f806802480c0040011e006a024010007403081700b005502800c0040011002f883601920b804c825812808803881275010807902e01600aa04401a8030010005ae04802000e206c034013c06002f0130080023fe0c205c029812c0920450218108036,0x21ad2109208b20011f9e1da61cdb1bcf1b111aa019fc195818ce184417e0174916a5162815f9152e14b0144d13b6134612f012ce123411ce115210bb10300fe70f5a0eea0ebb0e8c0e1c0d780d080c980c420bdf0b6f0ad80a740a03096c08d5085807a7073606f7066d05e3057f04b4040f03d3037002cc021b019e0114007d0000)) else (if page < 29 then (0xff07803981c80d806b833c19a0c9063030815c0a204b02380e205602700bec0830814409e04e01080455fc1a80c20510278138054f0048022010007103401840a004d0240108050022010006002200a0025c028013209604401e40b2055e605b02b81520a7051024010c010c9061826412c08a04302100fe06102fdc01f80f006602000e20680308140061bb8c6e08bb803f81e00e9066032415208003881a00a002f008ff03f01f00f0073032418c0b605702a414e09904b021010007c03c81c40c2050018009bf81f00e606c035c18c0b604b01fc0ec06102f815bfc1b60cf066832418c08e0275e41f00f004001e40ec07103401600a004101f00e0060020fe07803981a00cd06302b811c07e03881840be04efe07c03c01ac0ae054829c10808003c01c40c2050018009be019c0ae04802000f007103601a004c020008f3030816c0ae054829c14409e04e0248114086003ec035c1a40cf06302580be056fe07802b812008d04282000e20680280130040011fc078033012008604001f00e20680248080023e00e0048023410a08003e81c40d006102c0140040011e606082f01700a9053824811408604201f80f80409703f815c07101800980176c0a204e024811408401b0012bf024811400a0030013a4152071034de01f008003c81a00ae03700ce082f01700b005002040f2071ff07e83d01820bc04f027012408a030817409b5501c00cc048022810006c03081700b005002680c0040011005554070033012008a03e81e40d806102c014009a0300100044015d00d806783341920880438123fc1fa0ec06e030417809e04e024811407cff07e83b01b80c105e02e01600a004e024811407cf0070024010007103401840b80580280080022008f004802000e206c028013c05e0110060022aa0534114084022009002800c0050022aa03c019809004501f40e206803081340400110050026aa03c019809004502000fe07102e013409202f008802a000da06082f01700af050027012408ab882b8120071028013c07c02f0088023fc1f20e806c035c1820b803c58419809003601700a004d01800800220058003f41e80ec05e01840ba04df007002000fe07103401840b00500278082000fd07d03d017806102e81378019807d03c818409a0490100017e01e00e004081c0083e00c2051027012408a03f81f40f6070030817c0b401cc205b028813c09c049022810c03600378030814409c04902280e005a01d008803c01cf006601840a2049f00570104063f80a905382100f8036bf03f810007f03701840ae04101bdc40d803c01d80c005e0240066602a414e08402600dba01aa0cf06683241320880247f03c015c09004001c40c205702800dc0600260087c03c010007903a01c40d8068030814007003000ccb815c07103580f806002f0135c415c06e01f00c005e02600773030c16c0ae054829c144086,0x20c81fd61f7d1f241e3f1ddc1d6c1cef1c711c4c1ba71a8e19ea198718c81824176616cf162b15c81524148d13dc133812e1127e12321203119f113c10a50fd70f090ea60e1c0d780cd40c4a0bca0b160a6209e40966090308780814078a072606b6066d05bc053f04a8046c043d03f40383031f02d6027301cf012b00c700630000) else (0x2e00f006502d815c0a7047021810808003881bc0d806102f8142f80fc04001fc0fa06c03301900b804201e008803c01c0057403581840b8058024811408803f81840be0360147e83e41820b005002640fa079f907403901c00d405382641100840300154091f00f004001e40e807103601a00b005002080d6020fc07c03dc1e00e006b82dc101600a9052026412008801b00b8050010fe07802b812007903881b00d003e0150098021f00f007002000fe07d03c81c40d006102e01600a00350107c038010007d03c81a00c205c02c0140082035008f403601700a205002641140880430210091600a2050022010c08403881840a2010b40430210069700af054828013209104380a0021600a0048822010e07103081440217007801fc0f207103601a005f3405c02d014009904b02200fa07402a80e006e0350125c0280132096044015406a01800ad841a807402e01600aa04400a7e03e01e00e006082f01700b00500200081f80e004001f40f206c03081700b005001a8083f01c008003e81c40c205802a80d4040011afc0e006a024812008a04202000e806102e01600aa050018008002200aaa80e006a024011408404001d00c205c02c01540a00300100044015e00e004081f40f3f00e005a02a414e08704202000f207403401800b005501e00d6d4132028ea05f82ac14e08abf05c029c14009904a022010c08400c7e83c41820bc05c028013207d00cde4120050018008002200c0047302d815c0a70430212e015209904480a00217c07e02000fa07402e00c7e01a808003e81e40d006102c015408803500ceb83541700a004c8250110087fe07002000fe07603701840bc05c02c00f80417f07002000c205e02e0160041fe0f107603a01820af038700240100079030815c09e02f0100044019ec0df06d83601ae0c604b015a7012008700e0040009f00d404001f40f206803081600aa04401c0053c41de0ae037de415c09002800f806002f013008002200eff07883041780b801f80dc05ffc08703f00138010e0600027c038010007d03c81a00c205502800dc0417e07f02000fe06e02f015c06e02fce05701fc0e206f0277f03e01e00e6064831816c09904b01c00c205ffe07803981c00cd064831815c08e04001e40e2068030013806e03001364830c1600a004401300210007f83f41e80d506082fc13c09c04902280f9fe0f005f02c015e0aa03800b802200f003fc035010007903401700b005502200dc06a014be03841ba0d504001f40e806c01e6b02d812e08be106c035c1aa0c906082fc1780af050027812809204502140a95c09003880c7f019c0ae03e01c40dfb00d0064828812408a0440218108048,0x1e761daa1ceb1c471be41b4d1ab61a4519c81931187317cf174516c81699162915b9155514a3143313cf134512ae1224113c106110250f5a0f380efc0e7f0e0f0dab0d620d190cc20c2b0bc80b310acd0a7709ed098a094108aa087b07f0078d075e072f06a5063405eb0554046f0419038102f7026001ef01c000f500c6007d0000))) else (if page < 32 then (if page < 31 then (0xbf05b02b80fe03fe7054829c1440920450212e01600a90518220051fc0f806b01e00c205fd706482e0140099044021c031d80dc0618230099820bc05c02c01400810388186e01600a9050025012408a04402140e206102880a3e01e00b404001e40e206802c01540a003500cd802bc1540a604701fc0e206f0175e40b0038010006402c0140047f03f41f00e607203241820bf05a02c015e0a50500270132092045021c10007c03c81c40d006102c0130080034c105e02e01600a004302100fc040d0061829410c08402655407c03c01820bc05c02b81520a7050022810007f03c01c40d0050008801fe016c08003c81d80e805802b80f80700370130066fc1700a705002641280880420062aa0240114084028011006a030010006402200a002fc02d010007903a01a00b004101a80900290007f83041780b805800fc06e02ffd07c03b01d00e407003241820b405782a414e0a204c824c10808003e01e40c205802a81400900350180090041fe0fd07603a81c80c206082e01640a9053828812c08604201f006dfe0fd07d03cc19e0c105d81f80f9f00f005702000fe07903a01c40b005001c00dc06002f0137e83e01e00ec07003581920c105802bc1540a604f0270132092046022811008704001fc0f207403881a00c2058028013006a020fe078039819a0c906302d015c08e04001e40e2068030813806e034018009bf41f00e607003081820b8054829c14409e04e024811408604081c40c0007f0074832415209004001c409a020008801ffc1cc0c206082fc1520a70510278138092045021800ff00f005a02000f207403881a00b005001c00d4060014f807803801820a9050826410a07c03081640aa0500140046bf044012008a04302100a0030010004401800a0027403601980c90630248114088042015409804588024011608402800c0040011006001240108055028012406a02f01200800220059004201540a004901a80c00480200088017a01820a904c821405155416809201a50010007f02080dc06a0300107f83f41820b805802bc141ae0d406482e01680a004e0264124088043821006be008003881b80d005002080f80780380180083b819e0ca06302380fe06102f813be01c008003f81e40d006102c015c0a00350106a02e0140099044021c0f206102c8152e20ce03f81c40c2050027811801d3605b01fc0f605f01b80d404c016ff07c83d01b00d706082e00f1a80b404e0254108054002df41e00b403e81d00e2068030814006e03500a7f83f41820be05c02c0141fe0f607483601ae0cf064830817c0af054828813c09c04902280fc056e006a03041520a004c82100b20550147c03801700a004c822010805902ac001fe0fa07b035c19e07e037cd413209002c81400600190088033e01e00e907002c01520a704e026412008804281f40b20550140080023b00b8050026411005501a8057a01700a90538288140092045022010e02e0140042e01520a004c821006802e0140042c014008b0440043a01700a90538288140092045022010e0360140043a01700b4054828814009204502200680280087f83e41820bc05b82c0140099,0x23c02384232e22e5229c223921fd219a20f6205f1fef1f8b1e241db41d6b1c761bd21b621abb1a3119c0185917811711165314b813c612d4124a119910e8102a0f830eec0e6e0de40d5a0d110cdf0c7b0c250b810aea0a7a09e3096608f50884082107cb073306dd05f8057b050b04a70436035102ee024a01da019e00fa00630000) else (0x14008003f41f20f406c03041700b0050026411008604202000c20350180047fc1bc0dc06d830c0f605aec06182300fa06102ee602d4828807402200f5a70bf05f01fc0fc06102a414e0a20490218108080038818406a02100f5f01f20d806a830c12808003e81b00a803cf006a03041520990147083241820b8054826412208802400a0021f00b404001e40e806802b80f007003701a80900293507e03e01e008003f81f40f207403881a00780380184001fe0f006082f81700b005002040f2070f007083041700b005002040fe0790387f83c01cc0c105f82a414e0a204e024810c070f807803981820bf054829c14409c04c825c12408604001fc0e807003400d7e01e00b6054829c13209704001fc0e80700340107841b00c905102481140880430210090010f807302d81520a7051026412e09004302000fe07903a01a0082010f8073030417e0a90538288132097048021810007f03c81d00d00350087c03c016808003f81e40e8071034014007803701a8053841820b8058028010c08404081e40e3920b80500264110086042015806c018afc0c3afe093ba008bf807802d010007903881a00aa05001a8066f00f806b02d810007f03c81d00d005601aee83501680950490210029e00e606d030417e0a9053828813809204301c31014809d04c822010bf20e106483041700a905002200f20490147083401920c105c02c01520a0048822010e0280087c83841920c1054826410e0490145a02000e804101f00f006e0350180090032014008c001fa0f806e03501780b405482940f8079fe05f82a414e09d043cd016807d02a80dc06a02400a6302fc14c09f04c822010ff00e805c02a41440a0045022010e0780140043601ae0c105c028813809904b822811008604280d8030006f804502140f00490088026e01100780240100071036014006002f0158044018008ee05802a814c08e043021005d0006082f01700b0050024010005001e00d406002000c8044018008d806a02e01680a70500270132088043cd016c0b404302100e803c01a80900297e0b0057829c1400910460220021a80b404e025412408a0420157501680a204f027012a0920420153981840c105f82ec1520a70510278138092045021800f4006082fc10007902080f006a0300104041d80e106683101180610267c03c010007d03c81c40d005802800e006a030fc07801f40e206803081540a00350187002e01600a9050022010e0710300144050010f006482e01600a905002200e00510140043c01d00b805482801100700140043f41f00f0064830415e0a9053828013208003a01c00b0035003fc03c01c00c105e02e01600a004081c00c3fa0f807803041700af054829c14008b04001d00e206902c014006a030f806482c014008803c0130021fc0f007303341920c605a02b811c08003f81e40e206803080dc06803001780980233405a01e40e804101e00d4048014fe05f82e816c0ae04f5a02000e804101e00dc06a0300178090040014,0x220d211a20c4207b202f1f471ebc1e731de91d451c931c081b8b1af41a02195e18d417fc1717166615e9156c1554153c1524149a140f13b9132212d9124f11ab113b1097100c0fc30f5f0f090e720db40d5e0cac0c490b700af30a750a0509a2093208810803079f0708068b05f4056a04fa042f03a502c0025d015100e000970000)) else (if page < 33 then (0x2e00fe07c03c01c00c10548280132090044021c10007f03881bc0d006102600a0043ac0b603f81e40effe0d506082a4140099044021c0c20280108046e00fe07c03c01700b0054822010e08003c01c40de06803080a3e01e00e006a83041680a2050026412008804382000fa07103401840a004901800835419a0c104e8266e00f807803801680ae054829c10e08003f81c40d00610280130092020b883e01d80e006c03541820bc05a02a414409e04e026412008704001f00d00610280124060020b883f81f00e006c03541820b4054828813c09c04c824010e08003401840a004901800830414209903881440935f8220090043814009203001057f0bc03fc1f00c105a02a41440a104c821c10007d0340184093780b003fc1f00e004001fc0fa07903401840a004901a8082200e0048021c0c005002480c00417105702400dc05001f00c005e020008803bfc1f80f907703b01c80cf06082f01680b0055028813809904382000fc07d03a01b007c03701a80c004802000a7c83c01d80e807303901c00d806783081820bc05c02c015c0aa0510284132092048022810007803881800a004901e00dc06a026002fe03300f80490228016e00fe078033815c08003881b00c20500186b22d384b81e00e0067030815c0a204001fc0e206c030817c0b005002100c004c020e0617107c83c01d00e006a83041700b605a02b813209004001f40e206102c014004c02400c8050021fc0fc05b02d015c0a204e021c10007d03881bc0cc06401200500097009703c015c08003f81c40a003701800bc04dfe0fa07603ac19e0c105e02c815409e04e0248115e00e0066024010007d03881a40c204d02480800230007f83e81e40ee07603ac1c00d606683041780b605a02c01540a2050826412408a030d802981100700330124090045021010007d03881840a00490100044009fe0f907803801820a904f0270132090044021c10007c03881a00c20490140083fc1f80f006082bc1540a9048021c10007c03881bc0d00500100044011600a6038019808003601840b8050026812404000c004de82e01600a9050024411008701400433016c0b402600e4033fc0f0070033815c08003881a00c205802800b8041700b0054828012e091044021c050010bf04d01fc0bf05a02000fe07d03081740ae03701a8090029f20f007403801aa0c606082e016c0b0057028814209904b023811008704001f40e206803081640920280130093f81f80f907803801aa0c105b02d015c0a2050826412c08e044021c10007d03881a00c20590248098049820b705802bc1540a604700ba2009904802200b20500240108060028011008002200e005001a000ff06082f017009003880c40217007802c01540a6048021c10007f03e81c40d00610280042bf83581840a204f02700ad5c07f03901c40de0640050018009fe0db06c035418c09604801580217107e038016c09c04b02000fe07d03601840b805602800dc06a0260100060028011005001ae209c02e00f004001d00a00465c0ae03f81c40b404201800bc04c02200e004401e00a0024c825c10c08403f81e40ef4107c02000f2068030815c070037f807003541a40c604c821810808003f81dc0d005f02c013406a0209904b821810805601b6c03041780b8058029c14009904a024011007903b8184042010b604801fc0f20770086a82e014009904a02200b2021f807803541980c206082f01700b4058029c1440a004e0264128092045022010c08003881a00c20500108047e01e00e006a83081820bc05c02d01600a7051028013809904a024811408804302000fa0710340140042011fd076035418608c0430210099ec0d50630264126086042015abf03c01240900450220100071034018409a04802100a00440200088028009f20f007003541820a9051028413208604202000e205502480d7f81f80f207703b01cc0e406102e81540a204902181097d05a01d007803701a8090029bb8b4e0c2051022c0b4042b883e41d80e006a830c142099046021810808003f81f40d80540280124078020,0x2e262d192cdd2c462b7a2a6e2a32294c281826fe26b5264f258124c2245123c6225f20b7206e1fe31ed41d911cb91c211b7d1ad919bf18d917da16f5164315c6157d14d9145c139d123610e910860fba0f490e8a0e310dc10d510c2a0bc60b070ab10a400968091f0854080b07a8064e04f40491042e0339026e01bd015901000000) else (if page < 34 then (0x16a42f80fc07803741aa0cd061828810007f03e81c40d005001a80c004401ec6a17c07e03681840ba04001fc0fa07403601980c804201e63506d030817407f03e81ec0cc06402d010af80f906c03541a40c404a02000fa06c03081500797c07c83d41ba0d504001f40d806101e7f836018609604302100ade00c806082a41320880147803841820b805802801020790380187e01b00b805a028013209604402000f207603a016007803801a8090033f00f006c03541820b805a0288140099044021010007403801a009203cf807803601aa0c105c02d01440a004c822010808003a01c00d003c00c7082e01600a9050024411008702880a0021f00f005a02000fa07903881a00b005001a80640293405a01f40f203701a8090029fe0e1060826410c08403c80e406bf80f807803841820a904c824011008704001c40d00490140043e01b00d506082a4140099048022010e08003e81a00500180087e03e01c20d806a83041700b00500248114081038ff83841b00d506082f01700b0050027012408a0307e03e01e00b805802a414808804382000fe07c03c81c40d005802800e00517809a03e016809904001f40f206801a80900333405a02540fa07901a80900337e0be03f01f00e106d03041780b8058028013808704001e00e205b02000f3f01f00f005a02000fe07d03c81c40d003701a80c0048014e106a833c19a0c40528132000fd076037017807903a80d7f81f20e106c03541840c105e02e01520a205002040f0071ba00a204f027004569813801cafc0920480042000ff07083601aa0c105f82801380920450182e00fc0780330100071034014002310066024812008702801240600200088022aa044012008a02800c005e02000c80464411e086042013c01f3408003e41c20d505f82e01680a9053829412e08604201e0078014e106082e01600a00430210102071030c001fe0e106c03541740a004f027012408a0307c83841b00d506082f01700b005002181080810388183841820b8058028010c08404081fc0e3f00b403e81e40d006102c00e006a02400a5801fc0f807803981c00d506302d813209603801600a0020ff078033c1820b8054828411008703800c4050011fe07b03c01c00d8067031813c096038015b5c1aa0b804c822010e03500a8016aa04441b00d5060826412c090045022010805002200d406002000880280113407002d816807403000f006a02400a4001fe0fd06a83081820b805802a414409e04e024811408803e01000510007f83f41d40e606a83081740a204f027012408a03e7f03041700b004382040e20610207f83901b00d706a833c18c0c105e02d81680aa0510278138096043815806e035bc03e010007903401840ae03701afc038010007f03c81a00c205702800d40417007803801600a0048822010e08003f81c40d00600280047f81f00e607003601ae0c605b025810007f03c81d80d006102c01580a00350105c01f80f005802b81440a0048822010e08003881a00c20500180042e00f006082f41700a9050024411008704001c40d006102800c0051fe0f807603541820b8058028013208703e01e00997007f03e01e00ee07003041520a004c822010e08003f81c40de0680308130050021008de01f00f007003581820b805a02b81520a0048822010e08003f81e40e206803081600a805002100e005002100c8043f81ec0e006f83681ae0c605c02dc15209904b024411008702f00dafc1780b003f81f00f007003041520a004c822010e08003c81a00c205802800a0042011bc03f81f00f007483801b00d706302d015209904b024411008704001e40e2068030817c0b00500107f03e01e00e006082a414009d04c822010e08003080a0042011,0x2a41294c288b27fe275926db2685262f25b224cd23e82303227921d52171210120361f6b1ec71e231d311c991c351b421a841a2e19ca190c18cd18a8187617de176d16e216621619154014c3142b137a12fd127311b41110108610160f210ea30dbd0d0b0c9b0b9c0b2b0aa109e208e3080a0731068d057303fe0326020c00cb0000) else (0xa404441b00ca064031c10c07b03c01a80d006002a014009c04b024810806e02f0088028010007b884001fe0e106c035419e0ba050027813809004302100d8060028012406002f0088023c015c09003881b00d005002780f805e0110044001fe0f907083601aa0c805f82f41740b8054828013c09c04302100fa075030012406be00c806082a41320800146e03601aa0c40498153fc1f20e807303841820a904c82181080400147803801900c105482640517807c03541700a004c822810c08404001fc0f2068030816007003500c7e03c010007d03a01c40d00610280134078030f0070033012008604202000fa06902480800237105a02400e805001e00dc06a0300100050022008,0x844071005f6055f044503ef03a6030f02b901d3013c00a50000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2188 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7048+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7048 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7048 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7048 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7048 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7048 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7048 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7048 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7048 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7048 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7048 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7048 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7048 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7048 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7048 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7048 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7048 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7048 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7048 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7048 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7048 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7048 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7048 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7048 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7048 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7048 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7048 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7048 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7048 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7048 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7048 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7048 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7048 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7048 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7048 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 12, refAt (2176+i.val) < 7048 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2188) : refAt (i) < 7048 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_17 : i < 1088
  · by_cases hp0_8 : i < 512
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hp15_16 : i < 1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7048, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2188) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7048, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2188
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d053c8204c0ec20e1900d28002c037601c3012f800a4111a00010166402c61d920ff3001d80d84106a02d307bd835cc1e6e081d01a4801040dfe00f5037e8087c0652047d037d80acc0d2a032b01c782cb40c9602f305d181b2c029e1097037581f640c5e07db03ee833f419a209ab01918314c105a0fc7023a810c41e860173053c80c6415360fc9040980c140d520fe3072e802fc0456007500584087e0652047d037d80acc0d2a032b016980e3c165a064b017982e8c0d96014f084b81bac0fb2062f03ed81f7419fa0cd104d580c8c18a6075b0416820741f8e04750481810c406c2021f051e8106c14be0a7901fd83f2410260cd904548221c022e0173054d82dba022f06fb01598192c037201c3012f834d416020793011582dea01eb00410194800ec1e6e047d037d81bfc05660ec9034a80cac1fe602d301c782cb40c9602f305d181b2c029e036106b98425c0dd60183010c8045c0372025f049f803d2059b0a9b03544045e06c20ff3001d80b4c1ae602f3079b811f406560329002083b240d2a06ff01c782cb40c960ba303658053c129a0183007b81bec043202b3084b81bac18a6082d040e83f1c106a0349023a81f6c1ef604310787805cc159e0a79018c82a6c1f920fe301c2403de0df6021903d580acc212e06eb076a809d402e6028d007ac2a6c111a06a88020c0ca40646032b001d83fcc05a60c53041680e3c165a081d07e3820d406c20349079b811f408ea02f305d182b2c12060d7303ee81f640fb60f7b021883b2401f600f700ff801040c9a063b031f818440c6e064103288193c1cfa07d1084b833240c8e09ab008b803d414de0a79040983e7c059a030f00b9803241c4a0a8300dc825540c8601a7022583a14072a0427061980cb4146d02cd8308818fc0c6e0e7d0664826ac08ea0431053c8204c1f3e047d032680b4c106a0361018c82a6c060a063d073a83f7c017e022b0489802c610de0385012b829fc016203fb004a8336411520bb6808bc18440c7e0323031b839f4199209ab086282e3c0e16063b023e819340652032b023a810c405a60361010f808740096041b053c805cc07f60813054d833641f3e063d045482e6a01eb0ec9031d819340422025f076f822341de1004b810f808740426021b020d8297c07f601b9066c808440f6e0b528020c00ec1e6e047d00ff803dc05a60ff3017982e8c071e0b2d007d80ca40646032b062981d6c103a0fc7041a80d8406920d7303ee81d0c0fb207db07bd810c41d92079b008b809dc0506004103e883d2418520cff06a4808340422026103a7824ac160a0cd105988336c212e102d007a822341c360a9b00b98032400960f44807ac29bc043e021b052f806e4024201730077803d40011004183cd800ec1e6e047d00ff80b4c1fe602f305d180e3c165a00fb019480c8c06560c5303ad820b4103a0fc7041a80d8406920d7303ec81f6c08620ec9034583964187206d1008a80cb406660d35084b83d0c02e6069f005b8093c01c206c7018c802fc0456086f002083ccc14f200b1010f802bc10260aaf004a81064115a04d105db40a0e0d9e0f4906de409de0e8607d903ed830fc0d7a066903188402c0d9901ff816080ad40e05011783cd80b4c05e60ba301c782cb401f60329019180cac103a0fc7023e8314c0fba074303ec81f6c08620361072b803e402de011507a4830a419fe0d49010880984000e0ce303a782a4c0372031905828297c19a204a70598840b4111a0fb2808ac1e6c0eb6068b072c830e40da2032d069a81a7c049e0b80807cc1f641f620d2a807bc00ec05a60ff3017982e8c071e0b2d007d80ca406560c530416820d406c2081d01a483cdc08fa047506b983dec08620ec9015d803dc00de064d031d819040ca2021900c18425c0c8e00f900b6805cc159e0319054d83f741fbe0384807cc0aec1dd9006f817982e8c165a00fb0037803e201f7015900a68190201ef0ec907f9800ec05a6036106b98314c1e6e047d01c782cb406560329007b80aec0a1e07cf0416820d4103a0349017982e8c01f2064d031d819040ca2021903d58060c1a4e027503cc81e54051a038504378256a01f302bb03e781d6c103a0fc703a181e6c1bde0e55049a80804041a0f0f0011832341a020d3500048331c187200f503d98060c01de0120807bc0aec0f9e02f305d18385c00de064d031d8190402de0183076a401be05e60ba3070b80aec1bea0e5500b781b3200770ff3041a80d8421e602cd0167833dc2212042f01948443c0a1a0fd9085b842c41aaa10b306a9820ec1a1a02bd001d8392c098a04af0885400ee21e602cf016684424221e050d019480d84106a0cf708588354c1fe6042f07ec83554216e10b3041d83434057a0b450685832c41aee0b3901bc81f3c1d7a0cd500ab81e6c1d920ee5016880b5422260d65046582d9c08aa0d310221803e40ffe08010309818541fa60ce5005e800ec008a0051059e826bc001a006f05f88275c01ee00fb05e7835fa00770d3106858055c0f360c23062a802dc01ca09af0006801bc007600af04eb812cc01ee00fb06c6403e621e602cf016680d841d7a02d50168833dc19aa0157041a83fcc2212042f01948443c1fb20d55085b842cc10760d0d03e7842c41aa602bd0658814341672037906bb8444c1aca079b041b820e41636111500ff8123c0afe01df05b38110c0ada045502b9810e411960d3102ac8156c0af20ec90772844440b060b450685829540a8e0543029c8152c0b2a082702cb815d40b1608db02ce8157c0a42051902aa816040a7e053506c78204c0c3207f503fc8188c0a3e055701ee8045c01f20e2b0790812c4074603a101a18251c082204130200816240a9e058f013b814cc0a9a056502b180a0c06360051008a40c6e0a4a052f02b5815140a56031b054f8145201f30d7f0682803e4068e047301d240e861c560f21025880e8408ee049d07898133c10a5011783fc834c40eae0d0d03e78055c0f360dcf061183154192201170093809fc01ca0123013b8445c1bb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x289014680a140c8e0ef1057c82284024600bf0437804c404960643025e83c6200170329019180cac00760ff301698314c0eb6038f0596820741f8e083501b080d241e6e047d017982e8c1ae607dd03ec81f6c1ef604310764801040d2a06670317833f40d9606fb032581bfc19a2014f01598425c135606eb007a81bf4043e00b1008b805e4030a) (ReplayFast.packedGroup 0 0x4183d5811f40c9a0219015d81f3c01f602d3076a8349c04ea016703ca83a140516))))
def a0 : List (Nat × Nat) := [(5,0x1fc0f006082a414209904302140c2028), (29,0x1e00c806082a4132028), (32,0x3fc1f80f007483801b00cc064830817c0b0054829014409e04e026412409004501f40e2068030817009a035014008002000c), (37,0x70307e83c01d20e006c035c1aa0c906203081520a204a02000fe07903a81c40c2058028013406a020), (55,0x7c03c01d20e006a83101600a9053826411a08804281f40e206803080a0040011), (123,0x3f01f00f0070035417009904a02200fe07d03801b00d006102e014006a020), (124,0x7c03c019809004282000f00710340124040011), (125,0xcc04801c40c2051), (138,0x3f81f00f006602d01520a7048023410a08003c81c40d00580280130040011), (139,0xf807803801520a704801fc0e006803081700b005001a8080018007), (255,0xfe07c02040e2061), (315,0x3e01e00cc048022010a08003c01c40d006102400a0040011), (321,0xfc07803a41980c9054824010c08003e01c4040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf08005c0d84106a003b016983dec1fe60431076481f6c0fb207dd06b980bcc1e6e081d01c78314c15960ba3023a811e408fa034907e382cb4105a075b000580c7c062a000f034a81bec0c9600c9002081bcc21b606ff07f48014c0dfa0503062b810fc071210cd01ac83f8a00a706fb041a80d840f56021907f2823d40f2e0c7b05be83f8c01be0303012c82eba0083062f067e833441356064b037d81b2c05a6043101b080c54063e083500a7805cc00d20041037e803dc01ea06ff07c683ca4022e06eb052f80bec060604a707c7839720083017304a680ae4127e0183012f837ec0bca0b248007c002c00760ff301698314c105a081d01c783f1c106a036101a483cdc08fa0d7303ec81f6c1ef6043107648010400a6000f072381bd40e020043886d8370c18ad000f817980d8405a60431018f80c5400860c5303ad820b4071e0b2d040e83f1c08fa047505d182b2c0fb207db041a8003c00ea063b03248193c21b60503021f81944071210cd07ee401d606c20431016980bcc1746081d01c783f1c165a0c53041681d6c063e031500218003c08fa083503cd801d4202a006700278326c070e035900988315c0d9e0705035681f4402a20dfe8098c1b240df206a703e8822ac1bfd0075817980d8405a60431018f80c5400860c53041680e3c165a047505d181f640fb608350141800440a060c5701c4816f40b8a0359040c831741d0e033e8029c01041fe602f301b0800ec05a60431000580c7c062a0043062981d6c105a038f0596820741f8e083501a483cdc08fa047505d1835cc0fb207db07bd83b240f9e095d00078014c0c76064900648086421b6065107ee823d40f320fdf01ae80c0c1de2064700f2805a4163d005381b0810c405a602f305d182074071e0fc705968314c105a075b018f80c540086083504ae8003c08fa047503ee81f640fb6079b00298405400ce004f002480e1c06b20819062e804c400ea015701f880544028a0b730361401d60fb207db08738322c00e9013184ae81b24115610108029c1e6c06c20431016980bcc1746081d01c783f1c165a0c53041681d6c063e03150021820d412ba000f03e7811f40e8607d903ed8004400a6015701f880544028a03bf034581b0c0f5600c9010c80e5407320c5d036380e2415760169028180974163e006f086d81b4200df022905b880a4c02c5005383cd824c4040202610680834d4191a0b05049f83cd2002307d903ed818b4187606c9066883d241355000f823e81f640fb60835037a830fc0c62064d03668436c19a2079b00a8830a40e0609ab05e2808041e920f6300138019c001e0011047a81b6c18ba034b0025c0f8c126d004187f980bcc06c2003b0169810c40016031f018a8010c18a6082d01c782cb4103a0fc7041a80d241e6e047d023c811d417460acb06b981f740fb207db07bd83b241ee60f710020805cc00de0053031d843140c7e063703208193c1ede00c905d981f44043e070b0328803d40096006b080c80e0c070e0b63053f831741d0a011581fc82aba009702d3021880d84062a0173041a83dcc063e047d023a8425c0c8e0303002583f7c1fba03868029c0b4c05e6043101b080c5402e608350629820b41ee6038f0596820741f8e047d023c811d417460acb03ee81f640fb6101301418087c022a0c29067f8084404c200530122831ac14be01b9007ac172c18ad006f801d80b4c1fe602f3021880d8400160315041a83dec1ae60ba3079b811f4103a034901c783f1c165a0c53041681f640fb60f710020805cc1ee60ec903e7801bc0c76064103d5824fc043210e700c18097c051a0ef50024809d418ae0b248037c00ec05a60ff30179810c406c2000b018a820d41ef60d7305d183cdc08fa081d01a480e3c1f8e0b2d0629820b40fb207db07b88010402e60f73018f8010c08ea07dd07648404c0f36006f057e8172c0bc20261047a824fc06b20819062e801d61d0e0b228020c3dcc05e607dd03ec81f6c1d92064d0809803d200170ff3001d80b4c071e0b2d040e83f1c106a036101a483cdc08fa0475017982e8c0fba07d903ed83dec0656032301948002c0de6062d032481bd4187606c90668826ac1e920ecd07a581bda0017003b07f980b4c18a6082d079b811f408f20475056581f7406c2083507bd8002c008206fb007b80ae400e900f7810f81bf200eb07d90020818bc0fb607dd01b0820d4007602d307bd833f419a209ab07f980e3c165a064b017982e8c0d96014f079b811f40df6081d01a4811d41f8e000b07f383b240d2a0329019180cac18a6075b0416811e41ae60183010c801d409ee038503cb8031c0ba60eeb0304834d402ce01c3012781bac037a024b054d834840c0e08f9072e401d600760f37023e801040df60ec9034a808640b0602d307f980bcc174606cb00c1815b40f56094d02cd80e3c165a064b00a78157c0fb2062f03ed81f7406c2083507bd833f419a209ab040e80d2408ea0fc7000583f9c0a92032902bb80cac0a5a03230290816340ab20c5303ad814941ae605790481810c40ad6051b063c816040a8a053f029a8165401ee0ed5013a8165c1e1e016f00b3805cc0512028d013f80a140aca055302b381bac0a56031900de834d402460a43054d80c140f2e079302a181aa41cba052702a5814dc14aa00bf003a83a3c04960531028e800a4097a074d02c483c640a9e055d036c80fdc12a6013101df815f4084a0563028b401060016032b001d83fcc05a60c53041680e3c165a0f37023e811e408ea02f305d182b2c0fba0361041a83dec0082021f032780a0c05820700810fc29a409ee0a1a807ac193401f202768020c00ec05a60ff3017982e8c071e0b2d007d8002c0652032301958314c0eb6082d040e83f1c106a036101a483cdc08fa0479023a835cc0fba07d903ed83dec08620ec903e780aec00de064d031d818fc0c2206370320808641cfa0cc904d583d1c00820a69027b80e14206200c7030482bf411be021103038228401630d21027a401060c8201830764801040c75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5303f281fe41a3e086304308349c19b2018b00c1821b4075a03e106b282f341b5e0d7e8029c342421ea004185388059c1aca03e106964003e06820ec90772811f41aaa0219067b81f3c1a120159015d81e6c184a02610108811d408fe043101698354c212e086f06bf8342c149e033706bb807941a4608b506b28005c072a0deb05e98069c02de) (ReplayFast.packedGroup 1 0x8bc2a6c1a15007581c5833dc0f9e0d0900ac80aec0f360c250108811f41aaa047f021881ff40612))))
def a1 : List (Nat × Nat) := [(5,0x3c01820a904c821810a028), (7,0x1fc0f007483801aa0cd06482c01520a704c824010c08403e80a0040011), (8,0x1e00e907003301920a9048021810a0800388180040011), (32,0x5801c00d5066832418608604202000fa079030815c0a0020), (33,0xfd07c03841b00d506082f01700b0050027012408a04081e00e2060), (37,0x3b81c20d7067832411c04e), (41,0xb003fc1c00d806a83341920c304b021810808003e81e40a0020), (55,0x15607e03e01ac08003f81f40f207403781b00b005702300f0070016), (58,0x1fe0f007483801aa0cd06482f01600a9052028814209904a821810807d03a00f0040011), (88,0x8003fc1f40f605f01f80c205f), (122,0xfd07083041700b005002640c2019), (123,0x7f83c01d80e607203541840c105e02880f8070), (138,0xd706a834c1820bf057827012408a), (139,0x1ae0d505c0264128088043021006c018), (152,0x3f81f00f0070033016c09004001e40e20680300160070030), (271,0x3fc1fa0ec07303901aa0c206082f014407c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd100f182f82026f0ec901b083fcc007602d302188002c19ee0ee5041a83dec064e0a2101948342402b2047f023e835540582038b000083434088a00750431820ec0f360325019180cac06920d1f03f2838f41086083f06a9804dc17a60d6505b68365c04c204210253821bc1a16032d019b8090e1a460d76809bc210c1a120cf70160810c4076a016f04b3831841892041f010880c241ce60a82803ac1ff410020a8f07e78107a001f03b5060b80f4c0bae084105484000600160361041a800ec05a60f7b01938288419ee03290684805640f360325019583b241dca0ff3021881f3c057607ab000780d141222094904158209c1046076f040f801d404860d5500ec8086419f2035d069881d5c0306000103fa81fec0c2e0d3701c882e44041a01cd009380a14122e01fd00de833d41a6a027d03e3801f40ece013703d0832ba0733018303ab808640f5602bb03e7805640f360ed5059b808fc04fe0adb0611834d40e8e0ddc8000c34241a6201830510810c40fca033f030983f4c151e017306998000c000209ae81aec10c419ee01d9067c80ca41a1202bb03e780c9c1442015903cd80c8c06560ee501c58382c1aca0dd1013b822dc1aa6035d03f281fe4071e044506b5835440bf20afb06bb40e3e19ee0d09015d81e6c0f9e08b706a983b94043207ab00ac83b54166e023f00b3805cc05160289056d835fc03fa0da900de80bd4153601eb062383bfa06bb07fd040082a3c02e60ed502228178c083d027781c58097405e607e48121c0d84106a0ff3001d80b4c1ef6000b000780d1412220949040f801d410460827041583b241dca07ab067b80ca41a1202bb03e780c9c1442015903cd80cac1b9e027706988440c0eae018301ae8086404820243059282c9c1daa01c300e3838a40bd20d01069a82844198d035d8218833e406520d0906988060c064e0a2103ab833dc057607cf00ac81e6c064a032b05f980cfc0fea07f900b280d1e03860e29079e405961a120d3100c1833dc057607cf00ac81e6c086201bd00dc805941afe0ca906a9822dc034e0d6501ca80eec07ba039100f382e440687020d00fe40cfe14420d3103ab83424086207e5040581ff41002061307e982a3c089a033f00e1838a41e81033f8218806e4112a005506568107a04ef0cf7019483424057607cf01938288402b2079b0195810c405a6038b013b8076404820cf901dd8382c10b20d6504648354c09f20303076a8097405e60df08181c1284088a0dc4813bc0e2c0f560cf7019483424057607cf0193828840f36032b021880b4c06c202d1013b8194c05e6030301dd8382c10b20d65045b8354c1952031b8451835fa0607043101948342405e6080103fe81eac19ee02bb03e780c9c14420159019580444201201b9020d80bee0512091e8179c20040ffa018b048e40b4619ee0d09015d81f3c02b2079b02188097405a20d65045b8354c19520c5f06bf8247c032f0197056040b4602b20e0b01f08044c02220d2f00dc80b3603860c22813bc0e2c0f560cf7019483424057607cf01938288402b2079b0195810c405a6036103f2837c4107e0ffb008884024078201b9013b80f84051201fd06b28247c03c60052803ac1dbc104608270415833dc06520d09015d81f3c064e0a2100ac81e6c064a032b076483b94086201fb01038084404c2028b016880e2c059a0d55086b801d4151e0d53016a81f9404ba01bd00dc82cdc02ca016f0222835fc07760d6b01cd817e40bd60afb064b80cfa05ab0cf907fd805bc037102d1867b81e6c1a120159015d81f3c03f60201068080844041a0ec9077281eac1b9e0d3103ab8060c19fe0b9104ed806e4208a074903b4832341cf102cd83d5833dc06520d09015d80c9c1442015903cd810c4071602cd010c80b440316017f07fd80974221a07e48168c1f3c03f6028b0693809f4123e04ff0167c11141b2902cd81c5833dc06520d09015d81f3c064e0a2103cd8056403f6028b03d5810c417e60f97013b81ff4100210f88141c43dc083d0277821882fcc05160211067b80ca41a1202bb03e780c9c1442015903cd80cac04ee080d031180974037a01b9048f8059418be0bd106bf8354c096e04b50256822dc1d7e085308038122c1ac902778145833dc1a1202bb03e78288402b2043103f2837c41ff6100100b1c247c00a70c5f06a94003e00160cf7019483424057607cf01b0820d4007602d307bd80c9c1442015903cd80cac1d920ee506e783fcc0862047f023e830941aaa020101068084404c20d01012282a3c001e0d3103ab8060c1e920cff05c8841140e920df306ee801060cb607e48007c00ec05a60ff3021880d841d92000b077280ca41a120cf7015d811fc08fa0d5503e7820d41ef603270510805640f360c25013080914151e032b010083404043202110103811e40f56032506e78003c0692082b041381dbc00ea0d530029801040fca0617012e8349c037a01b902228059402de0d6b06bf833fc1cf20a9b03a383e9a00a70ee5010c81eac19ee0329068480aec06560431017a80c2401360bfd00298031c1a160d81064b809da00eb076f0415810c41dca0d0906aa80984048a0a8f010c80a2c0422020703d58373c022e02f50184802740ed60075031180974037a027d0812806941b9a10c6803ac20a410560d0903f283fec1ce601bc8007c00ec05a60ff3021880d841d92000b077280ca41a120cf7015d811fc08fa0d5503e7820d41ef603270510805640f360c25013080914151e02190108811e40f56032b01a08003c00ea004100b181f941a3e083b013b401d619ee07cf01938288406520d0900ac80aec0f360c250108811f41aaa047f0195810c4106a0309003a8014c105e083b03f2809de1a4e025d80c58060c1ad5024580b9824fa02c7038b023f81eac05760863043083e5c1a4e0cd900c58106410ca041e8020c0e2c1aaa0d0902188014c061e01630020835fa02c70843042883b941aaa02190684810c415360d0b074e823ac0952041a808bc35541a12109704378045c1afd) (ReplayFast.packedGroup 3 0xe6e1aaa0d09084b821bc1afe0db1053d8342c1026035b01ab8221a06bb0d550684833dc05820d31053781f441a1a083b01b0805bc208a0a8305808061c203a042107298129c1de9013787e982a3c000609ae8007c002c06520d09067b800ec08fa0d550160811e408ea047f00008343410760361041a80b4c1ef60327051080564064a0323019583b241dca0ff3021880e2c088a0863003a804dc1052082301a08003c0fea07f90311835ac124a03e106b2835441aee027d81a780d4c06fa0a1e8007c343410c6044501c5820ec19ee0a2103cd810c40fca0e3d00078213c107e100f06a982f4c0fa2075706a28359419f6))
def a2 : List (Nat × Nat) := [(0,0x7803041520a104c82180fa028), (7,0xf007483341820a9050826410c028), (32,0x1440920450218108023), (41,0xf907a03a01b00b804302100fc078), (58,0xf807803701b00d506202e0168099049822010007903881a00a0035), (139,0x2f00f8070035417009904a022010c08404001fc0e806802800d4040018), (155,0x6c02e0132093045022010c0840088028012006), (177,0x5f01f20e806c035417008604202000fc07d03c01b00b803c), (178,0xb003e41e00e807003541980ca064830413208e044021810807d03c0120040011), (203,0x17d07002000c205c02b814009e020), (289,0xf0057024010c08404001c40d00500278098040011), (290,0x17807c02000fa079034018406a019), (302,0x3b019a0c904581f40c205d), (315,0x7603601aa0cd064830814408604201f40c205d), (318,0xfd07603981c80dc06103041780b005782a814c0a205082380f802e), (321,0x2f80f907a83601aa0d2062025010007d03601840a803c), (358,0x5841200710268080022008), (359,0x10007e83d01d80d506682f00fa07b), (360,0x1f20f007603a01c00d506683241820b804c824011608804302100fa07803480f0040011), (362,0x2c00ec07403801b00c3046022010007d03c81840a0020), (377,0x3601aa0c404981f40c205d), (381,0x16107c83d41aa08003e81b00b803c), (385,0x8003fc1fa0f907603981c80d506683081780a2), (397,0x73035819c0c7061021810804f), (415,0xfc07003541980c906102e014409c04c8240114088043021010006c02e0140060020), (417,0xa683c010007103701b00a0030), (419,0x161066024011608403601700a004d018008002200c), (430,0x1780b005301f00f007303801b00d5069033018c0c406082a414e099049022810c08403e01a00a004901a8080018009), (455,0x7e03c01c00d506503041700b405802a814e099047022010c08403e81e40d205c0278090040011), (460,0x7e038016809004582100fa07903881a40c204d01a8090040011), (461,0x2f00fa07c03801b00d506783181860bc055029c13c09c04b024811408604202000fe074034014006a020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d07ac8312a07370cf703e8820040ffe0d090160810c411920d6501ae835fc072a100d0215808b4034e0ca1012440d7604520a3f054940d5e06c204310686804d41a1202d30547805cc100207fd067b80b041442015903cd83b940716044507058301c083e0d6507ab816fc1ae20d76809ac2fcc1aa9007581b0820d4007602d3000780d14103e082b04a482444001600010686820ec1ef603270510833dc06520d0900ac81e6c064a0323019583b241dca0dcf07f9810c40a7e0535003a8203c0fea07f9031180d5c0ab20d3103e881d5c18920cff0100808341a060d3506ee82cbc0e8e0749069b8148c0242012500bc80614218e10030385804d41aa6021f027b82e741ada0331042c80cf4146a0d77044c8360c063203dd022d83a22026b0d0d041580ca41a1201870603835540aa6052b01938288419ee079b01958312404020cf50154809840aae081f041d8056405a6051b0218831e40b020361084b835fc06ba0899009a80e8416ea03d9052380e6a07b3040701fd80c64084603dd01e9c21541439039b81948343410560d0900c38301c065603270510805641aaa109706bf805f4083a039b01848215c085103a1825381054022d039b81948343410560d0900c38301c065603270510805641aaa109706bf805f40a3e081f0411820ec0b260b750713810740822037d01848214c1ba60429021581334045a088e81aec355419ee079b0100833d404c2015901ca82164073e0d6506a8804cc02320d77019680ccc1a16088d01158279c18e90357831181fe41a1a083b0510833dc1a12015903cd80e2c088a03d304608301c07c207d10624835541aca020101078084414e20d5105cf835fc1aee0ddd019882cbc043e0c0106a980e7c033e01e3045b8036e023e013c803ac343414420cf70684805640f360ee5021880b4c06c20075069881f440eae0c49067f80804041a02110130834041a6a013707be81f94107a0843041f833e4208a0c0901ae401d61a1a083b068483b9419ee043101c581114180e0d55003a81f941c7a083f067c8354c0782016f01f0838941ac9000f8005800041a1a083b01b0820d4007602d307bd80c9c14420cf701948342402b2079b019583b241dca0ff30218811fc08ea0479023e835540582000f069881f440eae0c4907a48352419fe020d010880aa40e9e0a6f01ab820ac1046076f01a08036c0fea07f9031183774043e074906a980484024a109700c3805e4030a0d7f01cd82dd41c4e037d06e980e8419b203a501fd8219c0756041d0184810a207430d5303a7833dc0f360dcf03db8133410b60fad067d8004c1aca011b01ca80f74199e01a7014cc033c0531039b83a7809841aaa0cf7051081e6c1b9e04a70525821bc0f6e0d0b0125833ec0026011b066780c460f46077105a84092e206a0d76806dc355406520d09019580c9c14420cf700ac80b041a62079b06248084414de026101068081c19fe075703e8815641a1a0325019183b241dca0dcf028d810c40b020535009b81f940cb60843041f80e6c0aa60a2701fb80e8410820557041f8154410860563041e814cc0aca03290684835540582059b02c6815e41a1a083b02c98157c0aee0327029080cac0a5a0325019183b940862056b063c815140a7e056f04a5838f4084202f5018880c240b320d5302538148c0a560529045e8425c1ce6058304378159c1afe0a7b06d8833c40ae2054106858204c045a03d701ec80f6c06c60b4102c38092c0a3e055b02a480d540a76009d006d814e40837054b028b40e6e1a620d550686820ec1a12016f082282a0c16020187080e838f41aa50357801d8002c19ee0361041a80b4c1ef60327051081e6c06520d09023e835540582032b0007834c41a92074f023f8312404c202110106833fc1e92075703e8811d400020d0d041d805641d920ee506e783fcc0862034901cd8347c026e07e5041e8196c1086083f01ae80e84001e0329000580d84106a003b016983dec064e0a21067b8342402b200010686820ec0692039b068f83fcc0862047d06aa80b0406560d3107a4811fc19fe079b06a481d3c026e07e5041e83b241dca047503ab83124041a021101308210c107e035d047680fdc0aa60325046c820cc109e0ec702a4821040aae055102b18196c0eea0a6f02b281f440ab2059b02c6815e40b26055f02bb814840a5a032306e7815ac0a360c7902c0815140a7e053502b78252c1c7a0421017a80c440612059906a98129c0a46052b073c814a41ce608bd084b8160c10de0b5102b88159c1b620cf102a08342c0f4a022d01ec80f6c149e033701ab8152c0b0e051f02ad814e40a62053d028b40e6e0016003b023e8355406520d09019580d84106a02d307bd80c9c14420cf700ac80b04001e0d3103cd811fc1892021105378083404020cff06a483d240eae07d102ac811e408ea000106868164c1d920ee5028d83fcc08620c7902c0814fc0a6a085f01cd8203c0fea07f90311837741a06051f02ab82e6414960b2f03a381d240a560553029180484024a018701d280eac08220d530209c13dc1529041182a880ca41a12018702b7816140aca0d5501608166c0b1a0579041d8157c0aee0327029080cac0a5a032302b580d840a8a08bd084b8159c1afe03fb02b181074061205290214810ac1492022d0433821a4097201a702cc8161c0b220e23029e8150c1d7e0571023180e0406fa0333009a8152c0a9205310200c156c0a2103a586aa834341a120419021080fec10d60d7f05288425c074704f706a940e6e0016003b023e8355406520d09019580d84106a02d307bd80c9c14420cf700ac80b04001e0d3103cd811fc189202110537835240e9e02610106833fc1e92075703e8811d400020d0d076483b941b9e0ff30218804dc0fca083d032d8210c107e035d051380fdc073603a18225806e40242017303a4839e207370843041e8209406520d09067b8355405820d0d041d80c940646032b01b08252c0842030902538134c07360d530729843d402ce0ef481cdc20fc0735) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3578007800ec05a60ff302188002c19ee0361000083434026a0329068480b0400ea01d9067c820d4068a081f03b7820ac1222083b07bd80c9c1442015903cd80cac1d920ee503f282adc0ffe0a8f0064805cc06ae0d31069b81f440eae0391068b8378c030e0c0706378129c07360d53010f813dc10960d6d01988215c10b2033d07aa835dc201a) (ReplayFast.packedGroup 0 0x1cdc0e7c1afd))))
def a3 : List (Nat × Nat) := [(7,0x7803a41820a9050826410c028), (58,0xf006082a414209904302000d0028), (109,0x29c0ce06681b80bc05d028013c09a046), (154,0xfd07403601aa0c105c0218108078), (293,0xc105b82c01540a6047021810802e), (332,0x17e07f02000fe07a037017807602f), (392,0xb881b007603501800bc022005), (427,0x7803041520a104c822810c028), (430,0x7c038010007f03c81d00c205802b8134070020), (461,0x1920c704302100ac047), (465,0x2020fd060821810807e), (466,0x1f00f407983801b80d806a831018208604202000f806802a014006a020), (489,0x3ec1e40ef072030814e0a2), (512,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01cc0e5072038c1c40e006f83701b60da06c83501a60d0066032c1940c8063831004e), (521,0x1fe0fd07a03981c80dc061030414407c), (525,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40df06e036c1b40d906b83501a60d0066032c1940c80638310040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a5022ac104c07420bbe8209c03241c0d03a581b080b4c08620d4103f281d5c106a0cf7023e835541a1a083b0723811fc1892026103e88028c14660d7f01d28104c00da0c9b004b4104e0fe607f5067b81f44116e041306b28026607ce02ec804bc35541c8e02610051828cc1afe021b01098185c0ff607f70402820340552020906e7801b400d2038705df829741f06102101828342c11220b010059806d4012e0099004880a5c053609db00f281f0c03c301e104f94104e0eae0cf7023f831240422020d010081f4408fa0d5500dc822dc1e920c2300b7835941bba039503a482f4c024103a58686811f41aaa0c6b023c811d4030e041301b080b4c08fe047d041a833dc1aaa0d0d041d8391c18920261021c810c41a8207e506e7805e41006018508638400c0e160187010e831ac0fe607f501548082c04020475021380bb407ce03af06b280e94033e01e307128336417320239026c81136099a029e821cc355400d201b705df810be20420b008213c35541c8e00a30519835fc18460d0305df8297420420d0b058083ccc03660387006a81096052e029b03e18078418e9030781b0820d40002000b067b800ec08fa0d55002e8343410760e47023f80b4c1fe6043106a083b241dca0f7b0698841d4071604450431835ac0fca0e3b042183a4c12ce0f7506a980f8410520d6501a482db403c60205013082a8c10de0d0b019680cdc1aee0149852d8302a00bb0361001d80b4c1fe6043100008350400160cf7041a83dec1d920307068481044031a005d01f88054402920f070740401761a120ee5023e8355404320cf7015b81f3c08fe02d3041a80d84184a005d01308315c087e05d300638108c186a08df00c7c40841aa5018d841a83dec0f32079503cd835dc1e0e0a2103f28308407de082d04148238c127a08f4802ec34241dca047d06aa808640f560cf7015b81f3c08f2047f01b080b4c08620d41041a830941a4e026101458110c031e018d013d8108c1aa6007503f2801741e0d0075841e801d200bb07e5002e8200c218d042386848355409fa090706bf8438c1575005d816981f940fea07f306a38185c0eae047d06aa80adc0f9e0c2501548098404020219023f8373c06c2086f06e68342c114e041d00f28004c1a92005903b280174186a0c7f081080a5a083b07f703fa820d41aee032d012540c1e0076047d023f80d8405a60ff30218800041a820ec9000583b9419ee083507bd80c1c0822014d00c1810740bfe0c56820ec3554043207ab067b80adc0f9e0b37069380a340f32079b012282884186a0c2101d0820b41ecd041186988357c1aae03e901abc3d940fc903078005800ec08fa0d55067b80adc0f9e047f01b080b4c1fe604310000835041d920ee5041a83dec067a0f07051083b9c0fca0e9300c180d5c1076030700fd81e640f2a0c9b06bb8354c12da0b6d06b240c1e10760d55010c810c41a82026101458091416b60bbf018a80bbc07420d53064d813dc1e3605bb052b80ddc1562030703b1810ec08b20ffc81d0c0e841aa90357841a80004007602d3076480d841fe60f7b0005811fc08fa033d0218835041e0e07e507498060c19ee0ee7077283554043207ab015b81f3c166e0d27014681e640f2a0245076b835dc062a0827017a8293c1e3a0d0a819ec3b941aaa0219067b80adc0862079b06f7809840516024505df80cf400da0357041d8326c1aa603a18437840841a160b01052e8059c1afd033d821883b941aaa0cf7015b81e6c1bde0261012280c5405ea028b01058081c02b20219019e80d5c10760c9b06a98425c10de0fd681abc355419ee02b703e782cdc1dae01830417820b41a620ffb013b40cf61dca0d55010c81eac19ee02b703e78031c01be08df055d8222c1afe00a9008cc29741a15007584288210c001f04a902104000600160cf701b0820d4007602d307bd83fcc08620ec9019580c9c064603250194828841a12079b00ac800041a1a083b000780d141222094904158208c0ede081f009a80b0400ea01d9067c80d5c0fea07f9009e834c41a6e07d103ab80e4402320d53010f80cf4173a0331042c8112c1aee08990090833ec07ba01cd0463404660722083507bd828841a620757067b81f440ff207f5068480b0402b2079b008c80484116e020d00e68359403fa01bd01d08079c1e550119869883424030a0119086340cf61fe6032b01948002c1a120361041a800ec05a60f7b01938288419ee0159000083434001e03450415810c4026a02c1003a81e6c12220949040f8076406ae07f9009e834c40fa20757069b80e44073e07f5067c820ec1d920ee5010f813dc173a0d6d019882164067a10cd051a8342c1aee0899005f833ec1eb203dd022d835fc1d120167011783d841779011986e78203c1a120d3100bc82654131a098904ce820d41ef61003038580e440ff207f50686820ec14420cf700ac81e6c02320d6501d081044043e04f705ce8286c09d603dc8208c288402320d65067b834c40fa207f903fa8342405820d0d041d805640f360ee501d4807f416b201e500f38374c044a0d7701ee80df406ea032d01998069c14360d0b0134802fc0126029b0151802d20753075703e88185c0ff2080d03fa80b0402b2079b01008081c041a02110154833d41a6a0c230092837740e8e03a9054181d9c034e09b501ee825f403ce098304d081e8c16a207c903ce82d1c169d03a98160805640f36023f011d808f40366009b044581e8c1342098304be826d4114e0297014d807740faa0b4e81d0c3434107603a9042c8087c07410119869881d5c19ee07d1068480b0402b2079b07728354411920c4106bb808fc047a0201010380834065a0d350611804941a160ddd008c81d1c07b70b4f01ecc024c111503a1867b81f44101e0d09016080e541afe016700cc82a4c119204650108822bc197d039f86038090408960de2809ec10c419f20d09067b80b041a1a083b0222830041c1608c1042c835940fa2021f06a9822dc11920c4100cf8078c023e0167010780e6c0279) (ReplayFast.packedGroup 3 0xc36061a0e7300e0411de1aaa0a3306bf820fc10860851021882efc14ba11070485840840986016f00da83634144e03e7023140e9606c20835067b811f41aaa0d0d041d8391c08fe0c4901308082c0fa204750169811641aa603a5041e8188c10a20843041f8115408e70d5301548098404220d55041d8391c08620d41005182a8c1466044b021d811241afe04730036801a4070e0bbf052e8441c155e102100da835dc1efe0b3a8239c35fc1aa60d5500dc806f402e6023900d38297408b704c306c641166107604f7078d8326c11b60af507ce40e9606c20835067b811f41aaa0d0d041d8391c08fe0c49013081f4405a6))
def a4 : List (Nat × Nat) := [(0,0x3c01820a9050826410c028), (7,0x7e03e01e40e406e03601aa0d206202d00e8054), (46,0x7803a41820a904c82180fa028), (58,0x1f80f807203701b00d506182d00e8054), (75,0x2e20fe07c03541920c105e02e01600a004c822c11008604201fc0ea07103601a00c2035018008402200c), (76,0x6783241600a00488238118088), (140,0x1ae0c905c0280132088043021006c018), (158,0x3c01d80e807203801aa0cd06503241820a7051026411808804302100f80790280120060020), (164,0x25c0c105e02e01600ae05001fc0dc04f01800bc04c011), (198,0xe106483041700a9050024811008604201c4062028), (199,0x3f813209704302100f2077), (240,0xaa03f81c80e206f035019008403a01700ac04400a), (387,0x1e00e906082a41320860308130060028), (390,0xb003801920c304c825411408604202000fe06102e01600a0019), (414,0x3e01e00e006a83241820b805a02c01440a004c822010c08403e81a00c2011), (427,0x680294144092045021810804c), (463,0x1fa0f907603801aa0cc06082000f807903601a40c2050026811004000c), (464,0x17807c03241700a004c825c11008604202000fe074034018406a018), (466,0x3c01d20e006a83241820a9051028013208604201f00c205002680d4060011), (468,0x3819980b4e17107f038019e0cc06302d014409e048022c10807f03c81c40d206102e813809a04401a8090040011), (492,0x9a02d00e807301c00dc06a014), (493,0x38184d016807903a01c40d406901c00dc06a014), (520,0x7083541920b805482881240880430210098028), (521,0xf807802000f207403881b00d006102800d4060019), (526,0x30416e0a9045821810802e), (529,0x2f00ff07c03701820a004c821810808003a01a00c0035), (530,0x38185f81fc08003f81e40ec075038817807c035), (531,0x1c0c2fc1780a004401fc0f806a83241820bc05c02c0140099048022c11008604201fc0ea07103401840ba04d01a80c0040011), (535,0xbc03e0132097043021010007f03c81a00b0035), (540,0x17807c03541700a004c822010c08404001fc0d006102e80d4042011), (550,0x2fc0fe07e83ec1d608003f81d80dc05e), (554,0x2f00f807803541920b8050026411008604202000fe07903a01c40d8068030814006a030), (556,0x2800ff07e83041700b0050026410007903080d4060011), (557,0xfe07c03c81cc0de06c034818c0b604302100ec056), (569,0xb883f81fa0f807903981c00d5069032418c0c406082e01600a004c822811008604201d40e2068030814006a011), (571,0x2f00fe07c03981c00da06a83241860c105c0280132091045022010c08404001fc0d006101c00d4042018)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc750385839bc1306097d00c68378a04770cb501dd4089619ee01d903e8810c4041a0225011d8059c16c20d7f06b280e541c1604388112c0844041a0cf703e8810c412de01c106b2806641c1604c506bf4077609ee0f1b02768286a027b03610169810c41a82082b0232805e41b9e07e5040180614218e100303858209c0ede033d00c38301c08aa0cf7009a820d41dca081f00518075403a207f903e883dcc1046013d00fe8220416a601e500f3831d4044a0d77020e80cc406660f8b06858269c047e01b3004981204016a026900dbc0a8c0535013d86e780d8405a6043106a081f94101e082b0232805e4132a098d04c4826741006018508638400c0e16082703b780cf4030e0c07022a820d41dca081f005182014101a0135067b83dcc055201dd009e801b400d201b701c382efc1f16023781ac83e0a027b0211067b807640ff207d10549804f41afe02370464808ec16c10237840180614218e01d9040283b9408620d6501ca828a4077603e701c880ea203bb01d10635808dc18ea0b7500ee809ac05390455841a8296c1aee041d04488342a0147043106a081f9419ee046503e8804d41ee601fb01058098408b20d53011c8109c08aa0d53067b83dcc0fa201fb013080844041a07f903ab810c4014600970519806e4116e0d7f00b783594027a04c581ca810e615ae01208213c128409fe0ffe811cc33dc1ee6043106a0811940fa201fb0105811641aa6026103f28200c1b9e018700bc80614180e10c7080181c2c08aa0d53067b83dcc0fa201fb01088098408720a9306bf80aa40416020103fa8109c05da03e706b28232402e60239052e82d841a160a5b0448835da08cb100f01c781f92067b03610218804d4106a0cf707b983b9405a607cf03d583be4067a01d90774833e4071e018303ab811941aa604f707988326c08b20af506bb816d4041600e1025bc277c095b0bff067a411961fa2097b04c082034101e0cf700ea80744106a0ef90772808640f5607cf06e780d8404c60b5b014580a0403fa01e506bb810741f160d0b00b982f6417f902638131843ea071f0d310222835aa02070361041a80004007602d3002e80d14104e000b067b83dcc10560949048883fcc08620d41076483b941ef60d0d03d58040c0432046503f283c1c06c202d302188350419ee082b041a8209c1ee60d0d077281eac0432046503f281f3c103e076f041180e3c03060757059b8349c13c6028b014080a1403b201d100ea807f40f8a03cb06a98326c018e006d056d80e6405ea048b82d180c52079703610169810c41a8207e5030b820340fea0ee5068681eac19ee07cf06e78310403ca01e706e9835941aee041d070580cc406e60d0b05c88401c17fa039103a581ee41e1a0ac481c7c10c41a820cf704158209c1ee60d0d077281eac0432046503f281fe4100607f503b78208c1a620d2f01e5809dc07c20d530693835941936006d01c74119619f20ffb01efc07641a4d03cb8698833dc1a1a07cf0415810c41a8204b100ec83ba41c16025d06b282cdc074f028b06204040e00160cf7068681f3c06c208350000800ec05a6005d01a28209c1ee6082b04a4824441fe6043106a083b241dca0f7b025a8354c074e0f07051082e1405d60ee9017480f9c1ff60d6504b78310421760103079240e9e1aa60d0d03d5833dc0f9e081f03b78208c10560dcf021880b4c098a018303ab8041c0236083d032d81884107e0cf901e080424022201d300eb825bc1aca03e101f38440c170e005f003280a141df9011b86a98355419ee0d0d03e781f94101e07f50406820140ff2011b00fe8310403ca01e706b2835dc06621007024e82f44095a0d7f00cc8119407be03a701ee4046e1a1a018306aa81eac19ee07cf010880a2c0552091f024582f42020f075706868060c1aa60d5503d5833dc0f9e0dcf049883e5c1a4e020d010880a2c055209db0252809e40ea207a103e382f4404c6048b041e8210c107e0841067c80f04084203cb05c38048c020e096f00dc8046c00be006506674122e1aa60d0d067b81f940fea080303fc8122c00be006507fb8431a0917085700c1833dc0f9e08a1045b80664034e0d6506bf80e54095a04b701ee8214c09160ebe8262c354c19ee0d0d03e7820ac086202d30698841d4096204bd067c83fec1eca011101f0825bc1ac904bd8698841d41aa60d55068681eac19ee07cf016980d840fca0d2f01f680f8405a20d65002f80194188210c7014580aa41fed04b586aa813e41e02090501b98234c1d7d04b1867b834341262028b07cb834c40f5607cf0415811dc0cb60fd507fd83d941eea03e106b2822dc00be0065087f826c208ef0d31067b834340f9e0dcf03f2809dc1b7e080f0406820140c2e027901f08372c1aca0983045b825f4031b005f003280536136a10c6802ec0d84007602d307f9810c400020d4107648002c1dca0cf7041a83dec08fa0d55002e8343410760e4700a6834240822018d02818315c087e07d1046d82d9c0712046f02358359401b203ef01f882884184a020b01548258c186a095701838354c120e0a5707448436a060f102100d6813cc1105014d81b0820d40002000b067b800ec08fa0d55002e8343410760e47023f80b4c1fe6043106a083b241dca0f7b025880c1c1892020b02598053408ed04b3841d8140c18ae08db01c4817d4018e00d9006f801b41e0e0fe08258c33dc1c8e079903ca81e6c1936038706bb828841aa6096d05a680dd41aca0d0b05b68067c03c604af8115821f208ef0361041a8000400160cf7001d811f41aaa005d0686820ec1c8e0475023f80b4c1fe6043106a083b241dca0f7b018381f441892020b010880984074a0f07051081f94061a0d53027b83cc41e360c9b046d8295c1c0200d901bb8031c01be03490035820ac062a0a1b0224c0bbc1111030d867b8355410760e47022a8210c107a0cf706aa820ec1c8e043106a0831ac0146021d05518239c0896043b022480c34220e016f051380f9c1aca08b7023b8123e15620f1a8186c05cc0619) (ReplayFast.packedGroup 2 0xb9d042c813a41b5203dd06b24028e19ee03610218804d4106a02d30772820ac104e081f03b780cf4014601d100ec835040fca046503ab81f441ee6045500ee804f4044a01fd06208220403ca0d6506bb810741c1603330685802fc0456023b01c880484025a012f005780634084e0f8b00b3805cc1afe030505df406360c2e0803040281d5c047a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1002e82444068a082b041381dbc0206033d067b810c41a820949023281f44026a0f73040f83b940fca07f503fc8028c1aa604f7079883c6c08b2021f050d835dc0416) (ReplayFast.packedGroup 0 0x12d820982efa01470ec907f9800ec06c20835016983dec0016))))
def a5 : List (Nat × Nat) := [(46,0x3c01d20c1054826410c028), (81,0x7803801840c1054826410c06102800c0050011), (129,0x3f01e00e006082a41320860308140060028), (131,0x3f81f80f007403901c00d806a83241820a90538288124088043021010007803401840a004d01a80c0048011), (141,0x3f81f80f007603a01c80e006c03541920c206082a81520a7051024810c08404001e00c205002680d4060011), (150,0x1f00f006a82e014009904b022010007903a01c40d8068030814006a030), (166,0x174814409e04e008803c01c), (219,0x9b83f810007f03d01d80bc03e), (238,0x3fc1fa0ec06a83041780b805802800fe07c), (283,0x3f817e0ba057029c13c097), (284,0x3f41e00ec07003541920c206082f01700b0051028013208c044021810807c03c81a00c205d02800d4060011), (285,0x3a01b00cf0648310110048), (305,0xc6a0da06102e80fe07d03d81980c8042), (387,0x17e06f82fc132097043021010007f03c81c409e03e), (390,0x5e02c00fd07c03c01cc0e006a83241860c105c02c0140099048822811008604201fc0d8068030814006a030), (455,0x7e83b01aa0c9045821810804c), (467,0xbe83c00fe071036018409e030), (485,0x1700a604d01f80f007603a01c80d506483081820b405502a414e0a2050026410c08403f81d00de06a03301900c204d02400c0048011), (495,0x7e03c010007d03c81d00e205c0280124078030), (531,0x2800fd07c83601aa0c105c02c0140099044021810808003080d4060011), (548,0xff07e83ec1aa09e04c825412408a), (554,0x1820bc05c02a414008b04302100fe03f), (562,0x1fa0ec06a8324144092046021810804c), (571,0x2f80fc07803b01c00d806a83241840a204e024810c08404001fc0c205402600f0060011), (581,0x1b00c105c02801320940488220082011), (583,0x1fe0fd06d03041700b0050027012408a), (598,0x2e01100780240100071036014009a03001780ac040011), (599,0x17107f02000fe079037017807c037), (600,0x1f80f007003601aa0c90528288138092046021810808003f81a00c205002600d4060011), (601,0x5001fa0e106c03241820b80580288140092044021810808003c818406a030), (602,0xff06c03241820bc05c02c014e0a004c8218108078), (603,0x1700a084401e009004001c40d805002680f006002f012008002200c), (606,0xfe07e03c01d80e807003541920c206082a414e0a204c824810c08404001e00d206102600d4060011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7b002e80b0408fe0931014581f3c166e018b01ad8098408fa0245010c81eac0402076f019480c9406460327019581f5c0fbe07e102188143c20de03a90039829d41a7e0d6905e9800940ea60d1a81d4c081c040203270195810c41d920395017e80da4177a0385017a83e12072b0d0103a281a740cb206a506338346206b70829041580eac075a039d0198c0f3c0d8d02ad876483fcc00760361041a80b4c1ef60001002e80b04064e032b023e811e408ea047f03f181f5c086207ed03f481fc4065e033b015680cc40f9e07d106dd81b3c0e0a0e13034c81a0c017e0d23036e82f4c165e024f0539839fc0ddd03318156800040676032f03f881fb4066a0ec907f9800ec06c20835016983dec00ba02c1019480c94064603270195811f408f2047f03f181f5c0e8a07df03f0810c4184a020101088098405160d01019880cf40e0a0e13034c81a0c017e0c51053981b740dde109b0689829ec119a091a819ec0b0403060b25059b805bc0d1206570337837cc18a2033385e981a3206630ec907f9800ec06c20835016983dec0002005d016083094040203270195811fc0862022706dd81b3c0d060b2f05e98348c0db90227876483fcc007602d302188000408fe032b019380d84106a0f7b002e80b04184a0201011e8340405160261010380c940646047d03eb81d140fbe07e103d580864048a0b17013d82ef405ea03050198801cc017e0bfd08808237c1116076d05088089c01220cc7000481ed419390331813080804064e032b0834841aa060b0ea1035781db417f902ad800080cec065e07f103f481fb4066a0ec907f9800ec06c20835016983dec00ba02c1019480c9c0656047d023c811d408fe07e303eb810c4055a07cf03e881b3c0d320e6b03418425c1a4606ef073f81b72055b0001019d80cbc0fe207ed019a83b241fe6003b01b0820d405a60f7b002e80b0406520325019180c9c0656047d023c811d40fae0745021883094040a0211013582a4c05460e13034c839ac0d0606ef06288079401a206dd004681dd4213502a381608309404020d0101458084403060b25059b822dc02de0689032b81a3417a60df28135c0cac064e0ec907f9800ec06c20835016983dec0002005d01608309404020d01019781fc408fe07e303a281f7c0fc20431011e804f41b760d9b036781afc0cd6068305978334417a610bd0134c34a40db9013d81608309404c20211019781fc4066a0329019280c9c0656047d023f81f5c0fbe07e1021880b4c031a013c811ec34040e8a07df03f081a24166206570345819bc19a2106b05e9842f41a52068c80c6c0b04014610670039404f605820c25013080cec065e07f103f480cd406520325019180c9c0656047d023a811fc0fae07df03f0810c405a6106f00398028c0d160f8703374028e0432086e8039c393c0d3e067103a982f4c19f606a0802ec0c9c0656047d023f81f8c0fae07df03f0810c405a60835034b818c4187a0701066881f3c0f5602bb0498826b40402020d03a982cbc16a20023001281dd40e92000b01c58304c0db60cfb000c81a04065e0a4d01a9823540e06036901ba81bb416c2023303554002e172206cc8000c0d84106a003b016983dec1fe604310005833dc00020d41002e8252401460d090208804b402a200728096c3084144100738005833dc06c20ff3001d80b4c106a0f7b0218800041a8200a30684810440fa2005d048882524068a0827009783b241dca012d009a8140c18ae043f07238236c07120b670237801cc01b20d6506a98078c03fa020b01548258c060e0c348096c002c19ee036107f9800ec05a6083507bd810c400020d41005183424082207d1002e82444129203450413804bc103e076f0411820ac1d920d0d04ae801cc1aa6012d041e820fc19f203c101f180fa41aca01e300fe8081c0416020d013080a2c128a018d00ec804f2031b0ee503d58209c086202d3041a80d841aaa050907fa80e2412c602f5085c830d2025b0d0901b080b4c08620d41041a81f94031a012c8039c342419ee04fd064d8295c18ee038906858359401b2037306bb836a403d200730112c00541c05018d87e8825ec13020ee5068680864101a07f50407820d406c20cf704ae81eac1a120dcf022a8063403a201d5087e8098c051602ad00fe8374c03ca01e300f3835dc083a0d65068580f8c197e045701b98369a031b0ee5068680864106a0361067b825740f560d09021880b4c03f60d270103809840552044300c68435c10de0c3506858408406b208df0063823d2031b0d090169820d406c20509049c8174416ce03890237830d4060e0d64809ec3b241dca0219016980d841f8a10d70677821bc20360c348051c0d84106a003b016983dec00160cf70000801741222094901a28209c025e00a30099c05641dcd012f83cc81e540f36038706bb83e94144100a381b0820d40002003b016980174068a08270005833dc1ee6081f03b78208c10560949048883fcc08620d41076483b941ef600a30208804cc0fca0f070097804d40a060c57021f803d4096608db006384334062a00e3055a404ce107a083f067c80f040bea046901c1404be0eae0d0d00c183b940f560cf703e880d84106a0f730169810c41a8207e503fa8351c025a0219059b8349c05160281013f80a1413c601d900e88075403fa0dd703e280484024603cb01c88354c047604fd06b282bd402660cf48096c1f94100a080d021883554096a05090484832cc0712085701ad812741f06010381a58401a01470361041a80004007602d3002e80d14104e000b067b83dcc10560949048883fcc08620d41076483b941ef60103009a811940fa200a307838288405d60ee903f283df405d203e700ec8359403f610bb010880984189e0f1b047280c341aa500a38005833dc1fe6003b01b0820d405a60f7b0218800041a82005d04a480d1410560103023281f44026a082707b983b241dca00a3041e8188c109a08510421820fc19f201d900b7807ec04160261022c8109c16020d530239840840259) (ReplayFast.packedGroup 2 0x835016983dec0002005d0160811fc1262028b0130808440f9e02ad01a481dbc06520325019380cac08fa07d703ef81f840862109703d580864048a0b370051809ec0316035b01e58419c052208df006380f74031a02fd01b680e1409c6035e81eec0804064e032b01ca80ea406e604e3063940f2e007600010169820d406c202ad01a483b241fe6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x47f0498808041a020211015680ca40fae07df03f0810c4031a0b3103458334420d6038b04d68304c0ea6068d001282f340032027b846a81a42031b0ec907f9800ec06c2) (ReplayFast.packedGroup 0 0x31b))))
def a6 : List (Nat × Nat) := [(0,0x1e00c1054826410c028), (5,0x14c07c03c019807d03c0184088011), (46,0x1f80f007483541920c105a02a41440a104c821c0f00710308140060011), (57,0x3c01b00d5064831816c0ae0510270124090045022010808003881b009804801b00c0040011), (81,0x17807c02000fe07d03c81a006e035), (129,0x7f03f01e40ec07303901840bf05d02bc1540a7051024810c084), (150,0xe1064830414408c0440218108010), (151,0xc105e02e01600a7051028011808804302100e2031), (153,0xb0051028011008604201c40c2051), (158,0x3c01d20d506483041680a9053828814209904381fc0fa07903881b00c205002600d4060011), (198,0x1f80f007483541920c105e02d01520a104c824011008704001fc0fa07903881840a004c01800a0040011), (274,0x17105701b809e03e01800bc04c011), (275,0xfc07803a418c0c105b02b81520a104c82580fc07d03881b00c205002600c0050011), (286,0x11007803601aa0c906302d015c090044021c100071034014009803401800a0040011), (308,0xfc078033812008804001f00e2068028012008403001780a004402000c0044014006), (309,0xfc07803a41820a9053828413207f03881b00c205002600c0050011), (317,0xc905a029813208e044021c0ac034), (337,0xfc07803a41c00d806a832418c0b4054824011007f03e81e40e206c030814009a0300140080022006), (342,0x3f01e00e906082f01520a705082640e206102800c0050011), (386,0x2680fe05b02d010e07e03a00f006a014), (408,0x7603701ac0d006202300ac04c), (409,0x1b00d5066832418c0b40440138090034), (414,0x5f02c00fc07803a41c00d806a832418c0b405702a412008803e81e40e206c030814009a0280100044014006), (429,0x7483701920c7052821c0ac04c), (458,0x2200c905b02bc14c099048022010e056028012006c0300140080030011), (468,0x5c42000d506483041780b805802bc14c0a104c822010e07903a01580a004801e00d806a0300140090030011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16700b981d9c11aa06b7033181a441cf20df303d582d6c16a2074702f781ec40f4207c7067583332027b083507f9800ec05a6036107bd8000408fe047d0764810c41262035b005480d241046076f0077820a41056021101008017410760329019380cac031a013d01ee80e7405460445022581b1c02ce01b880c6c34040fae07df03f082cc40d160cd101c581114118609ad034681d4c179a0025063381a42027b076f0414820ac04c2021101038080410760329019280c8c064e032b03eb81f7c0fc20431076481eac04320245084b8028c0752039501be8135c09aa02fd063980a8c177a022d069d80bd416020753004e805b41a360b4101c580f441026013984248108201df032b0193824c404020d01015480844041a0207019481f8c0fae074503ef81f8408620ec9034b81af40cd20c3d0668826b40ea60023001282f140e920747000580e2c182606db0694800640d0208d5052680d4c0dda0f79038180da4037a103b0355402a606560327001d811fc12620201068083b241fe6043101b0820d405a60f7b0000811f406b6028b013080844041a0207002e80ca40fc6074503ef81f84066a07ed03f481fc4065e033b00c6802a41a920b250450829bc02ce017305de804f401de0689032b819bc1be60d230199403be1fe602f500c180cac0076047f0193833fc0f9e03290192800040e8a07df03f0810c405a60835076481eac04320b5b0182809b40f620d210077804e4172203f7055f404e609ee083b02228218c0bf20aa7026f82acc07920409021b403be0ece07cf05e9804e412560b9100d7837cc0722074900d881ecc01dd013d80c181f3c08fa0479023a811fc033e01a7009e81a240cae066f034381a440d1a0df3073f83d32027b0b5b005180a54051e0a7d0352402a61fe6003b0169810c406c2083507bd800040fc207df03f1811fc08fa032b019383b241262035b03f880cbc0676018d03f680cd404020d0101308082c040e07cf002e820ec064a07d703a2808f4027a007303d580864048a00bf05de8284411be0abb017a808c417fa1101044580c140eda00a9027b8331c01be0ab3064f81ada031b09310100834040f9e0c3d072f81a0419a20bd3058c838cc0d99005d819480c94064603270195800ec08fa047f000081f8c0fae07df03f080d84106a02d307bd83fcc08620ec9002e819340c76063f0308818dc0c9e02c103d5808641cfa0931069383324040e021101ad8062c030609ad032081db407160c130321829c40c8e039d017f8429c17fa009d031e80cd406920b410415820a4102608c101fc8211c0855005d819280c8c064e032b001d811f408ea047f000081f5c0fbe07e101b0820d405a60f7b07f9810c41d92005d016080634104e083701a482c2c175a0813019a81fb40fe2033b01138384c0d3206830735802fc1a4606dd07338430404c20a73053d81bba044f0001001d80b4c106a036100c68209c069207f103f680cd4175a0ec907f983dec00ba02c1019480c9c0656047f03a2810c40f9e093101008084405160d01019e809ac044d018d876483fcc00760361041a80b4c1ef60001002e80b04064a03270195811fc0fc602ad01a4820ac1046018d0184836ec0e0a098f035f81a640cd6075305f281c2c04d207d106148352419fe020d023981d24024a012103d680614218e048d03418004c06220c268246c0dcc05c203cb0526831440db9026980c680c240e0a000106dd800ec05a6083501b080ab4069208230414820ac1d920ff307bd8017405820329019380cac08fe0431036780e2c08e60af9013483a0c182608c300b780014088e0e388134c18cc0cd606bf06dd81d14106a104701b981244000a000301e5809a406a1047381c5836ec0ea60329019280c8c064e032b023e811fc086202d3041a8080420e20025060981b74002a0019052681a0a061302ad076483fcc00760361041a80b4c1ef60001002e80b04065203270195811fc0e8a043103e7824c40402021101458340406120d4900c182c94166e0167034880e7411aa02e1019e40c261d920ff3001d810c406c20835016983dec0002047f023e801740582093101ad80cac064e0201068081f3c031a02ad01a48208c0fae07df03f080c241662068b034d83344071609ad060981d4c0d1a0025067d80064083f0a4d033740c261d920ff3001d810c406c20835016983dec0002047f023e801740582093101ad80a2c04c2021101068081c040207cf00c680ab40692076f019480c94064603270195811e40fae07df03f081eac04320245059b83e5c031602a301ee810e41a9a0d3f01c58238406120419820c8107c08af08650254410e61a0207d703a281f7c0fc20431076482f4c1a36092b032e832f40cea0d19066882c641ad2074705fe801ca084f0d01033681b040da20685068c80e2c11860c0c81eec0b040076047f04988098408fa0245010c81eac1d920ff3021880d84106a02d307bd8000406b6021101a48208c06520327019580d7c06e603cb01ee8059c14e20de5058081a841ab60c7281eec20d40002003b016980d840692082301b980f2c0656032701008340404c2020703b7811f408fe074507f980f74072a03a90639833a4097603510331810460d6e0d29036a40f761a020745021883b24017e0bfd06f28284405ea0a8d018c81adc0daa07e7081980054149903cb816f80eae091a035481afc081c04020ea103a98008c1a760747018240d6e04c20201019480c94064603270195841ac20d2106e8151c20a4105603ab01d680e5c06b603cf0148c29c40d85018d815683b241fe6003b01b0820d405a60f7b00008017405820329019180c9c0656047d023f81f7c031a0dbb034c81d4c212e06ef046a80a440402002501708356205230af905b6807940dba02df034140636055a0ec907f9800ec06c20835016983dec0002005d016080ca4064e032b023f81d14086207cf049880844031a0a9301518060c0fd608b706dc4063606560327076483fcc00760361041a80b4c1ef60001002e80b040319) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4450461806bc1a7e00bf046a82844157601b18208819ea035f0829041581f5c0fbe07e1021880b4c07160445046180a8c1a7e0a750039404f6106a0ff3001d80b4c06c20f7b0000811fc08fa0ec90218824c406b600a901a48208c0ede00ef019580c9c04020d010145808440f9e005d019480c940e8a013d06a4833fc0eae018305928228405c2) (ReplayFast.packedGroup 1 0x1af83a280b4c0f5602190122806bc1256065d033a834a40d860397021c406be1052082b023e811fc0e8a07df016983b240716))))
def a7 : List (Nat × Nat) := [(46,0x7e03c01d20c105482841320710308140060028), (84,0x3c01d20c1054829c14209904001f40e206102800c0050011), (119,0xf807803541920c105802a814c0a2050826411008704001f40f007103401840a004801800a0048011), (156,0x7a03701b60d806a832c188054), (158,0x3c01d20c105782a414209904001f40e206102800c0050011), (198,0xb004401fa0ec07003541920b40578298132090046022010e08003c81840a004c01a00c0040011), (215,0x5e02c014c09a04401fa0f807803a41c00d506482b81520a6052828813c09c04c824010e08003e81e40e206c03401840a004c02400d4060028012008002200a), (216,0x78035819c0ae048022010007103401580a004801800a004402000c0044014006), (328,0x5801c00ce06602000f206102b8140098020), (337,0x2c00e907003701920c7052821c1000790308140098020), (429,0x2e20f806c03541820b4054828814209904382000fa0680308140092030), (431,0x17107f03181680af04c824011008703f01d00a003c01a80c0040011), (469,0x7f833c17c0b005782a814c08e), (485,0x7f833c17c0b005782a814c087), (524,0x3f01f00e406e03601aa0c405a02500e8054), (527,0x7f82d01600aa053023806802e), (531,0x8803f81d80dc06a832415c09004602200fc05002601200600280100060022006), (555,0x3f01f00f5072034c168074)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9023c800040fc6005d041d811d400e6034904158087c10460829023e811fc1d920009057c841e40322027d018880a8e1052082b01c58111407c203ce813ec0a540d0a01af861581b7a03230af903f1820ec043e0329019280cac08620191034581b44212e0b6d043d81b1c0d860c1f01ce8064e05fe0a7a80c8c1f8c1076021f01c581114118600ef043d81b7c1856018d80f580d4201df083b03f180df4183e0a2f026d400261fe60361041a800ec05a60f7b0054811e4000207e3002e820ec08ea007301a4820ac043e0823019480c94064603270195811f408fe07d703ef81f8408620ec901008084404c201af007780024031a0d1b0345819d40da20753084b800941b6a06c680c6c20a41056047d023f81f8c0e8a07df03f0810c405a60ec901c581114182603cf0151834fc047a08d506a1823840362030f02138425c1f990009841a83fcc007602d3021880d841ef60001023a811e408fa032b0193801740152007301a4820ac104602010764811fc035e00ef010881f8c1076021f041480ca40fae07df03f08063400120d1b036881d4c212e0025063381b1a00130ec907f9800ec05a60001019580c9c0652005d01008084400e6083501b080d2410560829021883dec08ea0479023e802a41046047f00d7803bc031a0261010781f8c1076021f019280c8c0e8a07df03f080e2c088a0c1300d880f44054602ad084b821bc04fa01e501998067c1c4a0d9706b180054037a013b00b9800940f5a075503a980644032600088199c34040e8a06b3032f81b540d4208d5069d80b840f160413068c40ab60422020101af81b7c0f0e0bcd001281bc4003208d4813ec00ec05a6083501b0801cc06920823019480c9c0656047d023f800040fc60f7b084b821bc055a0e2500b980e5405fa027c8156c1f8c106a0361036a81a8405fe027d81b482bb406a20125842e8336201df0d01041d81f8c0fae07df03f0830f40d9a0cd101c581114182609ad036d81d4c004a0015000c809f40d01007380548017406520325019180c9c0656003b023e811e408ea047f000081f8c0fae074503ef81f8406c20835016983dec1fe60431076480cd4068207ed03f481fc4065e033b0077801cc0fa20c2906a4833fc0eae020d0108809840552074f019980ab4125603c901e68348c0026043903578049414e600bf034d410e60fa2092b03ab833fc107604f7010f8222410be0b9905258391414d601b9009083d4c02e60749032f839e2024b07e303ef81f840cda0ea104c881b7c0de2074905f2829ec024a012103858204c0f5a018503b081046184e10c681e6c20ec0cde06850338802fc043e0a7305cc836bc0cf503c983e880834125603250193823640e9e02a9013080844041202070102808040eae032b067f820ec06520323076482a4c07920d2300f282d0c00260411011580344079a008d059881a440d1a07750668820cc135a085f05cc81d24149603fb0090839140856045d014b410460cb20e4f03a480494024207ad00c282b2407bb0cf3086340f3604c20209011580344017e0b01005a805cc0ed600fe81e4c1f441256074f03ab80cac064e0cff019280c8c1d92066f033881954017e022b0580805cc177a0e79017a81db40e920125009081eb4030a10c7019e826d4133e0985056480ea60f460091005040cf6114e087e8156c20ec064a0323019380cac08620445043182f4c154e0e3d013480f3407920833051c82ee4094e0a4b06f28208402e6081305de81d8c081204370156821bc045601a703378298c1e9903338108820ec06520325019180c9c065607e303ef81f8402de10710837806e4051f085f05258391200e700ef000080cec065e07f100548017410760329019380cac00760479023a811fc0fc60361041a80b4c1ef60ff3021883b2400e601fb03c78087c051e030905e980c461cda06748184c2be4052a02ad83428348c0dbd029580f282db40ced028f819781fc40fd2047d023a811fc0fbe07e101da805bc20e60ce3036881a141a3a0d630731806ea00e700ef000080cec065e07f103f680cd40152005d019280c8c064e032b001d811f408ea047f03eb81d140fbe07e101b0820d405a60f7b07f9810c41d9202010130808f4035e0073068d838340cba06b1065e819d40ea600bf06688348c217a0025053982ef4002606c7007f81b4404d704f704448040614a20a48807fc02fc04c202090102821bc045600d100f28084c04360e0500578330c020209e9007f8279a00e70ec907f9800ec08620361041a80b4c1ef60001023f811f400ba00a900d780cac064e032f03f880804047a02610103803bc06760335041d80c94064607e303eb81d140fbe07e102228218c17a60e3d00d8801cc0f0a07890134802fc10de0bfd053981bc4214e0ea08134c1a841ae206708039c01cc0826086f021381b7c0d0a075b067d406c610c6044501c5831ac154604d90454821ac19b101af8100820ec06520325019180c9c065607d703ef81f84165e107104318346a01df0001019d80cbc0fe200a9019280c9c0656003b023e811fc0fc607d703ef81f8406c20835016983dec1d920971034b81af40cd20631061e81a0417ca0cd1069181c2c135a06db03b681d4c01de06cd03e8830a41a920cff01068004c0e92012100bc80614218e0c27009ec1e8c1c1d00ef802e820ec06520325019180c9c0656003b023e811fc000207df03f080d84106a02d307bd83fcc08620ec902228218c17a60e3d0838841e415f100a9802e80ca4064a0323019380cac0076047d023f8000406c20835016983dec1fe60431076481f3c1262035b005480d241046076f0077804f4035e075700d881da40cae022783d58276a0363047f049880844164a017300b38352404020d01010681f3c0e8a02d300d8824ac1be501b18498808041a020745021880e2c0b3e0c13046a806c2035f08290415811fc12620201021880b4c1d9201af0345808f40716044501d680f3a035f076f023f824c404020d01013080844041a020703e7811f4035d) (ReplayFast.packedGroup 2 0xcd104d682f140e92012100c3803bc06a60c510042802040daa0db9063882384072a107d0180802fc015d007f8170808440eae07e304b881a5c0cd20f7905f2806f40e16018700bc8061401de10c701a98004c00fe0c2703d18276a032307e3041d8087c071604450609803bc06a60c51036d81b7c152606d48004c3fcc06c20835001d80b4c1ef6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1910495801fc01de069b03788059c14e20b01036f808bc18e206ae8077c0b8411aa074f03ab81f4406520325019180c9c065607e303eb81f7c0fc20ec9054981a44205a) (ReplayFast.packedGroup 0 0x1fe06560327067f81f440fc6083b010f80ca4064a0431076480b8411aa))))
def a8 : List (Nat × Nat) := [(4,0x1e00e906082a414209904001c40c205002600c0050011), (57,0x1e00e906082a414e0a104c82000e206102800c0050011), (63,0x1780b8858029813608803f41f00f007603981c80d506483041600af05502981440a104c822010e08003e01c40d00610280134090030014009002200f), (84,0x1e00e906082a414209904001f40e206102800c0050011), (127,0x17107c039818c0b6057025810007f03c81c40d0056027012008403701a80c005e0260110078030006), (128,0x8003fc1fa0fa06c035c1aa0c604b02540f8056), (146,0x7903bc1d20cb06483081520a2), (158,0xb881b007603501800bc04800c), (198,0xbe05802bc1540a603881bc09e02e), (201,0xdb06c035c1aa0cf063026410e056), (215,0x2e00fe078033810007e03881a005e011), (216,0x1fa0e906c035419a0c906102f01520a204f027012408a03e01e40ea035), (275,0xb881f40d803501800a804800c), (308,0x78033816c0ae04802000e205001b0098040011), (309,0x3fc1fa0d806b835418c0c104f027012c09504902280f8056), (327,0x7f83f41da0e606a83081820bc051027813809204501840ba04d), (330,0x2e00f006702b810007f03881bc0d0061), (337,0x3f41aa0cf066832414a04c), (388,0x2e00fe078033815c09004001c40d00610280098040011), (414,0x26c11005b02400ec05001c00dc06002600f804401e00c), (468,0x9a02d007603801b80d4048014), (494,0x63805b028813c09c01b008803c01c), (520,0xddc0c205102700b404201d008803c01c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b03a383b0203e30695010c81eac10760327032581d4c0eda0329019280c8c065607df03f0810c405fe08d5085380b7c05c206d900128070c014a0bfd004d802740d5200c705a08325c06d20813037f82f9c070a043b01fc8067c0be604d50210806f407160bd680e4c0f241076003b023e800240df60ec9034a80ca4064a03230195811e408ea047f000081f8c0fbe07e101b0820d405a60f7b07f980cd4068207ed03f880cbc067603c50354802fc03920167084b829cc0dfe025f007b813dc111201b9042f8112c155901c9833f81aa410760327032581f7c0fae062f03f081f8c19fa0cd104d681d4c06560479023a810c40dd601c9036c80054004a008f05e381bfc01ee0a4900f7c0fec173101c981b080b4c0d2a07df03eb818bc0fc207e3067e83344135a06eb0853820ec064a0323023c811d40e8a0431053d807bc039206fe80f7c1bac0d52069503f1803dc104a109a80e4c19fc0d5200d1019280c8c10260761034a818bc19fa0cd104d681db4064e064b023e81bec0cce03290195811d408fe0431074b8072410de025f0155809541d4a01bd06d382ff4002607af03d4838620393067f03548034408fa06fb01158204c0dd600bf041d81aec0cce10c904bd82604130e099b03838262c0c5e0cfd0668826b40c9609a9023c811d4106a0c6b01098086c036208d903658111410660775051c82084145604d900f7807c4089609a504f4806f4134601c300e48265c217a00af03ae8330a088b083b03c782094173203fb0264810a410d2088701be8388c08730e2900de40f26064e00090325800040fbe07d7031781f840fc60361041a800ec05a60f7b067e83344135a0753023e81bec1d920695019480cac08fe0ff3037e81eac043203c505728209c104603c9033f80f3402ce10970187831f40dfe06a9036c80db416f20d69025f8109e004a0413812782c02079b067f01938192c0ea6069503b680c940646032b03ef81f84086206eb01ce80bfc11aa10a7069f8005c14f6002504098029417fa009d05a081aa207930327032581d4c0df60695019480cac079206eb084b81bfc06e603cb036c82f341d5e01c3069c8293207930695037d81bf4043207ab01938192c0ea6076d019480cac11aa10a7017080094014a0bfd004d81aa4018e036901c283bcc18e503c58764800240d2a003b023e81bec043207ab000081f7c0fae062f03f081f8c06c20835016983dec19fa0cd104d681db4064e064b033381aec06520325019180cac08f2047f03a283fcc0862033503f681fc4065e06a9033f802fc00fe06ff018781bac214e0a4905fe842bc07f603f90052805bc20660cd904098005410420837084d81b62061f00bf010c81eac0eda0abb07f78093c03430747058c401fe0d2a06fb010c81eac0eda00a3084b809540dd610a705fe401c60eda0201010382c6400bb074705fe40026064a03230193800ec08fa0479023a811fc000207e303ef81f8406c20835016983dec1fe604310764801741076007f0004818ec0342030f01a4820ac043e065100388312416da0641013ec0a8c0c850071821880c9c0646032501b0820d40fc207df03f1811d408f2047d003f818ec061e02d3019480cac08fe064d041d820ac043e0651084b8191c11aa02ff01ce818dc0c7e10c505c781c2c040a020f010880984055210710199818e404fa01e5053d80b8c10260071031e80d8c17ce0b790516808b41602017305de80f0e06be0b75020a8102411da0395846b810aa06bf044b02018396c0379007184378034412c20213010d8021c0ee60071057b40cce064e0647017f80e7408f207e3041d811d41056021f0328820a408fa064d01b0820d40fc207df019180c9400fe03290195811fc086202d3016f80b840c8608bb00cf8078c1c4a022d00de804ec053e017302258233c177a0a8505ba83364082a08ed01fb8047c062303c5046040c3e10760479023a811fc0fc607d703ef81f84066a034103f681fc4065e063d031c80c3c03f60af903c780794043e06508187c11f40c9a00bf041d811d408fe0835013080aa414e60647018782364062203fb01fc8336417320c93040940c460c8e0a490214810ac0ca2022d00688069c1675030f823e819341076047f02228218c03620e3d056640686064e0ec901b0820d41fe6003b016983dec000207e103ef81f8c08ea0479023e80c8c064a005d003f800240c7607d70308818fc0c6e0e7d0664826b40eda0adf032680ca40656047f021881f3c126207ab010c8081c041a021101ad8104c030e034900d0809f4072e0bd303208060c164a0ae100908059c0e96064705fe8027405fe0a7b031e80ab616820812813ec18e40fbe064306fc829c411aa064680d0c0a2c042202070193818ec08fa064d010c81eac0f9e07df03eb818440fc2032303f1818fc064a0637073e83324135a076d056f8431406c20835023a811e400fe0329019580b4c04fa018305928228415c20b5b00b38276c0f62064703d082354214e0ac9016f833ac130a064304d8825fc034209b6813ec20a410560327031d81f7c0fae061103f080c8c0fc6063f0192818dc1cfa0cc904d681db408fa064d019480cac05a60361032080e2c088a02a301e88190c14e20647017f8429c17fa009d031e82d0406d20aed040980f0c19b10187831d80cd40fda063d05de802a605ea0bfc803fc20ec059602c9015d807fc070a021f0039c0d9c10be109e8004c017410760329019280c8c064e032b001d811f408f20475023f800040fc607df03f080d84106a02d307bd83fcc08620ec90054801cc0692082b041181dbc043e0009061483524041a0211013080aa420e2074f003f8061c072e02e306b482f4c11c208d50187806440366069b0378842640d5d01b380c881f4412560757067f82a4c20fa067b033181a440d4a0b0100f2839e401a20749014b806cc02410191838181bb41ef206810355807941d35018783ef834fc11aa00ef066b829c4152606de8077c1a0418a206da803fc09840422020d01048080400fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x481008f82f2c0275036d824f8219c16e901f1841d80c9c0c9607df03eb818bc135a0753023e81bec0d2a03290195811fc0fc202d3041a80d840f56021900f8819fc079a030f063e8059c212e06a9036c81bfc06da0b7906b48325c0c0e042680f8c1a540df60219041d80c9c0c96075303b680ca4065601f103758059c212e06ff057d8031c1eb6) (ReplayFast.packedGroup 1 0x8fc1bec086202d3016f80b840db210a900128067c0386013f00de806ec0896016f00b982a3406da0cd903db822a409b204150204823b4085603f702318211c1182))))
def a9 : List (Nat × Nat) := [(4,0x3c01d20c105482841320710308140060028), (46,0x13405a01d007803701a8090012005), (56,0x2aa05c416809004501d00a003c01b80d406002f0100044014005), (57,0x4001fe0fd07683981aa0c206082fc14409e04e024811407c), (63,0x3e01e00e006a82e0168099044021c10007f03e81c00d006102800dc040005), (84,0x2680d505a026412a07401e00dc06a024), (119,0x7c03c019c0ae04802000f00710280134040011), (143,0x7f03f41f00f007603a41c00d706a832418c0c205e02e015e0aa054829414409e04e026412c092048023c11808a04382000fe07c03801840ac050018008002200c), (195,0x9a03601aa0c105a02a414e099048022010e07401e0090030010), (200,0x2fc0fe07c035816c0ae04001e00e2061), (208,0x2aa044012008a02800c005e02000a8044014005), (217,0xbf05e02c014c07f03e01e00e006b033016c0b4057024011008003f81c40d00610280134090028010006002200a), (228,0x7803a41820a905382841320800308140060028), (247,0x7e83b41cc0d706a834c1840a2), (248,0x15501fa0f007483541920c105a02a414c0a104c821c10007d03801840a0030), (318,0xfd06a83341920a50480138098010), (342,0x6d03041700b70530278138096049022806c033), (391,0x15501f00b4048022810007d03c81a00ae05001b80d406002f0100044014005), (392,0x7603ac1b80cd064823009804b), (409,0xbf058029c0fd07803a41aa0c906082bc1520a5051028413208f04381f00e206102b0140090010), (431,0xb003f41c00dd06c035c1aa0cf063025812a08003081580a0020), (438,0x3f41ee0f306e035414a07c), (458,0x3601ae0d2068833c18c0a604b022010e056), (481,0xb003f41f40e006c035c1aa0cf06483181520a6052825812a08804382000f806102b0140090020), (484,0x7e03c01d20c105482841320800308140060028), (521,0x8883e010007903b01a00b0035), (540,0x1c00cc04802000d806102f01700a004d0180080022005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167084b80664049a0aa501308079c1852108a81e4c31ac04320b7481e1c02fc1fb603ad83c48237a06d3083b05a680e1c18ae0f73079881f8c0fae07df03f0810c4177e031f003480bd405de0c1f021d828bc196e0369036d818c4187a070305b6833441c4a020104d682f1417c6075305888235405cf02e7061840da602e6033303438030c0d360da5034640cce019210e707a28047e18d604d88039c208c06c20835079880cbc08fa0475023f80b4c0d2a06fb037f80acc00e600c700368047c05fe02fd037581aa41466025907994047e06c208350169811fc08ea047d01978208c00e6006d037d83cc40dfe02b3041d810c4177e031f02e98172c0b4602ef084b81bac11aa02dd008f401ce0df60f31037f80acc10760c5701c382d3406ea06a9005f808ac058e02ff0180801cc0dd6016705198066404ae08970041802ba058f06fb037f81aa4045602b305df801a402e61097058081bac04be039d0856400a610760009001d811f408ea047f000081f8c0fae07df03f080d84106a02d307bd83fcc1d920029070a8315c07060c9b01c381414013a02c7041480d24066a07ed03f882efc06660795074283c240d0206850338829b40192017301a8c36940ced0333834a81bec0c9606ff033f81aa41d2e00c900b9829b41efe022b036c80ba603e608968163c0274106a000901b0838541936003b023e811fc000207e303eb81f7c0fc202d307bd83fcc08620ec9013981e541d0a0f09034081a140ce60a6d017480bac207a067701d680b5c177e0b6d0064805cc1f9e0261081f82c0414661089015ac08b411750273801d811f408fe000103f181f7c0fc20361041a80b4c1ef60ff3021883b240d2a06fb032581bfc0cfe0a6d017480bac207a0a5b036c80eb405ae0bbf00f98067c01920173044b808b4045210a8804ec1e6c0f26067e8014c1df410760009001d811f408f20475023f8000406c20835016983dec1fe60431076480cbc175a0f3104158208c013a0ee303288192c0c9a063b015a81e640f2a038701ba8256c017e022b013982efc063e002900b980a8605ea0c368139c1944056a064d017f81f9c0c8e034f00b38066403ce08968014c0dc40c6e0611031f818ec0c9a07e303a281f7c0fc2031f001480bbc160a01c9873e83322013b0f31041d81f8c0fae07df03f081e6c0f2e0793034a818bc19fa06fb037f8315c070e0b4d066880acc06ea06a904d6802fc0456007305df800a400d2007e8039c1bec0dfe02b3017f81f9c0dd6034f00b380664179608968014c1dfc0efa083b03f182efc063e0173001880bbc14760c1f0635836620013003b023e811d408fe000103f181f5c0fbe07e101b0820d405a60f7b07f9810c41d92032b019380c8c064a0329000481e040f060073034a818bc19fa06fb0325833440f2e079304d6819fc065e0bad04158209c1052082300e482bec0dfe02b3084b81bac073a02ff046a80b7c05c206d908548067c045a009d013980da409720385066c822a4054201c300e6800a4178a074905de80a7c09b20bb9022582e52054303290195806ec037a0173022582ef416ea029f814f81cc40e6a02c7038880a840e7609fe8163c0a7c0e8202c7039181c9c13f2071704fd40b1e053e0741039881ce414120a0f038d81cb419a60a0c814fc0a7c0e2202a1039b81cec140e072b050140a860e3e07150150827e40e520a088150c1c940e3a0a0c814fc0a7c0e360719039380a840e5e07330163827ec1412070d039e82802058f072503908283c0e5609fc8150c1c9c0e360a0503928282a053f029f04fa81c340e42071304fb827e40e1e073f050340a7e0e3a07170394827ec0e46073f0505409ce09860a7d01b6810ec08c5009d81b08192c0f26067f03cb82bec0dfe032f0169811f40df602b3034a811fc212e06eb046a80b7c0db2019f017081f7c0fae062f03f081f8c19fa0cd104d68429c0f02077f03be820d40432007f035480da40972038501a882f9c19b204d7042e807c4030601bd00e18071c039a0029004e81d240be20a8a80f8c23040d9501c981b0800ec05a60001003980024064e064b03c9819fc175a0823041380cbc0fbe07d7031781f840fc6083507bd833f419a209ad03cb811f40df60ec9034a80ca40656047f07f9810c40dfa0219015c8072406e60b5f01a88139409c210ab052681b640fd607e705bb8059c179a025f06f2807ae16f206a880e4c1bec0dfa02b9037f8143c00fe038501b481aa200e7000903bf80ca4064a0323019380cac0076047d023f8000406c20835016983dec1fe60431076481e640f2a079b0742819340c76032f05d680b04104e082300e48191c00e6039d017f8235415f602df03288190c16da01e307128067c1176020f010880aa402de01bd011680a7c04e6033280e4c193405821097032880dcc079603510321807ac027f0c190538401ce0fbe07d7030881f840fc6063f031b839f4199209ad0197818ec08fa047f021880b4c106a0361032380e7405fe10a70039840a406e60a49043880fec09120cd88039c18ec0c9a064f010c819440a1e0fdb04ad80e1200130329019280c8c0076047d023c811d4000207e303ef81f8406c20835016983dec1fe60009037d804fc1c3e0ecd015980b1c0dfa06ff041d803dc00e60384809fc0c9c0012064b000081f7c0fae062f03f081f8c06c20835001d80b4c1ef60cfd0668826b40ea6047d037d83b240d2a0329019280c8c06560479023a811fc1fe6043101e4820ec03920ae50415807c4043e06ff084b81bac073a02ff046a8047c0cfe0d3f000b829ec004a081300e180a84049e013f01b180f3417ce0b790516808b41602016f00b980f0c151903cd83ef81f8405fe0431023e811fc212e039d053d8204c1046082b03f180b4c10de022b063582c0402e60a8d01af830cc16ea03c5845483362027f06ff037d81aa41d2e086f0068806f418d60da702258233c16e9011f837580bfc073a06ff0411820a41056064b03ef81f5c0c5e07e103f1833f419a209ad03a9811f4023d) (ReplayFast.packedGroup 2 0x83b05a6841f4070e0371062b83dcc104607e303ef81f840862024d060e8254400d20be300648307c16c6043b051781f4407920f4e8126c00041d920361041a83fcc007602d307bd811fc08ea0479023e800240052032f05d6820ac1052007301b480bfc10760b4d083e80e1c06ea0c5707b983cc40fc602f501778307c08760a2f01e480f0c0d4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf31023e811e408ea047f03ef81f8418520def07b44093600020ec901b0820d41fe6003b016983dec08fe0475023c811f400120029019782eb410560829003980da405fe) (ReplayFast.packedGroup 0 0x3f7823e811fc000202d30108809840552108500dd40f3606c2083b041a80e1c1ee6))))
def a10 : List (Nat × Nat) := [(4,0xf007483041520a104c81840a0028), (20,0x1fa0f007483041520990308140062028), (57,0x3f41e00e906a83241820b405782a414a0a2050026410e0700308140060011), (78,0x7802b8062011), (143,0x7e83e81d80dc05e01f00f2075), (159,0x78038010007903881b80d006102b814009e020), (228,0xaaa0c205102781380920480108044010), (245,0xf607802f81700a904c821c0e0036), (248,0x7803b01b80ca06482300e004c), (294,0x3f41e00e906082bc15209903f81e40c205002000d4050011), (313,0x7f03c01d20e006082f015c0a905002641180800380184050010), (335,0x8083f41ea0d50608284132095), (336,0xf806a82d013209503e81e40e206802c00e006a024), (346,0xfe07003601ae0ce063027812c07f03c81dc0ac04f), (355,0x7f03e01e00e607003541920b805b0280132096044021c0e0068030814006a011), (371,0x110058028012208f04602200a00300100044018008), (372,0xfe07c02000fe07903b01a00bc05802780f807002f), (409,0x1fa0fa07c03c01d80dc05e02d010007903881a00b005001a80c0032014), (424,0x1f00f006702b810007f03c81c40d005802800e006e02e), (436,0x7e83e01e00ec07303901aa0c906082e01680b005782981440a004c825811808804381c40d00610280100060011), (470,0x7c03c010007903b01d00e206802800f4070030), (481,0x3e01e00b404001fc0f207603a01c40d005001b80d4060014), (482,0x7e83ec1e40e906483081520a204f027012408a), (484,0x3f41f40dc05281e40ea035), (486,0x2e00fd07803a41920c105a02bc1520a5050027013208703c81c40c205802000d0060011), (507,0x2e20fe07803a41c00c906082a414009904001e40c205e02c0140050011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdea80f3c0e7408fe07e303ef81f84086202d3046a83edc002e01b10015808041cd900e1841d81f8c0fbe07e1041a83dec066a036301b580d241026082b021d828bc066500d7841d820d400120361064d8315c01060f730039800ec08fe0ec900708035c0cde069100f28059c033202e4806bc038406c2083b041a80024070e0c9b062b8020c1ee60073001d811f408fe0001016983fcc01ae0069056183dfc20fa01b505808098418520af900f38422a036b016700da819ec036701e506924035e01c20361041d820d400120387062b8020c1ee600730014800ec08fa047f000081f7c0fc202d3084b819ec03ca00d7057c8098403660e25058081b5420fa0335017e835a414ee106280d9c020c06c208350004820ec1ee6003b023f8038400e6047d062b8425c0cf601e5057c80aa404c20211010680e1c01ae062b064d800a4000207e303ef81f8405a60f7b07f9810c41d92016f00b982efc062a0ac303f681f9c05f202f5017781a9420fa034901e18028c16ca082900d881b540d8e009900d94038610760835000480d8419360c57004183dcc00e60029001d811f408fe000103ef81f841fe60431016983b24073a02ff07bb801a402e600e10598819bc19a201e5057c8080404c203f70841842f201c303610004800ec05a6000107bb805cc00d202ff01ce820ec106a0c9b062b8020c1ee60073023e811d408fe0ff302188425c01c203350171808ac045a0671054080794034e02e581fb82be205c710970849407ce0cee0da303504038606c20009001d80b4c00020f7700b9820d41076008307b9811f408fe0ff3075b80bd400520ec9006483d1421ce0c5700348425c05de02ff01ce80e1c1936007303f181f7c0fc20f7b0218823541f6e01b1007082a641bfa0261084180fda01c3039d023e811fc0fbe07e1069f80b8c14f60d490409819d406c60da3034f4020e00e60029041d800240076047d023f800040fc607d703ef81f8406c20835016983dec1fe60431076481a540c5e0cfd037d819fc19a209ad03b6803840106064b0536840f40db20bbf018f803d402e600c9001880bbc215e01f303d2801ac1eb60c6b013981bfc04fb04f7078d80ddc1d210273852d80936033e0cab006f407ce1d920695001d811f40df60ff301b080b4c106a00010325840f4177e00c900b981f8c0fbe07e107bd829b40db200e1033f811fc19360387037f809cc01ae019f00f9820a4112e03490115823c201c306fb087883e320107000103f081f8c06c20835001d80b4c1ef60cfd0668801cc0cfe047d037d83b240d2a0029041d8002408fe07df0041801b40f4a00c7013e81bfc09ee0459052b8096401c206a905398093204fb006d037d81f7c14b600df012c803841466024d837583ddc038305a3085e4020e000207e103f180d84106a003b016983dec19fa0cd10039819fc08fa06fb033383b240d2a0029041d8002408ea047f03ef83fcc18ae0c9b01c381bfc01ae008303758059c03320229084b82c0400d2005f00328420404be02ab05df82b0c0382029b017c81ebc1f060761070c4020e0dfe07df03eb818bc135a0753033f81bec0fc20431016980d84073a02ff07bb83adc058e006900b982f1405de036301b583264212e0813000b829ec2152002b0172816ac082500738014820ec0012003b023e811fc000207e1016983fcc106a0361076480cbc175a0f31003983b8c0c96064d031d843140ca20f7300418031c049a064700b3808a414660b63013081f4416da027d065e409360c9602ff07bb832dc0b96006b00b9838940c85008381b0820d40012083b0039800041dc6064b07b983cc40ca20ec9031d800ec08fa064d0197800a408fe02d3062b80e1c169a0375031e802fc0456008303238059c212e019905198225c16c6026103e8841fa0107064d032580bfc1eee0cb700b9836940c85007381b0800ec05a6000105d681dbc10460835000483cc4065e0029041d811f408fe07e303f083dec1fe60ec9003983dcc0106006d0126830f40e060cd101b481bb4079a07e7017e8024c07f206aa81e6c2efc196e05cb05f1838940db503698318801b40fbe02ff07bb832dc0b460bc5036d82c4405bb020105b64093600da0361041a820ec1ee60f310197811f408fe02d3012681a6c0f4a00c7016e81bc406d207e7017e81abc14e60259006f82c2406ea035281b4c1f8419b60cd1031a801b40fbe0bbf065b8172c0b460bc5036f83474179902dd83f080d84106a0f31066d833441d42069b031a801b410760f730197811f408fe07e303ef810c405a60f77075b82354214e05d302d1805cc178a02ef016e83d6c19fe01b103684093600da0361041a820ec1ee60f310197811fc05a6024d01b481a4402ce03cd03f380bf40126068701fcc2be405520e1081e6c2efc196e05cb012b40da605fe0f77065b8172c02e60257871281a32049b006d01b0820d410760f730197811f408fe02d300638093404ae07e7017e8024c15f2020b013083ccc146606a4812bc2efc196e05cb05f18425c1c4a06d48126c031c0f4a006d01b0820d410760f730197811f408fe07e303ef81f84086202d3017f83ddc1d6e08d5065b8174c0b9605a300b980bd405de02e1016e8389414760d4900d881b0a01070361041a8002410760ec907f9800ec05a60f7b0000800a4175a007307b98208c1052082b079880cbc08fa0479023a811fc070e0b4d01ba80da405fe07e7004181c0c0d5606ed07bc808cc1a4a009380f283db201070001076480d84106a0ff3001d80b4c1ef6047f023a811e408fa0009001480cbc175a082b0414801cc06d20301017f820ec070e037505a683dcc1e620745012681b040d36066d035781bc4017e0167011782d8c048e07cb03e68098404ae0af90059802bc0126008303e0801de13d600768126c00041d920361041a83fcc007602d307bd811fc08ea0479023e800240052032f05d6820ac1052007301b480bfc18ae083b07b983cc4049a069100b38066407ee0c2901e6841d40d1503f7800480fdc0075) (ReplayFast.packedGroup 2 0x103f0820ec106a000901b08326c01ae0cdb066883a840ea60073034283b240d36063501c38315c01060f730014800ec08fa0479023a811fc0fc607df016983dec1fe6043101ce80bfc1eee0eb70853801a402e600c905e28439c05de0f45007081abc01a601e703f480cec17f206df0172839b40da2026101fb8420c19fd02e5823a806c41036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2e5836f80e5c02ce0685034d80d84106a083b07b9811f408fe07e303ef81f84086202d305df80c54158607e7017a80bbc0d5e00bf053983e641e8a02610172839b203cf) (ReplayFast.packedGroup 0 0x4a3005703578094414e5))))
def a11 : List (Nat × Nat) := [(57,0x1fa0f0074830415e0a904c81840a0028), (59,0x2980e406a033019008402e014009c044006), (65,0x1fa0f0074830415209903801840a0028), (73,0x5802bc1540a604701fc0e206f), (107,0xfd07803a41820a904c81fc0f20610280100050011), (112,0x1fa0f807803981c80d506082fc1700b705a02a413808804382000f207103401600a003501800a0032014), (217,0x3f81e008003f81d80e206802f014007c02f), (218,0x3f81e00d605702000fe07903b01c40d006102c814007c021), (224,0x2aa044018209904501400820300178080032011), (243,0xfd07803a41ae0c105482640f20610280100050011), (249,0x1f00f006702d815c08003f81e40e206802c014009c038), (294,0xe004001fc0c2058028013c08203e01e00e0060020), (296,0x7f03e016c08003f01e40d006102c015c07002000c8058028008), (299,0xf0070033816808003f81c40d006102c0140068020), (313,0x1c00c105e02e01600a004001fc0c2058028013c08203c01c00c005e020), (318,0x7f83f41e80d506082e01600a004e024811407c), (366,0x8883c010007f03881a00c204f), (369,0x3f81f00e607003601ae0c605b025810007f03c81d80d006102c014006a020), (370,0xfe07e83c01d20d5064830417e0b405702a41440a004c821c0fc07903881840ae05002700c0030011), (507,0xb883f81e00e9070030415209904001e40c205e02c0140050011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cf086380474027602db000d82354184e033b05a140126007a0361041a800241076008307b9801cc0052003b023e811e408ea047f000081f8c05a60f7b07f983b24009200c5006b8174c036a063b034d8087c10560b0b0459406d600d605d300b980d84106a00f5041d83dcc08fa0479023a811fc0fc607df03f080b4c0f4a00c700da808b414da0c4306fe8082c042200df00dd803641e360a23036f408b6107606510323813dc043e0a5703c7818f403e7022f05b1406d6018e07a50035805cc06c20835007a820ec1ee6047d023f81f8c0fbe07e1021880b4c073a02ff075b8171c05de01b505368310c1bfa020b01088098401be01bb006c83c6c210501b5832883c6c20520ab0806bc20ec000207e301b0820d4007602d307bd83fcc08620bbf081e81fb40ca210df01a4820ac043d00c58024800f406c208350004820ec01060f730039800a40076047d023c811d408fe000103f181f7c0fc202d307bd83fcc08620ec9062b8326c070e069b07508194414da0c43081e81b7c1bfa0bbf018f8098402e60031017782c0401c20aef0357808bc0de2039d0540810a410360bdc8024c00f406c208350004820ec01060f730039800a40076047f000081f8c0fbe07e1016983dec1fe60ec90024803140c760a6d0621840f40d1a0dfd05df8067c042200f500b9801ac037500c58024800f406c208350004820ec01060f730039800a40076047d023f8000405a60f7b07f98031c018a006b07bb82efc1586103d031c8191c0c7a016706d140316018e07a5041d83dcc0fc607df03f080b9401ae063900f9829b415860677007a838920093003d01b0820d40012083b004183dcc00e60029001d811f408fe000103f181f5c0fbe07e1016983dec1fe6043107648315c193600c50024818ec1e120a6d0621840f403ca0a5b0346837f4177e019f0130805cc009e0897051983694045a0691034382a04073a0ead084340126018a0009041a80d8418ae003d041d8020c1ee600730014800ec08fa047f000080b4c1d9201b500b983f3c0192004901a88079415f2026105198191c0d6e108881a8c05cc0fc607df03f0820d41ef606390339829b4188610890130837f2009300c500da801240192017301b0820ec106a000901c38326c18ae003d004183dcc00e60029001d811f408f20475023f800040fc607df03f080b4c1ef60ff3021883b24073a02ff075b80bbc01c201f300f28368c15f2063d0130829b414660b010350808b41502081b045d407ce0c720671053680d42036b00c501b0820ec106a000901c38326c007a008307b9801cc0076047d023f8000405a60ff307bb82efc1586103d083e83dfc0c72063d00da802fc1b4500c58004820d406c20c57001e820ec01060f73001d811fc000207e303ef81f8405a60f7b07f983b24018a063b0536840f403e6068c8062c0024106a0361062b800f41076008307b9800ec08fa047f000081f8c0fbe07e1016983dec1fe6109700628191c14da103d036a807ce177e017307124031606c2083b041a80024070e0c9b062b800f401060f730039800a40076047d023c811d408fe000103f181f7c0fc202d307bd83fcc08620ec901ce80bfc1eee0eb700b98032405ea02ef07128038403e602e305368405a007b0361041a800241076008307b9801cc0052003b023e811fc000207e303f080b4c1ef60ff30764800f40d2e0c3d03408334406c6006d03d2802ec05ca0703078d8036401be020b0614837bc03f6078f0846402ee017600c5056181aaa06c7068101b0820d410760f7301698315c1936070300f282be405520363003483ddc1586019081b1c0aa404220681016980d8403ce0191037683de412320ac280f3c08040fbe07d70318826b40ea6076d021880b4c073a0f77085382f14217a002b04e781694002a0391036d80f9c11d9003d81b0820d40012083b004183dcc00e60029001d811f408f20475023f8000405a60f7b07f983b24007a006d00f380d8c079a0691034d8059c09ee0f1b052b803640d0e00c10539808bc1cc903cd81b083fcc007602d3041a83dec0002047f023a811e4001200730041820ec1ee6003d00368079c06c6002903f1810c4079a00f502d18174c0b8603f7022c8087c041603f983c7807ea07ef0ea1034281bc404a20753063e83372079b036107f9800ec05a6083507bd8000408fe0475023c8002400e60083041d83dcc007a006d00f380d8c0052047d03f182efc158607ed01a4820ac079a045906768087a079b00c703d281a140de206af01b4c407c1611036383f1810c4073a02ff07bb83adc0b8e05a302e98170c04a204f705348040204a30ea103428000c1ac60cff036f82f4c0da101e7801e801b406c208350004820ec01060f730039800a40076047d023f800040fbe07e1016983fcc1d9201e70598819bc19a201e5057c8080404c201c107bb82b0c0d2206870060828ca03cf003d003680d84106a0009041d8020c1ee600730014800ec08fa047f000080b4c1ef607a5006380b9404a2067b07bb8175403cd0251806381f8c0fbe07e1084b828cc01ea0c2d012c83ccc0ce101e781b0820d40076047f0004820ec0052008307b9800f400da07a5006380b941fe602d30000801cc01ae043101ce83ddc01ea05c300f38094205cb01e5052d83cb204a3103f05e9819d203cf036107f9800ec05a60001023f80024005200730041820d410760f73001e801b401ae00c703d2811f40fa20c2905b18082c194a03f6806bc059c02e60f770561819ec0d4a01e5067083cca007b0361041a800241076008307b9801cc0052003b023e811fc000202d307bd83fcc1d920c9b01c38035c0d36068500f381bc4007a0069056180b940d5e0c2b005f83192007b083b041a8002406c20c9b006b8079c0de20167000081f8419b60cd1003981a141d420ec9034d818d4070e0c57004183dcc0052003b023e811e408ea047f03ef80b4c1ef60ff302188345405ca00c905e2800c404a2031f0177803840d5e0a73001e83daa04a30167018080bf404a1) (ReplayFast.packedGroup 2 0x73004183dcc007a004904b881a5c0d7a06690318830f40c9a0f89034082f9419a20a6d0621840f40fa20c490385826b40db60bbf018f8082c041a076d001881d6401ea02ef0477804f400b6001b0381813dc1e360c9b046d80364017600de802dc016c00c60410800dc067c03d207590107808140fa207e303eb80b4c119208b705f180154030a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcfd037e833440f56021904d6843ac0eda003100b9800a6019210ae800dc00240076047d023f800040fc607d703ef81f8406c20835016983dec1fe604310764820ec0052) (ReplayFast.packedGroup 0 0x7b))))
def a12 : List (Nat × Nat) := [(13,0xfd07803a41820a904c81840a0028), (20,0x3e016807d03c81a00c205801a8090032014), (30,0x3f01f00f006c03541840c105c02d01440a004c824811408804202000f2070034018406a00a), (45,0x1bb81840a204e01840b404201d0088042019), (93,0x3e01aa0c1050026411008703c0104072035), (243,0xaa817107c035c1aa0c905c02a414009904381e00a003501800bc040011), (249,0xf807802000f207103601a00b005702800e006e030), (296,0x3f81e00d806a832418c0ae048022010e08003f01c40d00500240080032011), (370,0xf006082f01700b005002000fe071034014008203c01c00c005e020), (436,0x1f008003c81a00c205702080f007003701a80c005e020), (508,0xb803c01da08003881a00a0030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f827f82a5c146a038502fb80eea0037000103ef81f5c0c5e07e103f180d84106a003b016983dec19fa0cd104d68002411fa067f076481a54122207e9028f80cec0fe207ed019c80d14103e076f0413820ac11ee0ff30218814d4003601730018801fc063e0f91007a81e4c00d20bc500da8116401ee00e3086a406d60ea6067f03c981aa40fae0431037f837a4215a02c7036c8070c13a2010905ea401fe0c5e09ad021880cac064e0329032581e4c217a0f5d00e180e44215a03bb02ef803da003707df03eb818bc0fc207e3067e83344135a06950354802fc0cfe076f04118209c1056043105df82ef4186a032b019380bd40c96079303a98006c00fe07ab010c82ff401ab00a500958008c20d60749060082e1c0d95007f833f80c9c0c960793019280c8c065606a903f1833f4104e082b03ef81f840862021f037f837a41d2e022b006881b6400fe01bb00e18097c054e106b012480a6c07760c6b04678296200ff08230413820ac0222016701dd81bac14f60a350207810541026037d05ba830cc19bd001b833f82efc064e064b03c9810c4177a02f5019280c8c06560c35029581f7c0fae062f03f081f8c19fa0cd104d681a540d5200bf02a2814fc0036007f0187842bc0dfe06eb084d805bc1131001b817a8148c064e064b029080cac0a5a057702c681aa414aa067f02cd814c40aa20529029c8150c0af6055f03f181f7c0fc2043102b58146c18f2058102c98087c0b3206ff06f483a5c0456109700688156c0db2057102c38159c0dd605470171829f402de016d02a98250416ba0c0102b2828d4081e0415020380f5407ae055901c0815bc0b0a056302ab815fc08350009801d811f400360009001e81bec05760700801ec0b04057206fc8004c006c0012003b023e800040fc607d703ef81f8406c20835016983dec1fe604310764800f40df60971034b81af40cd20631061e81c0417ca0cd103e781eac0e1609ad03b6803540062020f086283e2414da0c430771840f420860759036d81a04063e0c0503ca804f405de020b010682e1c165600e5002d806d419d60ed70863802ec1ac200de8107c0354000207df03eb800ec08fa003d031881f8406c20835016983dec0fc60c3d0668826b400360701037d8002408fe079b003482f140ea609310100800ac004605a302d483b5c104e082d05d6830c40d0203e7009dc00540db500d5801d811f41d92003d034b8006c0e0207ab037d8002408fe0001016983fcc106a036107bb82efc1586008303f681f9c0d56079b01a4824c4104e0823010580aa401aa0703083d8326c161200d7852681a0201ab079b03558035400da00bb05d8403560d5606ed0119806641936038700c88035400e70093014b400f600360009001d811f408fe000103f181f5c0fbe07e101b0820d405a60f7b07f9810c41d92003d0039805cc01ae0b31030e81a6419a209ad009d818ec1e120c43082181e541ce2068b0106808440eb20b870072806d41dae01e9803582c92036b02d301b083fc202770699030e805cc0f36006905e281d4c1262020101088008c005605a302d4800741dae0b2504168248c0d1500d78039805cc1d92036107f9800ec05a60431041a83dec000207e103ef81f5c0fc6047f023e800240036003d00648035c02760f9906dd8193c131e06bf033581db414da0c430771840f42122104305f281b740d9e0683018f8082c041a0261038581f440eb202ef0580804f411de005b00da81c14193607a505848037c0b9e06ad006c82de2036b064f041a843641c4a08290610404ee01ae007300b983b2406c20ff3001d80b4c0862083507bd800040fc207df03eb81f8c08fe047d00048006c007a079900da82eb41dc6013b04138326c0ca101b583ca800041fe6003b021880b4c106a0361076483a140d06103d087380bd4063d013b806b801cc1d92036107f9800ec05a60431041a83dec000207e103ef81f5c0fc6047f023e800240036003d019782eb41dc608230327840bc04c20244806bc01cc01920ec9001d811f408fe036107f980b4c0862083507bd800040fc207df03eb81f8c0012001b001e83f3c02e6079b003483e641b760d9b035f819ac0c66003103a98000c19a20f4501098086c01ae05c302d1833fc00460f5d01008093c072201fb057c82c0401e300f103e5804760f7e09ec806bc006c00e60173001d811f401920ec901b083fcc05a60431041a83dec000207e103ef81f5c0fc6047f0004800f40f360f99008e81c141b360cd106dd8000c00d20479023a8326c01ae0349058582eb40fda07f1019d8384c0d0601b5085e804ec049e0e490377406d6105a0dbb03a981e6c106a108f01768080407ce0d4b0015404ee0d06079b085e833fc1ae2024f036781b741c920e7e808ec00040fc207e3000d80d84106a003b016983dec00e60173023e803241d920ff3021881f7c0fae047f0004800f40f360f9906cd833441b76000303a9801a421b20827006b81e940baa05cb02d18143c1f5500d784148209c105600030319801a40f360383076b816a419fe0f5d036780e441f350073876480d841fe6003b0169810c4106a0f7b000081f840fbe07d703f1811fc08fa0009000d800f41eee0bbf056181fb40fce07ef01a48209c0106079b003981a640d22068703e7824c402ce022f015482d8c01820383064d80e1c1dae0469023381a6c01aa019905b280a5c188a068c8041c3fcc06c2003b016982efc00020431041a840f421be064e8039c00ec05a6083501b0800041fe6000905df81fb40692076f04118209c08620315017a81f9c15860f77076483dec0fc207df03eb81f8c08fe047d000d800f40f3600730041841ec193607a500638035c023a016707cc81ab406d20682808ec1e940dde067b0352808641f0100d7806381e9406e60a4d01aa807b415f2020701058026c161200c5810c81ab201070705037881abc0f9e0167005f807ca00e7079b0024809841bde0af90031c0794012606828024c41f41602016703778028c0d49003d834a818bc0079) (ReplayFast.packedGroup 2 0x64b05fe81e4c0ea600d4800dc00040fbe07d7031781f840fc60361041a800ec05a60f7b067e83344135a0009047b81aa4122207f103f680d140ede0827041583fcc1d92001b027f806d40bd205d1060380e0c070a0815019182a5a036b0695021882efc16660bbd019180c940c9602f503a9801fc0f560219030782ff4180203bb0095832540d95))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22d82d1816a40b5a0ed6810dc192c041f0793085e406d6007602d301b080cac00d20f90806ac1a540f5607df03eb818bc0fc20cd104d6810c4177e0bbd019580c9c05ea) (ReplayFast.packedGroup 0 0x53701b5010d80c9c170a))))
def a13 : List (Nat × Nat) := [(4,0x7803a41820a904c81840a0028), (13,0x3f41e00c1054826410007903801840a0028), (30,0xfc07802040f2061), (36,0x5e01f80f806b02d810007f03c81a00c2035), (49,0xfc05802a814c08e03f81f00e206f), (57,0x17e07f02c015e0aa053023810007f03b01c40bc03e), (63,0x7e83e41d80e806c03541920c606082f01700b004f027012a09204502200f8079), (65,0x7e03e01e00c1054828013208003400a0030010), (98,0x1f80b603c81d406c035), (106,0xafc0f007403541920c606082e016809904b022010e07d03a01c00c205001b80bc048018), (107,0x7f83e01600aa05302380f002e), (120,0xc403b81c80e206f03681900a804c0240114084022), (142,0xa281dc0e406f0350190084022), (157,0x1f00ce03c00bc02200f), (218,0x1e00e806082a413207003080a0042019), (244,0x2c00e003e81e40c20580280134082019), (263,0x55408802401140500178080032011), (269,0xaa8110078024011407002800bc040019), (278,0x1f80f006082f01700b0050026412208003c8184032011), (333,0x2aa04401f80f007403081820bc05c02c01520a204c824811408804001e40e006102800bc050019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6de80eac09a40546069e80e8c19d40546103e803fc032400d2082b03f18209c043e017303b781f5c0fbe07e1060080eec1132029b01c88101c1462007f016381d7c03be022b00e88075407ee0a5b07a8807941bda0de101098117c085606c7031581adc0cc607d103ab8378c190a0dd500c2804f4198903f78034819cc0caa061b033a82cfc0fa2075706f182614030a099f04d9826c407af0cd101eac3d74135903cd848881f7c0fc2079503cd83c2a0613082b040f81f8c104e0339010f80cec0fe207ed03ef81f8408620327019180c941d0a0a31050d813fc061210c5031e818e41c1206510816808ac01a20373853e8069c1bc103098413820ac0fc207df03f18207c067203230192828c4143604ff019383a140652032b010f80cec0fe207ed021880b4c06120c01014d81a2c1662066f034d81f4419a201e500fe80804217903098413820ac0fc207df03f18207c067203230192828c4143604ff019383a140652032b010f80cec086201d9083883124061202a3083981b42053700c90742805cc0fae07df03f08300407760391003f80a6c058e022b07a88079401a20ded01e483784089603ff00d3806e408560211064281b1a058f07d703ef81f840c6a0ea1066d801f2053708270415819d40d0a07d103ab808ac1bc6044b026c80f24093e040501ae8130c047f0429033d4077e019201730128808ac1e520da30171819ea00ff061f06bc8393c00fb0cd107ae400fe0036000101b0800ec05a60009048880cec0fe207ed041a80d14103e076f04118209c10560f7b03f181f7c0fc208fd047b83fcc08620ec905df82ef4186a032b019380bd41d0a007f001f81f3c02ce007d00ef82cc419a2023f00ec824b4048302010835408fe0c3a07cf060080eec0d16039100c18390418aa024107194077e0862032700b381f3c1d0a0325019180cac0fc607ab010c80a6c03be01d9049680804040e106b05fe835d203bf021903d580c9c02ce07cf074280c94065607d703ef81f841802089900ef802fc17fa0adb01038029c014a018300fe8414c1a3601ed060d81d4c189a106080efc08640f5607cf034f8077c2209016783e783a140c76063d031c81eac043200bf05fe82b6c040e018300fd830140c8201d9071f8190a00fb001b001f81f3c06c20835001d80b4c1ef6000103f181f7c0fc20009047e83fcc122207ed05df80c9c1d0a032b061a810c4177a07f103eb83b24016a0c0101dd82264080e007d0598818740d160cd100c183904135a0e2900b3822841cb60690803ec000406c2003b016980024122207f107f9810c41d92083507bd8006c0fda0bbf03f181f7c0fc208fd019383a14007e00b5060081f3c00fe0bbd017a80c9406560c3501a281dbc11ee07d703a281eac0432029b01638077c017e0bfd056d8081c014a012b00c1807f41a020943068d819740ea60d19003e8278203bf021903d58187c1af2069f06688060c1c82023f056d402d60f9e01d901ad824b2007f007f000d80d84106a003b016983dec000207e303ef81f84001208fd07f9824440fda0bbf019383a14064a03230195830d408620bbd019d81fc4068a081f03b78208c104e082b047b825240fae0ec9034c8384c0d06064f06b881b74007e00b501dd81054080e01df027c8131c09560a6505838226c20a101df83418306c045600fd8068837b41bc206ef0066c069c085500b5832783a14000207d7001d80b4c03b2104906c5400fe0c9e033b0341835c40dba098f05f281c2c0d3207d70709802fc0fc207e306cd833441b7607530319819ac0d7e0e85017a81fc40fd207ed019c81d140fbe04310169820d406c20e6b01b98076403a201d5060080eec0d9e0407020b81f44137a0979011e8059c045e09c107218061402f210c700cd8084c007e0977005a8077c190a08b5009e83702016b09ef04f8803f4198209cd04e5400fe138e09c5005a81de40f4609bf0613825cc007d00b584e48270c12ea0973001f8309c0ee200cd0048827740169003f801f8004c137609b880cdc08bc02ce00bf01248097c04aa01bb05fe8066c0f460c2681b9c1a64017e07e103f18366c19a2064f031981f7c086202d301b9805bc20e20b8d0860831241c72038b01c0c111c11850373860080eec218204070130829cc047b0a490377401fe1fe60361001d80b4c00020009048881fb4177e03250191810c4177a001b03f880ce4106a0345040f8209c10560f7b03f181f7c0fc208fd0764828c400fe023d0250813fc0c1e04df01aac103c0775023d876483fcc00760361041a80b4c1ef600010004824440fc607df03f0823f4068a082b04138207c0036007f019c81fb4177e03230192828c4064e0e85021882ef4067607f103b7823dc06aa06870337818ec047a01d9060080eec0d160391020781054172204df0106804a409ee1053034d408f6064e0ec9031d800040fbe07d7030e81f8416620cd104d681d4c06c20835001d80b4c1ef607e30004823f40cde0e850195824440fe20ff30218824c40402020d01ad808f416320c0105ed40d560f9e0361016981fb4177e03270742810c4177a033b03f881eac0432035500c3818f40c7202070053807ec20a601d9032880eec09ee0369820780d8e082a04de81aac08640f560327074280bd4064a07d703ef81f84086202d3014d80b1c03b20c0101dd80e44081e0415026f813dc06a20bfd01038029c02561053060840d461c9e069f035781d4c170e01e5010683212058f07ab021880b4c12620207010680d6c17fa0c0101dd831a40d3d029b810c81eac0ce20bfd0103804ac1bde01d9060080eec18d20674803fc1f840fbe07e3019c80d8405a607ed05df80c8c064a0a31019383a1406560c35021882ef40fe20835010f801fc1436029f026c8103c077601d90838807ec1892107305f54006e00020361001d80b4c0012091103f881fb4106a034503b78209c1ef607e303ef81f8411fa08f703eb83fcc1d9206950317833f40d52067f0668826b4003606fd03d58086401aa003105fe802940535) (ReplayFast.packedGroup 3 0xbcc38240ca20a5b0323808ac06e5007f80e8810c4063e02ef007a820ac0fc60827010f81f5c0fbe07e10034801fc0b4605a5017682b5407ce038701dd816840722040f020a8101c09b20a2f05188206c03aa01df00c28030c02f101858361837a40da101798034805cc0fa2075706f18416c030a0179010280824041a02110863826541792092b00dd826340856105903784077e1c9e06a103a98000c17f101d58338819d40d0a067703e8808ac16c101d182e88237200ff082b03f18209c043e007f0343819bc0d360a5b0115837b41bc20e690348401fe00d2082b03f18209c043e01730064801fc03b20007067f807441ae201d506d181b440546))
def a14 : List (Nat × Nat) := [(13,0x1e00c1054826410007903801840a0028), (31,0x1e00c105482641000790308140050018), (62,0xafc092048022810805002200d406002000c8044014005), (63,0xfd07803a01cc0e406a832418c0c105c02d81680b005702941440a004c825811c08c044021c10007c03c81c40c20500180098032011), (90,0x7c03c01b00d506082d01520a2050826410e08003e81e40e20610280124060011), (102,0xd806b834818c09603f81840be056), (126,0x3f81f80f006c034818c0ae04b02000fe07c03b01c40c205001b80c005e026), (179,0x7e03c01d00d806482d81680ae048022010e08003e81e40e20610280090028010), (188,0xfe07c03c01cc0d806303041780b805b02c015c0a004b024010007903881840a003701800bc04c010), (205,0x6ee2d383e01c00c205a028810007903a01840b4057028010806e0350120088040014), (232,0xfd07c83041700b005002640f2019), (286,0x7f83f01b00d206302580f8056), (287,0x7b03601a40c605702580ac02e), (288,0x2bf05c41200870280124060020), (355,0x3f812008703f01400880350180080032011), (388,0x3f41e00e806a83241820b605a02b81520a7052828814209904382000f807903881840a0019), (424,0x3f81e00cc05b0288138092045021010007d03881840a004401b00c005e011), (426,0xe806e83601aa0c90630254110048), (433,0x10007e83e81d80dc06a8314178095), (436,0x8003f41f40ec06a8314178095), (448,0x76035419e0cd06202300ba04c), (486,0x1d00b8054828814008804381c4062028), (490,0x2aa0240114084028011006a030010006402200a), (491,0x57e0490240114084028011006a030010006402200a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6903cd81f5c0fbe07e1021880ca406be000702e18061404f210bf06f78049c0212104f065c80d440d15018583cd8061406520325019181f3c0fc607df03f0810c402f6026901b98306c0612105b033b80804040a01e500688364206e70431062f813e4093a0ba5048480e1415660853027782fea06bf00690218830040776029b01c88015400fa029380c183152034f006902188177c17e60c0101dd80e440015016783cd80cec0fe2033903f181f5c0fbe07e100b38366c0d3206330341836ec19a20d71085e83d740dba020101c8805ec2182010901dd4059e0f36021f05f981c0c187a0d7b034083344217a011181008023c20a5007f801f8006c00020361001d80b4c00120911019d81fc40fd207ed041a80d140ede0f7b03f181f7c0fc208fd047b81f5c1fe60431076482efc177a0c35019580c9c06460325003f81934218a063f0308818dc0c7a0bf3073e82b7c1b360cc903e7826b4025201670321805ec0c8201830570803941bc60111081c405ee071603e101e04059e06c202d3021881f5c0fe2033b03f682ef4177e03270192818f4064607e3031f818dc15be07e108628193417e60d9b0094818ec0f5607cf031c830d40fd20c0501848081c18be04a500c3404a60f9e0639032683a14180203bb032080e44082a018305708317c024206510106804a420a5007f801f80d84106a003b016983dec000207e303ef81f84001208fd07f9824440fda0bbf019383a1408620bbd017a80c940646032b061a8006c067607f103f480ce4068a081f03b78208c104e082b047b825240fae0ec9003f8059c034e029300bd809e41bde010900898413c217e068b031280d46197a0cd10852409e60fae07df03f080804041a021105978412a02f70bbf019380cac1ae20e85021882ef4186a032500d3806140f9e02f5019181f8c0fbe07e101c580f0407c2026903468189c04f2018300c48062c02f603d101a8835c40cbe06b3031383a141836105b00f280804040a08b505978408a04f307ab03e7809e40f9e0745060d8416c1bda10268149c3b24177e032b019383a1408620bbd061a80c94034e01850149819d4209e01830498840e4116102938338819bc177e03270742810c4177a02f5019280c8c06560c3503f181f7c0fc2038b01e080f840cee029300c18062c07a2030901a8c32a418be04f9024e82e9410a6085d082640c260f9e0327074280cac183608c90088840da052707ab03e7822dc18360279862f81294200a091e80c2c1f8c0fae07df03f0810c40d2e0631061e8334420d60b8d010080614214901a783e783a140fae07df03f08300407760391020a8101c00160c5f05e88306c04f2035100f2837b401a2023500fe83784041a01a705c8810ac0d8d027983e7819bc0cea07ab00c182e44041a01cd0142807f4114201958149809e2001707cf074281a5c0d0206cd000581eac0eae020d0093812b4122d0167874280cec0fe2033903f181f5c0fbe07e105f9828c40c620c3d06bd83344135a075300b382e3420d6020104ea8061602120dee80b3c1a04180203bb036680e44081e041505c88137c041a0129027b8414c0e05007f81b080b4c0fda0bbf019383a1408620bbd017a80cac186a033b03f880ce40fc607d703ef81f8400fe0dbb06cd818cc1c26068303a9833441ae206dd007e80eec07820b8d083580f8420ba09d4807ec1c040d06041502038317c17a20705011a803f200ff0327074280c940646032b01b08087c17e60a310381839840c620c3d06bd81a0414360ded0668835c4053e09ad036d813641772044b01af81b340fa20e28801fc006c00020361001d80b4c00120911019d81fc40fd207ed041a80d140ede082707bd81f8c0fbe07e1047e823dc129207d707f983b240d52067f001f806d400fe0f91005ac0c9c0c95007f821881bec17e606fd0317833f419a209ad03a9801fc064e05a302d2816a405da0ad501f38326c077606cb036c81bfc07220bde803fc1e4c0d2a062f067e83344135a0031005e810c40df60bf3037e81eac0cce10bd07ae8070c014a039105fe80284077604a500488176c02e200e5062f806e4178601bb036581bfc031201a5083a83862007f0695021881bec17e606fd03d581f7c0fae062f03f081f8c19fa0cd104d6819fc177e0bbd061a803541666032b019280bd4094a064b062f82f440f260753037f808d41bce06d9001f82e3420d609d501c880394078203e10365400fe0c960753037e83004077606cb04a680e4403060b91071480a1413b201bd013c806541c39001b800080d84007602d30004824440fe207ed041a80d140ede082707bd81f8c0fbe07e1047e823dc1fe60ec9000d800fc00fe0309005a8077c0862063b00b380bd40062002f018f80c941d5500b5841a80d84030a006903cd81f3c02e607d703ef81f8405a6083501b0802d406e605db00ec8177420ed037382188285c0536046902e580e0a016b079b03e7805cc0fae07df03f0810c405a60329014d817740169029b80348300407760391014d40c2600fe003f00b98006c00020361001d80b4c00120911019d81fc4106a0345041383dec0fc607df03f0823f411ee07d707f9810c41d9205e902ef817940ba60c0101dd80e44061201df03e7805cc1d0a063b031f818dc0c7a06390320808640192018307a8819441936032b019180c941bc60adf057040c260bca07cf03eb81f7c0fc2079b0034816bc0537022d003ec1a2c0c4a0cbd003e8346a045b075700eac060c1bc5007f801f8006c00020361001d80b4c00120911019d81fc4106a0345041383dec0fc607df03f0823f40fae0ff30764801fc1b760d9b034c8334403aa10c500efc0c9c170901d58218801a402f201858193808b202f3068303ca818cc1eba10bd06b880e44040206dd01dd80f0403b203e10860401fe007e001b000080d84007602d3000482444067607f103f481fb40672083501a28207c104e082b07bd81f8c0fbe07e1047e823dc12920ff3021883b24043e030901e68074400fe0f0b078282e1402f1) (ReplayFast.packedGroup 3 0x7ec08341722069f033a81b0c1bce06d08056c03f41c25005783cd80cec0fc607d703f081a5c187a0681036681b6c1cc20cd103e88079c1b51000b803481e6c067607f103f481fb4067207d703ef81f84086202d3041a80d8402ce07cf00d38049c063e02f501778002c0bb6000702e18326c070e05c1002b805ec04f210bf06f7807f4021201d300eb8300c20a9005780b88001c0f9e006903cd81d1404d2105b01008080c040e02110680841ac165e002300dc82cc419b60787005e82ff401420057010a8088404de00ad081583752001707cf003481e6c08620c0101dd8285c06be0391020a811a41966000a8093c069c0f9e))
def a15 : List (Nat × Nat) := [(5,0x1e00ec07403901aa0c906082f016c0b405702a81520a7051026412008704001e00e20610280090032011), (13,0xf006082a413208003c81840a0028), (31,0xf006082a413208003801840a0028), (43,0x3f81f00f006a83381980c905c02d015c0a9053828814009904382000f00710308140040011), (62,0xcc05a024812008a04201400980440180080032011), (63,0xf006082a41320800308140050018), (86,0x3f01e00e806c035418c0c506082e015c0a9053825812a08404001f00f00710308140060026), (90,0x1e00c105082640e0010), (126,0x2e20fe07803381980b605702000fa076030811004c011), (136,0x4441e00ae04001fc0e205001b80c005e026), (148,0x2d503c01d00d806a832418c0b8057027012a090044021010007d03c01c40c205002400dc04c010), (179,0x1e00ec07403901b00d506483041780b805a02b81520a7051024011008704001f00f00710280080032011), (188,0x2aa03f01e00e806c03541920c6057024011408804202000f8079038814006a0260100064022005), (189,0x7403601aa0cf066832418c088), (202,0x2f80fc04001fc0fa06f036017c0b803c), (234,0x70033010007d03601840b0050026811004000c), (239,0xe806103041700a905102641240910450220050010), (278,0x70033010007d03601840b00500268110040011), (329,0x6602400fa06c030814009a0440180080022008), (333,0x1d00e006c03541920c605a024812008a044021010007d03601840b005002400c0032011), (431,0xe807003541920c605a0264124090045022010808003e81b00c205002400c0032011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e1035c819940fc6099905d9833441d3e076d03a981e6c0fae074503ef81bdc1462015303c78218c10be0c2503648292c0402020901068352419fe1065000981d240242044b0479813dc0df201310115803441bc200af00b0842f401fd0153837b820ec0cfa0479023a81e6c106a021f037c83a5401a201e5046c81b241cda0c6d041981f440103077504ed40066000207e1000480ca40d72066503f180d84106a003b016983dec13320bb3066883b240d260e9f03b682b9c0ea6001b03cd818b4064e032b03eb81f7c1fe60431004081f3c043207ab000c8244411fa07ed03f880cec1a1e067d0462801c40dae093100fe805ec03b20d3701c883d74177a02f505fe802941bb209e0800cc208c06520693074f81db415ce075303cd80c9c065607df03f0820d406820c2501008081c0046002503a382ff40d4e0d69036b833ec00320141881a819f20103081f0413820ac000207e1000480ca40d72066503f180d84106a003b016983dec13320bb306688006c15ce079b031683b240d260e9f019280c8c064e032b03eb81f7c1fe60431037b80204122208fd019c81fb40fe2033b0687819f4043e0a3106b881be40dae00d100f2805ec18da06c906428080400e21065085e80f240776040f05de4020600120329037b8207c104e082b000081f840d72066503f180d84106a003b016983dec13320bb3066883a7c15ce0753000d81e6c0c5a0325019180c9c065607df07f9811fc08ea047d01a08087c146206f9050d80df401020bc50094c33fc004606c9010080a8c024f0af90042c078c0dad0081837c8208c1d3e075303cd818b40cca06b9076481a4c0fc6074503ef81f840862007f033e8364c03ca0d29057c81b5c0402020d013080e5c17a60023001281b240e920d6903e881a9c0242086f022580f2200ff06f9074f81d4c0f36062d033281ae41d92069303a2821ec15f2020101048098405521065001280b8411aa03530374834a4010a0081011481b5c16020297014e831c402c20f2303534006e0012000103ef81f841fe6003b021880b4c106a0361037980ca4017200d5007b8006c07de0fc3000481bcc007603ef01b0820d41fe60431000081f840fbe0329005c8035401ee0ec9034a81f5c0c5e07e3016983dec19fa0cd104d681db40ea601290176820c4105a0829086d80d24175a06ff019a81fb40fe2067f004e8296c0d520c35018f800c4178a05a5003f8049a025307df03eb818bc135a075301f781a540eda0329021880b4c106a036103f581f9c186a031f001882f140b4605a5062b8049e11da06fd01c8803f613a610d4807bc1bcc1fd2050d037f8430c1fd500d58194800041fe6003b021880b4c106a0361022080bbc063e094f05d4402e6001206f30194800041fe6003b021880b4c06c206fb023e814241f8209110056c32cc0fda07f1052980c7a0037064b076481a54000207df03eb818bc0fc207e301b0820d4007602d307bd833f419a209ad03b6800240de6032907f9810c4003603450488823dc11fa082b041381fb40fe2033b0354819fc013a0c35018f836b4017e003101778436c0dfe0a5b003f81bf421aa00b90052802bc008a021a803fc140c087e0c57046d843341f7d001b800081f7c0fae062f03f081f8c06c20835001d80b4c1ef60cfd0668826b40c960753076481a540eda0009037980ca41fe60431023f811f40036009d003f808640f5610eb0064800c401360f11051d401fe0c96001b004e819fc00760479023a800240de60329000081f840fc60361041a80b4c1ef60cfd0668818bc1d92069503ef83fcc086206fd041d8140c087e0c5701c48236c16ce046f0063803640db2081b000a8015c069207ed061a82f1400ce0b0c802bc10fc10560829050d82da41461001b801d811f408f20475023f8192c1d920695000081f7c0fae062f03f081f8c06c20835016983dec19fa0cd104d681db4001206f3019483fcc0862032f05d6820ac104e0829000d808640f5610eb0064800c4178a009b051d8029402d2005103758319c15e5001b819481f8c0dfa0503021f80e2414360b6905178307a0013000107f9800ec086202d3041a8002400360159002680c9c1dc1004d80a98050402b200fb05fa8190a00370009000083fcc007604310169820d406c2000b005a83e4a0017015500a78050c0d960bf5036c40026000207e303ef81f8406c20835001d80b4c1ef60ff3021880024068a0911047e820ac104e0823040f80ce40fe2033b00058006c1ee602cb016080b240576032b019380c940652109d01c283a141566021f01bc8366c0c66068303808193c1b760cd1048481d4c14ca04e705d0822640dba003f85c682fe20037000b000080d84007602d30004824440fe207ed019c820d4068a081f03b78209c10560f7b03f181f7c0fc208fd047b81f5c1fe60431076481a540c5e0cfd0354819fc19a209ad000d81bec17e6050b037e82b64057e07ab006a80e0c036a0031019382ff4014a021a800dc0ae4056600f7037f4002e00020361001d80b4c00120911019d81fc40fda083501a28207c0ede08230413820ac1ef607e303ef81f8411fa08f704a483fcc1d92001b001f801fc001601df03f181f5c0e8a07df03f0810c41d0a064d0862818ec0c7e0637031e818e417e60bb306cd81c2c0f9e005702ed805c40b8600ad002680c7c193602f503288415c18b1004d8320818dc0c22063f019180c94009a0e7d00728033e19920b048056c1f3c0c72063b0218841d402f6064306028415c005f0031001783aaa00af10c502188193417e60d9b03d581f3c0c720637031f8300407760391002680c7c05de041500948317c17a20adf056e81944046a0807013281dc4019e009104f28015603ca029c8026c1904030606370308818fc06560323019280ca415be0e7d057083324170e0de30026801541c69000b819d81fc40fd207ed03eb810c405a6083501b081e6c00d2000b01938168c0b4a02ed056a80f9c063e0c9b01dd80e44082a005705f982f44015a05ab03e7803f420b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f9011a8034403ca0dd500fe8083400e2026f00904004e000207e1000480ca40d72066503f180d84106a003b016983dec13320bb306688006c15ce079b031683b240d260e9f019280c8c064e032b03eb81f7c1fe6001901a280d2412b20b0b05d680cd40fda07f1019d8343c0cfa0013010c81eac00e209308009c19f41ae200bf023e811e408ea) (ReplayFast.packedGroup 1 0x660fe2033b068781f3c0f560d71036b805ec20be06c9069b80e441eba0bbd020a8317c17a2))))
def a16 : List (Nat × Nat) := [(4,0x1e00c105482640c2028), (5,0x1e00d806a832411008703801840a2011), (9,0xf006082a414209904001e40a0028), (12,0x55407c83c01d80e807303901c00d806a83241840c105e02e01680b005702a81520a705102841320960490240114088043821010007d03c01c40c005001a80c005e0200088030014005), (13,0x3c01820a904c81c00a0028), (23,0x27012008701a806402a010), (31,0x155015c08a038814009e04901f00c005e026010004401800a), (38,0xd806a832412008804381c40c2051), (42,0x17e07f02000fe07a03b01c407c02f), (43,0x4001fa0e607203841aa0c205e029414409e04c824811407c), (63,0x7f03e01e00e006482f81600af0550298132090044021c10007903881a00c00500140080030011), (64,0x5c415606c01e00c004800c), (66,0x1c00ce03f81c40de060), (86,0x4001f20e806c03541920c105c029c140099044021c0f0048), (92,0x3c01820a904c81e00e0028), (103,0x2c0024812008a008002800c004), (106,0x3c01c20c10548274132028), (123,0x1e00d806a83041700b0050027012408a04081e40e0060), (126,0xb404a82100fa07902200d404801900a0030010005), (147,0x2e00f0070033810007f03881a00c0050), (148,0x1fa0f007003541920a504802000fe07103401800a00300100044018008), (160,0xe006082dc1600aa05302380c002e), (169,0x3c01d80e907003541920c6061030415c0a90520288138090047022810808003e01e40e2068030014009c037013009002200c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x305034d403fe20fa02968059c006401aa0013000d80024000207e303eb81f7c0fc20361041a800ec05a60f7b07f9810c41d9200b301a28244411fa03cd04138207c067207ed03f880cec21b60057061a80c7c0e0a0d9b034c8384c0d06064f06dd8032405ea00d100f2833440ea6000300bc8376c00ce005101c8824e4077601d906d1402ce003200d500098006c0012000103f181f7c0fc20361041a800ec05a60f7b07f9810c408fe0475023c802cc218a064f041d8321c0a06043f062b8015c21b6038905b3811bc0f32034905d6819440c860dfd040d806b4066a063900f280aa4144a0d748059c00ec08fe0019006a8004c00360009000080d84106a02d307bd83fcc08620ec903cd802cc01fe0349019a81fb40fe2033b061a804a40d060dbb03a98000c1aba06dd00988057e0e0a0153827e831da02630001076480d84106a0ff3001d80b4c0012001b00098006401aa047f005983dec01fe0349019a81fc4067607ed061a804a41b760753034c803240d0607d7070981e6c08fa10d9011580344008e0c8d005bc02dc015d012983cd81f7c0fc20431041d8321c0a06043f062b8436c07120b670237803640b86006706fe809a40b9202510105808ac1e660de10337403fe0f36047d023c811d408fe07e303ef81f84086202d3041a80d84104e0341086d8015c0d32068306dd81c1403ca0a5b03a982be4040202610154802540192000306468357419020da3036e835a40d590095838281f8c0fbe07e1021882efc062a0ac3048681fbc0d5a06ef083e802fc17de029700d5806a40dba03e3004a80efa00af08270281810fc00ae0389040d811ba0167003b023e811e408ea047f000c803540026001b0004800040fc607df03f080d84106a02d307bd83fcc08620ec9019782eb4104e0823086d802cc01fe0d9b034c836ec0e0a0cd1006481d4c00060123036e80b7c18e208d5004981ab40dde0af90130839220247063303cd8078c15f20201064682fb41b4a006705a681ab201ff082702818015c10120e2e8059c208c104e032f023e811e408ea047f03f181f7c0fc204310169820d406c20bbf018a82b0c121a07e7017c81fbc00ae0699035681c140dde00bf0448808ac01260af9013080aa417de029700d5806a40dba03e3047680256081e0470802bc209c0a060056800cc004c00360009000081f8c0fbe07e101b0820d4007602d307bd83fcc08620ec9074f81a4c0d7206650316826640c92076d05d981e6c0ea60cd1000c81f3c0f56003f0488823f40fda067d05df80c7c178a10d5003fc081c014a0faf04f0400fe0d2607ab010c81f3c1d3e076d021880b4c06c2047f023e83094040e0261086b80c54158602f5085140066000207e1000481ae40cca07e301b0820d4007602d307bd8266417660cd1074f819240ea6001b03cd83b240d26076d03168004c0fae07df07f9810c40dee083b000c80d1406920959058582eb408fa033503f681fc406760d0f033e82efc063e00bf05e280bbc1aba015303c78218c03f606c90100833fc191a0067064d804c200330009037b820ec000207e1035c819940fc60361041a800ec05a60f7b04cc82ecc19a20e9f032481d4c0036079b031683b240d26001303eb81f7c1fe6043104158207c00320911047e80ce40fda07f1019d8343c0cfa021f05df802fc0df2003105e28074401a201e506ed80e44077601d900ba8368a00330ff30009800240dee082905bf8207c1056083b000083a7c0c920753000d81e6c1d920693029081f8c06c20835001d80b4c1ef6053f029a811fc08ea047d010f81be400320539033e800fc00fe00c900188019c00a2038706d1803840d4d007f823f81bdc103e07e3041d820ac08ea021f037c8079415f202a901308083404120361041a8296c0a8e08bd02cc80d040a66047d02c6815e410520b7f02c98166c0a5e055f02ba81f7c0fc2043102b580b4c0a360c7902c0815140a560bbf018a82b0c121a07e7017c80c040fde02f502a181a9c0ad206e9083e813040a3e0a310293815440a460a55005f8368c10de0a4505f780a5c0b220d9d0059831ac042601b101e48154c035601a900af81594012a058502ac81b240896040302b98156c0dae0561024d81f440ada0123028983364078e0556801fc1be403ca0af90130808340402082905bf81f840d72066503f18266417660cd1074f819240ea6079b031683b240d26074503ef810c4007e0d93085e81d241a520bbf056181b5c05f207ef035382f4c1462086f036480f240fa2044b0090400661fe60361041a800ec05a60f7b000481bdc103e000103f1820ec10560475010f80d0408fa047f0009820a416fe001b0764800640dee081f03f1820ec10560475010f81be40682047d023f819240f360693074f81f7c0fc204310169820d406c200710064800c400ce005101c382d3402620f4501b8806c200e30823041d81a4c0fc607df03f082efc062a0ac3048681f9c05f20301017a81a9c20fa00930518802fc112203c3057c80f240412043b00598307c153a0812800cc1be40fc206b9033281f8c13320bb3066883a7c0c920753031681f7c0862003f05e280c5405de0018801fc19240f360128800cc1be41046064903cd83b240d2607e303ef81f8408620bbf018a82b0c121a007f017c80bd40d4e107d060f828c40786043b01e44004e00360009000081f8c0fbe07e101b0820d4007602d307bd83fcc0862032b019380c8c064a0329057383a7c0d7206650316826640f36075305d98334400260019037a811f4163a0bf305d38142c1966090901a2824440dee067d024e8128c10ae082b041181fc4067602bd01578214c070a06f9044d80de415620ba1036b800fc11310019841a83dec056e02b1016280b0c0dee10a1037c4004e000207e1000480ca40d72066503f180d84106a003b016983dec13320bb3066883a7c15ce0753000d81e6c0c5a0ec9034980c9c065607d703ef83fcc08620013037a811f4163a0bf305d380d14122206f7033e820ac1046081f019c81fb40031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3fd02c2815941bed0131800d802cc0f9e0019006a8004c0012000103f181f7c0fc20361041a800ec05a60f7b07f9810c41d92083b0281810fc18ae10db01c482d9c08de046b03cc8174c0f4e05fb006c817f4103603af061282efc062a0ac304868081c055207ed03f380bd408c2034904088211410460f830210817b4094e034f0300803fc0253) (ReplayFast.packedGroup 0 0x161821b810240816))))
def a17 : List (Nat × Nat) := [(9,0x3c01820a905082640a0028), (12,0x1e00e006082a413209004001e40a0028), (31,0xe907003541920c105a02a414009904382000fa07903881800a0030), (43,0x1fa0e607203841b00d506103041700b0052828814009904902280f8060), (56,0x1fa0f807803981c80e006c03541820b805a02c015e0a6052828814009c04c822010e08003f81e40e20680300140060018), (63,0x26a0f004802000e206c02800f006002f0120044018008), (74,0xbf05e01fc0fc07c03841aa0c906082e01440a004c822010e08003e01e40dc06803000f806a018), (89,0x1e00c1054826412008003e01e40a0028), (91,0x8882d80ec03e01c00dc04c016), (127,0x2fc0fe06b02d810007f03c81b80bc03e), (145,0x55407e03e01e00c105e02c015e0a004c824011408003f81f00f2071034014009e03800c8044018008), (148,0x13407f02d816808703f01d0078014), (152,0x3f41e00e906082a413209004001e40a0028), (169,0x7f83841b00cf0648304140060), (175,0x1f80e106c033c1920c105001f80f8060), (176,0x10007f83f81fa0fc07d83e01ee0f407803bc1dc0ec07583a01ce0e607283901c60e2070037c1b80db06d035c1a80d306803301960ca064031c18807d03781b80db06a832812a05a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4703cd8168c0b4a082d0498823d4193603bf0103809840b42040f02388169c030a01d3033781a1c0167022b06cf402be05ea03ef03e781f5c0fbe07e10218820a40ede0c21058781e6c0b4a07eb049882a9c077e0207010680e4421aa0cb9059881a2c19a2075704d682f14139d003f800b802ac00320013000d800240002003b07f980d841d92003f03ca81e6c1dc6067c8055c004c00360009000081f8c0fae07df03f080d84106a003b016983dec1fe6043101a282444129208fd05c281dbc0fda07e903f882efc063e0d4701768169405ea0e9f033e80fb407ce03bb03a98000c0d9206d701c881f44139e0da8800cc005c0026001b000081f5c1fe6003b021880b4c106a03610764811fc08ea0479000c80fbc00560c35018f80bd40156034103f481fc41b4208a506a38168c0b4a075b062b80efc0d320dbb086080e440eda000304e7402ae06c2003b016980004002603ef002383fcc0862002b018f80bd4186a001b000481f8c0fae07df03f0820d41ef60349053b820a40ede0057036e83084161e0dbb0341830ac00e305a5000181fac0ea6005181df80e44139d004785d6820a41669002b8000800ec05a6083501b081fb40fce034904148351a0033003b023c811d400260009000081f8c0fbe07e101b0820d405a60f7b07f981bdc10760019037c83c6c09ee021f01b380ddc1062085f05bf8427a00330009037b800640cfa083b076481a4c0076047f000b8004c0036000107f9810c405a6083501b08296c03ca0af90154801c4008e02fd001580bbc063d00478064811fc03ca0af90154809840416020901b0820d414b60795023e811d405a606a70115839241b4606e9002380144073a02ff005783ccc06760c9b054c80a5c14fa007f80d681b5a00570009076481a4c01920001074f800c40036003b023f82be4040e02050100800640cfa079503b6811e408ea0017000981f8c0fbe07e101b0820d405a60f7b07f980cd405fa0349053b820a40dae002b017580b5c05b60a310043802240ef200a1004d802ac1682089301e4400ae0062001b03ca820ec0076047d023c811d408fe001700098000405a60ff3041a80d841d92075302d18000c002a038700158014401c10071800481bdc1076003b023c811d4000207e303ef81f8406c20835016983dec1fe6043105df82b0c121a07ed03f381ba40692082b04148087c05da00ff01f3806a40dad0019800483b240d26003b023e811e408ea047f000b8004c0036000101b0820d405a60f7b07f9810c4065e0bad077180b641e62082903cd823540df20b7f0374801c4212a022900b48359a002f0013000d80024000207e303ef81f8406c20835001d80b4c1ef60ff3021883b24003200d5005981f3c002e03450488823f4079a082703b781fb421b60c35018f805240d360685032883a840f5610d503a98000c00fd014980098006406c20835001d80b4c002e0345041380004122207ed061a804c41fe60431018f80cec0ede0f7b000d80f340fc607df03f0823f411ee00b303e7803540fae0ec900b88076417ee01d700fe80814040e10d50781819bc0292068c80ebc078c1d310171849880804040e02090130805c2026305d1049c4005e003600b303e78006401aa00130004800040fae07df03f080d84106a003b016983dec1fe604310764811fc08fa0131074283094040202070104809840516001703c68209c106e0349019a81fb406760c35018f80bd402e201d7034d813f4120210b5086182c5203af07df03f080864060a0e8b027e8353a02e301d30598819bc0c76068706688030c045600d100eb4005e003600b303e7800ec02620e85061280984041202070100811f408fe0019006a8004c0012000103eb81f7c0fc20361041a80b4c1ef60ff3021883b2421b60171000b80d24066a07ed019d80c7c03be069b075081db421a901df80e982cc40cde063b03438334414b600c301158075e217a004500574074e21aa00a303b68393a002f07cf07428309404c202070100811f408fe07d703ef81f8405a6083501b081dbc068210d70598818740cde063b034d8334414b609ad05e2842f40ea60e2d001380144009e068d000b8091c1ad208d5083e405c606c2083507f98004c00760431000c80354000207e1000481f7c21b6001b005981f3c02620e85061280aa4051602610103811f408ea047f03f180b4c1ef60ec905df80c541586090d03f681f9c0fde02f501a481dbc02e2069b087281aba02e30171033781a4414b601e5007f806ac0352068d00dac0f8c19cd017183e78028c02e20671052d805e603ca00fe8098c04c4003600b303e78006401aa00130004800040fbe07e107f9800ec086202d3041a80d841d920bad041381dbc21b6017900da81a6c0ca20ea1010c81eac0192079b00188249c184901b5823e811fc0fae07df03f080b4c106a036100da818ec043207ab00e9818f4005e0fda80e9c03240f560219017e82d34063e079907f684352036b047d023f81f3c106a079b061280804040e0261086b82cc40c3a0cd104d682f140ea6002306468019c009e0b4d01238069e0456068680bcc0d84106a0ff30009800ec08620019006a800040fc2000903ef80b4c175a0827086d81dbc1046013102ca811f408fe001b005981f3c0fc60f7b028d83b240a6a052b05df80c541586090d004181f9c05f2030103f780bd40f36052706128081c02f20185834d808640f56030480bcc1f3c0f360c25015480a2c040e052302a8815a40a86083503f081f7c21b6032f023e8163408fe0579023a814840a8a053f0049841f402c20a5b014b805c41662061d034883344035601a9034680f8c08e2043d02218103c0d160e310476405c6043207ab05fe83a2c0d4a01ab00d4811c407c606a080b0c161c01260d11045e8147c0b32053303e78166c0a5e055f02ba81f7c0fc2056b063c816040a6e034f01a980dd406ca0c1f02a380a5c1baa08d103b18114c04ce056f02b9811bc08e2037f01f480f8c076a054b02ac8157417c20553042e8155c02c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47f023a811e408fa0697037a81c0401aa083b0281810fc18ae0057086d8236c08d60799005d80d24175a070301f781fb40d0202e503268019c177d001780098006c0012000103eb81f7c0fc20361041a800ec05a60f7b07f9810c41d9200170055811fc08fa0019001f8035407de002b061a8011c063e02f5005780d241616033503f880cec114a) (ReplayFast.packedGroup 1 0x57c1c040c9e093900338059a007f06f705f981bd20033001700098006c0012000103f181f7c0fc20361041a800ec05a60f7b07f9810c41d92))))
def a18 : List (Nat × Nat) := [(11,0x78030415209904001e40a0028), (12,0xf0074830415209904001f00a0028), (21,0x7803841820a904c825c122028), (31,0xe807003601aa0c105c01f00f0060), (35,0xd005c02bc1520a0048822010e028), (40,0x2e20d806a83401920c6044021009002400a0030010005), (56,0xb883601aa0d0064826412208f044021c10802400c8050022005), (63,0x1c00df06701fc0c005f), (85,0xf0074030415209904882000a0028), (87,0x3f01e00ec07403901c20d806a83241820bc05c02d015c0a90538288140090044021c10007c03c01c40a0019), (89,0x1fc0f005702000fe07903881a00bc03e01b80c005e026), (152,0xf907083041780a905002640f2019), (176,0x7f03f01e80eb07183701b60da06a03301960ca064031017e07f03c01d20e607083601aa0c906082c015e0aa053028013c09c04a823810e08003f81f40ec071030014006002e), (188,0x5f81fc0d605b02000fe079038817807c02f), (211,0x16c0b403f81e40ee034), (218,0x7f03c01cc0e106f033c1920c605702380dc04e), (235,0xce05701fc0e206f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfd00e3804ac164a0abd00b782b5a00e30325019180c9c0656033b019781fc40fda033903f181f7c0fc20431023d80b4c06c2001306cd81a640c660dbb070981a0c19a20793002c80eec007603910030c3d740631005983f0833441b760633019380cac0fbe043105c6841ac214a0391007280f0407d606ce801dc1a0c0f260dbb03a980eec158e0407036e831f4047a001b86f481c12002705010004c28c414350001841a80d841fe6003b0169810c41ef6000103f081f7c0fc60009000d80ca401aa0013002c8006401ed00138009800ec003603f10004800041fe6043101698018408fa050907e0832cc10f20067820680eda00c300b9000d80ca400260001001d80b4c1fe6083501b08018421d2064c8030c054402ae01450366801840db5005987f9800ec08620009000d80ca4002603f106448000405a6083501b08016400ce0345048882524104e07ed03f481fc4177e0d47050b804c4021e015708704019e00b2006703e783fcc0076043100048006c0652001301f88322401aa00010169820d406c20ec9023f811f400e200830874818ec21c202190064800bc00f6082701a482eb4066a07ed03f883a140c72063d018f80efc1b6e040f0050c24a40ca1007b841a843a40c76021903d581f3c191207df03f08436c0ca2007b07f68026c0ede077701a482eb406760639052d83bba00f707e103ef8436c0ca201f503cc81e541d0a08f504ad8224406ca0371060f808ac014608d10155811c408a602968038c0164003603290009800241fe6003b021880544028a0071065d813f418ee06c28038c01640026014500ab805440f36003b023e811fc00ce07cf07f9810c40012001b019480fc4191200010169820d406c20ec90038801ec06920bad06d580cd40cea06d1082081a7c0d16021906db401ee0ede0079034581a34071610ce803cc1f5c0fbe07e10218801e4063e07ef017e82c840da2069f068d800c421a100798064808640f5607cf017a8435414760adb07f6805a4088606d1036f825a40de10071802c8004c02ae015103cd800ec08fa047f003383fcc08620009000d80ca407e20c89000080b4c106a0361076482efc062a0ac303f681fbc05ea0349059081dbc0da2069f086881a2a00cf0ff3001d810c40012001b01948004c07e20c89000081f8c0fc20361041a80b4c1ef60d9b0033843a42189006780a88055c028a06cf036e80186071610cf06d5401661fe6003b02188002400360329000980fc41912000103eb80d84106a02d307bd83b240d2a0f93037e81eac0432004501a282444104e07ed03f882efc172e01310087843b2008b07df03eb818bc0fc207e3067e83344135a0753034a81db4086202d301b0811fc08fa10eb0876800c401920003051d8026c02d209d3037580e44004f039d04764006e00260009000083fcc007604310169820d406c206f3001083e5402a20157000d4008608620327083682b9c1156001b80a28005e0d920bf5036b4004e0012000103f181f7c0fc20361041a800ec05a60f7b07f9810c400360013000b80064004200d500228009c21b9004f841d82572008b0021000c820d4163a10db08654010e0e020027841d8010a00430019041a81bd408fa0b1d04ae800fa00330835072380adc163a083b086e81bda002f0013000d80024000207e303eb81f7c0fc20361041a800ec05a60f7b07f9810c41d920017000c80084068a0911047b823f4079a00ab04158209c1046076f040f81fb40fe2033b05df80c7c05de0027086d801641f6a068100228013a00b3000101b0800ec05a6091103f883fcc0862050907e08294c1965004581028394404120201041a80d840d2e0c3d06bd81c0c19a200bd052d82f14217a0b290716801140dda06db057583052009f0361041a83fcc0026003b021880b4c00020021048881fb4063e02ef03f080d14104e000903ef83b241ef6001b000b800640fc608fd01e6802ac1056082303b78207c004e10db03e7807f4009e0da900f281b7c0e060fc105fb4013e06c20835001d80b4c1ef6000103f181f7c0fc208fd07f9810c40d02068507e082fdc03ad002781b080b4c086207ed018f80bbc05ea0bbf03f881f3c0fae0835074f819241a1e067d03a98000c1c6e06d700bd81b24004e0c8504e7800ae072200e501dd4009e0dea0bf3034981f3c03ca01ed037c8326c18be04f907ac8019c094a10608010c0064002e0013000d80024000207e303eb81f7c0fc20361041a800ec05a60f7b07f9810c41d92047f023e81a5c0c620c3d037a8334401aa09ad03b68009c07de002b002382efc0d02003103ca824c4040a02090027820b4105210db01a482c2c0e060335019d835ec114a01e5052d802f41652008703768008403cd004f81f781f5c08620b0f003883082004f0017001d811f40d7a000103f1825c417ca070b0384826341312099d076481a5c0fbe07d7031881f8406c20835016983dec187a0cd104d681db4001206f5006a800640f560669023f8006c0f9e001307f9810c40c9a079b03a9824c404020207014580aa413b6002700188000c00460067002c80184009e0c570863802840f3e0c2705e08434c104e083701a482eb410260d7b03408371c0db603e305f4811b406f60b148013c005c1d92003b023e81a5c000207df03eb818c40fc20361041a80b4c1ef607e3061e83344135a076d000d819340f360753000c81f3c0f56047f04988276c0552020d01048081c04020521000481bd401aa0579023a8162c0026051b07f9810c40a7e0535029582efc062a0ac3048681fb40fce02f9018081fbc05ea06ab02b481bb406920551029182ff4104e10db0381808cc00f6068100f280344053a0297013783c8c035601a9003c81b6c004e0deb03a4804840d99007b83f081f7c21b6052702a181dd40a8a0093044880a74052e027107918165400f60160800cc005c0026001b0004800040fc607df03f080d84106a003b016983dec1fe60431076480064068a0911047e802ac10560827040f80ce40fda0bbf001f8015c015d) (ReplayFast.packedGroup 3 0x51605a60c0101dd82b1c0722012b00708346c0d86067503a983abc0f2606c70853804820257068b0346819bc030607d305d540486065e07df03f081eac043200e1068d81b0c1c1a067503a98005419060bfc8070c060c0eae07d3006ac227c166d007d819280c8c064e032b03f181f7c0fc204310280823ec146203e501f5803540632017302ef80eec072200e1014d81f4c00f900e183c181e4c045a0674806ac1f7c0fc2043103b780bd400f6008301dd802bc017200bd8598818740d160cd10710826b20173016f03f081eac043200bf05fe842bc014a0113085f402be1c9e00ab871081a7a01070827041580da200f7077f03c081e4c0cde0671033a819dc0432))
def a19 : List (Nat × Nat) := [(0,0xf006082a4132028), (4,0x2000fd07603981c80d506102f014409e04e024811407c), (9,0x3f41e20ec07303901aa0c206082f014409e04e024811407c), (11,0x1c00d806a83241100870300138098048), (12,0x6c03541920c206082e01520a2050024811408103c81c40c0028), (13,0x7f03f015c08003e01e40c204f01b80bc04c011), (16,0x3801aa0c9060828413208804381c40c0051), (19,0x6c035c1a00c906202a410e048), (21,0xe806c03541920c6044013408a005), (29,0x7e03c41d00e006c03541920c6057025812a090044021c10007c03c81840a004801b8098040011), (33,0x7c03841b00d506082e01600a004e024811408103e01e00e2060), (34,0x1e00e906a83401920c105a02a41440a004c821c10007903a01c0078011), (39,0x7e83041700b005002040fa071), (44,0x2bf03f01e20e806a832418c0c1050826412c08804382100f805002480d4060011), (48,0xaa80d805c026412c0940480228110084028011006a0300100044014005), (51,0xf507403741b00d50680324110048), (56,0x1e20ec07203801aa0c906082f01680a90538288142099043821010007c03c81840a0011), (60,0x1fc0fc07c03c01c20d506482e01680a004c822010e08003e81e40e2068030013809804801a80c0048019), (61,0xe807003601aa0ce066032418c0b605a02b811007d03c81840a00310120080028011), (62,0x3f41f00f107403981c80e006a832418c0c105c02d81680b005702941440a104c825811008704202000fa07903801840a0011), (65,0x4001fa0fa06a831414a095), (80,0xe106e03601a00a004801f80c0010), (85,0x1c00cc05b01f40f206102480d8040005), (87,0x1c00cc05b028813809204502100fa079030812406c020), (92,0x1f00cc06482d012008703e81e40c205002480dc06a0300120080028011), (94,0x70033016809204502100fa0790308124068020), (106,0x7e033010007d03c81b00b8050026811006a00c), (112,0x3f019808003e81e40c2050026811006a011), (144,0xfc06703301680a9053824010e08404001f40f2061028011006a0300120080028011), (149,0x3381980b405702400fa06102200d0040011), (162,0x7e03c41d00e006c03541920c605c02d015c0a90538264124090045021c10808003e81e40c20500240090040011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0f037481bdc043a00370103c1eac017e022f05fe809541725002580fa80b4c0002047b041a821d41e6e036101a28207c00f6091103f880c8c064a019f0189810d4085a0327019580cbc066a082b07648077c07ca03eb0012803a60dca06cf034c836ec0d06021d00be803a203bf032f019a81d140fbe07e1024b82a1c1d4e02070102805fc037202a700ef81a1c0cde069b03488082e01a2020980cc803fa03bf017f00dc8073c126601c700e181eac04320ed503c181e2c00460d0100ef408160d4606790370808140dcd0207819780cd41c260683037781c14040b01990068806ec054e00fe80fac0c9406460327019580d8405a60001023d824440676032f03f880ce4066a07e303ef81f8400f6083501a28207c104e082b079b821d40a0208fb051880f9407d601f50101c343c0403007d0364407d6103e02d30764807d4004b01fb0012807f6043202170347407ee0306017f0362407d605a6081f00cf810cc104e082b076483ef409ba0c63063580092033f0c0100cf407b60fbe07e107d183e82004b074503ef81f841d92019f0216810d40866031300dc8070c03b6002500f1c1a3410e6066e80edc1b141a3606750074c1e4c1b11002580dc8097c1242002500f1802fc1bca024903dd81ef4045e01db0370818ac0cc600e906654078e0d4600e90727400960eae01b900e68071c0386092106f182a2c0f120bb500128340412d601df86c48393c198e00bf05084067e0fc607df03f080eec072600eb079f81b1201d707e301c981d140fbe07e10442803ac011f0629073d8393200f70361041a80b4c0002047b01a28207c0ede0827041583cdc12920911043a83b2400f60d0907728077c02e601e30047405ce125e0a208047c3b9403be0d090218811ec05a6083501b0805cc0f56021900478067c02de01e700de80fcc0b4a05b302d88125c05da0bbf01c380d64160501e78772801a415ea006d05df80c5409f6050701c380d6405ea0d53068584084017e01e5865382ff2037b01bd06844067e1dca008f010c81eac1a120431023d80b4c106a03610487834c401c2018303e980e4404ea03b7014080fcc033e0069003682efc062a038701ac80bd41f4d008f8684811ec106a0361028082d5414ce008e80b9c34240862047b0169820d406c20d0d028082dfc11f60b5501c48126402e603e501a58215406d60e0100c24077e1a12047b016980c9c144201df00f1c0fd402aa014f0555834c203bf0327051080c940646032b0684810c408f602d301b0805cc033e016f0047806f6037a01d986988074e030607d3076a406f614420d09021880fac15a200b900dc83b54107e01c303c181e2c0fa60d010011834d41a5e013703f24023e08f60835047d8023c07d60d3080cfc08640f560d090218811ec05a6090f06988060c0fa6008f0070809d407220289013f808ec037a0d6500cf821cc035b0d5300d1c3ac41aed008f83e9834240306075703d5811ec106a0501047d8126407ca085506b2806ac1aee0ebf075381e4c002a0873075780cdc0386008f013f835fc037a008705ad8068c033e036f01368284c1aa501ab841a80cb4090e048301a58342c1aa60ca3005f808ac033e0ddf03cb80a5c035302a5006f405ce1a12047b041a834340a020a1b047d8126410b603e501f5821541aca0d3100c28194c0c460cf9050a8233c02de0d5305698067c092601730541406161aca08550686814041436085b06848087c143e085306a98112c09960ad300cf8124c037a0173819680a9c018709650685401ee08620001023d83cdc06c202d30488820d4068a0875076481fc40172007b001d8000c07ea014b050b400ee06c202d30000811ec122207ed021880c7c05ea0bbf03f8802e40fc607df03f0820d4068a076f0413821d41d920f0505c283c0c0c8200c30324800ec1d8607ab010c8060c0fa60ada801dc10c4104e014503274000e0fda03610169810c4063e02f505df811ec0fe200b903b7820d400760e9f034981b240ea6000300b884354005609d280b8c10c4104e06f700a2c140402d2038302e180eea007707ed01b080b4c0862031f017782efc08f607f1005c80cbc066a076f0413801a400760ec30072816940bba00308072c1fc40862047b016980ee407e60144801dc0d8405a607ed05df801a40862031f017a811ec0fe200b9019781f8c0fbe07e103b78209c106a003b02d28170c000e0383028081b3c1b360dbb034181d5c01ca0cd104ea8083a0077033b019781fc40fda047b01dc80eec07e60169001d8384a02d308270415814041469007b8169811ec086207f1005c80c9c00f603f5050b8052c15ce014780a3819020297015500a581b2200f70325019180c9c065602d3023d810c40fe200b9019c80cd40fc607df03f08207c104e082b003d82b9c0c7a063b031f818440c6e0641005f82b7c1cfa0ae105dd83324135a016700c181f4c1c420ad706f14059e0026064e803dc0c9c065602d3023d810c40fe200b9019781fb40fc607df03f08207c0ede08270415801c400f60e9f034981ae40cca062d04cc8343c0cfa06c903d580864024300bf05d981e4c19a20005805284194000a00e50852402960f260431005c81b240c5a0693074f80c9c065607df01dd82b1c072206d707ae821cc177a00a5055a401f60cfa07930280823ec093203e5075381b5c002a087300478021c178e0ea3037c401ee10560827040f801c4064a0327019580b4c08f6043103f8802e4065e07ed019c80cd40fbe07e103b7820d406c2007d00a2805bc006200af028381774092a0bbd01f280bd400f601210345804ac02160b268090c1f840f560219009082ff4021600a5085f401f6064a032303f181f7c0fc204310280828c400fa060f02f4805860776008305de401c6064a0323019c81f8c0fbe07e10009801c40ded00b981c580fac0781003183ef81f84015e00bd00b781f7c0fc2043100ab802e405ea031900188001c164e0d1a80abc1e0c0f260ed500a4c060c0ce90145819781fc40fbe07e10218811ec0289) (ReplayFast.packedGroup 3 0x8b903c98070c21790211806480844181e08b88108c18a40cf20e7b03c980f5a041b016f023d80b4c07ca03eb01d980ec403f6031900dc823a4038601cd05798085c12d501f5837281a641b760f3b0341405d60646032500f680c9c0656033b019781fc40fda033903f181f7c0fc2081f0413820ac08f602d3041a80d840a0208fb051880f9407d603b301d880c6411d205dd02ef805d41f7a04dd02ec831ac040601cd80dc8076c038601cd05da82bcc0f060b8304b540096064a032301b080b4c0002047b048881fc400f6083501a28207c1e6e087500cf80c4c15d202d30000811ec106a0875079b80d84068a081f003d824440fe2032301928067c0866042d03b783b2403ea0025037183a7c0d26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x49705438141c1d4e021102168081402fe0217045c8070c04be0289075d8362420d60e4f075082cc4205a00bf011582e4a0423031901e0803cc04220b310347819bc19a2) (ReplayFast.packedGroup 0 0x836106a036100b780834092a))))
def a20 : List (Nat × Nat) := [(1,0x1e20e006a83241820b4054829c14a0a2050026410e08404001e40a0011), (2,0x2aa03c41d00e006c03541920c606082d014209904b024011408804382100e8060028013407803801a80c005e0240100044014005), (18,0xe006483041520a104c821c1000790380140090028), (24,0x3f01f00e006a83301920b805b02d015c0a204e026412c090044021c10808003e81e40c20500248090040011), (29,0x7003541920c1054828013208704001e4050010), (56,0xf107603901c00d506483041780b4054829c1440a104c821c10808003e01e40a0011), (61,0x1c00d5064830415209904001e40e0028), (62,0x3f41e20ec07403801920c105e02e01600ae04801c00c004d01b8098040011), (71,0x1a80c20510278138092045015000c004), (82,0x2aa03c41d00e006a832418c0c105a0284132096044021c108074030014009003c01c00bc048011), (92,0x7883a01b00d5066832418c088), (97,0x2fc0fe05b021810808003f81e80dc05e), (114,0xfc07883801aa0c905c02d01520a704c821c10808003e81e40c20500240090040011), (116,0x7e03801a80cc05a02b812008704001f00f206102c0140040011), (117,0x1c80d4066031414409e04e021c10804d), (144,0x6ee07883a01c00d806a832418c0c206082d01440a104c8258124090045022010e08403c81d00c0050026810807803701a80bc0480220100044014005), (162,0x1fa0f107403601aa0c906303041780b8058029414009904a82200f8019), (163,0x1980900308144092010), (164,0x1980ae03e81840ba02e), (165,0xe00660144092011), (171,0x1f80e006602b810007d03c81840b005001a80c4040011), (176,0x4001fa0fa07403601aa0c9063030414a09904b0220090018), (179,0x7883b01cc0e406a83081820bc051027813809204802280f8010), (180,0x7e83c41aa0c5060829412a07c), (184,0xf107403801aa0c906303041700b0052828013209504401f00c0019), (185,0xf1064828814008c0440218108010), (186,0xfd07883801a80c906082d01520a7052828814209904382101000790380140092011), (194,0x3c41de0ec07203801aa0ce06103041780a9053828810c08404001f00a0020), (207,0xe807203601a80c9063028813c09c044021c108048), (209,0xff07883b01d00c104302100e002e), (212,0xbf820008203e01e00e0060020), (213,0x7e83c41de0e806082bc1520a704c821810808003c81c00c204f01e00d4040011), (214,0xf107603a018208604201f80e002e), (222,0x1f80f107603a01c00d506482e0144099048023011008604202000fa07902c014006a020), (230,0x3801a80ce06602b8124090045021010007403081700b00500248080022008), (233,0x3f01c008003e81e40c2058028013406a020), (236,0xfc070033010c08404001f40f206102c014006a020), (237,0xe006a033015c092048022810808003a01840b80580280130040011), (239,0xfc07883b01d00e006b03501a00b405802a414e0a204e024011008704202000f207003081600a00480140080030011), (241,0x11006702d015c09002680d0040011), (242,0xf805a02000f207603a016007803801b80d4048014), (243,0x3c41b00d506082f01700b4058029c140099044021810808003c81d00c205801e0090042011), (246,0x6a02d014409e04e025410e084), (250,0xfc06a02d015c09004382100f80500248090040011), (253,0xd406601f40c205d), (254,0xd405a01f40f2075), (256,0x3f41e20ec07403801980c906082f01700b005702400e006001b8098040011), (257,0xfd07883b01d00e006603241820bc05c02c015c0a905382401080700300098040011), (258,0x1fc0e006b035016c0ae04001e40dc06102c01500a0020), (259,0x7c02d010007d03c81d00ae05501b80d4048014), (260,0x5f81fc0d605b02000fe07903701840ae03e), (261,0xbf03f81ac0b604001fc0f206e030815c06e02f), (262,0x7e03c41d80e807003501920c6061030416c0b405702a414409e04e026412c0940490240114088043821010007d03c81c00c20500248090040011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8750764805bc010e00c100118017c1e0a0f03049781914017e021903d5805fc00660edd056d805740fa6015b0320803cc021203eb01e0810cc215d00c180b780d8405a60001023d824440fd207ed03ef81f84106a034504158252410ea0ec901fa8043c020a0155024a80bb41e0a0f0303228141c017e003307544008e1d92000101b080b4c08f6091104a483cdc106a0345041381dbc00f60025000a80194010e032f03f481fb4066a07df03f0820ac10ea0023078283c0c125e0645005f80864117201c7076e4008e02de07df03f0801ac092a0497054380bb40a0e0ea7001182cc40c3a068f03378334402fe021703c983b3a0047016f010c81eac0182017f0019822e41daa01c300e781e0c0f16002300858056a018306a3037380814017e022b0216843bc1eed0087819781fa40fda07df03f080b4c106a036103728024402aa00870036801a4070e0c9b018e83eec1f45009184978193a010f01f5001a80bb200cb0015001280d8405a60001023d824440fda007b041a80d14103e076f0413820ac1e6e0ec9003281b8c0d260d0f077b81bdc1e2a0217005f83b7404aa02490115808c4045e06f9037482a0409f6038902788126200cb0015001280d8405a60001023d82444065e07f103f4801ec106a034503b78209c10560f3704a4821d41d9200a7003280fd4092a0497054380bb4155203bd00438141c1d4e009f002f80242013f091103f681f7c0fc20ec9078283c0c0c8a0647005f808bc04320249012a83b72012300a701b080b4c0002047b048880cbc0fda0335041a80d140ede0827079b821d41d92014f004883eec070e0797004f81a3c0d0e069b03488085c0182022f048a82ec2013f07a7076480864018e016b00bf800cc17160213006f80e3415710033801983b6a00cb007b00128029c002a036101698000408f6091103f881fb40fc607df03f0820d4068a076f0413820ac1e6e0949043a83b24013e00c9002f83c141e06092f005f808640c8a0edd00bf8095405020b3703e981904180203eb05a5810cc12760646802fc1fb4066a07e303a281f7c0fc202d3041a80d8415ea006d00348019400be04fb01c380c741eee0fbb07d183c7c1c9e068f035a819840c520993037381b84160a00bf010c81eac13120dc900cc83344133a0b13006cc3fe4136100c9841a80d840dca069907098021c043a00bf01f280fcc07d606dd032781b3c15ea017d027d8141c14c20704804fc01ec004a00a7000a80d8405a60001023d824440fda07df03f0820d4068a076f041583cdc1292087507648027c01920f050781824bc017e0219032283b7402fe01c700dc403261d92000101b080b4c08f60911079b820d4068a082b003d80054013e0025005380cbc0fd2033503a281f7c0fc2082704a4821d400d60495024b82a1c05da0aa9028383a9c040a017f010b806e40386025f014483aec1a020d89075082c1420fa0cd1012482cc4019200c700ef83eec070d006b81f280fcc07d601fb00dc8070c00d600cb80fd8074c043201da8053c000408f60f37016980d841e2e0f26804fc0cbc010e03f3001a8193a010f06e500b680cbc08f602d3041a81254092e0a8705548141c1d4e0174801ac1b9402da03f301f5803a2002b002501b080b4c0002047b048880cec065e007b041a80d140ede0827041583b240a0208fb01c180e2414ce049901f280fac07ea00d90753800d40dc60e9f0349819f40c9206d7010e800dc11b600c7004d81e4c002a00a70043400d606c2083501698000408f6034504138140407120383048880cbc0fda033903f181f7c0fc2081f03b7820ac1e6e08750764800d41d860ef903d3807ec063a031707bb816e4086a02f7040b83eec14d204df01118027c15ea00dd07828190c14820646804fc06e4038601c707c283c0c00d701e30345400d606c2083501698000408f6034504138140407120383048880cbc0fda033903f181f7c0fc2081f041583cdc10ea0ec9050f8318c006a0817018f83d7c086a00cb0035806e4038601cb004f80346106a0345041380e0c071200d903ef81f84122208db04b18037c0f220f0a801ac318c06c2083501698000408f6034504138140407120383048880cbc0fbe07e1041583cdc10ea0ec907d481144143204350404831ac03da0f5f0065801ac037201c300e38072c006a009f859883c0c0cde0cd103cb842f2006b076f04138236c12c6002f004d4009606c202d30000811ec12220335003d820d4068a076f041583cdc10ea0ec9019580c9c0646032500f68009407ea0495047d82a1c0a0e009f008780434006a06e3034981bdc042e07ab0765400d6021a01050087805540c8a063b031e8193c02fe0eb9074682a340069009f800080d8405a6047b048880cbc106a034504158009407ea04970753812540a0e0a87047d80c940646032b03f8801ec103e076f079b821d41d92019f055480ef4086a03130574802440dc60e9f03498343c0dee06f9010b800dc017e022b065383ee201230911019780cd4068a076f00a7805d40122068f0343819bc0d36069100bf8034403320eb3007f402460fbe07e1010c805ac006a0213007680e341a35003580bf808640f56074503ef81f84006e0035072783a84017e022b01248097c04aa025b0146806fc013e093304af80664034a009106d94084e02fe07ab03f181f7c0fc2015b00e780574037e0fb9077d80c1202d706a3033c81b9c02d606e080bac0cbc066a06e5034c8384c0d06070503778087402d700bf011580344033202490073c0aac01fd0025819280c8c064e032b01b080b4c0002047b048880ce40fc607df03f0801ec106a0345040f8209c10560f37043a83b24004a0175032282b9c0c76063f0308818dc02d6021d073e83324135a00370073808440c9e017f076c822e2042306450280823ec146203e501f58190c1ade020d876c82a8202eb0327019580cbc0fe207ed019a81dbc10560175010681b8c1d3e0693079d819f2041b032b0193807d40646032500f681f8c0fbe07e1023d80b4c0419) (ReplayFast.packedGroup 2 0x87306bb8008e069601ab03d28328a002b007b01b0820d405a60001023d80d140ede082b079b824441d9207ed00128005400ca0023037181a4c1a1e06f7073b8085c006600bf07dc8095402ba0c8f036480fac092a0a87028382e240df10023803280054004a036101698000408f6091103f881fb40fbe07e1003d820d4068a076f041383cdc1292))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x78303c580fac1a6a0d0106c482a2401830ddd0032c26bc1fa607e48012c342402da047b041a80d840a0208fb05338126407ca03eb0510835941a620b5500be82a840386) (ReplayFast.packedGroup 0 0x18f017f00b68087403a601b9076a834c40386))))
def a21 : List (Nat × Nat) := [(10,0x1c00c906082a413208704001e40e0028), (17,0x7e83c41de0e806082c015e0a9053826410c08404001e40e006102780d4040011), (18,0xfd07883b01c00c906082a414e0a204c821810808003c81c00aa035), (25,0x5c0280132096044015406a015), (26,0x7e03c41c00d406883241680ae04382000f80790308140040011), (47,0x7883501920c105e02d01520a7051028013208704202000fa0790308090042011), (50,0x610288114086042002800c004), (53,0x3f01e20e006a03441920b4057024811408404001f40f206102c0140040011), (67,0xfc07883801a80c906082f01680a9053828013208c043821010007c03c8184092024), (72,0x7e03c41920a004602200f8010), (79,0x3e01d00d606a02e01520a2050026412008804382000fa07902c00a0048010), (83,0x7003501920c1054828013208703c81840b2028), (96,0x308144086042002800c004), (99,0xfc07883a01c00d40648288120088043021010007d03c81840aa05002400d4040011), (101,0x1f80e006a033015c092048022810808003e81e40c205802800d4040011), (104,0xa004001d00c105c02a41440a0044021c10003801a80a0040019), (108,0x33015fc14409c01d008803c01c), (115,0x2f20fe06b02d810007f03c81b80bc03e), (262,0x70035010007403081700b00550278110040014), (264,0x7e83c41d80e807303901c00d406483081820bc058028813c09c049024011408003a01c00c20580220080028010), (265,0x3f81d00e006b03501700b605a02c011008704001f40e806102c01540880350140090040014)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7cf00bf83b52003b0433021a810b4065e033503f181d140fbe07e1001b800c40d1e021700bf80072006f07e303728263c0d7e06990335836ec1c2606ef010e82f941b12003703858060402ee019b0863400b6086604350216814041462002d031d818f40c8a0647005f80874045e0249012f806e4117e003b86318136a005b04350016800c400730b31030e81a3c19a2021700bf83b3a00630433021a810b4043207ab000e805fc0c5206a3033c839ec000a00bf06688093c04aa009b00d0826b2005b04dd026d831ac18c6001c8012c361c033d001d8216810d4086601b900e183404003a0b31076881a3a003b01b900e18340404be000506c48393c160a00bf066880924002b022f0816400160d4606e1005f824ea0007036101698000408f6091103f88001c106a0345040f81dbc104e082b079b821d41d920431005c800540d920005001d805440005000583f081ae40cca07e304cc82ecc19a2032f033e81e541a1e0693005f80b4c08f607f10218802e40d92062d074f81fb40fbe032b01938008415ce001d010c81eac00090015800080b4c08f60361048881fc4086200b9019781fb40672033503f181f7c0fc20007041a80d14103e076f0413820ac1e6e087507648005406560327019180c94001a004d000e81f3c004a016f0305800c40c7601d303204009605a6047b03f8810c4017207e301dd80e4401ca063b031f818dc0c82021903d582b7c15c2018306be40076064a0323019380ce40fc607df03f0801c402cd001580038000408f60f3701b080b4c1222083501a2821d41d92003b00ac8000a001b050102188209c105603230192828c40026060d02f380582000f0361041a80b4c0002047b01a28209c10560f3704a48244410ea0ec9003d800541a120ee506838087402da0025068681eac02fe000d00b98001c005a006d003480e1c19360ae307628354c0072087704018205c0fca083f07ba81d5c0fa60275014480a1c050a0b5706478227406160e728003c05cc1a120d070686805fc02da021d000e8055403a601b9076a834c4038601cf012f81e0c0f1603eb061881254150e011300038042c0a0e0d5301d0800cc02b5001d86848341c1a1a017f00b68007407ea0143024b82a1c1aca0d53047f828a4090a0d7706bf8296c04520199075a400761a120d070686805fc02da01d300dc83b54018e0d3100e281e0c0ef60a6701f9830bc09f6049701a6800741aa60d7707538019614b600888006c34241a0e082b00128343402fe016d03b7820d406560327019282884001a015500e9806e41daa0d3100e181e0c0f1603eb0064834d41a020f3907b280192003f0fd304d74003614420d0906838343402fe016d023d80b4c018e03f500a18053c092e0a870544835941a62085506a9823fc1452048506bb83afc1afe0793019b80664037e01c5014482bfc0ef6078b004581d3c003e000d006481f9410160fd30227826bc079e00ed06c240326101e044f069e4031e14420d0906838031c1a19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x37037281a641c260087001a801b400d20387064d80c741f760876801ac1a64017e0dbb03a981b94043a0683001a82aa4077202ed0377810cc045e0c7d012481b7404be025500dd82dac033a0b49046d400de104e083501b081404070605cd030180c741f7a05b707e5400760676032f03f881fb4066a07e303ef81f8408f602d3041a80d84064e0323019283a1403da00250216810cc003a01f700fc805640c760639031e819140c7e0611031b843140c8e00bf010e839f41b3a0cc9012980954135a0b6b03bc81eac0f4a008d06cd800b601a60ca2800ec0d8405a6047b03f681fc40646032500f680094086a032f019383a1406560339019a81f8c0e8a07df03f0800b4003a063b0327819140063) (ReplayFast.packedGroup 2 0x398176800e406c20835003481f3c065e0335016983b4c1daa021903d581a8c0cf2018900c5802fc00da032101788026c01c60b090038c0e1c19360fba8036c1a8c0fe207e903f083ea41e5e043303708001404be025905e6806ec161206d300ce82d240705006982808181407050035819781fc40fd207ed03f081dbc104e047b0169820d406c2))))
def a22 : List (Nat × Nat) := [(1,0x1c00d5064830415209904382000f2028), (2,0x5e01f00d606a02d810007903a01600a8035), (3,0xe0064830415209904001e40e0028), (6,0x3f41e20e807303901aa0c906303081820a505102841320960490228110071), (10,0x57f06b030814409e04e01e40ee037), (14,0xf107603901c00d406483041780b4054829c1440a104c821c10808003c81c40c2024), (15,0x24c114086042002800c004), (18,0x1e20e807203601a80c906302e014409e04e026412c094044021c108071), (22,0xfd078830416009902000fc06e02f), (24,0x7e038010007d03c81c40c205802a814006a020), (26,0x3c41c00d406483041680a90538294140099046021c10808003e01e40e206102c0140060011), (27,0x7e83c41a80c105a02a414a0a004c825812408804201f00f2071), (28,0x3c41c00d406803241820bc05a02c01520a7050026412408e046022811008704202000fa07903881840b00500180090040011), (29,0x8003f41f40ec05e01f00c205d), (50,0x12e06082f01700b005702800fe06e01800bc05400e), (52,0xfd07883041780b805802800fa071), (56,0x1820bc05c02c01520a7050027410e040)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2188 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2188 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2188 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2188 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2188 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 320) : outRef (i) < 2188 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_2 : i < 128
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hp2_3 : i < 192
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 320 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 320 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 320 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 320 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 320 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 320 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 320 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 320 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 320 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 320 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 320 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 320 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 320 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 320 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 320 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 320 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 320 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 320 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 320 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 320 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 320 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 320 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 320 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 320 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 320 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 320 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 320 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 320 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 320 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 320 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 320 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 320 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 320 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 320 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 12, newAt (2176+i.val) < 320 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2188) : newAt (i) < 320 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_17 : i < 1088
  · by_cases hp0_8 : i < 512
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hp15_16 : i < 1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7048
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7048 < 320 := by omega
    have rr := routeEq (i-7048) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7048+(i-7048) by omega]
    change Replay.Sat f (wantedMask (i-7048))
    rw [ne]
    exact good _
