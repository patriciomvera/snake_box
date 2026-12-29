import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28483da24583cd245575027c49a0092029b267c29a23848df2440297243c8db24500f505c090e05bc90d05b890c0ff851612d47b1135c6f012c04d91bc823a1bfc6fd1848610182466319e4167059466102d40b3183c1a506cc3aa0ef83ba0ec414705102910a2028102140830200134 else 0x37980cd032c0ca03257895dfd76d5d917542044ad0207c81a205d77c338c7d233a0a922a44c3230a87e12a0ca8c30787142674713262c70f2628998265c9885df976c5d4c635192c63f18dc6692488920199cb342ccc91d5dad75217548ca176c61b5d7cb2a2ca4a930f3c91b24683ce) else (if page < 3 then 0x1ee0f673d9069a1db4eb41e0476b3abd79e5e4d759380864e194464f3870df440645a53a8c5a4168ce9e16bcf5a1660e931680e9816acf553a417a65e70fbc0fa4e195e6d7925e0576f5d583420d197915db97550944254098c25d3788ddb376829f374cdd003e41840604e0e0600e08 else 0x4848c3e313d0e730f4c3c31310e547e12bd2e8cbaf2ee8ba22eb92d12ee0bb72ed97ad5ea57a05e5578d5e157705d6caf82c34afc2c1cafe491523e2a9cfd32a952412ad0fd23f3d1f63f4121f27149c427ac9c2279c9c327a50f921fd1273f28fc23f051143f150dc3efd79a1e907a7)) else (if page < 6 then (if page < 5 then 0xff14f253c143e50f435452214814ff54373614d6b3630d704aa0d7b4700d7235f51c3361d2a235d0d7f36252a436352a95f017bf5ef579844f0cd4333cccd33cccf55ef97bc5ead7975e1d7725d74cb132b8c9d48857bb5ea97a15e5978e5e197715da175c31e4c7531acc7131b50fa else 0x29694fa51e49ff281c9fe28189fd28149fb2800a0427f0a0328089335155454514d5d32211507556155c51b46ca1bac6cb1b5c6d11e687951e5152d1e5d5451e4d52a52086541a28689551c68751294495511543512063054c140954b048612245c917294e153f439f0e854445109441) else (if page < 7 then 0x5ad96935a98fa53eacfa6540d69e3ce0f2a3cc167559cced43b5947d39dce7939fce7b3b44ecd380ce2b517545b38a545a516545837f0dff37f941559c966f3364cfa581ccfe33e160958c0cb455a15655598bf83018bf92ff154d553d54e2c8cb242d1cb45586d4ee2948a692950a5f else 0x46951b246a91a8567959f56715a056756c75c0513f457958f456158b5af515a56316ee5ae56fb5bb113755f96e05aad6de55b90ce432d5535559552554568c555168b549d0604139057414d53854f153759f153940456d15b416c83fc10064031512402150b5a5500a54396a95a45510))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4b7d2ea4bbd6364bc96395bc971f5ce52c74b5d2da58b56e34b6562c5b896e658ad6e55b916174a612904a4d2924ac12b54ac52b64ac92b75c8d6cc48e524d493d2525839610494d6125b012515835613583d6115cad21a48095e8579d5ed57955ea57a55e657b15eb47c91e356551b9 else 0x1c7071b1c687191c607171c547111c4070e1c3467119c066b153054b1528548151c5461514544150c542150453f14ec4b812b43d80f0d3da4f6d70a5c2d70d5c3170e5c3d3c14ef13bb4f293cb593d7055c197085ccd6484e0937f4e053934cc16455cb973b58ed31d4c6531c4c6d724) else (if page < 11 then 0xc214c812802ec27e89f927e09f727d89f527d09f227989e427889e127809df27789db27689d927609d727589d327489ce27349ca27249c727189c126fc9ba26e49b826dc9a626949a42668994264c9922640987261898425f472a1ca47281c9c7261c947241c8c7221c8471f1c7871d else 0x4ec936e4c208c123010d23ec8f4522e55c52320d4322e0c0422dcb7822d53ac4d793003cfd51e348846d11ac468119c45f114444d110c4a510f443c10d043210ac4a4102c4a34eac3044d703034bfc3020c050b40bf8f9f3c802fb0be54d1370830934802f72fcc2f62da02f553308c5)) else (if page < 14 then (if page < 13 then 0x3e00f0c3c24f073c18ef63ba8e4c3928e48391ce4038d4e314efd38a4c80dbc36ecfb33d2cdad3458d133440d083418d05340cd4a3404bdf2f78bda2f58bd12f2cbca2f1cc072f10bc32d88b612d80b5c2d64b562d4cb502de8b4f2d38b4b28f8a3d28eca3328b8a2c28aca292888a20 else 0x260097f48b8cbe0d9ccbc0d788e62878a1328440c123788b222c47db0f246171ecc6144458c9e1fbc7bd326c7bb1ed43680d7408e0d6408c0bcc2eb0ba8175058c14b05240b90208dc3231c19003680c502fc08960098014d0d2f94bdd25d496925742a90a6428d09d3e5cf953e4cf8e) else (if page < 15 then 0x55254f452994d3534158e561d4cb5601579532957650114e353894020c194cf531d456513144b511544351014054f81457514944750f1413504140750053eb2cfcb3e3dccf7248a11eb487921c2870a1b3b8893024bd22447e91ee3b7cdac2e50cb51ed8b933258c952854c992858b36 else 0x5ac97305c517285a915fe5a8d72c57755e05a3971d56d95c959ad5c859a95c759a55c659a17175bf16a15b616675999665599157b58a557858fd6275905620587d5e454215e153694ec59314ea57454e7573d61953a560053a15fc57395f857dd5cd50455cc570d5c257055c053dd54a)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x4df138c2b94784082d47c46a4e8706e504d121c67b507cadd122c65537947124f9c25952f899626f547f466d1971960b262918f2d1250b690c5d5ab52a8a5b124839d526d3a91b00c5848c0c6555d14ad31e124032e02691fc92844a20ce52998b863d356225b716245ce96235ce16b3 else 0x3718ada1298d5548b504b2b98e963a54c5e071ce5c1d00e64305053d29751b749c4b034a71182158cb6c12f1270469865e45ad1a74a64afd1cc4ed7396d5221eac6b1503d27a0cb8aed4ae91b02db8a652b2d3853a006c346104c5163519052d14c107994654a7449f49ed6140f740a9) else (if page < 19 then 0x3400da322d930b57102dd225c2de24048d501643370cb43320cbc3310cd83350c9010d042010c042410e019005c0194063018006201a006101780671f2c8af1eb402200e80ef3250c933028d9d36a93c35ffd7fc5fb97e85f8d7e24c8420a125d2cc45f51943d304b21c052ce1b706b4 else 0x204cbb9126847a1b4935750a86c84fbc6b20e4929151d4c3130b905250954a730584801b9d34c11715b8110444028c15b911954461900e5433755ba49bca26330c64a1820a5556cd3801ac063c2b385d912703882b44ac32b486ce52615b51b60e7230e4a991b1c46e4df4e7e4d40b54)) else (if page < 22 then (if page < 21 then 0x56948d01f68bab3e9caf53d1cfec29591de4c5c1d8383149241653b5598c4011b6d4341008b5e4c3cb5f1a3926c0d5c8a522385da1b095bd3004c37247d4224c40404492c6af10cca39109842a2970e6131ec698233d47a10c4acc289cdf81b646bb0d10c682d312cf0d0cc2f4f84c00 else 0x32e55be20754774c38a622dc06ab0acd5a71fccc4037e4349535c1f52fbc33d4fd8bed3a0529f4680adb2c30fe902846a14dd505511f847202a007111a4bad04a8b7b0678e6509e40984bd93f30d49372066c24715393f539a8f173d113ba3d00fce32a11a2222d28f30e827500915a6) else (if page < 23 then 0x1b053a028902db01e406b4c514a85178e5a4a34e4b1784a571761432201538b1b5144e1ff80ed4de80bc39800fe055c5d2395cc0e2dc819127bc24f3d20ae452c881c11091a3600ca35123c47b092523b39894681b5937901e960b034d30322981f9073c6f91fe14964fe13f42e1ce46 else 0x2df824e450055f52e93732b5c25b06fd1a12c3c5190721191477cbb047c055e50d50422dd4b774b50809096854013bd5ac51c131a2dd84051ab06df1958b9c2b9cc1707bd3f111fc464201c4e951cc8302bb8ceb33b12fc4c1ca4e2b4d47826a0f31016c23e088cf3e2d985591f08214))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x54542d50b502d00b342c200380100068016005001200244a20b1c043367c88a34bca2307240030aa4f510cf118e0be07b22c8137b50bcbb31af069249ac6e210a06b34d9c42751d1179339960330b069132813c046b8b5d2ec8313319d42c49dcd5615911ac44811ad2ba91922960482 else 0x300ca431454f004624bc523103bd1bb4f9a15484c012fcf3a07092e73b30ecb154c09700a92fb4e75491517d46c171cf2116d85ae3c4cb51533405000e4d194d14be62b701b80ddc2ed45e021349b43914be8e764bf53d433914b301d12d042ac5772e2c81b1ba91fe3fa8bc00a9c227) else (if page < 27 then 0x3fd27501c9296069020708a4f9240b504330d4c2b2b20a2530b4208207857408c8561191c0fc0150f7e19e146e46e0ac751c4c2430491884db55aa51a5175519c17c04951602bdc20c155903e2c00b06394545139741cd2fc41de42c0bd02f393e33410f0f07d86f715d4a4c4670bc2 else 0x124c0f61e80b4a1d341074e704842c10aff0a4842d10bca7f112444a112073d10d8a802b6044f1258445089519e04e865307cd187413089030a002951c8ad5081455d027809d08a0ac60a90e6e0295172146d23f08185b43e70dc033587c9158000852411b545f03b81af8fe73f9928c)) else (if page < 30 then (if page < 29 then 0x655997e61c587361399246519858642596a01180372bec48e178823b06240881791430393cb630ab502704081f411cc1c008851804dc411a2f915d945fd42d48b127400fc07529dd24c3c20055431045832cc1f8532523d228c13641580471d1810508640ab0aa0b273c604830904439 else 0x6fa1c4e71f9c46719db9f6859ae46b25ae36b19a3568b9a6467ada7c6c31a8e6a35a8f69d9ae16dd19f069b9a626a05a926921a426c09b776dc99e96841b786805a4f6d2d9f36891a7e67c59ea67e1b636a81a896be19ca660d9a063819ae66599446235930628193e62d99d167219c4) else (if page < 31 then 0x80f9ef57f25f787bd1f477f21f237c61f178101f147eb5f627c45f168045f22805e01f7c5604a8105f2978a9e6d7b6de547839e997a0de667931e4b7ae9eb17825e5a78d5e497a3de417705d987369d777365ccd7341d3f7651cce7505d8e752dcd176ddda16f7dc9e6fc5bad6ee9c9d else (if page < 32 then 0x7e85ff67ff1f608071f287ca9fdc7eca0377ee60087eddfb8819600d813a05581a9fd881adf2b802604b7ed9fb17ef1f5d8065fa07fa9f417cf5eed7cb1f987f460617f81fd57db1f697dbdf6b7f4e0307bf5f7180cdfb57d21fb48011f747d9a0747e59faa7dca03a7e9df1e7e3a073 else 0x20827e1df757e0df88814e0017d15f3f7d6a0547dd9eeb7cd5f537ffa0057bc5f467dfdf977d71f407e05f847e95fd77dde0107c91f947f69f867eb9f0d7e8df2f7cb5f647d5df8580b1fc581920067cddf7c7fe9fcb7f05f7e803dfa87f1a0007d85f957e4dfcd7bca04880a9fa2))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x8f0121c107783306d0ea0090a383d13107a1860ac0b10440aa03e07b1241950b61011470e50a40691bd09c09a0a20221981eb0100083fa82f08649d14910e1180a921c36500d22005b1a00b813018f13508918202b09f1b11a40650850d2005 else (if page < 2 then 0x19c11f2b71890ae23508c2242b01420e40280200542560b50e20380942361a70a712802f21a0022b922a02a03c01c27f0b311d0c529203127e0c00c221783c19630d2ff83711403604505c2ae49547905703215a0033690641a50661b605f051 else 0x3911bc0826c303944006e0a001d0e90c41f601814622107e16f0811b524814406c12f0d104e0bd0040af00c0bc2ee01a62b02115e0da01b0241530061f80c70ff0f12632550d81040330f514008b2650501c329c22216d2901611bb28d02701f)) else (if page < 5 then (if page < 4 then 0xc11451780722381970e705e07d07504d0f41880d61112330000e118d04100108809619d04216b0f60d705308319a13f20824713c0a811b26e03412a1ab0670dc2570ee38513e1a906013d0ed03b16403d29607c0550ec0d500a0470a101119b else 0x2ef0c61100351d907f0fd0d91ae16a07341f0e012c1700ba05a05211a02d08d2f532c04b09309e0912990840f813412604f19083418e1cd20e2ad2a727d0cf02e18b7972ab30c02c0fe8022620e60e31990cb0ab05d1f721914a06118049717f) else (if page < 6 then 0x2521b0eb1a81211b01ad1ac03012d06305805906f1b329b3841681070ca1f011c0567217f91b703f0900702400431221ba6741af1b80db1718261636365aa43f66c08e15d15f0cd1a31751000a60ad0b008a2460402f01843180480df11e3f5 else 0x15b0160131b41f522d03703a2230f70871061602951c71851fa16c06b10a09b15c18701e2c806a0f9007102)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xb28b9946266655766ecb14278d947924b7773445659100398f3a7440e76fe9ace8813c73406156e614da833ab3cee6f3b9dcd0f9821dcee7422a3ceb10701cc0a6000a523999d6ef else 0x9d2c1eec8168d33b9d1e675ed9d9abf33b63b92e474aac560c4b9d6b10c0645bae7606cf20be20e4e07cbee774255a58e7271cb8808a8fa9deb9d946773b4361e749e30b0b9dd947) else (if page < 3 then 0xcee754ca2cecc33a0dce8a8e19d2fe74634a521ee9632840bc28dc355333a261b88584b80349b3a23c408b3b9dceba73a6d93e764b641fd4e56794652412eac90640523712f55d9d else 0x4ac3e739dcee770522c9b951cf4cee75299dceb4d9ac6be8e56d9d7cc304e75859bddd33a16773ad5ada727091723c98b9dce805519d8b676a19d84db33b9d4b4f8bab5ce961fe59)) else (if page < 6 then (if page < 5 then 0x703459cddcee773b9dcee741521cee746a0c54e76ed32ceb633a69cec833a2cced82f79d3f504bd6a6dcb73a15cee773a51cee75e33dce85b3b9dcee273b9db6e473a90cee00534d else 0x806773b9dcee773afdcee769d9dcee76b53157e750d8b734db3b6ecee773acbac6750990a8a76a587ce1233b9dcee773b9d4ce773b9dcee773b9dcec102f9d142c9fcabce9db3a8d) else (if page < 7 then 0xcee7448be41d7f3b5cb31095b99b8e740b7aaecdef3786be75a17c35e748804a7e773a0ecee75d07f60386141f7d154579dcee773b1e05c71db9d8a674f8f3c30cf1b45ce8233b02 else 0xcee773b9dcee333a97832d3319dcee773b6bcee773b9d0f6773b9dcee773b9dcee773b9dcee773b9dcee76779dcee773b9dcee773b9dcee76379dcee773b9dc76773b9d44e747b9d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xcee773b9dcee773afbce9b0f59d786773b9dcee772f9dce9933b9dcee773a78ca21d6210cee773a13bf19e0b9d2be773b9dcee773b9dcec6b3b9dcee773adfcee773b9dcee773b9d else 0x3016a2f9dcee773b9dcee773b9dcee773b9dceb6b3b9dcee773b9dcee75179d49c373b9dcee773b9dcee773b9d6a1c5259dcee773b9dcee773b9dcee773aac6f5233b9dcee773b62) else (if page < 11 then 0xcee773b9dcee74cb9d3ee773b9dcee773a77ce936339d896773b9d8c6773b9dcee773b9dcee773a88b8676499dceb271f9dce9733a85cee75059dcee773b9dcee773b9dcee773b9d else 0x29e773b9dcee773b9dcee76559dcee773b469fa873b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b84cee773b9dcee773b9d)) else (if page < 14 then (if page < 13 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b29cee773b9dcee773b9dcee773b9dcee773b9dcee773b44cee773b9dcee773b9dcee74a911cee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee748d9dcee74259dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d) else (if page < 15 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee757f9dcee773b9dcee773b9dcee75a56fcee773b9d else 0xcee773b9dce86f3b9dcee76819dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xaae773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d9a6773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee74979dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773aba) else (if page < 19 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee74319dcee773b9d80e74999dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d)) else (if page < 22 then (if page < 21 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d) else (if page < 23 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dced5b3b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xcee773b9dcee773b9dced5f3b9dcee773b9dcee773b9d4fe773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b5ecee773b9dcee773b54cee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d) else (if page < 27 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d5e6773b9d)) else (if page < 30 then (if page < 29 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee76d19dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d) else (if page < 31 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d89e773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else (if page < 32 then 0xcee773b9dcee76cf9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0x6746c56cee773b9d296773b1d1de773b9d0d6773b9dcee773b9dced673b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcec3b3b9d))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6f01f80bc057f80bc05600fde02f015809ef015809c01ff80bc056027948447a4152069014dc82a40720299401a00700300148098048008a903480a40135206901c80a6a4072029004d481a4052025a901c80a404b52069014809ea4052027004d480e4052027a9014809c04b520a7014809e4c0a603300d805c027011001b380a404e007ce037014809f7014809c00f9c05e029013de029013801f701780a404f20050018004201e00e006002184082021008c101080640238408202100ec101080740230404201d00cc201d00c80460808403e0118202100f80663005801c008003201600a0022640b202100ccc80e40420199902c806402b3202100c80566403201700acc825c0320179702b80dc02f2e03700b801eb80dc02e007ae03700c805f500e805400ba806402a005d403a01900ac40120050018004401c00c004440120050018008002200c00448808402200f91047804401f1e04f008803e780bc02200f8f008803c00f3c02200f003c9014806401324052011004d20190088026480a4012005a4032009002d20110048016480a4012007,0xcb70c890c5c0c2e0c010bd40bbe0b8f0b600afc0acd0a9e0a6f0a400a1109e209b309840955092608c2089408660839080b07de07b1074d071f06f106c306950667063a060c05de057a054b051c04ed04be048f04600431040203d403a60379034c031f02bb0257022801f901ca019c016d013f011100e300b60088005b002e0000) else (0x1920c5024811714092045002e5024811400b54092045002cd024811400b4109bd0426b41094d0423341088d0018004101f00f007003001050018008002080f807803801850018008002080f807803001050018008002080f807003001050018008002080f00700300104fc2670207f02080fe7c0be03f00fc074036017007afc0fe04101fdf810407e02ffe04101f80befc08203f01bff02080fc06f0407e03700fc101f80dc05f0407e03b017c101f80ec06fe407202900cf902080e40530407202900cf901c80d4053c80d40520198203901a80a7c80e406e0298203901b80a7901b80d40533709acdc25337088cd816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b4d816c07601f00dc06402600b7701b809c02fdc07e037013f701b80cc04fb80cc04e017b701f80dc067dc07e037019fe037019809e6a1299a8446680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350120053a80d4066015998457980dc06a033ec06e035019d781bc07e02fde02f013803ebc07e02f013ef01f80bc04ff80bc04e00f,0xd210cf20cc30c950c670c390c230c0d0bf70be10bcb0b670b030a9f0a3b09d709c10992092e08ff08d008a208730845081707e907bb078d075f0731070306d506a8067a064c061e05f105db05c505af054b04e70483041f03f103c3039503680339030b02de02c802b2024e01ea018601580142011400e700b8008a005b002d0000)) else (if page < 3 then (0x1f40ba04d00efd030817409bf40ba05b026d601b006002c81580a804800c7902c8124033e40c2059024f902c815c033640ae04900cf902c815c093570a4d5c28357088d581ac07602f01600ae0520235581ac07602c015c0a404600b5581ac07602f01600ae04600b5581ac07602f015c0a404600b7702b814c08faa07502a81174c0b6057029e88144092011d10388144093c40a2049008e10288124023c40c2051024e8814409a011d1038814409b4409a049008f102881340934409e049008f1028813c0934409e04d008f1028813c09b4409e04d024d3c29b4f0a4f1037814409fbc09e047007ef027812c08f4d0a4d342834d09ad342534d088d3019806c028013409404400653019806c02e014009a04400652428349094d242234803401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b0050024811001192059024811748144092045b205102481168812408e009c9024811c08b44092047022d1818c06602b013808e04200357027811c00f5c092047003e3813c0920479e049023801eb813c092047,0xcd90cab0c7d0c4f0beb0bbd0b8f0b610b330b050aef0ad90ac30a5f09fb09970933090508d608a708780849081b07ed07bf079007610733070506d706a9067b064d061f060905f305c5059705690553053d0527051104fb04970433041d040703f1038d032902c502610232020401d601a80179014b00e700b9008b005c002e0000) else (0x3c81dc0ea069f703b815c06fee07f03b80dfdc0fe07702bff03b815c06fe40ee05701bff03c81dc06ffc0f207702bff03c81dc0cffc0f2077039fd03a815406bf40ea06501afa81e40ea035f207502a80d7c81d40ca035f503e81e40ebf40f207501afd03a81cc06be40ea07301adc429f710a6dc4293710a0dc426f7109adc425371088dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187883bc0e206f8103f81c40dfde06f02780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce04ffe071037819f881bc0d604ffe07103781afc81a4092029e206902480a7c81c40d2029d206502480a7881a40ca029d206702480a7881a40ce029e104081840b3c206102e80878410206102eef81fc0be04fdf02f815c09ffc0be057027ef81fc0be05bfe05f02d813ff817c0b6057be05b02b813eba147ae03700c005d02d015009801cae03700f806002e81680a801c,0xc320c040bd50ba60b770b490b1b0aed0abf0a910a630a350a0709d809aa097c094d091f08f108c308ad08970881086b0855083f0829081307af074b06e70683061f05f005c1059205630535050604d804aa047c044e042003f203c403960368033a030c02de02b002810252022301f401c501970168013a010c00de00c800640000))) else (if page < 6 then (if page < 5 then (0xaf048823c01f9e0af048823ebc13e091047d7824411e0879f048823c10f9809c04802341140840066482a4132089a904c8244113520990448216a4132089043c04102071020c081c40c20418082040f20418103c81840830104081e40e3020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079020c081f40f20718103f81840830207f0388106040fe079020c081fc0f20718103f81f40830207f03e81c6fe17dbf85e6fe171bf8506fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0de03ffe07b03b80fefa179be85c6fa14dbe8506fa135be84a6fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cfe07d03d80eff81f40f606bbc85c6f214dbc8526f2141bc84def2135bc84a6f2119bc8446f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81d40d2059,0xc380c090bda0bab0b7c0b4d0af70ac80a990a6a0a3b0a0b09dc09ac097d094d091e08ef08c0089108620833080407d507a607770748071906ea06d406be06a80692062e05ca0566050204d404a60490047a0464044e04380422040c03a80344031602e802d202bc02a60290027a0264024e0238022201be015a00f60092002e0000) else (0x7702f81600af053023805dde0af053823fa01700b00548298148088e90548224053d20b905480a6e4152089014f482c4152029b10548224053720b105480a6a414a089014dc82a414a029e9054829c053520a704480a6e41520a7014d882a414e029a9053821c04fce0a9053821edc1520a7043d782a414e087b705782a414fc20a104c808784142099048f0828413a099e1050827c133b00b8050026412c0940446c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031720a104c8066e413209500cd0826412a019b9050826412b4209904b8066e414209904bcc825c12a019b904c825c12b3209704a82275816c09e04b824810c016d704c825c02f6e09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10faa09904a80575416a09904aea826412a085d504e826412b600a004882381180880086802c01400910460220021a209104680474412208f008e8824411e08def06782bc11f9c09e048023c1140860076702b813c08f045021801d9e0af047821f3c13e08f043d7827c11e087,0xdbb0d650d360ce00cb10c820c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508af0859080307ad0757070106d206a306740645061605e705b80589055a050404d504a604770448041903ea03bb038c035d032e02ff02d002a1024b01f501c601970168013900e3008d005e002f0000)) else (if page < 7 then (0x1e20e1068833f841a20cf064f0834419e0cdee068033c1940c6047013bb81bc0d0067831811c04eee06f033c1940c6047013bbc1be0cf047f7837c19e0cbec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133b41a20cd062e883341960c5da06703301960c2045012ba81b40ce065830811404ae806c03401920c60620223601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41a20c9024e8832418a049e606b032018e0c2043011b5c18e087023f3835c18e087d7067831c10f920c7043811f9c1920c7043eb832418e087cf064831c10faa0c504281175419a0c5022ea832418a045d5064831410bca0d506483175419a0c9062ff030017e0ba05b027807dfe0bf05780fffc17e0b7057ff82fc17603fbf05d82bc07ffe0bf05d82bffc17e0bb05bfe030017a0ba05a0270079f20b90548266e416a0a904cdc82dc152099be05c02dc1640a604b00dbd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b805b829812c036f705b829c12fee0b7059825efc16e0b304bf902e81680b30510248065e40ba05b02cc1440920195d82dc166033bb05a82cc067e60b705a82cfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02e,0xfdd0fae0f7f0f500efa0ea40e4e0e1f0df00d9a0d440cee0cbf0c900c3a0be40b8e0b380ae20a8c0a360a0709d809820953092408f508c6089708680839080a07db07ac077d074e071f06c9069a066b063c060d05de05af0559052a04fb04cc0476042003ca03740345031602e70291023b020c01dd01ae0158010200ac00560000) else (0x7083781b80d806802800c10007083781b80d80500182000e106f03601a00a00304001c20dc06c03401400608083841a20a18083841ba0a1e106e834414301070837c143c20df0688286020e106f8346020e106f8377f81be0da06b033813c05eff070837c0bffe0e106f827f841be0cf02ff0837c19e09fff070837c19fc20df06b817f841be0d704fff83841be0d7e106f835c19ffe0e106f836f841be0db06bf083741aa05de106e835413bfa0e106e8357841ba0d5066f083741b60d5e106c8354133ec0de06c035c1a409602b7b03781b00d706302580adee0d7063825fdc1be0d704bef835c18e097d7069831c12fee0d7069831f7c1ae0d304bef835c1a60c7f406e03601aa0d20620253d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406e03601aa0c404a0153d41aa0c504afa83741aa095dd06a831412bea0dd06a8317741aa0d304af903681ac0d306102480a5e60d706a834f6c1ae0d5069c041e20e1068f8034419c0cc06402400a1c20d10488147c41c20d1028f883841a2091e106883240a3c20d10648247c41c20d1064f0834419a051e10688334123e20e10688337841a20cd064f0834419e091,0xdeb0d950d3e0ce70c900c600c300c010bd10ba20b720b420aec0abd0a8e0a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd0777072106f206c3069406650636060705d80582052c04d60480042a03fb03cc039d036e033f02e902ba028b025b020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xfe07b83c81cc0d605b01dbdc1ae0b703bff83dc1ae077f907b839c16ffe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cffe0f907b83cff01f00f50790390168074f506a82d40ebfa0f506a81d7f41ea0d505afe83d41ca0d5f907a83540ebf20f506a82d7e41ea0e506afe83e41ea0d5f5079835416bfa0f50798357e41ea0f306ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07403401600708003c41d80e806802c00e1e20e906881c6020f107481c7c41da0d1038c041e20ed038f883bc1a20718083c41de0718083c41de0e9f107783b41a3fc0f007783a81cc0ce03777833c15e06fff07782bc0dffe0ef06781bffc1de0cf057ff83bc1ce0afff07783ac0dffe0ef07582bffc1de0eb067f883bc19e06ff1077833c15ffe0f107782bfc41de0e7057f883bc1d60afff07883bc1d7f40ee07603ac1940aa0357c03c01d20e607203200d1f20e906482a7c41d20c9054fc83c41d20a9e90728324153f20e907282a7c41d20e5054f4839c1920a9f9074839c153e20e907382a7d81dc0e8073831814c066f407603a01ca0c40520192000e106f03701b00d00504001c20de06e03601a0060,0xdec0d960d670d380d090cda0cab0c7c0c4d0c1e0bc80b990b6a0b3b0b0c0add0aae0a7f0a500a2109f209c3096c091508bf0868081107e207b207830753072406f406c40695063f061005e105b205830554052504f604c704980469043a040b03dc03ad0357030102d202a302740245021601e701b80189015a010400ae00570000) else (0xcf054826409e02900ce682a413204d01480672c15209902580a4033920a904c8124052019c7054826408e02900ce282a41320450148066fc15209901f80a40336e0a904c80dc052019b5054826406a02900cd982a41320330148066bc15209901780a4033fa0a904b81f4052017f1054825c0e202900bda82a412e035014805e020a90488204052011fd05482440fa029008fc82a41220790148047c415209103880a4023de0a904881bc052011e105482440c2029008ef82a412205f01480475415209102a80a40239a0a90488134052011cb0548244096029008e482a412204901480471415209102280a40237e0a904880fc052011a904c8244052019008d4825c12202900b8047c415208f03880a401f5209904780a403200f8083c41c20818083e41c20818083e41e20e18083f41e20e18083f41f20e18083fc1e20e18083fc1f20e18083fc1fa0e18003fc1f40f607703780fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83bc1be07fff07b837c0fffe0f706f82fffc1ee0ef06fff83ec1de0dfff07d83dc1bffe0fb07b83be000fd07d03d01d80dc05e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83d417a07dfe07d83c81d40da05d01ebf41f60f305dff83f41f60ebff07e83ec1e70007c83d81e80e806c02e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83dc1ea0e9,0x10f410ab106210190fd00f870f3e0ef50eac0e630e1a0dd10d880d3f0cf60cac0c630c1a0bd10b880b3f0af60aad0a640a1b09d20989094008f708ae0865081c07ec07bc078c075c072c06fc06cc069c064505ee059705680539050a04db04ac047d044e03f703a0034a02f302c4026e023f021001e1018a013300dd0086002f0000)) else (if page < 11 then (0x51802e4c1172008b008480040017fa0f905481f40f2029fb07c82a40f6079014ff83c415207f03880a7f41e20a903e81c4053f60f105481ec0e2029f907882a40f2071014fb83c415207703880a7e41de0a903c81bc053fa0e105481f40c2029f907082a40f2061014f8838415207103080a7bc1c20a90378184053f60df05481ec0be029f906f82a40f205f014f8837c15207102f80a7f41aa0a903e8154053f60d505481ec0aa029f906a82a40f2055014f8835415207102a80a7841aa0a90308154053e20d305481c40a6029f906682a40f204d014f8833415207102680a7c41960a9038812c053de0cb05481bc096029fd06482a40fa049014fc832415207902480a7c41920a90388124053de0c905481bc092029e106482a40c2049014ea832415205502480a7c418e0a9038811c053fa0c505481f408a029f906282a40f2045014f8831415207102280a7f417e0a903e80fc053f20bf05481e407e029f105f82a40e203f014f882dc15207101b80a7f416a0a903e80d4053f20b505481e406a029f105a82a40e2035014f082d415206101a80a7f41660a903e80cc053f20b305481e4066029ef05982a40de033014f882bc15207101780a6020a904c8204052019fd05482640fa02900cfd82a413207b0148067e415209903c80a4033ee0a904c81dc052019f505482640ea02900cf882a41320710148067bc15209903780a4033c20a904c8184052019df05482640be02900cea82a413205501480674c15209902980a4033a20a904c8144052019,0x118b11761161113f111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803ff03b6036c032302da0291024801ff01b6016d012400db009200490000) else (0xfe05181fbf014607cf805181e3e00f0023f0038008f58146056ce051813b3014604cc8024008f0c14786023c0051810300080023b605180dad806c023b405180d2d0068023fe04981fbf012607cf804981e33012604cc3049e0024c081fc09003f0043f012007c0087c02400f0010f004801c0021ac09002b00433812004e008660240098010c804801200218609000848010c021800900200042d81200360085a0240068010ae04800b80214609000848008c021260900087f022c0fdfc07e005fe022c0f9f807c005fc022c0f1f0078005f801c0017ac08b02b6b01580179c08b02766022c0999804c005e401200178608b8b021e1802f00116040c0020002ed8116036b601b002ed0116034b401a002e8c11716023,0x8b408920870084e082c080a07e807c607a40782076d07580736071406f206d006ae068c066a06480626060405ef05cd059e056f0540051104e204b3048404550433041103e203b3038403550333031102ef02cd02ab0289026702450223020101df01bd019b0179015701350120010b00f600d400b20090006e004c002a00150000))) else (if page < 14 then (if page < 13 then (0x35819c0560277f03300fc04cfc06601f0099f00cc03c0133c01980700266b03300ac04cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091ac0c802b01233819004e024660320098048fe06181fbf018607cf806181e3e00f0043f0038010f3818604ecc061813320090043fe06001f8081f80c003e0103e01800780206b03000ac040ce0600138081980c0026010320180048020618300081800430207f02d80fc036fc05b01f006df00b603c00dbc016c07001b6b02d80ac036ce05b013806d980b602600db2016c04801b6182d806d6c04301b6002d8080036fe05a01f8069f80b403e00d3e016807801a7802d00e0034d605a01580699c0b402700d33016804c01a6402d0090034c305a00d2d0086034c005a01000696c0b401b00d3f015c07c0177c02b80f002ef005701c005dac0ae02b00bb3815c04e0176602b809802ec8057012005d800ae02000bad815c0360175a02b806802e,0xb0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a7087808560834081207f007ce07ac078a07680739070a06db06ac067d064e061f05fd05db05ac057d054e051f04f004c1049204630441041f03f003c1039203630334030502d602a7027802560234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7101880a6080c4053da06dbd01eed006ed01eca00df404b5602bd602f015f602f015d2025002ea029012d60239c047f808403f0807c01f7403a015ba02100ec201d00aed816eec0773e01f9d00edb01ddb00ef601d8d006cd00e80366803400b3402200d8803400b5802fc017a00b8e027003ce017003c7007801e7007801e2805400b500480170c0874602387003c28016180163002d8017811bbf771b6ff81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070fe06b01f80adf80d603e015be01ac07802b7803580e0056fe06701f809df80ce03e013be019c0780277803380e004e,0x78307620741072c0717070306ef06dc06c906b406930673065306330620060d05ed05cd05ac058b056b05560541052c0517050304ef04dc04c704a604850464044504320421041003ef03cf03ae038e036d034e03390324030f02fa02e602d302c202aa029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 15 then (0x17e09f04bcf825c11fb40ba04f027012408adb045dd822f6c13f7609f9f045ed8276ec13b3a08b9f04ece823410b9a091046ce824411b2208d042c5802eac1171e08bc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c5046821708144092045021810986087a3043c9821e2c10f86085a3042c982162c10b0e085ee073019f503980cfe81b409bc40da04dfa071036f10368197e81b40d7c40da06bf606b015ef03580af781ac097dc0ce027de067013f581af9c0cfca065ba05b025c7021fd01e80d7e810407b0407a01d8203d01afd01e80ee080f4077d80cc057ec07e03bfc07602bfc076033,0x76d074b072906e006cb06b606a1068c06770662064d06380623060105df05bd059b05860571055c053a051804f604d404b20490046e0425041003fb03e603d103bc03a70392037d036803470326030502e402c302a202810260023f021e01fd01dc01bb01a60191017c015b01470126010500e400c300a200810061004000200000) else (0x1e20ed066fe83c41dbe20ed072f883b41d7f60eb065f783ac157de0eb065fd83bc1d7ce0c7053fb839c14fde0e7063fb83bc1cfe40ea07303901840a2f3051f9830fac147d60c3e7051f3830f94147ca0c3f3072fd837c1b7be0db065ef836c1a7a60c3cb061e3830f14187fa0bd04efe82f416b7a0b504efe82f41777a0bb05afd82fc1777e0bb059de82ec167e20b1054d882a4123620af054f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ed058d88237b41575608dbd055d58297ac15e0abbb05782af941520a5a90528216d41520a5b3051d5828e9c1474a0a3df04f823f7c13e097,0x7550733071106ef06cd06ab0689066706450623060105df05bd0574055f054a05350520050b04f604e104cc04b7049504730451043c0427041203fd03db03b90397037503530331030f02ed02cb02a90287023e0229021401ff01ea01d501c001ab01960181016c01570142012000fe00dc00ba00980083006e0059004400220000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x10007e83e81c20cd05e01f2000fd07d03d01b807cb803c00f207103601400920410186b03200f205900cde418009004001400820380100044011f20f105a82a414c088fd07083781b00d00500183601a00c906303101520488803841a20c9018008002200c0047a036018609402a6182c014008e04602200212e08a04200dc02f8c0a604b0238110087f807802000f207603a01c40d806802800e0061e20e105002441180880087f83e41ee09e04b824810c016f806282140f0049022de01f008003c81d009203801480673013809004682281094806401a00ae0500248110011c20dd06a82e813c0920457e03901b80a6e008003f81f40e20500278124053840a9051026412408a044c001c20de06c03341400608003fc1c20d80678334140060d306382d813c097049005bec16c0b305102480657c0b005782a812e09104380bbb01b80cf066831011804ced050024411c0880087a02e016a09404680d3c012008003881b00a0049014808002200cf207883bc1c80c2057828bf41f60eb04f027012408aee05f02bc14c08e01768028012208e04400429c0ef06381b80bc057028013c01db40af05582781380920454001fe0f1075837817c09e04e024811407ed806b82e0140099048821c031fc0f804001fc0f207603701a00bc05801f00e3f81e00ef075039815e09104781baf00f804001fc0f207402c015c071fe0fd07d828c13c09cff07e83ec13c09c049022ae20f804001e40ec07403400e2f81600af05502980fe071037fc82e014604101ed20190079034015c0a004f0248022800c002080f806a0300148082000f107603a01c20c905801c2000f1074038419a0b00386b82e016e0a303f810407fdc0da05f02c015e0a604f027012402ebc03e010007f03c81d00d003701aee034019a0ca0620133cc1a60b3fb079834fdc1e60b3fb07b83cfd41e60b3fb07a83cff41da0cd,0x1591153a14f0147f144313c5137c132612d0125f122311cd1191114810b1105b0ff80faf0f3e0ef50e910e3b0e0e0d9d0d470cf00c8c0c360bed0b8a0b340aeb0aa20a1809c2096c092308da0869081307880725068e061e05ad0564050e04aa0447040b039a033602d2027b022501a8013700ee00cc00aa00880066004400220000) else (0x53019807d02d814009e04d0227c03c010007903a01c40d806802c0140070030d0054828013a0990488042f80fc03e81e40d80550268107c019807d036ee03601aa0c304a0152e00f003e81e40e20500248104061d20cc06403141840840268127901980c8062830810804d024de01f008003e81e40d005502480e29011006402400d0050027812c0920440180044018008e806b83541920c4044021c0917807c02000fa079034016006a019e806c03401920c40438122f00f804001e40e805802b80e006f980c803601a00a00430148047b81da0af053023805dfe0f907083701b00d00678183e41e20e106682a40e17007802000fa0710340140061fe0f907883a01a00cf0387f83c41c20dc06b8280132060b803c010007103601a0092030008fa02f016a0a904c825006940060020008203c01c0064023e20ee07603401920a90387e83c41c20dc06c0340140060d80500264128088043806002ff80f807803841b80d806803001400800307f83841b80d806802800c10007883a01a00bd0385c01f20f1070833415208003881b00d005001850018008002080f807803000cf7836819c0cb0610228095b00d0067832418808804381235419a0bc0500274129fa0e1050027412808c00e6c035c14009904a022010e018e106a82f014009d042ff83c41d80e807082c015e0709481b007803001500900197007802000e20680280134061d0c1e40728003fc1f20e106e035c140060bc05c028c128034be058028c13c0900177c030010007903b01d00b004101f00f0070030fd07d03d01d80e105e01f3c41d00d806a83341920880246c035c1aa0c205c028814009904902281100188003fc1c20dc06b8280132060a403200f206802b813c092019008d3019806c02e0134092044008c001fa0e106c03341920a00307f83841be0ba04e0248115d40ba05702ac14408af0060024010007103401240820380148080022008f107082c01400910470230111f20f107703a01c20cf0386102bc1520a505102801320920488228021fe0fd07883a01600af0384001e20ee07603a01c20cd0587f833c17c0af05300b801f4806401a00b00500268124022005,0x18bf185b17c4176e170a16db1692162115be155b14ea143813d51364130e129d123a11f1118e114510e1108b10280fb70f610efd0ea70e440de10d570d010cb70c1f0bbb0b650b020ab90a630a0009b7095408fd08990874081007d4078b06f4069e063b05a4054004cf046b040703b1036802c40261020b0181012b00c700710000)) else (if page < 19 then (0x169c18009d021010330836818405a0214d016807401e00e006a0238003e41d00e106a82e016a078ff07e82f81760a3aa03901a80cc06402100e805c02b011002a4e07203501980c804201145415406a01d00b80560220055041cc07603701a00ce0460135041c807403601a00ca0440124201b008803c01800a8048014006002000b7d03600f006002a01200322206c01e00c00540240065240d803c01800a804800c9a81b007803001500900194103600f006002a0120032f206c01e00c00540240065c40d803c01800a804800c8882700b803c010007402800ca6821808c02600b003801000788821808c02600b0038010007a4821808c02600b003801000794821808c02600b0038010007b8821808c02600b0038010007a6821008802400a003001000588821008802400a0030010005a7821008802400a0030010005a4821008802400a00300100059a821008802400a0030010005a0821008802400a0030010005bc821008802400a00300100059b821008802400a003001000594821008802400a0030010005b8821008802400a0030010005ba45a7051027804401eba45a9051008ad415fc13801cafc08a04302100140060025540450210014004aa808a043002800d988c720ba01d66031b82e80758e0c1e0b601b6610640308090042d14661061010bb583f80fdb68d67ac8d178d8c1f838ba76a0b03698affdac1f0078c004802000da05002080e004001100467832415e0a004882200210007c83a01c20d505c01e00ebc20dc06b833c19a0a004c8183841b80d706a833c19a0a00306e034018604cf00600240100071024810405202000c8046680b404a81d007803801a8090033780b805a829012807d03c81d7841aa0b8050027413208800c6c02dc1520a004c822010e018,0x1465142613e71390132c12f01266120f11ab114710e3105910020fab0f540efd0ea60e4f0df80d940d300ccc0c680c040ba00b3c0ad80a740a1009ac094808e40880081c07b8076c073a070806af0670063105ff05cd059b055c052a050504ed04d504bd04a5048d0475045003d3037d031902b602530224019a012900c600630000) else (0x1f00c004001e40e806802c01040780380180083f41b80d806a834818807903a80d74017a0a00488220021cc0d6067031c1200860086b83541700b704c82501100188003fc1fa0f4078835413c09c04902280f9ae0cf0530258122088043ec02e01320930440063541920a404c8230110085d706482e0132094044021c0314e06701b80bc04f026811801dfe0f107603a01a00b00387402e01600a9052028c111fc0ae02080fc06ffc0ee053023808203f01bfe836c1b00d706a8310128054c605b82a413208e044021ff41b40bd04f027012408abc03e010007903401840ae03801be783241840b005102801240910450220021b00d5061028814009f04c824812208f0450062000ff07e83d01aa0ba04f027012408a03e64831c12008702b0043fc1fa0fb07303901840a2e806c03541a00c9061028814009204882281100480087403601a00c905002441100870240042c015e0aa05302380fe06f02780bbfc1f20f707503901840a28003c41d00d0058028012208803800437817c0a004f8264122087a082d80ec03e01c00dc04c016d606402d812e08f0430122d3832013c07f02d012008203fff07903c41de0e4061028a000ff07883b01ce0b005481c3f81dc0c005b02c015e0a604f023807c02ebf03f81de08003f81d80bc04f01f7f02d810007f03b017809e03801b80bc052016a082d80ec07501f00e006e03500b0057fc1600af055029811c02efd07a83a81cc0d5061028bfc1fa0f4076037017807cd70648280132094044021c031f00b604001e40ec07402c00f8070037013005a6a0c0040010407c03c01c00c3e016808003c81d00d005801e00e006a02400a76834014009104400430015c080037010407803801b80c005e0290075e418008002080f80780380187f030010007f03c81b80bc04101f00f00700370185fc18008002080f80780380186c02dc14009904a0220031fa0fb07303901840a204f027012408afd07d83981c80db061028b741b00d506282801320960440063601a00c906182200917e07f02000fe0790370178082037bf03f810007f03b01b80bc041017ec028013209304400624010c0840084001fa0fa076035417807ce806a83401920c60440123fc1fa0f106a82f013c09c04902280f9c20df05a015809c034,0x19fd196618f618ad185717f41769171316ca1674161115ad1557150114c5146f140c13b6136012ef126511ce114310fa10a40ff30f760f060eb00e320ddc0d780d220cbc0c660c020b780b070a7009f2099c094608f0088d07f6079206fb06b2061b05b7051304af045903dc0386031602cd025c01eb01a20173011c00c600490000))) else (if page < 22 then (if page < 21 then (0x3c81e20ea07483081520a29a02d00f607301e00e006e0350127f838417c0a004f825811c01ebc03e010007903b01a00b0035ee06f033c19a0c6047013ae00f003e81c40d006102800c37019e0cd06202ac0997007802000e206e0340142ec16e0b0057829811c02ee8470303501980c9fe0f907883a01b00d705c01e220090028008002200e0046f03601ae0d204b013c092047e806102e01600a90530290144099049022be41b80d506202d4132054fe07b83c81cc0d605b01fb31830a700e004800c0043d41b00d506282e013209604400633c18c0b70578264110087c004e01c00900180087c83a01b00d505c02dc16a09904b81e0069fe0f907883a01b00b805b81e2000f906c03541700b705a826412e07801a7c03601aa099044021c0f003601a0062000ff07c83dc1e40f107403901840b005101c2d50270120084026804001b6ac1840a204f01080456ac1840a202100e8045f80b404001f40e806c02e00f00700350120053e41b00d506102dc1440a004c824811408800c7903c41da0e6061028be41ae0be05c02dc14c09901b5f81fc08003f81b80bc05702080defc0fe04001fc0dc05e02080dc066027d7063029813208e044021e000ff07c83d01b00b805b81e3601a00c205c02c01440a004c824812208a00c0043c41de07f037ec031c14009904a022010e018bc03f81f009004001e40e806801b80d4021fe0f107403841600af05302380e002ef105f029812008e03f00b8021fe0f105f029812008e0170043fc1e20be057829811c02ef1074036019e0c9044021c0917807f83e01ee0d704001e40e806801c7c03541920c0050026412208804280e00313405a01dc0e803f01e00e006e0350127402e016a0b00548298111e80b805a82c014009704a024411008701a0043f818008003f81d80dc05e02080f80780380187f02d815c04101f80bb54148099046022010a045d806a82d415209904b0220031b00d505b82d41320880438062980cc03e818409e04d0220032f00f804001e40e806802b80e3f81680ae02080fc069700b505902500fa07903ad3019806c02e013c09a0440067f83b81600af055029808203f01be102cc1140860427b035c17c0b805b8298132036,0x193a18e41873181017ac175616f216a9165215fc15bd155a150314a0141613c0136a1352131612a612501207117d111a108f10120f7a0f210ed50e890df20d5b0d120caf0c3e0bc00b6a0b060a620a3309d0094508c80865080207ac074906cb064105c3056d04d6043f03f603a0033d02da0276021201c90173010f009f00630000) else (0x4001fa0fa076037008203dfd07a83c81da0e6061028a800c003e81e40820380180083a01700af0548298148088ff07c83a01c20d805c02dc0f1fe0ee05d82c015e08e0175d82e016e0b50520250069b00b5054826412c0880428062aa044012008a0278124060020008802bfc1f20f707503a41840a905150018008002080d40600290106b02d812e092047815c06faa0a404c8244110085022d301e00cc03e81840a004d0220033f41aa0a004e82641191004801340920300100044011ec0be05b82a413208701b7e03300fa07903601540a004d0248104019aa0c90588250110085f605f02e016e0a904c821c06dae0d006783241880c2051026412408a02470307801c2000e106e036019e0a00307c03c010007903b01c40d806802c0140070030e0617007802000fe07903901c40a0030e0617007802000fe07903901c40d40640285c40d803c01a80c0054011002fc83701aa0c205c02d41440a004c824811405400c4001fa0ec070835416a07cf907a03841b80d506202500a9a00c205782881400920488228110010d0058028012208804280433019006c03401700b00500268124022005a68254088035006002000b0007e83d01b80a0048823811007c0085f01f808003e81e40d805c01ad2019006802c015c0a0049004001ebf82d00695502900c804501a00b0050027813409200a0047403841920c404c8244110048aa808a02480a40140098802400a004901800800220058003f41f20f406e03601840bc05c02a414407c03c6a8310152099048822010b4c06601f40d805b028013c09a00c8003f41f20e106a82ac0f95502900c804501a00b0050027813409201100500222206801c00c00520260120023b81a20b005782a814c08602780b8023880b104a022010bc20d5066832418c0990440123841a00cf06682f416a09e04e024811808a0265a706602740990007f83d81dc0db05f01fb77033017409e04e01338181c80e206f032013ef80fc04001f40e806c02d80f2000e106f03541a00a00306602d382e814409e02080fc06e0228003c41d80e706802c00e17e07f01fc0f4079037010406f550114029008802801355011400a0030013e41e40ea07483081520a2,0x192718d0187a181617c0175d170716b1164e15ce156b150714b1145b13ea13a1133d12e7125d121411b11127110210ab10140f940f070ea30dff0da80d450cc80c720be80b910b130aaf0a3e0a19097f091c08d0086c07c70771070006a90602059e052104e5048203eb03b90362031602ca0266020f019c014500e1009500560000)) else (if page < 23 then (0xd805c02801320940438063f81f20a104381fbf81dc0c005b02c015e0a604f02380820370177203501980c804201980b80560220054a410804d0248090028008002d0410804d024809002800c0040016000f907a03c41aa0c905c01e3f41f60df05e82781380920457903c41de0e4067821f6019e0cd06483101100870244001e20ec074033c160070fe07c83c41c20c604401f80913407c83d41aa0b403e80e006a02400a5f02ec1600af053023805d3405a01d007803701a8090029d00b805802a4148097044021e800c003c81c40820350180082000fd07d03e41c20d503e7c835c16e09904a0220031fa0fb07c83a415209e04e021e800c0040010406e03501800832818c06a03301680ac04e025811c08400a0034001fa0f406a833417807ca0821009a04901a8090032005e8070836019e0c9044021c09120086028011806002600b004401c00c004001e20090026812406002f008801e680b401f80f007003701a809c048014f507403601aa0c904b82541100870245e01f008003c81a00ae04901c00dfd016e0b50588250069550220090045013c0600200088030014008d5068032418c08803c81a4053f00c804001e40e806802c014009204401c0023841aa0cd06482c40997007801e40e204d0248104061c20df06782e813809204550018007d03081040700300107403841b00d506483081440a004902441140880240043f41f20e106a8340140060ed4703f0075039819c0b005782a814c08e03700bac014a0a00488238110010af050026412208c04380428206801c00c00520260120023c01de0af03f81c00dfd00e106b834019208804381238419a0b0050024411c088d505c02801320960440063f41f40f406a833417807c9481340920350120064010005ff07d03b01d60ca057f8035418a0700228016000fd07c83d81aa0b804c81e37715fc1840a2021008a2009002781340600200088022aa04401e009004781c00600200060022800c003e81e40820300100066800c002080dc06a0300178083fc1f60f507303901840a204f027012408ad506682a4132088042ea83341520940440217e81e40be05e02ec16c0b4055028812403701af803a01b00d006302640e0048,0x193c18e618aa18131797173316c2165e15fb15b2154f14f81495141713c1135d12fa1296123f11e911861122108b10340fd00f6d0ed60e720df40d770d060cbd0c300bcd0b360aed0a890a3309cf091e08c808b0082607d0077a071606cd066a061405be0568050404bb0472040e03c2035e02de027a0216018c014300fa00630000) else (0x7030bc03e010007903881b40d006601c00dc06bf00c804001e40d0057028013c09203801b8023f81f60df06b033813c05ef006002000fa071034012408203e01c00c0023fe0fd07d83841be09c049022a000fd07c83841aa0b103e50018007d038810407c0380185c419006802b81400920440046402400f206802b814009e04901800bc02200c0047f83c41c20d806782800c17007803841a20c904001c40d80680186c02e01320940440104042011a605202200cc06402400d8068028013c09a04902200c002200c0044001fe0e106c033c1920a003070303f81f40f606603270303c81d40d406601af0303901c40da066f006002000e206c034012408203e01e00e0060011cf06482dc15e099044021fd01b80d80498153e41aa0bc05a8290132034f906a82d416409901a7e83d40f2075a0030010004101e00dc060020a683200d00570280124088008f006402000e206c02c01400920460148047c0120071034014009e04d0178080023fe0f907b83bc1c80c2057828b541920b805a82801320960447f83e41e80e806c02e00f1fa0d505a82a4132034f107083601840b8058028814009904902441140180086c03541700a004c822010a018e106a82e016a0a004c8220031ac0bf053825c12408600b5f01f807d03c818409a035b803c00f207103601840920410185e01f008003c81a00ce05801c00df3012006c02e014009a0440180080022008d506482a413208c0440217c41c20c205782881400920488228110010f907883841520a004882200e0010a0030010007902080d4060020f8060024010007903a01a00b00500248104052020008fc83a01600a90530290132088f806002000fe07903401600820370105c01e008003881a00c204d0185f82dc08203ffe05f82dc08203fafe0f804281e2bf83e01840a203c7702dc15e08e04680ba800bf05b82bc10004101e00e0061f20f105b82c01520a605202238185c01e007f0268124082029fd070834019a0c40460133200d0058028012408802400a00300100059401dc0d003801b80c005202400b80222009003081340820300088023b01c20d5066831012204cf906a82f01700b504280d2e00f004001c40d004f017804777169c1840a202d010807402200f4401200710268080022008,0x19fb196118ca187417dd177a172316bf165b15b7156114e3148013a7134312f712ab126c11c81172113610e01097106810040fa00f160e990e360dd30d7d0d340c830c200bbd0b670b100a9f0a2e09a4094e08c4085407f0073f06dc065f05fb05cc0590055e051f04d604650402039c034602bc023e01da0184012e00ca00570000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x2bf15541255902d00e803c01c00554c0b403a00f00700153302d00e803c01c0054540b403a00f00700155406a02d00e805c02b011007803800ae406a0330190084022005001800915021008801400600257408402200500180094702100880140060024cc08402200500180092102100880140060025501a808403a01700ac04400a0030012c015541240900087f03e81ec0cc064021008803c01c00545012805400e006002a004a903480e405a02a014c0853205901c8074036019808abf830013c040fe077037c1800b6058029811c04001b80ba9811006602400de06c028013c09a0440180044018008be05301f80cc04902000fa06c028010807803a011007803800c00500180094006002d00e804201e00e006002000aafe0cc0265f02980fc06602000fa06c02d814009a03c0067f83841b00d50668324140060a603300d8050022002e980cc036014009a0440108077d01c20d806a82e816c0b304f027012808a02a00ca000fd07c835419a0bc03e67832415e0a604b022010fc0c0fe07d03a81c40de035f906a82dc16a099044021c031f20e806a82e016e0b505002640f003400c4001fe0f907b83d41e20e806a83081600a20387c835416a0a004c82200317c0b00578298140099048821c05c010d706a82e0132094044021c0310007f83f41d80e607203701840bc05101f3fc1600af054828012208804380b8021f20e805e82c01520a604c8223e41e20e106e0264122060ee05b82c015e0aa05301fc08203f8003c41d80e8070833c1600afff07703a01700b005782a414c08802080fc06f0007c83601aa0b805b82d413208803c00d00317c07e035410007d036015408a03c8003fc1f40f607703841ae07eff07e83ec1ee0e106c0354140060d505e02e016a08503a80d38181fc0f207503881bc06b1004c82400b2050018006402200ca083e010007903a01a00ae038d805c02dc14009904a022010ffe0f107403841a00b005781c2f80fc03e81e40aa04d020dc010007103701a009a030008ff83f41c20d806b83541400608003841bc0d806a82800c005dff07e83841bc0d806a82800c17004001fc0e206c03581a009a0490187f83c41c20de06c0324140060ff05d82c015e0a604700bb8419e0c205802881400920488228110010,0x19f219cd1983193918ef18a5182817b9176f172516db1691164715ca158b150f14b81461140a13d8134e129c11a9112c1107106f100c0fc20f5e0eba0e630e0d0db40d510cc70c2f0bd90b5c0af90a6e09f1098e093808c8086407cd073506c4066005f0059a054104d0046c040903a6034f02eb0288022401c1014300e0008a0000) else (0x2bf82d814409c01b57021810802eafe0fd07082d812808502080d80420118003b01c20db068033413208c0300132000e106f03701a00990306402a414e08402400daa4132089011e702b812008f045021c02200fe106b82e016e0a004c82500319c086042013aaa03c019009004302100f2071034016009a04902080bc023e00c004802000f20710248104032011f8060024010007903a01a00b00500248104032011ec070836c19e0cd0460133c012008003881a00a004f01800bc02200c0047b82dc0f2077e906b03381900c70610127981ac0ce064031c184049b803f01e00ce04001e40e2068024810405e011c804801e40d005502801240600200088016481160840030013e010c08403c7f021810807ee106d02e8142099049022b841920a904c824411c08c0446c02e014009904982233815c09e048023c114011ec06e034019a08b0264001fa0f0070832418009904081e40c0051008f803380a204d008e6021810804cf107682e016a0a40430210098034ec05e02c014808bcc049022810804c00257e049022810800a002600218108040fc04302100f96c08604200dbe01e00bc05c02d414809404001f40f207103401600a003801844019e08f04380c004001100600235819c07f03b01c40bc05802b814009e04600b003a2009002800c0040011005f083701b00d004f826411e060f004802000e20680268080022008afe0f006102880e11106701b80bc04f026811801df009204302100f1d00d80618220091f00a904c82240f10107c03c01c20c0040db82c015208b03f810407fc20df06b82e81380920456402400d00580268124060020008802000bb00c304c81f40f2075de06c030c12c08a04302100ad7c0a603f01c20dd06c02e016a099045021810808003c81b0092041008de01f80f806b03301000790340130070035f006002000fa07903881a00a004101c00c0041b00b80500264126018f807803a41900a30345041e008003881b80d0050b805b82c814c09602080fc06d550114086013803c01510070828413204d02480c0022008,0x17a61767173816b8163a15e3159a156b150814a5147613b513381294123e11a71178112210cc10340faa0f6e0f3f0f100eba0e570e0e0db80d6f0cd70c9b0c6c0bfc0bc00b770b2b0afc0acd0a9e09d3096208be086708040794075506f106b50679063d05f3059d054704bd04740411032b02a0020901c00177012000bd00710000)) else (if page < 27 then (0x24010c050027812406002600b0044018008003ff83c41c20cd05802bc0e180090042020009a04902080dc040014008802000bfa0f107703a01c20b00386002b8120080028010407c038017809802200e006002300120080026812408203e01c0080022008e10600284132080026812408203e01c0044011f00f107782bc0f004ee106c035c1aa0b805a829013c09404902280fa07903a8153701b00d706a831c18809704a0153981800b6057029c10c04001bf882c015e0aa047021810804101f80dfe01c20d806a830c1800b504a021810808003c81a00a804d024810406e030c005b02c015e0a604580f805d600af053022c08203f01bea830016a0a904c824010c08404001e409a04902080e00400110045001aa0c806002d415209904001e40900380180082f814c07083601700b5054828813209204502240f206c02a0124082011f006402000f2071034015409a0490088022200e1060028413204d02481000600119b02d80fe07902080dc04c016fc04301f000df808703e00132418e0a604c823811008702b013b0013209702000dc02f01070837c17009904b0250111fe0f107083701b00d70680183e018008003f81e40e806802080f006e030e106a82e016a0a004c82581117e07f02000fe07a03c817807c037bc03e0100079034015c0aa03801bff83f41c20dc068033c132060afe0fc06102880f90007903c41d80e807203401840af0517883b41c20b0050024411c0888003c41c20d806782e814009c04902280c1c20cd054828012208e0446b0300092047020001e900c8034015c0a004900c802000ffe0f9078038419e0cd04c81c00c14104001c40dc06c0340140061400880300120080028010407c02000880229c10007f83841b00cd0500218108071030015c09202f008fc83841aa0c405d02d413c09904902280a91107802000fa07103401400614107802000e206e0360140061900860420123fc19e0b7050027c10fd00e706c03241880880438122200e105082640a00300088030011f00e606b03081700a9053026412c092045022406d0007883841b00d606a8320140092048022c10c08403c81b00d0060026812406002f00b0044011ac086042015b0817c0b805a829813208604201f80ac036c205c029813208a04302100fc05601b4001fa0f107083541700b5054826410c084d506002e016e09904a02200f20590248103c41d80e106a822c10c08402650412004d02480c00400110047c03000fa07903a01a009204101800800330007e03c41d00e105802181080790380154092041008ed02dc1600af0550298138092047022805d0007e83c41c20d806682800c1800a90538210080036,0x1e6e1dd71d811cdd1c871bd61b4c1ab51a6c19ae193e18db185e176c170916b315db1536145013c6134812e412b51286121611cd11691106107c10190fa80f370ed40e950e170db40d290cd30c8a0c190ba90b450aba09fb0971090d08a9087a083107ce075d06b90585055604cc044f03c4033a02d7027301e9013700ad00490000) else (0xf1070828012208e04400430816c0a204f027012408a04300d800de00c2051027012408a038016807402200f0072d816a0a904c81f00a803601a78032018009904001f40e2068028012408804100ce402180d0050024811808802600b0038010007e106f835c10c08403f58028012208b0440042e00f0067033015c08003881a00a0030b803f01e00cc04001f00e206802800c2800c004c820008203c01800640137007c83c01c20d8050024010007d034012406002f0087c82e0152099048021c08203f01b00bc02140060020008203c01c00dc05ffa0e106c035c1400900388144092010d505c02dc16a09904802200f20590248043b01c20db04802300e20510248043f01f008003e81e40d806802e016006a019bc03e01920c704802000f207403881a00a204d01c0043c018008003e81c40a004f02080e006e02fb883000fa07102080f8070030ce04801c40a204d0087083341520a00488220021c20d1066812002141066032012005c02c013c09a04902200c00220088003c41c20d806b833c140060c005b02400fe07d03c81c40a004101c00dc02c011006001e000ff07083701b00b6050026412e092043018002d1007883841840a204c824811408502681240600200088023fc1e20e106e034019e0990307a03601aa0c304a0152d483681840c005101680840400117e83c41d00b004302100e004101f80de2c1080060027c83541700b5050026412c088a483c018008003c81c40a004902080f8070030f107083081800a204c8248114085040013409204101e00dc040011004780300100071034013409204101f00f0070030008e0024010007d0280124082037010004400b80090040014009204101e00dc040011002f08300142099040013409204101e00dc022008f806002000fe07903a016008203c01b80c2980cc03901b00cc064028013c09a04402100e804401e00e0030015d00e106a83341920990440123e019008003c81a00b005702681240700370088016000ff07083541a00ba04f02701320920450182000e106e03601a009902080840237c0aa054823810c08403f81c40df8009004001c409a04101e00dc04001100467027812008f043013c023dc0de06802a4144099049022409d0c084021df81fc0e106f835c10c08404001d80e203eb4e0c2051024810c08403f81f40f6042011007b841900c005082640d005702801340880400180047f81f40f6042011007803800a0030013841b40af05582841320920457f83e41c20dc06c033c19a0608003fc1c20d8066827c132060c20580298124086042010407e037008803f601840b80538288140099049022810e0188003f41f20f007083701b00d506603201400900300142000f007083701b00d106603201400900300143fc1fa0f1070833c160070,0x1fc01f6a1eed1e561df31d4f1cb81c6f1c261ba81b2a1ab91a07197d1919189c181217a21718166615dc1578152f14d9149d13f8139412d612311172110f10c610530fd60fa70f440eac0dc70d230c990c0f0b780aee0a1509b2090e087608050795070b06b506450623059804fe045a03de037b031802b4022a01a000ee00560000))) else (if page < 30 then (if page < 29 then (0x7083701b00d0067833418e0c405001800996e09904b8218108056f007082c01520a205002200e00510248043841a00a905002441100870270130021e00e1064022c0fa07903401540a00110046702d814409e04e022810c085024811c06df00ce045021810a078024811eaa022810c04f024811c015dc0b0055029811c08604200ba000f007083781b00ce06402801200600285a024811408401a0012d012408a04200d0014004a483c00e206e03601a00a0030b0050027412208e0440042680b403c81d008203c01a80900294102c00e004001900b0050011ac0b604f025c12408602b801eaa0240114084028011006a030010006402200a002fc02d010007903a01a00b004101a8090029ae0cf057829812c088043f403601700a2050026411408804302100916808604200d3901a80cc06402d010808203a01100840380110054001c20dc06c035c1aa0c4050025c12806002a7c032012008003c81d00d005802801240700300088030010007a083c41c20c2051026412408a04281340920300100044011e20e105002441100850086b032012008604201e40d0050027812406002f0088030011f00c8048022c10808003c81d00d005802681240700300088022000f1070835419a0a004c8182000fd07603701780bb05581f33019009003601a00b80500268124088020008802000f7c0b8059029812c08604200da000f207883a01c80cf06683081600a78003841aa0d00668280132060d706a82e014009904a022010f0007883a01a00b003e81b7c41d00cf06682c015e0709c048021c0380100027e033019009003e01a00b00490180080022008002dc010007f03e81c40d005001800bfc41de0ae037f883541980bc04f027010e07e03e0133f810e07e0027f836c1b00d706a831812c056e1050024411c0880288042f80e106e835410007d03a01b007910066024010c08402480c00400110046b02d812e08bfc06702b80f8071037d81061028813c09c021008aaa05202200d50640290132090045022010a0680280124060020008802800fe80d806a834819a09402a5b0288138092045021006c004bc03e0100079034015c06e0198802400a004f0180044018008003d241e009004001c40d00500100044011e00c804001c40d00580268124022005aa8091047822809e00f0057f83e41ee0f205d02cc1440920197e83b01a00cf06682e813c09c049023011404cf106783081440a00490244114088008520190079034014009204400c8023e41c20c806283001700a9053828813209404281a0080010,0x1d171c8d1c441bba1b3d1ab31a2919c6196d190a187f183617e0177c172616b5165115ee154714bd146713dd13ae130b127311a810e910930fd50f0a0ea60e420d910d2e0cb00c4c0be90b920b3c0af30a4f09de09af0932090308a0084a07d9075b072c06e3068a0595053f04dc047804070389030c02b3024301ac012f00be0000) else (0x9a02d007603801b80d4048014fd07483601aa0cd06483081780a9051027813809204501f00f207501afe03e01c80dc06c03541880b404a01d00a97807c02000fe07d03c81a006e035e806c033c1920c40440122a80fe07203881bc0d406402100e805c02b011002bc015c09003881b00d005002780f805e0110047b03601700b704b0248114086042015806dfe0b0055029811c08604200ba000f907b03601aa0b803e81d406bfc0f007783a81cc0be05802bc1540a603700bac014608604201fc0e206f008803ebf83c81d40e6072028813807f03e81ec0cc06402d010804401c0054001e00e106a8280132070028812402390084034015c0a0049022009002800c0040016680fc06402d81680790240090029900ae03f81c40de048bc04d01f00b404c82000fa07903400d40480199a02d013207402c80f00700350120066680b404a81f40f20350120067e016808003e81e40d005701e00e006e0350120052000fd076037017807903a80d7941aa099046022010b90099034014009a04901200840320140040016e20cc05b02d014409c049021c09203600c8052900fe06b033019009204381f80d005002480473003841b80d805802bc14c0a20500264128088043810407e037011007003169813801cafc0920480042000e106a828013209003881800a20490087f03f010207c0388106000fd07c83b01d20e106a82f015209e04e021ff81be0da06b033813c07fcc04a81b00b804d024811006a011006002000b10066024812008702801240600200088023841b80da06a82f017409e04c824811808ab8821809e04901300580220078803fc17c0a90520270124090045821810805002480c00400118003fc1c20d806a82e814009e04e0248114060f806402d010007903a01a00b005002480f0070035012002000b5f81b00d505c0280132090043814009204401a80c0040011006002b601aa0b8050026410e01800ae401a00b00500268124048014004001720108068028012408c0440120050018008002eb8354170099044021c06a015002eb02d80fe07903bd7e088024010e05002480c0041aa0b8050027c1320880438062fc0fe04001fc0fa06e02f016c07d0007f83e41e60ea07403901b00d506102e01455fc1ac0c205102781380569904b821810807f03c81dff01e00cc048021810007c03881a0092020fe07e03c81d40da05f02c814a09e04e024811407f03ec001fe0f907a83a41cc0e406a830817c0a204f027012408a03f01bf5417a0a404c822010a045afc14808803541900a404c824812008804302140d005002480c0040011be03e41b00d5061825010007d0360150079f00b404001e40e806802b80f007003701a8090029f80f004081e40e0041fe07c02d816808003c81d00d004101b80d004c016afc0c3afe093aaa08b,0x1ff81f941eaf1e251db41d5e1cba1c231b991b361ac51a2e19be18e3186517ce175d1714167c15fe159a14f61492144913b2131a1282118d1168113610ab10620fca0f740edd0e520dc80d640c980c000b350a5a09f7097a08e30873083707d1076e06fd0665060c05b6052c047b03a2034c026401d9013500ec0048003000180000)) else (if page < 31 then (0xf107083601920c6054822009179042013409202400a0030010005b404380a404b980c805a02641200870340160092034014806402390084034015c0a004d024809002800c0040017e01ac0ce06402d816808003c81400920340148023f01f00e106e83541700b4050026411008003e81e40d806801e00e006a0249a82400a004f01780440180088003f01f00f107083541900b805a028814009c04c82401160890430210100079030015007802901100280110007c03c41c20dc06a83201680a004c825c120089043021010007903401800b205401e008802200a0044001f20e807083701ae0d506603201840b8050026412e08904201800a804d024fe03841ba0d506602d012008003e81d00d0050027813409204201e00e006a0290110044014008e806a82e01600a905202801320920438063f019808604202000e8055028012407800c9b02d812e07f03c810406e026003c001f00f107083701aa0c805a028013209704a024010c08404001e40d006002c815009203c0110044014008f806c03541860b404a01e40a80358802400a004f01780440180089a83f810007f03c81b80bc04101bfe03e01c80e106a83101740b4054826412e08a04482000f206c03401600a803c8003e01e20e407083601aa0c805a028013209704a024010c08404001e40d006002c815009203c0110044014008fc07c03901b00c305a02500e80548003f41c80e106c035c1aa0cc064028012e09404201800a804d024c001e20e907083701b00c805802a814c0a0048023810c08403c81a00c0057028012402200c0047c032010007903401540a004d02480e006a008da06c03541740b805002781320960450063841aa0b8050026412c088042d7e08003e01e20e106a83201700a004c824011008703c01a00c005702080d40234806401a00b004f0248044010007bc03e01ac08604202000f207403400e3601aa0b805a0288140099044021c0f205902480d3601aa0b8050026411005900ac001f80f107083541900b80580288140099046022010e08404001f00d006002080f807803801a8090023f80d806a83201700a2050026411008704201f00d0050022010406a0240108047f01f00dc06c03541860b403a0153841860bd0430210099fc08604281f800d4c066021810807d02a812402352099044802e9011006a83301900a404c824812008804302140d00500260124060020008d241f008003c81d80d005801afe835414009d04c8218021fa0d806a830c128054ae04302100fe04101fcd41080490220090028011002d7f06102b814409e04e00bb54170099048022010e05601a80540200059402d015007401e00e006002a00a0026402781380870240013e016808003e81e40d005801c00d4048014afe0c804e021c09003a9e04e024010e0100027f03f01f00c805b02d01000790340120048014f605c02dc1640a604c821c06df80cc064021c0f806802c014009203501200673813c09c0438138009aa0d0066832814a04ce806c03541920c6044016408bf80cc04001f40f20610280134088035008e702b80fe071037c4416c07601f00e006e02600b4e024010e03500c8054021fc09004381f80a004401a80c0040019008d802bc1540a604701fc0e206f,0x24cc246923f823c92325228e21ea20f820941f391deb1ceb1bb81b2e1aa41a3318d81868180417931694152c14bc13e312af1218118e112b10290fb80f3a0e960e330ce50be60b760b2d0af10a8d0a5e096b090708b10868081f07bb076206d8065b06120588053c04f3045c03f90362031902d0026d01e301a7014300ed00630000) else (if page < 32 then (0x19802800e106e03601800b005782981440a004c8250110087040010407803801b80c004401c00c7f83b81c20df05802bc14c09c04380bbfc1dc0da05d82c015e0a604f027012402eb883001600af053023810006c02080f007003701800b804800cafe0c2060028813804001d44015e08f04381400600110060023c01800b404001c40d004d02080f006e03501480900280110047883841aa0b805482801320870388120053c20d505c02a414009904301e00900400148067e01900c004081c4091fa0d505a82a413202900cfe83541800a904c8100069b80da06c03581aa0c405482641280870148067c81b40d6069830815209904900a4033fa0f907403841b00d505c01e3f41f00d505482640f0034f406e03601aa0c302a7e83841b00d706a828010c08403f0182000ff07e83e41c20d504f027012408a03e5b02d0082039014ff83f41e80e106e027813809204501f3c01800b605a02a414c08e04001c40d004d02080e006a0290120050022008bf03f81ac0ce05b02d010007102080d3e41ec0e807083601ae0d5068831c1880b804b82500f0054f407083601aa0bd05b02d41660a904f026412808a02a00a4033f00f007083541700b4054828013208803e81e40e20350148066f00f806b030016c08003c81a0080019b803c01800b403f81f40e2066032014008404101c00dc06a0300120050019fe0f907403841b00b804f025c12408604201e006fac097043021006e017fe077030016c0af054829813c08e02080dc05d7106002d010006802080f006e03501800a404801400450026812806002d010006802080f007003701a80c005202400a0023f819c09e04e021c0e206f0025c41fc0c005b0270124087040011008203c01c00c00480140088022680b403e81e406a02900a5001800b605a02b810007d01a00c0053f00c004081f40e3c20d506082a4132029f807803601aa0b805a028013208804001f40f207102800d4053f80e106c03081700b0051028013209204501f00900180087c03c01c20d606a82e01680a004c823811008003e81e40e20350148090028010bc03e01ac09004001e40e806801c0043841b00c205c02d01600a2050026412408a02400d0030010bc03e01ac0b605a02000d004901a00a7e41b00d506483181520880240116e208402681240480140040016000e106a828013208e04401c40c00510248043401980c806102c01440a004902281100710288123f01f00f006603201680b0050024811008604282000e204902200a4033f80f0066032010007103401600a004902200c0011f00f006603201680920430214100078038812408802900cdc01e008003881a009a0490187802d010007d03c81c409a0350148050023dc0d105802a814c09e043021009e011007f582481140860424d016808103e817407803801a8090029f00d806a82e014009904402180f0018a904c8224021f00f1070836018c0a904401e0091c20d5061827413205400c5702400dc050027810406e02f0148044018008df068823c10c04f008ff03f01f20f707903b81d80e406f836819c0c205d02a814409e049021810807f,0x2381224b21ce21442078201f1fae1ee31e591dc21d791d231ccd1c361bb91b561b001ab71a3a19af197318f61804178616c815fd153214b413c1131d12d4123d118b10b2104f0f760f1f0ea10e650e1c0d510c930b940b160a5809da096a0906086e07ca06e506410583051f0495040b03cf035102d402a5023501df014800ff0000) else (0x2fc0fe07e83d01c20dc06b835419a0bc05a02800fe07c03c81d40e2066032018008404101d00dc06802200f0070015e00e106e035c1aa0c005a028010007f03881a00c004902080f807803801a00c0023f00f007083541520a004c821c0f207101b80d4052018008f803841800a904001c40c204902080e0052011ff07e83c01c20d5064030016c0b4050027813209404382000f8071034018009204101c00dc06a030008ff83f41c20d5066828013209404381f00c17107f03e01ac0c004001e40d004902080f00700370187f03e01ac0c005b02a414c09e04701e40e206f024810407c03c01b80a4048008bc8300168080034010407803801b80d406002901200500111007f03f41f00e106c03581aa0ce06002c014c0a004e021c0f2071037818009204101e00dc0520240088033fc1fa0ec070835419a0a004e026410e07c0307e03e01c20d5054828013208703c81c4052018008ca01500840410110084030015008802800c004fc06a830016c0b404c825412008703c81c40d005002080d80520110045501a80b403f01700ac04401e00e002a800fe06002d010004101e00e006e0340187f02d008203f01b80d30016c0b4058029810e08404001f40d8050022010407803801b80d0060029012005002200c00400166a0f806001f40f207403881a00820370148090011f00f006001f40f2071024810406e0350148090023e00b404001f40f2071034014006a0300148052200e1054818409204101480440191106002d010006802080e006e03501800a40480140047e03c01800b605a02a410e080038812408203801a00a4023f00e106a82a414009904381e40e20400148046f015608003fc1f00dc06c03581aa0c0054828013c09904381f00f206802f016008c04001c0063841aa0b5054828013208801a80a7c01980c806002a413208704001c40b004902000e005202400c8047701b00d506202500f207502a00d6200c0048023c10e05002000c002200c0047e03e01e20e106a82d81680a9050026410007903881a00800290120053e01e00d806a83001700b4050026411008003e81e40e20680280100053c20d506482a41320710148047841aa0b5054828013208800c4a00d003801b80c0052024004001ff01f00f006c03541700b4050026411008604001e40e206802800a4031f80f0066024010e08003881a00920300100044011f80f0066030016c0b4054829811c08704001c40d005002080a402801100466021c02200dafc092045021009a049022802b841aa0a904c81c4090029008fc03b01aa0c005e02781380810388102680b403a00fc07803801b80d404e0248003e41c20d506482e016a0a903c7e035416a0a404c81e008203d01a7403841aa0cc06002d01520a104c82000f007102080e00680300088023c01aa0b4054826412008804302000e206801a00a4040011ff05782a81520a604700ba6c0c804c825c10e07f024010407002688830010004101e00e0060020f0066030013c09004382000e206802000a4040011fd070835419a0c9054827813809904381f00f2075026012006b0007083601aa0d00638314140099044021c0c0018bc05002680f806002d010007903a01a008203c01c00dc06a0300127c03c41c20dc06c03401800a00430210100079034018006e0350187c03201800b0053023810007403601a00ae04801e00e006e0300120033f01f00f107083541900b605a02a414009904001c40d80480148090029e20b405482000fa079038815c06e03501480900296c0b40490218068029013ff83e01600a60480238108078036014009e04401e00c00480140088030010005ff07c03841be0dc06a82c014c099047021c0f0071037813ffc1c20df06e03541800b0053026411c08703881bc09e040cc014007083701b00c806002c014c0a004c8250110087040012007803801b80c0038018,0x2bda2a652959289b280426b7262d257b247c23bd226221cb212720901fab1f2e1ea31e5a1d1a1c751bd11b3a1ac91a17195918c2178e171e164615d6154b14661381131e12bb124a116510c10fcf0fa00f3a0ed70e5a0ddc0d6b0cfb0c160b580b020a840a20097c08b1080c0733065b0576049103ed0397029801da011c0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2111 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (8323+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8323 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8323 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8323 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8323 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8323 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8323 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8323 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8323 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8323 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8323 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8323 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8323 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8323 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8323 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8323 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8323 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8323 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8323 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8323 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8323 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8323 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8323 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8323 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8323 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8323 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8323 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8323 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8323 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8323 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8323 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8323 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8323 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 63, refAt (2048+i.val) < 8323 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2111) : refAt (i) < 8323 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_16 : i < 1024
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8323, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2111) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8323, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2111
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x717029c82d52030b03c701e580e141b8a0d4b00c0c192c103a064c809bc0b5405ae06a903a2840f4205a01550005806940dfe0fb301e380984018e091500c082bec03a600f100768049403920c81068e83aec155a0a69065681b240de603cb01c281ffc00de036b037181c7c0a660859008e81c540a7201370085c31b40215018180638002c02aa0261048a81ed404da01a5037f8354c0dd20aad00e5801d401da01c9003782d7c01ca01bf0170818a40a5a008305098184c0e9e02fe8082c177c05a202d5016b81ce40d52074303a2840f4205a01550005806940dfe0fb3062b8190c0b1a0c5b063f83a8c15060075004c80484025601cb037481b0419b21069032880f341fd200c30037811ec04be026301268194c020a06490398803dc0252089706c980714023a094d036e81c5c0c9a071f009a80d44030201850085404160ca203cd016981d0c0e8a02d10412821f408d2046703548163418b60c7f054180f1c10fe06f903df8024c19a20da5035880dec10b2011d032581934020a02a70713411ee0dfe102d000581d0c0d520fb302ef80b5c05aa0c5702c681d1405a20c5b063f82a0c0dd201550751801d4034a01cb0834819441fd200c3003780b84041a02d306548406414e2080101cd8194c036201b500d98192c0c0a037b03d880a140606079b03c98381a0737065101e680b4c05a2074303a280f1c09660825043e8261c08d207bf05068082c19a208930326811ec073602a701e2441a61f6a08d8862bc002c034a026100638223a0bbf103d081680554001601a507d980f1c0bbe064f062b814340a1204c9002380314111e025b0135809440d2e069901e683fcc19d30d8304624315e0e8606a902ef816940e8a074903a382e6c18fe0a83036083ecc0c9e026d081e840b402aa000b00d281bfc078e0901081d818f41fb206270386833a40f6a0563026e8315c0d2e03cd03fe812ec07f203fd07228112c08860275033c8101c0d1600f7034c82164200b0251006983cbe024a00e8862bc33a409ba056303da83ecc0bbe064f0136840ec0c4e070d01e3824041fb2063d06c381d0c0d5205a503a281d240e8e0b9b063f82a0c0d8206e9081e840b402aa000b00d281bfc0e5e025b062b81a6401a60bf300e9803b412c20e2f00e4800740dde0611026283c0218af07430354816940e8a074903a382e6c18fe0a83036080554078e04b705f6839140d060679007b83af40d16085900ea8048402660c57060743af601ee04b7072281b04078e02a7046a80b3407a20ebc8674c3ecc0bbe064f0136840ec0c4e070d01e3824041fb2063d06c381d0c0d5205a503a281d240e8e0b9b063f82a0c0dd2103d081680554001601a5037f833a40d2e03cd0797809ac04a20269056980fe407fa0699034180f640d160ff3033c80e5c0e6200f703d980a3c10b21005073343fce10021069014b841ca1e5f05df07d981bfc205a01a5000581d0c0d5205a503a281d240e8e0b9b063f82a0c0dd203c706c3809b41202063d0327840ec1fb206270386833a40d2e03cd0360840f402aa1077079781a2c1fe606990069803a417ba01d30076804940e620a71042c819e4036201b301a081a0c0c220a7303d88419e1fea0f0087f9c1a5c0c9e0627038683f640c7a07430354816940e8a074903a382e6c18fe0a8303748002c034a06ff01e3812cc181203e5083a80a5c053a0825075983fcc0f7e104d843f819e21e5f03cd03278189c0e1a07430354816940e8a074903a382e6c18fe0a83037481bfc078e02a7060680b340d32029d07f983f040cf20a710486806c40d050ce983a181aa40b4a074503a481d1c17360c7f054181b040c9e015503978096c11b20bf900e58033c0c2207b107fa83fe20bbf102d07d98413404c205df02868132419d105df88268098404da103d081680554001601a501e3824042076106701e68177c0f6a0563026e81ff40ae204bb05698391407f203fd08188112c0886027502038361c1eea106b031c819040c6e016f075283cbc10390d8783a481d0c0e8a074701728361a20d706ff0826809841f66102d00d28031c0e1a106702ef81ed409ba07fd02b8812ec0ac60e4501e380f3407fa1031013a80fe4089604430203841c400160155081e82b4c20f20c0f0136840ec1ef60901083580b340e9e029f0837c278c20dd106b838683dec018e02610005806940dfe03c7014b80a7420a2106a883cc19d417fa06728203c0f1c079a04bb01fe81ff404da074903a38390c1206029703e280b34135a049b03ab81194094209d1038d80b94080d0e4381e6812ec07fa03e503a181d141d66070f83df8260a04eb03cd013681d240e72074303a281d1c078e02a7044e80f4c07b602cd017580a5c0ef6027503df8390c0f5d05df883380f3404da103b07bd80f1c1202104d006380984207a102d00aa8002c034a06ff07d9841dc0bbe061502f1818bc0e1a070f031c805bc20f206370569812cc0c820ea5053c82b44043a021101068085c0dee0a710037803a4036601b501708036c0c06107b87fa820e220f3016f035480554001601a5037f82074020201d5009180864179a0a7105c2801bc141a07290396806bc05c2105f80ed81fd612e600588387c09b4207603c70480818540e1a0fb30816841dc079a0f7b03a481ce40e86074503a380554001601a5037f80a9c113a0c0d016680b9405de0297014e838540d82070f0487818d41f2e00f707dd41c3e0c82063700d8829c4039601d300748035c01b6060307fa8219c05fe030701a781c260fea043a82efc3ecc205a104d01308031c20ee106701e6809b4207603c70480840f402aa000b00d281bfc20f205df031183e9c1eea016f00fa8085c15a60ad1025981bd420bd06198069803a20bbf07430354816140e8a0ab5063f82a0c0d8205df030c80f341ef600c7013081ce402aa000b00d281bfc078e02a7060680b340c56029d0069807cc17f2107b037c81bd40e12070f046982194039a01d30121824f417a6006f0072803dc01f60055001e841f40c3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7238508818b208f7102d00d281cbc0dfe0155016b80b541f6602d1062d83a8c039601c900df804ac024207430354816340e8a0c7f05418158c0f6a103d000580b840e3e035103ff8152c030a06530429838bc0c960605014280c0c0f36079306728334206a306c102c68190c02aa000b00d281bfc0c9200f700948225c1b26011d02a481c8c026a) (ReplayFast.packedGroup 1 0x137816b809b40d52074303a2840b402aa000b00d281bfc1f6603c7009b8163418b60651063f83a8c1f6a0a83003a81ba408f6006f0061802f40c2e))))
def a0 : List (Nat × Nat) := [(130,0x3e01e00e106a82a413208703c81c4052011), (133,0x18c06602b013808e042011002800c004), (155,0x7e03e01e20e106a82a414209e04c824010e07903880a4030011), (192,0x5201ac0ce06403000f20680280124080008), (194,0xa403fc1e20e106a83341900c004c81e40d00600280124080008), (314,0x2000fd07603841be0d706a83301600a9050026412008703e00a403000c), (424,0xa605201e20e106603201800a905082640e206f0360198092040014804400c005), (461,0xbc03fc1f00ec07083541800a104c821c10007c03c81a0080038), (515,0x3fc1fa0f107703a01c20d5054828013208703e0180052018), (751,0x1f00e106a82a414009904381c4052011), (780,0x14006002000fe04101e00e006e030), (900,0x3f81e00ef073033815606e), (903,0x1fe0fd078835417609e04e024811407c), (913,0x1b00d506002d4132088043810006c018), (1018,0x2980e406a0330190084036017009c044006), (1579,0x1e00c004801e40e204902080a4040011), (1652,0x8003fc1e00e106e03601980c805002400c0050), (1731,0x6c02a414e0a004c821c052018), (1825,0x3fc1fa0f107083601aa0a004e021c0f8060), (1886,0x1fe0f1070835c1aa0a004c822010e06c030013409203500c0044010005), (1943,0xa4830010004101f00f0070030), (2041,0x1fe0fd070835419a0a004c821c0f8060), (2050,0x14906001fc0e204101e00e006e030), (2086,0x10007e83e81f00e105e01f00f004c), (2095,0xa603c81d40d4066032010806c035017009c044006), (2099,0x2200b005782a814c08703f81c40de0500180044018008), (2100,0x17007c03c018007d03881a00a0030), (2103,0x7f03e01dc0d606002d81520a604f02380f2071037812408203c01b80a4048008), (2108,0x1f00d6067033019008003c81a00a004c02480e006e008), (2109,0x8803b817c0af053021c0a00300170044018008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73903a181d140e8e103d081680554001601a5037f83ecc078e01050321816340ca2072f001a812fc04920259032980884099204fd0324840c40d960933063f8246418b6097f036980a7c07ca0ff706dd80b3c07fa0e6d07bd8185c053a03a7069080a0c018204890316829ec08ee0473077f8022c09e6064d005b81c2e004a00ae8365c002c0dd200f7036580484129a0033044041b2e155a0c19001883aaa09fb058d035481d0c0e8a015501e380f2c125e084f04268362c03aa012103258316c038a0c7f00db82a0c0c0a06c103d880b6c1fea10028110c3ecc0b1a0327013681d240e7206a903a181d140e8e000b01e3830e4148602c5058f822741b0e090307bd8185c0c5a029d03a780a7c0c9a0eb3005c8316c18fe0a83036083b8c01ee0649069b821340c96034103028060e0f620c02801ac3ecc020a0651039780394207a102d00aa8002c034a06ff01e382364039601d501188200c0a1205050264824ec079604fd04978194c030606e90556800d413c101838328816340bce064303a481ce40d52074303a281d1c12660c6f063f8246412fe0ff7036581b3c0442070b00c18088a13c306ff08168002c034a0155046c8073400de02e102648141403aa01cf00e581cbc01ca026d081e83ecc0d820aad08218306400620bcd008c813dc09ea0867053180adc0c2e0b670562424ee099206ff00d2805540ca208d900e581634064e026d039c81d0c0e8a000b0324840c4206a0c19001a83834208e093307bd831fc1b76029f062d424be096a03cb0426822a41257064b0479c15740c99080381218073c039a072f02c68179c0c860327013681d240d52074303a281d1c0dfe0c39052180b14163e0d8707bd8185c0c5a029d03a780a7c0e2600b9077f8025c01260c5b003781cd4013a00a500f4831fc00aa004d054181814159607b10377826c412ea065303f5c087c0bbf01a9011e4041601ca0327013681ce4207a102d00aa8002c034a06ff01e38041404b6026b0128809a41aa6069b037481b040a9a04c9002382ab4024205df033d803dc192e0f4104a64177e0796084d045481a140d1a055d8080805c40235054d86a981b040dd20327013681d240e72074303a281d1c001603c7061c8290c058a0b1f044e8361c1206063f07ec80a740e9e029f034683acc1dc600f7033d821341a6e068501a08184c0f62032e81a0c1b040dd2004d055083d72065f0c0303094041601ca032703a48297c04da073903a181d140e8e102d00aa8002c034a06ff07d980f1c057a0c39052180b14163e0d870481804141ef60fd9014e81d3c053e072f03888236417f2104f0819834dc039a01cf07e08223c00de009702f1838540086003d038082b2c1d92093b0377801dc123a0603049581ec4060e032f049740af6099201b5802382422020b0d53036081ba401ca0327013681d240e72074303a281d1c207a102d00aa8002c034a06ff07d980f1c18720a43016282c7c113a0d870481818a40c7e0fd9014e81d3c0d1a070d07ea841dc20660d37077183f04079603410538804140d3601b100d9806d40579010586a981b04096a084d01fe81a141c3a0ce300dc80412026f00e5013681d0c0e8a102d00aa8002c034a06ff07d9815b409be013702bb812e417ea0b5d023380b5c05a202d3062b82d64104a0c5b07f48194c1d4606e700618093400ea1019029ac01bc188a02e106174119e0972057705ae80f340aca05130193809b40e92074303a281d1c078e0b1f044e8240c07fa0ad3014f820940aba0bfa809bc039409be056d081680554034a06ff07d9804dc05ae02d1062b8316c0ca20ea301cdc09541a4d013780728144c0ada03270136840b402aa01a5037f83ecc078e0c39016280a74026e0651030b80b7e04aa1054809bc03940a260327013682c7c0e9e03c7016280a7418720f7b04818361c0e86074903a381d14148604df02b2815b40e72103d081680554001601a5037f83ecc04c200c7062b8418c2066104f01e5815340e1a0fc10479829c41e7a0569029a804dc0d3601b100d980af60d0a0613053981ec40605013781308055414e204b5042680ff419b60e1d0082c1ec41ff900e5813681d240d52074303a281d1c205a015500d281bfc1f6603c702ef80b5c05aa00e503278169417360c7f075182a0c039600ed00828096c0e2208d90575836c40a1a0a4e8082c1d0c0d5200e502d281d140e92074705cd831fc150606e90816805540dfe05df016b80b541d460121004c803b400ea0fb3032780b4c05a2026d081e8002c034a069701e683f84017e070d05758206c00de026b012881a64104a087d0233811a401260095014e81ac4013a0859031e81a2c0646002104fb40396020a00e50286804da01cb010502b18154c0f6a05df016980b4405aa02d7013681d240e7206a903a181d14207a102d00aa8002c034a06ff07d980f1c0ffa0571025d82b1c1ef600e502c68316c1fd20c7f07518030c150600750090801bc05c202df0126840ac0ca607a303df8061419a20da504ea8192408960465007b80bec11de0859015e827840c9902df837f840b400160fb3007283fa40186010502b8812ec0ffa0ac707bd8069402aa05df016b80b5405a20c5b0751801d400de012b009080834039607430354816340e8a0c7f0541840f4073602df032481cc4181e071f01a840396020a0571025d81ff4158e0f7b03da8177c05a602d1016a80b5c0e8a102d00aa8002c034a06ff07d980984018e0877048a811ec05be0ebb00e5801d401da01c9003782d7c01ca01bf0170818ac0a5a00830505806c405fe0285031040b7e0976057103fe80f340ac607b5016980b4405aa026d03a481d0c0e8a074701e380e140a96040102ad8336409360b53040181f4c10760465053f826bc08aa0d3d016f82dbc0fd60ccb051c80fa219b3074303a2831b60f520b5583df821fe19f20cd0823dc12ec0ae203cd03a481d0c0e8a074702b9820941306087d03df811a408ca045904498082c137a056b0258404de020a05df016880b54026d) (ReplayFast.packedGroup 2 0x4110026827240c26092f83ca826c2110300bf005d80412109b0d530374818a40e1a081b03698025c0126009d0231820fe146e063e8369c354c0d620ea7027ec21640d190283839c81d0c0e8a074700aa8002c034a06ff0447802fc01760105039782364107e01cb036083a8c1c2a0c3f055a404160c520a11031f400d6026e00e50193809b40e92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x103d081680554001601a5037f83ecc078e0283012d809ac04a20d53034d81ba4155a007500768026402420881003780b84109a046105088284c12f20489031f81d3c05e6) (ReplayFast.packedGroup 0 0x141c04dc01ca0327013681d240e8e))))
def a1 : List (Nat × Nat) := [(26,0x3f01e00e106a82a414009904381c4052011), (114,0xf8070835415209904381c4052011), (130,0x1f80d806a826411008703e00d8068018), (155,0xe106a82a413208703c81c4052011), (193,0x3fc1760af054829811c02e), (218,0x1e00c004802000e204902080a4032011), (272,0x4001fe0f907083541900a9050026410e068030014009204001800a4030011), (321,0x3f01e00e106a82a4138099048021c0e20410148080030011), (350,0x3c01800a904c82000e204902080a4032011), (367,0x3c016807d03c81c40d005001a80c0052014), (407,0x7f83f01760b005302380f802e), (416,0x4801a00a004f01c00dc06002f0148044010005), (461,0x8883c00fa07903881a00a0030), (563,0x1fa0f907083541520a004c821c0f2029), (573,0x17807f83f41f00f1070835415209e04e021c10007903881a0070029), (638,0x2900fc06b03200f80680280124088008), (666,0x4a02000fd07c83a01aa0cd05802a413208804381f00d003801800a4048008), (678,0x10007f83f01f20e106a83201520a004c821c0f8068030014009204101800a4030011), (686,0x14806401a00ae0500278124032008), (751,0x17e07f02000fe07a03b01c40d603e), (869,0x19009904802100d0050026812406002900c8044018005), (873,0x5201f80d506402e013208804381f00d005002480d402a008), (901,0x13605b01d80ae03e01c00dc064019), (1013,0x17e07f02000fe07d03b01c40d603e), (1025,0x2e20f906c03541800a9050026410e08003e81c40d00400148060022008), (1055,0x2000ff07e03e41e80d805c01f00f0036), (1062,0xa4050026810007f83f01f20d806a83201800b805a026411008703e01e00d00500248104070030014809c040008), (1087,0x10007603841a00cd05d028413209204602280c004c), (1088,0x3f01b00d504c822010e07c02080e4052018), (1145,0x5201ac0c806001a00a004f0248100032008), (1173,0x5201ac0ce06403000d00500248100032008), (1175,0x3fc1d60b0057829811c02e), (1450,0x2000fd07603841a00cd05e828413209204602280c004c), (1590,0x10007e83b01c20d006682f414209904902280c004c), (1644,0x8003f41d80e1068033417a0a104c821c0c004c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bd019380f1c0ada041502418117c08ae0563072282444090a097902868322c0ae2072f001a840b402aa01a507d980fbc0b06077903ad81ddc0ee2073b03ae816540b0e05af005f815341c4603f901fe82b4c0886044707c0415360e5e06ff0118808b403920bf302968368207df050d001a80f1c06f206e7009b8198c0bfe00aa81bcc17840c3600aa809bc1c440ae2050d0397800d4205a01550005806940dfe0fb301e3804dc01560657030d81b0c017e03ef02c8817ac0e220571026e81cbc02aa000b00d281bfc0036001d0021800f4098a037900e68074c0462095d003782fcc151e0549811281bbc0e060455803b810d60e4e0c7481bcc1f2c0f92072f00d281bfc0392085300df8196406fe0378809bc1c440ae204dd039781bfc0bc205f1005f81b0c026e001d01f7c072c01da022700e482fcc044302370112404de0f120787039f81c440f6a072f037f813141dd201c900e68074c12ba006f05f9801dc0a5a00e58183833f201570c8b042882efc0e950035881e840b402aa000b00d281bfc1f6603c703a381d140e8606a903a480394064e0137001a81ed4082a04bd04bc8120c090a091107f183dec08ae045f005580d440ae60473023a82724137a07f904428115420620221016b80b4405a603ef068e820c401da00990090814b4086a0651040d818a2086b025b02c68185c18b6062d032681c4c18fe0b63042c81ac41505022187d980f1c01ca0327009b800d4082a0fe3005580d44097a05630286840f4205a015500d281bfc0442025b02a640d4604860ec303284090e04b602490329402ae01ca0035025e80c9c078e0137020a8120c08be045704bc83dec1fc604dd02b1814340f6a026d03a481aa40e860745081e840b402aa000b00d281bfc1f6601af03978090c05ae02d1016980db4086a058d030b8316c0e260c7f075182a0c03960121009581b04039209670055806c40dde0e2f00d68192c0c0a0351071e814de050a0f00821ac1cbc082a07b500d281bfc0e220aeb00718039c156a0fd9029683a8c05ba0b95057b8072c0f2e0b7d050581076104201c881b6c1d1402aa01d30076807241d7601bf01b4c1ffc11090243837f840b4034a0155081e80394006a050d02b1804dc097a0327020a825e4078e0fe300d781cbc0906045f07bd82444090a07b5013681d240e86074503a38002c1f660a43016282c7c113a090306c383d9c1c8a029d01d381d3c053e07a703cb840c407f203fd05698110c0636036900e48073c0486080307e981c441fb2009281b4c1ce41f7a036501b3c3c041e110365834783ddc0cf9031b84e48128407aa071d020e8152406c901af87bd8002c1f66065106a9818a40d8201af016b80c361a3a01b9807682baa035f0fb3032881c34078e026d0440812f4082a07b5019381d240e72074303a281d1c1486054d07b3818fc0d3607a5006983cfa006b01370072840f4205a015500d281bfc1f660035025c806bc050601ab00dc81cbc09c2056701248194c044202d7016880b4c18b60ea300e5802ac0389028381e380c9c1fc60411020580ba40972045d01e6809b40e92074303a281d1c0a12051705ae82aac132a07c503df82d6419a2029f01fe82b4c0f0603db066e8219a037301af001a804dc01ca102d00aa8002c034a06ff07d980f1c035604e1046c8072c100602d701688316c1d4501af807280f1c064e0137001a83f8c0822040b025c82c5408ba03cd03a481d1c207a102d00aa81bfc035e025b0128809a416ba0aab00d582744100e07ab03d481f0c0992004705be838a40c560f0303f382cc415a604f5007b81fdc06da039680d7c0394078e0327009b800d41fc604110205840f4205a01550005806940dfe0fb3015e806ac09c208d900e58074c035e02d7075182bac17860ab480d7c15640ace04e10388812e408ba03cd0193809b40e92074303a281d1c1f6603c705648290c058a0b1f048182cc407fa0ad307bd83f64053a029f01cb8265c1002049d03df81dec1d6607cf07dd814dc076101ab81e380c9c1fc604110205812e408ba03cd013681d240e86074503a382d741556099503e281efc16b200f9866883a82006b0137007281d240e7206a903a181d140e8e103d081680554034a06ff07d980f1c006a02d7016a80b4405a6028302c68194418b6072f063f83a8c150601cb037481b0411b20a7500e2812fc04920653005581b2c0a16064901e5836340c9601af00d5806dc0c0a07b1016d83ff419ee01b9018d803e2037303cb028280c9c078e04610277825e414c6048905ea8104406d20367023a813b410920b1904e4403e60e8606a902c682a0c0d82009902f38190c0e720617001081c4c1cba009700498259c01f6073505bc402ae1f6606530090802cc0e8606a902c681d1418b60c7f0541804dc01ca03270136840f4205a0155000580694078e01b9002f80c6c0536046105088284c186a0489031680aa40c9a0477005c8215410b20bd50055803e401fa030d069440c6e1f660653019381d240e72074303a281d1c078e0617005c818b41a0202a5057b811d40636031d0205810440912032b040280c4c16120893028e812c2037306c103748048400ea072f009b80394064e026d081e840b402aa000b00d281bfc1f6603c7003780b840e3e01b9032580f7c086a07b7014d8284c186a074f03ab8193414ee0859049dc03dc0c9107b7838f80b8404da061703898259c00f60725030281ec40f6d01b9839780c9c04da074903a380f1c037201ab00db818140f6207b702308284c12f2048903a7810441362079504e441ede0c0a009902c68179c0c860739030b81c4c12ce06ef04d880c140e9e03330164818b4053a009704a68024c1dfe0735007d825d205070035016980b4405aa02d7009b80394064e026d03a1840f4205a01550005806940dfe0fb301e380a0c057e0505006280af40a32025b01288354c0d3606e90556801d401da00990090801bc109a078d0230813bc09120bd505eb811d409da07b7062340a0e006a02d3016a80b5c0505) (ReplayFast.packedGroup 2 0xfb301bc81b9c061200ab02f5816440cae0f870318819640d860d9f07b48010c007a08f501fe80a74112600930522841440daa022b04b1805ec1eba022502b9c1bbc0869030987ec82fb40e2201550005806940e7e078703c481aac0afe05f102f2817cc0d860f6901fc80ff4088603e50253836741f260309045281536019e004d06bb40fbe0e22))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x58303bb81dac0b2a0e1f019482904058e02ed065f40c261fb2056301e382fb40e22102d00d281cbc02aa103d0722823840a1a0c8b02b8813740aa607b5001a8002c0dfe) (ReplayFast.packedGroup 0 0x2c787d981c4407de0473023a811c40612))))
def a2 : List (Nat × Nat) := [(26,0x70835415209904381c4052011), (85,0x3601aa0c205c02a41440a004c822810c018), (114,0x5f02c01540a6047021810802e), (124,0x7083681aa0ba05c027c132092045022010e018), (155,0x3c41c20d506602e01680a9050026411408003f81f40e807102080a4048011), (213,0x1fa0f9070835415209904381f00f0018), (215,0x7e03e41e20e106a83201680a904c821c10007c03401800a004901800a4030011), (220,0x88830010004101a80c0052020), (272,0x2f80fc04001fc0fa07403781b007e03c), (289,0xfe06002040fa071), (321,0x7e83e41c20d506402a413208703c0124052019), (355,0x4001f80f907b83c81e20e106c03541700b405802a414009904001f40e807102080a4030011), (390,0x1c20c0050826410005002080d40600290100044018008), (397,0x1fe0f907b83c41dc0ec07203841be0ce06603081540a905102280e2029), (424,0xfe07e0300102071), (434,0x1fc0d6066032010807e034014009202400a0030010005), (435,0x6702c01540a604701fc0e206f), (436,0x4001e20ee074038419a0b0), (438,0x14108003c41d00e1058024010e08003881b00d00490180080022008), (444,0x3601aa0b805a02a41400990450218068018), (526,0x17005f02c015e0aa05302000fe07103601a00a0030), (538,0x15407b02d00e805c02b011007803800a), (554,0x2a80f605a01f80e8056027011007803800a), (667,0xcf05802bc1540a604381fc0e206f), (676,0x5f01f808003e81d00d805a01f80f0056027011007803800a), (678,0x1800ae04802000a004101c00dc05e0290088038018008), (697,0x7b02d00e805c02b011007803800a), (1181,0x1980c00248114080005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x299058283cc209ff0e55021581e341e720bd6826ac0c9c04de0299058284084184a06348215c395414060bd48195c00fc05ae0327001a840b402aa000b00d281bfc1f6607b5020a815b4097a097901248395415d601d3007680724190202c780df80da41985024982b680c9c097a03c7020a8121412f2050d03da800fc05ae102d0005806940dfe0fb3013781e3c05320b05017d80b2400b6031907ec8408c01c606e70593400fe064e0035081e840b402aa0fb301e3800fc097e0249016381354065605d302c7817a40ca20cb90428802ac079a02990582814240992037586c180fe206570249001f812fc064e03c701308094404d2032b02d5809640b5d032b8193800fc097e024901308094404d2032b081680554207a0035016381354001601a5037f83ecc078e00ab028281324008e00c50215813fc0e7a026f03c780a64160a0f4b067480f3c079a03d106aa819ec0e620b8107208072c00ea0a1500e281e7c0a1605dd01ef80dd412f205eb03148186e00b605ff8373801ba0bbb0e6d0342838740f02089305e58367415e904ff865b81d2c079a0481822e82f62085704bf01e38177406a20cd3042880f341662029905828360a065703c702fe817fc04b30b5d060f82c520493003f025f80c9c006a103d081680554001601a5037f83ecc078e072f012d8095404920243012c8174c0b1e05e902c68191419720851005580a64160a0f4b0286813240c92002d067480f3c0856064b073681e0407b20893062d821840c9a02b10195831fc090a048900b882a8c0816041107498399a085703cf001683ecc1972064502f48163c0ba6032701e380f7c06ea0483057b812140bd6045f03168272410c20471023980b8c1ad60bbb021581df409d6030183ca80c0206eb04ff001680c9c08160411024081224139208610239810ac0efa077f025781fdc06ea0353827b80d4a0903041102058115c09020a810215812c4095a077f0584417ae0532078f042880c9c14ca048301d182a72007f0327001a840f4205a015507d980f1c007e02c7026a817ac0ba6058f02f48194419720851005580f340972029905828142409920d8482f5c40b402aa103d001f800d4058e04d5019383ecc078e02bd02f5802ac0b5603cd022e812e416ba061b05e18161a0c3704b9039d80554001601a50373802fc0e1a107701fe82b4c19da05f502d7812340942048f05408122a0beb06ff00d8829c4039a01d30037803a400b6031682f5c00d40e7e078b02fa800fc0bfa04b905ae82fd408ba03cd01938207c1f66102d001a80b1c057a015500d281bfc078e1077059880ff415a605f307c1817ac07ca04a104138122c05f2090282f5c1e240f0e073f066980c2406ce05578643803a209ab032701e381f7c0fc6066101e68117409720b5d07ef8155c09aa055102aa82cc407fa0ad3058a81f4c072e04a10622816460f7e04928163c0c9c078e050d020a815b41fc601d982fe819840b5600aa801fc0c9c006a103d081680554001601a5037f83ecc078e072f016382364039601d902e98163c0c8605e702f4816340c8a0cb90055821440f1e02990582813240a2e06490361832a4003a0c19001f83e6c179a0a15035a81d9c12620c7f062d83fdc126e077503678370203b302c70193800d4205a01a5037f83ecc078e02bd0645807640b06077701d98161c17aa029b061c80b2c05ce02f90188812d40b5e051f0063802ec187a058a828fc1c4402aa08d900e982fe4062f00d700f440c4608c2097902458147c10120317018840ece0e760711037f8069402aa08d900e9807340e5e000b0373802fc00de0bf9002d807a400ee004f05658335a03d3075d039d81d6c19fa07b106b180c1c172e058a80ecc1c441f66102d016380af40dfe01a500aa82364046201d7039780c9c006a03c700ec812d40c3600ab03e381d040f9a01e9014d811841d1a03b301e583cd203d301d9025a80f1c006a032707d9840b4058e02bd030d802ac0cc60e8503f181f5c0e82059102f581ab40fbe07db025c81c440dfe01a500aa82364046201d700ea8074c039e01cd0397840f4001603790373802fc15d6006f05fc8010c007a005b006d8034c196a0a3f068b8216418460f87074680a740126046300f483f7c079603d106618088c0d860c4f007b83b9c00af005706c84186e064e01a5037f81cfc0f16030905fc817d6017e05f48184c17fc0f16078903c381cfc0bc200db00698035c1c7e0cb5067e80a840f620307013e8229203b3071107d9840b4058e02bd037f8069402aa08d9011881cbc064e003501e380c24015601d9014d830e41d1a02f902aa825e203b303c7001a80c9c1f66102d016380af4061200ab03a08322c0dfe01a500aa8236403b201cd000580de40dce00bf0037841dc17f2005b030d80f2c1c76084f0569833b41f060631045480f9407aa0d170695833f40f620335018381e640f360793075c418c60e820ced03ef81f6c19a600db006b806c419fa043b017fc1ec405fd061b837f840b4001600bf00d28055411b201cd0373801bc00b60fb305fc81d040fbe07db0388808c403ae01d300e781cbc064e003501e383cd419860e8d036180a7412ba0f95004983f040dde0077048883bb4196a0cfd0179811d4172e03050669820841dd50309801a81cfc0f16030902fac2f541ca90309838881bfc205a01a500aa80b1c11b201d900e9807340e5e0035081e8002c1f6603c70373802fc15d6006f083b82fe40086003d02fa80c24079a0b3102708360a0beb078903c381cfc078e03cb071d8213c15a6038702f981784115203e502fa836741a56101f067e417860be607e103ee81e240f0e073f02ff8036c01ae01b1067e810ec07df07b1018240c260afe07e103ee81aac0f120787039f808c403ae05f103618313c12ba0703003b833f418ea07b1039281c9c044603d101fc82b4c072e028f059640b1e064e003507d980f1c0a1a02c702c7817a40c8a00aa8163c12f4064e03c702b6810540906045704888121412f20571028681ed4058d) (ReplayFast.packedGroup 3 0x4d5816a8069405ae000b01248223c017600bf062b824241952032b001a80f1c04de029905828135409720e968124c13fc06560327001a80f1c082a056d025e83f8c12f20cb7031481c34049104ff801f80b5405ae0327001a840b4001601a5037f83ecc078e05d302c7817a40c8a0cb9042881e3c05320b050324835641952007503da81434082a056d025e80bec0592048504bc8016c06320617031681b9c017300b9003740cae0e5e003f016980b5405ae0035081e840b402aa000b00d281bfc1f660711019582364111e0ca907078072c03a600bf005d834b40bba0e55065a813fc0f1a029b023082d0c19360ba102be83ad40b5d05dd839e809bc0f1e))
def a3 : List (Nat × Nat) := [(31,0xf907083541520a004c81c4052011), (43,0x3f81f40f606702100a404e02200f0070014004), (92,0x12803400dc06a0300148098048008), (236,0x1f80d806a82e01520a004c82180f8018), (244,0xa002a414c08b043020008203f01e00e006002e), (292,0x1f20f1070835415209904001c4052011), (300,0x10007f83f41f20e106c03541700a004c81f00f0060), (355,0x2000f1074038416008604201c40de04c), (383,0x3b817c0af054829811c02e), (384,0x3b81d60be05802bc11c02e), (388,0x1fc0f005c02a414609904301c408203f), (392,0x4001f20e807083601aa0ba05c02d41660a9051025c124029), (395,0xa002a414c08b04302000fe04101f80f0070030), (405,0x3e41c20d5054826410007d0388104052011), (425,0x1cc0d6064031c1840a904c8218052019), (442,0x4001e00e106e03601980c805002400c0050), (473,0x1e00c0054824811608604001f40e204902080d4052011), (503,0x3b817c0af05502a414c02e), (533,0x7c83541840990450218108034), (576,0x3f41f20dc06c0354126054), (618,0x1f20e106a83001520a104c82141000710248104052011), (639,0x1f20e106a82a41320800388100052011), (655,0x7803001520a6045821810007f03e81c40d004902080e0060011), (683,0x78030010007103701a00a004101f00f0070030), (712,0x7f03f41f60f2075036817a07a), (750,0xa404401aa0c8054826412008604281a00a004c02480c0040011), (752,0xfe07803381520a304301c408203f), (762,0xf006002a411608604001fc0e2068028013c08203c01c00a4048008), (767,0x9401a007003501800a404c008), (781,0x128054829c0d003801a80c0052008), (792,0x3f81e00ce06182a414c08e04301c408203f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7001f80bd40a1a00e7014c80b3409ce0b05039f83ecc205a00350013813740ae203230192801c41316006502b181c440e5e103d00aa8002c034a06ff03738077c026e03f10711808c4045202330116808ac0392006f01058283417e6009500df815ac014a063902968190407eb03d90256401fe044e0969000e81bbc0d7e0725003f81c0c0d660c6681f8c002c15a60dc90343819041e6e03eb802980cd6001e01030198c254c00dd013780ef81b9c09ba0711039780554001601a5037f835240c6a05890361804dc079e0e23067f808a4044e0c7f0037809261906001c809bc18d40d8604e7026e8158c0aa6072f00aa8002c034a06ff01fe82b4c0f02063701588214c1ca2010780e58075403ae053305f34039e1f66102d001a8009c09ba0571001f80c8c064a0071017a81434078e098b00328158c0aa6071100aa8002c034a06ff06cc832d41caa06e700ef8352420b20b630669825ec053a04b705f680b341ebe0e4506768139c0e960cc306e4815fc1ed10065838881cbc02aa000b00d281bfc0bf205a502fd8197c19aa063d031382e6c05320b050373831fc0cf2093103618367c00a60043001e801bc039a00750078804b4045208af00e482d2c17e60c4f002fc1bbc0e4a1060801fc1374004e0035081e840b402aa000b00d281bfc1f66005f066a800fc018e04b702228110419a60065016b80fc407ea0afb00e9803b4024a085306408347414d20ced066181b24098a0845053b814cc0a72011c8032c017c006a003f025b8334c08820399001383354018e057102868154c0e22072f081680554078e0c8b0032817b4192a0331016280b2c11ea033501f58366a00cb050d01e38322c00be003f01cc8009c006a0cd502b88158c0aa600ab03ec81f9400ca02cb00838149403be00e7023680f2c1c2e03ff02a780edc0f9e039e8083c017c006a003f025b8334c004e0cd501e38143400ca02cb074c802ac14060c8b01cc8031c0ae205630397840b402aa01a501bc8229c141207bd03e080cd404160ced010d808cc166e0c9101ff4039e00be0035001f812dc19a60027066a81b9c0a4a01df009b40196078e00350286802ac0f0a005f001f811240f6a0787017d81f74191604b7066980e64004e0cd500638158c205a01a5037f83ecc053a029b012480acc06f203cb07dc8404401e605e5068d8205417e5005f826e81434006a103d081680554001601a5037f83ecc078e073f03a0809bc053200ab05f48017c018e0afb007680494190205dc802fc0f1c04de050d014c80b2409ce0be9001a81cfc0e8200ab058281e3c0e7a071103978009c207a102d00aa8002c034a06ff07d98169417360679063f81b0c19020daf04988072c01da0121031e8072401c600e704fb806fc00be006503458259c020e0859003f8255c142a0611026282e62007f04dd02b1814340f6a072f0013800d4205a01550005806940dfe0fb301e383354018e003f016b82bec03a600f100768072419020d1d0534806fc198606c9037981314070a07ff01b4801bc19f202e9017c8021c13e20cfd06c7839ba007f0027001a83354018e057102b1814340aa607110397840b4034a06ff07d980f1c1c8a0cc3001f81f5c192a033107aa823d41ace0e23065a808cc19de0f448198c0f1c053a029b01bc83cec0dce03d10522400fe006a056307228330c0a1a03c706458009c19aa00c70388840f4205a01550005806940e960a03035581f640afe08ef001f809240596033101bc8229c141207bd03e0834e40be60335066983acc054202a3065a810be17fa0d16819ac3354034a0853074c8208a0663003502b183914198606c3001383354018e0d9902b8813740aa607110397840f4205a01550005806940dfe0fb301e381b9c0a4a01df07ab83ac413fe020307ac8393c0086003d010d808cc0daa0c548124c1434078e0c8b001a81d2c0f0e0027066a8031c205a000b00d283ecc053a029b01bc81b9c1e3a01df07dc805bc026e10590689400fe0f0e078502b88158c0a1a07b503978009c006a102d00d280f1c177a02fb01bc8112c0dce0f7301fc4009e006a103d081680554001601a5037f83ecc078e0327001f80b5405a202d30124812fc004e033502e98163c0bd20645065c8214405320b05032481cc41ab201cb009080714037a0653021780cc404aa0fdb0328410be0b1e05d3062d831fc0b1a0cb9035382a0c08e6048d0326834cc059103318329819140bd2058f02e9812140912040b02088115c1d260b0903f3810bc0962089301ef80cb40662064b077981812091b05d3023a821841a9e062c819ac0924097e032701e38098404b60251019a8160c0b2a05ab02d782d741fc60b15024782bb2066b024901288096c04c20035001f80b44004e04bf016980b5c064e102d00aa8002c034a06ff07d980f1c0656073f039e81d0404de02990582810dc06a2067b039881b0c190201cb00e280cd40592048d031481184170e0bd5024481ef409da08090704412360a1600c50076801d40dce070d040d8259c00de04f3004181bbc00b603ef030940cd6006a0249012d800fc05a202d3025f8098404a2032b039f81cf40e82043706aa83ecc06a20299013782c14004e0327081680f1c066a06290528811840c7e0489001482182086f032701e382d741fc60b150403820ec150103358386802fc0dce0251012d812fc05a602d1016b80554001601a5037f80d441aaa067b039881b0c1902096700e5801d401da01c500378206c00fe005b035b8184c10c207b1019a810dc08e30a95040940cae064e03c7065b8334c16ba0fe3058a8123408e2082704128123c082205d503f34009e097e032707d980f1c0a1a041502b683f8c090a03510529829ac004e025b02e98163c0bd20645065c82144053202c9027382182004f032702ed835540bfa066102d5832dc0c7e068d042880a64004e0861016440926007e02d5016b800d4205a000b00d283ecc09fe032b01248223c017e04d5032cc32dc0bd70bc3072a4135609fe102d07d981354007d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a503978055411c204dd03888002c0dfe0d4902f1818d40d8603d70711808c40452022d00e4801bc00fe0bf281ebc18d40d8604e7026e8158c0aa6072f00aa8002c034a06ff01ff81e04056203b701eb80ebc0c6e053304298072c03aa01d705f34112602aa000b037f82ad40c3e058508048185418fe06c304988372c0c560bed06bf81882026f) (ReplayFast.packedGroup 1 0x3fc2c14059a04e7022481b9c03be0137025b80e6400fe067d032083cdc0b5a06c306cf8416400a60043001e83ee4012a006f06308022c025a02290627831da00ff))))
def a4 : List (Nat × Nat) := [(19,0x7c83841aa0a904c81c4052011), (31,0xf107083541700a904c822810007d0388104052011), (47,0x6f02d00fc05c02b011007803800a), (50,0x1f80f806a830016c0b40548264124090045022010c08003e81e00e204902080e0052011), (63,0x3f01f00f107083601aa0c806002d81680a90500264128092048022811008604282000fa07903881b00d006002a014009204101e00e006002900c0044010004), (115,0x1e20e106a82a4140099045021010007d0388104052011), (131,0x5c41e20cc064031415209003881b00d005002781340920300148044018008), (292,0x2aa044012008a04301400600270088030014008), (405,0x2000f9070835415209e04e026411408604201f80f8078), (408,0x4301a008c03801800a404c02400b0038010007), (410,0x86034013c09203801800a404c02400b0044010007), (501,0x86034013c09203801b80c005202400b0044010007), (504,0x10007083701b00b6050026412e09204302140fc0680300124070030014809002c011), (506,0x8003fc1ec0ee070835c17c07e), (535,0x1f00d6064021810808003c81a00a004f02480e006e008), (539,0x4001fa0f907083541840a9051027813809904902280f8078), (568,0x10007f83d81dc0be05802bc14c09e04e02480fc02e), (582,0xff07c83dc18009e04c825c10c040), (757,0x3f41aa0a904c8218108034), (812,0x35415209904302100f8034)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x813057c82bfc0812040f04ca4057e05ae000b07d981a5c0cf20fe10083c06e419010087806c80b4c05a202d7026e8158c0f6a003f0013800d4205a01550005806940dfe0fb3065b833540ffa04bb006382b1c122a0e55037382bac03a600f100768072400de0c81068e82ab414d20cad00df8016c0d660cc3036481314010e093501c2833e419fa0e6f0741820ca01b305630286800fc006a102d0005806940dfe03c7006c81cfc0e7a0741013780a64160a00ab081d80b341332007102738041c0cf605990628818d40c3e03cd025d831fc0dce0ad3049880fac0ce5010780af80f1c01b2026f028680a64059a04e7001a81cfc0e8200ab00388266420760b05001f8009c207a102d00aa806940dfe0fb3039881b0c11c20107025b812ec0c52063f034d81b9c0765010788168069401b20299013782c1402aa103d0398823840d86015f01e381434059a04e7001a81cfc0e8200ab0038826642076073d026e8158c0aa6003f00138002c0dfe0fb3022081b9c0866063f01e680ff415a603f103c0818dc056201b107288041c0391044180aa806940dfe03c7031482ad40b0a100901e6831fc15a60dc90498818840c5601b1075b80722086706c3039e80554001601a5037f80f1c0dce03b301f880f341aaa069b002982fb400de068501ebc01d41c2103b3838681cc41a9201f300698078c03b600e900e9803d412c201c90603802bc0dde06bf037281c1c03660ef480afc0f1c01b2026f028680a64059a04e7001a81cfc0e8200ab0172801c41332103b058281cf409ba0563001f8009c205a01550005806940dfe0fb3003281a5c0cf20627031e8073400ea00f101e6812ec0e6206c3038680724003a00e906e4806fc098a09e2806cc158c0a1a0553001f8009c006a103d081680554001601a501e3832dc19aa03cd025d8340c018e03f901fe82b4c19860443067681cc40d86015f019180bd4196a098b05fe803641a2e02cd079583d4c061707d903a54057e006a003f065b812ec078e056301e680fe407fa0ad3067683e0c1a060cc3036181cc408860027066a813740a1a055303da840f4205a01550005806940dfe0c8b006c80b1405960f2b0173821440f1207d9073783d4c1c9100d9801a800fc196e04bb03fe82b1c1caa070d03738009c19aa00c7081e840b402aa000b00d283ecc052e029d006c832d401ce0cd3009bc224c07ca070e8073c13740f6a06ff00d880724039601cd00e9825741eba006f007481bbc19fa005b0615403661caa070d037383354018e01a5037f83f0417fa01c9068b806c41be5003f8013800d4207a102d00aa8002c034a06ff07d980f1c0e5e0711001f81de40afa073b02ca83a040b4e00c7007380af420d203b3073b82fe4191a01d3010e8161c05ae0325014d82ef405ce0271028f807a4019e00d9065a8345419de016f050682b44179a0ceb02358282402be059b070b80c2c073d00e78013800fc0b4e00c7039d81c44006a102d000581bfc1f6600e7016b8038c01da0c8102cd81ffc1a1900e782b8813740ac607b50013800fc0b4e00c702c9816040ebe073b03b581ddc0e220035081680554001601a5037f83ecc078e00e7019180c9405d6058b02c380ca403be0cbf06a481ffc088a044706698330c07f20bed07b4833b201cf003f039d800d401ce058703c6804dc19820d0c809bc0f1c0a1a003f00738161c053602cb027382ef405ce04dd02b181ed4004e05a7006381d740e76057d03b581d6c0b06072f001a840f4205a01550005806940dfe0fb30361835840086003d0764804dc196a0cef068b805bc1c8e0a09018a80bc41a320bef025b80e6408820d9b02d78156c1d3200d706d0820b205e3075d039d81d6c01c9013783da8031c0b2a059302c081d740e76057d03b881d6c0b0606ff02958387c026e04b70220816bc13c60e6f00f98365417e601b3011ec090404790137826e8158c0f6a015500058373419da012d066980f64151a0443073783e4c0a36054c8096c1bfc01a60dd704294039e0ae204dd02b1814340aa607b50013800fc0b4e00c702c081d7c0e76076b03bb8160c0e220035081e840b402aa000b00d283ecc078e06e7029280ca401ce0fb9014e80b1405da0f6f0222832fa01cf0711039781bfc039e009b00798072400de0bf300418023e00b601e8801fc009c006a103d081680554001601a5037f83ecc007e106900e580754011e02d7016a8320418ae05dd066a4023e1f6606ff08168069402aa0027001f841a4043a01d300e68072c057a0711001a8002c078e0065006382fe401ce073f039e81a9c0e82026f014c82c140156103b01668266405ca008f055a8187c0b0a100907d383edc0c2a0c7f036180abc1bca00d3006a824c40c560eb70310810cc11060839013e80072011f06ff00d28055420d201d3006382bec007a0043010e823b417f2023100eb8073c0e22072f03738077c1f7210570432825ec012a0c61031a816240e020737004781b0c18ee0c5d02908313a01cf06ff08168069400160035001383ecc007e02bd00aa841a4039a0065007380c8c064a0cb5072a81b9c20ad00e7837f840b4034a000b001a8009c1f66003f015e8055420d201cd003280874018e08ed05fc808c403ae01d3038881cbc078e0c8b007380de405360bbd05e183574192202cb047a80b9c04e202f103c58282410ca0a0d074c8345c1a2602a306f280354114900e780d281bfc018e0bf900aa841a4043a01cd03978002c0dce105700ef801bc196a086505068016c17420ce105008345a00cb03c7064f816940bb205fb032f840ec01560b9b031380c8c00e20c7f0373818f420720930801fc1c44004e0035081e840b402aa000b00d281bfc1f6603c702b181374007e03230192801c400ca02d7043b8038c01da012506408177419aa0cb5072a8330c1df20b4501e580e1400ff0cd306a58345a00cb003f017a801c4064a032302b8813740ac6050d02a981c440e5e0027001a840f4205a01550005806940dfe0fb301e38262c00ca00e7035380a6400fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ff0013800fc010e0299013782c1402be00c7048a81e3c0e82073d039f80b4c05a2003500d2832041ae601cb003a803b40a5a01c9007182bac037e06f90378801bc00b600830222818a4097603b28222c0a640f1e026f03a081cfc0f6a032505e18234405f60613022d810ce060a03eb83ca829fa0767005b03da818a42012060101e681ff40646) (ReplayFast.packedGroup 1 0x107029905828020c0cf607fd025d82b1c0c3e0aeb0076804940bb9008388168002c09ba0fb300aa8036405ae))))
def a5 : List (Nat × Nat) := [(31,0x1c20d5054826410007d0388104052011), (50,0x4a01f00e106a82a414009904502180f006801800a4030008), (63,0x1e20e106e03601a008604201f80c0056), (65,0x3c41c20d50640300152099048022811008604282000f8071034014009204101800a4040011), (67,0x7883841aa0a904c82281080800388104052011), (71,0x140054822c10c08002080fc07803801800b8052027), (108,0x7883841aa0a905002641140800388104052011), (115,0x1e20ee06002dc15208604202000fe07103601a00a004f02080f00700290120044018008), (131,0x1c20c0050826410004d024810406a0300148080022008), (150,0x6002000fe07d038814009e04902080e006e029), (155,0x1fe0fd07883841be0d504e024811407c), (175,0x3e01c20d506602a414209904001f00f004902080c0052011), (286,0xa083f810007f03d01d80dc03e), (376,0x17c0b0053022c10c02e), (389,0x1ca0c2049022810c084), (491,0x129048014009e0300088030010007), (501,0x7903c41d20c205782ac1520a2), (537,0x7903c41dc0e906102f81600af054829814402e), (544,0x100070835416c0b4050026412e092045021810007c03881b00c004901a00a402c011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca9039881bfc02aa0d5900e580724037e058d01688316c18fe093102868154c044e01210106801d40d8606a700138193c0bce103d01e381944010e0617019282bc403a2037b8687827dc051f0d35008d4074609ce065102c7816340ba60c5b063f824c40aa60cb903c78193c0dfe062d01588014c1ade006f010581bc40ad601f301128194c011f056f025b83082010f0227004c801d40dfe06e7029281c4c03be0fb9055c801bc12ce0095036e8013c0dde07070392825c418c10083801383ecc007e064f0322817a40b1e003501e38020c0192007100554020e0dfe102d00d2800fc1f660035065c80a640bd205d302c78191410a20b0503248020c1f2e01d5081e8009c0c9e000b06ad81cc402aa03c7004380f341fd210490047818b406460d0f008c823f4068610448047c1bfc001601a507cb807340dce006f010e8073c0bd205d302c78191410a2064f02c68190c168a00530326824c418fe0919062d825fc05460ff7016683bfc0992003106544021e0106003507d9800fc1972029902f48174c0b1e0645042882c140f1e00270327840f4205a01550005806940dfe065100438185c064a0bbd00bb83e6c1d220cb28043c1bfc205a01a5001f83ecc006a0cb9014c817a40ba6058f032282144160a0649004183e5c039e01cd03988009c0c9e0155000580f1c0dce104903898077c00de103f043280254064600a503164020e007e0fb3001a832e4053205e902e98163c0c8a08510582819240d8606a700138193c0b1a05e70321840b402aa000b01e381434133200ab081d818b400e206170043812dc09760653004181942010f0fb3001f817a40ba6058f0322821440a1a103b030b81b9c078e0035065c80a64059a04e7005580b9400e209990316813740ac607b505828009c0c9e102d00d281bfc010e03cd06e480fe407fa0ad301f88110c0ab6078103258367403e609b5062c4021e0c2e06e70316819240d860cb903538193c0b1a05e703218174c02aa000b00d281bfc078e065103898077c0106065301f882fb41ed2064a8041c077c0e2606e70398806940dfe0ef9010e808440426095f07178301c00de0095037781c1c00a60c66801fc009c006a102d037f83ecc007e0083004380b5c05aa0c57064f83354160e015e8043c020c007e0027001a840f4205a01a5037f83ecc078e0087039d816ac0b4e03cd02f58031c0dce070d083b8023c0b3a0ad30259816bc03a20cb501478166c100202e381bd83322051f01a5037f81cc41f2e0bdd00e98326c01ae02e300f44074602aa03870069836d41985008f8063841dc0e7601550005806940dfe05f50669830341a2e081d00ea8048c024a0db905c28023c00dd008787d9840b4010602bd001f8009c006a103d00d281bfc078e0087039f81cf40e82026f03c780a64160a00ab081d80b3413320071014780e5c0c4e061f031482ad40b0a0615080483e5c09660c7f00e8818ac1ec6093081cbc1cf40dfe070d01cb819ec0cf20c5102cc818d409660c7f033e824c401a601f30029800a407db09c3007440e5e0e1a06e7014c81cf402aa000b00d281bfc0e6206c307cb82f74039601cd00e98075412ba006f057581afc020e04b3019a833ec18fe0931035981ae4003a0ae7008e40cd601a60053079b40a3e1f66102d004180f1c006a02bd004381cfc0e8200ab0038841dc04de029904cc80b3420760b05039e800fc051e061f055a816140c2a0731063f81104005209308147c3ecc205a008301e3800d4057a0087039f81d0401560071083b809bc05320999016682c140e7a003f0005806940dfe06e70147819ec18a20599031a80f3418fe0ad30498819cc00a60029019a40a3e0e1a06e707d9840b4010603c7001a80af4010e073f03a0802ac00e21077017780b9404de029904cc80b34160a073d001f840f402aa000b00d281bfc0e6206c307cb82f74039a095d003781bbc00ee010701e680fe415a6039701478132c098e030706e48285a020f0d550029818fa010f0fb308168020c057a003f0013800d4207a01550005806940dfe03c7065b83354079a00c7083b817ac0e1a008706618041c09660cd301c3832d406460c8b01f6833b4121e037b068b8242c02de01f103a5808140612099e81f6c0c8c19a603c700d8829c403a601d500748207406120d17005580aac121603ed064940e1e19aa00d300748074c042e0a7105a2806c41a2e090d06764041e006a003f065b817ac010e0cc3022d81c341f66102d00418009c19aa00c7083b80f34057a103d00aa8002c034a06ff01e380fe407fa0ad3006c8041c070e0ced037b8111c19c60cb5067e80c8c05b2044903d88322c14de089306694116e052e07c5045c4112605b2032303d8806c414e201d3007482e5c10720307025581e240c6200aa8223c335417fa0d1701ec80f7419a604458069806c4133903b381208263a020f003507d9840b401060027066a8031c20ee003f065b80f34078e0ad306768036407fa05eb038681b9c057a103d00aa8002c034a06ff046982f74039a01d500378207400b60d1701ec8334c0bc206310069802ac01cf0323065a4021e0dfe102d00d28020c1f2e01cd036181cc41f660027001a83354018e1077001f832dc079a02bd000580f1c0dce070d04ae801bc17ba06ef003b8016c19fa07b100438036409660cd300698036c196a0305041080c8c05160c8b018483e440e9607db021d4036607f203fd056983e0c19d90087867e825740dde0ff90183826c4173e0cb48041c00fc004e0035081e840b4001606ff07d980f1c0106073b02d581ff409760ac706868161c0dce070d004380b5c020d0087839d81ff41a1a06c303988169c018e04bb01e681d740eb6056300aa8002c034a06ff01fe82b4c19da008702c582ff40b4203d902d7807cc01a6099b06cb4021e079a0563025d82b4c19da03f902218031c09ba07b500aa8002c034a06ff00738334c181a0d1705f7833f405b20e6e8041c1374007e0035081e840b402aa01a5037f83ecc01b202d70043809bc0105) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x102d00d28002c02aa103d001f8009c0c9e0035065c80a640bd205d302c78191410a20b05032481bfc01060d5900908163405a20c5b063f824c4039600750043801bc0dce0fe880e5c17a40ba6058f03228214400a606b903168046c06460d0e8043c00fc1f660035065c80a640bd205d302c78191410a20b0503248020c05ae102d00d28002c05aa) (ReplayFast.packedGroup 1 0x1fc00fc0ba6058f02f4816340c8a064f065c8214405320b0503248020c05ae02d501688356419520c5b00908143418fe09310043801c4017a037b03164021e1f66))))
def a6 : List (Nat × Nat) := [(31,0xf807083541900c0054826410c08003881a00a004901800a4022008), (71,0x3fc1ec0f107703841ae0a903f01ec0e2029), (108,0x2000e106e036014008f04302100c0011), (115,0x1720a904c8218108036), (131,0x1f80b604301f0052027), (229,0xa403541900c005482641280790340140092040014809c010007), (327,0x5201ac0c806001a00b00500248100010007), (369,0x3b01c20dc067833411604c), (410,0x7f021810a04101f80dc052027), (445,0x14806a83201800b805b826412808803c81a00a00490200060010007), (473,0x14107f02000fe0790370178082037), (502,0x6002d810007602080f807803801b80c004c016), (546,0xfe06002000fe079038817809e04101e00e006e030), (557,0x1fa0d5066828013a099)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x327022e812e41fc604190205810440b8603e105ae82aec15560995013b8111e0f8a09dc81f0c1bfc00ce03c7001a80c9c1fc60419001383e2c0b860dd3033281cc400e60ff1017980534038201d307d98145c088e090102364019e006a03cd03a481ce40e86074503a38009c1f1606ff07d980f1c034a006702e68169417360fe106e9831fc0dce070d033c824cc155e073100a4803dc0d8a01c307cb8074c03ae095d049e803a401c60129009381c0c004206d9037081c5c032e0c5280e1c158c072208ca8033c0694004e0f8b037f83ecc078e0327025c83f8c05e60415020c80a0c120201ab081d8240c163e072f03888159c0e9e029f07d08070400ce0843014a81ea41d81006782dd816e41e3200070224400d60e92074303a281d1c004e0f8b07d980f1c006a006702e6819b40f66038d0265820dc082e02f703a981d3c146a035f016781424074a08c68033c00d40e92074303a281d1c004e0f8b037f83ecc078e032707f8811040e5e0067023680b74054a090106dd80b3c1ef6029d00cd80a24072e0073057b807740f660dd3026582994029a0671044483b7c038501dd87c580f1c0b86038702e8836a4036205c500a08070a0337074903a181d140e8e061d01f0816e200cf03c7001383e2c006a0441019383fc40dfe0fb302238074c072e006700398066c033e01dd06e9836a40b8501dd81e383e2c064e04410223808b401e601d3039781aa405b607b302588132c029a01c30263836ec059e01dd030e4131e0f660f8b03aa81d3c16560ba680eec17bc0e22029d04838118c03ba0bc50263405360cca074903a181d140e8e014d07cf4132e0e92074303a281d1c166504c7832a8165c0cca067100d483f240d8a0c728258c1ecc0e8a0f8b058f812b61ece04ab83a782caa05b70711039781d240e8a074702d983b1c0b7e038702e282c4c0282069f00e183764152201b102db817440f6202db025a82874122205b90247c29f404490397839780e5c11b201c706e9804e4070d044783888111c17e5046d83a481d0c0e8a0747031980f840b75044783a481d0c0e8a074706f28034c088e03e10235c1ecc0c0e0c310338411260dce0fc100aa83ab2088f00d303a481d1c0b8605b702e8810640f6202db025a82f14184e0485022f82f220883074903a181d140e8e066f02e780f8608320b3281cbc1d240e86074503a381cbc11b201c7009c80e1c0f66039507cf81064139d038782e18171c08320b4e801ac1d240e72074303a281d1c004e0f8b07d980f1c034a003502e6816941736069706e9831fc0cf2093300a4803dc070e063d04808143409f20df681c3c00d4004e0f8b02e68374c0cf205a5039c81d0c0e8a074903a382e6c18fe09330362803dc0dd20aaf034b81c440e5e07b300d281bfc1f6603c701428013c03a6093d04ae8379417e600e3014e81bbc0c2200d500188211c0599028582e681d240e86074503a381bfc07220dff070282b0c098a06830308806dc1341003580d281ce40e860745001383e2c0dfe0fb301e380c9c006a02dd0152824041b7602cf02868142409f2000d07bd80a5c053a028500e980a240b720629055a816141ba60711063f8187c01c6093300a483b42050b02dd03a181d14009e03cb06e98173c11b20de900a28055c0b6e05c701ff81ec4050a028b853782cda0513070d02788073c03a600970074813b41909003580d281d0c0e8a002707c581bfc1f6600350043807440b720ab502c2818541ba60c7f002780836155e008480e8c0c9c0e8603c703c680a6c1872046105eb82f541b76050503de81f0409da029f06234021603a601cd037f83dec0b72061f031483edc00de07b3039881c4417e602db004282ca404f206c907fc4021e064e01a503a481ce40e86074503a38009c1f1606ff07d980f1c0dce070d00438001c001a0d5306c38240c163e072f070a81d3c053e0f1903d98374c052a004f03648074c12ba0de5035f83fe4155e00c38792831fa010f002707c584124064e01a5037f83ecc078e00c305bf80b3c0a12075503a780a7c010e03cb06e98173c0b76072f00aa823641bd201c700ab816dc0a1608c507e1405560e1a06e700e983f0400620aea8043c1c340dce01a507c581bfc009e01d30575800c4010e0fc102dd81ecc1cc900c3801383e2c2092070d0373806940dfe0fb301e380a5c053a008701e58374c0b9e05bb039783f04038201c706f480544028a015702db8171c118a03ff03d880b6c050a043904f1802f607c209b88043c1c340dce01a5039c81d0c0e8a0747037f8013c1f820e1507d1818d2009f0f9702e2819ec11b2003f80a28055c1cf10035819381d240e86074503a38009c1f160fb301e381ed40a1a0563020a812f41c8a0b7f058f83d9c0906048503a781e9c0f4a079703c880e9c111a0fa101fe82b4c07f205cf02dd8171c0886012d018d81742004f06ff07d9840b4034a000b00aa840f4006a0027001f83ed4009e05d302c7817a40b1a06450327832e40ca20851014c82c141fd2064903738030c010e02d106ac8316c00ea0121063f801bc039609308043c009c1f66004f0327800fc1f6a065107f48030c0dce024d032980f34006a0cb9014c817a40ba6058f032282144160a0263012f81634207a102d00aa8002c034a06ff01e380ff415a60c0d01f28192c0c9a0083062d8207419d20c7f0091813241262006f04cc8014c0c59004f87d98009c007e0fb5001a840b4001601a5037f8098404a20c9f02d2817640b4e0cd5034b82e740d320299058283f8418fe06790373802fc0e1a0931039881b0c010e02d7016a80b441902007500768259c00de00eb03778016c00a606b30027818f40c220ba103d8826c4060a028b01444021e006a0027001f809840b4e05a502ec83354173a0c7f049883ecc1f6a069701e680a64193e0b05012881a6404d2026b081e840b402aa03c701fe8303407ca068b0041833a409920999072f80b320107050d04cc80b3409ce02b0801fc009c006a103d081680554001601a5037f83ecc007d) (ReplayFast.packedGroup 3 0x236c351c120a0a09028780a7c054a0fce8224c21ec009e015701f0c0f2c118d020d804381d240e86074503a38009c1f1603c7081d82dfc163e089d07bd816e4053a074f07d64021e0e92074303a281d1c004e0f8b01e3814341202103b05bf822740b760f7b02dc80a74201605c88033c00d40346074303a28009c1f1606ff07d980f1c064e056d02898119c1202103b058f8021c0e9e061502dc818a4156a058507128374c0e5e0c7f0106821ea006b074903a181d140e8e002707c580f1c006a006701f0817340cda07b301c68132c106e09a304fd823ec05ee040d020981d4c0e9e0277051a80d7c059e0997028b81046075208a081f0c019c006a03cd03a481d0c0e8a0747001383e2c078e))
def a7 : List (Nat × Nat) := [(19,0x3841aa0a904c81c4052011), (26,0x7083541520a004c821c1000780388104070029), (31,0x3841520a0048822010e0710288130092010), (39,0x5c01f80f007083301520a0044021c1000710340124060010), (51,0xf907083541520a004c821c1000710248104070029), (65,0xf106c03581520a004f026412809204402180e2029), (66,0xb883f01980c005b02d01520a004c821c100071034010407003701a00a4020008), (67,0x1e20e106a82e01520a004c824010e08003e81e40e2029), (94,0xfe07703841be0cf06002d81600af053023807c02e), (97,0x2aa830815c0a204f027012402e), (166,0xcc06402c014008804381c40a2048), (170,0x17106002d0132080034010406e03501800a4032008), (205,0x7c83841b00d505a02a41400880438120068010), (225,0x1fa0f107083701b00a905002440e2029), (232,0x7c83841aa0b605a82a4140099044021c068029), (238,0x17007f03e41e00e80708354152099048021c1000710360120060010), (262,0x3e01c20d505c02a4140099048021c10007d03c81c4052018), (322,0xf807883841800a9050022010e08003c01c408203c01c00dc052010), (324,0x2e20c005c02dc1680a9053026412c08002080e006a0300148090032014), (325,0x70837c19e0b705802bc14c09c049023811402e), (365,0x17c0b804d01f80f907803a01c20d806a83301800b8054824011008704001f40f0071032012008203801b80c0048010), (451,0x1f20e106c02a41200880438138090010), (459,0x17007c83c01c20d806a82a414008804382000fa0710340120060010), (496,0x7e03e01e00e106c03541a00cd0600280100060), (520,0xfd07d03b01c20d506282f012a07c), (544,0x7e03e41c20d806a82a414008804381f0090010), (547,0x1fa0da05e827812408a), (548,0x2e00fc07c03c01c20d806a83001520a0044021c10007903881b00d00600248104060010), (565,0x1900a9050024411008703f012005c010), (566,0x3841b00d505c02d41520a4050026412808a044021c0fa07903a8150052019), (583,0x2f813407e02d010007d03a01cc0d803c01c00dc06a024), (597,0x580294140097048822010e010), (598,0x1d00d505c02c01520a004c825c124091044021c030010), (600,0x1d00d505c02a4140099048821c030010), (611,0xf907402a414009904b824410e010), (613,0x3a01c20d806a8324140091044021c090010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67801383e2c078e090102dd816e40b860f7b020b80e2c1efe0b2303ab81724059a029d08054012e006a01a303a481ce40e8a0747001383e2c0dfe0fb301e38019c010a03cd0043806b41ef601a906e98012c0a120505027c8003402ee032100e68087400de085d010280b8417a60511020380c8c054a04f1056c80c74059e04ed03dc80a740626028903ea820340c3e08ef01d84101e043a03c70203818541f4e01f30299c30340c55040780e9800340e8a074700aa82eac00620041076780a5c0ec608b68190c05dc001a0f8b06e983dec0346073903a181d140dfe0b39001f832f40c3e06f500108101c064602dd0152813c4092200e9027982b6406420511027680814042600968248c13c406460217007980814012e0511027680c72080f06ff059c8068c1f1606350248808fc05c20b268025c009c1f16008500d6806a41ba60f7b00438019c006a01a3039c81d0c0e8a06ff01e38240400960ab502c28187c18fe0f97049982abc043a00f7036283e9c0886093c8146c0a740599004b81e38361c004e0f8b048080214035a01a906e981ecc1ef60407004380f3400ce003500d181d0c0e8a06ff07d981c34092201d300ea80874175600e9037080a340c6a01490290819040966004b00ba8080c03ce0abb043e81d3c04ee08250296c0a5c0599004b82c4818bc0bc60739035481d0c0e8a0747044d8231415a6063901c6818dc103a00070634838540da2004a8290c035c01b60c37030140a360e1a01d30074808741f160dd303d980f340e86074501e381374047e0de505a28035403ce0731013c830c40966060d01ec82aec10fa040304e280a3415c60824813cc074c01d200d306f2827941c520279036283fe2092307b300d181ce40e86074507c581bfc16720cbd031a8001c047e00f1010b801bc168a004d033a81824054e09f3033982ca404f20c3100a281e6c0cfa024581b3829c2047f07b300748379401a606090618819f2035b032507f582ef20353003500d18009c0dfe0fb307bd816e4035a000d00d48073403a60155003782eac0b7602e1001880c8c054a028880d4c00d4035a0177000681424004e05b9038683dec0b6605bf03a481d1c0e8a0ec7058981a7c080e008500438019c03460743037f80f1c167205c5022d83fcc1e0a05d104d28078c03b601e705678051402ae0de302e3821cc0b9203e3059b807c40f7e0205058e80844048a05150248801bc047e08ab038f806a414d901ad8013816e40e1a0f7b020380214079a0067001a8068c0e86074507c581bfc1f6603c70480816ec035a01d3010e81374175600e906f282d1403ce06e1006a8034c0b6e05c902e880a9c096602cd043e80a5c104a04af8140829ea035b002707c580f1c120205bb06c3816e40e1a0f7b02d9816fc0e92074703a283b1c1626069f020380214010e0067001a8068c0e8606ff07d982ce40b8a045b022580bbc0a4207290396804440ba20ff302598054402ea0a7102b0806b4042e00e906f2803540b6e0ffd041c812bc0a5702810412406b6176a0bfe8088c1c34034606ff0069807cc1a9200e900ed82f8401e20acd038d80154035a096f0088801ba0a430b3902e280f1c10f60bb706f183fcc0b9205d10262c2d1401a6099e8225c16e40e1a0f7b03a481d0c0e8a074705bf82c7c113a029d014f817241e320b450003841b2080f008500438019c006a01a3001383e2c0dfe0fb301e381cbc0e22051702b38240420760f7b020381ecc007e01d305f9811140c2a0fb706f28034c1862062a8222c0874039e0f7b03888077c09ba0fb90506818e40887029d045a400fe10f60b39001f4101e0e22072f02dd816e403be04dd06a4821ec0ba204b307624021e079a0035001383e2c0dfe0fb301e3814340ac60571025d8070c1202103b056980fe407fa05bb02dc8171c0886044b02ad81c34080e044502e84021600ce003500d181ce4004e0f8b037f83ecc078e008706e9802141aa6067b0374803dc000e06c500a4811b4009e01d5010e824f4053a04c5019180c940c7e062905a280554116a068c8262c0a741e820b7f027c8046208db074903a181d140e8e002707c581bfc1f6603c7028680e441bfe0e050480840ec158604c5031f818a40c260e1d038682682010b002707c58021c1ba60067001a8068c0e860745037f83ecc0e5e046d019180c941ef6052100278065c0c2a0ab502c2802140a4b0c7f05574065e0e2201d30071803a40dc20231010e8073c03be0fb9076e82ae4012a04dd054781b64032e070102c48314a0a43046d019283dec0646072f001383e2c010e0dd3001a8068c0e92074303a281d1c0dfe0fb301e3814340ac6039106ff8218c1c0a0ac303a781b24059a029d028f8187c0c42060107db80524036e0d2e828fc1c4403be0fb90522803cc0456096300748038c151e06bf038181b8409ff06db0629411b60e22002707c58021c1ba607b30033800d4034606ff07d980f1c0892004f00e98087401d200e30236813fc05360bbd06a3821740a1e0a1a828dc2104052904ff8370808c403ae072f00d181ce40e86074503a383e2c0dfe0f7b055a816141e86061f063f8052412660aaf007b81b141f360c49057282574189e04f903818314a08db03c70013811240f66074903a181d140e8e0f8b082483f341f620157051a411260f66074903a181d140e8e050d05e04021e00ce003500d18009c1f1606ff07d980f1c0b9e072f03888021c06460325017280bbc0b760f7b02dc8077c1a9205d1026e811b4176e04488236c009c0b9e072f00d181bfc0ac604b7023683b14039104dd80e78074c043a1012826ac03a4013f009f0105411b6004e056301e382fb40b8e04b70762814340a8205cf02dc8077c1ef605bb03978068c1f1601bf00db816dc08da02cd015381d3c055205c9041c82ff402de01f50296801841351046d81e380a5c053a0ffd060582912010f002702e781cbc00ce003500d181d0c1f1606ff07d980f1c010e020d02848141402ee0449010e8239c0b72078d014d811b40405) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c100e380e3c118a05d1060d8352200cf002707c580f1c1202004b001a8068c0e92074303a281d1c0dfe0fb3003381ecc1ba6020d00cd80c7406420397022283ea40352061c81cbc1ecc0e92074303a281d1c1f1603c70337806a41f5d0321846c837b2063b002707c58374c0f66074903a181d140e8e03c701ca83e7c06270a3500d4c0bdc0995019b801383e2c078e019b00d481102041b0067001383e2c078e090107bd8012c006a0ff102b6811b407220dff017b81cbc139a074f01468403200cf002707c580f1c1202004b001a8068c0dfe0fb302e78170c0b72072f0033806a4041a0445017b841a4038e0b4f009c8171a035301a3001383e2c0dfe03c7019380e5c16fe01cf0042c0a741f71) (ReplayFast.packedGroup 0 0x337))))
def a8 : List (Nat × Nat) := [(31,0x5c01e00e1054828012208804381e40e206c0248104060010), (37,0x7083541520a004c821c1000710248104070029), (51,0x1f80e106a82d01520a004c821c10007102080e0052018), (66,0x13406a82d013209503e81e406a029), (67,0xfd07883841aa0a9050026410e0800388104070029), (79,0x2f00f804001e40e806801f80e006e033), (136,0xe0617007c03c018008003f81e40e206a032012408203801b80d4052024), (203,0x17107e03e01c20c005b02d014009904001f40f206c034010407003501800a4048010), (205,0x1c0c2e00f807803841b80d8064830014009004001e40e206c034018008203c01b80d4060010), (214,0xfd070835416a0a90500264110029), (287,0xa003301800a90500244110087040013008203c01c00dc060010), (290,0xb803c019c0b0055029811c08003f81c40d0050), (316,0xb883f81800b0053024410e080036013408203c01c00dc060024), (326,0x6c035414009904b0220030015), (393,0x7083601aa0d006483081600a90510280132092048822811008702400a4030010), (398,0x7083541520a004c824410e0710288120052018), (400,0x17007e03c019808003881a00a0030), (459,0xfc07083541520a004c824410e07c02400a4030010), (545,0xd806b8354140099044021c030015), (546,0x17107c03601aa0c005b02d0140099044021c10007d03c81a008203801a80c0052018), (548,0x7883841b00b8054828013209104381c4052010), (549,0x3e01b00d506002e01680a004e026412008804382000f2068024810407003701800a4030010), (584,0x5041f00b705a02a414c09904b02000f206802c00f00700350148090032014), (599,0xff07082f815e0a004f825810e01e), (610,0xf806002000fe079034015c09204101e00e006e030), (618,0x2f014007c030010007903a01a008203c01c00dc066030), (622,0x5c41f00c005a02000f2074034010407803801b80d4060024), (639,0x14006002e816807402100f006002000a), (653,0x3d01700b505802801280910470220068010), (655,0x3f01800b405002000fa079036018008203801a80c005202400c005002000c), (656,0x5b02c014c0a004c824410e07f02080fc06c010), (658,0x15f812408a02480a4014009), (661,0xff07e83ec15e09c049023c114087), (662,0x6c035414009d04c8258110018), (665,0x1fa0e106c035c1aa0b405001f80c0034)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d3016880b5405ae0027037f83ecc078e05cd003380c9c1fc604b9039781c440ae2056700398106401c605c300e983e5c038205c500ab8200419b20ec080a8c00d405a20027016a80b4c1e3202d703a181d141f1606ff07d980f1c0b9e072f03888038c03a600f1010b803cc03ba01a300a88170c0ac2043903c680c9405360a110509827b40b76074f03ab817241efe0d43050680704038e01e1048282824071e013903de8311c0b8e0b37028e80dda087306e902dc810e41f7206af003741586034606ff02b680e1c0ab701c102a7c04e4038d015180ee8068c1f6606ff001a80b5c05aa002702e781c4401c600f3010b803c405a202d3078c81ba41f1603c700038054400de043902a6c0c9405360a11061a814e60b76044585a28172208730f8b02dc8077c1f720a0d004a8082c053a05c90052830d405b7032302dd407761f6606ff001a80b5c05aa002702e781c4401c6022d00798074c0e5e02d1016983c640dd20f8b01e381734064e015102e180e1c08320da902e280504066e019f80e080774033e0af7016d816ea066f0419019380f1c097a038b07bf82dcc11ca0757052d405461f6606ff001a80b5c05aa002702e781c4401c600f100e981cbc05a202d3078c81ba41f1603c700d28001c00de02e10200828441426087502dd81d3c1f2e01c100e3801340b8a015100a28055c0b6e03cb02e381ec40872083901818237413c60793019b410060dfe02d1001380b5405a60f190374803c4034a0007003780c9c03a6074903a3816cc0b7e0a4907c5816e408020f9702a08021a080302d502dc80b84045a00f300e98173c0e5e05b302df81d240e8e0745076382c4c0d3e02d1016983c64078e05c501e580c7402a2014500ab8171c11ba0b7d02008071c0e3e0c410049808940d620be30208c1c6412d9040181e580c9c0e92074303a281d1c078e07b5025e8105406d20401053280dc606e20f0e818ec1cbc118208d88043c04940e7201490525803dc128a08590791400d6004e0f8b07d980f1c0096003501308096c04a2026b01348021c072e0dd3020880f3407f203fd028080e34088a0fed033880c9c063a0b5c8222c009c1f1601ad07bd81d240e72074303a281d1c078e01a5000680a0c0b4a0b9b031381a640cf20c7f0606824cc0d160441807b81b1400420ee28208c009c1f16004b001a8098404b602510135809a4072e0dd3004381bfc1f6603c701a881a5c0cf60327022080524034a04f90208813bc08270d470528807420823067b06a981b14000e00f7037481a5c0e720629001082c6c16a20f1304a48251c00de0037042640e5e078e05cd02e78174404b30327012c40c7609420b148043c009c1f16004b001a8096c04c20fb300338021c056a0fed00d580e5a010f002707c58012c006a0261012d8019c1ba607b3081d83dec04d2026b012881d240e72074303a281d1c0dfe03c700d28021c079a01ab00e180fe407fa05a505cd8189c0d32067900ab80e3407b20c7f038681cc40d1609330557803dc0d8a085900ea8048c12ca01c50037801ec06270c3103084021e034a0749039c81d0c0e8a074707c581a5c1aa6067b0193803dc000e06c500a482dfc113a04b1014e81a3408320ee28033c1734035605ce8025c0f1c018a00bf005d8240420760614801ac009c1f1606ff07d9800d40346004b003381e34064a029b05de8351c035a0ff1071c814240a26075503a780a94010e07b30189820dc052a038d03d4819bc10f20cb28043c144c034606ff02e7817240b76072f03888384c043a021700e3803a41bca050b0279820e40b6d00678025800d40346002707c581bfc1f6600670286814240a26008703d98374c088a051702068187409f6070d00e980874175600e906f5800dc09e60155010280c740c65040d81e681d240e86074503a383e2c078e038d0265820dc134609fb047d821cc07f202f702068104c0ea6074f013b8353406be09970208413ee029a08ad033241116004e0f8b00438374c0f66003500338144c0a12050d07bd8012c0346074903a181d140e8e06ff07d980c4c064201cd00e9811140c3a062901c681cbc0e220bf3014982b0c1bd606c90300801bc08db007704ae411160dfe003500d18009c1f16008706e98019c0a1a004b02848144c06260321010e8074c039e0f7b07d980f1c0e1a0bab076e803a41bd600370337813cc02aa02050265818fc0a2202f7056c40c4e004e0f8b06e981ecc0e92074303a281d1c1f6603c701ca838941f3e08c704e781d4c0e9e02f700cdc0d7c074a02ce8043c00d400ce051300258068c004e06ff07d98170c0b72070d004380f340626019b00e980874175600e906f5800dc09e601550102816ec063b0511056f40c4e0a2e03cd02dc8170c0a26050907bd81d240e860f8b01e3817141ba2045b019c82a6c10e60f0505b682e44101e034703d4813ec0fa205c901b1805cc0fee09a505e982c720337002702d9816fc0e92074703a283b1c1626069f0289814240a1a01a307c581bfc1f6603c703988066c038201c702dd81404028208c502e38174417b6028180d9816da010f002702dc8012c0b86003500338144c0a1a0f7b00d183e2c0dfe0fb301e38173c0e5e0fcd019180bdc032e0da905a7823641baa05c48033c3dec0096003500d18009c1f1606ff07d980f1c12020d8700338021c050207b306e980c74056a061d0319819940e1a073100e08074c04f20de506188181a056b07b303a481d0c0e8a074707c580f1c071a03128140c019c010e0035023380f34078e0d87001383e2c12020f7b00258068c0e92073903a181d140e8e06ff07d9816cc1d8e05bf02e1816e40b760b13038681a7c035205c503988066c03a60445026e803a41bca0bd300698032c0b6e05d1052381ec40966087d020380ad4059a029705258209405020ff8815ac074c01d200d506f281d0c0e8a074f014f80ad4060e0ff9041281e6c0d8e08b68203c1d0c0e8a0903058f80836053e082480d4c36a4153602f703ab82c7a0337070d039882e8c0335) (ReplayFast.packedGroup 3 0x14601e601dd028e81ba4000e006f00e980f340b6605bf03a481d1c0e8a0ec7058981a7c1492074307c58021c0b8a080102948078c03b6053502b7812cc0ba20acf00a28171c183601c7039482f7c0222005100f7816ec0b6e0205052c805bc069a05c882b7c076c17a602d3016880b541daa087d03d481efc104a0cd102e88377c159d053584008158c09760385066c83b520a53070d0731828341e45051d81bb814a4087101dd8013800d405aa015101bb8019c034603cd016880b4c1e32074903a3816cc0b7e0a49016b83ecc0aee045d025c8150c10fa0bf505ac8077206ef0bc302dc40776064e0007037483e2c0dfe0aeb0043803c40a6a05c48033c0544006a))
def a9 : List (Nat × Nat) := [(26,0xe106a82a414009904381c4082029), (37,0x1c20d505482801320880438104072029), (40,0x5e028212807e83841aa0c806002e01680a90508278138099048021c10007903881a009204101e00e006a0300148060020005), (51,0x70835415209904382000f007102080e0052018), (168,0x7e03841aa0a904c821c10007102080e0052018), (205,0x6e83601aa0d006483181700a004c8258110048), (207,0x5f02e013407e03e41e00e807083601aa0cc06002e0152099048022010e08003e81e00e206c028012008203801800a4048010), (212,0x70835419a0c905482801320880438120052018), (238,0xf9070835415209904382000e204902080e0052018), (262,0xff07e83ec13809904b8248114087), (300,0x10007f83f41f20e106c03541520a004c81f00f0060), (320,0x15c09003f81c40de010), (346,0x7083541920a9050026412208702400a4030010), (365,0x1720a904c824006c010), (393,0x3fc1f00b0054828012208804381e005c010), (398,0x5c01f20e106682a410007d03881a00a0030), (411,0x7c83c41c20d506482a413208804381e0090018), (440,0x77837c1aa0d0067833414a04c), (443,0x3f41aa0a904c8240068010), (459,0x8003841aa0a9050026412007e03e01e00c0010), (512,0xa083f01f20e106a82d01520a104c821c10007102480f0070029), (515,0x3fc1fa0fb07083541700a004c822010e018), (518,0x1fa0e106a83241520a004c824410e07c0300120052010), (520,0x5040e806c0340194088024), (521,0x4001f20e106c03541700b5054828013208804381e0068029), (540,0x17809a04a01f00d505a02a413209004382000fa07903400f00700300148060020005), (544,0x6402100d005702801340920350120064010005), (546,0x5e01f00d604802000f206802480e006e010), (566,0x17103600fc078030017809c04800c), (637,0x17007803301900b0050022010e08003881a0090030), (654,0x17809a04a01fa0f806a82a413209004382000fa07903400f00700300148060020005), (660,0xbc04d01f00d505c02d0132090044021c10007903a01a008203801a8090020005), (666,0x3f41e20e106e03341520a104c821c0f2075038813006a029), (668,0x5e01f00d605b02401000790340124070010), (678,0x17807c03601aa0b5054826412008804382000f206802480e0030010), (679,0x17007802000e206c034014409e030), (685,0xb803c010007103601a009e030), (688,0x5c01f20e106c02a412008804382000f20710360120052010), (695,0x7030b804001fa0f007603841b80a104c824811408003e01e40ea07102480d4060010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f019180c940b7605b9037381c34037e05cf01e680724033e0541029d80cf4167203ab023481372039306e702d8815ec0af205bf02d9817040b6a02d7016880b4c16ae0e1b00788319412620aaf081c4067e004e01bf02e780f34011e032502dc81c340dce032302dd800141312029907c582c140b8a01490054800d4034605b102bd81bfc1f6603c7016683cb4039200e90069817440966019f059c833a4043a04dd04ed82f4c0b9202b9843e807be0546082480e4c16ec029201a302d9816fc0b8205b502d883b1c1626069f039883e2c0dfe01d3010b83e5c0392019f02e88306c102101bf80138023c064a05b9038681b9c064605bb0054800d40346000504c480a641f160b0502e281cc40b62057b02bc816fc0b6605c102da81bfc1f6603c700ef813741a920f9702e8805441c46019f016b80b4405a60b57070d803c4042e00f306328082c012a0aaf00f74067e096e056301668139c1b91015180ef81c340466022d01158082c143e0bf28047c009c000a0989014c83e2c160a05c500a4800d4034605b102bd815e40b7e05b302e0816d40dfe0fb301e3802ac05ae02d10169801441c3605410632824c4155e008f01bb81b9c16be00f10092801bc00a606b902dd8046c13ee016f02e44023e004e057902bd816c40b8205bf02d980f1c000a05b5005580b4c05a20e1b063282abc12620f8b04c480a6405920fb3037f800d4034602d700288139c0a820553058281714029200a9039881e3c0b9e0711057d8074c01e200f5010b80494045a01c900df804d40b72013900a2827dc1ade05bb06ab8082c044a05d102b58023a028b05b10158817241bc20ab6809cc014c0d7205bb06f08046a026b06e700ef801bc141a005302e4827dc0b7500a9801a8068c000a002704c480a640f1e05b102bd817040b6a0f8b037f83ecc078e032702b6815540a2600ab016480b5c00a205c3020c80cf415b60a6501ae80d641dee07ef01f9835b413f1005184c480a641f160b0502e28052416720c8d00e983a5c17560376801ac009c0b620ec70002826240532078f02bd817040b6a0f8b01e382e74064e003502e181064067a0adb053280d7406b20ef703f7827e400a20505004383d2c07ee03f3024280ee4075d008781e083f4200f706ff00e08073403a60deb003740146064e03c7005580b2407ee03c10242400d6004e05b107638001413120b9d019380a641f160b0502e280f1c0292005101e680ddc1fc604b9038681054083200350162814241b0900518013800141312029907c582c140b8a014900d2816c41d8e0b9d019381cc40f1e06a7037f83ecc078e05cf0388800d4058a050d027c800341f2e0df700e980754142a00e9007181ea40d9206e1001880104006e011b0028813bc170d005181188075c039e01cd02e7816c40af205bf02d9816e40dce006f04ae8025c0d720707062a400d6034a002702d883b1c000a098905ce80c9c05320f8b0582817140f1e057b02bc816fc0b6605c102da81bfc1f6602d7016880b4c01c60e1b00e9803c418ca0f97055781ed4097a041504bc829940c3605b88002c009c1f1603c703a381d140e860749001a80b5405a202d300288001404c2025b01358019e0b9a043702e740146018a00bf005d816e4142205ba8002c00d405a20027016a80b4c1e3206e9016b83e2c0dfe0fb3002880b0c00ce01a302898021c000a05cf01bb813bc15d601d3010b803cc026a05288002c009c006a02d500438170c00ce01a3016880b4c1e320051000280aec0a1a06e903a481d1c0b6605bf052480b5c0e720f8b037f83ecc0e5e071105868323403a600f100e3801bc027202e102e380d1418860a9b02db8171400f60a4b04b04021e00a2006702898068c006a02d1001380b5405a60f19000280afc057602c3028681ba405ae074303a281bfc1f66017700438173c06ee070d027783c1415d600ef00788085c0072006f0102802a405c2049102dd4021e191a0d0900a48051402ae01df00f0817140b8e05b9042082a6411a10067801a801440586050d01688009c05aa02d3078c81ba405ae0f8b037f83ecc078e05cd00338170c070e041907f1836a40b9e05c5039781c44028200e300e9803cc045a019e8033c00d405aa002702e680144057e02c3028680b4c05a202d703a181d140dfe0fb300d2813e4050605cf03888038c03a6040107cb823640f1a04ef023081714028a015705eb82104153205c68028c00d405a20027016a80b4c1e3206e9016b83e2c0dfe0fb301e38054400ce01a301bb81c3415d601d300788085c01e60051004381474026a0a0d010581724054e0a1302948398c012a03230357816ec03df00a50037404d60b86037701e6816cc0b7e074903a381d141d8e0b13034f83e2c078e0bd3009a80774202e05c480eec1cc4174601c100e380e3c02820c1b02e3835040ba1013581e681d240e86074503a3812ec082e038b07bf821f411ca0349019d8265a010f002702e183e2c078e0561020c81cc41b5205c48028c00d405ae0fb3037f8009c05aa015101bb82bac042e006700d183e2c078e01dd02a681bfc004e0035016a80b4405a60f1900a88019c03460377038680b5c1f660aeb00788085c01e601dd028e81ba4000e006f01708074c1f1603c70028815041f2e05c501c180ce416760b9103d481e94010e0323017b816ec06c20b4504e94021e06ee0f1903a481d0c0e8a074707c5814a41dfa0a648028c07740dfe003501688009c05aa02d3078c81ba4000e006700d180b5c1f66015101bb82bac01e2006f0170804c4024a021700e9816cc0b7e074903a381d141d8e0b13034f829240e720f8b002880c8c05de02f7015c816ec168a004d002a817240b6e0bff004380444026a01c100a2839640b8d0135801380b5406ee01a301e680b4c05a2047b029a828ba022306ff02a582ce2010f05c500a482ce4149600f700e4804740ffa04bb0614804a4026a05c68028c1bfc004e0035016a80b4405a60f1900a88019c03460377038680b5c1f660aeb00788085c00a1) (ReplayFast.packedGroup 2 0x70d00ef828341c4605c901dd80ebc0ab208f880cfc3dfc17d6035e8047c02a4006a01a30013800141312029907c582c140b8a073103c781bfc078e01490047814340a0a04f90006805dc167208fd00ea8143c02320a1501a181ea4075603cd01e88173c1bba08d102dc4023e0152003500d18009c000a0989014c83e2c160a05c5037f83ecc078e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x69f014c82c140b8a073102bd81bfc1f6600ab016480b5c16be01d3010b808b4033e01c100df80e3c028205cf02e380f3415ae01dd07d540afe082e02bb81c580d62037f) (ReplayFast.packedGroup 0 0xdfc3b1c1626))))
def a10 : List (Nat × Nat) := [(2,0x70835415209904381c4082029), (26,0x3841aa0a904c82401000780388104070029), (40,0xf006a8300152099048021810007903881a009204101c00c0040010), (51,0x4001c20d506102a414409e04e026412409004501f00f0010), (61,0x3c018009904001c40d806802801040780380148098048019), (67,0x1f20e807083601ae0d5068831c1880b804b82500f0054), (71,0x3841aa0a904c82401000710248104070029), (84,0x3e41c20d505482641200800388104070029), (136,0x17006682a40f20710268124082029), (154,0x17809403e01aa0b804c825012008804001f40f206801c00d406002900c0040010007), (156,0x14806a83201700b504c824011007903401400920290138040010007), (162,0xa403581aa0c805c02d413c09904b824011008603c81a00a004900b0040010007), (168,0x5f41f00c005a02000fa07903881a008203801b80d4060024), (207,0x2e00e106c032418c0c4054822010007103601a0090030), (223,0x1f00f007083601aa0c906203081700a90510264124090044021810a08003c81c40d004802101040700350148088030010), (228,0x7083001420990480218100068024810407003701a80c0052010), (247,0xff07e83ec1ae09c04c825c12408a), (348,0x8003fc1fa0f406e035c13809904b824811407c), (349,0x7883a01c20d80648310110048), (351,0x7883841b00c906202a4110048)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e700ea807341f82006f008e831840dc60053038a831c204ff06ff07cb837bc18a205990339818d404fe0c7f049882abc020600530014837d2067b070d037381d040e7e01a3037f8077c20d204dd00ea80cee1bfa0e75000080472032f06e700d181bfc064201cd00cb83554020e032b8000801ba032f06e700d181bfc0e5e01968111c00d405aa002707c5840ec078e098b00ab8023c034607b306f88374c000a06ff07d98330c1caa0731037381c3404460323065a809f405ae0b3900e98137401d20de500f28079c03be00d50069833f41fbe0cb7066981d2c1e5a04b304bb82aec061f027b04ea40b5e034606ff02b180e442021027d872a80f3407a20cb7011bc054415710223801a80b54004e0f8b081d800141caa070d03738374c1986014900ab8023c034607b306f881bfc1f6603c7016280a7404460b39081b8073c03a603cd0049803a403ca01e707ef802ac0f0a0787018480bec19120357029e8231204470dd3066181cc41caa0563043181b2404460cb70118c0f3403850223837381bfc0ae2051e80abc023c03460027001a80b540f660f8b06f88374c000a06ff07d980f1c064e056d02aa8144c0aca0ccd081d80b1412060b1f01bc80a64053a06e703868330c01420f9700e78074c1f7200930074832dc08c603cd025c82d741fbe0abb0569802ac0efa082502f04023e006a02d503d980014004e0f8b00478069402ae0cd50336806c6071a0ac080abc023c034a002707c580f1c00e60ca1001a80b540f660df106e9800140dfe0fb3019380284199a0f4b07f181cfc0f1e0e4b03b082b04015602fb04f780a54072a03810016819940cde04c303be8199c0e620287016c818cc01ba06710069806c41a4a0bf2806ec12d410c204848047c009c1f160035016a8374c0f66000507d98023c0a1a00dd066a817640f1e07610560827bc142a0395033683e641bee01ad034b40376011e050502868009c006a02d503d983e2c1be20dd3000281bfc1f6603c701938333401ba0109039f81d040f1e029903b082b041e960a15014a81df402ae09ef01ca81874170e01ad023082f540df207bd03e080c8409da077b00e98311c0dae00e3045f82944008204b500eec3b24037f09bf03384055e0702050d001383e2c05aa0dd3000281bfc1f6604f900068055c1bee02228084c39540856029b0070c118410d900dd81938023c0a1a0027001a80b540f660f8b06f88374c000a06ff07d980f1c0dce070d0277806fc014206a703c781d8415820f4b04f780a54072a03810016817bc0b2e0655033281df409860667014381cc409d6007b00e08018400b601cf00e98055401c608bf0319800ec00620041001b813cc05560093004b819a40e6a04ed038083174063e00e10635831e40a2200dd00848061c195d00a1819380b540f660f8b06f88348c071a04190149802841cad01bf801383e2c078e0035016a80c9c199a008f028681ecc1be20dd3000281bfc1f6604f90006806fc059e01dd039f81d040f1e0761056082854052a015701c0837dc0efa022380f583554064206850101c040c03aa011c80f5c3e2c078e02d50193833340f660df1025c83cb4086d01dd8193806fc001a04f9027781c340dce0505028681bfc1b320cc30398805241f2e007b00e78074c03aa015503718038c117e0031001b8024c012e0eab008d8118c0e6a04ed038081ae41b860c5d03a5815fc18d501bf8006813bc0e1a06e7028681bfc0532029d015b8330c0e62014907cb801ec1f82005b0144832d2011f0027001a80b540f660f8b06f880014078e103b00df80c9c011e037880dfc0b54004e0f8b01e38262c0f660df106e981bfc1f660cd502d282e740cf2078f05108392c0ec20ac1063f819b41f2e0a1500ab80e04155e01d5073980472011f0035016a8009c1f1603c704c581ecc1be20005019380b140532008f069180e34083209910054c0a4c146a00a183d28279a011f003501e380b54004e0f8b019380b140152000503d9837c41316029907c88374c1986029d058f8240c0e1a06e7081d81bfc1f66008f007483e5c039e023100498025c08c600a1065b80f341fc604b901748102c15760aa505ae81df4104a032b006b8036c19fa0305013e82084087500a1823181c340dfe0fb300748009c1f160035016a8374c000a0cc3039881ecc1be203c700f5806fc0e9607db03f183f7c07a201dd01e680284044501dd823180c9c0e1a0f8b07d980f1c196a01dd0069821a405460cd3025a821841dd900a181e483e44064e07b301e380a84174200a1042b80c3c040602e9018f811d419a600d7011b833f414de082b04094080e05420f9101938121c178a0319066983a54174d01dd868b832d415d20de500698035410d60cfd066981e6c060e02e905e2406fe064e070d01e381e1c0f120309025a83bb408e60475068b832d415d20de50777402a6064e03c702b1812f4185a041501d38120a011f01d3007983e5c012604bd020a82442006b0005001383e2c0dfe0fb301e38262405320b0502e281cc4006a01a300548023c0b86033d05d881ea4057e01bf0284807740b72037701928173c183a0711019c8038c05ae0037047e8080c0a02023307118231a067305c3015f81cc403a6021700cf8376c038101dd80df81414000a002704c48023c0b86033d0054800d403460299037f83ecc078e06e7027780b240a1e01dc8164c1c3405920bab0018800dc134902c9810b803cc1db6020280dfc0f1c004e0f8b00478170c000a0989019e80afc176207a90054800d4034602990582817140b62057b02e0816d40dfe0fb300df816e406ee032505de8173c183a02d703888038c191a021701c780504141a05c7056b81722037f03c7001383e2c011e05c3000282624067a02bf0054800d4034602990582817140e6206ff07d981b9c0e1a01bf019180c9405ee05bb01ac80e3c038204dd00f280b0e03ce01dd80ef80eac079a05ce80dfc0f1c004e0f8b00478170c000a0989019e80afc0152003500d1816cc0b7e05c102da816c4037d) (ReplayFast.packedGroup 3 0x65e1ba60cc303988055c011e01a3037f83ecc078e0563020b80bec06460cb5013e8404200030035016a8009c1f16103b01e38262c02ae008f00d181ecc1be20dd3000283ecc0446078f014c8392c0ec20ac1051080b3413320a15014a80e540702077d013f8087400020ab502c283e9c20120621063f80abc12620aaf070580116020609508000c087403aa01d3014c8068c0dfe03c703868065c079a0f2d019e82eac01d2033b006982d1403ae0599033e819d40002004506064075e0dfe01d305d58075c0346073106248312c0001033b83a081cfc0675000183868074c01d206e703538137401a601e500f380d2400020fd7079b40d260e1a))
def a11 : List (Nat × Nat) := [(0,0x3841aa0a904c82000e204902080e0052018), (26,0x1c20d505482641200800388104070029), (34,0x171043013c09202600b0038010007), (71,0x1c20d505482641000780388104070029), (80,0x1f20e106c02a41320910430210090010), (84,0x3a01b00d006102e01600a905002641240910450220030010), (110,0x7f83e41d00e106c02e013c09704902180f0016), (112,0x3e41b00d506182d4128054), (132,0xf906c035413208a04302100a8034), (171,0x1f20e106a82a41320800388104070029), (203,0x7883841aa0d006482d01600a90530290140099048822010c08404001c408203801a80a4048010), (216,0x7083241600a0048822010a010), (223,0x2d383f819009e02d012008203f), (238,0xfe064027813805a024010407e01c), (245,0x1fa0f907083541840a9051027813209104301f00f0010), (257,0x17106401a00a004f0248110010007), (280,0x1fa0f107083601aa0a905002440e2029), (283,0xfc07c030016808003e81e40e206c034017008203801b80d4060024), (318,0x1f00e106e83541800b4043021010007903881b00d004101c00dc060024), (353,0x3841b00d5062025012007903a815006a010), (356,0x1f00c005a026410007903a01a008203801a80c0048019), (363,0xf807883841b80d806002a4140091043021010007903880dc06a029), (391,0x10007f83f41e80d505d02bc138092048823c11407c), (405,0x12803401240700300148098048007), (412,0x2820f807083601880a9048022010007903a01c40d004d02400e0060010), (413,0xa403381900b604f027012408a04302140d0050024811006c029), (420,0x2e20c806002d012808003401500a0049022010407003701a80c005201c00c0028010004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac104f782854052a0395032380704039a01d5013d840ec015609d7030b801c418b606e7063f824c4155e014980e5801ba0237025b00d1800041f66002707c5816f405aa0dd3032481ecc0c8a05e902c78174c078e01cf0286814240a26011b032380e34099609d9041b80bdc0c96074f06a380504207e040d03284046e04b601cf0289803240a1a073900d1800041f66002707c5816f405aa0dd3032481cc40b1a058f02e981bfc078e04f90006805dc02920f97056880754043a0511013d8046c01ee04f70499831fc18b6029f013b8219c13be0d0107e58384c07b603c280e7c096c00020fb3001383e2c0b7a02d506e981924078e0901081d801840c5a00710193808c4039e02b503234073e0c2e0f7b039c8068c0c8a058d02f48163c0ba606ff07cb8073c043a0b45032680a9c059a0297014e83bfc1fee0c7f049982abc1f450231803080c9c004e0fb30000816f405aa0f8b081d83dec078e0901012d8068c1bfe074f016680a7404621040812dc00041f66002707c5816f405aa0dd3032481ecc0c8a058d02f48163c0ba606ff01e38193c064e025b065c802ac0f1e0e4b03b082b041e960fef04f782854052a039501c081df4034a000d07cb8192c18b601d5063f839c40239025b800083ecc0c9e0327001383e2c0b7a02d506e9819240dfe03c702248018404c201a5027c8003402920f97012d80754018202590134c0a6c0c2d026182de8191c083204ca812dc00041f66064f019380184078e002702de80b5408920f8b06e9819240e6207b3037f813e4001a014907cb80a0c03aa0651012c80a6c1ef606170047c1c4c011d0259839c816340b1e05d30167838e4053e064d062d840bc10b10251807b824ca011f01cf039c819140b1a05e902c78174c0b7a0297014e8025c1f460933063f8316c1fee0277038380a5400d306c904ae401860e72000107d98009c1f1605bd016a8374c0c9207b30322816340bd2058f02e980f1c16fe103b051a82c7c113a04b1014e83dec072a038d03a780a7c0c9a0073032380a5418b606c9063f824cc000b0aaf07bb40006004e0f8b037f83ecc078e000500308000404c2025b0128809ac04d2006701cb8023c0f660dd306f8801a40e7a078f03b082b0413de0a15014a80e54070204c3012c83fb40cf20697034c81a0c034a000d073983f841e5a0c09008e81b9c1126050701f28048c027609eb0143801bc0a1601b7019681e4c04ff005b018240966004e000500308000404c2025b0128809ac04d20067004780e5c0f660f8b003481d84052a04c3056080e0415520741039e81cfc1be20fb301e380c9c1e96002d03be807ac050e035102758218401ba048901748074e08ae03a3054083724032f042d00abc1e54017703330182401a6078e0cd5003480c9c19990067816a80b4405a605b502e0815ec0b6200668047c3e2c078e098b01cb81ecc1be20069039f81d0405320761005580b34133202950193818f40d2e06990606801ae15d2068a8034c0f1c19460cb7012c8334a00c30005001383e2c078e00c500348031c00d60071005f802ec13e20035016a826240b6a05c102d9816fc0af605cd02dc816ec1d8e078f014c82c1415e20b8705ad8309414aa0af3062882c4c0f5607a902e4812d4097a0419066881a7c142a05d102e18377c17e20b92801ac0f1c2076058701bc40006000a002707c581bfc1f6603c7001a81ecc05aa0dd306f88023c034601570000814340a0a0197039e81e3c053207610560827bc1da60a15014a80e54070204c300308076c064a01ad06a380c840efa01d300ea80a1c09d6027b0332819bc1abe073105f9800dc09e608fd065982b441ade079903348270403e202d9033882874060a0431020d409ee001a0e0280edc068c0dfe0ab502c28187c0c3a0621063f82ce4001a015580bb8022603aa0ab28030c3e2c0f1e076104f781434034606ff037381c3409de0089033281cc40382007b00e78074c00c2005b05d5822fc02aa0031001b813cc0c660097056880c8c09da0511018f402260dfe01a30373813bc059201db00f181ecc1f160761014a81e3c142a09ef039e81434001a017707ce804641e5a01d50091836e41f2e0a7106f7801bc09e6008903398142c1522027b002d80c140d3e079305494065e0002050d00ab8023c03460027001a80b540f660f8b06f88374c000a06ff01e38330c032e0e5502f580c9405360cb706668075c04fa0d2301c68264413f608a703a5409f60e62017700a4823f203af0a09064a8280a032f002707c5800d405aa0dd300028330c0002050502848143402ae008f00d181ecc1be206ff07d980f1c0dce070d027780b240a1e01df065b80f341e5a0fdf05ec8280c0e9607e500cb8348c071a083704d1827ec10e608c50655812640a0e07d3028a81dec0f7601d701d68140c073e03b501db80d6c044702f701674075e19a60787016080adc06120e3f00e3c03a40367024106a24065e0fb2078703c2814141fbe04f9047783224075602c1017d4000602ae008f00d18009c006a02d503d983e2c1be20dd3000281bfc1f6603c704c5840ec00020197014c8392c0ec20ac1051080b341332029501ca819940c3a077d031981cc40dce070d00e08074c09ba00e900f38077c01a6066f033880f341e5a0fd680cbc0004006a02d5001383e2c207603c704c58055c011e01a303d9837c41ba60005037f83ecc19860e55069181cc40dce070d01c682644106e074b03c38065c0366029d016280b34133202f703be832d406b60869013e80ac4109603bd01ff81544174603ad00f38137203670035016a8009c1f16103b0002800041a4607b306f880f1c1316038d04c881d2c0f0e0197014981b2413f609a3072a81c340dce0dd306618023c0dfe0fb300d98073c03a60fb90049803a4196e01e701e6826b419a6030900698039a0367038d072a81b9c0e6201a3037f80704038e0ba300a0833b412260cfd00d98334c118a03cd028f832da032f002707c5800d40f6602d501c680a4c0f4a0005072a81b9c032d) (ReplayFast.packedGroup 2 0x58d02c78174c078e0061003880c9c1f6a064f03288068c04be0263012680f340ca60ad301fe80fe4181a064b01f380f94072a038d03268316c0c8e016f0080831fc12660aaf007b804640432016d08254046e00020fb3001383e2c0b7a02d506e9819240e6207b30322816340bd2058f02e981bfc078e025b00d18046c1972078f014c8392c0ec2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1a5027c8003405060351032880464036e01c500ea8096405360f7b030b80304011d011982de81ecc186206048030c1ce40236000107d98009c1f1605bd016a8374c0c92) (ReplayFast.packedGroup 0 0x23e04c2))))
def a12 : List (Nat × Nat) := [(0,0x3841aa0a904c81c4082029), (2,0x155019008a04201a00ae050026812405202400a0030014005), (26,0x1c20d505c02a41400990440218068018), (48,0x70835415209904381c4052018), (51,0x10007083541520a104c81f00f0010), (52,0x5c411a06c01e00c0054024), (53,0x7c035816c097049023c0f0037), (68,0x2aa05c419008a03401600a004f0268124014008), (71,0xf907803841b00d506002e01600a9050026411008704081e00e206c028013c09a04001800a4032010), (93,0x7f83b816e0b005782a814c02e), (140,0xff06002a4140088043810005c010), (141,0x3841aa0a904c82000e2029), (164,0x5202500d5064030015209904a01e40d005002481000700300148090010007), (170,0x5540b88320114079034014009e04d0248064014008), (171,0x7f83b81d60b705802bc14c02e), (203,0x3fc1d60b705802bc14c02e), (217,0x14107f02000fe07a03c817807c037), (227,0xfe06002000fe07a03c817808203e01e00e006e030), (233,0x4001fe0f907a83a41c20d806a83141840b005782a414c0a2050026412e092043018005c016), (235,0x3601700b504c825011408604201f40f2075), (237,0x1e00ce066032016809204501e40e205002080d0052019), (273,0xe906c02a414009904b0250110029), (296,0x1550114084026812408a00a), (308,0x1aa0c004c8254080034), (317,0x14806401e40d00500248110052019), (318,0x7c03c010007903a01c40d004d02480e0060019), (319,0xee05f02c015e0aa05480b8052027)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26d081d83dec078e0d8704808012c0e92073903a181d140e8e06fd000083ecc019200630036801cc016e069102d2818f40c4e0b9b0386831fc126606c100de819b403520f7f015f828940cf20757019f81a0c059a0143014e82514039a01fd8074807ee01a6069880dec3ecc000206fd01368012c078e0d87081d83dec019200630039802dc0b4a073903a181d140e92074705cd831fc126606c1031381c340d2207b50480818f400da01bd025b8205c0cf2014b007b836c400920bed034180734053a02cd03a78073c1bca01d5807683d72039f0691051681842039b06c104a28253401d20de5000e803540c2201c5800a8289a037b0fb3000081bf404da004b01e38361c20760f7b00648018c00e600b702d281ce40e86074503a481d1c17360c7f049981b040c4e070d034881ed41202063d003681a6401a600e900768414c037a01c1816680a9c055201890345406f601e60241034c8034c0d820917059781a7c0c4e070d02fc819740d2203c7014b80a74128a0eff008a803dc1b6206790021800f407960e4501c281ffc1d9204bb022880ffc17060697051980636031a0e9e805bc09b4207603c7048081d240e86074503a380c9c011e0b7f058f822740c4a063b034480a740552070d00c481a54096a0bc504888121408be009300fe82724016e00f30056837940c1e07b103ca810b4140901898069807dc07d900c98136840ec1ef603c704808012c0e92073903a181d140e8e06fd000083ecc019201b70348816940c7a062705cd819b40e1a0c7f00d483dfc057e0a850499840c40eae033f016680a74031101b78136840ec1ef603c704808012c0e92073903a181d140e8e06fd000083ecc064e008f05bf82c7c0c4a05a30653818ec0cd6029d03ab81c3418fe01a907d282a141266103100c4c2514127e094707df4045e1692006e8064c09b420760f7b01e38361c1202004b03a481ce40e86074503a381bf400020fb30005803240d2205a5031e8189c173607b50386831fc126606c1008b80bdc036e069900d28034c0a7a00e900788090401ea006f0026818440312029d0166826ac0e9e029f015481a2c137201f70213814fc015e068300c7828ea036f05a5039c81d0c0e8a074903a382e6c18fe0933036081a44001606fd025b8205c0cf2014b06d88012417da068301a0818441162042503ce8281411be00e9007683fd2034b05a5039c81d0c0e8a074903a382e6c18fe09330360809b4207606270386800040d2207b501e3824040c7a000b07bd8361c009606fd07d981a6401a600e90078803b4024a006f0829801340c220189014e81ac4059a02a703a780a7c0d1609b9042c8109c0347014703414062601e60241034c8189c0d220945004b803dc014a067901e580e140ffe0e3501ff811440d06019304db4045e019205a5039c81d0c0e8a074903a382e6c18fe09330360800040d2207b50136840ec0c4e03c70480818f400160f7b002581bf41f660b7f044e80a740d16105108298043c1e92038b020b811340f4e0f668087c09b4163e029f03a780f1c16fe029d02d281ce40e86074503a481d1c17360c7f0499840ec0c4e070d000081a440f6a0901031e83dec1b0e004b037e83ecc073204b7034c8034c01d200f104a2801bc01ee00fd0026819e40c2209b901e581ffc087e036b03d283d9a0193000b0136840ec1ef603c704808012c0e92073903a181d140e8e06fd000083ecc064e0b7f048182c7c113a029d01548023c0c4a05f702d18329c0c7606890386831fc20a2093303608414c0236010d000e83a8c0dbe0043006481064024606950069807dc01d200f300b5825141dfe01170087837ec0283018900b14048e0c4a04b50626824440cee0093007b8251a01930fb3000081bf40e72026d0025840ec1ef6000b03a281d0c0e9203c703a380c9c113a0b7f014e82c7c05520901031d818940e1a05a30653831fc1266105103608414c021a0689014f81d3c12060d87077180324162e00f703d081e7c0f620677030780f2c1eba011d842281a02021b06c1034480f1c028e014b0772805640d020677025a80f2c0d2a03ff0069807dc07c600e900b5825140226010d00b1403260b46073903a181d140e9207470653831fc126606c1037e8002c1ef60625031d84144003a0ea3077181b7c008600f7007d819dc020600c8808dc06ac0d25010381e3812d41a620eb3034080d041806060e8064c18940e1a063b02d1817dc0cb606fd034a8034c01d200f10120803cc00de0eff0026801541bf6060f04dc8318c03120b25011d4023e04da074503a181d24078e0747019382274120207b5025e810541ece0483024281e9c0f2204570030c114c149a002d83f48009e14c2047f00fc807ec0c71000187d980f1c0dfe002707c5800040b7a05d302c7817a40c8a07b3016a8374c0c920731008d830040c9601410030832e40f1e0e4b03b0827bc142a0295032380694011e0509026180034005a025501268032404f6065103298075402460fe9079683024038a06e7044980f9407aa050b00db801bc050e005b07fd400b600020fb30030832e4004e0f8b03c7816f40ec209ef03238046c0f6602d5014a8023c001a04c3028c80694142a0aa9072580a641ba6064902e98163c0bd2064506008192c0282073102c681bfc078e064f019383d2c1c02002d03be8299418b60287063f813ac12620103008e8075412aa01c50029806f40a16062d032980ccc08ea031f018281224100a079505404023e19720299016a819140bd2058f02e980f1c0156099901668275c064e062d06a783ed40c9e02b103288097c049a0c0d03294018600020fb3001383e2c0b7a02d506e9819240ba6058f02f4819140f660c0103258050402360731037f80f1c00c2050d028481464011e01a3012a809340ca2065301e683034023203f90326806dc071a01c50323807540183000d040e4023e00c2050d000083ecc004e0f8b02de80b541ba6064902e98163c0bd2064503d9830040c960141008d81cc40dfe03c7032780c9c011d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f014e83914128a010d807b819e2016f026d081d83dec078e0d87002581bf400020fb300868018c00e600b68086c09b4019207b3019382c7c0e9e0b21081880004011e067702d181ce40e86074503a481d1c194e0c7f049982a1420760625038680aa4078e0b7f014e822740d120901031d813641ef6004b037e83ecc036e04cf008683dda0193) (ReplayFast.packedGroup 1 0x87c189c0e1a03c70480818f400020691026c83dec009606fd07d981a64034a00d3017b803a416fe))))
def a13 : List (Nat × Nat) := [(0,0x1c20d505482640e2029), (19,0x1fc0f707903981ac0b6), (22,0x1fc0f707903bc1ac0b6), (48,0x2000f907b83c81e20ec07403901ac0c205b02c0144070), (71,0x3e41e20e106a82a414009904381e00e0018), (91,0xf907083541520a004c821c10007802080a4030011), (96,0x2900c803c81a00ae0500278124052019), (100,0xe106a82a4140099048021c10007802080a4030011), (129,0x3fc1f20f0070835419a0b0053028013c09c04c824812008e04501c00d006002800e006e0300148044010005), (134,0x1f00cc03c012408a005), (135,0x7f03e01c20d506402d01520a004c824411008704202000f006802481040520180088030010005), (139,0x26812805a01a007e03c01c00dc06a0300148090028008), (141,0x3e41e00e106a82a413208703e01e00e0018), (142,0xf0076037019a0c404601c009c04c), (145,0x3fc1f20f007403841b00d506482e01680a004201e00e006002480f007002400a0030010005), (160,0x15606b01fc0ec05b02c015c08c016), (196,0x6002d810007f02b810407803801b80c004c016), (198,0x17e07f037c10007f03e81b80b603e), (209,0x1f00ce03c0144092011), (224,0x3e01b00c005b0280132094044021c10007f03c010407803801b80c004c018), (226,0xff07882f815e0a602780b802200f), (231,0x1fe0f807403841600a604701e00e002e), (234,0xa082400a004f0178044018008), (253,0x1fc0f803c010407e037), (254,0x5001fc0f806002000f004101e00e006e030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x107a807fc077c1f720e8b00d78251a00b3000b0064802dc04da103b01e38361c1202004b037e83ecc00b202c5016680bdc054e074f03ab807040c2a0641031c81c341d4a016f053c8085c043200e9006d8035c0c0608390213818dc028e081d008080e2c06c200ff008f40706078e026d002c80b34055202a7016280bdc0f6a00c9005b840ec1ef60901002581ce40dfa000107d9808d41c52026b007e80964097607fd00e08096e0722044c811ac002c0dfa025b011a80f34097607fd012f8205c089a0b6b01c583dd420f200fd0149c08740d1d0235837e807b40e1a00fd034d81a3c03be0b4500fa805bc042202130451840a400dd01ed837e818ac1f4e062900698085c052500fd8386807cc01a60d4904d9803a200b3000b0064802dc04da103b07bd80f1c1b0e0901002581d240e7206a903a181d140e8e0fb3014b80a7401fa0615070a819040d82005901e6812ec04be00fb017b81024081e0b1f044e80a7c0c72099700b78396c1e3a017580f3821f201f707fd025d80f3404da03c70480840ec0c2a07b507bd81ce4000208170226818d407160391007b83aac128e0ee300ba83ee4056e0638802cc18540e1a062f02f181bf40c7e01df07dc8026c042600f301158251c00de020b0074803ec0e4201ed006b808d400b20225012ac1cac12e500fd814e80324016e026d081d81bf41f6603c7007e81364072202d1012a838a404d60d53038680b4e03be0d488168c0f3411950255836080e4409b2000b03da80324016e026d081d83dec078e0d8704808012c0e92073903a1800041f660259012a80a9c105e09f301e58134c0ffe0765017b80ffc06de045101e981344117900fd814e80a5c019200b70136840ec0e92074303a281d1c0dfa0fb3007e838a404d6070d06a48077c03ce0d5301e6812ec0382087d017b81024081e0b1f0160c0a7c132d026b839c81d0c0e8a0e6a80e0c38a401a6000b03da80324016e026d081d83dec078e0901002581ce40e860745037e800041f6608170818832f402960d7500248070404d60d5301e681ff4056f027501fe409ae01a6071103998352401d2096100ef81afc1cd101c180248034c03e6000b03da81bf400020fb301e380964079a0d7906d182b4c07fa0a3301c583dd40e1a0d4900748077c17a60241043e82a1c0abe0238807ec0a74052e000b0064802dc04da103b07bd80f1c1202004b03a481ce40e86074503a381bf41f6600fd017b81024081e0417058f82274053e025904cb80f34097607fd057f8097c03820db100248340a04bf015301c980fe201fb06c1014e80a5c001607b50064802dc04da103b07bd80f1c1b0e0901002581ce40dfa000107d98096c04be04bb01cc809540ffe0451007e809ac052b062b03148034c052707110074409ae0796000b07bd81d0c0e8a06fd03868414401d20de508298035401a609e501ff824340d0e0c9900a381e4c04c70ff50183403f6079606c1000583dec0e92073903a18090401da00f304a28414c01fa00f701ff82434101e03d301ee81fcc06c6054704c7818ac1f72069a812fc3ecc0002073901368012c078e0901081d83dec016e00c903da80a7404b606c1014b8002c1b0e0817012a80f340ffa0b6b02268097c0726038b03608002c1ef60739037e8098c0c56061f03108034c01ee00e904a782534129208eb0094c1bd402510263800583dec0e860745037e81c3420a200e906f28414c01aa09e501fe83fd416ca0c98812fc0f340d82000b0136840ec1ef6073901e3803b401e609450829803dc07fa061f07dc809d204ab06fd012f8098c01a6025500744098e0c56067d034d803dc04c3094707dc4097e042e0945007b8187c0cf60ef9033e4096e001606fd012c812ec0ffa0817022680e2c072601c0812cc1bf4039a023b811d809560e1a024d8388818a2047700e90069818ac0d360ed70347407060d8201c103868188c0463061f010ec05bc1b4d01cd810b803cc168a0fa707dc81a32038303650069803a4042e094505a2806be01ee06748064c02dc04da103b01e38361c1202004b03a481d0c0e8a0747037e800041f660327023382dfc12060b1f044e80a740e9e029f03ab803240c4a065b02fb82b540c760693038683ee40d3e00f3034e82d5c01d20de504918010c01a6060f049083b240d2a07b104d88249c0f260a8a8064c0c9c1ef6026d000080f1c0f6a04bd020a82e9c0f4e079105b58113408a6038b01c9815a4021e01af00d380322035f06690333818cc1dc20b6900c783d6a01930001046d840c409be056507bd81ce40d52074303a281d1c0dfa0fb30005806bc0e2200c9065e838541c52073300698238401d20d750120825840086003d054381afc034b06e506c840326001600c9031a818e402de0eaa8064c1c4400160db10021800f40191010f83a481d1c083e0e9d04de403260d4206a3035281c440dfa03650069803a401e2024104a2801bc150e00fb002ac015418c500b78136840ec1ef603c704808012c0e92073903a181d140e8e06fd000083ecc019207b3026c802dc0d2205a5031e8189c173603910386831fc150a0933036080694021e00630039806f403820699025b8231413d20c13072280f440df60611033c8225c02620de480e0c16940e72074303a281d240e8e0b9b063f824cc0c7a00d3007482514053a01c080dec03dc099a067900dbc1ffc171101a5805b816940e72074303a281d240e8e0b9b063f824cc0d820a850064800040d2203910136840ec0c4e03c70480818f409b207b307bd81bf41f66066d00d483dfc057e04170512819e40eae075301a380cfc0d0602cd044681a2c0286029d01d281eb4128a094b01ff8233416ae04d7026d80066003208348087c02dc0b4a073903a181d140e92074705cd831fc12660a850064800040d220391026c80f1c099e010f025b8231417da0e4501fd80f3407a20683033c80f640d2e01430399803dc0d160bcf044b4043e019204cf005b816940e72074303a281d240e8e0b9b063f824cc0d820a850136840ec021d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc9002c81b0404b2000b039c83ecc052e0235015b8187c01ee094d04a18414c181a0fa6815bc1b0400160f7b039c81bf40e1a105108298390c181a00fe812cc12dc001606fd07d980f1c0796038507228097c0806053d082980f7c07b2105107ba408d60d82000b03da809b420760f7b01e38361c1202004b039c81bf41f66023503148187c0e22014b007b81ccc20b50235836080164096e000b0064802dc04da103b07bd80f1c1b0e0901002581ce40dfa0fb303868414420a60bed00d780a9c11aa03d901d083014151a039300e0819ec0d0a00f7053383aa2038301df07dc83a2c04260a2301e2406be0dfa000b07bd841440e1a06c1039c8073401d20de5006a803fc0cf6061300a58051e084a) (ReplayFast.packedGroup 0 0x11ac012c078e0901081d83dec016e))))
def a14 : List (Nat × Nat) := [(12,0x5381de0c704881b80bc057028013c042011), (42,0x3f81f40f606402100dc052027011007803800a), (44,0x3f81e20e106a82a414009904382000d004902080a4030011), (91,0x7083541520a004c821c10007802080a4030011), (100,0x7c83841aa0a9050026410e08002080a4030011), (125,0x7e83c41d00e106a82a414009904381e40d005002480d805201800a0030010005), (126,0x1f00c005b02000fe079034010407003701a80c002c015), (127,0x7c03581980b404202000fa079034012407803801b80d405202400a0030010005), (135,0x4001fe0f907883bc1d00e406c0354170087), (148,0xa603300a004d025011007a00c), (163,0x11007f83c417c0af053021c0a00300170044018008), (186,0x8003f41f40dc03e01e40ea035), (210,0xfe07d03d810805601e00e002800c004), (215,0x3fc1f80f807883581980c005b02d014c08704001e40d004902080e006e0350148050022005), (219,0x3c41c20d5066831012204c), (222,0x7c03c41c20d505482440f004902280a4022005), (224,0x3fc1f00de06c035c1a40b404b02000fa07903400f007003701a80a4048014), (230,0x2820fc07c035816c0b404001e40d004901c00dc052014), (246,0x3f81f80f806b030016c0b404001a009204101c00dc068029), (270,0x7c0320100079034015c09a04901c00dc022005), (280,0x1f00cc06402d0100079034015c09203801b80d0022005), (282,0x3c41c20d50548280132095044021c100068024810406e02900c0050022005), (285,0xa003f81f80f806b030016808003c81a008203801b80c0048014), (294,0xfc05a010407a034), (298,0x9381f40e406d0330190084022), (300,0x3fc1f00f1070835419a0b605a02a414009904001e40d004902080e006e029012005002200c), (301,0x8003c41d80e807082c0122070), (303,0x10007883841b80d80500144092011), (304,0x5a02100fa07902200d405202400a0030010005), (305,0x11005f02c015e0aa053021c0a00300170044018008), (309,0x5a021c068004), (329,0x1fc0f806b032010007e03c81a009a04901c00dc022005), (330,0x5001fc0fc06002d010004101c00dc068030), (347,0x1fe0fd07c03c41c20d806a83301800b4054828013808704001e40d004902080e006e0350148050022005), (352,0x7e83ec1cc0e4061028813809904b8248114087), (360,0x7e83c41c20d806a8340140060), (361,0x7c030010007f03e81e40d004101e00dc06a030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3077f40d860f6a038b020b827a2047707fd025d80f3404d6073903a181d140b2e0669049983a2c18fe01df076a81f141e360e43077f8084c13b50179807d809b420760003013581c3400b20f7b002581ce40e860745037e83ecc078e023b071480a9c068e00d301668165c01d202970499803cc18fe0eff078d403ee04da103b0001809ac0e1a005903da80324016e0f7b01e38361c0096073903a181d140dfa000107d98354c03be0d490714812dc01f6029d016280b3405ee02a703a781d5c102e0f7f0818832f406d60668807dc09ac0e1a06fd06a98077c1a920e29025b83dec0e72074303a280f1c1d160f1d07dc803cc04560b570074801240086003d00658391420620cbd03998304412c60a8f00bc81afc18f90003802c802dc04da103b07bd80f1c12020739037e83ecc000606c1007d818540c660f7f01c580afc0eae033f016680a74128a0947057583ee4009201c18168818fa01f7005903da80324016e026d081d83dec0096074903a181d140e8e06fd000080f1c01f604b700e080f340ffa0361017b8105c16fe0407030e80a7415fe0175044e83a2c0cd1036183fe83604096e00030443811340716039301c88199c0682060680e0c03ec096e0003002c81ed4019200b70136840ec1ef6004b03a481d0c0e8a0747000083ecc078e036101538227407b20347016680bdc0c3a066f014e8205c0e1a01df00e081994045203a105dc8235206c300fb025b81b0400b207b50064802dc04da103b07bd80f1c1b0e004b037e800041f660361014e80b14059a02f703a781d5c102e0f7f030e819a40cde066503868077c06d70733080740d8601f604b703608000c00b207b50064802dc04da103b07bd80f1c1202004b039c81bf400020fb301b0818740c52038b015f8105c1826033f01b1c25141f6d03618360809b42076073901e381c3406c20f7f01c580afc0eae033f016682514074a0da305ab40d860cd20ed70337403ee0006005903da80324016e026d081d83dec078e0901002581d240e86074503a381bf400020fb3007f803ec054e089d016680bdc052e0347030e819c41e2e070d082883524079a04bb03fe83b54102e044d03df8199407220c9905c580ff2068f034707bf403ee1f6606fd01368012c016e00c9002c803fc0d82000303da840ec1ef603c7048081ce4000200fb025d81ff40476061d01adc0e2c06b304170226408ee097603cd002c81ed4019200b701368012c0e92074303a281d1c0dfa000107d981c34039a02f702048103c082e0903058f819c4053e0d49011ac265c02eb01df00ba407360ffa04bb06bc82dac089a038b0338819a40cce01f30069828cc031e0a18807fc09b4207603c7048080a74059a02a903ab83dfc0ce200fd030e403ee047600f304a283b84067e02be802cc1ed4019200b70136840ec1ef603c704808012c0e7206a903a181d140e8e06fd00008002c00b204b7007f8178c0c5e0589007d8385412660c71036880f3c12060297063f8097c05ee02cd048c8205c054e0a970818818e402de01cd06c081ff4110e08b7031b827a40c06076301c582fba039b0615031f83c740e660add0630403ee04da03c70480840ec01fe0615002c812dc001607b5005b83dec0e92073903a181d140e8e0001036080734054e089d016680bdc053a0817031a8052c01ee00fb04a383ee40c7d01cd813680f1c1202103b007f818540e1a0059025b8002c0f6a00c9005b83dec0096074303a281bf40002063900b78073405ee0b7f048182c7c053a029f072d83c7403ce09f5031f407360c7206c1025b8205c0c6a014b00e6836040ffa0887031b827a40c06038b01c882fba039b0635007b8052c0c72016f030a818fc03be0f0b075880e2c046900ff802c812dc0f6a00c9005b809b42076004b039c81d0c0e8a000107d980f1c01fe026b038680734053a02c5016680bdc054e08170818832f40296035906c081ff4067a09e881acc1d140e860739025b8205c197a014b0818809ac0e1a000b07bd81d241aa601df039982b7404520bb9071180d32045306fd0114808cc045a035780378082c014f00a7007440d3617da014b025b8205c118a038b019e81fec11de0efa819ec0e44071604b70005822c408a60e2d0196819fc1f0a060c8196c2d1417fa02d5810b837940c1501cd8136840ec01fe026b038680164096e000b03da802dc1ef6004b03a481ce40e86074503a381bf400020fb301e384144039a02a7044e80b3405ee0297040b80b5420620cbd06a98414c03be0fb903998226c04560e2280e6c3ecc0dfa026d081d803fc04d6000b002583dec20a2070d002c812dc0f6a00c9005b80f1c1202000100e680f340ffa032d048181f1405ee0ed504588024c1d16060d0199c03cc1bc9032d81e380164096e03cd012f81ed400020d81007f8002c019200b701368012c0e92073903a181d140e8e02d5017b8105c163e029f078882ff4063f059f0182c3a6c197502d583da812dc0ffa09bb01e681d240e86074503a38205c1af21031020f8414c135e0c0904498128c056f07bf024e4073604d6070d07bd81bf41aa601cd00ef83ee401d2009b0109801bc035f00a70105403fe00b204b703da80324016e026d081d80f1c1b0e0901002581bf400020fb3007f80a740d6202c5016680bdc054e074f015b80f341b0207fd012f806bc13d102b783da812dc102e06fd015b818a40c3e0fa7031180874042e038b060983eda056f07b5025b8205c001606fd03868054c17da02b70346819ec0d0a0b4500b78040402960219008f4054e09b2004900a9836c2056f04b7040b82fb4046a039300d7408d603be04b70462838dc07a20e230119808bc112e0c8e80d7c12dc102e000b01c580e4420f2021d033f80d04145a060c807fc1b0400b204b7000581ed4019200b70136840ec1ef603c706c38240400960739037e800041f660259011a80b14059a02f7015380b540e1a105100d7803fc20a603cd03fe80adc1af20c0903e280b660946049a816ac187c1efa0fa6811ac09b40469) (ReplayFast.packedGroup 3 0x477073305e8803a41bca09630547808940086003d0065815ca02f306fd007d80afc067e094704a280a540dfa070d07dc803a401ff00d3034d403ee0c3a0671077081c3400b300d304d34000e04da03c7048081ce40e86074503a380164000600fb0319838541efe02970518403ee04da103b0001809ac0e1a005903da80324016e004b035481bf400020fb301e3803ec0ffa0179014e803fc058a02cd01b080bdc054e029f02f78165c0caa0887033483c7c18e206070368831841bca021706a1405e601f607fd0136840ec0006026b038680164019200b707bd8012c0e72074303a281bf400020fb301e3805e406c20597011d824cc054e0c0d063f80b340092029705d583c6c06d7))
def a15 : List (Nat × Nat) := [(1,0xf107083541520a004c821c10006802080a4030011), (44,0x13506002000fe04101e00e006e030), (83,0x2800c004001dc08203c01c00dc060027), (125,0x3f81f80c806002d816808003c812008203801b80c0048014), (127,0x1fc0fc03e010407e037), (169,0x708300152080030812408203c01b80a4022005), (186,0x4001fa0fa06e01e40ea035), (188,0x7f03f01e20e106c03541800b605a02a411008404001e409004101c00dc05202400a0030010005), (215,0x2f00f804001e40e806801f80e006e027), (224,0x1e20e106c03541a00b605001f00c0036), (230,0xfe07e83c41d00e106b030016008003c81c009004101e00e006e030), (276,0x2fa0f806002000f2074034010407803801b80a4048008), (282,0x2000fd07303901b80c2051027813809204501e40ea035), (285,0x5f028013507e030010007d03a013408203c01c00dc060024011004401800a), (347,0x4001fa0fa07a03b01b80bb), (362,0x2f20ce06002b810004e02080f0070037), (364,0x10007f83f41de0ec06f837017807c), (386,0x3581840a204f027012408a0420158014004), (399,0x1ac0c2051027813809204502100ac004), (406,0x7c03381900c005702000f206802b814009204101e00e006e008), (409,0x9a830010004101e00e006e02f), (414,0x7f83e01e20ec07403841ac0d1067030016008003c81c00d0050024810407803801b80a402200c), (419,0xf107083601ae0c9054822010e048), (422,0xff07e03e01e20e807083701b00d606a83081800b4058028012808404001e40e807003401800a804d024810407803801b80a402200c), (427,0x1780a004a01f00c004001e40e806802080f007003701800a4048008), (428,0x8003c41d80d006482c0152070), (429,0x8003c41d80e106482c0152070), (432,0x3fc1e20ec0708324152070), (433,0x6002d81680ae04202000fa04401a00c005202400a0030010005), (437,0xa082d007603801b80d4048014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc16804ec053c079a00010001809b40122066b00d4819dc0cb60749056a81a7c0d3a092304908249c0b46073903a181d140e8e0ca7063f824cc0d820a85081d818940e1a03c70480818ec0bee00b707bd8361c009606fd07d98027400e60b4f06628057416ae00e906f280124008600d500698183c0d2a07b10259830241d9603e5014b820941d66017503c98024c060e009907fa405760002026d0335806a40cee03c7003982d3c198a068101e68168c0e72074303a281d240e8e0ca7063f824cc0d820a85081d818940e1a0901031d817dc1ef6004b037e803b401e6016b04a28024c1dfe0b1700ae807fc03ce020104fe8063c1562035d01d581a24003a0b1101a580a5c0dbe004306fd80586030e015b80ad8059a013b014f01e6800040006065b03a482b540d3e069d049182484124e026d081d818940e1a03c70480818ec0bee00c9005b83dec1b0e004b03a181d140e8e06fd07d98027416ae00e906f280124008600d3030781a540f6204b30606830241d96068901f280a5c1d1600a58412805d2013b0fb3037e80004000605a303a181d140e9207470653831fc150a026d0025840ec1ef603c70480818ec0c4a105100a780f340122066b039c824cc0d82070d0064802dc01e20241010b803cc02d6094500378024c1f720097077f82c5c02ba004d004e80294014601e704fe808140756029700c781a2402c209db011cc12cc1812021585fb821f2031f026d03a481d0c0e8a0747044e80bdc11d1016180008000c0d2a060f03d88168c0e72074303a281d240e8e0ca7063f824cc162e026d0048819ac03520677054280f1c1202063b06c381bf41f66068900b080bdc163e074f014f81d5c1372035f059280df4147a018f0340405860d1205a3039c81d0c0e8a074903a38329c18fe0933058b819ac0d8205f701e382d3c1e1a0ab10340833140696001d05888063c02c206df00218056c1bf5014f80008000c04da00910335806a40cee065b03a482b540d3e069d049182484124e05a3039c81d0c0e8a07470653831fc126606c1081d818940e1a03c70480818ec0bee00c9005b83dec1b0e004b037e83ecc0d2601df047b8062c053a0023016280b34135602ef017b81d3c053e02a903ab81a2416020b4f00fa8053c071a0681010a8018c047601890074837940d2a060f0765826c40f260856810ac196c0e920ad5034f81a741246092104938168c0e72074303a281d1c194e0c7f049982a140bee06fd01e3808a4141a034107118085c1ffe060e80c5c077c0e1a06fd07dc8291401e6022b04b1805ec02fe0b5700748379402fb02250377802be0e06003d021a4024600020003032d81d2415aa069f034e8248c1242092702d181ce40e86074503a38329c18fe09330542809b420760625038680f1c1202063b02fb80324016e0d87002583ecc034e017d00ef81a4c079a018b014e8008c012202c5016680bbc054e02a9034482d1403ea0215010b802bc03e70de500f1c3b2c0c1d018b80008000c016e026d081d81894078e0fb30025803241202063b02d181d0c0e8a074903a38329c18fe0a8500be8077c0d260739049981c3402a601a7036083dec03160c0d07f981a240cee0f7d05a24062e1f6606fd005b8069c0002000302d181d0c0e8a074903a38329c18fe0a8501368012c20760f7b01e3824040c76062508288032402fa01df034980f3403ca01e300f381ce41266070d00a981b040bee0d87034a807cc01a600e9007880904042e00f304a2801bc168a0205077f82c5c01ee0113002681a2413fa03ab033b8183c054e089d01ce80a5c121a080105c481ec41fea02eb017b81a04080a0db104338010c007a034f06fd81f9c0316079504e58263a02fb01a7031281c341ef606fd00368024c012a029d016680a9c0d120b4500fa805bc042208a30045c027400dd006d837e8026c042600f301ab4000e016e026d081d83dec078e0901039c81d0c0e8a0747037e83ecc0006006d00d38022c0c2a063300d483dfc071602bf081881d5c067e02cd014b80a74074a0e1504a3825141f720aeb031f805e609760da28045c000c00e600b700d3801b400c607b50136840ec009606fd000083ecc078e0179013581c34011603cd025d81ff404720817022682dac11620361081880e4c0722038103334022e04da103b00bc809ac0e1a00030039802dc034e006303da83dec078e0d8704808012c0e72074303a281bf400020fb306a98077c011601a907bf80e2c057e1031065e81d5c0ea60733016680a74074a0fb90522803cc12c6017d0074837940dde08c5006a803ee060e09e48045c09ac1aa601df038681d240e7206a903a181d140e8e03c702f78165c0caa09290499831fc123200fb025b8205c20620cbd039980e0c1dc20095014e8022c059a0f1b015380a7c0552076d036880f3c0cd20a8b0800807d4138503838079808ac12c600e906f2808940dde070303938319a01f7026b0386838a401f600d3014e803a4059a00f5080e405e600060073005b8069c00da006303da809b42076004b037e800041f6603c70360805e4079a04bb03fe8113416d6038b01c980e440cce061d0386808e4110e038183038033c00260d76811cc12ec102e07fd022680e2c0cca039106bc807340ce201f30069828cc01d202410076808e41716036f81ee80ff202f306c1035081a8c0d4a00030039802dc034e006303da809b420760f7b01e38361c1202004b03a481d140dfa000107d9805e4053a02cd015380a7c0552075707bf818741252066f033481c34004601df00fa806240ce204b7040b819940e66023b007483794200200d5030380f24079e029582128204a047700f5011682584015a0a8f011281bbc0e0600d10067810d202f306c10001801cc016e01a7003681ed404da103b07bd80f1c1202004b039c81bf400020fb300bc812dc102e023b07bf80e2c057e036103ab81d4c067e07ad016682514129a0ccf01d2823141b460b8b05d58187a047706c1035081a8c0c3a066f0770819940e1a01df0079808ac0475) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x167816680aa40cb60749056a81a7c0d3a092304908249c0b46073903a181d140e8e0ca7063f824cc0d82063b02fb803d401da00ad07ae8078a02bb02cd015481d3c0b46073903a181d140e9207470653831fc12660023032d82b540d3e069d049182484124e0a850386818ec0bee06fd007e80d040d2a060f0259826c41d96079d03cc803a41daa) (ReplayFast.packedGroup 0 0xaec261403ea0681066280e3402ba006300b3807cc01d1))))
def a16 : List (Nat × Nat) := [(1,0x7883841aa0a9050026410e08002080a4030011), (54,0x26a0f806002000f2074034010407803801b80a4048008), (69,0x25006801f80e006e03301800a4048008), (72,0x7083541520a004c821c10004902080a4030011), (78,0x7083541520a004c821c1000410148060028011), (82,0x4001fe0fd06e027813809204501e40ea035), (87,0x5501ec0b404101f80b8056022010807002200a), (125,0x1fc0be05802a814c08e02080fc06e02e), (167,0x7e03841aa0a9050026410e08002080a4030011), (173,0x15606b034c0ec05e02d81600ae046), (174,0xcc00fd07c03c01d00e106e03601aa0ce06483181800b605802a414c0a2050026412808804382000f207002b813409004101e00e006e03501800a404401c00c0054022008), (176,0x15606b034c0ec05b02c015c09e046), (188,0x1fa0f107083701b00d004c8104042011), (190,0x17c07e02000fa074036016808203f01e00b8056022010807002200a), (197,0x3f01800b404001f40f206c026810407003701a80a404802200a004401800a), (266,0x4001fe0fd07a03841be0dc04e024811407c), (284,0xff07e83d01c20dc06c035414009c04902280f8060), (285,0xa083f016c08003e81d80e806c02080f0070037018009804802200e005801800a), (330,0x3fc1e20da05f02c015e0a604f027012402e), (439,0x8003841b80d806b82800c005f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef012c80c94035a0e3901b181a3406ae0d0b057d40d8e008e0b45010b8086415f60899034d80d7e17da068481abc1a3c041e0674812cc3de40c56020f825b8391201df0047039c81d0c0e8a0bab0010803b41c520ae1025b839141979003980b88000c008e000901368012c0dfa0fb301e380d5c007200ef019280a6c1a8e0e39015481d5c1efe0d5f043c8398201df00090264809b40e7203c707bd8187404d602bf020b8227c169e06c1027a8187c0c42094d0588400e60006017102898011c0012026d002581bf41f66017700d380964064a029b00d68351c1c7202a9001c803bc041e0afb01aec2d140d19025980b88000c02ee0fb300238144c034e0ba5027c80d5c09e204c901368012c1ef6026b07bc818ac0d82025881abc000c02e205130023800240992050901368012c0dfa0fb301e381b9c09de0bab0077803c4042e00ed007983ee40696034f06a98006e097602d1072280e4c2062001a81a7c03b4001204c90284809b40e7203c7036082514003604f501c980afc05a2066e81a5c05dc034e0039015ac2e34040901718001813c40f6a026d00b880a74056a011501a58189c0cda078d01928351c082e0b6081a5c09b4078e032700e880b3c0c3a02eb83ab83dfa022b029d00018011c0e92073903a181d140e8e06fd07d982bac004200ed008a81ed4001204c9013681d240e8e000101e380c9c097a0415046d807cc1c7202cf0242840c408ae045f03aa8144400360a4d023f82e9c072607a7054440ad602e20003027881ed4008e000902648142404da004b03a481ce40e86074503a381bf400020fb301e38063c054e01d107f081e34064a0d4702d282e6c204a075503a780a7c18fe08cf050e824cc01e200ed003981ba415c20aef0037819e40d06004d072282fb40c22043f05bd40a9e09f200470264800041f66062701358236c0506061f03148052c1b65018f8023800240e92073903a181d140e8e06fd05758008401da0ae100c7405c6000604f1013680f1c02e202a70192813bc1a8e01d103ab83e22054f00030284809b4009603c700ff8189c0c3a0241825e8080603e6038b015f80e8c07f101ff87bd8011c0012026d03a481ce40e86074503a381bf41f6603c7038682bac01e600930287807cc0b4a0b9b0336831fc057e0417044f824cc09ea103104a2407ce064e04bd020a8120a02e3000302788011c001204c901368012c00020fb300f981e34064a029b0277806b41a8e0e3900e8840940552068b0467805c41cc101f38023800240e92073903a181d140e8e0f7b00f18189c04d608db06bd8187a03c70047000481bf40e1a0aeb0076803cc15c2009700518063e197a08db008ac169402270b9b065d4028e01e200ef0023800240dfa06c106d88251402260115001c8001e0146006e8001c09b40096000107d980f1c1202103b07bd8000c000e063b030a816ec1ba60dff0431805ac0c6a074f0364812ec097a02cd031f818f4053a014e8003c000c04da103b07bd8012c0e92073903a181d140e8e000107d980f1c000e062502d18329c0b960c7f03d98374c18020933033b81a04000a03270348802441cf60aaf00d3802dc053a02cd015381d3c0d12083701c682ff2016f00f7036281c340dfa00b68048c00040b9602b50335400160002026d02e58374c0cee05a3039c81d0c0e8a074903a38329c18fe0933036281ecc20760f7b07d980f1c16fe0903044e828d40962029d052b81a24072a038d003980012000f00030136840ec078e0901002581bf400020fb303da80274012204bb00b5816e40e1a018700d38119c000e029d016280b3405ee02a701548172401fa0b4502e88085c110e0de502db4001e078e0fb3000081d1c0e8a074303a4809b400960003004e802440976016b081d816e40e1a018702338078c0ffa03cd07bd8001c031d01e380d381ed40dfa0213007982d1401d20de502e48034c0b6e089d02e880bdc110d018f83a3816cc0e8a0579039c81d0c12660c65048d824e4123a091f02dc816fc0e920093077f83b540f8a07bf078c838cc125a07750366825f2000f0001000180274012204bb00b58061c08ce01a70136840ec0b72070d03fe80f340f6a0f7b002581ce40dfa0fb301e38001c01920ed503e28112c05ee081702e2803dc0d8a00b784a2802dc01d1018780478173202d707b5013681d240e86074503a380004078e0391051a80bdc138d009d813680f1c14ba0297016681d3c0eae0dff07bf8170a012300910001809b4207603c706c382404009606fd07d98069c013a029d016280b34064e02a703a780aa41bfe05b902e7817240e1a00fd00ef82d1403ea016f02e88085c11460de5006a828a2013b00030136840ec1ef603c7048081d240e72074303a281d1c0dfa0fb3004e816e40c52026b06e980e4410c60007030f82b0c0d9200f701b140276012200030136840ec1ef6004b039c81d0c0e8a06fd000083ecc0e1a009d06a98077c1f7200f3011582d5c01d20de503708032c01a60e2900ae832f40e660bb900a782a3c0d76016783638314a02bb07b506e9835f40b6d014f87dc808ac0dfa073305dc8147a013b070d00488069c0006026d081d83dec00960749039c81d0c0e8a0747037e83ecc000e009d00748053c0d8a00b680a7c02440006026d081d83dec0096000107d98045c03be00c901938105411b604b102e24045e0b9e0dd3033d403260e1a006d0049402de000e00f705bb8251c022d009d8078803cc00de0fb900268173c175e06128048c000c04da103b07bd8012c0e92073903a181d140e8e000107d980f1c011e069702e6816941736071106e980e441bfe0863063f819e411f60ac303a781b2412660a57030880b34000e00f706f280a74128900038136840ec078e0d8704808012c0e92073903a181d140e8e06fd000083ecc016e00c90001818940cb605f702d182b54194e063b038681a7c18fe069d0542824cc124609210493802440cd601a9033b8053c079a009d014e8008c058a02cd04d580bbc05ee0757034482d3c02b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe3903aa81d5c143a0f7f00398357c0cd20217070940df60e860745030e82ad40b0a026b01c58105c169e0c7f036080b440c42062905a080d5e01da0afa807ac03bc000600390019805c40a2600470004813240a12026d002581ce40e860745037e83ecc078e0bab00108085c01da00f507bf80e2c082e089f03ac81d4c05a20cbd06a982c4403be08e306a8403d61f660003002381bf402e20bab00768085c01ea00390010803bc0066002f0289813c4001204c9028481ce40e86074501e380d5c00c60d570338812dc17da0e45033380d8e16220cbc81abc2e9411ce0e1303388354c181a06688077c000c00720033014e805c40a2600470004813240a12026d002581bf41f6603c7027c8069c174a) (ReplayFast.packedGroup 0 0xe061a8e))))
def a17 : List (Nat × Nat) := [(1,0x1c20d505482801320870400104052018), (2,0x3c01c20d505c02a414009904380a4030010), (3,0x25006801c00dc066030014809002e008), (13,0x4401fa0f107083601aa0a004c824010e0600180080022008), (28,0xf107083541520a004c821c10004101b80a4028011), (72,0x3c01c20d5054828013208702400a4030010), (78,0x3c41c20d505482801320870380120030010), (81,0x1410600240108080024810407803801b80cc05202400c8050022005), (91,0x6002d0108080034013409204101c00dc06a0290120050010005), (100,0x3e01800b404001e40e806802080e006e0350148090028008), (119,0xf107083541520a004c821c10004902080dc052011), (122,0xf107083541520a004c821c10004101b80d4052011), (137,0xf8061028812408a04201e0014004), (138,0x3c41c20d505b02a414009904382000f004101a80a402a011), (139,0x7e03841520a004401f0098010), (167,0xfc06002d014008003e81e409a04101c00d405202400c005002000c), (174,0x1fe0f107083341520a004401c005c010), (179,0x2800c005a02680e804201e00c004001a00a), (181,0x8003c41c20d5054828013209104380a4030010), (184,0xf107083541520a004c821c10007802080dc052011), (195,0x7883841aa0a9050026412008703c01c0030010), (199,0x7883841800a9048021c1000780380124082035014806402a011), (241,0x7883841840c005a02a4144092048022810808003c01c009204101c00dc06a0290120064028011), (249,0x7c83d01e20e106c02a4132078), (255,0xf107083541680a904c821c10007802401040700350148064028011), (256,0x2000f907883841b00d506482a414009904401e00c0048), (263,0x7f83c41c20d50668280132060), (288,0xf907883841b00d506482a414009904401e00c0048), (300,0x1e20e106a83201680a004c824010e07e03401800b004901a00a4032011), (339,0x7883841aa0b4054826410e08003c012408203701a00a4032011), (346,0x2f012807c02000f206802c00e006e030014809002e008), (373,0xf107083601920a904b822010e048), (421,0xbc04a02300f804001e409203801b80c00520240100064028008), (423,0x2820f107083541520a004c821c0f804801800a404802000c8050022005), (427,0x8883000fa07902080e0060020), (430,0x5e01f80f806b02000f80790340124070037), (431,0xff07e03c41c20d805001f00c004e), (433,0x880330124090045021009e0300100044010004), (446,0xf107083601aa0c005a02a4140090044021c0f206002401040700340180080022008), (448,0x7c03c41c20d806a83001700b505802a414009904a022010e08003c812007003701800a4040019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2506e980e441bfe08fb056180b440ea6027707bf83c7c0cca060703378008403be073307dc8291401e603d1045f8231401ae06708012c000c09de070d0373800040a120039001b800ec0a2607b501368012c0dfa0fb301e38170c1efe038b020b80d1c0eb207570168817240b9e017300ef80b2400c6002502dd80c8c05f602cf03d383b6406c20213041481742004b0173028981ed40dfa000107d9813c4004a01f506d6826a40ba200cf0609816da0077026d01e3800ec1bfe0bad03a983e22007703c702e6809040b850037801c8000c04da004b03a481d0c0e8a07470000813e4001a00a302e581ecc1ba60c01073d81a04006e062503c680c9405360d47071c81d54054a0689017d818ec03a2007305fe81a42006f0001033b8168c0e72074303a281d240e8e0ca7063f824cc01ee06c50374817dc0cb6000d027c81bf41f66070d02778008416a2094f04a3822fc15d60097004981c0400760041001b81cd41d5601a700ce806840d220dab014181ccc0d2500a38001813e40072050901368012c0e92074303a281d1c00020fb301e38028c02b201a7016e8374c07220dff04318381405a2074f036480454069f01a700bb800340e860745037e83dec156a058501358187c0c420629063f803dc027e0ab305c78049400630031057d40b7600060001001c805640a26026d002581bf41f6605b901bb80c94053605cf06a3838e40e22075503a780a940b9205bb07098085c117e0de502798034c1455020982128174202b303c700ac816e40b9a02058230807ca02b3026d06ff82eb40e9e0627008ac0c941a8d00a383da8000c001a04f9001c8142404da004b03a481d0c0e8a0747037e83ecc078e06e702778028c0a26017700d380b2403be015902e780454079a04bb03fe83b5402ea05bb01fe82b4c0f4607c503df81f4c064602dd064c81dec14ca0783066f8277a02b3074903a181d140e8e0dd301c88381405a20685008b804fc1e25011580ef8173c079a04bb03fe80b441daa03fd056980e4c0f8a07bf02e38326401df0bfd02e44028e000604ef038681b9c0f6a000d001c8142404da004b03a481ce40e86074503a381bf400020fb301e38028c01de0dd301c8837fc10c60bad056180b440ea2074f036481e940b4a063d05cd819e40c2206970191831fc0e6602cf0532824cc053a007305a8803dc1636096b0037801de00ee08be8077c1c340f6a026d03a481d1c078e05bb02e680c8c05ba02a505ca812f4082a01f3016781e9c0f22091102298115c120e083d0079816dc1bce08be8051c1c340dce00390001809b400960749039c81d0c0e8a0747000083ecc01460dd301c882b0c175a05a505cd819e40c220c7f06f282d44126500a38001813bc0e1a06e703da813e40072026d002581d240e72074503a381bf400020fb301e3816cc0b7e0ec702e682c4c064e04bd020a8236c03e60283034f82444090a05c5022b8117c0b9e0b2f0399823bc149a09250069822fc01e6022d05b18241c1c460f05071c81dbc1fcd00398001809b400960749039c81d0c0e8a0747037e800041f6603c7026480024008e003902d18329c18fe093303608028c0cd600ef031280c94053601ad06a3838e40d260757015281a240e2201d1031d8233c0d2201f5010b803b402e60205007ac21bc167d00ef83358168c0e72074303a281d240e8e0ca7063f824cc0d8206e90023800240dfa0aeb0010803b4128a0b41043782c5c117606808051c0004007205a3039c81d0c0e8a074903a38329c18fe093300018011c001204c90284809b40dfa0fb301e3813e401de051300bb8069c192e067701e58028c0c4a032500d68351c0d2608c7015281c4407120db1031d4028e0e1a00a28077c000c09f200390136800040d220327014181a4c0e2200a303128351c054a01d08051c00040072000302648011c0dfa000901368012c1f6608cf007682b840cee03cb02d181ce40e86074503a481d1c194e0c7f049982ab402b20aef034081b04161e00f3037481424078e04ef00108025c128a00a3058b803bc0c75003980018011c001204c90284809b4009606fd07d980f1c007200f5008a8082406fa032506a381d5c054a025987bf818ca041301150001803d40a2600390023800240992050901368012c0e72074303a281bf41f6603c7037381c3409de0bab010b803b401e6001b012c80a740066002106a983b7403be0073004a8082409da0511017083dfc113e0b4f03ab832f4059e0b110191818da05c307390319833d406460f14812cc14240992000900768006c01e604ef037383ee4069e0d52800dc0f1c003501158001803d40a2600390023813240a0a050901368012c0e8606fd07d980f1c09f201a7008a809640f1a0325014d8351c053e02a506fc834241412050f07e78241204b301a700bb8011c0e860745037e80f1c156a0585012c83de418fe03cb01c280ffc05a20629057d8085c01da02050577807c603e20980808ac03d4034e000300bb8144c007200470004813240a12026d002581bf41f6603c7037381c3409de0bab0164803c401da01df003782b8405c20115019180a94059e029d0248404560c6a063f025d8391201eb003903da81d240e8e000101e3803d4022a03950193812f4082a01f304bc8121408ae061d030a811e414820818808ac03d40006026d002580f1c09de01ff014e8045406460c14807ac00e40006004700048132404da06fd01e3803d4072a0327025e8105407060979014e830540c2903958136818f40c4e032301c7c0a941a8d0383839c80004064e04bd020a8236c12f21031030f83dec04d603818570805c601ee094c807ac00e4000600470004813240a12026d002581d240e72074303a281d1c0dfa000107d980f1c0dce070d027782bac031e00ed007982b840126050f00f9816940c7a0b9b033c831fc07960385049982bbc0d82068304a2832c409ea00ef873f8277a007307b500018011c001204c90284809b4009606fd07d980f1c02e20513001c80a7401de00f501be80c940701) (ReplayFast.packedGroup 2 0xca702e5819ac18fe04cb01c6824cc05ee0073020c820dc0dd2069103a981d3c10e20bc7016781894059203a500ef81034118d0025801b800e404da03c70012801041bfe075303a783dfc022a061c8020c09b4078e05b902e180c9405d60bc68012c000400060509001c800dc0076026d002581d240e86074503a381bf41f6603c7037381c3409de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6c1026080f1c04ba024b072281a640cf20bed00a5803dc0e66100703414000e04da004b03a481ce40e86074503a381bf400020fb301e38000c0a120039001b800940b46) (ReplayFast.packedGroup 0 0x6f0063034c803dc01be01f704a0802b2004b))))
def a18 : List (Nat × Nat) := [(1,0xe106a82a41400990438200082029), (13,0x2200fd07883841aa0a004c824010e0600180080022008), (18,0x3e01e20e106a82c014c0a004c824011c08404081f40f004902080f006002400a0044010005), (24,0x2800c004c81f40f204101c00c0032015), (27,0xfe07c02d815208404081e00d2057026812408203801b80a404801600a0030010005), (29,0x7883841aa0a9050026410e0780380180090010), (59,0x2800c0040010407803001780ac04e019), (119,0x1f00d60640240100079034014009e04901c00dc020008), (122,0x2200e106a832418c08803c81a40600290100044018008), (172,0x3c41c20d5054828013208703c01c0068010), (184,0x111042013409202400a0030010005), (248,0x70837c16807f03c81dc09c034), (258,0xf907883841b00d505a82a4132078), (260,0x1e20ef05782400fc010), (300,0xf1070836018c0b60548220090036), (368,0x7b03201640a904c821c090036), (423,0x7e03381980c806002d013208703c812408203801a00a403200c), (448,0x48021009a04901800900400140088030010005), (449,0xf907883841aa0a904c824010e07802480d00600290100050022008), (455,0xe106a82e016e0b50500264110087)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x301368012c0e860745000080f1c0016001b002081364099204e302678240420760ee5031d818940e1a0115012b8069c049e04df034981a54079a0c0d060480f9407f20ad3034480a440d02016f00fa82b8c103a0825008dc086402ea0206808ac000404da04c9081d818941dca04cf02d181ce40e86074503a481d1c194e0c7f049981b040dd2000b01e381a44064e0b7f058f82274053a074f0344834dc0cee00f7077183c9c00e6010384888024a00830001000d8168c0e72074303a281d240e8e0ca7063f824cc0d8206e900058000c04da004b01e38010404ae026501338069c049e0693077281a54079a01ad0233830341fe603f90569818940d120677067480d540d02016f007b813e40a76010104808047c0c76021904a4807d4053a104501034010600360003013680004078e06910193812fc008200eb82098189200830001000d8000c0d2204bf077280c9c0b46073903a181d140e9207470653831fc126606e901368012c0dfa03c70386841240082050902828011c09f20021072e83a8c05060b17007b802640d26067700498092c0796084f028783bb40d2a089b01ea80ec408de0fe48020c09b42092070d00008006c00060691025f83b94064e05a3039c81d0c0e8a074903a38329c18fe0933036081ba40016004b037e80f1c12020d87008d82dfc12060b1f012e8092c053a074f014f81a5401d60041020c8048a01d70001031d81a44064e06c10374834c40d0200eb017981ec41222060f07b882d8a01d703c7042783acc0002063b034880c9c02060073024182994090a045703d181e5c094204a70581401060cee08f70674803dc07a20abd00934006e00160003013681ce4000203c703da81304003604d9026480e44099e0e45081d80b4407f20a8d081883dec07a20041012b8069c049e0d53033d81a6c01ee014b01ec81a3402de0ee3055f80a740df602c5017b8113200830003026080f1c003604d901c880fe407a20e45081882a3405a204c900208133c0f6a000b013681d240e72074303a281d1c0002008f02d282e6c0cf20697063f8052c0e66024b049981a64037a03d9009381a2c02660abd042c80b3400e6074f069d811320037000302608002c04da06fd000d801040a120047027c8391401d6025700d3805dc1ef201ad0051403ae000604c1000d801040a120e45027c81ed40dfa0001007580c9c082a0283006f825e40c52024b004b403ae206204f9013681d240e72074303a281d1c17360627033c831fc0f1a032506a38052c0eaa0a650039816940d960932806fc1ed40e92074701e380c9c082a00b380f9802c618760484804bc0f1c0d320205031540106000604c103da8002c04da000101e3840ec1ef6026b03608008c04ae026500d38093c0c520e45031580f340ffa0c0d00568097c06c20097017b835e20047026d081d8023c0c4d001b800181304001606fd01e381b9c0046025701328069c049e0e4500208011c09f2017700128028c079a001b06068390c04be012103b780a5c04f604f507f34028e1c620d528020c000c09820023013283914049e01a7012b81ed40016026d002581bf4000203c704808010407160417016882a34089e0d53033d81a6c0c7e03df00a5810940d0a034103094010604da03c704808000c098200230132839142062024f00d38095c0dce07b5000580004008203cd03fe8097c07fa0ad3013a8025c05ee045300568028c1c5100ad81e680ff40ffa0e43025181f14130d00a3881881ce40e8a0641034381a3c1d9a036500b7807d40202019100b680a7411920162804bc1ce4078e0b7f048180a741c860365071440106078e0d87013682404000604c10011809941c8a103101278069c04ae06e703da8002c009606fd00008354c0cf6069b031f803dc02960bed034280d040c260425002080bdc116206fb046f83af41fea068d0031c04841039004182d481d240e8e0d3f039c83cf41d5d00238001813040e92073903a181d140e8e06fd001181424008e0e45001b8169417360679063f8052c00730933007b83972006f04f9002381b9c098207b5000581d240e720747037e800041f6603c701938105403e6028302428115c08be0a4d00128092c01be0d53033d82d4410350025881881ce41c52067d001080e02004707b50001809b40096000107d980f1c12020d870047800940a7a038b020b80b44004606968012c0004011e05a5039c81d0c0e8a074903a382e6c18fe0933013680f1c1202063d06c38000c098207b500058012c0dfa0fb3001b80bdc102e0679007b8008c0d2e03cd03fe82dac0d06002501fe8094c0092019500cc81a641b9e0887058581842004b0001004781ed40d2e07fd05b581a0c1af203cd040b819e4029605a5039c81d0c0e8a074903a382e6c18fe0933036080f1c1b0e000b0136809d40d16010100c88004c0c2208b10211810840d320cdd04d7821f40fa60ebf014f81e0c10cd0013800983d7403760ca48011c16940e72074303a281d240e8e0b9b063f824cc09820817033c803dc029606c1038681b9c001606fd01e3809740496069905f68008c059a029d04a680094003a0ff506784008e04ba03c7012581a6417da068302608205c0cf2073302d281ce40e86074503a481d1c17360c7f0499803dc029606c102fc819740c7a070d03738002c0dfa074f015480094039e002301a08033c009a0f5d00ce80684016600ed00958259c015a00b10075823fc0dd606ed039b8394a006f00010047819740e920917059781a7c0d3a092304908249c0b4a073903a181d140e8e0b9b063f824cc0d8205f9013680f1c1202063d06c381c340dce07b500058000c009606fd07d982dfc12060b1f014e81d3c053e0025034b800dc04a6004900ca8414c0d3200ed04ad8260c01d60ec903df82a2a006f0001004781bf40e720003000581ed40dce070d01e38361c0b4a074303a281d240e8e0b9b063f824cc16fe029d013682c7c0e9e0025034b822740d1602a9048181b041202063d02608012c1c8a0f490721800dc0cf1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6fd01e38142400120047072280fe409ea03d101d1807cc0cf20683008fc050c17650115826080f1c0cda0327020a8037c1fc606710125819ba008307b5013681d240e72074303a281d1c000203c70047816941736066d063f806a41efe038b015f8105c150a09330818819e40eae0345019f81134059a068303fe82af4074a0697050780fe20037) (ReplayFast.packedGroup 1 0x123800080f1c0cde06710090c02b41c860d79017b8240a00830003026081ed40036026d000080f1c022a0f7f01c580afc082e0345022681bec0242002380208008a0243))))
def a19 : List (Nat × Nat) := [(9,0x77833812005e028013c09a0460178044018008), (13,0x1c20d505482801320870248104052011), (17,0x2000f107083541520a004c821c0f007002400a4030011), (18,0xfe066024010e07e02480d40600240100064022008), (27,0xf907883841aa0cc054826412008704081e009204101a80a4032011), (28,0x5540480228108050026812406a030010006402200a), (32,0x7883841aa0a9050026412008703c0104052011), (49,0x11106401e40d0057028013c092008), (75,0xfe07883841aa0a904c81f80f0034), (81,0xfc066032012008703e01a00b00490180080022008), (86,0x8003fc1fa0f107783841b00d5050021c0f8060), (88,0x2000ff07c83d41e20e806c03541840b805802880f0070), (89,0x8003fc1f20f107403841b00d506102e01600a905102640f0070), (111,0x4001fe0f907883841aa0a904c821c0f0070), (117,0x8003e41e00e106c03541700a9050026411008703c01c0068029), (129,0x26810007c83a01c20d505c02d00f003c01c00d4048014), (138,0x7883841aa0c8054826410e08103c01c0090041), (141,0xa484001fa0fa07c03700f20760340160070035), (143,0x33012006c02e013c09a0440180080022008), (144,0x2000ff07e83c41c20d806a82c01520a004c822010e07c0380180052018), (145,0x10007883841aa0c805802a4140099044021c0fc07c0300120052018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44d01e88135c09b606fb03d381eb4111a075b000b80dcc0f060287017e82e9c19aa06790341839cc142a09eb004ec04f4112d0009800181bf4078e0009000a800ac05f202f507f18327a005703c701e68097c0ffa000b03da8000413160073040b8027416d603230193818f419aa05a502d382e740cf20683014c839cc18fe06c30166800ac1261001582d5817f40cc206970193802aa0013000b03da8000c0dfa000107d980f1c001202e70679809bc05f20273017a83ccc193e081704bc807cc19860e55005f8005400920b8b0067c03b416690015840b81c44198606c3048880f1c1fc6014b07b2825e41caa00bf037381ccc08be048506458002c0dfa00cf01658005419a60af70535832d41a2e0e1f043482ba41b920e230116825a401d20de50377803ae1ad20cfc800ac205c1986073300a581b0c0e2200eb06768048c1c46022d0113825a401d2001d07ae81bbc01b6001500724048e07fa08f503c080efc09520193047780fa4024307cf01d7403ae0e22037f046b8373415a6088b05468345c1c460427021480f8c03f2024704c6833f2019f0e55005f81b9c0e6606c3038881bf4078e029d01d38024c148a0ad30079802640456096300bd805fc19da0aeb007483d7402f900718381810d20013000b03da8000c0dfa000101e38262c00e60817003880024079a025f05698027406460327031e833540b4a05a705ce819e40d0602990739831fc0d8602cd0498813a40041009d81e380b141fc6004a8038c0f1c1316000b000181bf41f6600490048801c4064e0b35066a817ec0cbe05a70726819e20123000b000181bf41f6603c7001a80b1415d6029900768388200e702f7020a83e3200970299066a400261c8a03c704c58002c000606fd00048003406460327031e833540b4a05a705ce819e40d320299063f81b0c02960bed0166824c40d060e730015c00a4004300530008c003c1699000d81e38262c058a0b1f014c8328c19a601f3057b829ac074e0cb5068b800ac1b9100098722840ec078e098b03888002c0f6a0003037e83ecc00120323003880b94064e063d066a816940b4e0b9d0313819e401a60c7f037381b0c029607330074824c401da096105a5800740dde061100088003c1ae203028004c3914207603c704c581c4400160003037e83ecc006a02c50373802fc0532029d06518330c03e6091103618052c0e6603a700498291415a600f3004c808ac12c6017b00bf833b415d600e907ae808940dde06bf0372800f40e060005810f831d200070fb3000180034000a04bf064e400160002000900068172c0006026d01e3800140122066b02848132c071a041901fc81a44079a0e888002c0004001a000901368172c1ba6067702d181ce40e86074503a481d1c194e0c7f049981b140dd207b3060081a04000603c7073d82abc01ee0005012b80994034e024f034981a54079a01ad06068302407f20625034480f9c071a016f0080820741dc6016d014e80084059a09010154818ec007701f500b1400160002000d0004809b40b960dd3033b8168c0e72074303a281d240e8e0ca7063f824cc01ee0aaf03d9839ec0006004b01e381a44064e0005027c80a0c0d260711047b803ac003706c50374841240042094f04a383e3c024d000d80048000c04da074903a181d140e8e000101e381304001a009d0284800ec04ae024f00b980e2c082e02d104e78173a001b0003026081ed40012026d03a481d0c0e8a0747000080f1c0036025701328069c049e0e450039813e402ee000d006780e441bfe0e0504e3827ec11f602d103a7809dc0d0a02f707158354c059e013f037480a741d5500cf8039813e41c8a07b503a481ce4000203c702e28173c0ba203cd060683024015a0e4301ea835e4052e08f107f3401ce0f6a026d000080f1c02d605cf00908174200370003026081ed40012026d03a481ce40e86074503a380004078e0159000d81424001a0e45002080e441bfe0863070282eb4138e02d101fc81d3c0d9205a505cd819e40d0602f7034b80f44059e0c7f0399824cc01ee0abd05034010609f204c100008173401be028302e88092c0b9d001b8000805ac030d00098001809b400960749039c81d0c0e8a0747037e800041f6603c7000d800240b460ca70335831fc150a093303748010404ae026501338093c0d26069501e6806b4181a0c0906638225417ca03f9031280f5407ca0677034080e340e1a00730023800841cba0b11058b802641fce0093014b8029200e7001b0000800240cd6000300208099c078e0265012b81a4c079a03f901c68093c0d2a0be5034083ecc198e05a3039c81d0c0e8a074903a38329c18fe09330542809b4009606fd04808361c0c7600cf017b801cc05e60b1f01a081d3c033100cf802080004001203c7000180994049e0695012b81a4c181a06890136824040c7601f506c38006c0cd6026701e680fe4071a0be5034083ecc198e0c0902d181ce40e86074503a481d1c194e0c7f049981b04150a004b009180bbc032202cd03a780aa40332004d8067801341e0e0f5c80ccc0f1c181203e503a181d140c1e09b103cd81e4c032b0ae307594064607ca03cd03a481d0c0e8a074701e380a5c1126082503df821f40936045901d48347c15f9012381e680f1c080e0023043e401060002000902d181ce40e86074503a481d1c194e0c7f049981ba4150a001b03358000c04da06fd01e381a44064e04bf0813810640c4a0da905a78120c12220fe30386819dc0d020693012581a5415ee063b00118011c00420b63004c813241621002385bf82d1c163d0009800d8000c09820009026c813240046025701278048a00470001001140026000604c103da8006c04da06fd000080f1c0082025701328093c1c8a012300048011c02e60f7f01c580afc082e0345022680b4407f204f5034281bec0cf603d1008f405ce0f6a074903a3819bc0ce203cd03fe802b41c8609bb06bc81f14081e0c328091c09b4078e012307bf80e2c202a02be80a1c264c07f1012383da809b40245) (ReplayFast.packedGroup 3 0x3ec08940dde00810057401c60aee032703888031c00160003037e83ecc078e103b0048800d4058a0043001e81b9c03be0299014e8330c012606c300a581ccc01e600990097808ac12c6001d0627803a4044a06ef035f81b9400fa00708004c002c000606fd000083ecc00120509006281324008e00bf00768233c15d607110093804f6082a01228093c3f840d2d012381e380c9c12f20fe30314402fe1c8a07b501e382b840b360cc302f88175c0cae067906288166404de078f014c80c9c082a01f3024282e9c18fe02cf022b8117c063207ed057782934004e0dcd0339400260f6a0003000080f1c00120271026c80e4400e60e4501fc82a34089e))
def a20 : List (Nat × Nat) := [(1,0x7083541520a004c821c082029), (2,0x5501fc0fa07b02d00e805c02b011007803800a), (4,0x10007883841aa0a905002641000780248104052011), (6,0x4001e20e807083541700a9050026411008603f01e00c0018), (8,0x4802180a004f02300c004c0160088030010007), (10,0x1f80d806a82a414009904301f00f0018), (13,0xe106a83301520a004c822010808103e81b00a004d02200f00700350148064010005), (16,0x90043014009e04601b80c00520160088030010007), (17,0x7a83a01b00d506482e0140099044021c090018), (21,0x10007e83c41c20d5054828013209004402180f004901800a4030011), (29,0x15606b01e40bc05802b811806e016), (32,0x1e20e106a82a413209004382040f004902080a4032010), (37,0x1f00d504c825410c078), (38,0x16c09003b014009e04101c00dc05e02900b0044018008), (56,0xf907083541980a9050026412008804001f40f204902080a4030011), (57,0x7883a41b00d5054828013208804301e0052018), (62,0x2f80fc04001f40e806c02d010407e03c015809c04402100e004401e00a), (78,0xa783300d805c0268124088011), (95,0x22010007883841aa0a9050026412008603c01c00c00490180080022008), (103,0x8883000fa06102080e0060020), (117,0x1e20b0055023810c08402080fc06e02e), (144,0x6f83701b60d806a8310128054), (145,0x2000f907403841aa0a904c81f00f0034), (147,0x3e01aa0a904c81f00f0034), (158,0x2000f907883841aa0a904c81f00f0034), (161,0x8003841b00d5068031414009904b02200c0018), (202,0x2000ff07e83841b00d505d028013c0990490230114060)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a700638002c0dfa0093006482694042600f3004c805bc041600e907ae8345c08fa01e90778401c6078e03cd037e8002c018e0817066181c340ffa044d01c88033407fa0b6b067680e2c0dce014b03618069c196a0dbf05fe8032420a20d17076a83d7407b603d303df833f41aca0f4c802dc0f1c00060017065b80f341f6606fd000580024018e000103da8205c198605eb038681ff4089a0391006680ff4071601a700a5835e400860f4f05b5833b4158e005b003880c8c059a0cb505fe8345c1ea603b7023280eb2019b0049080d82e2a00e3029d014b80f1c13160009000b8000c196e07fd03da800041af2004305b5833b4089a039101c5817ac0dce0ac7040b8330c029606c301e68069c018e000b037e83ecc00b603230172832d41b7e0bfd0064841441a2e0ed507ae80f6c07a607bf067e835940ef5005b82f581c340dce01a7006381bf4163e00af03c083b5402ea07a303e98128c05f60cd3002d83afc00de02ab0157802d41aae0cb48021c0f34078e032702b28117416ba03fd02458125c0aea07d303f88127c007b080702c84005e0012000b000183ecc078e0711000b80bdc05f20415001a80b14207601df014c802ba002f071100048069c0f6a0003037e800041f6603c7040b800f404e204d901c88133c09be04e104c5840ec07f20a8d0227838dc089a012f01e780f440f4e07ad039d80a64111a0a1504cc8005c06e6078301438304c0086005d830f818d405a6067c8021c1cec0e2201a7006381bf4029608970098804cc045e00e9019d82ae420b9003d800081ed4102e071100048069c018e000b000181bf41f6603c700388017405ce0cf30137809cc05ea0f3306cc8330c0d86014b0399800f4079a055906888159c0bd60ad3006c81b9c03be0ced002183ee4053a02cb07b082ea400eb0eb107278419200870711037e803cc01320963007483d740dde05310072400f6000207b5040b8000c00ba026f066181ccc029603c7017a8322c1b320f330139833cc05ce007100048069c018e000b037e83ecc00fa0d070165801d41caa0d6100248010c007a00cd067780ab41a2e00f700eb828241a3203150178403de02de073300a581b0c0e220a0d072782cf4042e021b0119803dc01d20225038283152019b0d61002481ccc029606c3038881ed4078e0cb506b38033402e601d7070f8373419da017d0076803a41bca01e880bec32d4003a0f5d06c48359419f90173865a81c44078e0d4907118334c1b9208d507e240336045a02270074836240039007581e38017405ea0fb300018002c001201a7067983ccc04de000103da8205c1986014b003e80b2c0e6606c306458366404e6007103888031c0dfa06e700ef801d41ac204e502918010c007a00cd06778345c02de0a0d072782cf4042e021b01198257c01ee00e9038183152019b0711006381bf4078e0cb50114835241c460dc90669401d6001201df037380f1c00ba02f507d98000c001601a7067983ccc04de000103da8205c1986014b003e80b2c1a0e073303618322c1b3202ed013980b9c00e20711006381bf41ebe00790575803a400920043001e801d4196a0cef015082e841a2e009b00b782834019a0e4f07588086c04660c54803ac077c0dce071100d38031c0016022900658388c1eda0eb0802ec01c4000207b5040b80024034e000b000183ecc078e098b081d801d4079a07fd02a2815640ace025f01fe82b4c02e6078f014c80b34133204e903c083724056203b7072880eb40686074d00f08125415c607af0377805f40dce005d07438185202fb03fd03c081cec15a6071100d38031c0dfa03f106a4818d4067606c303998259202e7056702a2840ec0e2201a700638000c0dfa0fb301e3817ac19da01df005780c8c196a0bfd06a483f741a2d0075881d80f1c13160071000081ed4102e071100048069c018e000b000181bf41f66012f039f81cec0e820299005580b34133202e5003a831440b32061f031a831fc0dce01df04988034e00da0053004a801bc01e20211026a401d605320741039d81cfc0e2201a700638002c0dfa03c703618052c00ea0ab502c28185418fe0db704988012402e600e907db8379401a6062b05f68304c116204250310805ee0f3a0a9e80b9c002c042e00ed07d3800741b9a016d80078188200eb073300a581b0c102e071100d38031c001606fd03738077c02c60079003a8012415d50163835e81afc02b30967000e401d603be081700a581b0c0e660add035381c44034e00c7000581bf400f20aeb00748010c007a00cb02f1818bc03be06e703998052c102e071100d38031c00160075071183da4046606370506837340c710075839981b0c102e0711037e80fe407fa0ad303c0818dc1f0600db003a804ac044e0967003782a9c0a9100db83a081cec0e7e001d07ae8003c0c060dfd045981eac0f3208b101838036c1e6d00cb80ef81b9c0e2200c70114803240196013f854783c8200f307110079825ec00f1012f881d800040f6a0817038880024034e00c700058000c0dfa0fb301e38341c19860e55036181ccc0dce01df005780c8c196a0d4901148032419a60bb9071180a7411aa08f501a6402be1caa06e700d38031c058a0b1f014e80324134a0cb500b7839f200e3000103da8205c001201a700058000c1f6603c70193815540aee0c8b0038833cc04de0f3306618052c00fa02cb00578395402120bd502c181ddc062100af87d98000c0016000900d3815dc19e6026f0799800040f6a081706618052c00fa06c306cc80bb405ce054302b281554064e0711006381bf4078e052700ef801e401d2052f0048833b41ed203fd047a81e041ed60e49004dc07a4114a0a648048c0dfc11ae088b0213802061e520cd2803cc1b9c0e66014b036181c44001606fd0078803b401e6013101168258400de0ae1000e80254044a0c4f03778010c007a00790383810d200fb0733036181c44018e06fd014e80a6c1caa06e700ef83ee4148a009b0079802640456096300bd805fc00de0aeb0074801f40039) (ReplayFast.packedGroup 2 0x3c7002d80bd4191602e700018005c196e03cd07d981bf4001600090063800040f6a08170661817ac0e1a07fd022680e44019a00d901fe835e400860b6b067681b9c158e014b036180a5c053a02b30038803cc1daa017503cc81f4c09460cd30097803a4174200d70072404be029606c30076800741eba000f067e8341416ea0dbc8079c1c340dce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xac7037381c3407160391002183d3c019a03fd002d833cc05ea0f33003880b2c1ec20781003a8079c02ea03ad03e98128c076e0ebf0669401d60e1a09a5003a827fa00e3) (ReplayFast.packedGroup 0 0x10e0bd606c300a58113416d6))))
def a21 : List (Nat × Nat) := [(11,0x2000f107083541520a004c82000fa04902080a4030011), (30,0x7f03f41f60f7075036817a07a), (33,0x8003f41e20ef07603a01c20dc06c03541800b0054828013208604202000f807903801a009a04902101040700300148060022008), (46,0x1fc0f8066030016c0b404001f40f20680260104078030), (58,0x1f00c806002d012809004001e40e806802c01500a0049021010407003501800900440180088030014008), (60,0x14107e033016809004001f40e8068026812408203801a80a402200a), (62,0x7e035418009904a824010c08404001f40f206802801340820290110044014008), (64,0x1fc0ae043021008203f), (72,0x1f20f1074038419e08604201c008203f), (77,0x140074030817c0b805802a414c0a404f0264124090043020008203f01e00e006002e), (87,0x7c03601aa0c005c02d0140099044021810808003c81d009204101e00a4030008), (101,0x1f80f806002d012808003e81e40d806802a010407e03701a80a403c01c00c0028010004), (102,0x300120080030813408203c01c00c0022008), (105,0xf806002d010007903a01a008203c01c00dc06a0300148090010007), (109,0x11007883a01c20d505b02c014c0a004f024812008e04302140e0050027810407e0360180044018008), (123,0xfc07c03301900c0049024010007d03c81d00d0057026812408404101c00c004401e00e0044014008), (159,0xbe03f012808003e81d00d805401e00e803c01c00c0054014004), (172,0x2400d805001e00c00540240088038018008), (177,0x12006c02800f00600240088030016008), (182,0x19c0b401a004401e007), (189,0x1dc0ed06882c015e0a6043013c05c011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe5501e380a74074e009301fc80ff401320963025280f94003a06ef07c94002600060fb301e380024034e0017028481324008e051300bb83914006a073f039e81cec0e82026f003780bdc0812040f07a58031c079a051703fe8097c07fa0ce703c08143c01af087d024b81f14132d00c7803780bdc1f66000300048005c09920047028483914006a029903c781cec0e7a01770289813e4034e00c7000581bf4078e00430024831440b32067b030f831fc1a120afb0482824c4024a07bd03e083d1c1a7206728037c3ecc00060009000b81324008e05090722800d405320177028981414034e07b5000080f1c00de03cd028b81ff41af2025f01fe8339c0a1e087d024b80eb40a2a07f1025181f4c0f7e00d584058124a00df0fb302648011c006a029903c7809bc0e76073d00bb8144c09f201a7006381bf4000200430024831440b32067b030f831fc1a120afb019282414126200ed00928230c07260e188024c1d040e76073d039f805dc0a26004702648069c018e000b037e8052c1b8e0ce700768143c119e0afb037c823440c51004380d38031c001606fd038682bac13fe00ed00ef82b840cf5003580638002c0dfa0cc306b082b8403720e54800bc00240016000307d980f1c002e0043017b80be4082a0c8b001a80b14163e103b038680a64015e0cb701e681ff400920cc3068680e140806005b83c0802d200930003000b80f1c008602f9017b80b1405320cb703fe80f34006a000907d98002c082a103b0386802bc03ce049703cc80794163e041701748069c018e07b5037e8012409b200cc8024c1b0c078e03cd012f83f7c1c8a02d101fe8036411e2039101d883d44076e0d168021c005c0012000b03da8000c0dfa000107d980f1c102e0043039f81cf40e760741013781e3c053200ab081d80b34133202e501938016c079a07fd012f8113416d6038b01c8801240c3e0ab502c2840240c420f750361831fc055e0d7f0498401260ffa044d01c880e2c078e03cd012f80a64133202cd039e8205c034e00c7000581bf40e1a006f00248033401c60c510076804941d1d006f838681ff4089a038b05b580f1c079a025f039d81cf4102e01a700638002c0dfa03fd03c0802d400de0635083c83524181a067c805ac3b5402ea007583e282dc200df07fd022680e2c001601a7006380f1c079a025f07a781b0c07fa0781037380e4416d60d79014c81d040e76073d039f81bf400de05e30317816240c6e007500b7818e4181a0e5101ee819040686074d051982b8c1bfa033b073a8003c00e3013b04f5401be0e1a06e705b58113404be073d00d38031c0dfa0d4901f880abc0052033d079b4016e0e82073b039e81cfc034e00c7000581bf4078e062906aa819ec0c7e0107037381c3400520db7003780124016a00f101088355c01d20de505a281a6c07e200d5030981a34079203cf021280a8c10250043800081ed4102e001700048069c018e000b000181bf41f6603c706cc832dc198603cd03fe8010c1af1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b5000181bf4000203c7000681ff4001e0c9f00398096c0055000f81e380c9c082a0fe28006c002400160003037e80f1c002a025d012583914001a073f039e81cec0e82026f014c802ac059a09990193818f40b4a0b9b033c81a6418fe06c300a581ccc17da0931073981a0c005200530007825641b92095701e880074112e085f055440036001203c700018005404ba0e45012581c44001607b5037e800041f660cd506618334c064e041500f982444090a097903618052c0e660af7053582fb41916000d023b839541fb20cb5068b833b405ce0271017681b9c002e02cb070f83f1c10d20ae907c881dcc0ed2078101948216c07f600c703ce810f4009a0e6e8063c22c40f5e006f83c482242002f) (ReplayFast.packedGroup 2 0x17016900958026401da00470264803140a0a000b037e800041f6603c706cc8330c196e0e5503618052c0e660711012581b9c1036009506698058c12ce0093004881c0c15ee0a6b00198007c005e0ced065a8345c154e00d100468040402ca0c7b02818317a001b))))
def a22 : List (Nat × Nat) := [(4,0x8003c41c20d505482801320800248104052011), (5,0x4441f80f907883a01c20d506602e01680a904c821810808103c01d80e804902080a4032011), (6,0x10007883841aa0a905002640f004902080a4030011), (7,0x7e83e41e20e106a82a4132078), (26,0x3541980c0054826412008604202000f204902080a4040011), (33,0x1f80f8066030012008003c816009204101a80a4040011), (36,0xfc07883841800a904c825010a08003c813409204101a00a4032011), (45,0x4001fa0ec06f837012e09204501e40ea035), (55,0xea05d02b815608a), (56,0xa483380dc05e027813408c00e), (58,0x3f41f60df05e827812408a), (90,0x4001fa0ec06f837013c09204501e40ea035), (99,0xff07883b01d40e807082f01740b00520230114070), (106,0x3f81f60ea06d034c17407a), (107,0x10007e83d01d80e607203701840a204f024811407c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2111 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2111 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2111 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2111 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2111 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2111 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 29, outRef (384+i.val) < 2111 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 413) : outRef (i) < 2111 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_5 : i < 320
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 413 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 413 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 413 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 413 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 413 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 413 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 413 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 413 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 413 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 413 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 413 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 413 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 413 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 413 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 413 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 413 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 413 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 413 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 413 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 413 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 413 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 413 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 413 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 413 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 413 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 413 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 413 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 413 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 413 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 413 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 413 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 413 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 63, newAt (2048+i.val) < 413 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2111) : newAt (i) < 413 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_16 : i < 1024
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8323
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8323 < 413 := by omega
    have rr := routeEq (i-8323) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 8323+(i-8323) by omega]
    change Replay.Sat f (wantedMask (i-8323))
    rw [ne]
    exact good _
