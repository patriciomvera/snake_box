import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xba88df11d837d1c20f812383cf50a0f6c2e691928b1bf896c7b126c1bc4fb84da26cdd3c4742941480a38c2028f3301824cc866132f987c1700b730b185416a611059983ca3819f0d0868834a1b313f09ec7be0e31dd0ed87623a61d2851c288143141021010212f else 0xc1b845c1c180704034819c0cd065b780194dde064b75ef1377fbba5d5101e87a439b2090e8877676aa59868a885429f7983ea825489f7d506a8c60f1d20e70b8f39b9d0d8387425c01cd56ff77eba998d51fa63f490ddceea45d54651758bb6b35597acb1654b29) else (if page < 3 then 0x3b69e09d6c76c75a3aa60df06d753babe1b2eae3291944d0ce247113876f4f782bac371cc065fb6f996f0b6e5a5750168cb5859874916c8b40e97bab8e3c72039b1ca0fa1c363e770c5e4af037561a00d1af237556e209484a8255131897454229e14eb789bb4dd1 else 0x904491554caa45572ad554aab47e93b09d7eebe8f4bb05d811f4bd85eb2f5179fbca5e32f09777bad3f790b286e434a1890b8ff787a4524fd70dc3f74534fdafc93f43f1a1bafc088944c224507d3dd3d75eb91263de3db0f6ef6783d1ee60eef5b83a4441ec70f7)) else (if page < 6 then (if page < 5 then 0x658b2b1977129915c4b625512b6474ce193b115910cafef717b5bd95ebaf43796bc75e1aef375c63543b18eac6b638b1b59090fa642c85189ec4a87231398792e662643963f12bd966ae91778ba35d7aeea10aba2968aee2108bb7bdbde16eb6af8802c83e455242 else 0xa2551268906043185024c5f52ca3212189123fb1fd51128823f9a1fd0f46a82a3a444ff686ed0d6b5b5c23811d36b9470db0f1cb95135d2388d898e64a923a3323bdfdef6f75798bc85e22ebd13c66a334999eccd6654ba62a5246bdf5ef2f737b3bd5de8af0f75d) else (if page < 7 then 0x67e58c6b0b60667ed902c1162fab3d5017f2bfcaa6d772a995db5a453b94a4a6952a297ebb15d74b325d92cf48aa45d72e91290849b24ce8aa935aead1512695d4a29d74d107506aabd56cf5546d3649b2cdae6d13cdd21cf2952ea419e5ea8d485a949a2aa8e687 else 0xb4a5a9ed6efb47d2beadf4cfd5a81bf52a03500b4f5a1a9bef4e7943ce1e54f30a75bde5dacee6772da6ed35699a3eb9e1cf2e7f76859c2cdb68770238adc54e2ea2db8b6ced3ea6e537f1c00dff6ff37f6b22d386a4b4f1b2f5986cb5666b2ecffac433e6c15583))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xaf5c4fa2871418adc55ed756edb5c446a23b13389b55f6263138abfc4d2d5913ab575b7ed55106878441220356c88155bead3571ab555b6a830d385f433a17f0cb860dbaedc3060827414ea7153c84954eaa6d679a9cc07eda501eb68db41fdf007804d432d25511 else 0x9e45946793652b29d92270d3829c0ce6a67f72e98f4c72637329996cb865bf2efb1ad8cec69739963cb0a5872da96ddb8e5b32dcb735c62dcb6e4b9bd85e53129094aca4a5616cb9594ad2d9572391a4946c1b254b09db06c1f6beb08dafee5721a90bd79ebdb5e9) else (if page < 11 then 0xba15cf25952a1b9948eae41205b84dc1228970088f5bd21e76ea86bdb760cb6cf80abfd6d696a57aa5a61db168f74559fdc0f66c6a6b36ac7962eb13586ac04979ae9242d0e46efaa1196aa50606a8253be8fd7c2be25f167ad659b2d596e7833be9decef278f64e else 0x6c035f9af8d666b23561aa2cf459cace1570ab754e2a6d4fc9324941e3cf1a78c3bf1de4eea7743b99dc8ee276f3b39d88ec27603af9d78eba75a3ac1d44e9e74c3a51cb8e5a70c33f9898c4a6232d49648b004c726193047e774a9e95d267897459c75d1266b743)) else (if page < 14 then (if page < 13 then 0x51528894408c145f22f51788bb45ca32116e8b39af4c02082e85a8f546c8da46b23411808be45a22891348864a521e90d086442b205928c60935c181cbfc6042ff17f40fc5fa2fc7420be69a230917b0bd45e88c5a640c1c9402ec9554a965470827babb15d28d8a else 0x81a40ca0630298123e5df2af937c43e01efaf0c784bc1de02ef67783ba9c98e4a7243909c80e3a71ab8c67153206de36e1b6f05e6db36c9d10dad5efaf797b4bd35e8af31796bc75e22d896c2b605ad2d656b0b565a9ad41696a3f51f28f5468a33518a8b9458a2b) else (if page < 15 then 0x5c9acd8ad456953e95414f8cbe1b3b2f06c88e71af2c716288e350e8d7d4308e2509a8451d00c245a22c91628b01e60f00f6711664f1fbcf7a7ec1b402386b208c1758ba81860b904302083200da06282fc113802c00dffa6872f997bc5aa2cf162855429a147099 else (if page < 16 then 0xae7d3a2bf95ceae6d046b85589a7b539aa6b4e4a53590e9a74d0a905476b1d580abcd5daa3f51ca8bd45a80c306a69533e98f4c6a2b5132897445a21d1028073e0a2bd14a88f43ca09d01e8033eb59fbdce3d8f729144879256e26960c89222701a6dab6ad728cb5 else 0x62c1cda6ba5eda56d7b98a0854611a32d2e8ba51ad09a6502971279299970d622b6e5ceac476dab9c5cdad65730affda92d4772caeed782bbf71dadb59aecd572db34dc7acd1710b515a7ed436a0b6bdbe2ccf665b32592aaf563eb10d906bc74dab2653aaba34e7))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x62e36e4ea048a1d6dfe52ee47c63632beb684c295d25a1d006c398353041529600f4ca0205f4ac4b0c13400141f2fcae567cf43112c8e5623133b74dbaae8fe8609413c29e5a84a7df20fd07b5b2ade336e7721b512e56ae9542612490e4d08e8589d4b87cbfaaf9 else 0x1978cd866837619201a40b806303001a00cc7ce3e5a2b8f5a02201d03bd926c92604adf54dca6d6cdb675b54da97dabeda37710c886c192fff7fcbfa5fcefe57f0bf7dfbafdb7eabf45f9efc53210140eee84ec4425c92f484a70135a17fdeaf04b4b136f9a5473e) else (if page < 20 then 0x6189f3213ea60af9c2ee18528a93ca13a84ac164262111a7439cadd97c6b715b95449b418e11cf9f656ea4de470371aa520d2b8aae5399d19d5b386043a0c785d9a61d2622850b584430e48de444043cd9a05d37d9a819ce21310a45b228112a8d8504282c66e32d else 0x42fb8325c8bfbb3190048c2a8e6a31b1998f30f744c9b0fc6357452976977649b7e2399986f24ba50bbeda3cc8d738b984d6ac7793fb7e1698343617cf85a3f4b7a57b202934cc9941a14109eb2b369416285534d94a24e0d506c8555116d631291424a10dadf097)) else (if page < 23 then (if page < 22 then 0x5f687198a96427bf9f1c188cc515db4b1fb51f12904819a474bd694a3c966542b58482a1a84bad095953683c1be5bd867994e0981b5d858e0e1fa422a119e88f402d38658dd0c9c4af1fd97131d061d569514ebab7d3ae79a891dc8f0cc5cd4d37e455a2a0a3e1d8 else 0xa27ce81c513ae98a48c81ac85ba2f3fb47ed28d292ce1cbb07f736a06a5e6737a05e4c4432224f06a2fab006fcd86343142fc5100561c187008563e31b58d99389b024da43f88a640425709db4969fa0e0ebec96ca50066056627660c1080b38b83a6ba3dd8b21f5) else (if page < 24 then 0x982cd39d6a43b432d2f2516c72696c9f8d6686341ba0e1deacdc43434eda8f3559f43ea2760ca2300a040ac87f583b4c346341bf637318a3bebf08214c925a8e3341f49ce2502225c72e6d7341ef850099a58a80e97e4c1c1f605b0d909e0a6946a5cf9f084285fa else 0x6e9650a3d14f0ff07fe99a0501d803700721a087c2f4a68abe68b640d97922ed71a17e1ced2fd0773d400e90ab5dfbb21d6149f0169e845190ed9e12502a2a2d41668b30586007007004003c01800a004401e4a200080c058e043078b67db4088a7a89f11e5737b))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x856b0926da508ad502a813e96a157865ca0eeff0f613b1080096857b94650e09b2be82700df2592703c5842221285803217b21e87e39654b72099601a90c3b83696530ac178a8c483c25a5f352e7766025e5f739da36171c1b613d5f5c1e5e2682a2dd3c89e6eb8d else 0x61082690b4cba7b502f416513d24182f88c486c07b3f750f25f720c2f7086ac385e400151ec73d554cda90621456f5a145465095606bfb8a4e526620d5d465838b47880a418ed8460981c014a5b46e037300107d726e937023e30e0fb8a34b2c64707e0152be4c9f) else (if page < 28 then 0x695b10c1a231c43682c407e46a6d0b34101aa8453bd1ae39b24c06ac2788130a7294bc2214ad070288db150e886024815618840804a93dc0a48322e016fc29e5ef005ac7a984ddf451c1720e10560a9a0ce28a08b433a08031ad115f142b808e50b9530ada69ef86 else 0x4938ecada5e35b1836483e0407eca34505a4fc7788ae172473c4b9c40298a1c108dc74a394e533233f721de2170f509121dc24d354911897506a3c813fca5038510781202a450a272d7649bc51268a14067c8a952114ca0b44b1b2aa8e3a8c6077748d0b645927c)) else (if page < 31 then (if page < 30 then 0xca94b668e0889a99790fe0a865ed8ad26844db90825266955ef9a4063d0504b327d024d10a1f004a20982b608f4a4255c23334b8e28af45788660b61ff4ff4ba82e7a0ac72eea406ba52a0e50984a59a70d3afbd30f10448264122b38b005593b744894881740a3 else 0xce7e6832b1818cbee0eb1c39b3ca165671a394dc30e06f1ad8c6ce467131659becd1e6f314d9bac33619321384dc21e6e7189821845811a06e18e400916658894c15f0280122cd7247178ab0452c786cfa52cb1479b13c9e38c7320033c69e231c783704448aa078) else (if page < 32 then 0xd0d6bbb675a06d3e6a3b51fae1d2eeab7525a48cf4e843497a71d3d67cb3e79f1d1b679f3f1a03d9869734e9a7bd6eec2f509b31d52e94b5ada87db1ea67705a61d0f6ad361daa0d89ea6f463a70daaed5b3c9b1ad8fe7f3481813c67e73b1678f4c16660f1cd87e else (if page < 33 then 0xe05f04b981b93deaef4f95bc27e3d6e5b929c26e4f716b8f9baddddef23843c82e35eeaf89bbe4e23f03f80bbb8dc9721b885baee0e700b803ba0e1eefbb88dc41e33f1bf953ca7e186fd7827caae18ee5f779ba2e0571e3917b9ddfd72c7921c9ad87ec43411b14 else 0x3991c5ee50ef7793fc1ee19728b893c25e51f093717b8cde2eed37e1bcfde3708b7edbe6dd66ef7739bc1ddff2338c9cb5de5f1cb76dbcee08f03785dbc4e0c6ff3801cb0df16ed7723bd0ddf72e7785bc3))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x4c08b11403109507a11600900809b08012107001c0430aa1d90502650111f50750161f40360490540510cd00c0dd08900e1d31680a11f60d10ce13201e13e13f0c21da0e60601061731df0481720720771c023909f20d0af0ba14823522c03b else 0x631ac1d51860251420ad00a17009c87104f04b1b601506a1e101204403410b05909307418518c1bd1de03904518b02a05614901707e08301f0a30401200f006f1d707917e0272031301150940a50a901d0970990b318900b20a12410305d086) else (if page < 3 then 0x1ef0011db03c0d31d60960610101ab02605503e05b02c0371820410a41360230980240020810030040001f206901308404723709a06b22401a00720800d0e01830d00a00290521471b405e17d0d910f1f10191e001803508e0901e81be0201ee else (if page < 4 then 0x22522109d0a707809224205312907308d1f70f80b01f812f1351e217102d07b01b1500ee04a10d0fb0141ae08807d1c21380300fd03a0421e315608219915a02e0b104e11306c06705f0d214d0211e913c0c11cf02813902b1b50b203805a20c else 0x8a05782d1fc13a02f06503303206e04612e2021ff0f31ea26927b1ce0911bb1bf00f1b20bf08f10120409e02216e04d07100506d06407c0661742750c305c0060680b80fa1461530cf03d0621751dd0db11f0d7)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9c2ce0cbc00370c6c25809d0c6c984bc78de99355d8b16298124c728ad4f6a955c6998812d05c94327526912872e8a4e2e4509b858b79087d2e22229e070374cc362ca5532a17ca4 else 0x9c171c313758e8a6fb054e054687b02e2e332acba2ad14e1c1450c6844a63143fc15701167a38830e59304d5389b17d68257c244482e3a34e303f39b9c4c0d4fcb4c46d18b6d5c58) else (if page < 3 then 0x8fce271389c012710b9c4e2713823b0da8f202ce0f3389c0c097387e4e098ad2cce0389303c6dfa761b27490aa24ae4764d34bea48848f215eb381f4dc40e29c10270a02db614e35 else 0x9c4e1bb3872c2a70f39c4e2713894ce270569c3a271389c4e271389c04a71389c4e270969c4e04338814e11938804e271385db3834948386447389c4e271389c4e27138878519338)) else (if page < 6 then (if page < 5 then 0xa85a70ca9c4cd8cdf9c2b1df389c062704f784b271389c4e1ef389c4e270439c4e0685780ce271389c4e271389c0e49c3d694e2713845ce1cd3835ce271389c0427138214e23b38 else 0x9c1491b389c4e271389c4e2091107831da779c46671389c4e2701d9c4e271389c4e271389c4e271389c35a71389c3667138844e270e99c4e19b389c4e0bc034842671389c1ea7138) else (if page < 7 then 0x91208cb3891ce271389c1c9888f9c48271389c38e707e5b4e271389c4e271389c4e271389c4e271389c4e1af389c4e271389c4e271389c4e2706630ce08d389c1f0cf384aabe7138 else 0x954e271349c4e270f17a06c56289c28d15385fa0271389c4a196839c4e271386d3b8de880719207385e84c5f382a2e8fb380f4e271386449671389c4e271389c4e271389c3827009))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x9c4e271389c4e011384f4e005389c4e271389c4e270019c4e271389c4e1fe9b9c4e1fd389c4e271389c4e271389c4e271389c4e271389c4e00cc09c11270989c4e2711c284ae7138 else 0x9c4e27138934e271389c4e221389c4e271389c4e271389c4e24f389c4e05b389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c3e67138) else (if page < 11 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 14 then (if page < 13 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 15 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 16 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 20 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 23 then (if page < 22 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 24 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 28 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 31 then (if page < 30 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 32 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 33 then 0x9c4e271389c4e271389c4e271389c4e271389c4e26b389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0xeb389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4bc2232e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c030017809801d5e06f017803ebc0de02f013ef017809c01f5e06f01780af780bc05600fa7017809c00f4e037017809f08104042011c2041010806708084032011c204101080770808403a011c202100e80670810404201fc202100f80460808403e0118c84463005801c008003201600a0022640b2019004cc80840320099900c80540133202100c805664032017004cc80840320179900c805c02b5c06e01f00bd701b806402fb807c0320179502a80d402b2a03500a8016a80d402a0059501a807402b5406a01d00aea01d00a8016a80d4032015d4032015002ea01d00c805708144042011880140060020008803801800888024006002000880380180088802400a002000880380180088802400a003000880380180088802400a00300100044018008c402200f004c401e00d004ef02780bc01f0e047013805c01e007802800d1e04f008803e3c05e011007cf017804401f3c03e011007de01f008803e3c02200f003cf008803c00f7804401e0079201900880264806401200592011004801648044012007,0xdab0d950d310ccd0c690c050bd60ba70b790b4a0b1c0aed0abe0a900a620a340a0609d809aa097c094e0920090a08a608770848081907ea07bb078c075d072f070106d406a506760648061905eb05be059005630536050804a4044003dc0378031402e702bb028d022901fa01cb019d016f0142011300e500b8008a005c002e0000) else (0x31c092047003e702b812408f8e04f024811e7812408e007ae04f024811f140aa045002d5026811400b8a04902280172812408a005c502a812408b54092045002e502a812408b34092045002d5026812408b4109bd0426b41097d0422340040010407c03c01c00c004182081020808704082031010e08204082039c102080e40438204101f80870417e04101fdf81fc07e02fbf03f80fc06f7e03f01b80bff80fc06e02ffc06e02f00fff01f80ec06ff80ec06e02ffe04101f80be080fc05e01f8203f01b80be080fc07602f8203f01d80dfc8104072019f203901a8067c81040720358203901a8067c80e406e019f204101c80de080e406e019f203901b80d7901b80d40330407203701acdc26b37088cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e02600b5b80dc0660279a84be6a1119a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01a80c80480149a02d00e803c01c00d4048014b705980dc0676603b01a80cecc06e035019f301b80d4067d80dc06a033,0xc7e0c4f0c210bf20bc40b960b670b390b0a0adc0aad0a7f0a510a2309f509df09c909b3099d0939090a08db08ac087d084e081f07f007c1079207640737070906dc06ae06800652062405f605c8059a056c053e051004e204b404860459042b041503ff039b033702d302a4028e0278021401b0014c00e800b9008a005b002d0000)) else (if page < 3 then (0x3c8164092019f206102c8067640c2059024e102c8124033e40c2059024f902c8154093b206102c8157c81840b2055c205902a8127c81640ae049f206102c815f081640ae049ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016d703b815c02fae07702b811fb817c0ae047d702b814c08f550a6d5426b55088d501a807402e01600aa0520225501a807402e01600aa05200a5501a807402e01600aa04400a6a81740aa045d10308144023c40c2051008e88144092011d10308144093840a2049008e102881340234409a049008e10288134093840a204f008d10278124023840a204f024d3c2234e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d7c09e047007ef02f813c08f3c096047007df027812c08f4d0a0d3426b4d088d300d805c028013409404400653019806c02e014009a04400652428349088d2019006802c0140092046022520190058028012408c044004520190068028012408c04400452019006802c012408c04400452019006802c014009204600452019006802c0140092044004648164092009c90248114013a4092045004e48164092045b20510248116c812408e045,0xe4a0e1c0dee0dbf0d910d630d350d060cd80caa0c7c0c4e0c200bbc0b580b290afa0acc0a9d0a870a710a5b09f70993092f090008d108a308740845081707e907bb078d075f0731070306ed0689062505c1055d052f050104d304a5048f0479046303ff039b0385036f030b02a7024301df017b011700e800b9008b005c002e0000) else (0x7881c40de069f107781c40dffc0de04f017ef033813c05ffc0de067017f781c40de02fe206f02780bff81c40de02ffe071037813fc81c40d2049f20690328127881a40ca049f20710348197c81a40ce049e20690338127c81c40d2067b08556c214fb08536c2149b08506c2137b084d6c212fb08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800830817c0ba051c205f02e8166040fe06102fff02f815c03ffc0be05b02bef81840be01fdf03f81840bffc0c205f00fef81840be04fc205f027807ff81840be04ffe06102f815f0817c0ae04ffe06102f816ff41ba07d02ec081f40c205ddd03e81740abf40ba05500eee81740aa04dfa05d02a8137740fa06102efd030817403bba06102e81370817409a01dfa06102e8137740c205d02ae102e815403bf40c205d02ae102e815409bf40ba05b02afd03081740b7840ba05b026c081e40c2059,0xbfb0bcc0b9d0b6f0b410b130ae40ab60a880a5a0a2c09fe09d009a2097409460918090208ec08d608c008aa0894087e0868085207ee078a072606c2065e05fa05cc059e056f0541051304e404b504870458042a03fc03ce03a003720343031402e502b70288025a022b01fd01ce01a001720143011500e700b9008b005d002f0000))) else (if page < 6 then (if page < 5 then (0x17c07e02000fa07a03a01b00797c07e02000fa0740360170079f40ea05d01efd03a81b40bb0207d03a81b7f40fa07b02efd03d81b40bbf40f607502ede81f407c03d81c80d405a01d7d81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc8586f2157bc8556f214fbc8526f2141bc84def2135bc84bef2111bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f206902c80e7c81d40d2059f207702c80e6040f2077034fb81fc0ee037fe07703980dff81dc0e6057f703c81dc06fe40ee05701bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819ff81e40ee0738103e81e40ebea07502a80d7d40fa07501afd03a815406bf40ea06501afa81e40ea035f503c81d40abe40ea05501afa81f40f2075fa07903a80d7e81e40ea055fa07503980d6e2161b884d6e2111b802000e206e03601a00a0030f104081c40a3e208103881a7c4102071036f882040e206f,0xc750c110bad0b7f0b510b220af30ac50a970a330a0409d609a8097a094c09360920090a08f408de08c808b2089c08860870080c07a8074406e0067c061805ea05bc058e055f0530050204d404a504770448041a03ec03be039003610332030302d502a702780249021b01ec01be01900162014c0136012000bc008d005e002f0000) else (0x35c132097043db826412e0879f04c825c10fa80b404e025412408400a6a826412a015d504c825410b3a09904a80575413a09904ae802c01400910470230111600a004882381180880086802c014009104602200219e08f043803ebc11e087007e782bc11e087af04f823c10f2208f043803f3c12208f043cf824411e087cc04e024011a08a0420032a4132089004e482a4132089a904c822410b52099044821f0010004081f80f80780380102040e2061020c081e40c20418103c81c40c30104081f40c30207d0308106040fa071030c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0618103f81f40f37f0bcdfc2e37f0b0dfc2837f09bdfc26b7f088df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f81fc07f03d01d80dc05e01f7f81fc0f6077fe07b03b817ff81ec0ee06fbe85e6fa171be8586fa155be8536fa149be84d6fa111,0xc7e0c4f0c200bf10b9b0b6c0b3d0b0e0adf0a890a3309dd09ae097f0950092108f208c30894083e080f07e007b10782071e06ef06c0069106610632060305d405a505760547051804e904ba048b045c042d0417040103eb03d503bf03a90393032f02cb02670203019f013b010c00de00b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x30417e0b701fff830417e0b7c105f82dc13f820bf05b82bf0417e0bb01fff830417e0bbc105f82ec15f820bf05d82df041720a904cfb02f81700b7059029812dec0b805b82c814c09601b7b02f81700b7053025806dee0b7053825fdc17e0b7053df82dc14e097f705b82cc14fe60b705980cfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef05f82bc14fde0af055829ee01600a90530290110028e805c02c01520a605200a3a01700b00548290110028e90548294113d20a90538227a41520a7052d4829c14a089e605b02b814e0a2043009b9c1520a7013d4829c10e027e7054829c10f6e0a9053809f9c16e0a9053db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7c10508264043820a104c82470414209d04ce0828413e099dc05e028013a0940460073601700a004c8258128088b8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d90508264033b20a104c82268413209500cec8284132095a104c82541134209904b80676414209904bd0826412e089a104c825c12bae09904b805f5c16e09904bcc825c10e017,0xe7e0e4f0e200df10dc20d930d640d350d060cd70c810c2b0bd50ba60b770b480b190aea0a940a3e09e80992093c090d08de0888083207dc07ad077e074f072006ca069b066c063d060e05df05b005810552052304f404c504960467043803e2038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf1068833c193e20d10678337c41de0d1067f703781a00cf065031809ddc0d0067832818c08e0277703781a00cf063023809ddc0de067832818c08e0276f833c11e04fef06f833c11f9e0cb047813fbc19e0cb047ef833c19608fef06f833c197de0cf065831fb01b80d0066832818808cec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133741a20cd046e8833419604dea06d03381960c2045012bac19a0cb025ed833419604beb06d8334197d60cf066832f6c19e0cd065f403601a00c90630310111d00d006483181880880247403601920c60620220091d00d8068032418c0880246c8344192049d9068832418ba20c906383177c1ae0cf063f3035819c0c7061021808dae0c7043811f3c18e087023eb833c18e047d7067831c10fae0c9063811f741aa0cd062f203501980c80628308109c80d406403141840840226a831410a045e506a831408baa0cd0628117541920c5022e6832418a04580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e01600408003041780b805802800810106082840830106082f4143820bf0508106020c105f82870417e0bd050ff830417e03fff06082fc13f820bf05780fffc1820bf057e082fc15e09f,0xf200ef10ec20e930e3d0de70d910d3b0d0c0cdd0cae0c7f0c500c210bf20b9c0b460af00a9a0a4409ee09bf0990093a090b08dc08ad087e084f07f907a3074d06f706c80699066a063b05e505b605870558052904fa04cb0475041f03f003c103920363033402dd0287023001d901a90179014a011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3c41d20e7054f0037c1b40d606702780bdfc0e006f83681ac09e02f7f03801be0da06702780bdfe0df06b817f7c1ae0cf02fff837c1ae0cfff06f836c1afbe0db06b833f801ba0da06a033013805cfc07003741b40d404e0173f41ba09d02efe837419a05dfd06e833413bba0d504e8177f41ba0d502efe83741aa09ddd06a83340bbfa0dd06a8337f41ba0db02efe83741b60cdfd06e836c1abba0db06a8337e81bc0dc06d834819405af807003641ac0d40640163e41b209902cec8324132059f906c8324133b20d504c8167e41b20d504cec8354192099f906c835c133b20d70648267641ae0d504cfb03781b00d7069031812dec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adee0df06c835ff41ea0dd06afa03701b00d506903100a9b80d806a834818809402a7a03701b00d506202500a9ea0d50628257d41ba0d504afa83641aa055f506a834c12baa0d30628257d41aa0d3062ee83541a6095db06a834c0a7e60db06a834f5c1aa0d3029f9835c1aa0d3db06b83541a7c00d10670330190090028788344122051f106883240a3e20d10648247c41a20cd064f8834419e091,0xe7e0e4f0df90da30d4d0d1e0cef0cc00c910c620c0c0bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b10982092c08d608a708780849081a07eb07bc078d075e072f06d90683062d05d70581052b04d504a60477042103cb03750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0x3fc1ee0bf03fff83dc1de0bfff07d82fc0fffe0fb07782fffc1f60f705fc001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83ec1ea07dfd07d83ac0f7fe0fd07d83ae000f907b03d01d00b803c4001f20f607403601700788003e41e80e806c02e00f1f20f506c81e7e41ee0f503cff03e01ee0f207302d80edfc0f707903981ac0b603b7f83dc1ae077ff07b835c16fee0f306b82dfe41ee0d705bff83e41ee0f3fc07c03d41e40e405a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3f41ea0d503afe83d41ca075fd07a83941abf20f506a81d7f41f20f503afe83e41ea0d5fd07c83d41cbfa0f50798357e41ea0f306afe83e41ea0f38003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b01d00d005801c3c41d20d1038c041e20e9068f883bc1a2071f107783a40e3e20ef0748346020f107783a7f81de0ea073033815c06ef1077833c0dfe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067f883bc1d60aff107783ac19ffe0f107783afe81dc0ec075832815406af107482a40d3e20e906482a7e41e20e9054f883a41ca0a9,0xeb20e830e540e250df60dc70d700d190cc20c6b0c3c0c0d0bde0b870b300ad90aaa0a7b0a2509cf09a009710942091308e4088e083807e207b307840755072606f706c80699066a063b060c05b5055e050804b1045a042b03fb03cc039d036e033e02e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000)) else (if page < 11 then (0xfb83dbea0f4fa81d3e2070f783bbde06ef483a3d2068f08383be0deef817bba0dcee8173b20d8ec8163ae0d6eb815baa0d4ea8153a60d2e9814ba2050e7833b9a0cce68133960cae5812b920c8e481238e0c6e3811b8a0c4e081037e03edc82e36e0b6da82d3660b2d782bb52028d3829b4e026d0808332018cb825b2e016ca82532a014c882431e08ec48222000ff07f03f41f80fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622020f10608206020f90788306020fd0788306020ff0788306000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fbfc1de0bf03fff83bc1be0bf,0xcc40cae0c980c820c6c0c560c400c2a0c140bfe0be80bd20bbc0ba60b900b7a0b640b4e0b380b220b0c0af60ae00aca0ab40a9e0a880a720a5c0a460a300a1a0a0409ee09d809c209ac09960980096a0954093e0928091208fc08e608d008ba08a4088e08780862066a0472027a024a021a01ea01ba0163010c00b5005e002f0000) else (0x7f83c418207f0388107f41e20c103e81c4083f20f106081e40e2041fd06b83040fa057020f8835c18207102b8107c419a0c10388134083e20c906081c4092041fd07882fc0fa07101ffe830416607d02080cfe41820b303c8104067fa0f105781f40e202ff907882bc0f2071017fe830415e07d02080bfc41820af038810405f820b3057810406602ffd078829c0fa071013f8830414e071020809ffc1fa09903f81f4033fa0f104c81f40e2019f907882640f207100cf8835413207102a8067e41a209903c8144033fe0c904c81fc092019fd06482640fa04900cfc83241320790248067d419209903a8124033e20c904c81c4092019dd06482640ba04900cfe831413207d0228067f418209903e8104033f60c104c81ec082019f906082640f204100cfb83041320770208067d418209903a8104033e20c104c81c4082019df06082640be04100ceb830413205702080672418209902481040338e0c104c811c082019f105f82640e203f00ce482fc13204901f80670415e09902080bc0336e0af04c80dc05e019f105382640e202700cf8830412e071020805ff418209503e810402be20c104a81c4082015d706082540ae04100af8832412207102480472c18a0910258114023ba0c10488174082011cb04c8244096019008e2826412204500c8047041320910208064023fa0f104781f40e200f804201008203fe0feff81fbfa0fcfe81f3f60fafd81ebf20f8,0x1077102e0fe50f9c0f530f0a0ec10e780e2f0de60d9d0d540d0b0cc20c790c300be70b9e0b550b0c0ac30a7a0a3109e8099f0956090d08c4087b083207e907a00757070e06c5067c063305ea05a10558050f04c6047d043403eb03a20359031002c7027e023501ec01a3015a011100c800b1009a0084006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0x2b808602eb605700d805d680ae01a00bbe00f0023e0030008f580ac023d402a008f3809c023c8024008f0c0476c036011d700b8047f809303e7c024c0f1a809302a64024c09186093a3049ff02400fc010fc04801f0021f009003c0043801200600086b02400ac010d404801500219c09002700433012004c008640240090010c3048004240086010b604800d80216809001a0042b812002e00848008c021260900087f01f8017f808b03e7e01f0017f008b03c7c01e0017c0060005eb0158017a808b02a6a01500179c04e005e4022c09190048005e1822f0c0176c036005da00d00175c02e005c5808e4c1172600b9004580424002000bff07e83c40fe07d038ff83e41e207f03c81c7f41f20f103e81e40e3f20f106a81e40e2055fd07883340fa071026fe83c419207d0388127c419a0c90388134093fe0f906081fc0f2041,0xa0609e409b5098609640942092008fe08dc08ba08a508830861083f081d07fb07d907c407af07800751072206f306c4069506660637060805e605c4059505660537051504f304d104af048d046b04490427040503e303c1039f037d035b03460331030f02ed02cb02b602a1028c026a024801ff01b6016d012400db009200490000) else (0x1fc0d403f0153f01a807c02a7c03500f0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123801900600246b03200ac048d406401500919c0c802701233019004c0247e030c0f9f00c303c7c01e0087c0060021eb0158087a80c302a6a01500879c04e021e4030c09190048021ff02d80fc036fc05b01f006df00b603c00db8016c06001b6b02d80ac036d405b015006d9c0b602700db2016c04801b5b010c06dfc0b403f00d3f016807c01a7c02d00f0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d2d816803601a7f02b80fc02efc05701f005df00ae03c00bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002e,0xb310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b06490627060505e305c1059f057d055b0539051704e804b9048a045b042c03fd03ce039f037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 15 then (0x8203d01afe03b019f10188046080c4023c406202fc405e01182031017de80f768037680f7d006ed012ca00dda031f406388097680aeb006fa02bac04bac05e02bec05e02ba5012ea025002e6023ac0473808e5011df00f803fe017007dd01080776c0b77603b9f00fce8076d807e3401b3401a0059a011006c401a005f005e802e2809400b1402a0058a009002d401200587003c28016180163002d8017811bbf771b6f621ac7f81f807e03e7f03e00fc078fc07c01f00f1fc0e003f0183f01c007c0307c03800f0060fe06b01f80adf80d603e015be01ac07802b7003580c0056,0x70806e706c706a60685066406440623060e05fa05e605d305bf05ac059805850572055e054b05380525050404e404cf04af049c04890476046304420423040203ed03d803c303ae039a03850364034303240313030202e102c0029f0280026b02560242022f021e020601ee01d601a701780149011a00eb00bc008d005e002f0000) else (if page < 16 then (0x17a0a5ab046de82aeac14bca0a9052d4829410b560a3df05f827efc13e08fdd04e82377413a0959d04a82376817409e04e0248115b60bbdb045dd822f6c12776093db04fed8276ec13b3e09dd3049d9824e5c1272a093cd04682162c0179608bab045c7822e341178e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f2a08d042e1028812408a04302130c10f4608793043c5821f0c10b260858b042c38217b81cc067f40da04dfa06d032f10368137e81c40dbf40da06bce047013f7033811fcc0e7d606bf605f02ddf02d814e9810e2810fe80f406bf408203d,0x6f906e406cf06ba06a506830661064c062a060805e605c405a205590544052f051a050504f004db04c604b1049c04870472045d04480426041103fc03e703d203bd039b037903570335031302f102cf02860271025c02470232021d020801f301de01bd019c017b015a0139011800f700d600c100ac008b006a0056004200210000) else (0x7f03e010007f03c81d80dc06802f016007c038bc03e0100079034015407003500ce082bc14609003e4d016807401c00d4064014ff07e83ec13c09c049022be817c0bc05d82c8155fc0f707903981ac0b603f80dec00e004001840bc0550280082fc0fe04001fc0f406102b80f806f7905a01d007803801a80c8049d00b8058028c051a80b404e025412408402a80d7f41780b0051804401b4806401e40d0057028013c0920088003c41d80e80668324160070f106482c014609901444012004f02680bc040011ee06d02f81600af05302781380920175e01f008003f81e40e806801b80d7cc1a60b3fb079834fec1ee0f3f507982cfd41e60d3fb07a83cfdc1ea0f3f10768337f41e20edfb07582afec1d60cbef075832fec1de0ebe7063829fdc1ce0a7ef073829fdc1de0e7f207503981c80c205179830fac187e60ebe7061f9839f94187ce0e5fb06d832f6c1a60cbdf06d832f741b60cbdd06d834f7c1ba0dbd3061e3830f14187fa0c105ee082f413b820bd05dfd82ec167f60bf05de082c4153d80bc05802a814808ced05ede8237b414b4a08d,0xcb30c1c0bab0b6f0b180ac20a790a1609b2094108dd08a1083e07f50784072006d70680060305920570054e052c050a04e804c604a404820460043e041c03fa03d803b6039403720350030702f202dd02c802b3029e0289027402520230020e01ec01ca01a80193017e016901470125010300e100bf009d0054003f002a00150000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x7c035010007d0340184086038aa03500fa079030810ec00e004001840b80500248104033e20c905002441180880087702c015e0aa053013c05c011007eb0344f402e016e0af0548290051a00b005002441180870085241f008003c81d00d005801c5f01f20f506a82000fa06c02e00f3fc1ee0ea072035c1840a2a403200c20500218064023d0c1e4072e805c02a414c0880147883a01b00d50668324110048d806b83541840b8051028013209204502200310007c83d81d00c906082640f1d40ba05702ac14408aa403200d00580280134092011002f403081700af054828812408a04400a38012008003f81840b005002780c005e0200088023f41e20e80680304160070f907a83500fa07502a7f83ec1e609e04e0248115d00c205c02dc1600a905102481140880147a036018609402a7e83e41820be05e02e01600a0c6053025811c088043cd41a807402e01600aa04400a4001820b8058028007a035cc04e024011a08a0426f834419e0a604b022010f4806401a00ae05002481100116106701b80bc050027811801d7c07e02000fa07a03a0173f41f609e04e024811407bb0038010007d03081780aa050024f203501900c506102100aa049c205482881320920450226220e004001840bc0580280082000f907883b019a0c905801c2000ff07883b01b60cf06682f811807e02676037019e0cd06202300996007001840b805702a814009e020fe07b03801b00d7067031813c09603f815809f6007002000fa06102a8140092020b0038010006102a814009a0490107503981c80d706a834c1840a2fd07c83d41d40e6061028a000c105e02e015e04001fc001fe0fa07b033c17c07eb082400a003001000440180088883200d00580280124088008f207883bc1c80c2057828bf41f60eb04f027012408a8883200d0058028012408c008d0050024411c08800844419c06e02f014009e0460075801c007d03881840bc0500268082220e003081780b80580280082000ff07883ac1bc0be04f027012408a03f7b03781b00d704b021c0ac047bc83500e805c02c0154088014bc82000e206e03601a00a0030,0x183b17d8178e171d16c71657163f15e91593152f14be1468141113ec13a3134012a9124511fc118b110e106a10140fcb0f750eeb0eaf0e4c0e030d9f0d480cff0ca90c450be10b8a0b340ac30a600a0a09a6094208b7086107f0075906e80677061405be0567051004ac044803f2039c033802ef028b021a01b6012b00c800640000) else (0x26a06c01e00c00540240065e40d803c01800a804800cb081b007803001500900197904f017807c02000f805801d1104e017007802000e80500197d0420110048014006002000b110420110048014006002000b490420110048014006002000b350420110048014006002000b790420110048014006002000b610420110048014006002000b750b520a204f008803d748b4e0a204f008803d740b4e0a20115a82bf82700395f8114086042002800c004aa808a0420028009550114086005001b3018dc17403acbc63505d00eb1b183416c036c7060f05a00d309175415c02ec205d305700bb45197c1900c2024010b30832018404802168a3308308085a20cbe0c20216b2344833809da2c19c04edde0e00306ee36283680b5b6c1b405ad660d402a6da359eb2345e6231de6031ce5e31be3a309e38308e36307e34306e102eae0e2e9e0c2e8da62bff6b07c01e2aa02181080060026a033815c054008803f5c19e0b70530238110087bf03f810007f03d01b80bc037a004001820bc05c02c014008001e00d4032011a004001820bc05c02c014008001e00e0032011c105f824006c02e0084d016809503a00f007003501200676016e0a9050026411008700c5501a807d03a01600aa04d02480539604f026ee03601aa0c304a0153a01700a904682200513a07d021fc83c41820bc05002640817807c02000f2074034016006a019,0x10060faf0f580f010e9d0e390dd50d710d0d0ca90c450be10b950b490b170ae50a8c0a4d0a0e09dc09aa09780946091408e208960857082507f307c1079c07770745072006fb06e306cb06b3069b0683066b0653063b0623060b05f305db05c3059e055f051604c0045c03c4032c02e30272020f019e017b013200e900c700710000)) else (if page < 20 then (0x1fc0ae02080fc06f838b4e0a204f008803dfc0f807303781b00d706302d812c07602b7f83c417c0b005782a811c02efa07703b01d60ca0556d83601ae0d5067831812c056de06d83601ae0d506302580adfe0fd078834019e0b00387f83f41e20d005802bc0e16007002000fe06102e014009e020c605b82a413208e044021ef00f804001e40d006102b80e006f6007002000f206102b814009e020b0038010007903081540a004d0107e83c41820bc05c02c0140040b083380dc05e028013c09400eff07e83ec1e20ef0720308145a80cc05a01d00b805802a814009a04401e00e006a014ff07e83ec1cc0e4061028bfc1f20f707503901840a2bf03f810007f03b017809e037017eb82e014009904a02200316107c02000f207603401600710007f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881b80db06d03641ae0d406983401980cb065032018e0c402040f2061c40520250118088042ff83c81e20ef07203081450007f83c41d80e705802a40e1a80b404e02541200840086b83241700b70500264110018c105e02e01600a003f80fc05fd302b81576603701afa03b01d00e50620293d41d00d806a832418c0950440122c20f805a02000f207402c00fc07803801b80d4049fa0f507503981aa0c20517f83601ae0d206302580adf703c815fe016c08003c81d80e805801f00e006e02600b7c02d010007903a01a00b003c01c00d4048014fb05702ac14408afd07d83981c80c205102781380920457f03ec1c00df06702780bdbc0d806b835418c0c504b02540ad0007e83b01aa0c505e01f00ab7e07f02000fe0790370178082037a20480218108010f106783201820990240042a80d403a01700b00550048016000fd07783b01cc0e406e03081780a203e7e83d41a807903a8152000fd07d03b01aa0bc03e7f83f41e20d505e027813809204501f2fc0fe04001fc0f405e01b80cc02fa2c1b405ad660da02d4d016807401e00e006a023bd81c80d406603201080451703901a80cc064021008af20e403a01b00d006502200926a0ba03d00f807803b01900aafe0ba03d00f807803b01900aafa06c01e00c00540240064440d803c01800a804800c,0x194d191118c5183b17d8178f172c16c91673161d15ac155614e51474140313a0133c12d9122811d2117c110b10b510510e4c0e030dad0d490cf30c900c2d0c0a0be70b9e0b2e0a890a3309dd09ba0923088c085007d3077d070d06a9063805fc05a6054204b7046e0417039a0329030402df0288023101da0176011200ae00570000) else (0xb003800fa06102f01600a0020de06c035c1a4096027812408ffc0f703f01e40efe60be05c02dc14c09601b6630614e01c00900180086082841320600085f81fc08003f81d80c204f01f00bffc1e20c105e02e016e0b00205c02801320930440063f81f008003f81e40e806e03401780b005701f7f83e41e20e806c02e016e078e606b03381900c70244001fe0f907b83c81e20e807203081600a20384001820bc05c02c007e03700fdaa04e024010804d0080036d5830814409e021008bf016808003e81d00d805c01e00e006a02400a4001f20e806c035417007d03a80d7c419a0a00488220021de0d6067031c18408602b813fa01aa0cd06482641220880245f81fc08003f81b80bc05702080dfc41de07f037ee832c17409e04e0248115d80d0066831011807d03081740990007f83681820bb058027013209204501031c83080b404201d7883a01ae0cf0648264110048f1074036019e0c9044021c091aa0c105b828013208804380626a0f804001e40ec07403400e3fc1e20ec068033c1820b00386a829013208c044021408bfc0b4057010407e034a603300d805c027813408800cff07702c015e0aa053010407e037c2059822810c0848003fc1b40c105e02c01380990490228081fe0da06082fc1380920456d030417e0af04e0248115900b005302200f204802080e7fc1d80eb067833415409e04e0248115fc0f804001fc0f207603a01b80d005e02c00fbf41f20f10668324160070bc838010006102e016009e020b0038010006102e016009e020fa05f02f01760aa01b80d4067ae0d505c02dc1320940440063d01b80db06c035c1aa09402a6b833c14c096048822010f0007e83e41d80d505f82f013c09c04902280f9fa0f907883a01a00b00387403581840b8058024811408802b00d8051b00c205c028813208a0440218108018d805c026412608800c63c09e02ff606f032413209004381580214c06601700a004d02200c7fc1e20ec0740340160070b0038010006102f016009a020b003800c205702a813c09a020fe07c02040f0061020fb03601ae0cf06302580be056,0x1800179c173916fd16a7168f1653161715a6154314fa1463140013b7131f12bb12621216117f110e10c510620fff0f8e0f5f0f090e990e0e0dcf0d6c0d090ca60c420bdf0b890b400adc0a6c0a3009a5094f08f9089608190782072c06c806640601059e053b04e5044d03f7036d02f002a70284022101ca0174011000ac00630000))) else (if page < 23 then (if page < 22 then (0x1ec0be05c02dc15209904380da2009003081240820300088030011f80f804001f40f407903b01d00d805801e00e3e81dc0ec075833c19a0bbf607703781ae0d5067833410e05602765e2d3828807402200f4d016807402a80f0070035002df81fc08003f81d80e206102780faaa044019e0af04782280a004901000440150007f83041780af04c8102c00e004001f40f206102f01540a1c0c0fa072036819bf41e20c105c02c013206101080478181e40e407103501a7041780b705802bc1400990207e837419a0ba04f02481150007f830416e0a004c81025c0ae03f81c4076030017809b041760b805b829812c036019e783341600a0048822010f7008003c41dc0ec06802c010006e0360140061980c803601a00b80580280134092011002c001820be05c02800817c07e02000fa079036017006b4806401a00c205702801240100079702b80e204f01f00c005e02a008e802bc140091046022010f10030814009e04101800bc02200c00457f05a00d2aa052019008a03401600a004f0268124014008fc07c02000fa07903b01d00d806802e0160079100480140092030010004400b2e08802b812005001f00c005e026010004401d0007f83f41e20e8068033c1613605b01fc0ae03e01c00dc04c019e004801f40f206102c014009a03001000440116007001f40f206102c014009a020b0038010007d03081600a004d0105a70660274099bb81980ba04f02700996007002000f206102f0170092011aa811004802280a0030017808002200a0046c03081700a705102801320960490228031c0c0fa07b0330190077700b0054829011e08701450010004101e00dc06a0300178083c816c0b4059828812403701ac001fa0fa07603801980bb03e0186fc0fe03f81e80f206e02080dfc81e20ea07483081520a2ba857f051027813805b0115e01f008003c81d80d005801af7037819e0cd063023809d7c07e02000fa06c030815406bfe0fd06082f01700af02070303901a80cc064e8470307581980c9fe0f907883a01b00d705c01e3e01c00d406402e014009904a02200b00188003f41e80ec06d82f00f9748afe0a204f0270045980afe0ba05102781380228003041780b805802640c2021008c40120050010004401c008,0x19a5194218d1183a17e41767171b16b7164615b9156214f114b2144213f61393133d12e61282121f11c9113110a7105d0ff90f880f170ec10e430e1e0d840ced0c890bf10b8d0b1c0a850a1409a30971092508b40827079d075106fb068a062705b6055204fc04a3043f03e90385032f02f002b1024e01c4016d012100c800570000) else (0x1b40c105f82bc138087fe07c828410e07ed7053025811c088043811ff81c00df06d035813c07e8003e41e80f106a8324170078fe07783a81cc0db066832c15c06ea603f819807e03e8184092005a4838010006102e01600a0020f207883bc1c80cf043c001fa0f907883b01d00e0066032016009003801433c18c0a604b022010e00f8003c41d80e806782c00e12e05701b809e03e01800bc04c011fd07c83b01b80d506081f2680b403a00f006e03501200528008002080dc06a0300178083e41ae0b704c8250110018ae038814009e03e01800bc04c0200088030011d80eb06e036c19a0c40460132000fd07a035419a0bc03e50410804d02480d4048019002fe83e41d00d806a8304170078aa8110048022809e030010004401800a0047c032010007903a01a00b00500248110070008fe06a83140fc045002df02e016e0b2047821c06dda8e07fc0e006f836819c09e030813fe41e60d806b835418c09602b7b03cc1b00d706a831812c056a403200d00580280124088007b00380100079030815c09e020008d2019006802c0134092011002cd816c07902b80f807003701300665c0ae03f813c06e030017809801d6007002000c205b02c0140041980b4e0db05100e804401ed505c028013209604400636018209904b0250110018ff07e83e81e80ec06081f3e81820be05d82c815f0007f83f41f20e606e03081780a203e44012006102680c00400110046ee2bf83081440420115000fe07d02080e006e0300105c02bc1520a4044021c05198090036017009e04d02200bc040011ff07d83d41cc0e4061028813c09c049022b5419a0a904a022010b1105701b807c030017809801dfe0fa07603ac1b60cf05577839c1700a904400a3ac19e0cb05d027813809204555408802b813c090047822806002f0100044014008aa8110048022809e049018008002200aaa808a0248044014009bc03e010007f03c81d00b003801bf403081700a905102801240910450220050010a603300d806102a8134092011a083e010007f03c81a00b003701afe835414009d04c82325c0ae03701b407c030017809af00ff07c02000fe07903a016007e03888024009a0490180080022008,0x190918c01884182e17d81774170416a0163c15f3154e14f814a1143013da1376131212bc122511c2116b110710a410170f800f370ee10ec90e660e030da00d3c0ccb0c670bf60b850b210ac80a720a1c09c6097d08ff089b084f07eb07950718068e064505e1058b054204df043803b8036c02fb02640200018f014600e200640000)) else (if page < 24 then (0x4001f20f4074032418209903c4001fa0f407602fc17809e04e024811407c8003e41e80e805c02640c2059024f883a41820bc05c02c01400910460220080010b004001fa0f4076038017808003e01840b00500107e837419a0c105f82dc13c0920454001e20ec074034419e0b00384d41f008003c81d80e805801c7e83c41820be0580264081fe0f106783341820b00386b835417009904a022010e018bc838010006102f01600a00208003f41f40f807603801ba0bc04001f00f206803081600a00380107e83e01ea0e006e82000f206803081600a00380107b03b01b80db06c035c1a40cd06202581180560267f83c41820bc05c02c008003fb003f41c00dd04001840b00500107f83041780b80580280081fe0fd06082f01700b70580103fc1fa0f4076030413c09c04902280f9d80cc05e02c01540a404e0240114084ff078837819e0cd063023809d0007f83e81dc0ea07203781ae0c205101faf80f907a835410007d02e01340795406a01f40f205802a8134092014bc820008203e01e00e0060020b802000e206e03401340600119a820008203c01b80d406002f0104001fa0fa07602f00f806102e8157fc1f20e806c03041700b703c700240100079030815c0a004f01800bc0400110066402400f206802b814009e04901800bc02200c0044441f008003c81d80d005801c5e010007f03c81d00d005802b80e38181fc0fa07b0330193d817c0b805b82bc13208701b7a03701b009302a6082f01700b005002040fa079fd07a81e40ebf20f707a83601a80cc0648318184088042015409a048b003800fa079030816009a0490107f83f41e20c905802bc0e1fa0dd030817620090030812408203d01800440117807c01f40f20680308160070035be03f010007d03c818409a035be03f010007d03c817009a035cc04801b00b805002681100600200088023cc1b00d7069031812c07702b520190068030815409a0490047d83e01ea0e406a02d00e935040010407c03c01c00c00415fc1f008503c57f07c03081440788d042813000d9006802c01400920440120050018008002c401a00b00500230110050018008002200c004554045012403200a004ff02e01520a403f01840a2028008e803341820a004882381117c07e01f40e206102a80d777169c1840a202d010807402200f4401200710268080022008a683500e805c02c0154088014,0x1b1b1ab71a2c19bb1924187f180f17ab174716f1169b163815d414fb145713b3135012df1289122611a9112c10c9103e0fcd0f5c0ef80e940e230db20d4f0cab0c070ba30b320ae60a830a4709e409b509040893083d080e079d072c06c8066405da0577051304bd0459042703e803b9032f0297024b01db0185012e00bb00640000) else (0x5c4120088028012008403001400880400180088038014006ee076036c1a00cd06402381180610288120023f00e006a032017009904a02200c20580108047fc1be06102ffe83c41c00d40668320144092048022810c08404001840b005002700c00400110047e83c41c00d406803201860a2049024010c08404001840b00500180080022008ec05e02c014808bcc049022810804c0026b832016e0a6044021c09002f008803e20090044014009004201800a004402000c004401c00a00357e049022810800a0025840a0030010004401c00c0046a03200f206102cf002a414e08403000dbf010c08403e5b0218108036e004302100c1a80860420153b01b80d006202d811804c01b440120050018008002200bd706402dc14c08e044021c09c048fc06a02000fa07a03a01700b00550220053a01b00c30440123e015209904481e2bf0248114086005001be81dc0eb06e034019a0ca0266402400d00580268124060020008802000bbc0d80618258114086042015ae016e0b2054825811408604201fc08203f01b7303381900c7061022410c084024de01f008003f81e40e806802b8127ac19a0cb05d0278138092045440120088038814009a04802100c0050022010006002200c0050012ea155414409e04e024804401e00e7f024811407e02480440137807c03dc10007f03c81d00d0058afe0fe03f4c8224090028afc55504954c0b403a00f00700151502d00e803c01c00543c0b403a00f0070015c80d4066032016808403a011007803800ab404201d008803c01c0050018009c80d4066032010804400a00300122a042011002800c004c0810804400a0030012a6042011002800c00499810804400a00300122e042011002800c00487810804400a0030012c0155412409000844012008402801100600140090030012d010807402f011007002200f0050013f81f40f6066032010804401e00e002a2809402a007003001500245812c05600f006002e006a903480e405a02a014c0855206901c80b4056029810a640b203900e806c03301157f0660132d415fc1a80c205102700a803a011007bb01b60d0067833418808c0264001fa0f906a833417807c,0x18cf1810177916e216b315a714a8146c142313a612e7129b123711fb11b211831154112510f61093103c0fcc0f420f060eca0e7e0e1b0d910d2e0c970c270bb60b530a7a0a0709b10940091b08ec08c7087d083307e9076006f10682063805ee05a4055a051004c60487040a038e031202bb0264020d01b6015f013a00ba00570000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x1ec0d8061825810c08402b5f81fc08003f81e80f205e01f00debf83f01840a203e70033010007d030815409a0490100046000f207883b01d00e4068030815e0a2b083200d00580280134092011002f0032010006803081700aa049010004400bf20e705c02dc1520880145540b0824011405002480c005e020008802aaa058412008a02800c005e0200088028011c00cc04001c40c20550268124040011fd070037417409e04902280c004cb082400a004f0178080022008880240116084028012406002f0100046c00e003f81f40c205702801240419009003401600aa05002480c0040011002fb03781b00d20630218108056c804302100910007883b81d80cf06682c00e1e20e006a034019a0a004402000e806102e01600aa0500180080022005fc07001f40f20710308154082011e006a024010007403081700b005502800c0040011002ea02100f205c02c0154088035006002000b0007e83c41c80dc06803081780b005101f00e15c09004001c40d806802780c005e0260100047e81e40f107583901b80d0067833410e04cb005202200e0064024010006803081600a004f0248080022008e006402000f2068030815c09e0490100044011ac086042015bb01b80d006682300980490228017e01520a704201e006dc00d206302dc132090045021810808003c81840b0055028013c06002f01000440110007d03d81bc0d605f01840be04f8003fc1e20ec06402c00c20510240046000f107703b01600610288047f41e20e0066832018808003c81a00c205802a81240600200088016bf82d814409c01b57021810802ed406401f40f206802c015409a04900a00440111007882640e2049010006402200ee060fc07c02000fa07903b01d00e406803301700b003caa80c8048022810c06802c0134092044018008002200ac8054829c10804801b5482641120238003f41f40ec06a033017806102e81579c1920b805b82a4110028ce043021009dee0b703c81dfa41ac0ce064031c184049c804801e40d005502801240600200088017e010c08403c7f021810807ed805c02801320930446702b813c0900478228023c009004402000c205e02c014009004201800a004402000c004401c00a003440120050018008002200c003ff82e016e0b2057825810e036ff07e83d01d80bc03081740ab980860420133e01c008003f81e40d006102c015c09a0350106603200c2051008f603541a008b0267603541a00cd06502300994107c01f40f20680308160070035,0x1c7d1c271bb61b771afa1a7c1a0b1981192b189e18111794172416c0164215d1154714e414b51451136c12fc124b11c11129109210080f3c0ea50e760e060dbd0cb10c400bc20b5e0a860a470a1809810910085c07a8075f073006b2065c062d05fe05a8051e04ef04c004770421032f02cb0268020501d6013f010300c700710000) else (0x3f81c008003f81b80c205c02c015c0a003e01bd8419809003601700a004d018008002200588838010006102e01600a0020a603300b804f026811007b0007e83d01d80bc030817409bc00cc04001b00c20550280134092020002d501a807402e01600aa04900a0017f81c00df06b032c13c05ef106783081440a004902441140880087003300fa0790308134092020002c001fa0f407003501980bc050027012208e04401f00c2010f807002000fe07903a01a00c205c02c015c0aa020c205b028813c09c049022810c0360035241c008003081780b80580285c026412c09404882200c2041010fc0350198092045021010007d03c81a00c205502480e0029e20b8054829014009104402100c205102480a0021f80a905382100f8036d604801e40ee0370085f81fc08003f81b80c205702080df301520a7042013006d7c0b404201d008803800f00500180092e05701c40d603e01800bc04df80f804001f40f206c03401700b003500ce702b813c090047822809e02fff07e83d01e20e607203081780a203e7c03800fa07903401840aa05002480dc041e20d10668218108011007801fb01aa0cf06682300fa06102e813008b6007003501980c803e81e40c20540280083d81aa0c6057026412c07e030817c0ac02eff07b035c1aa0c604c82580c205f02b5e01f00e8070033c19a09904402000fa06002400e006fd60e006d83441980cb06402400a1fc0ae04001fc0f206102780dc05e026008ff02b810007f03b018409e03701780980237807c02000f2074034016006fa2cb5057f06d02738019808003601840b8058028013408802000658415c06e01b80c005e02a0074b815c06e01f00ec06002f01345821000c004ec06a834019a08c02e8130092045002fc0380102071020de01f008003c81cc0b005501c00de8208402a811006a00c0040017e019008003c81a00b0057026812407003700880173813c090047821809e01186042010f901a80c80628210089fc0fa07b021008803c01c00500180096a419c09e043813803d5c090038813c09a03e01800bc04c020008d702400dc04f02680f806002f01300800237906402400d00580280124040011004001e980cc03781b00b8050027813401e00cd4066032012008604201a00b00490180080022008ce064031c1840ba05382781380860428124022009a403501980c804902281080790340140098049008cd816c07f03c810406e02600b7e02180f8006fc04381f0009ee0f305f02f01760aabe05501a808003e81d00d805b02c015408803c,0x1cf61c5f1bd41b701b191ab51a2b19ba196418e7187717b817141697163315c315051461141813cf135e13151299123511ab114810cb10410fde0f610ed60e4c0dcf0d1d0cad0c230b990b350af60a5f09fb0997096808eb08af083e07da073606e006be067505f905ad05230499040e039002ec024801a3013f011000e100980000)) else (if page < 28 then (0x7f83c41820bc05782640817e08003f81820bc05c02bc10007f03c81b80bc037e806c032418c08802a811400bc009004001e40c205702780bc0400110067c03800fe07d03c81a00c205702a8083e01c00d4066030410e08003e81e40d006102a813409204100a00167012008700e00400090107883a41820a004702200f8010cc05d306d03501840ba02a010ac20fe04001fc0f407602f00fa2208002080f80780380180083c41c00c105e02e014006001f80dc05f7004001fc0fa071034014006002ff106683041400910470223c41820bc05c0280102079030f883bc15c06fb0835019007403401840b805802a814009a049002ff03e01cc0de06b835418c0b604c82580ec056b003fc1e20e4070035419a0c6060827813809904b024010e08003c81c00c205f02800800210007f83c41c80de06b835418c0c2060828813c09c04c825812408a03f015a5c0ff07c03c419a0c105e02e015c078038017c08e0370130047c41aa0cc05e027813808703f01f0099fe0fc06d835418c09904b01f00ad00076035019a0c105e02c014209904381f80f80540206a030814409e04e024811408402a0012f20ae048014007c03001780980400110077f83c41820bc05c00fc06e02fba857f06102b814409e04e016808402e0114001d80cd06082f01600a104c821c0fc07c0200013f810e07e0027f836c1b00d706a831812c056b003b81c00cd063024011c08003c81840b0057028008002190090034016009a0490180080022005d4066032013c09c048021c0d005802a0124060020008f0021c0c0004f807002000fa07903401840aa05001b8083801900710288047e41c00a904c81c40a2011e004802000f206102a814009a030010004400ff00d404001e40d005c02c015408803701a8053901a80cc04d024811408402200500180095c09003880c7a817e0ae05582881159808a0438154092045b020c2051027813804201157f06a030814409e04e0152e014009904b02200f205902afa03601aa0d206682500a948088032012006802c0140092020008801ff41f00e006e82000f207403401840b005001b8083801be0cf03f81800bf4c06e83300d80550280134018005b003801be08003f81840b00500105001f00d405b02b810005402080f0060020e606102d815c0a9053828813c09c049022810c007e606082f01700a9053824811408604201f80f8040f606102e01640a604b022810c08401b7b03601a40c604b0218108056b6051027012408a04200d8009c00cc04302101000710308154092020008e082f01700b005002040f2071aa80e0066024011408003601840b80580280134060020008802bfc1fa0ec06e030417809e04e024811407cee067833418c08e03f81840be04e,0x1f2b1ed51e301dcd1d431cc61bee1ba51b341ace1a6a1a061989191818c2185f1830178b16f415cd14da140e13911321126f11f21167110410770fd20fa30f400e810e040d530d240c9a0c5e0c080b710ada0a510a2209d90990093708de087b0825079a06f606ad063c05cb0540049c03f8037b031802b5022b01c800fa00700000) else (0x1c00c803401800b00550280090028011002fc83a01c80e006a029c13208804201800aa048f807002000fa07903401840b8058028010406a0119a03cc16e0b405981d00780350120052d010c08401a7c03801a80c1050826410007803a01c40b8058002dc02bc1520a004c824410e0280084b819a0b805802b81520a0044021c09c04201f00c00500250110078020004f807002000fe07d03c81a00c205702a8142680b805a028013209604401f40e805501c00dc06a024fc07002000fa07903601840b805802800d4041f80e004001f40e206102c015406a020008f603801a00c404601f40c005d02a8132bf03801a8092048022810808003a01840b805802a8140060020008802be01c00b4054829c10e08404001e40e806803001600aa03c01afe03e01c00b404382000fa07903401600aa03500cda8264051f00d40640218108059ea05f82ac14e08ac804801e40d0057027812406002f00880300119009002c014009e0490220080022008003f883041780b805002040fa061fc07883981820bc05c02c01520a7049022810c08103e01e40c35fc19009e04e0214091f00b604001fc0f2074034010406e02600b5801c008003f81f40c205b02c0142f00f806102e014c096045021810808003c81d00d0058f107783ac1c00900430210100058028013c04001100470024010007f03081600a004f0178080022008bc83801b00d5069033419009404001f40d006102c01500a00490100022f00f805c028c12c08a043021010007903a01a00b1f00c806102e01640a604b022810c08404001e40e806802c01400880350045f82e014e0a004c82501100860420063c41980c2051028012408a04401840a20490087c032010007903a01a00b0050024811006a019008fe83e01e20e006403041780b8050026412808803e81600abfa0f106082f01700a004c81f4033e20e6070035019a0c806082fc1780ae054829c138092048022810c08404001fc0f805802a80f8040011e005702000fe06102e01600a004f01f00bc04c011b082b80dc03e01800bc04c00ecc06402400d006102e01600aa04d02480800220088003c41cc0cc06082f01700a7051026412408a04301f809804000270032012008003401840b80580280124040011003fe033019009004301f00d006102c0154092020008c401980c805802a414809e04e0264120085028012006c0280100046000f207883a01c80cf06683081600a7bc82b812005002780f806002f0130080023fa0f1070035019a0c805702a414e099049022811208604001e40c205802800800230007883981820bc05c029c13208604201f8081f80c806102b8144092048022810c07c03401600a00490220080023cc0b6057029c10c0848003041780b805801fc07e02fb805482641120280084001fe0f907883b01d00c105e02bc132079ff078838019a0c806081800a2049008df01f808003e81d00b8031f807b03981900be05c02c81560a90538278138096045021810007f03a01a00b004801780465c0ae03f81b409e03701800bc01de20cf058028012208e0460222200f106683081820a2050026412408a0308124082020008802000bc00c804001a00c205702a813c09a049d706a82e014009904a022010f0007883a01a00b003e81b7fc1e20ec074030415e070,0x257124e7245023ac232e22ff225b21eb20f8206e1fbc1f251e9b1e1e1d361c6b1bc71ba51b5c1b201a8919ff199c18d1188517fb178a16d81627159014aa14051313129611ff115b109d102d0ee00e3c0dd80d340c5b0bb70b130a3a09bc09310825078d06b5066c060805bf053404b70460033a02c90266018d011000ad00560000))) else (if page < 31 then (if page < 30 then (0x2bf044012008a04302100a004901800bc0400110050023f41f20e807003041520a004c825011008003e01840b005502800d40500118003f41d80dc05e02c015c0a4051023011407caa809004502100a004401a80c0040019008802800bfe0fd066830417e09e04e024811407cf805a02000f207403401600820350120052c20fd07c03041700b405782a414e08604202000f207402c00f006a0300120082000ff06082f01700b001f80dc05ffe0fd07603a81c80c206082e01640a9053828812c08604201f006d55019009004502100f206802a81400920300100044015fe0fd07d03cc19e0c105d81f80f9f00c8061028812409004502100f005502800d40600240100047e019008604201c40d3f00e006a02e015209c04c82100b20550147f83f41f40cd06082f01640aa04f027012408a03e7f83e81820bc05d82c8155fa0f4076030417e0b7050827813809204501f3fc1cc0c206082fc1520a70510278138092045021800ff00e004001e40e806803081700b005002080d40415f81fa0f907603801a80c906082bc1520a7051024c12008c04202000f806102c01540a00350180080032011e006a024011608404001d00c205802a814009a030010004640108055028012406a02f0120080022005ba857f06102b814409e04e010807402e01170024010006102a814009a04901800800220089004201540a004901a80c004802000880168010007e83041760b805a02bc1520a7051027813809204502181080800180083f41f20c806082e0142099049821010207103401840aa050024804400f2008402a81400920300120080028011002fc83a01c00d406082a413809903e01840b205501474030415209904280a3fc1b00c804b024c120068030815409202f0100044010007ff07e83341820ba04f027012408a03e7e83e41820bc05c02bc14208404081c40c35501fa0e006e832011408404001a00c2055024808002200aaa80e0064022810808003401840b8055024808002200ab003f41f20f4076038018208003e01840b0050010700320100068030815409a049010001e8008003f810406e0350180083e010007f03c81a00b004101f00f007003701a80c00414107c02000f2076034016006b6808003a010407c03c01b80d40600240100053e01c008003f81e40d006102c015c0a003501053819c07f03881840a004f023003b601a80b804c825011008703081640a8049d405a027012a08402a0017801a80c1054828013208402c8154051f00e005c028013208804381640abc009904b821c0c0056e0054826411205902a80a3601a80c806082d0138099049022010805602a8120031b00d406402e01680a704e026411008402a8120031ac0d4030817c0a804fd805c028013208802a80d402bd00b8054829c1440a0049022811008701700a0021d00b8054829c1440a0049022811008701b00a0021d00b805a02a41440a0049022811003401400429011006a03201820a104c81a00b005402800c002355029013406402d011408403a01a00b005002480f006e035008802aaa035011408403a01700b005502480900280110054001fe0fa07c83b817c0b703f6602bf84001fe0c105e02e01600a204f0270080022f907403901c00d405a02a414e09904402100e806002a80f006a024008dc0280132096044015402a005e0060828413208003e81840aa05002480c0022005,0x266a25b624c4242c23852308227e217e210d20351f811f111e461dfd1d731ccf1c791be21b311a8d1930187217e8175b16c4163a153a145513cb132712de122011a3111910580fa40eff0e820e1e0d6d0d090c720bdb0b6a0ae00a8a0a0d099d095408fe084d07a9076006fd065905b5051e0479039e02f7029301ec010700a40000) else (0x10007e83e81e80ec06a83341793209704302100fe07903bfe83b01aa0c3046021810804cafc08a04302100920110050024009ec0d50630264126086042015b801900c1050826410006803081700b0050024804400ffc0f807003581980b404001a00c20580280130041fc0fc07903b81d80e607203081740aa051024810c084ddc5a7061028811605a0217603701940c4046021810804ccc05a905100e804401ee006402c0140088038814409360070033012008003e814009202000c80429011006c0320170099049824011008604201a00c2050024808002200a0025001f00b405702a414e08404001e00820300104d81ac0d405b01e40a803e01c00dc04c019afe093aaa08bdd06a02d012a0920420052000ec07503041780b8058029c1480a0046022a000fd07c03701a80bc05a02a414a07c03cff02fc1520a704e821e680b403e815406e03501200531817e0a604f8264110087f807402e01520a2050022811008703c00a0021a80b8054828013208702a00b8050010ee05802a814c08e043021005d5502900c804302100d005802a814009e0490088022bf052019008a04302100d005802a814009e0490088028011b00d405c02d014e0a004e02641100879a02d00fa05502080d40480199a821008802400a0044010005d405a027012a09204502100ab680920450210068004d405a028813c09c04a8248108054e6061030417e0bb054829c14409e04e0248114086003d0010007902080f80780350180083501600a004b823011008402a0043f01ee0f50720350168074fd07c83801a80c906082a414009903001540515501c00d406403041520a004c822810806802a814009203501400440159006802c01540a004901a8090022005c803401600a00490220090028011002c001fa0f9073030817e0bc05d02a414e09e04e825412408a04201f007d600a004e824411c0880084d016807903a01040780350120053f817e0ba05b02b813dfa0f907403801840c1054828013a099045022010808003e01840b005502800d4050011fd076030c17409e049023011408604201339c1520a70510248114084b805802a41460880147f03e01ac078030817ffc1fa0ec07303901b80c206082f014407cec06e030c11804cc105e02e01600a004081c40c3f00b404001e40d005802a80d4062019b404201b80d406602200f00700140060027e834019a0c405d029413c0920450133401860a50430210099f00e006082f01700b005002040e2061f806401840b2055fc06402dc13209704301f00d0061028009801c008003e402c01440a004402100e20610288043200d005802a81400920350120044010005,0x1e391dd51d7f1d1c1ca91c461b951af11a4019e71984193818d5184a175716bf1634161c160415ae1516148b144213de138812f112741211116a10a9102c0fc80f640f010eb80e480d970d260cb60c600bc90ae10a6409e7090108ab083a07f106d8064e05f805af056604dc04a0043d03c0033702ba027101f401b80107008a0000)) else (if page < 32 then (0x38019007d030815c0a004f0248110040008c6a17c07e03681840ba04001fc0fa07403601980c804201e7f836018609604302100ad0006a83041520a004c8240110087040018409204101f00f007002800880300113407e032016c0b403c8120048014bc04d01f00b404c82000fa07903400d40480199a02d012a07d03c80d40480198003f41d80dc05e01e40ea0359703f019c0ae03e01b807c030017809802374014409e04e008ad302700395f81240900086602540d805c0268124088035008803001000588033012409004381400920300100044011550220090045014006002f0100064023ee0c105f82d014e08604202000e804101e00d40600240100053e016807d03c81a00c205801c00d4048014f806402d010007903a01a00b005002480f006e035012002000bf00c805a02000f207403401600a004901e00e006a0240040017200d0058028013409202400a002000bdc0b005782a814c087017003eaa04d02220d806a830416809904b024011408804201d00a003c01b80d40600240100044014008002eb8354170099044021c06a015002d5408883601aa0c104c825812008a04402100a004401a80c00400110050023d01b60d806a834819a0c402a4b815c07f02780dc06002f01300471a84d02000ff07003081820bc05c02d016007d03881bc0c004001580900293407002d816807403000f006a02400a7f83b01900c104f027010e07903a812006bfe0e6072035419e0c806303041780b605a02a814409e04e026412c08703c81840b2048bc03fc1f00d506783201820a9051027813809904b023811008704001a00c205902400d4031fc0f8073035c1aa0c605b026412c07f03b01840be056f807002000fe07903401840ae05001a8083f81c00d6067032012408a04001f80f20680308124040011b405802801220880438138098034e006c03541840b8051028013209204502200f206002c8124031ac0b603f81e40ef1107c03b81c00b404382000fe07903781a00c2058028013809802e0106a833418209d04cde02900fe07c03581900b404382000fc06802f81600a0049008de02900f806402000f206802f81600ae05002480d4011f00ee05c02c015208804381e009c02e0146082841320710288126bf04401200870280124060020afe17807f83e01820b4054828814209904382000fa0680308126200e0048021c0c005002480c00417105702400dc05001f00c005e020008803bfc1f80f907703b01c80cf06082f01680b0055028813809904382000fc07d03a01b007c03701a80c004802000a4001fe0fa07903b81d80eb070035819a0c105e02d81680b0055028814209904902280c3fe0e006f83681ac0ce04f0186c014c0880380198092048022810808003e81c40c20500248080022004f407603701b60d806a833418808c02a0133b01b80db069833418808c0267003300c00490228016f41700b0054828012208804380a0021700b0054828012e091044021c050010d105a7061028808403a011007a000f907b03cc1d00d806a82e3601aa0c104c825811001800afc83981c80de06a83201820a9050826411008703f015809002888026412008802c814009004201800a00440200088038014006afe0d6061028813c09c02b6db33015fc1b40a204f0270074022ff06d83601aa0c604b02400ac010,0x25c6253c247b2425232522b4221c21b8215420c9208a206520331f9c1f111e911dc61d3c1c711ba61b291ac619831913181e17bb174a165515d7154d1434130d125c11d2111410a40fd90f9d0eb70e7b0daf0cfd0c730c2a0bc40af60a8509fa089307790716063005a6054304fa047d0400039a033602d30208013c00e300700000) else (if page < 33 then (0x1c00cc05a024811408403e81e40c204901a0083801980b6051027012408a04201f40f206102480d80410007e83e81aa0c50528256aa036017009904b025012008a04402100a004401a80c00400110050016bf03f01e20e806a832418c0c1050826412c08804382100f805002480d4060011fe07e02b810007c03c818409e0370178098023fa0f107603981c80d506103041780a204f027012408a03e7803041520990147003541920c1050826411008703881800a3d00d806a832418c088026811400bd00e006c03541820b803e01e00c1a00b805782a4140091044021c0519c0ae03f81c40df7e07f035816c08003f81e40dc05e01f6c0354192090044021c0e2061028ce024010e03500c8054021d00e006a832418c0b404c824812008a044021010007d03601840a00480180064023c00cc04001f40d806102c014009a0440100047a01700a9051028011008703880c4051b00d7069031812c07f030817c0add80d5067833418808c02e8133e019c078017804401f7807e03e01ac0b604001fc0f206803080d7e016807d03c81a00c205801a8090032014f806a8304140099044021c0f004101c80d7f81f00e607003601ae0c605b025810007f03c81d80d006102c014006a020e006082f01700b005002000fe06102c014009e04101e00e006002f010554088030413208a028010406002f01000640235501f00b4048022810007d03c81a00ae05001b80d406002f0100044014005d806b83481a20cf063029812c088043815b681820b805b829813c09c04b0248114036019cd01b00d506082d01520a704c824011008703a00f00480180084d01aa0b404c82540e803c01b80d4049bb81840a204e016808403a01100780398e016c0a204f027006c02200f00726c11005b02400ec05001c00dc06002600f804401e00cb883e01b00d506082d01520a2050826410e08003e81a00c205002480c2680fe05b02d010e07e03a00f006a014bc03e010007f03e81e40d003701ae082f01700b0053828814008c0440218108071018f4036019e0c90620220091fa0ec06a8324144092046021810804cff06c03241820bc05c02c014e0a004c8218108078fe04c825c10c08403c81df0416e0a9045821810802ed706482e0140099044021810803600c7c038010007f03c81d00c205802b8134070020fd07403601aa0c105c0218108078c105b82c01540a6047021810802ed805c026412608a0440218108011005002400df80e005a024011608403e81e40e2069030813406a0240100046c20cc048022c10806c02e014009a0300100044019f80e006a83301920c205c0288138099048022811008604202000d805c02800c0041cc0d6067031c184086042013f601aa0c404981f40c205db082400e204d01000440117807c02000fa079034018406a019ff07e83b01cc0e406a83081820bc05101f2000ff07d03d817c07e030817ff81f00810388187d01c80d806a83481980c8061025010c08402a0127d01d20d806a83481980c8061025010c08402a0126c20b404801d00a003c01b80d406002000a0044011fa0f906c03541820b805481c40d2049,0x237d22e6223521de20f61ff41f5d1e9f1e631dd91d691cf91c891c4d1bcf1b5f1b0919fd196618e91879181617cd174216b8162e153c145713bd12c8123e11a710db105d0fdd0f6a0eb80dd20d540ce30c3f0be90b6c0ac80a720a1c099f090808980828079106c60621051504b2045c04050394030a02a6026a01c60122007d0000) else (0x7e03c41c00d406483041780b405802b81520a7050026412408e046022811008704202000fa07903881840b00500180090040011c105e02e01600a9053828013a0870207e83c41820bc05c02c014007d038f883801a80c906082d01520a7052828013208c043821010007c03c81c40c205802800c0023fa0f106a03041680a90528280132096049022010807c03c81c7c41d80e407003501920c105e02d01520a7051028413208704202000f20710308093f41e20c1058026408003f01b80bfc41d00e406c03501920c605c028813c09c04c825812808804382100e37807c03581a80b604001e40e805802a00d7801aa0c906082a413208704001e4051fa0f107403981c80d506483181840c1052828814209904b0248114088038f003241820a904c82000f207001449822810c0840050018009840a204302100140060027e83c41de0e806082c015e0a9053826410c08404001e40e006102780d4040011fc078832414008c04401f0021700a004c825811005501a8057c41a80c906082f01680a90538288140099043821010007d03c8184048021008fe03801a80cc057024812008a04202000fa07903081600a00350100047801a80c906082a414009904381e40c20590145002000e806082e01520a2050022010e08001c00d405002000cff03a01c00d606a02e016c0b4058022010e08003e81d00c205802a811006a0280120080029fa0f107603a01cc0e407003501920c206082f01600a204f027012409004502000e8070030816008802000a0043f01a80b4057024010e08403e01400920240100047801a80ce06602b8124090045021010007403081700b00500248080022008fd07883b01d00e006603241820bc05c02c015c0a905382401080700300098040011fd07883b01d00e006603241820bc05c02c015c090038018006e02601000475019807d0308177a01c80d806a032418c0a204f02701100870420123501680a204f027012a0870427003501980ae049024011408404001d00c205c02c0140098020008f203501980c505102781380870420137c41920a205002301100860420043c41b00d506082f01700b4058029c140099044021810808003c81d00c205801e0090042011fc07883b01d00e006a83241700a204c8240118088043021010007d03c81600a00350107e038010007d03c81840b005002680d4041fe0f107603a018208604201c005dfa0f107783a01820af054829c13208604202000f2070030813c0780350100047c41de0ec07203801aa0ce06103041780a9053828810c08404001f00a0020f107403801aa0c906303041700b0052828013209504401f00c0019fd07883a01b00d506483181820bc05c02c014a0a004c825411007c00cfe83c41aa0c5060829412a07ce00660144092011f107603981c80d506103041780a204f027012409004501f0021bb81e20e807003601aa0c906303081820b40510284132096049024011408804382100f2074030014009a04201e00dc06a02f01200880400110050016aa03c41d00e006a832418c0c105a0284132096044021c108074030014009003c01c00bc048011fd07883b01d00e006483041780b805802b8120070030013406e0260100047c41d00d806a83341920c60447e03801980ae04001f40f206102c014006a0310100047381980b405702400fa06102200d0040011,0x261b248024032393226d21a2209620261f411eb61e391d471cd71c811c2b1b2c1ac91a661967188217eb171f15f9149213ee12fc11f010fe10c2101e0fbb0ee30e660df60cd00bb70b2d0abd09be08cc07f4070f06ac067005a503c60290019e013b008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2162 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7369+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7369 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7369 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7369 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7369 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7369 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7369 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7369 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7369 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7369 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7369 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7369 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7369 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7369 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7369 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7369 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7369 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7369 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7369 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7369 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7369 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7369 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7369 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7369 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7369 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7369 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7369 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7369 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7369 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7369 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7369 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7369 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7369 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7369 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 50, refAt (2112+i.val) < 7369 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2162) : refAt (i) < 7369 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
  · by_cases hp17_25 : i < 1600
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
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases hp25_29 : i < 1856
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7369, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2162) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7369, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2162
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x861019580ca41346077b00a5801240f2e0109084f805dc02d6017d06298238c198e0a1103d88322c148e07c9030c8406c0e660191065182b44051a0281014382f2c19220d1107c3404260f2e0c5f00a58110c090a02d703028238c1916010906518291c205e0cc701cf805ac20b901098405817f417de05f102878178418be014b01b7804240662032d05498387c18c201ad00f78222c030702ab06fe4042604820cb48024c433420e2048507628061c18be080b043080ca41346014b03bd80cac08860e5f073b8347c06de02d701a581fdc0ffe080304838239418c6050f00cf80124196a010900c181f3c061a102d03cc81ccc060a0363015382fbc038605f3005881dfc0bea01cf00e9835f4131e0c59061f40c1620e204850762832d40a1e080b043080ca41346032b01b780b5c069608030472831841c360069058c812d407fe0ca30120802ec21ad02a781b78202c05ae1071024280d2c10060861048383b14030e0c6303ff843341cbe0e77022180cac065209a302878067c11ca07f70024832d40212018303e7840b4060e0c5f00a58329406c602a7005882fba02130c63062f8052c043a0ff105ac81184191601c303cc81ccc039e0d3305c18217c073e01090156c40bc194501838838812141d8a0187072f8202c10c2036f016b82394120e034b040181ffc0fee10cd00cf80124196a0c63028780ca41346032b0221839dc18be01830508817640b9605bb02d4802cc11c60bef0645816c404820ca301ff82af4148e0c9908118331a0483077b068b4064e002601f3058e4060e20e2048507628061c1cbe080b043080dbc05ae08e5048380d2c100607ff03fb84334033e0049065a8318c18be032904d18052c0ef6032b0221840b40f32073300c18070c039e0c9105c18079c103207b10672834b411c60d7c80c1c41c4090a0ec500c38202c10c2032904d180dbc05ae034b04018241c18c6102d0399843340f320e5f047281ffc0fee019f0024832d40a1e032b02218317c1aee018306308386c00d20b19041e820fc096a02ad01ff8106419460df906c64060e064e1071024283b14030e0c5f01b78202c05ae034b040182184120e0c6308168064c1fd6018303ff8143c1aee0461086681e641cbe08e503fb8067c00920cb501948268c0296077b01958110c1cee0d1f065280ce4060a0333040c81ec4201a099d0120826e41ede0c99025a808a40f1a071901ff82b9403c1033386318317c1346014b01568205c0832100d0120832640462022d06c640c160ffe0c6302878200c1aee046103cc832d41332032904d180cac088600b3005882ccc17de0e1f05ed8424406fe01f1015682064133a09b9025a813ac07fe0ca300d68217c053702a3014d40ab6196a077b01e180f1c03da03ff00f0c333c1945004986318143c18be032904d18052c0ef6032b0221839dc090a02d7040580dbc0662032d019983184014e01e1002481f3c060e102d03cc81ccc054e01c300e783244170601e7040c81ec41a5a0d7d05608238a03cf1085069980e7c03cd02a786318110c18be046100c482424201a102901204078618c60c5f01948268c0296077b019380c9406560e7701b7808741fe20b59054481184191601c303cc81ccc039e01d706be8316419220b830696840741d9a07e68024c3184014e0c63028780ca41346032b0221807840cbe0a110806817640b9605bb064c8238c113a022f0645826cc049600490121c0944170501e186308029c18c60c5f01948268c0296077b0195840b40f32073300f0820640f62100d064c808bc0482045b023084064038502418631840341932050f062f82d94133a024b025a8098c07fe01c500fac06b4194501e181948268c0e660799062f8052c0656044308428078403860d3300e780e7c170601e7808480f0a03c30c6100538318c0a1e0c5f01948268c0296032b0221811841aee0b6500f0807b40be60e1f0549808bc2046104d06634078618c604bb06308317c18a603c30806810641932022f0811813741b19019f8866841c4090a0ec500c38317c1016086101948268c0296077b01958110c06de02d701a581ffc11ca0e5f00bb805ac02fa08e306638322c148e079906518067c196a01f300098217c0416007f0049804dc04120241012180784143e0c610034801dc16760dcb064c40786148e0ca306318143c08860e7703a981ffc05ee1091004580f0c0efe083f01d683aac1c3d019f8838812141d8a0187016b8317c02ee016b06638291c1946080b043080ca41346044304718322c0e6610cd03cc80dbc02fa0a11062981ec40c3207c906318143c0296077b01958397c1cee0d1f01a581fdc0ffe0803047280cc4065a0333080683184193200a70117806b403de0dfd015680aac054602a7015480824038e0c9107c383ad403c201e706bb840e4113a09b9004d802640f1a008301828066e13160c0e80c3c433406de080b016b841c4090a034b03fb81d4c0ffe080307628239410c20e5f03d581eec0f6e07bf019780cf421a208f9037c836ec0d3e0c65034580864007200a700fa837a41b460acd03cb8437c0f060e6d052e8066c030e019f03718100c17120655034581ddc012a0d53012a81a7c0f06079706328029c0df20039010c818c40cee06c5039883a141362097f00f68078403ce01ff069381d541a7e0c2b003b800440ddd0acd886d81c2a03eb068b03bb81a7c014e06f906dd800e4043203250193829cc215210d5021f8112c0892070101198092c04a60255057983d4c0eb6077f038582fbc0a1e00c9003d82b3403ea06ef082dc0ffc096908f988688433406de080b016b841c4090a034b03fb81d4c0ffe080307628241c11ca0861072f84364217a105b047c8052c218108f981b780b5c20e20485047281eec0f5207ab040580d2c0ea607ff07628241c10c20e5f074983a4411f20651005380864218610dd03cb8437c21c7078300c58297221bb02d7086d843122183080303ff81d4c0fee10d9019781edc0f5207ab016b8202c06de10dd08608437c21c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2150221805dc02d6017d04718331c06320c8b04e380bdc03220c6100538297201c7044303ff8200c18c6050f057380e54073608c502ef816ec0be600b1006782cd41c7e0c53006d80d8c0b4e109100718318407860d09041f840341931004982218397c20e2048507628061c1cee0d1f062f8433406de080b016b80d2c0ea607ff04018241c11ca) (ReplayFast.packedGroup 1 0x126100609070472821840886004908188428c01c60797086f808540f06010908508317c0296109f084e8167c14aa0c8a8084c39dc0f06))))
def a0 : List (Nat × Nat) := [(36,0x7883a01c80e006a83241820bc05c02d01600a9052826411008604202000f207103080d4050024), (132,0x3f01e20e806a83241700b4050026411008604202000fa07903601840b2024), (193,0x16108003f81820bc05c02bc10007f03c81b80bc037), (195,0xe0064830415209904382000f2028), (201,0x11105701c409e03e01800bc04c011), (205,0x4b01c80d4066032015808402200f006002e006), (240,0x19c0ae048021810808003881b00d00300178098040011), (243,0x1e20e807003601aa0c9063022010006c03081700b00500268080018009), (250,0x19c08604201fc0c205f), (288,0x15c090038813c09a03e0178098040011), (289,0x5e41200710268080022008), (333,0x8883f810007f03d01b80bc03e), (342,0xe806c0324188088043021009c048), (2093,0x8003c41dc0ec074033c1920b0), (2161,0x7e02d010007d03a01b00c205501c00d4048014)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b00bc805140b4e0511046f82ffc115e04b3042681734215a0b6f08594169e028a0007035081a34198606fb03c181dd404420031080182292066703270192842a4065207af03d481eac03ce044b022481a840c660b95034681bec1866022104af81c240cae0775037d80ca40656018b01994079e215605d10599401ae00a2036f016b841c4090a08e503db81ea40092080b01a581fdc0ea607ff040183b14120e0861072f801ac080a05a700f383d3c0cb2044901828232a0b4f06f9038483cc40e1501e7819781eec0f5e07a903d58121405ae080b01b78169c0dfa070f0351835740d1e051102248240c17fe10c3046282aac044a01e682d3c0cbc0f76033b03d780b5c1016036f028782b9c072a039b03bc8033c060a043f0225811240d420cc3037d83d8c218608c507578075c044a04ef06a682eac1e3201c88182c1eec067607af01b783d1406420f5503f583c5a00d7005101b780b5c20e20485047280cbc0f7e07bb019d81ebc0f5207ab00248202c069607f703a981ffc10060ec504308397c06560329019280c9c2152006b05398195c0c860651032c8144408920ec705ff81304215610d505998289c20c20da9085b401ae064e0325085480ca4065607bf03dd801ac0df20dbb034f81a2c0e12070b073e81dd408920ecf086a80c1200d703270192842a40652032b03d781ea40f56006b037e81c3c19f606a3031b834140d1e04490619837ec0eea10ab0599805141df1006b819380c9421520329019581ebc0f5207ab0287826b409e604f105d5801ac089604490350818cc172a068d037d830cc0eea022504af80cce1cea0cd50182c101c11a9006b83d481eac215610d5059980514000e017902e68235407fe040308594014606de02d708388121411ca07bf03db81eec0f5e07a903d5801241016034b03a981ffc10060ec50483821841cbe0443003580c8415560305071b8167c080a0f4f03848110c065e07bf024280b5c1016036f00318014406650405820280bba0b3f044302888240c16ee05b504de40cce210a07af03d481eac0c660b95034681b941866077503ce806440286033306c240c160f76036f016b8110c064202f7019781efc0ea607ff02428202c20d60171038781a8c1aba068f02888240c16ee08c502de8431403cf00bb003181dd41d5d0171822181ffc2125006b816b812140f7e0443084280cbc0f76033b03d781ea40f5607f703a981ffc1006036f019580ca4064a032700358433c1b5a017103cb8079c14e6065703218191c0c7e064d08318144416ee0783052f82984032208ed008ec0a2c050e01c300828047203cf03290197836b40656044303df81eec0f5e07ab024280b5c06de0051034f81b140cee0943063281a2c0e12106f03c182ca40a220b7706198296c02160b330090c172c014a10888028c1e5c065e0dad016b812140f7e0443084281eec0f5207ab01b78418c00a206e5060381a5c1aae051105bb81e0c14b6010b05998172c20bd010b822180bdc08460b6301e18024c1f51005182218418c0f2e073300c880144038601e70808401460322073302218418c0f2e0dad0842804141742011d00288042c03b60121018e829140786088b021180c1202e30327019280ca40656044303d781ea40f56106b084681c3c19f606a3031b8341420c605110619841dc16ee03c301cf8108c1df20b328035c0ca4065602d7024281efc0886108503d78202c06de01710035829cc0cae064303268144411be078303ce8064416ee04b302568213411da03ff0203827340516064f04f682df200d70171019480cac05ae048503df8110c210a033d019781ebc1016036f003581a2c0e1206e303ba8144411be0b770259812b4109a0de101ff8273409d706ef05be8217c00260e19058e401ae06de080b016b812140f5607a903d781efc065e0443019580ca4030e006b03ce81ccc0322014301998070c03ce01cf014582cac0eea0e11033d81a3408330511052d40cce210a01050199401ae05ae048503df8110c210a033d019781ebc1016036f03728355c0d060511046f82ddc096604ad042680ffc139a06dd003582df20667079d0399806440286011d00ed80484050e01c7019984204060a078301d6c088c04f90333852280ffc021604ad05808144406330775034640c16054e0b7703468217c0de102a7828681444051b071100cfc06b40de1010581cf8041407850187884282d5411aa063305ca81c240d1a06e501ff830cc0f3a019103788257c20da0b2280b8c0c9c064a0329022180cf4065e033b03d781ea40f560485040580dbc20d6108d083981c3c1aba068f028882ffc11be04b902598299416de0b7d0379801ae04760d388024c0dbc101602d70838812140696075303ff83b14120e08e504308397c219a0187062f839dc00920c5d00b8801ac2146014b00718437c170e0cd7073480a2c0506039905ee8018c15d60c99071f806ac007a0cc707a98409201c70c5d073b81ffc1016036f06318143c072a039b02dd817ec14da0e3f07ab801e60fd608688035c397c20e2048507628061c1cee0049062e8086418be0171086680dbc101602d701a581d4c100608e5043080cac065209a303bd8052c01c60c8b003c8100c0f06018b073483c2c19aa01c302878182c039e04b50779831641076006b070d834b4219608ce8071c317c1346014b03bd8397c1cee0c5d010c805c41a3e079904f2806241b660ed700cf8073c03b60cd5018b831641706096107af81ec40cda00e3060b401e618c6050f062f80ca41346014b03bd80cac1cee0c5d010c805c40fee075303ff8200c090a080b06458100c1e1604b5041d8267417560cd500e18073c18b210c90035c0744039e01fd03bd832440eba076b0146832d40012006b003c40a361cee080b01b783bcc06a605fb05f74067e18be09a300a581dec18ba017103cc827941b660ed700e78076c18b20b83080e81ec418a600e3830182c2a00930e5f0838812141d8a0187073b8317c219a036f040580b5c069607f703a981ffc0091) (ReplayFast.packedGroup 3 0x1cec018c065e07bf024280b5c0d42063305ca81a340df605a7061981dd404420ea300c580f0412be0407066a40cce00d6005101b780b5c20e20485047280cbc0f7e07bb019a81ebc0f5207ab00248202c069607f703a98200c1d8a0861072f80cac0652033302d8816a4087e044b022481a840c660b95038481a340df60c3303ba8088403160e6904af833540072040700a28050c141203c5037280e74217105a9824280ca4101602d703dd81efc065e033302d880c9c064a10a901b784354215605a90599416c60cae064302888237c17fe02230799416a6090a02d702d481be40d3e0709011081e0c1d0905a9800380ca40656032f03d481eac090a))
def a1 : List (Nat × Nat) := [(36,0x7003241820a904c82000f2028), (40,0xe006a83241820a904c821c100028), (53,0xe0064830415209904382000f8028), (60,0x6e835016809504902100aa035), (113,0x3c41a80c105a02a414e0a5050026411008604201f00f2071), (130,0x7403601aa0c906302200b2045), (133,0x2bf03d41d00d5064831816809904a824011008703a014007803701a80c0048020), (142,0x17d07403801b00d5066032418c08804001b00c205c028013404000c), (144,0xaa80f107403801aa0c906303041680a104c825811008704201d00e206002800f006e0350178090032011), (184,0x7e83c41d00d506483181820b8058029414009904a82200f8019), (195,0x7e83c41d00e006c03541920c606103041700b00570288124090045022010807d03c01c0040011), (207,0x1f00ce03f81e00c205f), (243,0x1fa0e807203601a80c9063030414409e04e026412c094044021c10807d), (326,0x1fc0f806701e00c205f), (339,0x4041e20ce06081e00c205f), (386,0xfd07603901b00d406082fc1780b4054829c1440a004c822010e07c), (396,0xf805701e0062011), (409,0xe006483041520a104c821c100028), (462,0xf807883801b00d406483081700b4054829c1440a004c824812008a043821010007d03c0184032011), (470,0x17c07e03d410007d0360170078035), (514,0x7883241600a00488238118088), (524,0x1f20f107403601aa0c105c01f40ea035), (629,0x10007f03e41c00ce06082f01700b00570284120087037018009a0300178098040011), (719,0x3e41e20e806a832418c0c105e02e014009904a82200f0019), (728,0xfc07883a01c80d4064830416809904801f40f0010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80302428202c021602bf016080ac4096604ad037c836ec0d3e0c650345829cc0e1a04950201800e40dde06e307a98024c10bd010b819380c942152052301948147c0656052b02ae80cf40a5a032f029981efc0a8a07b7028e81eec0a4e0335029c80cec0a26059103fb81d4c0ffe08030242815cc05ae051b02b780dbc0a76080b029b8161c0216043f022581124062e056102b1816040a5202b5010181a8c1aba068f038581bf40e0a09c1016580b34056e021904da8270c0af204b30256814fc072e058b0389815ec1bc2049502808100c080e03bf01de8032409f2057502a981bcc0ada05510373815540a8e0541029e81614121605168101c16040b0e10a9029180cec0f5e07a903d58144c0fee07f903ff8200c135a0f57027982ecc099a085304188213410a2057f02ac8080a056b031701938144c14e602cb025680efc14e90203840581214056a057b02b1815740f7e054503db814740f760527019a814e4067a032f019d81ea40f56053701cf8081c040602cb037c836ec0d3e06e3007981cc41b32003900ce82e02073f0551029a816140a3e052b0296814cc0a2605910242815cc0ade053b0405815e4096604ad06f080ffc080e03bf01de815d4093e055302aa8151c0a820ee103f38207408b2082102b68159c0a9a09d1085840ad60f5207ab02898100c15c204ad077080b2c02e302b503864042e064e0325085480ca4065610ab086a80c74096604ad02da80ffc0806040701cb8042c02af10b5032c4042e0b5e017f02e780c9c064a0329019581ebc0f5207ab04ce82ff40b92046d040f82ecc099a081d0426810ec021606430328841840c9a064f0506836a402a201df0502829ca021707a903d58001c02160ac7030e81a4c0cf6069d0619802b40eea0aad0090c027c1679010b8003805fc0f5600b3009083f940eea010b0341404860166017f03d48027c02ae011d06d4800c600620150808ec3d840d59010b83d481d8c0eea068706d4801ae006209dc8028c0cf4065e07bf03db81eec0a2607ff04018121405ae080b01b78110c210a005101ca82cd406420405006c801ac0b3e018700b881c3a00d707ff05da8378c21290051816b812140f7e0443084280cf4065e07bb019d81ebc0f5207ab028981fdc0ea607ff04018202c06de032b01948014400d6011d00c38237c17fe04b901b381a7c18ca0783053981eac0d8a067703d78250c16520c33016b8121408861085037181a2c0d3e04b9026180ca40656080b01b781dd4073e0db50085804840639039f834581dd40f5e04b305328378416de04ea81b3c1ebc058a02b3053282df2030f0513038481a340cae06e5016280acc058e07750259812b40e220de101ff82f841a2a06f0808ec0c9c064a032901958110c210a07af03d481eac0dce108d0387833ec0d460637068281a3c0e16014305ff830cc0eea107701e180e7c084610788035c0c9c064a032901958110c0ffe080305aa8433c20e60187032b401460652032b016b812140f7e0443084280cbc0f7607af03d481eac0a2607f703a981ffc1006080b0028801ac057e02c10113812b41b76069f0362819dc0c620943063281a2c14e606e3020381e0c2115006b819380c940652032b016b812140f7e0443084280cf4065e07bb019d81ebc0f5207ab02898202c06de06e70846833ec0d460d5d034781c2c02860775016580b3420ee04b301cb829141bc200c9068a81bca00a30327019280ca4065602d7024281efc08861085019e80cbc0f76033b03d781ea40f5607f703ff8200c1016036f0867841cc05820c650857829ca0093036f040580b5c20e2048501a581fdc0ea607f903ff8200c1d8a09070472821841cbe004900288317c1cee0c9b02888112411be0bff041e8213400d60c5d01128132c076e011d01b38206409da083703c68134c0966048902ed81f1c142504d3841e82064106e089502468386c194604d3080a40ede08920511073b8428c118a090301cd83a5c1506077907f040d9e20e20049024283b1400a20c9b028882ffc06de080b016b8218411ca090701a58200c0ffe07f903fb8397c1cee006b046f8213418ba02250265820f408920c5f019580ca4064e0ec7008e820640b520e1b01b280d9c09a60bef02d8820640b7605b3046a80ffc076d05a984d18317408920511062f8121405ae080b01b7833dc112a04030203812cc1916077b076b81ec41ebe0ed9050840476064e084d073b83174044a04cb041e81124090a02d7040580dbc023a0e1b01b280d9c17de05a902d8c0c741422086882d4c31740892051102dd816d4115e0c5301e3c2ec41915011d81948268c06560c5d02248144418be0485016b8202c065a0c61008e8205c18a603c700a28100c19160ceb00c48228c01ca04b305d68075c03b60a0b01a9832641d6a0bee808ec3174109a0c5f067b82254080604b30645833ac1761006b864d8144417fe08df0426820f408920c5f05aa8130c18c60783008e8428c2056039b064b82a0c00d60365040c8386c06e604f7844a83dc2023b0c9b028882ffc0986044905aa8237c109a083d019580ca4064e09a3003582064106e011d03e181f840c2e07c701ce8386c178a04d307b88331c091a03bb852b8328a073b083703c6822540966048907b882bb409ee033382f280d52023b083d040c820dc0892051103d882844023a0e1b01b28134c072e05bb02d9812cc091a03b6808ec20640f6209a306318317c19ee089502018101c077604b306458404c0ef60799080b401ae18c60c5f08428322c0f3a073300c88050c023a027c8028c012406de080b016b841c4090a034b03fb81d4c0ffe0ec504838239410c20e5f03d581ea40f5e07bb03db81efc00a2006b019981014073a044b022481a840c660b95038483d3c198606fb0861830cc1ea6022100c58257c02b20e8b00a8803d401e603c5020181b92073b07bb03d781ea40f56048501b782aac1c6e05b102d380e740e1105a782888237c12060bff01e0c21340b7a04ca81cec1ebc0f5607bb03d480e741555) (ReplayFast.packedGroup 2 0x3ff020181bc4093e06e500098217c1de20b1c80f3c42a40a2610ab086a80c74096604ad02da8100c080e039700f38055c030e08df05ff821340b9a04ca80f3c42ac0b6a10a903d781c8c0f5207ab02898079c133a0bfd02e4811b40fca0f2302e98122c05a2089f035081b1c0cf2063303468195c0df60ed506114042e0652032b01978144c0ea6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65703848144c09e604f1011282eac1d1604cd04188213404060d29080480aec072e0a3301ba8207408ae0ab1028584294094e03c48101c195c0d1a07750259812b41bc2) (ReplayFast.packedGroup 0 0x15ac1bec0d42063305ca830cc12be0039049082d2c0e32))))
def a2 : List (Nat × Nat) := [(24,0x15406a01d00b805802a811006a019), (36,0x3801920c10548264100028), (40,0x3c41c00d506483041680a90538294144099046021c108081), (53,0x1a80cc05a01d00b805802a814009a04401e00e006a019), (133,0x1a807883801a80c906082d01520a705282881420990438210102079), (142,0x26c0d606a02d80f205401f00e004c019), (144,0x11105b01e40ae03e01c00dc04c019), (171,0x7e03501680ae048021c10807c0280124048020), (184,0x1fc0e004081e40e2060), (195,0x1f00f107603a01c00cc06483041780b805802b812008103e81e004c020), (243,0x3c41d80e807303901c00d806a032418c0c105e02e016c0b405802b814409e04e026412c090044021c10808103c0098048020), (257,0x4001f00f107603a81d00e606483041780b805802b812007803800dc04c020), (346,0xfd07d03e01e20ec07403981c80e006a032418c0c206082f01700b405802b814409e04e0264124090045022010e08404081f00f005801b8098048020), (409,0x1e20ee06082f81600af05502380e2041), (435,0x2000f907b83c81e20e807202c01440a104382040fa061), (462,0x4001f80f707903c41d80e807303901940c206082f01740b005782a8144099049023810c084), (477,0x77835819c0c70610218108057), (480,0x1f80f707a83901a80c105a0264082019), (483,0x1f20f707a83601a80cc064831818408804302100aa048), (617,0x3e41ee0f207883bc1c80c7053828810c084), (635,0x3f81f80f207883b01cc0e406102e815e0aa051024810c084), (723,0x1f80f907883a01c80d406483041780b405002640f0019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b01b780d3c0ea607f903ff8120408fe07af03d081ea40f5607ad004b8192c0c8606410323818440c7e065b00bb808540f060da7060c8257c077e026301578095408ea013f009c81934078a064f01e480ffc0fce008903228031c014e0b63004783f4c010a0653043a809b410dd047587df84274038a0653032680f14035a01b503278116607fe0af681dfc40cc153203bf03224025e1cbe004908388121c0906050d02878128406560329016b80d94095202d3040580dbc069e0801040181ea40f560097036d818ec18760c3706e281a44028a0177021d830cc0eea06e905568073c023201c3008680664169e03d8804bc397c0092107102438120c0a1a050f025080cac065202d701b280e34064e0325025480b4c1016036f01a781d4c0902047f03d081ea40f5607ad004b8051402ee0407021d811640d2e0c7107b98420c042a078307df82b0405fe03af07e98024c13ea0b63004681f9c15b6107c822cc10ec080e014503a981ebc0f5a03c501e580ffc106e04590563819ec0eea0fa900e78338c0896069c822cc101c02ee0145010a81e0c1f7e0089021f81dd40892044b817f8110a089307af03d68414c1f0a025107d44110e075e0b44821fc3efc0cfa0689011780bfc075e104c821dc05dc028a109d055b82b1c0cf601cf03ba83ea2080f017700a281e840f5207ab03d68100c045e0231057f8362c0d56067d00018391a0807017700a280b440cf6068500e0c2a64035a0be8804bc397c0092107102438120c0a1a050f025080cac065202d701b280b4c0e460695035c819bc0c4a068103ba8025c190e03bd036683efc0f3a0191084e81b4c15a2017d017f80ebc05020b6b06364025e1cbe004908388121c0906050d02878128406560329016b80d940d2a0783010a81a04071a03270192812a405a6080b01b780d3c0ea607f903ff8120408fe07a903d580974012e008903548031c014e085b015780954051e0ff7004780bdc010a036d00a180f14079207e7043a809b419fa01c1045d40db60d52022f07df81b4c05fe03af0826805f417d50089817e82bfc06da00a7042d8022410d90097834a81e0c042a04830240811fc090e03ff01e281e7403220143056880a3c012e103303544025e0d2a0487024183efc0da602d3017e8025c123503ff83fc81ffc0f5e07a903d581eb4079603c9041b8340c0fcd03c584008200c190500978340800540f720775034a81d4c10060483024381ebc0f5207ab03d683efc0da604d504fa82a740fce0af9040782d34018e00a7042d809541b9a00970047409761cbe0695010a81a0405a607a9064a81b3c062e013d0009807ec035a09eb00988299c076a0aff00978097410b5036583d781eb40e2606d9032c833ec0d460d05034781c2c00a2014500bb81dd41f52000307df836fc039e0251046b81c140dce01c5054c811d404620af6816bc0e34064e0325019480cac20e204a902508143c0a1a02d3040580dbc069e075303fc8200410060483024381ebc0f4207a903d581eb400920e5f01ae80d640f6a02e501738014405ae06d506dd81a7c0d8a067703188250c14e6070d03778000c042a0783059481dd402760a8106198094401260fd1042d8039c01e20729035881b8c07b2008d02298410a05af00490838814340a1e032b01948128405a6080b01b780d3c0ff2038d01ac80d7405ca005103da81ee4064a048302438397c05ae064b03218193c0cb60177010a804e4035a0fbf00e28194c04c60c39045340b5e0092107102868143c06560329025080b4c1016036f01a781fe4071a035901ae80b9400a202e703da81ee4064e032502418121c0f5207ab072f81dd406ca02d7064380ef402ee03c3061d82ae40dd103c38168808bc077f0231057f40ef60d2a06cd036781e740322085f01dbc0a0415a1036581db80d94062e02d1011783edc045a08a7035540c5e0d2a06cf035480854035a022f018b40ede0f5207ab036d830ec0d4a06b700a2805dc1502021501cfc09441a6d0365811880b440d2a06cf035480854035a0317842d80c16055e09d6816bc012420e2050d028780cac065204a101698202c06de034f03fc80e3406b2035d01728014405ce07b5019380c940952075302418120408fe048703d081ea40f560e5f016b81b6c0c760c3b061b81a94028a01770540830cc042a078301288024c02320e8d0126829ec15fd02d7872f804c41772036d02d5808bc01120b33016880bdc0d2a021503c18216c04aa008c8098c1ebc0e4607ad011880b440d2a06cf00988403c027a01ad00be82fa205a3077503d481eac028a0177015080854158e061d034c830cc162208d68098c08c40d2a06cf0098804f4106e0fbf026a81b4a0543014500bb8093404c6025100e28070c1f5201ad00d98065c1a3209628098c1dd40d72066f031281b3c027a01fb00d6831b4039e02a3009b8071c0542013100c88066404da03d106264080e042e084d0267401460e2606d9032c834140e1606f300a28000c02ee0e468024c41c41016036f072f814c405ae0485043080d2c11ca090707628200c0ffe004902898014418be010b064d8237c107a018702248318c057e0e1b0101840ac056a0394815fc326c06ca0bc505f780ad6057a0c988101c042c0a260c9b046f820f4030e0c63075f82eb409660c9901a980af417dd0187828980b1c05660e1e8085c144c059a02cb015b812cc01b3083b070f401460a2607f703ff8200c090a02d7040580dbc0f5607a903d780cec0f7607b7019780cf400a2010b01cd81014030e00d9022482aac03ce05a6806cc061c0a26080b01ca80364090a070907848330c057a04b301018122c0e2101e783dd81ebc0f5207ab01b782aac1c6e030480c3c144c10160395006c812141b0e0bb506f1812b418ca065503858421c080606e28085c0cf4065e07bf03dd80cec066a07f703a981ffc10060485016b8202c06de032b019480c94064e010b00f38112c08920cc300c380ad40e1d018783848144c030e02c5043140ad60f5207af03d5826b40569) (ReplayFast.packedGroup 3 0x4bc0c940652032b0838812a40942050f028680b4c1016036f01a781d4c0ff207ff02418120408fe048703d781ea40f5607ad00248397c05ae0365004b81b541b76069f0345829cc0e1a021503c181dd408ea108f009d805040dde03c501e480ffc079607e70044820dc0d6200a7042d8095416c6008f057980bdc010a087504278121610ae0da0823ac1eac0d8a067703d781eb412860b29061981a7c0f06021506dd8000c0e62063103a98120c090e02d303d081ea406de002101288024c18861033038081ac405fe0fd3053c83f44011a0a9d007382b6c0dc60c4101e24025e1cbe004908388121c0906050d02878128406560329016b80d94071a03270192812a405a6))
def a3 : List (Nat × Nat) := [(36,0x1c00c906082a4132028), (40,0x7f03f01c00ce064024010e08003e01e405e020), (68,0x1f00f605f02e016e0b4054829813208704001fc0f207403400f006a024), (75,0x8083a41c00d806a830417c0a9053028413809904382000f2028), (108,0x8003c41de0c105e02e014e09904302100fc040), (133,0x1e20ec07403041780b8058029c13208604202040f2061), (152,0xfe07c03dc1dc0e607203801a00ce066832016e0b404f027012008804382000fe07d03c81a00c202f014008002200e), (195,0x7883981820bc05c029c13208604202040fa061), (224,0xf807002000fe07903b01a00c2058028013c06a020), (243,0xfd07883b01c80d806a030417e0bc05a02a414e0a20500264110087), (257,0x7e03e01ee0f507202d00fa079), (302,0xfe07c03b81cc0e4070034019c0cd06402f81700ae0548278138099048021c10007f03e81e40d006102400a0040011), (336,0x3e01c00ce04f027012008704001fc0fa07903b01d00d006102480c0040011), (346,0x1fc08604202040c2041), (351,0x7e83dc1e20e806c03041700b7058029c13208604202040f0061), (360,0x3e01c00ce05a027813809004382000fe07d03c81d80d006102480bc040011), (386,0x17907f02000fe07602f013c06e02f), (395,0x1fc0f8067032016c0b404001fc0fa079034018409002f), (434,0x7f03f01f00ee07003541900b4057024010e08003e01e40d0020), (438,0x3f81f00e607003601aa0cf06402e016c09904a022010e08003f81e40d0061028012006a020), (463,0x8883e010007903a01a00b0037), (475,0x8883f010007d03c81b00b8035), (478,0x1f80ce066032016809004001f40f206102400bc040011), (479,0xbc03e017c0b8054826412008704001fc0fa079034016006a010), (481,0x3e01c00ce05f02e016e0b40548278138099048021c10007f03e81e40d006102480bc040011), (482,0x1aa0d0066832814a04c), (511,0x3dc1cc0e406783341960be0528278138087), (513,0x3e01c00ce05a02b813c09c048021c10007f03e81e40ec0680308124040011), (515,0x1f00e006702f81700b405702a413c09c04c824010e08003f81f40f20680308124040011), (541,0x1f80e005a02b812008704001f40f20610268124040011), (543,0x7f03e01cc0e006c033c16c0ae04c821c10007f03c81a00c205802800d405c020), (545,0xf607983601ae0d5067825810e056), (548,0x3f01f00d605b027813809004382000fe07903401840ac05002480d4060020), (549,0xf607983601ae0d5067826410e056), (556,0x7703981c80de06b835419e0cd06582f814a09e04e021c0ac04e), (570,0x3c41d20e006c03541a00c105f02d01520a60528278138099048021c10007f03e81e40c005002480c0040011), (578,0x7d83d01e60d806a8334128054)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801040181ebc0f5a02d707df83224190e0fb301e280f240392019700cc809cc1fd603d904b280e84124a098904958304c1ffa073d0007825e406e20043035440b460f5e07a903d581eb4087a0e0501e18238200e707830033802c4190200da8037c1fe40ffe07af03d081ea40f5607ad009880e14070203790168800ac00c6005f002c82cd405fe07b5018081ef406ae07750039801bc158e061d035281a74186601ab04af82c440e620bc1034c80fc607ee0d7101fa401be02ee037903a981ea40f5602150037830ec1b8a06b7005380efc1fbd006f83c18085402ee037903a9820040ffe0fb708298098c00de0fb3017880c8c033201cd0561806ac0f3a06e08037c05dc04c60e4d013080abc06f20fb703c1808540eea038101c282dfc061601ab0737828a4053a0aaf00b3801bc04e60265013581e1c082a097d060681cb41861030b812d809540f5e07a103d481eac0f5a0f850357818bc18660e8c8039c1a540db60075035481b4c042a0fb70053806ac13660073043f40b460ffe07f9009880de40ea607a903d580c2c028a01770168830ec1b8a06a5035b808540f060fdc81dfc1ca416a102d183ff81fe40262030b00bb8051406f2038103a981e840f5207ab01df82b1c0c3a06930619808bc12be0b1101f880d5c0eea0c4b034b80f141f66038105bf80f2405a103f183da80b9c166a0a81005682efa077f017700a2842741d5a03bf01ab81dd407da0fb30178838141ee503ed80bb8112409720e05059a80f0e05ee105081dfc05140f6a02e7059a8403c000e03b3812882a020617037903a982004100607af03d481eac0f5a0695036d801d40d5200a707ef80bdc1c0a06d3016b83efc05ca0c87063e809761f660a2e8098c0e6406ba035903da816b4166900758223805ac02fa08e10369401c60ffe0713036c81a8c1a0a014500bb81cc40006007501b281a3c00c6077504e282cd4148602ff018081ad40e0a105307db8029c035602570128821fc0132002380388008a00eb06d906828000c0e62017700a281c4c0ff207ff00988019c00c60399057182cd4070a06b5017f81ed4045e00a703828414c06ae01ab012881dd410fe00750011404c60db20d05000181cc402ee014503a9820040ffe080303d781ea40f5607ad075681c141c0a0fd3017882e441fb200f1037380f6408ba045300e1828bc039e0e0901cc4025e20e204a9028780b4c1016036f01a7820041006048302408121c0f5e07a100248397c0656032901938025c0262025d037c81b541b76069f0345829cc0e160ee5045a81cc4000600eb03ba8312c1cce0cd2812ec025c071a0327019280ca420e2050f028680b4c1016036f01a781d4c0906048703d781e840f5207ab03d6801241cbe0c67012e8192c0c8606510323818440c7e0659032d80efc042a018b06d38097c051e0c19054a8257c0ede003900758267c12d9025d804b8012418ce013101c680c9c064a03290195841c4095204a102878143405a6080b01b780d3c0ea604830240811fc090e07a103d481eac1cbe0157012e805140876030b020380ecc0eea03c30563818740d360c33077640f0e0656032903a98055c08760145063381eb40f4203250193842a40ff207ff03d781ea40f560ead085f810b409720b33022780ebc119203c301f680fc4079603c901f4820dc0fce042f01fcc215c10b2087481f8c2004100603dd01fc8066408de046a81f6c2004100603f101f6810bc07ba081f0275c066408d503c3811880704078504b9817f80bf40891042d86338403c1cc203bd81288096c1d1d03b384008200c0f5e07a1034381a0c116a0d4b01ef819f407fe0afe8185c1a440eea03b2812ec397c009202d3040580dbc069e075308388143c06560329004b804c402ae0c6701c680c9c064a04a902508143409060481023f8121c0f42072303d581a540da206b90337818940db60681010a81e0c1cc2018b06fb81dd41d3a06d3018580974075e08c9000a80ef4190e013d01e1802240d52022f00538216c158609b1012881dbc00720c17001340f0e075e03ff021680fe2077b0d7b0636409760d0206db072f809740779015783d081b64028a01568098c025c071a0327019280ca4065610710254812840a1e050d01698202c06de034f03a981fe409060481023f8121c0f420049072f80d7406b202e50173804c40df206d506dd81a7c14e606ef0772800e401d6013b0795404c600a20e5f0633804c40c860651032d80efc0c9e018b0512404c618ce005103d081ea40f5607ad072f81dd40766013100a280b440786022f03568362c1d9e06928098c014405a60e5f034a80c5c077a021503c1804c4011103b3836d837140dfe014506704025e071a0327019280ca4065610710254812840a1e050d01698202c06de034f03a981fe409060481023f8121c0f5e07a903d581eb400920e5f004b810f4088e030b027580d94097206d506dd81a7c0d8a067703188250c0d160a73038681c040006021503c182ca40eea0c4b0621830cc0dc60251012a8096c162a03c50589823240dde03b301ff804440112072907e4412e60ea607f903ff81ea40f5605170321819040cb6065301df808540f0604b9064480abc04aa064d01e280ffc0792008903f3813b40c89051783d481eac0a2e0145021d83dcc078a052d031d830dc1b8a0691035281c1c186604b903ba80ffc208e0aff035b414b6028a075303d481eac080e03ff029682b1c0c3a067b034e830cc0eea0cef0671414b6028a021503c183ab40112044903ba81a220a2f075303fc81ffc0f5207ab034a81b6c0d0206d3010a81e0c05ae0fbf011683224190e0a9901e280abc04aa03ff01e4802240fce06a90276c031c014e086f0047809b4144104eb819380c940652032b040580dbc06ba0359017280144097206d506dd829cc0e0206ef03988000c09970775072c412e60972064b03218196c0ca6064f009c83efa097307a903d5812e41f7a06da825cc0b5c05a203c307db40b5e0d2a06d30367804f41f7d009781c680c9c012d) (ReplayFast.packedGroup 3 0x3c383d481eac05a20f7307d980f0c0c760c3b061b81a441866077505568073c04a2011907d8829fa0787075300bb80b440f06021500a281ffc0e460ead033a818bc0d86068903ba8271400e6039901e18414c07da06af01318094404aa073d017d8029c16c60e4d05608023c166a002d078740f0e0eea062f00a281ebc0f5207ab03d68290c06f6100f000383e1404a20c33055640e160ea607ff03d781c8c0f5207ab03d681a540d72066f031281b6c0d020075010a81dd4138a007301cc80b440da601ab0116828a4153201f7013180abc04aa029d01c2800ac00c6005f002c8073414860c13068d809cc1fee072904c440e160d2a06d3011682a64051e026300d581e0c042a0625033781ae40ea6))
def a4 : List (Nat × Nat) := [(17,0x220090037814006002f0138044018008), (55,0x1fc0fc07c03b81c00d506803201820b805a02c015e0a60528280132090044021c10007d03c81a00c2011), (56,0x1fc0fc07c03c41dc0e006a83401900c105c02d01600a60528280132090044021c10007c03c81a00c2011), (57,0x7c02000fa07903401840b004101f00d4060011), (58,0x1aa0c806102e01440a004c824811408803c81840b2048), (75,0x8083a41c00c1054829814209904382000f2028), (152,0x1dc0d506082f81780b805802bc1540a60500264110087), (171,0x7e03501900b4057024010e07c0308090040011), (302,0xda06a83341820bf057826412408a), (360,0x7c035c1aa0b805a028013208804381f40f2068030816006a024), (363,0x1f00e006b03381900b404001fc0f20680308120040011), (389,0x17906b032016c0b404f027010e07403401600ac05002480f006a011), (450,0xfe07e03e01c80e006a83401900c105c02d01600ae052828013208804382000fa0790340184090011), (473,0x5e4120050010004401c008), (478,0xbc83501900c105082640d005802a0140060011), (479,0xf806402000f207403401600a004901c0054010005), (481,0x1fc0fc07c03801aa0c806082e01680b00570294140099048022010e08003e81e40d006102c014009804901a8090040011), (504,0x3f81dc0e006b034019e0c604f02380bc04e), (508,0x1e60d305f02f01760aa), (613,0x320120079034015c09e0490178044018008), (629,0x7e03801ba0da06a02700fa061)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe704b8825ac12e6011300e382cac004a012d03ba83eb2002b107102548143c05a6080b01b780d3c10020483024381ebc0f5607ad00248397c012e0015036a836ec0d3e06c5033b818c41286070b0594830cc02ce06f900ba83984151601cd017581952039b003900ba841c40902048703d081ea400920e5f000183cbc1966038508474059e20e2050f03858397c0d3e0783010a836ec009206d50254812840a1a075302418121c05a607af03d481eac0f5a080b01b7800a4026209b107e9800bc166a07b5017d81ef402ce0f91032a4059e0e1a069f036a81d4c00060fdb0847804ec028203c5037780f2407ea0d9b023d404c6016600a7052181ac20053044700bf83ee2002b00970838812a40942050f028680b4c1016036f01a782004100604830240811fc090e07af03d0801241cbe00150175819640c96064300bb800a40ca208b507308062c151609c9001e81fac050a004f81ec819320053080101758191c0c7e07af03d681eac1fd20b29038c819640c860783010a8192c02ee065b03a981fe40ffe07a901688194c0356022d062180abc0052013f009c838f40c9e0fb301e280f2c0792083703c7800ac0c8209c5051480a7403ee0bbb065781d4c1002080300cc80f640742027304c4400ae16fe01308014c192c0c86021506218096c04aa026300d581e0c02ee075304008200c1f7e01cd03a1806440332064d07d980f641be603a1045f8013c0e4a0a4305b181912002b00970838812a40942050f028680b4c1016036f01a781d4c09060481023f8121c0f4207a903d5801241cbe00290633801bc00560145000a82b1c0c3a069b0352830cc0426018b07378257c1d16069d017f83a0a002b0145063381d4c0ff2080103ff8200c05a607a103d481eac1016036f01498005400ce0063002f8016418f6039900b3809840316003d014280e1418e20da9079540a16042a079d048680a2415a10261863381ebc0f42072303d481eac0f5a06bf0339818ac127a0687049c8252c04c206df014281f640fae07d503f580f64074e00f104af830cc12460def04b340a160f4207ad085480f0c05f6044f018d409860eea078300a281e740e66019105688260c0516028503aa8393411b60c2880b3c0e640f060215063381e840f5a0167057180e040f3a0191085482b44158602f30144808bc179e06ac800ac1d4c18ce0145014981fe4100207ff040180b4c1016036f084e80984002a02ef016e80b7c05c2042d054583984201e06eb013181126035a0a7e8216c051418ce07a103d481eac0f5a10a903f5810b4089208a501c2807641a15044984008200c0f5e07a1036f81bac07ba03d900fd806b4074e01c502ce82782085b068701c281a0a002b036f040580b4c100607ff040081fe40ea60c6700a280a4c04c20ead021682a2c000e0e61080781a1c0dee026301288096c0eea08d7053f82a04021e06eb00da80054076a03f48216c1e8418ce014503d581ea4217e0753014983ab4213a080103ff8200c05a6080b01b780e140d0e06f703ba8271405fe007301cc80f0c0fae07d503f580bcc1e4603dd07ef8029c02ca0c950375810b401f609ea80b2c1ebc0f5a01648216c1a1c123a06eb00fd81056035a08bd00e240f0e0d0e07750315819cc0d7e0783010a81e840e4607ab03d680be421520ea7001b81cf406f60f51068d81ab4075e022f0053840cc123a06eb057d8094c1c19038584008200c0f5e07a103d481eac116a0f3f0171c1fac07b10261856580982052707a903d5830ec1b8a0f01037f40986028a0c67084e83ab402ce0a8b000383984201e06df037b8098c04a2025b053f82a04021e01ad00da80b9c076a025f854b81baa02cf0c6703d781e840f5a025f03ba8271400e60399057180e0402cd025f863381ebc0f4207ad01ab80d6405c6037900b3c42a40fd602f307ef8029c0d5a0071845a8316a0057107102438143c012e002900378012418ce04a9028680b4c1016036f01a781d4c100207ff04018120c0902047f03d081c8c0f5207ab072f81a540da206b90337818940db6021507308062c15160f3f03f580bcc0e760fdf077a8029c0d5202fd048782b8c089e068103ba800ac00e20a1b0367804f414460e6b00b38073c010f076f05c7400ae0d2a0c6703a983f7c014e06a903688062c0f0602150312819bc0d72002b002c8059c04be0d1b045d80a2c051e0283072682a64011a0c2901188021c06d5025f836882004100607310669803cc01ea03d903664059e03160215060b8267c0e4e01df012f83154039a0293054c401c60d0207750354818940cde06b903688319c0f5e07a1039181ea40f5607ad06fb801c4190e0143009e80f740d9e016581e580ebc1236083701f481354085e085901b5401c603160215085f833641cd601c3060b81dbc1131006f83d781e840f5207ab03d6801241cbe06d9067d81a8c0c6e06fd00a2830cc1e5d0029804b841c4095204a102878143405a6080b01b780d3c1002048302408121c0f4207a903d5801241cbe006f0177841a40f6a02df017082cd400c6017d001480e14028a0007003882b1c0c3a067b035281a641866077500d68257c038a07310634401c6000e014500be8018c0ea6080104018085405a200b308078427416a2026307b98165c149a01c28014c018c0e2606d9068281a3c0de60145000381cc40eea01ad0458800a200df07ff03d081ea40f560071003780e14028a03c300338018c00be005901cc82cd4148602ff03da80bec060207bd079181f940e7e07d707f58059c02ca0ac7030e819ec0d3a0c3303ba806ac12be0b11023d81cc4178203f5034c4059e0f5207ab061d837140d22070705bc81cc40eea0bc101fa81bd202cb0783010a805dc028a07af03d68414c1f6e0263013080c2c1c9a01ab049f811ec02ce0165049d81e1c01ee03f504a3819c41f1d03c380bb805141002080303d081ea40f56043b01e182b1c0c3a067b034b830cc0eea095f058882ab4039e011900e18043407db0199066240f0e0876017700a281d4c0785) (ReplayFast.packedGroup 3 0x39b0b71046d4025e0f5207a108388120c002a063303d581eb40f5e0b9506198257c009206d7019483fa400060731038480514071a0327019280cac0a1e070f028681c441cbe06a102548128405a6080b01b780d3c0ea607f904008200c0902047f0243805a40e060fd3004b81b94078a01cd034681dd4158201cf04b980e8407b2019900e380a9c035a01b5022c407360f5207a1031981eac0f5a07af05ca830cc12be0fe9000181cc4028a050d038880d7406b202e5017381bc4054e002500fd804dc12e601678080804ba012f07a903d0818cc0f5607ad03d782e541866095f036b83fa4000607310384805140322))
def a5 : List (Nat × Nat) := [(10,0x4041d20e006082a414c09904382000f2028), (20,0x1c00d506102e01440a004c824811408803c81800b2049), (21,0x3b81b40d506082f01700b005782a814c0a004e0264110087), (39,0x7603701a00c40480230098010), (55,0xfc07003501820a9050026410e07c0340184050011), (56,0x1d80e406e03501a00c806102d811808402a8130092036), (67,0x8803401600a004602200da0500180080022008), (75,0x10107483801aa0c1054829814209904382000b2028), (152,0x3801aa0c1050026411008703c8180072035), (178,0x1cc0e406b833c19a0cb05c02dc14c096044021c0ac036), (179,0x29c0ce03701780b2050027812408a00e), (230,0xe006402000d006102e01600a004d0248080022005), (303,0x7703781a80cd06302380a804e), (322,0x7e035010007d03c81700b0055026812406a014), (329,0x7f035019008703f01a00b005002480d4048011), (369,0x76034019a0c404e825411804c), (450,0x7203501a00cd06402d014a0950438154098049), (502,0x3b01a00cd04601f40c205d026012408a005), (522,0x70033810007f03701840b0050027811804000e), (548,0x16007001fc0fa06102c014009e020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd01fe81b3c06ba06d3016b8279c0db6026305d3834dc0162036c81aec1b3c0d7207af04a6818940cde0e5f034a80c9c064a0329019581d4c0ff207ff03d081ea40f5607ad01ae81b6c085a02f707e982fac12be100f00168013418660251054082a1412c60011039f83daa085b0695010a81d4c0ffe0fdf077a8029c06db0a6f035440d7605fe043d03678397c0d2a0215019280ca406560ead00d68071403a601dd013183fd4174e0a99069b82fac01620231035480bdc14de035d045381a04076a0317800980c4e03f6012e804bc05341cbe0695019280c9c00b20783010a80ca40656075303fc81ffc100607af03d481eac0f5a09ad01fa81f9c012e06d307df81b6c14660ee10058817bc10da0ba6804bc200c0ffe07f90194805340f5a07a903d781eac064e032504d680fd41cbe0695002c80854087a0313036d828cc0b8a05f9004b40c4e064a0327002c8200c0ffe07f90194805340f5a07a903d781eac135a03f5014481a040eea07e7072f81a54042a032b075683864012e0073018981774072e037101b680c5a07eb07af03d68115409ea09b903c68122407df03cd069e40336002a02d3040580dbc069e08030024841c402d606d3017f80334190e014d00a1804f4197603c5036780f5607ca039981f582322019b036f00be80b4c0092016b036982fac05ee02ff0223841c408fe0481040580d3c064a0327002c818940cde06b9019480cac002a075303fc81ffc10060483024381c8c0f5a0e5f006680e6407aa04af01ae81e5c0d0203ef036d80fd40d9e03af0239810c409ae0fc481fac1dec03e60013063f8082207df068103bd80b8403e20de7070c831bc1f4503d580b581b4c05fe017d0223818940cde06b9019480cac05a6080b01b780d3c10061071024081ebc0e4607ad025280f540db6049702458273409320a3f0340823ac081e06cf03ba810cc086a001301da806c4111a0c6c81eac0dbc02fa02d300b581b4c17d602f7017f8111c1cbe06950838811fc0902080b01a780c94064e005903c1808540c4a066f035c80ca40656075303ff8120c090e072303d481eac14a202e1004481a040eea0e1901e180e5c06e207e7020680b7c0d9e0c950009806b411920c6d01da82232078700b105cc83c920113048302408121c0f5e07ad01b78225406f204d5004440e6602fa016b036982fac05ee0447072f81a540f060215019380c940f5e07a903d581eb4135a00cb01cc812bc0bfa0397010681b6c14de0a3302388142c0d52023500538290416c5020d82f881dec0da6069503c1808540652032b01e181a0403e20de7010683e8c16c6059300098315c0d5103c3830781b4c05fe028902f580de408aa03570354813d40f72022f025d813740865039980be805ac0da60beb006580bdc05fe04470312819bc0d720e5f034a80c940652032b039181ea4094a023f0340837840eea02df036783254002608c9063680ed401260137009782d8c1e4a01ad035482f6c0db502df81d78232407de0436811fc1a54064e032b03d781eb4112a09ef024d812ec0db606cf027a806b408c2045500e382dfc03a60f2505f74033602fa016b036982fac05ee02ff02238397c0d2a03250193801640f0602150312819bc0d720329019581d4c0ff207ff03918128c012e02df036680ff40d9e035d034081dd400260c6d01518024c1fee008b0792829bc047e0397036d8033414e1035d834a81e0c042a0625033781ae406ba038301bc80b840db5035d839180e5c06ba0779079280b9c01260c6c8170c1a540d520ff7012a840ca05bf06d3034a81e0c042a07a903d581e740322027d052e80a2c050600a700588071c1fee008d053782b6c0db607e700d68103404d606ce804bc1b4c17d602f7017f8397c0d2a03250193801640f060625033781ae40652032b03a981fe4100207ff040181ebc0e4607a903d581eb4135a107b0065809ac081606cf022d8025c09ea03db04dc80f340fce0289034081dd400260c6d004982d8c011a0adb035440a26064e032503d582dfc17de05e7042e409ae075e10448065c1074082e04f4804bc1ebc0f5a045b01ea813d400bf09f704dc401660ffe08030015c1ebc0f5207ab03d6841cc0db1001581698202c06de034f03a98200420e2048303d781e840f5207ab03d6801241cbe050f0254800540dae06a1031982e540e12070f06198257c005606fb07838062c0442003907458195c065208f08015c005420e204a901698202c06de034f04008120c012e002b01758195a0057036f03d681eac0f5207af0169841c409060015002481b5c0e12009700fb81e840c660b9506198257c0a1e070f028681c441cbe06a10254812841016034f03fc820040ffe048700a280164039a002b037280bbc20d20ad901e281ed405c2068d037880a9c166a01fb00e28166413c10059836b81c24028a07ad03d581ea40f5e01f703638248416960719038b824ec1272094b03d0818cc172a0c3304af81c440cf2006700318017c00b20399059a8290c05fe07b5017d81acc0e060f190065809840dca0fb307f58259c124e092d04998252411ea0715013583c8c0fca09410726809a404e702ab0437409ae0196078301b980d5c12b6026b03aa80204130a086e8130c051403220d65046d400ae0f5207a1031981eac0f5a07af05ca830cc12be06d7000181cc40e12014500fb8143c0e1e050d038881fe4100207ff0401807340dca0fb30130800ac0d1a077505c78235c039e011903788070c1a8e010c8130c0f141002080301e482084054e03d900e280e84045b01d90086407de088e017900b4823840e05009783d481e8420e20483000a818cc0f5607ad03d782e541866095f028781c3c0a1a07110384801240dae04a9025080b4c1016036f01a781fe40902047f024380cac06520325019380e341fd2014500018025c039a06e501e2807dc0d1a0775046b82b040de201cf01ff8338c14fe070300da82bda03ef07ad03d782e540f560fe9038480d7406b202e503ba8235c0de101cd80a2806440399) (ReplayFast.packedGroup 2 0x69503c1808540d7207af04a6824d4125e09290312819bc064e0325019581e840f5207ab03d683ab4047e00b3080783f7c04c60fd30016829fc12be01b3061e408fe05fe043d0312819bc0d720329019581c8c1cbe0beb017b8032c047e02df034081b3c0eea001300d68324a012f0e5f034a80c94064e0059010a80cac0ffe014d02518025c213a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdf904f58279c0eba0d310354408fe0f5a07a903d781eac064e032504d6801640ea607ff04018397c047e06db0245810b4137202f7027a82fac08aa05c50519408fe1cbe) (ReplayFast.packedGroup 0 0x6db0fbf036d8125c093209f1016bc1a04192a06cf053381dd40026))))
def a6 : List (Nat × Nat) := [(10,0x2020e907003041520a604c821c100028), (21,0xf107603981c80d5064030417809e04e021c0f8048), (44,0x7883981c80d5064030414a09e04e021c0f8048), (47,0x3f41f40f507703b01cc0d506503081540a2), (68,0x3c41de0e906b830416e0b405782a414c09904382000fe07903a00f006a024), (75,0x4001f00f107483981c80e006a83441900c105c02c014c0a5050826411008704001e40d006102c0120050011), (101,0x8003f41f40ec06a834c178095), (102,0x7483801aa0c1054829814209904382000f206102c8120050011), (230,0x70032010007d03401840b004d0248080022005), (251,0x1f00d506102e01440a004c824811408803c01840b2049), (262,0x4001fa0fa07c03c41dc0ec07303601aa0d2064030417e0bc05a02c01540a6050826411008704001fc0fa07903881a00ac0500240090028011), (278,0xb083200d00580280124088008), (287,0x4001fa0f807883bc1cc0e4070035c1aa0d006403041700b00530294142099044021c10007903801a00c20580280120050011), (304,0x70032010007d03401840bc0580268124022005), (309,0x1b00d7069034419e0a604b022010e056), (313,0x16107f02000fe07a030815c07c037), (324,0x7e83c41dc0da06082c015e0a6050826410e07d), (363,0x1cc0e006b03381900ae0548278132090045022010e08003c81b80c20570280120040011), (367,0x1de0d806b834819e0a604b022010e056), (368,0xfc07c032016c0b404001fc0fa0790340120048014), (393,0x14e06701fc0bc050027811805e00e), (395,0x14e06701fc0bc050027811805e011), (430,0x10007e03e01e20ee070035c1aa0ce06403041700b00530294142099044021c10007d03c81a00c20580280120050011), (438,0x7e83e01e20ef07303801ac0d006402c015209e04c824011408804382000f207003401840ae05002400d4040011), (460,0x77833c1960c60530258110087), (481,0x5a02000f207402080f80780350180090040014), (490,0x3bc19e0cb0530258110087), (503,0x7583801b60d10658320120050), (506,0x8003f41f40ee07603981c00db06a83441900bc055024010e050), (534,0xff07c03c41900c105c02d01600a504001f40f20680308160090014)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16107ec807760de603fd03734007e064e0325019480cac100604830240811fc090e07a903d58202c06de04a502518007c03ba02d70563818740d4a069d0619828fc16220cc9034c40b5e10160487023f81204065603250193812940946001f01b78120c065201dd016b8051402ee075303ff8200c05a607a903d580e64213a0307024d812540d22063b061b837140e0e06e903ba830cc078a104701f280fac13d606b68183c1e0c042a014500bb8120c090e02d303d781e840e4607a903d581eb4193e035d024b83254119209eb018380c34085a0d8b06a58029c1a6e0fdf013180954061609e700e18263c0d7a06290235c065c08b30c250608410b6028a0177000183f6c014e06af01f1c33240d55039980a2805dc064e0325019581ebc0f5207ab03d6826b407320dc501ae8073416de06e9025d83dfa073307af03d481eac0f5a048b04dc813d408c20455073d828ca06bb07a903d583ef205af07ff040181ebc0f5207ab03d6841cc00b207130682828fc00060cc9037940776028a017703d081ea40f5601dd0563818740d3a0c3300d58257c162201c506648073c0d320ac1024d808360eea067a80eec2944028a017703a981ffc0f5e07a103d481eac0f5a0ead07c2818bc1866095f058880164042a078300e683f6c0dc200a7005880f140d5e03970421829bc06e2037905ba81f9a00b307ff040181ebc0f5207ab03d6841cc0e09001f825181294028a0177019280ca40656080302418120408fe0487016981ea40f56080b01b780bfc003e00590563818740d4a0c33024b828fc1622067b064a81dd411920fa90097c0ed411210059802c80bfc087a014500bb80c9c0652032b03a981ffc042a0097084e804bc1fbe0ef5005380e5c03ba049501d781ba4119203eb01e2407760ffe07af03d081ea40f5607ad00ee8125c091609cd0475829bc0a02040f06c5819f40d560435039881dd4178501dd835b81ba406f203c506f080332012f021500bb80c9c064a032b03a9820040ffe080303d781ea40f5607ad04d68025c17d602f7083d83f7c1dea00a701cb80224039a01dd051982f6c08aa0c5a80eec1ea40f5606b7037480dc41e19008983d081ea40f5607ad06e282f6c1b15001f81b780b4c090e047f02408120c09460059017f805dc0652032b03d081ea40f56001f0563818741866095f00e6805840d2e069901e280ebc0731001f81b780b4c090e047f02408120c09460059017f810f4028a0177019583ab4003e012f004482dbc081e02de8097c051402ee109d021e81ebc0f4207a903d581eb405ee0fd305f5831c4000e0e61080780f141c8a0843045040226028a017701b780b4c090e047f02408120c0946005901958007c213a0783010a8294405fe0327019481d4c0ffe080b07ef83bd4014e03970281804bc02c206ab004481b7202c30003039880514035a01c500e780764004a010f000bc005c16f5012f85288128c0ea6047f03d081ea40f5607ad06388362c011303c50044803361086049e800fc051402ee0487024180cac1d5a036f0169811fc090204a3002c80bfc087a0327019281ffc100607af03d481eac0f5a09ad004b82fac019602df000f4025e0f06021500a2805dc0ea60801040181e840f5207ab0003802cc201e0b5107ed8098c0b8e0ab700e1831c408c203d8800fc1eb40f5207af03d581204064e047f0192826b406de02d302438120c0946005903c18085414a202ff021e805dc0652032b03a9820040ffe080303d08202c05ee00cb083d83f7c1dea00a701cb8140c003e06bd04a2819c40c5206ab04a58022406e20a85024f81a140fce0c33042181dd408aa095f01f1836fc0db9001f80a2805dc1d5a07af039181eb4035a01c500e78074c03b201dd0131802341532074f0114808ac046208a7021a80ed408f2081d00878045c025e0823027a8000c0f0a072f000f80f8c13720fa9060381e341b5d0059817f810f4028a0177019380c9406560753040081ffc100607af03d481eac0f5a107303518341400060fd3079583f6401e206e701ec80f1408ba084300e1820dc03b2026302078043c153203b500b082e7a009b0327019280ca40656001501698202c06de034f03a981fe40ffe080308388120c0902047f024381ebc0e4607a903d581eb400920e5f034a80164019a00970026812bc1976020d036983efc0db602d7084e81b34078a035d0367828ac0792083705188234407fe050881aec1e5c0ef60625033781ae41cbe069504f38083c039e01d30131808241fea01f30636823dc0d0102d783bd81ae40f5e094d0312819bc0d2a0327019280ca4065607a103d481eac0f5a05fd05ed80e5c1bfe06a901ba81a04150a0c3308238257a041b0803025780c94064e0059035c81ebc129a062503378397c0d2a07ff03d081ea40f5607ad010681b6c085a02f707e982fac12be05bb0743830ca041b02ff021e8200c197604af019280c9c00b20e5f034a80cac0ea607f903ff81ebc0f5a0ead01068427406ba06cd01d780f14119203cb01f4820dc047f040f021b40836087a0327019281ebc0f5207ab03d6826b40bb605fd05f580e5c05ee00cb01064013606de080b08388012405a60487023f812040906034f000a80334012e0e5f034a80c94064e0059010a81ffc1006004d0643832f40286013d01e281b6c0d9e0a51024d80f9407d606810464827ac1c3202ff036983edc03560a288026c41c4094a036f04058012405a60487023f812040906034f000a80334012e03250193801641cbe0695019480cac100607af03d481eb4047e109d036680f1410860837002681b4c1f7e06db024b81264147e02d68026c1a540652032b03a98200c08b206db024b828fc085a0681036780bdc00260beb08078013407650459820780bfc087a069503c1808541d5a02df0367806b4038a01d3013183fd415320d3705f5808c40d5202f701b6c39e406d5023f88388129406de080b002480b4c090e047f02408120c069e001500668025c1cbe0695019280ca4065607a9011f80db40da5) (ReplayFast.packedGroup 2 0x307e9805841fb60f2b077a8029c01e20397035580dc406f207e702018103408a6023105f140c1e05fe014500bb80c9c064a032901958120c0902047f024380b4c0f5e07a103d481eac0f5a080b01b7826b407ea07e701448101c0806037101178362c02c206aa816bc0bfc028a0327019280ca4065607af03d481eac0f5a107306828000c1fa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x103305f5808c41b1602f701b58229c06d20371004680ed40fce035f008b8114c153a03a105ad40c360f06021500a2805dc06560ead017f810f4064e0325019481ea40f56) (ReplayFast.packedGroup 0 0x1afc3fd41532))))
def a7 : List (Nat × Nat) := [(11,0xd70530258110087027811c02200f), (15,0x8003c41de0e907003541900c105a02a414c0a5050826410e08003c8184092011), (38,0x3a41c00d506082a414c0a104c821c1000790308120050011), (44,0x7883981c80d606a830414a09e04e021c0f8056), (68,0x3f41820bc05c02c013808703f010006c004), (75,0x8003f41f00e607203801ae0d506803201820b805a02c014a0a104c822010e08003f01f40f2068030812406a011), (102,0x3f81de0e6067032c15c06e), (151,0x2220d7064031c10e06802c0140092008), (176,0x1c00d7064029812c090044021c10007f03401840b004f0248080022005), (238,0x1f80f106881f009c04c), (262,0xb405700d0062011), (287,0x7983781b00d706a831812c056), (363,0x3c41d80e607203801ae0d506883201820bc05c0298142099044021c10007f03e01a00c205802480d4048011), (387,0x8003f41e20ee07603a41c00d706a834419c0c806082f01680aa054829814209904382000fe07d03c8184092011), (390,0x8003e01d80e006b835419c0cd06403041780b805a02c014c0a104c823011008704001fc0fa079034018409804901a8090022005), (430,0x1fc0e006b033819008704001f80f20680308124040011), (431,0xbc05202680fe07c03c41d80e907003601ae0d506703341900c206082e01680a9053028813c09c04c825812408c045022010e08404001fc0fa07903a01a00b0056028013c09804901e00d4048004), (438,0x2680f607982e016e0b405302580e803c01b00d4048014), (497,0x1c00ce06402d810007903401840ae04901b0080022008), (534,0x3e01c00d6067032016c0b404001e40e806803081240780350120080022005), (556,0x128054021008803801800a802800c004), (565,0x4a01f40c205d02a010804401800a802800c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29506198257c162201cd066481a5c0d320a2b01fe820dc078a08d101ae4085e06de080b0243811fc09020483019580ca4064a0327000f8025c025e014500bb81d4c0ff207ff040181e840f5207ab010b812bc0ef60261010a81e0c060e0dc5017480d6418e20191084e82adc1cf60263069b8022206b307f9040181ebc0f5207ab03d6828ac106e08d101ac80f1406bb03c9051880ffc11350359830384272060f014500bb8000c15820fdb00e780944023200a70058807141532010f01cb83ec402be037d035740986028a017703ff8200c0f5e07a903d581eb420e60059067d834141f52000300e78094402320faf00e24085e06de080b0243811fc09020483019580ca4064a0327000f8025c025e014500bb81d4c0ff207ff040181ebc0f4207a903d581eb4042e026106e280ba407fa0c7100c8842741cf609ad01fa828ca05d30783010a805dc064e0325019480cac09060487016981ebc0f52080b01b78327c08e6027f017e829bc06fa09eb03bc802c400e60c9505d3828dc06b20c8f012a8178c011d027f80a2805dc0f4207a903d581eb41b160d3701318279c0615026183c180854028a017703a981ffc0f4207a903d581eb4000601cd07ed8029c0162026101fe80f8c0dd1026183a981e0c02ee000300a2808541fb600b103ff80d7414de042c810bc05dc064e0325019480cac0ffe080303d781ea40f5607ad0839801640e260d050001833240de603fd06ea8312c0eea077906ff81a3a025f014500bb8200c0f4207a903d5804bc158e061d034e80a54186601ab06718257c1622026100e7833240d2e0ac1034c81dec19b5012f80a2805dc0ea607ff040181ebc0f4207a903d581eb41d5a0f850317801641866021503c18257c16220fdb00e68029c016206e1035780e5c06f2068903ba82ab411ae020b03768379c19b50097800f8051402ee0327019280ca40656080104018120c0902047f024380b4c0f4207a903d58202c06de027f0097812bc0ef60097056381874052a0c3307d48257c162201cf008c836fc0386010d01f681a5a012f077b017f810f4028a0177019380cac1002080303d081ea40f560217010a81e0c012e0797084e839ac033202e906e2831c406be03d9017b80e841c760bea8174c1d4c100207ff04018000c1fa60fdb079583bd4014e00f101ec8316c14de06e8810bc0514064e0325019480cac100207ff040181ebc0f4207a903d581eb420e60cfb031b8341418660fa90001836fc039e0fd106ea834ac0385012f821e8051402ee0327019280ca40656075303ff81e840f5207ab009782b1c0c3a06a506198257c16220731014a807340d2e03fd034c8332405d20213010b8049c075603a107958043405ee0119050e82b040ef20a328093c0bfc087a0145019380c940652032b040081ffc100607af03d481eac05420a33051881de415fa01cf008c8070c038a010f022e806c4024e03db044380f4a05d307a9030e81eac158e0c33058880bfc087a014500bb80ba4081a0471053e810d4021e04d9012d8093205d307a903d0818740f560ac706198257c0e620b11017f805dc064e03290519828c40ef20afd0128809341a6e04d901b481a4a052b07ff040181ebc0f5207ab03d680a52025f014500bb80c9c0656075303fc81ffc100607a103d481eac0f5a02e9010a81e0c060e109d009780ff418e206e9000183f4c1fb60ef5005380f8e14de107c8097c1e0c042a014500bb80c9c064a032901958102c025e0dc5023980d7c05ee0beb00038403c04c60251012d8332a06bf021503a981ffc0f4207a903d581eb41fbe0ef50053829bc1b15012f817f810f4028a0177019380c940652032b03a981ffc0f5207ab038d8000c1fa60fdb079583bd4014e00f101cb804bc14660a6f01f180a82025f07a903d5830dc0d6e0c3301bc832540d2208c903ba804bc1559030783c180854064e0325019481ebc0f5207ab03d6826b407ea07e701838371414660ef502e280c3605ee0bea8183c1ea40f56000307e983f6c1dea00a701cb828cc06e206b68174c0bfc087a014500bb80c9c064a0329019581d4c0ffe080303d781ea40f5607ad083981c4c1a0a0731000183f4c1e560fd900788375407fa06f3066480a8414660779057e8073c04a2011900e282a64021e01b1026c8221205430801040181ebc0f5a040d02388114c086a03db01e6823aa04ff001f00a2805dc0652032b03a981fe4100207ff04018121c0f4207a903d58202c04fe04af03bd80a84158e061d061983ea412be0b1100e7804641b7e01c30086834ac0d2d02a184058007c100607ff040081fe40ea6027f025781dec05fe043d00a2805dc064e0325019480cac09060481023f8121c05a607a903d581eb406de0ead0183808540f2e1037056b8379c03de02a101d78232413ea02e5017481f9c061a109d073581a0c1f6a019901e2832c407b203e904d482faa061b05fd030780e5c06e2043e8150c07bc0ef602a10833808bc06b20379035540c1e05fe043d00a280c9c064a0329019581ebc0f4207a903d581eb420e60cfb031b8341418660fa90001805841b7e01cf07e881bcc05af06e700e1803c420ad027f817f805dc064e0325019480cac0902047f024380b4c0f5e07a103d481eac0f5a027f0563818741866095f00b081a6407fa069700e680a5620e606a2813fc0bfc087a014500bb80ca4065604830240811fc090e02d303d081ea40f56036f075680b5c04fe03fd046080ebc119204310174808c415320263012882adc150200030638409fe06de02d30243811fc09020177016b81e0c042a0145019380c940652032b024181eb41016040b018384274061a047300d680d7c038a01cf013180a2c15320fa7014a83ea40eca027e8239c1ebc0f4207a903d581eb40d7a067103148251412be094b061982a14150e046f83f281cfc124e092d049982524128e039987c1824ea06bf0783010a805dc090e0483019583ab405fe043d019380c9405a607af03d081ea40f5607ad01b7806b4038a01d300ec8098c06bd) (ReplayFast.packedGroup 2 0x77503bc81a2c072e035701bc80b9c0d620a81004bc024c16c50017800181cc40f42097104b98044c002e0a808026c1ffc100607af03d481eac0f5a107303854007e064e0325019480cac002a02d3040580dbc069e07f90401841c409060481023f8121c0f5e07a103d481eac0f5a0049072f8013402ee001f004b804bc042e0ac7030e81a940d3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x397037180ff403f60b630386829bc0d6101fb837781b8c0f5207ab081981ac406f20adb0345832540fce01fb00098232408a603b50099c0f6c025f03cf00994044e0d3e) (ReplayFast.packedGroup 0 0x2178049804dc1fa2008d07928039c01e2))))
def a8 : List (Nat × Nat) := [(11,0xd7064029812c090044021c0d005002781240880240100050022005), (15,0x1d20e006a83041520a6050826410e08003c8184050011), (38,0x7883981c80e006a830414a09e04e021c0f8060), (75,0x8882d00e803c01b80d4048014), (137,0x2000ee07003041780b805a02c01540a6048021c0e806002800f00620240100050022008), (147,0x10007f83c41c80e006b835419c0cd06403101820b0052828413208704001f80d006102c015809e04c0248044018008), (151,0x29c0db067033419606e028013c08c00e), (153,0x29c0ec06e036c19c0cd06202300dc050027813008c00e), (253,0x5e029c0f807603801ae0d506703101820bf05c029813c09c04b024011808804382000fe07d03c81a00c005002600d4066011), (267,0xaa817808884001f00f107603801b00d706a83441820bc05c02d01600a604f02701320960480230114088043821010007d03c81d00d0060028012407803501800900400140088028010005), (304,0x7c03c41cc0e407003581aa0c8060829413c09c048021c10007c03c81a00c204901a80c0040011), (319,0xf807003581900b605a027813808704001e40e8068030813c09203c01a8080022004), (330,0x7883981c80d506082d014a09e04e021c0f8034), (336,0xff072036c1b00d706a83341880a504b021c0ac04c), (363,0x16007e03b01c00d5067823010007c03081600a004c0248114040005), (390,0x6b8354170099044021c030015), (428,0x10007f83c41cc0e407003541a00cf066830414a09e04e021c10007e03e81e40e206102c014006a020), (460,0x6b333015fc1b40a204f0270074022), (567,0x330174cafe0ce06102ec14409e04e0138084022), (569,0x19c09e04e021c09c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ab03d6841841b4e0a43060c8191412be072903928044416a200f707818051c0c9e04af051f812741ab2065a8130c1d4c100207ff0401841c40902047f024380b4c0f5e07a903d581eb41016036f072f80d5c04c20f91047882964166a040901be82c1c20e5037d868281b9c06bf00050173c00bc1fb10261840081ffc100607af03d481eac0f5a06590583842320277005701698202c06de034f03ff80054003e039501cd8033c1002080308388120408fe07af03d481eac0f5a0049072f81a540c96007504d0828b4118a0e7307c8823c414b206cf034082cd4081206cd03b98019401b6104b00eb81b6c156e100d036c4015e05a6080b01b780d3c0ffe0015000f80e6c20e204830240811fc090e07af03d481eac0f5a0049072f809840daa069f00148231400ae02fb01bd80e1c166a06b1038682c24122d0057834f823140daa0dbb0001804c40f5a07ab03d481ebc00520943033b81b140ffe039503bc80e6c019e0753040180b9c0e02035f010a83bd4048a0fdb0017800cc055e0255012c836dc0292108f009d8290c011e00db025783ecc1c2606ef03588020400ae049d07f581c3414a6036980dc82e1206bf0801038582c1c009902e7834f836ec0ea60e0507e980bc41dea021500264098605a6080b01b780d3c0ffe0015000f80e540ef2039b04008200c20e204830240811fc090e07af03d481eac0f5a0049072f8085c02ee0145013080bec1ea20b3502d981654000e00b500878046c02320ba9048a409861cbe036f0405841c4009207ad03d581ea40f5e02d30243811fc0902048301a78200c0ffe0801000a8007c042e0177054180e540ef2039b006781e8405ce026103c0801cc158e061d034e830cc12be0b1103988073419920fbb07fc802ac016a0359852181a4a04c3014500bb81ffc1506039503bc80e6c019e080301ab8231401620261006d8165403ae0259008d82cd40386024503da8166c1bca0ff1037382cfc1a090357840080a54160e06a28130c051402ee07ff054180e540ef2039b006782004118a00b101308036c0e7602f101918075c08c601c28173c051402ee036f03ff8202c1506039503bc80e6c019e107102418121c05a607af03d481eac0f5a0e5f021e8381411c202f102ca8001c016a02e703c0801cc122a0ac70183c03741f5102e783ff80dbc1016039501cd8033c100610710240811fc05a607af03d481eac0f5a0e5f014a841cc118a0d050172c1cc41ff10217854180e540ef2039b006781a5400ea0a2d0462801cc01b606d9012c82c1c20e6100d054c80dec03f706db011781aa2003f001501698202c06de034f03ff8200c20e204830240811fc090e07af03d481eac0f5a0049072f80ca4064a0327000f829cc1fd2108d03258190c042a017700fd8194c042e0fab00a3804e4095e064f024d81254093a0641061b8386403560a6a810bc29cc02ee0329032181eb4100607ff024081eac0f5207af023f80c94064e108d07f480cac09060487040583efc0cb60fa7013182adc13ce064d032780ff406b20a3e80fdc1ea40f420329030881eac0f5e032703d680c940c8e063f06d38306412be0a730325805dc0c86080303ff8120408fe108d03c1808541fd2032b03a98120c090e02d3040580dbc087a02ff07e983bd41362039700538191412260a6f01bc80dfc06e20c3703f38103403f60217009f804e40c9a064f0135c0f240789021781698121c0906032b019480c9414e6064303d481e840c2207ab03d780c9c0f5a0647031f8369c1832095f021e80bfc1fd20c3700fd808540c96047f040583efc042e04af03bb840dc1bcd021783d583fa4186e0647031f81ebc0f5a0b29038c8192c02ee07a9052880b7c0c9e049f00d68353c0f1a01c505148232403b20229011580ed4152200ef008b407ee0c96017703d48051c1f7e026b0327806b41a9e01c5046480764037703b50089c043c0e4e0116800fc0c9c064a032901958005405a6080b01b780d3c0ea607ff0401841c409060481023f8121c0f5e07a903d581eb400920e5f000f81b541b76069f0362819dc1286004d010a81e0c0226070100fd836dc0292108f009d805041c2604af037780f140e1a0a51024d80fac079203e5062181a2c0fce09eb0157809541c32073f03588419416c601b900dd800cc207901fb836a805b41b760003034f83f6c014e00b1035880e5c14de0379038681a2c18860775012883e920227069f023f81204064a03270026808540daa0329019581d4c0ff2080103ff8200c0906048701698202c06de043d017f8085c02260db70847804ec1c2604af037780d7c0e19011381b78202c05a6048702418200c0ffe080103fc81d4c0daa047f024080c94064e004d010b81a7c1b760fd3017f810f40f06021503d6819dc1fda092504958000c0e620329019581ebc03f6070d01728044c095e0fa503cb8082c01260981010483c941f9502e5836a836ec0006073103d781ea40f5a04970245827340932049503458325411d6040f037781dd400260bc10464810d41f4a03b5023b8223203f7036f040580b4c090e0483040181ffc100207f903a981b5408fe0481019280c9c009a0217034f836ec1fa602ff021e81e0c042a07ab0362819dc0f5e07ad04a182ca418660003031880ca4065607a103d480b9c060e0113025783e94041602510049804dc1fa20de700468039c01e2068b01ab80b9403f5030786dd81b540ea60a51028180d7c0dde030707ca8005a06bf07ab0362819dc0f5e07ad04a182ca418660dbb0001818c40f52049b05b780ebc0d16040f046481dd4162a02df01aec09441885030786dd81b540ea60801040181ea40f5606ef000b8039c01e203c501ec8210c08a602e985178127a05cf036f040580b4c090e0483040181ffc100207f903a9811fc09020325019380134042e043d019480cac072e0779023a4085e0d3e0dbb07e980bfc087a0783010a81eac0d8a067703d781eb412860b2906198000c0c620327019280ca4065607a103d4805240946011307d280944042d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75304008200c20e20483024381e840f5207ab00248397c04c202d107c8823c414b20b35020480194016a0e37083f81e840f5207ab07ef842740757002f063840b4602ee039503d583fa40c860923005880b441fbe021505d38194c05ee02af012d80a3c0756073b07d982c1c06460ab300cc82e8a075700b1031f818440c8e017703d781e840f52) (ReplayFast.packedGroup 1 0x5ac19040cb60065005a8190c0ee6022f046283ac401b502d1809d805dc00ae02d3040580dbc069e07ff000a8007c072a))))
def a9 : List (Nat × Nat) := [(15,0x7483801aa0c1054829814209904382000f2028), (43,0x7483801aa0c1054829813208704001e4050011), (90,0x8003f81f00c105c02d01600ae050024010007903401840b004101f00dc032010), (137,0xa403200d0058028012408c005), (157,0xe907003541820a9053026410e08003c8184090028), (221,0x2900d7064031c10e06802c0140092005), (253,0x1fc0c805b01e40ee048), (267,0x8003e01e20ec07303901aa0c806103041780b805a02c014c0a2050026412408c04502201000790340184090011), (304,0x3a41aa0c806082a414a0a004f026410e07c02c0124050010), (309,0x36c1aa0d0067833414a04c), (360,0xe907003541820a9053027813208704001e40c2028), (370,0x8003541820a9050026412008804382000c204902080f80780380140044010005), (371,0x3200d005802801340920350120064010005), (372,0x7f03bc1d40e606d03381820bf04e024811406e), (387,0x2bf05041200870280124060020), (427,0xf107303901aa0c105a029414009e04c821c0f8034), (428,0x1aa0c105a028013208804380d8068018), (430,0x11107c02000fe07903a01a00ae049), (431,0x19006802c014009a04901a8090032005), (436,0x1bb8b4e0c205101fc0be05702100e804401e), (446,0x7e033019008703e01a00b005002480d4048019), (469,0x66024811408402600d4032015)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28983d481e840c6607ab03d681ebc172a0c3304af80ca40cae0003039880cac0126096f07d48039c0eea03db034680f341086028881bbc1ea40f560a6f01b881c440fce01b500d380bae079a045080d2c227406fe038901bb83c8a01eb0703038481ea40f5601bf00c881b9407b608ab01e6828c40fce0479038880dc4086a06b3011d81372007b07af03d481eac0f5a107303874007e002a02d3040580dbc069e075303ff841c40906048700248397c003e00f501ca800f40daa0dbb034f81be4028701750168400f605a6080b01b780d3c0ffe0015072f841c40092001f007a80e540ea6080102418121c0f4207a903d58319c034a003d0563818740d3606950321830cc1f2208f1052c8257c1d060409034b83f641bea0b8d035182a2c1eae07eb079f400f6034a001f00248319c05a6080b01b780d3c0ffe0015072f841c401ea039501cd8033c0ea60801024181204090e07a103d6823140162022b00a183f7c174e0263012c80a3c05d600650545800f405e603b5032840bae01620c67040081ffc0f5e07a903d581eb401b6076501d38051c027e0e3d017581944070a0e39054a40e9e114a0d45017ec29640ca1003b801d800bc15150143802480b4c1016036f01a781d4c003e0e5f08388005401ea07ff01ca8319c034a022b046280e6c019e080102418121c0f4207ad00a1834141eae0bab017e80e9c00ca0a8b03f582724076b10a901d7c1fbc05d903a7816e8070a05fb0753040081ebc0f5207ab03d68051c1c7a02eb0232819441be60219017dc00d41de902dd80588075c04c600db012281dcc04320f4c80a1c319c0ea6080103ff8120c090e02d303d081eb405a20f35032881bf405da08f107ab80b740812014306b181fac215102d1810c800e41de90143863381d4c100207ff024181204090e02d303d083cd40ca206fd00a1829641eae07eb023481b7c151601c3039a8039c000a002f04b5408ae20e20483024380b4c1016036f072f81b440c96021907c88430c1de901a5800f8012418ce02d3040580dbc069e07ff000a8397c20e200f501ca80e6c019e0483024381e840f5207ab03bc82a0c034201a50563818740d360c3304af833cc0316018f07ab801ba034b0e5f01b78202c009202d308388121c09060015000f80d3c01ea07ff01ca80e6c019e0c6703bc82a0c034201450462802c400e600db00378075c17be0f5680d0c1a540da20a2d04628086402830bcd0122403d60ea6080103ff8200c09060481024381ebc0f4207a903d581eb41016036f019580ca4064a0327007a829cc0ca206470308818fc0c960643063380864116a0da7060c8257c007200eb077a80e5c0282018b00a8836c403be064500e18288c06e20147009f8193c0fce0c030326405060ca2064303d481e840c2207ab03d781eb40c8e063f06d38306412be0039010c81ffc1006065907ab82ff417560db1032280bf406d500f583a98200410060481024381ebc0f4200f5036a836ec0d3e06f903988000c01d608b500ba83cb419a6014908478050407b2046700d081c2a01eb032b03a9820040ffe080302418120408fe0487016981e840f5207ab040580dbc01ea02d100d282b1c0c3a069b0619808a603160eba80d2c051418ce0327019280bec0702018b073d81eac0f5a07a903d080c9c028a032b019280e041a960d8b017e8319c114a0263054c8077c11fa028b00e88073c042a032903d781c8c072e0a6f01bc80dfc05260229011580a44135a01a48148c062c152a08bb070881d7c0f2a079b014883164184e074b003d819a2070307af03d081ea40f5607ad06e740696028a0327019280ca4065607a103d481eac0f5a0d8b01bc80dc406d604f500d282b84038610a700e78076419f20e8f01bdc1dd40d0d036b82668214c109a036a817dc1e0c042a0145063381eb40f4203250193842a40652032b03d781ea40f56071b0001807341e5a0fdb036f83694016600a70058830cc0d5a0397017e829bc06f20b33014981a1c089e0fbf00b081dd4155a06eb00e780ff402ca01c300cc80f7205a3032b03ff81e840f5207ab016882b1c0c3a069b0351830cc1d7a0f568168c051418ce0327019280cac0ea607ff040181ebc0f5207ab03d680b440efe00b1017d83414135a0be707ab40bee0f5e07a903d581eb400060f2d07ed81bf4133609ad027940b46028a0c67019380c940656075303ff8200c0f4207a903d581eb41016036f01cb80b4405fe02fd017d834141b160bfd07ab8029c17c902fb80a28319c06560f2d037b81ab41f7e00a70691837440dbd02d180a28319c0ea607ff040181e840f5207ab03d68050c04320f2d068282ff41eae04cd042982134175601c30131834dc06d60d8a80a1c1ffc100607a903d581bf417fa0f5705d98133410a6084d05d58070c04c60d3701b581ab201eb0c67019380c940652032b03a9820040ffe0803024181204090e02d303d781e840e4607a903d581eb41016036f034a81b440d72066f031282534043202d1017d8321c197a014d00a1804f4197606db03678126c093a0df7034081b4c0eea0e19017f80ebc00e608c901cb80fac07be03a7007a8257c18660a8501b881aa4014e0d37011783f7c055e0a29014f800d403660d1a817dc1b4403160219035c81ebc129a062503378319c0f4207a903d581eb41b720e7b035480e5c06f20371034082a140eea0e648168c1a540da20219063381ffc100604830240811fc090e07af03d481eac0f5a06d907ab826b4175604f302668214410a6084d005a834dc04c601c3051180724197a06cf036d806d41ad206d3017f804ee075e042e805ac1aa400af02fd01b54007e05a6080b01b780d3c0ea6080108388121c0f5e07a903d581eb400920e5f000f8015c016a06d506dd81a7c0d8a067703188250c00520655059483e4411e20a59061982cd4081206e305c680b9a016b005701698202c06de034f03ff80054003e039501cd8033c1002107102418121c1cbe013b00bb80b4405f607ef01bd80e04070e0b350176802d40c89) (ReplayFast.packedGroup 2 0xf5806580e5c0e120169038180bfc088e07a903d0818cc0f5607ad03d782e541866095f01948195c00060731019380c940d4204f5025d81324137200f5014480dde0dca00e703ce83f9a051306a103c181ea40f42063303d581eb40f5e0b9506198257c06520657000181c24028a0327019280cac05120b63035980de406ee068d00e381dd419d9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x823026782134086900f5840181ffc064a0327001e81ea40f42063303d581eb40f5e0b9506198257c06520657000181cc40d4207530400826b420f600f5022d8118406ed) (ReplayFast.packedGroup 0 0xa260006073101bc80dc40d1a07e703ba82ab4081a0973007880f6c0852))))
def a10 : List (Nat × Nat) := [(15,0x1d20e006082a414c09904382000f2028), (29,0x7c03801a80c805c028013208802c00d402a005), (30,0xf807883b01cc0e406a830417809e04e021c0f8078), (43,0x7b02e016e0b2053026410e036), (90,0xf606402e01640a604c821c090036), (122,0x8003f41f00f107303901c00d506082e01680b0053029414209904a821c10007802c8124080014), (157,0x7b03781ae0d2067825810e056), (160,0x7c02000f2074034016008203e01e00e0060020), (161,0x3e016808003c81a00aa04902080d4048005), (208,0x8003e01a80c806082e01680b0053028011008003c81a00b004802080f8060020), (210,0x80030417e0bc05c027808003f), (276,0xaa80e0064022810808003e81a00c2055024808002200a), (277,0xe906a03201820a9050026410e08003c816009004101a80a0048010), (324,0x15501f80f807603901b80d806b835419a0c105f82dc16809e04e0258124090046022810807803a01580a8050026012404802000a0044014005), (328,0x5f025c11007e02b812008003f81f40ee07403901980c2055028010807c035010004400c004), (360,0x3e016808003c81a00b005502080d4048005), (366,0x5841f00d405c02a414009904382000f206802c010407c03c01a80a0040010), (373,0x7d03ac1bc0dc06d834819a05a), (381,0x7c02d010007903a01a00b005502080d404801d), (382,0x3c41a80cd05002200a8010), (437,0x3e01ea0e406a02e016e0b405302580e8036), (445,0xd40570150062011), (448,0x1a809e04e021c0a8004), (471,0x5f82c014009f0488230110010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93008c823d4038a0b39054c8043c021a071503c88057c0e5200ef035780234087a079f01d381034081e0941054e8239c151e071881d3c26dc086e01b5081a40e6606fe065901b281a8a06ff07af03d481eac0f5a037784248205420e5036580a2805dc0d1e06b503ba8029c158201cf012880714153209e90117808d40e0a0d41038940d7e18f204308144c14340a1e04a101b24034e064e0325019480cac0022033d019780cd420e204830240811fc090e07af03d081ea40f5607ad00248202c06de0e5f034a818940daa064b065581a04014e07750138830cc12be075100698319c0da202190168800e41a6e09b107ef8007c04c6025303b881d6c0db203970424826b4034a04f1003d82eac1bc20cbb00e14034e06520049032581ea40f42062503d580c94064e027106198257c0e620e5f034a81d440022032f034081dd4195600a7035c81ebc129a06d5033780cac0f6e07bb019a80d1420e204830240811fc090e02d303d68202c06de002b010a81e0c01a60d3707ef80abc04a2025507e9800cc0e4a002105a98009c011e06d307f5836dc190e014d03678003c010202330425828fc15ea0b37036d8253c035600c7014e809a413250271835c81ebc129a066f03d682a1c150a092703f281cfc125a093304a780e64127100d381698111c02fa0b33017b841c408fe0481019280c9c0056048302438397c003e00d28015c1b64102a002a8069c0b4c088e017d059980bdc0652064b072f81a5420e2048302438202c06de021503c18034c16c60c87012a8212c10b60cbd05c5400ae0db2084900154034e05a6044700be82ccc05ee0329032581dd40c4a066f035c8397c0d2a0327019280cac20e20483024381c8c0f5a021503c182d8c04aa0093042d83e1c0db6001307e181b3a003f050d0287800560db602e1036c4004620e20483024380b4c0f5e07a103d481eac0f5a0049040580dbc1cbe034f040181ffc10020753000a8007c0dae06a1031982e540e120c3304af800440df60f07001c803ac030a06570194823c417f20d6f052c82314081206f103728381c03120fd9038182e3413aa0f3f03f580a2401a609dd0110809c205130709037d81b9403120f07036b835d41146079d06ef809c60e1e01a78112813ba030b01450796400460f5207a108388120c003e063303d581eb40f5e0b9506198257c0e120e5f0350801240dae001501698202c06de034f03a9820040ffe0487029880044072a08c500fb8413c024e065707c8823c414b20b35020480d7c0dc9012781ca80e6c019e07a903d0818cc0f5607ad03d782e541866095f036b82a0c00060779006d8037402360e09001ec2cfc0dc9001183d481e840906063303d581eb40f5e0b9506198257c0e1206a1036b81d4c0ffe08030240811fc090e02d3040580dbc06560329019280c9c0cae0145001e80044039a06e500c2803c4024e019902298070c0fce01cf07d481dd40ef2068d01b980e5a030b06d7038481ea40f42063303d581eb40f5e0b9506198257c0cae01cd03728000c028a0f2b008683f4c03b201190381807141f520fff078c81dec02c30bed03784049e0dca07a903d0818cc0f5607ad03d782e541866095f036b80ca40cae0003039881c24028a032b04008200c115606f1009b81c0c05fe0161009381c42026f01a9007b80406038a00f580ec8043a002304830350811fc0902080303ff80c94064e003d03c181ea40f42063303d581eb40f5e0b9506198257c0dae0329032b8000c0e62070900a280cac12420b4b038c819e40d8e075304008121c05a6080b01b78111c1e0e017900b481c0c05fe0beb07e9809f405be00f501c781de4158201cf0049804dc12e600e700808004403320453020b825dc038e07e707f581cfc026a0711063c8221c11d60434809ac1ebc0f5a01a68008c120c0d420783049082d2c0e320709033c81b1c0f5e07a903d581eb407b608ab0378809c40446042902068103c0fce0a9d039f80f44002201c700d6806c4110e07108008c1ebc0f5a01bf00cb806141fd60b850008804d204e30483035081ebc0f5207ab03d682d8c011a06b3053c82b6c18820a9c807ac120c0dae06a1038481ea40f42063303d581eb40f5e0b9506198257c06520657023f81204100607ff019280c9c007a036f00bc80b4c02d2070305f5809f41fa602ff022381e0c0006073100a280cac12420b4b038c819e40d8e075303fc820040a76080b029f80e5c034a053d007a809c4033204530144409f60006073103728039c0f3a019107f3409c609060709036b805a40e060f07035081e0c0f5207a1031981eac0f5a07af05ca830cc12be0657000181cc4028a092105a581c640cf206c702c781204090e056f040580b7c04e2027d0111810a4081a02898517828c40fce068d038881cfc0eea0aad00e7825dc038e0feb00d3c06cc034e0b84813ec1a840f0607a903d0818cc0f5607ad03d782e541866095f032b8000c0e62027d01bb80a2204fb00e703ce825d404f9027182c48120c0dae016903818157c02f20529078381a840f06065700a2812041016053700df806440ad6037701448088c04e2037f02c1814e40d6609c101d340b7e0e0607a903d0818cc0f5607ad03d782e541866095f036b8195c0006073101d08106c002e0973037883ea407fa02df03bd812ba074f057d02a7815a40a42052702ad815940aaa0483032b8147c0a5607a903d0818cc0f5607ad03d782e541866095f036b814bc0b02048702b88146c0a92054101ed80f641156042902558128c0aa606f102068103c0822057902bb8005c145e0a31054e8155c0202053303468163407a2054305078152c0a31037f83d481e840c6607ab03d681ebc172a0c3304af8195c0006073101bc80dc40d1a07e703ba82ab4081a09730078810a2051306a1014482d8c0d65037783d481e840c6607ab03d681ebc172a0c3304af8195c000607310049825bc1f520025007881dd407b2068d025183f5a0513070303d481e840c6607ab03d681ebc172a0c3304af80a240cad) (ReplayFast.packedGroup 2 0x2d303d781eac1016036f03a8808540f06008d07f4819140c820b290053834dc0e320fdf01578095404b60fd3039481c94011e065305a880444010600f7011983eac027e00fd03278193415d20bed04c48196c152201ab00638099c0539008d83a881c7c02ee0483024381ebc0f5a0145000183f6c014e067d04ab81dd412660ac104a48073c04a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27b013c81cac1fd6098103aa8292412aa092704b3806cc035e01b7035282f540d31008d8243811fc09020483019580ca4064a032701cc81eb40e3a0fed049281c7c02ee) (ReplayFast.packedGroup 0 0x3be032e))))
def a11 : List (Nat × Nat) := [(8,0xe907003041520a604c821c100028), (10,0x7f03f01f00c805b02d01000790340120048014), (15,0x10107c03c41900c105b02d01000790340120048014), (21,0x3c41cc0e406a832018209e04e021c0f8048), (30,0x2900f806603200f006802c0124022005), (70,0xf107483801aa0c8063030416c0b405702a414209904b021c100079030812406a005), (105,0x3a41c00c1054828413208704001e4090028), (119,0x8883c419a0c606102d014409e04e02380fa075030817c0ba05a02281080680300178088018005), (122,0xb083200d0058028012408c008), (128,0x70032010006803081780b00500248118040008), (147,0x4001f00f106403041780b8058028013208704001e00d006102c00f0070011), (154,0x6ee2d3821c0fe06102f8108074022), (155,0x70032010006803081600ae0500278124040008), (176,0xff07c03c419a0c105801e00e004e), (194,0x19006803081600aa04901a8090022005), (211,0x10007e83b01b80bc03e01d40aa035), (312,0xafe0c804f027010e048), (318,0x1f00cc04a81f40f006102480d4022005), (324,0x10107c03c41d20e006a83201820b4057024010e08003e01e40d0020), (367,0x4001f00f107603601aa0cd06403141600a604b025412008804381e00d00560280090040014), (431,0xff07b03601ae0c604b01840be056), (434,0x7e03e01c00d506302d815c09904b024010007c03c81a00c204901a8080022005), (443,0xfd07883981c80d5061030414409e04e024811407c), (447,0x1fa0f107303901aa0c104f027010e07c), (460,0xf807883981c80e006a83181820b605a02b813c09c04c825812008704001f00f20680308124040005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d072f80124003e07bb01b780b4c166a017f014480a740f0600b3010a8121c0906100f012a8263c04b6025301288095c04c6033d019781edc066a07af039181ea40f5607ad040580d7c025a0641032380d941ed20139071e8193c1f660bed00af841841b8a073d07ef8031c0ec20e7081b2c070c1ece019707d9837ca025b078304c780514000e0a8104748070c038a0b39008781cbc0e8e012d00cb8306c185203d1000c40d7e0f4207a903d581eb41b16067d032283ecc028a000703ba83f92053b07bb01b780b4c166a00b3019780cd409060481023f8121c0f5e07a103d481eac0f5a080b0682821240a1e0815080682664118a039501cd837140b7605c3006783d541b16022f054c80abc04b2029d054f83ad4122a01ad06f081dcc095e0641020081a1205130e5f0838801240022008d000f81eec06de02d3059a805fc065e07bf03db80cd4068a04830240811fc090e07a104058001405120693033d802b406ca03e501af8018c00ca0643044783e4c0952039481afc2b1c0e36035f01f58379407db0d6d034b40fae0f560c3303d483fa407d30775055640d7e039e025100e2827a4048e069d0117808d4087a035f035240f96028a0d5f032140f8e102a0e3681b2c1a4c015a07af03d681a8c1092050f040a840341332039501cd81a941476080d02e183c8c045e07f1012380abc10de0ddd034e40a261cbe1071002480044011a001f03dd80dbc05a60b3500bf80cbc0f6e048302438202c01660751001783f7c07ba028901b2823141f66081304d880f3c109203df822f83fc207bb080b0031801941be20395040a83e4c0cb10365872f841c4090e001103dd80dbc05a6008d059a800bc0092001f00bf8120c0166075107ef80014065e07b701a28120408fe07af03d081eb4101603dd0144823141362036506f280f3c10920815080683fc4072a046102ca8357c1fb208fb034181ba403ae0773075a40d9620e20487072f801240022008d000f81eec06de02d3059a805fc005e075100598120c101607b7019783f7c051208c504d880874068a07a103d481eb406ca065904248205413320b5904d782f5a06cb107102438397c0092001100468007c0f76036f016982cd402fe002f03a8802cc0906080b03db80cbc1fbe02890462826c4043a03dd000281efc066a0145039880d941fb2081505ac80e540d0600bb07fc40a2602fe050f025480a24171203ce81eec00bc0ea200b300bf80cbc066a04830240811fc090e07af03d081eb410160d5d033e821240a1e0815080682314072a06b704d881dcc017e021d006d82d6416ae0d5681e7c0df4027e06e6800fc0cf4065e07bb019a8120c0902047f024380b4c0f5e07a103d481eac0f5a080b01b781a540d72066f031281b54129a0cab03408029c01a606d106338430c04320d37012a821e40102001f04af830cc124603d304b281f640fae07d504928256c1256092d04ac8249c129e0967049c81ce41321001f834a808640ea20af3000f8231201a706950053818940f5e07a103d481eac0f5a0b35003a80f3c12be0c3304918034c042a100f012b80954051e03d101e983ecc10260ab3071b82e9207a70923035c81ebc129a066f03d6809c40fb6073d057a83dac1a6a094e81e8c03040102087900228027201a700a703d781eb40db20849028782054201a08c5006940f3e0d2a00a703d781eb40ea2002f07ef8007c0db208c5042482054201a00d381ca81b6c01760773003283aca011b0011019780cd420e204830240811fc090e07a100248397c06560329019280c9c01a6008d00dc836ec0d3e0c65053981be40ea200a7010c800e40e62000300ba803ac12da024480dcc1ebc0f4207a903d581eb402ee01b906c580e0402be014506dc834141092050f040a826b409e604f105d98367202bf07af03d081ea40f5607ad0323818440c7e015e80dcc06e4074e069b032180ed603160cf281d3c05dc0ea2021503c1809fc0c8a06510053800e41fbd027f83a8805dc028a000300c283f6c014e06ac80dcc05dc0f5e07a103d481eac0f5a01b9034d8190c0cf606a3045a833cc0eea0849028782054135a0cb90653406e602ee07af03d481eac0f5a01b90322819440cb200390075821240a1e081504d682f1c1b6101b983a8805dc0f5e07a903d581eb4028a015700c2821240a1e081504d681ab40d0e04f303ba82ecc073e0ac08046c0c9c064a0329019580cf4065e07bb019a8120c0902047f024380b4c0f5e07a103d680dbc011a0dbb034f81b140cee09430632829cc0d160751005381cc4000607750088808540f06010307ed834dc1362108f01578094404aa0fd300198384c004e008f038083fac0e1a000f0040808cc018e0b8504d9809a4037209948081c36ec0d3e075103d08111c02fe0b33017b82d8c0126096f008183e920223037f038540236065e07bf03db81eec066a07a103d481eac011a0f3d023f81204064a0327019a81eec0f6e07bf01978023401de07ab03d681ea40f420d8b00bb80ca40906048703d7808540f0600a7069b80954131e011103238184402bf0da7060c8257a0223048700bb8120c0f5607ad019a81ea40f42032703dd81edc0f7e032f00468362c08fe04810192803bc042a0d37013181e0c065607af00a282adc038a0c7100888057c18f2027b05a0806b41bb2027e813dc1efc0f6e0bd50239406c6028a0007047482a040e5e0d5480afc051402ee07ab03d681ea40f420d8b069b837141f7e022f0185810f420990111819380c940652032b02418121c06de050d025080e341b8a040700d68360201fb07a103d581ea402ee07ad06c5803bc042a0d37013180514156e0c7104258070c08ba01c503c181ebc0a1e09ad027a812ec137200f7023982d04035a01b1013f83714110e043d04f9828c201ef03fd0666403be06fe0d048046c05dc064e0325019480cac09060481023f8121c0f5e07ad038f81c740732008d032181a4c0cf6014500e681cc400060775034b82b04039e0251008c80714167201c3069b803bc0219) (ReplayFast.packedGroup 3 0x1761016036f059a805fc00ba0dbb034f831940262068b03a8800bc0272070b0096821240a1e081508068011c072a070d0684808bc04ae0a98809cc08540f0609b08096c1ebc0f5a070b04248143c102a100d0462837a4072a070d03b983aca00bb07a103d481eac1cbe0289079e80a241cbe1071002480044011a001f03dd80dbc05a60b3500bf81edc0906048703d081ea40f5600b300968018c0096005d01ee83f7c07c6076906a88064418e20fb306f2837ca025b0289072f841c40092001100468007c0f76036f016982cd402fe07b702418121c0f4207a903d580a74201e0263009683794175e0c708096c41c40022))
def a12 : List (Nat × Nat) := [(15,0x1e20e907003201820b4054829c14009904382000f2048), (46,0x3e01e20e907303901c00d5061030416c0b405702a414e0a2050026412c08804382101000790340124050026), (70,0x1d20e006082a414209904382000f2028), (105,0x7c03c41cc0e406a83201820b805b02d01600a004c825811008704001e40d006102400dc05e026), (119,0x1e20e6072035418209e04e021c0f8004), (123,0x1f40f207883ac1c80dc067833410e04c), (126,0x3f41f00f107303901c00d506403181820bc05b02d013c09c04c825810e08003c81a00c204901a8080022004), (129,0x7003541820b404c825812008804381e40e806002c81240780370180080018008), (136,0x3c41cc0e4070035418209e04e021c0f8060), (156,0x3e016808003e81e40d005801c00d4048014), (175,0x13c09c048021c020004), (216,0xa40440190090030817c0b404901d008804001c00c804400c004), (220,0xf807883981c80e006a03201820b605a02b813c09c048021c1000790340184092020), (317,0x1fe0f106f033414e09e04e021c09c004), (319,0x3e01a80c805b02d010007903a01a00c204901e00d4022005), (467,0x1f00d406402d816809004001f40f2068030812406a005), (474,0x38019008003e81a00c20550248080022005), (487,0x7e033019008703e01a00c205802480d4048019), (488,0x13609a02d816809903a00ec07003701a80bc04c019), (489,0xafe0c804e021c09003a), (494,0x1e20e906082e01520a0047022010e07c03080a0042019), (495,0x10007e83b01aa0bc04e81e40ea035), (497,0x7e83c41820b805002640fa019), (498,0xf105c02d01520a405002201080610288124068028), (500,0xaa811004802280a002f0100044014008), (501,0x57e088024010e0500178080014008), (502,0x1c00cc05a01f40f206102480d0040005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x185032b80ca41bca0f2706af81b9405f20fd905c682a2a00bb107102418397c003606a103d481e840c6607ab03d681ebc172a0c3304af81d440022032f03468330c0e120049036b81edc0f760487016980dbc00ba00c5059a807dc000a002f004881b941f660de5001f8018c0cad0091809f83f62007f06a1005281ea40f42063303d581eb40f5e0b9506198257c005e000503c181d4412420b4b038c81c240cf206c7032b80344028a01cf002a8024c167201c3002980244032e003f0040840f201a307ad03d782e540c66065700a280faa018b0483035081e0c0f5207a1031981eac0f5a07af05ca830cc12be0751049082d2c0e32032f03468330c0e120679036381b5c067a07bf03db81eec066a0487019580ca4064e065700a281cc40006077501f48073c00fe00dd0049804641ec600d100e680714167201c3074681b94032e027907f5826040eaa0b85000780314035e01b7003b81bc404370de1054b4034609060633019481ea40d1a07a103d581eb40f5e0b9506198257c0cae0003038480514065603e90049801fc039e0775074080c9c064a06a103c181d4405a6036f0223805e402d20fd1059981c0c01ce00f10394809f416c60223010d803441022025383f3810341f9d00d1840580344072d021b824181c0c0e1207a903d58086c03320453020b8071c1462043700da81c4204370483034681dd4090207af03d481eac0f5a042902068103c146207e7054e81c44101a00f707e681bc201a30483038181c240d42050d025480e340e2200d100cc8035e082e105900e340346109607af03d481eac0f5a042901f080f64081a040f03fe81f9c153a0aa30422821d20183084b03d781ea40f5607ad028782054011b09ad07bf4017620e20483072f81a840f5207a1031981eac0f5a07af05ca830cc12be0751036b8120408fe048701698202c06de070f028782054003e0b3500fb82314072a00af01ee81dcc024e0aa5032b82d5c006f0de503724007e064a032701bf4006e002207bb08388120c090e02d303d0801241016036f072f80234003e005d000d836ec0d3e0c65037c81d441d0600a700ba808641cc6013904628143c0e15001b802e8397c20e20049000880234003e07bb019a8120c090e02d303d081ea40f56036f00bb8006c158e061d034d81a4c1866095f0741803ac006e02130025c062c11060d36801bc397c20e20049000880234003e005d000d81a6c0f5207a1030e81eac158e0c3304af803ac06de02d303dd83a0c068a03e5019a81a4c02ee048302438202c0d46035f04248143c102a040901ca83cfc01560a8b000282d44021a021b00ec82fda00370e5f0838801240022008d000f805dc00ba07b702418121c05a6036f014480a740182001b005980f8c00c6004b07ef839840ed2065106a8837942159001b872f841c4009200110046801740512029d006080854003e0177019e80cbc0f6e07bb019a8120c090e02d303d781e840f5207ab03d68202c06de0a8b05558113c006e0813048280bcc013a0ef500588034400ce005b006b81d240eb20ba707938094c0ca2064106b0801f400f6001b0738403060f060215000f805dc067a032f019a8120c090e07af01b7803040166100f01f1823fc04ae0255012c83984131e093d035681a1c127203d104a58106c1026009d03b983652083707ab03d481e840c56095f061981ebc0f5a0381039e80a3e1ed60c048060c0854003e0177019e80cbc0f76033502418121c05a607af03d481eac0f5a080b01b782a2c1556044f0208800dc05e600c100b1c204c013900c183c18085401620ef505d381d840ed20259014782a541b29009d840584382006f07af03d081c8c0f5207ab03d68362c215202f9079f8029c1a6e073d001b81afc0ce6062b049e81a1c04ae095f060e824e41866094b04b183dac01820081004e8026c02c60c0e8208c1e0c0a1e081501cd80e54019e00b102d282e9c1fbe025903b08036a053b0289072f841c40092001100468007c02ee005d019e81edc0f760335024181204090e02d303d081c8c0f5207ab03d68202c06de0d0504248143c102a039b01ca8079c089e040906c580a7406be03dd05738016c21860a8b04e481afc0ce6062b079d816841bca0c1d01c3835ac181e0dc505d98393a0813081504058143c0736084901a28120c0902047f03d781ea40f5a0f55078b835340fda0bb3016ec133410620f58814ec017420e20483072f801240022008d000f805dc05a607ad01448341410920815024080dbc1016050f01cd8079c089e0395024380d14066a032f046281e84025a029d0545816dc019e07bf03db81eec08fe07a903d5810241bca05950638835ac05ba0a0705d98133410a2084d02dc810ba081307ab03d681ea40f420d8b01ca80e6c019e08c500bb806e4070e0dc5011782a6404b20915006d8101e0ee60640814ec033c1a0a07a103d481eac0f5a036508548362c1e7e0387014e81a1a06cb081503f481fac02fd0289872f841c40092001100468007c02ee005d03db80cd409060487016981e840f56080b01b781d440076028901af80e9c042a078307ef809fc01660f27017c82a2a06bf032f03db80d1420e20483024380b4c0f4207ab00248202c06de0e5f01ee82a2c05f207eb040981fa402fe006f0793819620513036f002480b4c20e20483002e802341cbe0011000f805dc0076075103db80cd4090e07a1014480e9c1fbe0de50053835b41aad028981b78012405a61071024180174011a0e5f00088007c02ee003b03a880cbc0f6e033501a28120408fe0487040580a24151600b301af8055c1bca03ce81afc1d440f5e07ad028782054118a039501cd826c405a200cf04cd81ab40d0e0d4d014ec1dcc1d6606fe8144c0b4c0f4207ab0024841c410160e5f017c81fac102607e900bf8055c00de02ec80abc055c0cb1017f83d481eb41092050f077d404b6101600a700588278c1ab9005d872f841c40092001100468007c067a032f03dd80cd409060481023f8121c05a607af03d081eb400b9) (ReplayFast.packedGroup 2 0x3031b81ebc0f5a0cfb038980cac0f5207ab040181ffc10020dff051981a3c0eea03eb06df804640dce010d05f68114c01e206f301ec80f6c10ca04a301e68208c104e0bd3002c4004620e20483024380b4c0f5e07a103d481eac0f5a0049040580dbc1cbe001101a281edc003606d70350818cc172a070906198257c0ea2005d037d83c1c0072))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65900a28000c0036034f059281eec0f7e068f03ba80fac1b7e0119037382fb40de608650382810f4136e040d002ec292c0fcd001b819380c9401de002b019480dfc0cb2) (ReplayFast.packedGroup 0 0x6e01de002b0389833ec0c6e))))
def a13 : List (Nat × Nat) := [(8,0x7483801820a904c821c100028), (13,0x10007e03c41d20e607203541900c206082e01600a9051028413c09c04c824812008a044021c0fc07c03c81c00d006102c0100050020), (15,0x1fa0f107303901aa0c1050826410e07c), (27,0xf8078830414009104702200f004c), (31,0x3e01c00b404e024010e08003e81e00b004901b80bc040019), (37,0xf806a02000fa07903a01a00c205802a811006e014), (46,0x4001fe0da06082c013c09c04c8248114040), (70,0x4001fa0f407603981c80d506683081780a204f027012408a), (72,0x190068030816009a0490120050010005), (78,0xc105e02e01520a7050027410e040), (96,0x3f41e80f107303901aa0cd0608278138087), (104,0x2200f8048021c0f006102480bc040008), (107,0xb003801ba0d806b835418c09604a82000fe06102e01580a0020), (150,0x7883041780b8054829c14008403e01e4072035), (171,0x3f01a80c805a02b812008703e0184048020), (177,0x6082e01520a7050027410e040), (191,0x3f41e20dc06082f01600ae052023010e07c), (269,0xf106f033c19a0c605702380de04e), (297,0x7a03601ae0d5066831017409e04e0248114054), (327,0xcc057f06a030814409c02a00e804401e), (366,0x10007c03d41d80e406a03041780b805a02c014e0a40500230114074), (434,0x1fa0f106082c015c0a404e825410e07c), (515,0xae0480104062010), (516,0x1fa0f107483501820b805a02a414e0a004e821c0f8079), (520,0xfd07c03c41820b805a02c014009504001f40f2068030816006a020), (525,0x330035013808702a00e8044004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f03ba8143414120be1025980fec09320fee802cc007c064e03250389808bc036a01ab06ee80162002f03270192800ac0f5a07ff03d581ea40f5e0329040184234028a032b00bb8007c19f6068f03ba83ea4039e01c3008c803bc00060c4b008680e640dce00f102888111408ba08ab03798014416820227015080162002302d303d781e840f5207ab03d68012420e2080b01b78397c090e047f02408120c00220513000b801bc0dae06a1031982e540e1206fb061983c1c12be0751001c803ac030a06570194829641f2608c50372838f4072a0e5500c480354057a070f04ee81c44044a0d4c8037c005c0022107102418120408fe02d303d081ea40f560049040580dbc1cbe0089003781b541b76069f037c81d44007200eb00ba80604176a07ff04028204c069e0aa7079f8319415160f530002825bc0e6202ed032a406060d3e06f9010c8144c118a0dbb001c81d440f5e07a903d581eb40e160849040a80e54073602b9079281c3402b2038701ba83c5c02a2019d0674401be011200170008841c4090e02d303d781eac0f5a080b01b780b041bc607ff040282054154e0cfb0037803ce05da0fe88044c005c20e20011028981204090e07af03d081eb40092080b072f802240daa0dbb034f829cc0df20751001c8000c01d6073100ba839fc19a6020700a48423c1c26070d015881c2c102a04670668402260652032b000b8004420e2048703d081ea40f56004901b78397c059a02c1015b80224158e061d034d81a540c8606a30352830cc028a081505498257c041a0c9c8044c004405960579015b8162c0302056301608161c059a053f072f81eb40f420017019380c942152052301948147c0656052b02ae841c40a260591024181604090e05710240811fc05a6051b03d781ea40f56004902a4815bc06de053b0405814dc0a6200f300af8341407020dc50424820541e2e0a9304ed8022417de0bfd010c8089c14de0be101ba8371c1756081d040f820840a66058504e081334109a057b029c814f40aa203a906388230c190e056702b6815640a9a083102bf8142c0a820555046e83784092a080902ba8154c08e60c9501a2814740a5e013f07178001c0a5201a3017f80c040f7a05610292815140a3101a38297814740a36052704648145401f700fb02a14056e13ba015100ad835e2027f07a103d481eac0c4a02710635403ce0652032b0169841c41016036f072f81d44034600f303ff82054027d01a3840182124027f0b2500ab403ce072e001b019380c94065207af03d481eac0f5a00f3032c8196c0ca20f1704ed82ff4044e0a6f010c800e401d60bab022b82074099a084d0322805440c9a050b00538056c027e049504ee835e40c9d00f383a880c9c064a0329019581ebc0f5a014500c280a4c0dfa0dd1078b81b7c1b7a0bab03b282b5200370327019280ca40f5e07ad032581b640db606d1039882124102a0f1704ed832f41f8e0d4d0113800e414de0bab022b82074099a084d035481b340a1600a700798125413ba0151036781db402b60a38800bc41c40022051302418120408fe0487016981ebc0f4207a903d581eb40092080b01b78397c003606d70350818cc172a070906198257c0ea2001700fb803441caa02c7016280acc0ffe0ad3038880d3c154e0b2501c481eec067a068d059a80014005e009103728379417da065703788051400c60775000980fac039e007f008c829fc00ee012b80958043a01a3051303d781eb40e1e0849040a8403414060394800bc41c40906001b036381ebc12420b4b038c81c5c1276093904a58397c0d4207a903d0818cc0f5607ad05ca830cc12be07510384819e4009206d700088144c0902047f024380b4c1016036f019580ca4064a0327032b805140e62000300b680b1c058a078301598068c0e22022703a08005c0422080703ff820140716034f05928330c0d1a00d103ba8073c0126011906df829fc1d1a010d0372822b404ee072903788260412ee01af03aa8087e166e0fea8108c1c240566071100d181a840f0602c5016381ea40f42063303d581eb40f5e0b9506198257c0dae0657000181cc4028a0751033c81b1c14de0dff035981a3401a2077500e7801fc0126011906df829fc1d1a010d008781b94043e0277010881ca41bae0bed04c0825dc0f2606f103ab81d54049301af06154005e0dae065700a281ea40f42063303d581eb40f5e0b9506198257c1cbe06a10169841c41016036f0223805e402d20703017f82fac081a027d04db82fb40f7e001703784089e0f5207ab002e4005e20e2084b01b781ea40f42063303d581eb40f5e0b9506198257c05a60e5f035081c0c1fa602ff032b81d440dae080b01a780b7c002e07ff007380a841465016d800f81c3a0037107100088144c09060481023f8121c05a607af03d081ea40f5607ad00248202c06de0e5f000d8040c0daa0dbb034f800a4026207510462805b4176a02b1011380b0c0ffe0813038682b4c069e0adf051880e240f7607bf019e83194166a002f05b18028404aa0b3d012481c04046a043d00dbc11c40861016d828981ebc0f5a070b042482054201a0395015c81c3202071071028980b4c0f5207ab040580dbc1cbe0de3016680b04030202b7016581ffc10260815056981c4c069e0aa7059281b640d460d050347828c40f7607bf03a882cd4000a03cf06f282fb40cb206f300a281cc40eea0bc106e94006e002210710240811fc090e0049072f80cac0652032501938006c14e6011101588089c0586070d034f81eac0d8a067703d781eb412860b290619836ec009206d5000181cc40c6202d303d081ea420e2080b01b78397c0f06016d03ff80d3c164a01030632405b60f5606c5033b81ebc0f5a09430594830cc1b7606d5000181cc40c6207a103d4829bc1bfe06b10081c1a2c0eea00c506df81b8c1c260fa50049804641d1900c580b683a840205001b819380c940652032b08388144c0902047f024380b4c0f5e07a903d581eb41016036f016680b04030202b7016580dfc0035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcfb0347805140eea0fa9003f8005c059a02b70165801bc0e25001783d781eb4003e0cfb019481a3c064a07ff03d581ea410060327084681dd40656002b00a283ea401ba029505b080c9c064a002b00bb80cac0f5e07ad000f833ec0652068f03ff81eac0f520803084681dd4028a0fa900e78071400fe001700f6801bc00a20059028882da200df) (ReplayFast.packedGroup 0 0x5e0ffe080303d781e840f5207ab03d68202c06de001f001583574211a))))
def a14 : List (Nat × Nat) := [(8,0x3a41c00c1054826410e028), (11,0x7883a01cc0e407003541900c606082d81680ae054829c14a0a104f0270132096048023010e07c03c818404c020), (13,0x4001f00f107303901a80c806082e01680b0050826410e07e03e01e40c2058024010006a005), (98,0x3801aa0c105a026412008804381e40e806002c81240780370180080018008), (104,0x1f00f107303901aa0c105c02c014008704081f00f0061), (121,0x2bf02c01400920470230110010), (125,0xe3831c09e049), (129,0x6a83201820a9050026410e08103c81a00c2028), (149,0x2900c803781a00be058028013c092008), (159,0x19009e04e021c090004), (173,0x1a80cc05a01d00b805802a814009e04d02200e006a014), (182,0x3e01e20e607203541820a104c821c0f8078), (219,0x7f83d81b60d806b831812c056), (271,0x330036c14409c01d008803c01c), (275,0x2000ff06d030416009e04e026410e040), (292,0x7203501980c806102f816809e04201d008803800a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x699034e82a5c087a0b6f05a3827ea01130177016080c9c064a0329019581efc0f6e07bb03a981fe40ffe080303d781e840f5207ab03d68397c042a008902868089c17c2039701088029c01fa029d00c08111401820f81013a84274046604b30326807b41b82027981318093a03030329019380c9402be00a703c18085402ee02c100c0809e2053b0fab0144c051c09590279819480c9c064a015f03c18085402ee02c1019582adc14fe064d06ed807b402720265839283f6a030300a700e98098c16c6024b07e98356a01fb00a7028681e0c042a02c1019380c940652032b03d781eb4028a026503ba8060401fa04450060809d40966079700f681764199e0b33017b8022c1f420093013bc2b0408e500fd83ba80514014e050d03c18085402ee02c1019380c940652032b03d081ea40f560267013b812d40966079700f6803f4199e043b023980ff418e1027783ba81ebc0f5a09cd024c812540a0204fd0209811cc00260dcd003b8092c00fe023307d4810bc1f09026783ba8029c00060ac107ed8094400fe009300f68092c16c604b3011983f4c0932049505b381bb20303050300c0818340965026580a281d040a1a0783010a80c9c064a0329019581ebc0f4207a903d581eb40c3602650136830cc12be02670222809d40966077b02ec82b0416660093081f409d6139a04fd07c6409b614ee093704988254c0cd2067f06e44099e028a00a703c18085402ee02c1000183f6c03da04b3024a813f40d0a026700e98098c16c6024b07e9808cc0d1102678160829fc13ce0d428132c051405820503027d808bc096a04b301fa807b40c1a043b020180ff40d05021180bb80b041b16061f083e832dc0cfa0645000181cc41866077500a280fa4041601cf003f829fc18f2021103cb807b416ba0209010d81aaa0423067d03ba8143409660bed024c82d9c0d55008983c18085402ee02c1019380c940652032b03df81edc0f76075303ff8200c0f5e07ab03d68397c0112039700d283c8c0e7e00d50053806cc0c8e0fe900af818fc0c82065b059480164045e071901088093c03da01e500f5812cc095a0bbb00a380fec053e064f0155811220423065b01578095405320b6300d5808361fa6065280d9c029c042a0177016080c9c064a0329019581ebc0f42072303d481eac0f5a014500df8111416fa022f0060810ec004a0775069d8016403660c71023980ff4095a0e0300f682204049d01b380a2805dc0582071f038e81c6c158201cf0151809441c9a0a7f00e180a7c049e01b300cb8099404ce01e50103c07ac18550025853b824dc1262067f03348186c12a6002504af83b4c1865002580a281e0c0006073100128068c16c5002580e98024c1c9a0a7f00e180094036601ad00cb80066185a00188060c12fc0c1600c105b64035602ee02c103df81eec0f5e07a103d481eac0f5a0d8b030f841f4196e067d032281adc0006077500a280fac11ae01cf03558338c14fe0e25050a806d4081e043d021b402260f06021500bb80b04064e0325019480cac0ea60803072f8143c0a22038d00448029c037e015f03208196c045e00c701258098c055e025505b183f4c0ca60ce300d583eac028e00d480dfc029c0f06021500bb80b04028a016b03ba806041b8a0ac101288024c04960b63011983f4c0e0d018183ba80514014e0783010a805dc0582022f00638092c13660263012b8094404aa0dcd03a2822941c9a01c3004d8316415820b6300cb8020405ee004500bac30bc1821016b80bb80b040d22022f01258098c19c60a7f07e081a2201130177016081ebc0f4207a903d581eb41cbe0d8b083e832dc0cfa0645035b8051400060775021d83ea411ae01cf03558338c14fe03fd050a806d4078a043d01ff810c2010b0e5f0838801240022036f040580b4c069608e5048381eb40f5207ab03d782364119e0017016080c9c064a0329019581eec0ea607a1034a8192c0d02013f0655808540f06077500538021401760aa501e18096405ee0fd3001781b4c1666016b0119811140495008580248397c0d2a07a101b780b4c002208e506558029c064a0327009f80ca40c96073108388202c0696090703d681ea40f5607af046c8233c002e02150340809c40582032b019e81efc0f6e07bb019d81fdc0ea607f903ff8200c0112008500ba81434044e0be1065e80e5c213a06cd00c0806fc040e0df90369811c41f110207836781254079201f181fe80fda037f0695005381a040c4a01bf07fb83f4c0e4a06d301f5808cc039302510125406fe0d02064b03ba80954012a0093012582afc04660013036981b3c035f043d04fa406060d02064b03ba8140c045e04b5025980ff40c1a06cf07118092a02eb0695005381a040652064b03ba80854064a0327009f809c40582032b03df81eec0f5e06db0117834ec018e06cf00ba8092c0a220445002c80604034702f700cec00bc06390181836d81a540f060681004580a94012a0299003d806ac0ebe06d3052e82d1c03220e250366405d60db606810325818940d2a02af0128809541fee0fd3039281b4c07d601ab00a58053401ab029906f0812c2010b0695005381e0c042a0329032580c9c064a07a903d58111c02d6017d059981b4c05ee008b015280284012a02830042814341b8602268042c05ac0da600a7034081dd4058206db0117834ec018e009b03678021413ea07e7006a801640532007b00df81d7c15a100d5811780b040a22038d04fd821d4036a026d067e402260d2a0783010a80c94064e013f01948192c0582032b03d781ea40f5607ad0287826b417de01a5004480354044e0cbd022a813d4097609cd01fa812d201ab06950053808540d0202c1036d808bc1a7606cf006a8092c0c160bf3050b403560db6069503c18098c055e025505b183f4c0da601ab0437809d403910089834a8029c0d02044700b5805f40da60beb07e98032c011604370219826dc054a0235036d806d400df0299002cc378403e204b2800bc0c9c064a0329019580cf40f7e07bb019d81fdc002d) (ReplayFast.packedGroup 3 0x1ab0329019581efc0f6e07bb03d781eac0f5a0e5f006a802ac03660643032383fa40c7e0641032d80854165207730552808bc00b20719015480964049e0a9f010dc079403d60bba80d9c27fc01560393014e81e0402ee02c1019380c940652032b03d781eb40ef200db00eb8037c01ba0b39056083ea41b8a0ac70136801641a5e01b28044c05dc05820329019581efc0f6e07bb03ff8200c0f4207a903d58397c01120ac7030e8190c0cf60c3300a281dd412be0b11056081cc41572020b00e7801fc0d2e0a7f006082f8418f200fd03cb807b416ba0209010d81a6201fb050d033d81dd409660bed024c82d9c0d3100c180a2805dc14fe0693033d80b040d4a0d3b0117806d419c6))
def a15 : List (Nat × Nat) := [(11,0x3c41d00e006a83201820b605a02b81520a7052828413208c04381f00f2061), (12,0x11c05a02700e805c01e00e003c014006), (18,0xe006c03541840b805a02b814409e04e026412c092048023811408804202000fe07d03a01840b004901d00dc06a02e0120080022006), (44,0x10007883b01d00b005701fc0de02f), (55,0x2fc10007f03c41d80e805802b810007f03b017807c02f), (66,0x3801aa0c1054828413208703c8184090028), (68,0xf107403981c80e006a83201820b805b02c015c0a7052828413208804381f40f20610248100050026), (96,0xb003f81e20e607203801aa0cd06302d81680ae04c825811c08703e81e40c204901a0098040011), (106,0x8003f81e20ec07403981c80e006a83201820b805b02c015c0a7050827013208804382000fa079030816009204101e00a004c024), (126,0x4b81fe0f107603a019a0c105a02c015c07001f00d004c011), (181,0x7f03e01cc0e006a831816c0ae04c82580fa07903a01840a004901c00dc05c020), (186,0x12805a02a00e803c01c00c0054014004), (192,0xff07c03c41c80e006a832018c0c105c02d014209904b022010e07d03c81840a004901b80d4048010), (206,0xd805c026412c09404400d402a005), (209,0xd806a82e013209604400d402a005), (215,0x6d835c1aa0cf063026412c056), (223,0xfe07c03981c00d506302e016c0b4057026412c090044021c0fa079030812406e0350130090040011), (228,0x8883e010007903b01d00b0038), (248,0x7883b819e0cd065031811c04e), (259,0x7903901a80d206602d012408403a011007803800a), (262,0x354170099048022010e05601a8054020005), (264,0xff07883b01d00e0063030416c0b00570288138092048023811408403e81e40c204901f00d804c020), (269,0x1c0c0fe07d03d81e40d2049), (306,0x7c032016808003c81d00d0058028012407803801a809002a005), (307,0x8003fc1f00f107603a01aa0c805c02d01600ae04c824011008704001e40e8058028012407c03c01b80d405e0260120080022005), (310,0x2bf830815c0a204f02700b402e), (314,0x10007f83e41e20ef07403901b00d506102fc1700a2), (315,0x88033813c09c048021c0a004e02480c0040011), (316,0xb082000f207603a01a00b0038), (324,0x10007883b01d00b003801840a2049), (334,0x4001e20ec07403041600a104c81840a2049)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef001580a5419f60637034781ad40a22044500a281dd400060c3302728138c07d6084d0261801fc01260fd1007381ca40dce0b63071281d6c0efe06f301cb8004c002f00c9003e4001606de02d3000882394067a07bb019d8202c069607f703a981ffc100607af03d481eac0f5a08cf046c81e8400921071072f8005c166a0033000281b541b76069f0014804c418ca068b00178009c176a021503c182d8c008a00e1038681434122a002d858681952004f068b03858143c201a099901ca81c340b760059046a812cc108203fb024f4001606de02d30008823940f760017059a80cf40f7e07b7019d8202c069607f703a981ffc0f5e07a903d581eb4119e08d9048381e8400921071072f8378c000a03e30013800b4158e061d0748819ec0d260c3300318001c015a095f03988010c0a1a0bdd077881e040b2a0ff88021c1a4c0cf606a5069d81a641c1607a903d0818740f560ac706198257c0cf6077500a2810ec1582069700e780302005b0e5f08388012406de02d30008823940f5a07a903d581ebc11b2080b046780d2c0ffe0753000b80014004e07bb059a80f8c02fa0de303db8200c120e07a10391808540f0600b300218143417ba006502dd842ec141201d7006e803840236014707f98022c011e098f084e823ec16720a7f0017800b403320c710191837941b1610610040806c20087000503c1808541cbe1071002480dbc05a60011047281eb40f5207ab03d782364101608cf01a581ffc0ea60017001381eec166a017d06f1800cc067a07bf03db80cec008600ab002283714186e002f081a8048c16e60de507f48018c037d00458059808bc138a024b04d980954008a008a8055c0dbc05a60011047281eec002e0b350059800140f060215072f841c4009207ad03d481eac0f5e08d904058233c069607ff03a98009c07c6017d06f181edc0f420e930031805140eea109d06ab83ecc1bca0d8b001782b04013f009300454010e05a608e503dd82cd40166021503df80cec0f5a07a903d581ebc11b20e95033e8018c028a016a8013c0dbc05a607bb059a80f8c02fa0de3001980cf40f42080b034a81a041956021503c18010c0db6050d05ee83bc400ca077307578009c05ee02330042c38140da50043811782714004d003382e08240a004f069500538092c13660255002283fda000b036f08388202c05a6001101a581ffc002e0de3047281eec166a07b7019d81fdc0ea6080303d681ea40f5607af046c81e8400920e5f001381434201a0bdd036c833ec0d460637068281a3c00ca00b102dd80014217604ad006e82d5c028e06e706f280faa004f036f08388202c05a6001101a581ffc002e0de3047281eec166a080303d681ea40f5607af046c801241cbe002700198010c1d2a0e910586819640cb6050f04cc80164072a08c502e1801940ee60aa50028c0aa4153d004380088005c00920027001980dbc05a608e503dd82cd4067a07b7040580d2c0ffe080303d681ea40f5607af046c8241c20e20e5f003180514000e0051002182b1c0c3a06a3033d81a9407d6050f04cc801640546039502e182a7a00a30de302ca80bbc072a0401028781bcc20ea068e8021c012400220017001380dbc05a608e503dd82cd4000e01450031800cc015a017d08388202c069607ff06f180cec0fee080303d681ea40f5607af046c8241c0086050f01ca842ec0b76077900eb80374096601c307f2811741339004380038051400c6017d03d781e840f5207ab03d6833ec0c6e0d05034780144186603eb03ba83be4039e00e7016b400ce06de1071040580b4c069607ff06f1823940f760b3503d781ea40f5607ad046782364120e07a1072f83a4c1aba0693033e81adc000e050f0583802cc138a039504628362c0b2a02e48013c0dbc20e2080b016980d2c0ffe0de3047281eec166a080303d681ea40f5607af046c81e841cbe0695036c81a04195606db00538143c1332022f04e280164072a05c3003280a7c055210ba800bc0dbc05a60011047280cf40f76033b040580d2c0fee075303ff8200c0f5e07a903d581eb4119e08d903d08012420e20e5f019580ca4064a0327000b81b541b76069f0362819dc0c62094305398044418ca068b000181cc4042a0783005382ca40eea00c506198009c0a1a0ef1004483e94010a009f00498046405860b63004783a34044e003307e980204047a074107f581c040132004305c2402260daa0e130847402160a1a07ab0362819dc0f5e07ad04a182ca4186606d506dd81cc40d1607750001803140c62069f03d081ea41f4a02670049811141fa90027853981a2c0eea069f0053808540652032b038680ac4045e002701258093c0a2201ed0259812b4029203fb07d281bbc00fe0fcc8013c1c34018e07ab0362819dc0f5e07ad04a182ca418660a7303ba81a7c0f060dbb03988000c0c620327019480cac0f5202af012b8094404aa009b07d28009c16a60b63004083eac0292000f0377800cc09620feb024e82e1404d2029e800bc0ca40656036f01698004411ca033d03df81eec0676080b01a581fdc0ea607ff040181ebc0f5207ab03d68233c11b209070024841c41cbe00170160802140112039303c080a7401aa00ab0321819040c8a0181010a81dcc154a05c1022280384208100ab81c980a740f0202c1019380c940652032b03df81edc0f5e07a103d481eac0f5a0779005c802dc01560ac7033d83ea401760dea805bc1de40f020177016080c9c064a0329019581eec0f4207a903d5802dc01760aa500eb8037c01ba0ab7053f82b04157e0c71063c8004c04f500b7805881e0402ee02c1019380c940652032b03d781eb4016e00db00eb803741672026d07d4402de0162021503c080e4c05820327019280cac14c600b700cb8074c13760b6302e0811141f1501978334819fc167201c305248065c125e0feb005ec254412cd00b983bc805dc05820d8b0353819ac0cfa02110560802f4017201cf059c8070c14920197081d406ce13fa0fea806ac1e0407260177016080c9c01a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ad040580dbc0d2a06d706558192c027e051102228139409c6084d01b3820dc1546007d054682c84139a0cbd0770812d41f3e07e7058d8102a00fb084d034a8111414b60783034081ebc0db6023b069c8136c0d9e0fd3071282d8c0d9a02830021c064417a1002b819380c940652032b03dd81d4c0ffe07af03d081ea40f5607ad000f805b40cb2) (ReplayFast.packedGroup 1 0x157084d003f83f4400ee00e700098355c1c4a06aa803ec0c9c064a0329019e80cec05a607af03d081ea40f56))))
def a16 : List (Nat × Nat) := [(2,0x7003541820a904c821c0f2028), (11,0x12e05f82b806e03001780a804c00e), (19,0x3c41d80e807303901c00d506103041780b805802b81440a004c81f00c0019), (21,0x1e20e807303901aa0c806082e016c0b405802b814e0a5050826411008703e01e00c2026), (22,0xe807003081700a9051028012408a0440180050010), (25,0x7c83c41820bc05002640f2019), (33,0x17c07c83d41aa08003e818409a03c), (34,0xf806082f01700b605a02c014009904001fc0f207402c00f006e0350178098048019), (40,0xa083f80fe07a03c81b8082037), (62,0x3c41d80e807203801aa0c806082f016c0b405702a81520a7050826410e07d03c0184090024), (66,0x1aa0c805c0280132094044021c0ac048), (68,0x7f83c41c00c806081800a2011), (79,0x8882d00e803c01c00d4048014), (85,0x55408884001ee0f507883a01c80d806a83081820b605802b81520a704c825812008a04402100dc05002480f806c03501800bc04c0200088028010005), (94,0x308169c15c0a204f00b804401e), (217,0x183814409e04e008803c01c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1702598072c07f601d1005681b3a007f0329019581b5c0d1a0657037d80a740eea0ee8800dc143c0f5a07a903d781eac064e033b0192826b409e20bab027981e8421520329019580cf40f7e07bb01698202c06de0c6705d98006c09c2089f026f80c740f1a05d902e0802cc142e04b301cb8175407f6048b06f0806941e460b7d039f80adc038601d5013180aac007e0055003e808bc049e009b014f80a6403ca01eb03a78020c0f16026f00d681af41319007d8322838cc0d550055833e81a141afe0047845381a22007f02b70340832ac0c960d3b03674006e0f5a07a903d781eac064e032504d68143c09e60bb3027882eac0652032b0266820c410a6001b014e8009c059601ed00dc4009e0a1e04b302568378407f6040b07718127a00370c67019380c940652032b036881a040c96013f03ba8009419aa02cd015b8006a004b014b00a6812b2000b036f01698004411ca033d03dd80cec1016034b03fb81d4c0ffe080303d781ea40f5607ad046782364120e07a10024841c41cbe0005001282cd4007e0dbb034f81c2418ca068b0013800bc0f06051102228296c120600a506f481dcc16c604e50271816ec014200e102df8213401320a6500238014e164e070c801fc0dbc05a60011047281eec1cbe107100248202c0696090703d681ea40f5607af046c8233c000a0025059a81d4c0ffe07a1003e839540172003f056381a841d22067b0349830cc1206006300a281dd4209200bb03c0802a41bd5003f81b78202c05a6001101a581ffc20e20e5f002482394120e07ad03d481eac0f5e08d9046780014004a007d072a81eec166a075303c1800fc0a220445052d8240c064200650057842ec008300e10488400fe06de02d30008823940f760e5f0838801241016034b048381eb40f5207ab03d782364119e0005001282cd40f4207ff03a9801f401720179072a80cf40f6e063305ca8330c0d1a0f4f06198029400c6014503ba8001c12be002f001f838140e06004100608014c0e220055082482f72018309c50671807541575003f83d481e840c6607ab03d681ebc172a0c3304af8018c02f202f1013e83794007d00b981b783954166a0695036b81a041956078302888111414b60903005d81dcc014a03210488801941731007d81b78397c00fa00b9035080136009a06a2805cc1e8406de02d3047281ebc0f52080b03d581eb4119e00b903dd82cd4069607f703a981ffc11b21071072f803040a220445048180e6c118a032105aa8139409c6006502dd8033c05ee068f04268130c14ca0773038980af41d5d00c181b780b4c11ca07bb059a80cec1016034b03fb81ffc0f5a07a903d581ebc11b21071006882e540d1a070f07a7830cc0a1e006300a281dd4072a08c5048b80374209100b981b781acc009a0d5c803ec1b5c0db2004d822282d52004b07bb019d81fdc0ea60803016981ebc0f4207a903d581eb41016036f019580ca4064a0327001281b541b76069f0362819dc0c6209430384829cc18ca068b00268000c0f060b2902888111414b607750619800ac1f4a009307ea400ae1f560149025640096064e0325019480cac067a033b03fb81d4c0ff207ff040180b4c0f5e07a103d481eac0f5a080b01b7800ac00fa00250563818740d420643033d81a4c186605110222805140eea095f02728138c1582084d00e7801fc05020367041b802e416fa0a8d0590827340d3a0f9f00b482ad40d2d00b9833d81dd4018e00590056801ec0d32075f03ad83894016f08ed0055c06440d2d0025840181ffc0ff2075303fb80dbc101602d3019d80cf40056007d019480cac0f5e07a103d481eac0f5a0025028680a74015600b7031982e540d1a0657061983bc40eea095f0560801fc017202c5025981264092a1055003b402e606520657019581ea40f42063303d581eb40f5e0b9506198257c0d1a0775056080374039e050d019380c940f7e07b703dd80b4c10160f630113802e4087a04470381829fc03860c7900d4806440de20bd50372402e6065206570195818cc12be0ac1004983b3c1622078307e88039c01e20729037282d8c08a6022307cc402de0a1a0327019280ca4088a04e5027182a3413b204d1059081e3409160aa3025a83e7c09120ee1058b8102a0157080b028680a74064e0325019480cac0f76033b016981ebc0f4207a903d581eb406de06b3030f819f40c8a0d8b065b811140eea0003061983ea409ca04e3054683f4413b204d105908039c09160f9f06ab400960f060327019280ca40656033d03df81edc0f76033b03fb81d4c0ffe0803016981ebc0f42072303d481eac0f5a080b01b7802ac004a00b7032b8196c02be051102228296c056600c7002c80a7409ca04e3011d8213409b60fd305b18074c054a0ce3014c806d4035a04370327810741c4a0f67018e402de0f060327019280ca4065607bb03a98200c028a0775005b802e4088a0a5b05be8139409c6023b04268136c018202b300a281ebc0f4207a903d5834e408e60e2505b7831c40966019103ce823b405160281014383e6a01830ac107e98025a0173077500a280ca4065607bf03dd8200c0f5e07a103d481eac0f5a063305ca81c4418660fa904af82c44039e007f0671802b40e0606f1021e83f4401ce06e5071280ff4081e04b501e280f9c086d00b783ba80514064e0325019480cac0f5e07a103d481eac0f5a051101c6818cc172a0711061983ea412be0b1100e7801fc19c60703021e83f4401ce06e5005681bc407fa03c501e580ffc088608368056c1dd41f99002583c180c9c064a0329019581a340c82069102888111414b6014501598139409c6023b04268136c106e00ad018e805e4014a002500408030c011e00a1004d402b60d2202b303c180bdc08420423020e82d8c03a60ce3021b806d4038e0191034180f6c1c4a03cd05a481a1201570327019480cac067a07bb016981ebc0f4207a903d581eb41016036f03598187c0cfa0645035b8362c196e05110222805140eea0059070c8000c186604e50271802ac1f51) (ReplayFast.packedGroup 2 0x26c802ac1ebc06de02d30008823940676080b01a58200c0ffe07ad03d481eac0fee032701928012406560e5f03a980014065208d900ab826b420e2050f027981e84119e07f9000d800fc113e078d025b8130409e20bab019e81b440d020cab0325804fc1d8e0aa303ba8009419aa0055036d801f6139a0ee105278122200ab0025034080aec037a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3970712802e615420f228054c05ec02de0ea88052c1ab40c8a0ed506c5402860d0e0641030d805bc01060c33004cc257c00720e8a8041c29dc126e093104a9819a41536) (ReplayFast.packedGroup 0 0x3060f5e0b7d005683ad408e6))))
def a17 : List (Nat × Nat) := [(2,0x3801aa0c1054826410e028), (13,0x3f41e20ec07403901c00d406403041780b605a02b81540a9053828413208703e01e40c2035), (18,0x8003c41d80e805801840a2011), (19,0x3f41f40f107603a81d00e607003201820bc05902c015c0aa04f027012409004501f00e0050), (21,0x4001e20ec07403041600a104c8144092011), (31,0x10007c03c41d80e806a03201840c105802b81440a104c824811408403c018406a024), (32,0x14105a02540e803c01c00d4048019), (35,0xfe07b03801b00ce06302b813c09603f815809e02e), (38,0x1f20e806a83041700b404c81f00f0034), (41,0x2800fe07001f40c004101c00dc060020), (42,0x3801820a9050826410e07c030812006a028), (62,0x3fc1f40f207883b01d60e406e83081820bc05902a814409e04e024811406a), (65,0x15fc1840ae051027813802e), (76,0x55406a022810807402e01600aa04901a809002200a), (80,0xd406102b814409e04e024812008a04201d00c205c02480d405c024), (82,0x35016c0a204e024812008a042014009203601a80bc048020), (84,0xd405c026412808804381840b2049), (85,0x1980b403e81840ba034), (86,0x9702b80fe04f01b80bc04c011), (91,0xbe03e41ea0d506602d010007d0360184078034), (92,0x10007f03f41f40ec070033017e0b605702780f8061), (96,0x50025c10007f03f41f40f907903c41d80e807203801820bc05c02d81600ae053828413c09c04382000f806101b80d406002f0130080022004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2503c180c9c064a0329019580cf4067607af03d081ea40f5607ad001f83c1c058201c300e78074403a600630050806e4014a077500f68029c1d0204b30256826ec07f60abf0009811ca00c707a10655804fc00720f528017c00940f5a07a1019280c9c21520329019581ebc0da20687035683694070200a903ba8000c0e620fa900e7801fc14fe0063007e8070c215a019100cc8048c005e0729059983474088208ab037b83ffc0dd50123804981e0c16c60973010a8234c01e204e304558110402370e990375403f60d0e0775016380b14072e04b30256806941bc203fb048e801da00c70025019581eb40f4203250193842a40da200a903d7836940652068703ba83ea4039e0a7f00498037404a20381000181ab40f0607a903d5800fc042a00a701608092c15720d4505b18018c038610d306ca808d404660729063c80664044e0d1d07cb810ba00cb07ad03d080c94064e10a9019480cac05a607af03d481eac06de050d0287814440592006300c5808841e0e006500a28229401420263005281dd41d020ee906e28030e014e0b0e8032c1e841956013f036d81b5c0072022f005382fc41fed006383d781eb40da2062b037d81a1c0d5a0da501c081bfc01520145010a8029c0006022f00e480faa0037000501b780b4c002208e5019d8202c069607f703a981ffc100607af03d481eac0f5a08cf03d08012420e20e5f000d8018c0daa0dbb034f81be418ca070b001c803ac0a1e039b04628079c00ca0b6300168030600060f408032c1c2c0432022503848353409e604e7022081c3410aa08728031c006c000a036f01698004411ca07bb040580d2c0ea607ff03d681ea40f5607af046c8241c0f42004908388397c00ca0ac7030e81a6c0d2a0e910351819ec1866014500318143c0eea095f058880e5401d607310741825cc15920ec905c7801f6080206988032c006c000a036f01698004411ca07bb019d8202c069607f703ff8200c0f5e07a103d481eac0f5a004908388397c018200c302888240c073608c500678044400fa0e95074982c340cb2065103b9803f402de10c3006a80194063e02f903eb81f541e51007d81b78202c05a6001101a581ffc20e2001b00618240c00ce007c8088c3da4051100fd832c814441e2602bd0259803240cb500d5805181d4c100600db07578075c044a0eb8803ec0dbc101602d3000880d2c0ffe1071000d8030c120600c10002823940f6e075303d681ea40f5607af046c8241c0f420049072f805140ef2007d068281bf40d1e0157001c803ac0006073101778100412e60ac90379401f606de080b016980044069607ff08388006c0186090303bc80304028a051101cd8001411ca07bb019d81fdc100607af03d481eac0f5a08cf03d08397c03ce044d0220803f42186007d006a83c4c0b2a04b3018f83d6c133900fd828880e6c019e08c5035681bdc014600fd078980af4096600c9037f403f601b601d700e180714175601ab0073c2cb40dfd00d581b78202c05a6001101a581ffc20e2001b00618240c0ef200c100a28144411ca033b03fb81d4c100607af03d081eb41d9e007d078980af409660dc50064c2734096e0d4c803ec0dbc05a6001b0008823940f7610c300618397c20e207ad040580d2c100607ff03fb800140a22039b00f3811340182014503d781e840f5207ab003e4030e0036000501b780b4c002208e503dd8202c069607ff03d781e840f5207ab03d6841c41cbe00c3003183d3c161a065903288143c1eae10c301ca801941eb6031e8031c1eec05a607a103d481eac1016036f05738019c00c606fd004e8031e1e7e031e8061c03040036000501b780b4c002208e503dd8202c0696075303ff81ebc0f5207ab03d68233c11b209070024841c41cbe00c3074a83a4c1e9e0b0d032c819441bc6050f086180864072a08c505b181dcc179100c3819e81edc0f76075303ff80b4c0f5e07a103d481eac0f5a080b01b7805140186039503bc8031c0c660b95034681bec186610c307748257c162202ef0200803ac0e6206f104b982b22018f07ff040580e54073600cf03bc82314028a07a106338378c025a00db00eb8070c018a0d05037e803ac000607310692403160ffe0bab07ab4030e0a1a050f028981c4c0e1e068f035a8055c1a7602ef020081bca0183001b000280dbc05a60011047281eec1016034b03ff81eb40f5207ab03d7823640f42004908388397c0db206d10340832ac0a1e10c301ca823140176077300628030415ce002b036b4030610161071000880dbc05a6034b0401801240db2050f03d681eac0f5207af000d80314004a07f703ff8030c018100c585868192a018706d9028780e6c072a0f13015e812cc0db604f904e6812dc166100c181b780b4c00360011047281eec0092000503688430c0f420ea5036c81ebc0f5207ab072f801f61dfa0f21017c400ae0ea607ff06f1808640785001b800280dbc101602d3000880d2c0ea6080303d681ea40f5607af046c81e8400921071072f80cac0652001b036a836ec0d3e0a73037c81a2c0e16003900758000c0e6207750287825cc00560020800dc0c9c064a032901958001406de02d3000882394067a033b040580d2c0fee075303ff8200c0f5e07a903d581eb4119e08d903d08012420e20e5f00ab8143c135a04f105d58006c158e061d034d81a540c86067b0349830cc02de029d03ba8257c1f520ce100e7801fc038601cb0102806f4096604ad035280fec1de20055807e8102a0037004901958397c06de080b01698004406960753000280ca40f5a07a903d581ebc11b2015703ff841c40a1e080303fb80c9c11ca033b0192826b409e20bab027981e842152033d03fc8233c0036003f0260812dc113e0055014e80284014a0aa30054801f416fa00c1015d806f4142e04b300e580fec039e01d100ef8030c0eea00ad013b403060a1e04f30260813c4175601c300e78074403ae01df00608030e0ca2015f001c835ca0183077505608030200fb078d003e403060eea050f0279812dc0181) (ReplayFast.packedGroup 2 0xaa5001a80e5c12c601a5055f8004c08e60b690007800841fca075d01fe801ec1bc204b48007c1e5c001e028b00ef8083c0eea001d04bd81d340eaa006d04b480824125201070497805541a02078705244018e0442018b016981e840f5207ab031281a0404e2013f003181dd41866009300ac80fa41fc6099f00b983a6a007f022100c58202c00ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xde10239813f4002604e5003b8110403a2007f045483e141f51000f83d0800940f5a07ab03d481ebc03160221005081dd41d9e078300e18073c03a201d300eb83ea41ea6) (ReplayFast.packedGroup 0 0x1d816280acc072e04b305b482df4034a))))
def a18 : List (Nat × Nat) := [(7,0x8003c41d80e807003501820bc05c02d01600ae04f027012008704001f40c205802a812406e0350130090040011), (13,0x3801820a904c821c0f8028), (14,0x2000f907883b01d00e006103041780b805802b81440a104f027013209004382040fa07803081700aa050024810006002f0130080022004), (21,0x7883041700b405282800f206102a810407c03c01a80c0040014), (23,0x10007883b01d00e407003501900c606082f01700b605a02c015c0a104c825811808804381f40c205401a8098048011), (31,0x3e01e20ec07403901c00d4064030416c0b405702a414e0a104c821c0fa06102a80d4048011), (42,0x9703fc1e20ec07403801a20ce06403041680b005702400e005001f00d004c011), (49,0xd406402e01680ae054829c13c09c04c824010e07d03081540a004801a8090040011), (50,0x4041e20e006a03201820b605a02b81520a7050826410e07d03080d4048011), (62,0x1e20d105a024409c034), (96,0x9a82100920440120050022005), (97,0x17807c02000fe07903a016006e035), (98,0x4001fa0f806a02d01520a503e01e40c205d), (99,0xd405c02d014009c04c825812408a04402100aa018), (100,0x3fc1fa0f907883bc1cc0e406102f014407c), (106,0x7e83e41c00c105a029410007c03081600aa05002080f807803701a80c0040014), (115,0x8003f41f20e606e03501840bc05101f80f8054), (136,0x8003c41d80e807003201600a004401840a2049), (141,0x1ac0d406701840be054)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c300e78098c048a0d37005881aa41c4e0bf501cb4015606de080b078d841c409060481023f8121c064e03250002801240da20663062e818ac0d8206fd037d80514135a07f506d2821240a1e08150633813c4069e0c3305d5825741eea02cd015b80e5c1dba06fe8003c0dbc10160f1b08388120c0902047f024380c9c064a032901958001400920e5f0031801541e0e000703e081e8c0f8e062307ae8189c0c6a063900a2821240a1e081508068269c18e60c9903a980adc030a091f07ba83adc08c20f6c8003c120c1e0e0329019280c9c08fe048100318121c1016036f003080514000e065f03d381b2c1092050f040a8004413310007819480c94064e047f02408018c00c20145024183c1c090e032b01b7801b40f4a061507af819940cce0849040a84034193202b707df8331c087a0a1100598001c1e22087d06708344c12c1006d819280c9c08fe048100308120c1e0e032900318121c065607b101bb80bd4163e0e288031c18f40c26064901bb8196200ab036f040583c6c000a0049083880154068a0063031c8019e10920065840a831ca00c7034502418120408fe0487019380c940652032b040580184028a006303fd82014102a038b06318341c0c6e070f03658199c147a000100bb833ec1c3a0b43072b830cc023206f301f48126c15de03548031c0c94064e047f024080184028a048302438202c06de0063032f81e9c0d9606c904248143c1332017700084018e064a0327023f8120400c2014502418121c0652032b01b78018c0f4a07cf03e9819940cce017704248143c1332100d064c80adc1f7e0cc7021e800fc1532023107bb810d4077201b504d54018e09060481023f80c9c064a080b01b781ec406ee02f5038782c7c0dce0e53019381204064a047f01bb8341c06560487003080ca40906070f00bb8051400020d13067d830cc0c6e07b1017a83dd415320195003181ad41b26022f069b808cc0e26021d0382837fc087a0779021280e941959006380bb8341c0002063700a280cb406720ca1034780fa4001201cf008c83c14038a010f056782b1401fe07050379810f414010061833081aec06ee06d8802ac0dbc10160f1b08388120c0902047f024380ca40656000500248397c069e080303ff81d4c0fea0cdd06318326c028a050f00bb801540c46100d064c80adc1f7e0cc7021e8000c18c21027018181dd419ca01cf01288070c038a0a990230806d4046204ef07f8810d4048a041d005980c72000702b700bb80514014e022f054c8098c04a2025b00e18367c08c20d2d07f88000c1582076307ed4016e0a1e032901958202c06de102701bc81dd41c320ce505f7803740efe0f36802ac33741936017706318143c13320145019480cac002207cf03e88197c201a0c99015b83efc198e043d0508802cc007e02470022c08bc04620d8e801fc337414220007030a81f4c0f9a014501318094404b601c307b280434005b0461000ec03c4084d001186318143c19360327019280cac0f620997045c820d410360819064c80adc1f7e0cc7021e8006c060600110624810cc196a01b50118838641bda01c4800dc326c193202b707df8331c18c200a701178091c09ba026306cb810e200230c9b015b83efc198e0819040d80de406060bef0624810cc016201b501188003e13a601c48002c01241016036f072f81eb40f5607a903d081ebc05a6001101a5823940ea60005000d8003c0daa0dbb034f81be418ca0039007583d4c01820a7300164003e0036000501b780b4c002208e503dd8202c069607f703a981ffc100607af03d481eac0f5a08cf046c8241c0f42004908388397c001e0e55000e82b1c0c3a069b034a83a4418660ea500c58051412be0b11007583a0c0e620e8b04b58084c114a06a10017c14441505001d81b78202c05a6001101a581ffc20e2001b072f8012411ca090703d681ea40f5607af046c8233c1006075303fb80014001e0e55019e81eec0e460783000e83a541d260b0d03258191c0c7e0611032883fa402de018b01108430c16520b63038c8074c04aa009500708056402a201530486803ac1b5200e9001780e54022200bb03b982a9411f608b700308016c063e078906f9830a4070a07d703aa8020407fa0987003d8193c03f20aa88017c1ea40f5e07ad03d582c3411ca0e930286814440cb600c307a7400760036078301b78202c05a6001101a581ffc20e20e5f002482394120e07ad03d481eac0f5e08d904678200c0ea607f700028003c1caa033d03db81eec0f42001d07528062c044210c3001780e5407360025054181de4019e01c307578073c03a201d300ef81aa40cfa0f4300a882434063e0da901c28379407fa0abf001dc004c0d55002f81b780b4c0f7610c301108062c0f060e5503d081ea40f56050d0288800bc028a003b04528019c18f6009d079f400ee0442078303d081ea40f5607ad00e98077c1ea6008b00a881acc016200eb004e8362a005f0cab036b81b6c16c600a7011782fc2003b078301b783954067a07b703dd80b4c101606d1034381ab4028a0775000e80e5407360a83005d8028c01b601d7006f80374024a002f06f281654215a031b001ac05ec0385002f834381dd4028a033d03dd80b4c0f4207a903d58202c06de0ac1055f8247416d205bb07cd80c7c07fa05a3025a80be4092a0f54800ec1afc0f5e093d049c8252c0d5a067303c1839540a1a0511037f81bec138a022f063380854014e0045012580c7c04ae0255004d82d8c0102003b01798106a001f033d03d081ea40f56080b01b780cac06520325000782b1c0c3a069b034a8190c0cf60c3300a281dd412be0ac10740801fc0a2602c7016280acc072e04ad05b481a94034a00548007c1eb40f4203250193842a4065202d301b781e0c001e064b03288191402be00a900c580884007200eb046382d8a001f07ad03d080c94064e10a9019480cac067a07bf03dd80b4c0f5e07a903d58202c06de00650012800bc03160221001f8018c015200a1005281dd41d9e000f016080b1c0039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50f040a8086409e604f101a782574099a084d042982eac01020063009e832f419760c8705c581b3c0f960ae106b48126c10120f3903698364c0d02008b81818383a010306250330833741ca20c3304ae8202c059a02b701cb801b61dba06da8031c2eac102a1071028780124000a0cdd03fa8120c0dae0661024380c9c064a032901958202c06de) (ReplayFast.packedGroup 1 0x31c3c1c06de080b078d8120408fe0487019380c9406560005072f8198419ba0625072881b640dae09ad03fa830cc1092))))
def a19 : List (Nat × Nat) := [(1,0x2000fd07c03b01c00d506402f016809004582100fe079034018409203701a8090040011), (2,0x1c00c1054826410e028), (3,0x7483801aa0c1054828413208803e018406a028), (7,0x7c038010007903b01a00c205e02c0140070020), (8,0x3ec1f00f107303801aa0c105e02e01600a2050826412408a04302100f806803081600a0035), (13,0xfe07c03c81cc0e006c034818c0b604302100d006102c014006a020), (14,0xdc06c03541a409402a012408a005), (22,0x1fa0d806a834812805d02a012408a005), (23,0x1f20f106082f01700b004c8184042011), (26,0x160070036410006102e0140092020), (29,0x19c0b601b00bc02200f), (31,0xbc83f41c00d806a8320170099049824011008604202000d006102c0150040011), (34,0x3081700b2053025811408604201fc0f2077), (42,0x1d20e006a03041520a104c822811007c0308150050011), (45,0x3f41e20c105e02dc15e0a9050826411608604202000fe079028012406a011), (48,0x7883981c80d5064030414409e04e02280f8048), (49,0x7c03c41d20e006a03201840c1054828413208a04401f00c205502400d4050011), (50,0x1fa0ec06082c014808b), (51,0x1fa0f106082c014808b), (54,0x7303201840c105f82a414e0a204f027012408a04301f8090007), (69,0xf807b03981ae0c805f02e016e0b205582a414e09e04e026411408604001fc0e806802c012005e011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x601084c8127a014f032b066e805bc028a01c301318075c03a602190310819b418c6050f04248347c1eea0185060f8029c17de077f03bc802c401b6008f075a8093c0efa05ed03cf83022014f0c63040a80c9c064a0bfd02708137c0166036307be83184014e024e8059c2ccc19fe00b305de403c617560189078a403b619ba0c5d00b781fdc0ea60c63040a8143c1092032904d1805140656080b01b78326c021600c5010c8070c03ae00ed03e781f440c2a065f07af802ec1dce04b305b4820ec194600f1064c8387c1c02048b03bf81de4196a0aa50777403c6065601c301558098c03ae0c9b019280dbc14a201ad007c81dfc0ef200b1007882c0c01b500f9841d820540a1e080b01b782fbc034a0353065a8386c06720e328078c1dfc0ef200b104d28036c188e0c608076c075c18ba0c9b010c8318c102a050f042480ca413460327019280cac1016036f03d8820d4099a0bd905fe8326417de077f03bc802c41de600bf006d4037e18c60815028782124065209a3066e805140656080b01b78037c088a0b65025f8408408c20bfb00858070c03ae00ed032f828440bb200e88076c318c10920b65022a820540a1e032904d180c9c064a032b040580dbc132e0a1903f38326417de077f03bc802c401b60ecd005fc02fc196900df8631820540a1e084901948268c19ba014501958202c06de0c9b0085805dc002207cd03e7818540cbe0f5f0074807b401be00bb02eb81184063a041f0277403a618c60815028782124101604b305b48425a01bf0f5f030a83374193601770631820540a1e084901948268c028a032b006f808741fe20b5902308322c1eea01c3067a8258201bf0f5f032f818540fa207cf066e8326c02ee0c63040a8143c1092099901948268c028a032b040580dbc007e043d066383efc1932100d02748272c1dde077b069b8094404b6006385608367c12c1003f866e8326c02ee0a11001f8240200230cdd064d805dc06de080b063182124102a010b028782664065209a300a280c9c064a032b04cb83c7411260c99000883b9c09660b6905288328c218e049e8003c0ca4065600050024841c41016036f072f8121c08fe048102418001c186a0e17016c80b540612030f018a80d1c06920c5100a28318c02ee084902878205418e60063062e8086401360bab00708115c01be061507af802ec059a02b705f78326407060cb503ba83b0c19c20960806fc318c102a050f01938037c059a02b705198326201c30e2f06454037e18c6081504248143c18ba0219004d82eac064e032501958070c04c60e4b0122834dc106a00b1063081334019f0edf05f74018e18c60849040a831cc0a1e017700a280ca4065609990031819740fa207d3030a8197c1ebe09db064c80adc019e00bb010c80376029e0e408067c318c005a021d05ac84012005b017700a2839041c96026306898070c005a09608031c318c102a050f04248266418e60327019280ca4065609970008832640fe60867043d80adc10120cb5016d81dd416b200210264809441c85000788388120c09020487019380ca40656000500248202c1cbe0007003181f8c0f8207a303e283d740c5a06270309818d40c720e5d00a2808641092050f040a82024013607530062811b4030a0d2d0000838ac059a02b7016582fbc1932038305f6832d41946077507a48020602320ce48031c001c06de080b078d841c409060481023f80c9c064a03290002801241cbe006304d1818f40c920647031f818440cb20651032b81fd41b4e0849028782054135a021901a783064013604f304ae81334010202cd015b82fbc1dba065a8040c0ca40cb20849040a8143c0c92063d024080c9408fe032704d6813cc10a60bab03088191c0c7e0da7060c8257409060657010c8192c02de0fe9024380cac10160eb7060382b841e720b2f05f7819040efe077300588091404c6025905118036c0c9e00bf07758196a00c7000708388120c09020487019380c940656000500248202c1cbe005507838018c0cbe07a7041a81aec0d9606c900a2821240a1e0815010c8026c099a0bab05ec82ff419320bef015b83b6a00c71071024180124000e005507838120408fe0487019380ca406560005040580dbc1cbe006300a2802040fbe07a5030a83d7c0cca0667010c821240a1e0815004d82eac08da00bb016680adc05960bef064c8387c07060bed01a7832d41946075303ba8061412c20001077f804641e8d00bb80a280cac19e60f7504b04026e09de0b9b02784020600c6014508388120c00920007002a83c1c06de080b078d8121c064e0325019480cac000a0e5f03d881fd4069e008104038201410220391040a80e2c0fce0d070387838a400020219004d80adc0596071305f681bcc0153000b0051c03e40143089105404026e19f60c33019580ca41e0e014506838024c00020d13071481c3c0c6e07b103fa83dd41d6e024d069b821c4031e06b5019680ce419420e1d0347803b4001203e904e7822ac07b60f05008c80c440de6082504138208c10ca0435065f402060906047f040580dbc0102070f07298120c1e0e0487019580ca41c52084b03d881f2c0e1e0219068380004028a0d13040580dbc1eea0eb70122834dc031e00b1035a80cb414de0e1d034781c4c01da0775046b80256115606f28040c1ec40fea0145024183c1c0902047f024380c9c064a032901958202c06de08490287826b409e604f1011281334109a085105d5820c40102006905cb818cc1866095d00498072c037a0711076e8402a012701cf00ec8367a00d307b1039080c9c064a0329019580b34056e0397072d820240f960e2d07178000418760a6f06ff8359c06820069030d8020c189d008183d8805141e0e0f75004082e5c0c660c4e8040c0cac1e0e014500e18098c03be01d907ba81ec40fea032701928202c06de0245069b802cc01620d6701cb80cb406c6037106d581f9c1012081d03d982e4c063a00e505ce8113c022e015500ae810bc07620d0c8031c41c40906004900038018c00a9) (ReplayFast.packedGroup 2 0xf980f78328a0167050f04248202c09660b69007c8328a014f0833066e805bc18c60815028782124028a0327019280ca40656080b01b78042c043201c300e98029c19320d91070a821dc0efe00b102fd8009c011f05ed00474029e06de080b063182124102a010b04198337402de050f00a280c94065600a700f6812cc16d20a510651803e40efe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16f040a8143c028a0327019280ca40656080b01b782fbc034a00b3007e838d41b1100fd83bd8212401e2016f00a28070c041e050f01a980dcc096a0f1f067582f2c07fa) (ReplayFast.packedGroup 0 0x20f020905b4403fe18c60849062e803c419ba))))
def a20 : List (Nat × Nat) := [(3,0x1d20e006082a414209903e018406a028), (8,0x3e01e20e807003541900c1054829c1440a104c824811408604201f00c2035), (22,0xafc0fd07c03801b00d506903201840b8059029812c094048022810c08404001e40e806803081500920350100044014008), (31,0xfd07c03801b00d506402e0132093048022010c08404001d00d006102a00d4040011), (49,0x2bf05202200c8048022810c08403401600a0049018008002200a), (52,0x8003c41d80ea07303201840c105e02e01600a70520288142099049022810c08103c81a00c205c02c0154092011), (64,0x29209004582100a004901800bc040011), (71,0x9a03e41820b405981e40e804101e00e006a024), (73,0x2c20c804801a00b00500248080022007), (74,0xfc076037019a0c404601f009c04c), (77,0x4001fa0f807603901b80d405e02d00f8074), (80,0x32012006802c0140092046010004401c008), (81,0x6402400d0058028013c0920200088038010007), (83,0x7c83c41d00e607003201860c105a02a81520a70508264128092045022010c08403e01e40c205c02a80d4048011), (84,0x32012006802c014009e0490100044010007), (89,0x7e83c41d00e006082a414e09e04c821810808003f81c00c205c02c0140080011), (93,0xafc0e00640304142099045021810808003401840b805802a812402200a), (95,0x15c08604201fc08203f), (103,0x3f41e80f1076030416e0b0050827813809904902280f8040), (110,0xf806a83201840b8059029812c08a043021010007903a01a00ba05802a814006a008), (111,0x7883a01c80e006a83201820b4054829c1440a104c822811008604201f00c2035), (112,0x1980c8048021810806803081700b00550248080022008), (116,0xf107403901c00d506103041520a7051021810808003e01c00a0020), (118,0x7c03c41d00e006a03201820b4054829c14a0a2050826411408604201f00c2035), (120,0x3f41d80c304601840ba055), (124,0x19c08604201fc0e206f), (126,0xfd07883a01c00c306082fc1600af053827812408c045021810808003f81c40d006102a8124040011), (127,0x7883a01cc0e006a03201860c1054829c142099049023011408604202000fe07c0340184080011), (131,0x17008003c41d80e806782c010006e03601a00a0030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50f01948268c19ba014501958202c06de08b3045a818541ebe00eb0651800e41932011f03bd83b3c12c2000b05408073c0232087107a3806a41dce01ed00a7c2a34198d011f83fb8318c102a050f04248268c028a080b00648380419360cb5006281dd4022b0d7b077f403ae109209a3066e8051416d2077b06c483b3c1da208ab01fe82584175604b5071581244091a0ee700f68227c09c5003987af81854028a01ad00e28073c1502000b04b0800e401cb00eb0398825aa01bb0009016c8318c0a1e084901948268c19ba014501958202c01ba0f7b007881ccc11460ed100728073c03b201db03b281dec023e0a81008a82da40253012906514037606de0c63018a84084102a050f04248266400120309016c80ca41346032b0405822cc0c2a0f5f006e805360966014d04ef8326201bb0a35010c83374028a01ed0304803740175014d86318212413460cdd00a2812cc095a0b6906518102c035a0b5900e2812ec039e089505408052e00260cb48004c0c54061e0309016c8318c102a050f042480ca413460cdd01958202c06de0c5d08108029c1166000903e9818541ebe0c9908068272c03da000d063183174014e0a35040a8337416ca0ff100164029e119a042b04844002618ba0315018780c2405b20c63066e80ca40656080b01b7822cc0fa6061507af80024001b045b02158401a00130a35066e8318c18ba102100bb820540a1e084904d18051409de0b6507f8812ec005a0ee7025982da4112a0ca30723832d200030005000383b1418c6081508388143c10920329040580dbc10d609a3002483374028a032701958397c069608e5048381fe40ea607f700068188c0002010b064d804f418ba0ec70053832640192077b016783afc04020ecf070f82f84196a0d2d019f8339400120b1c8064c21240191013d864d8111420410001831181f1c0f860c63042480ca413460cdd00a280cac1016036f000083264027a0c5d00b7822d4024a01c300e78051c196a014981c1827e2028f07750672404f60c4607c703e18318c102a050f04248268c19ba014504058266401d2100d04ef81dec0662083f019f80cdc096a0cb50630833941de201cf0128803b408b6046106458102c038e0241063c80fca01db0c63040a8337409de0b6502648326c1dce0177069b400060c4607c706318143c1092032904d183374028a032501958202c01da0c5d00b7822d4024a01c300e78075c027a0bef005981dec1b120ecf0672834b4196a000101a982a041a9204b4809ec1de41d6a0ce50098c409c18c1012585d5806241ed900ed83118318c102a050f042480ca413460cdd00a280cac06de00e903bd8037c088a0b650600812fc20020461064582fec1eea0dbf06964037e0ef6081502878212419ba014504058326c1dce000306308409c065a0339002c8386419ca020b003f8009e160a02088006c0dbc1016000701a581fdc0ea609070472800141d8a0c63040a841c40a1e08490194821ac13460049066e805141cbe00df062e805bc01da0027032f80034014e0c99008780326096609cb00644048e113e0d4c8087c3d7c0c2a0cdd00a280ca40656077b010283b3c1d9609608053c318c102a050f042480ca41346032501958202c06de02bd00de80aec17de04b305b48069410760a5101a98328c133a0cb5070d8004c17560775019c838c40395000d80248397c20e20005000383b141016036f043582394069607f7006f8337418ba090700138197c116a0f5f030a81f440f9e016f03a981fe418c60815028782124065209a300a280cac014e0c9900878070c039e011701c781de41d9e0961000083bfc15020cb50006827e2022f0c99019480cac1016036f070f837fc13960cb503bd83bfc1d9e0f788087c318c102a050f04248268c028a080b05d58062409e20f170645813a40662033f04e5822ac1dde0cb503bd8328c1de200130767807cc00ee0961003f800041dfd00a780248397c20e20005000383b141016036f043582394069607f7006f8337418ba090700138197c116a0f5f030a803b402de0c63040a8143c065209a300a280cac014e01c300e78075c021a0779056083ad412c20c61000080cb41dfe0cb48086c0cac02de014500e18073c0a1e0849019280ca410160bef005981dec1b120ac104b0800041dfe0a81065a8002c06a60ca30057c0ff4096900a781a581fdc120e08e506318212410d60bab00c4813bc09e20c8b01ed8213c1c4a084506518227c035a0cf1019880cfc038a0c61065a807440159002783fb8037c01da0c5d03a981fe418c60815042480ca413460cdd00a280c9c1016036f079f81ec41e3a083300788029c015e00ff06c880e3c059e0026807fc143c109202bd015d82fbc01b704b305b48294406a60503024f402be065209a303fc81d4c0fee00df062e803b4064e0f3f03d883c7418c6084900788029c10660cdd00b7820540a1e0145019280cac1016036f00e18075c015e0c9906c8821dc071e07790013836240bea0ec1078583b34094e0e89070d4009e064a032706318326410ee0849040a8360c0a1e0329025682da41c02002702058386c06c2045705348141c08820f9c8057c0cac18c60849062e803c419ba016f00a28070c055601d700e88073c0c42066d040a8143c1a3e0329040580dbc01fe010d03bf81de415820eb5063080cb406720cb5002c8386400f600db055f838cc0eae00af00048328c16be0b6906638078c03d205ff00d58309c046e02988086c03fc18c60849062e803c419ba016f040a8143c028a0327019280ca40656080b01b782fbc016601a505fe807fc044a0d89071a82a4c020f0849062e803c402de014500e18073c0ef60ac101558077c1036062103368143c1a3e080b019680d4c145e03730630812d40e820f1f06bf81ccc19d600e5064880ff402aa0c2106518302c04720af0807fc0cac18c60849062e803c419ba016f00a28070c03ae01d10107820540a1e080b01b7803fc0ef20eb5063080cb406720cb5002c8386400f60e3303af8041c1945) (ReplayFast.packedGroup 2 0xdd008c8197c01e201c300e780aac1502015505b48054419460c9900098426a02ab065f04d183374028a077b06c4831d418ee04a701fe8348402a7001307a54054618c6081502878212419ba01450259812b416d20a5102058328c1a42001300d6832d4203e0e0101ad80dcc18c20ae1048c8047e117204f0808cc1fdc0ea60801018a80b6418c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9af042380cc413710009800080b6420e20005000383b1418c6050f042480ca41016036f04358268c00920cdd00a280c9c064a032b072f80d34100207f903fb800241d3e) (ReplayFast.packedGroup 0 0x11984cc813bc084e00dd040481cdc05b6002101d08225a01bb))))
def a21 : List (Nat × Nat) := [(0,0x1c00c1054828413208803e018406a028), (4,0x7003041520a6050826411408003e018406a028), (6,0xfd07203741b00d5069032018409404302100a8049), (19,0xb804b815c08003881b80d005001f00c005e026), (28,0x1c0093048022810c08404001fc0c205802a813c0920350120080022008), (83,0x1fa0d806a830c128054), (87,0x8003c41dc0ec074033c19a0b0), (100,0x2000ff07e83e41e20e807203081780b005482880f8070), (109,0x4001e20ec07503a01cc0bf058029c0fe070), (110,0x1fa0fb07a83541840ab054829c14408a), (111,0x7e83e01e20e807003541900c105c02d01520a7048022c10c08404001fc0e206101a8090040011), (114,0x161042015409202400a0044010005), (117,0x2bf04001fa0f107403801b00cf06403101840b8058028812008c045021810808003081600aa0350120080014008), (118,0x2f010007603701aa0c8060821810808003e01c40c2037), (127,0x7e83c41d40e807303041600a704c82040fe061), (131,0x1fc0fd07883a01c00d4061830417e0af054829c13c09c049024011808a043021010007f03a01c40dc06102480f8040011), (134,0xafc0fd07883a01c00c1054829c142099045021810808003f81840b8055024810002200a), (135,0x3f41f20f106403041700a104c824c11408604202040e206102a80d4048011), (138,0xafc0e0048022810c08404001840b8058028012406002f0100044014008), (139,0x15f822010007883b01820bc054829c142099045021810807e02a814009204001a809002200a), (140,0x2000fd07603701b00d506903201840bc05802a414e0a4051027012809004502100f806802c01500a00490180080022008), (143,0x4001fa0ec06e02f013c09c04902280f807b), (145,0x3fc1fa0f907883a81cc0e406102f014407c), (146,0x1fa0ec065031011808604201840ba055), (148,0x19c086042012c08e00f), (152,0x30415208b043021006c02e), (158,0xfd07403541820b804c8218108078), (163,0x110048022c10805002480bc040011), (164,0x7f83c41820b005782a811c02e), (165,0x15c086042013c02200f), (166,0x8003f41f60f107603a01c80e006a83201840bc058028812008604202000f80700308160040008), (167,0x1fe0f907883a01b00b804302100f0056), (169,0x1dc0b0055029811c086042013c02200f), (170,0x3f41e20e006a03201860b0055029814409e048022810c08404001c40c205802a808001e008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc9907fd8380411520ce7065a40086062a0c63040a8143c10920327019280cac1016036f015b80af4037a0a5106288139417de01cb027f806940556049f01bc828bc18c20457011d813c4117202968008c202c18c60849028782da4194604b301b780c54001a0c5d016c82054065209a3066e80514065608b303e9818541ebe0011064c803241c0209cb078b83534139a0c9b065a831141756084d016681dd41dfe0bef00e78140411520cde8008c22cc1ebe0615016c8318c109209a300a280adc037a0c5102728138c109a0839044a82674196a0bab03ba822241dfd000d8631820540a1e084904cc84084059a02b7016582fbc1932000b827c812ca00130001018a80c2405b20005000383b1418c6081508388143c10920329040580dbc10d609a3002483374028a0327019280cac1cbe0009000683a7c0016065f0417801dc0ef60d8907688004418ea0c77025380ff400420c99070f8360c10ee0ec107fd80dd408ae05f700d4801ee08fa05048008c318c102a050f0600800420043065f04d1806b411ae01c5065a8073c03ae0ecd001081cdc1e3d0077883880124000a000707628202c06de086b000080024001a0e9f0005820d41056082f032f80d0c062a02d90631820540a1e084901948268c19ba0145019380c9406560e5f025682da408160013064c8265c17b20e010112838841c360bc502664004e1d8a00050405841c41092050f05b48328c0966032901b7821ac13460049066e80514065601ad00e28073c03ae0a810009832d411e60353063082fbc0ef20eb48005c0034068603150184832a405b20c63040a8143c1092032904d1833740656080b01b7822cc0c2a0f5f0005820a401d20d89003b832641c3e007f005d801ec1946011581fe82af200ff0cdd0773807b4097a04e2803dc20a419ba0145063182eac191a0b2d02638326c1dce00b1047783d1a00ef0d8903bd83d7c0c2a0145068f8202c00720ca301fe812d403fa049b065a8386c1c320eff019c8073c00fe01c3059c82b7400ee007b00c6830540eb20ece8074c1f4c062a02d9066e805140652032b040580dbc16d20ca30622800e419320e1f070081de4196a0e1b066082f1418a10039808c81d840071000b87af818540fba0c63040a8143c109209a3066e80514101600e903bd83624022a0ca3008c8326402a20bab00e18073c15020ac100058258202a309a303bd828d418c608150405813c41e2e04e9019880cfc1dde0cb507788064c1dfd01158631821241346014501fe83894096a082d024d82674196a0bab008a40466028a003900d681d9c113201c48074c318c109209a30259812b416d2083b06518102c133a0e4901eb8202406a208dc8006c0d0c062a030f016c8318c102a050f042480ca413460cdd00a280c9c0656036f062e84084014e0177045981f4c001a04c504df82edc16b203a302308322c038601cf00ed8282c1655000d863183174014e081502878212413460cdd0405803a40ef601ed00068029c0231) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49b063083d2c0bd200028010c337402ee080b04248205418e6034303fb81d4c0c4607c503e18143c13460145046b804dc196a102707a58331c0926089506308126c188a0b4700014004618c6084900a68266200130001018a80014000e0ec506318205420e2050f04248202c06de086b002480024001a0c5d074f80044069a010b062881394107a02bf070d83afc09660e010247803fc1931001181b78202c062a000d062e80b64065209a3063183374064e0325019581d4c0022077b016580b3c05760205062882fbc19320d0f008783bda002307f7040080dbc10160315000683174061202d906318143c1092032904d183374028a032b0259812b416d20ca30205800440cbe082f0419803c40042) (ReplayFast.packedGroup 2 0x1de01da0ff101228008618c200b105374000e19ba036f018a8408403da032904d181dec10160849040a831cc06860309016c8143c028a032b00108328c00060cb5002c8339404160bcb06458016e07fa0c848001c337403da080b04248205418e6075303e281f0c0a1e0145019480cac00b6))))
def a22 : List (Nat × Nat) := [(1,0xfd07883a01c00d506403041680a9051028413208b044821810808003f81c40c2035), (4,0x1c00c1054828413208a03e018406a028), (5,0x10007f83ec1e20ec07402fc160070), (6,0xf107403601aa0c105c02c013208604202040f8061), (8,0x10007883a01c80e006a83201840bc058028812008604202000f80700308160040008), (9,0xfd07403801820a9053829014209904001fc0e006102c00d4050008), (16,0x7f83c41820bc05c02c010c08403c80e406c035), (28,0xe0049824011408604202000fe06102c015409e04901a8080022008), (45,0x3c41d80d5067833411604c), (59,0xbc04001fe0fd07c03c41d80dc06a83201820bc05c02c010c08404001f00f207103401840b0035), (61,0x8003fc1f40ee07003681ac0ce05f02780fc05e), (116,0x2000f107603a01cc0e006403081820bc054829c142099049822811208604202000e006102c015406a011), (138,0x8003fc1fa0f1074033c19a0b0)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2162 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2162 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2162 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2162 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 56, outRef (256+i.val) < 2162 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 312) : outRef (i) < 2162 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 312 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 312 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 312 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 312 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 312 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 312 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 312 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 312 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 312 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 312 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 312 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 312 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 312 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 312 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 312 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 312 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 312 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 312 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 312 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 312 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 312 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 312 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 312 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 312 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 312 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 312 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 312 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 312 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 312 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 312 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 312 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 312 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 312 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 50, newAt (2112+i.val) < 312 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2162) : newAt (i) < 312 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
  · by_cases hp17_25 : i < 1600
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
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases hp25_29 : i < 1856
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7369
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7369 < 312 := by omega
    have rr := routeEq (i-7369) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7369+(i-7369) by omega]
    change Replay.Sat f (wantedMask (i-7369))
    rw [ne]
    exact good _
