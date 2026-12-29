import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1888e38716b141c32d50711b9c5ac84c03d8b4e0f587a96905293371894c7890531f6e745d07de43121dc3c41df0eda17d0ba1d7dcd9fe8fca7fd076038cfce7e006e886c43c22420588e86f437923a8dd09c24ed09093a09c84dc0da06c435e3841bb82b414e19d else 0xdd12841ad6a2b50da86151ea9254a3f11522ff14dfbfd93aad28693bc39e0a9d368cbe59df2bed4962f297c9bdede7ee85072822414ad81bb2dd84392d7f79dbc2dd9ee80f1c78f57f9e70ffedd76e93745ba1b9f25192e0956b5d27b322ca06b5b5ad6e798c4bf3) else (if page < 3 then 0x424a11b80dbfddf14fae1ac7c440520050113e587e4e8273bbb08a39d9cebd1f38f79d34e971dd8ee1d5a3d27498ec92fe4ab12edfdefcb7c3ba422591308ca458928493e49b24cdf8ef8219e3570fe87f03f712688fc3d421e10c085842020f0e5df46f7f7a1bc4 else 0x73eba227ff663a02b9f2806e8da01705781dc09e006fdb7d9be5de56ea5b42db96d2b6a27195999c456ce6b8d3fad935326b735a615b0a98b4c5662ab1618ae9d89a4d12e68e9a69fe26a25d09a4973cfca5c92e3dd7227d2d69754b3c7e27ce97a4b9cf823ebbfe)) else (if page < 6 then (if page < 5 then 0x84a427a12d09f852709f84dc24dfcd28200d5b4e12f08f817bf8df3bec1f7efbc7db5bb1f37593b28708b835c16e0570077efbeddf36f5f797bbddd53d51ec0f5e7ac3d71eb3585ac15992b076777985151e42f29b3d3cb28a7566a28d995cfee79a07b9fa80140c else 0x640b201681858d07e15f0ada0a55864632e79774e4e6030e08e1471238d1e08e8ca6658531195e4c26513287942428220d10596043fe12709195dcae611d02c812bfc205728b7f72ed1778eff90b269148ca45842c2060ff1fd8fbc1e60ee1370828514216121087) else (if page < 7 then 0xd7debea35b1af8dac6c622b117c2fc5170bd144c2eeb675b10d986dc423019107c05442f011ac87f0c03201fa4cd243f0b309981cc16a19da4ee076c3b4ddaf968cb3bcdb2d596679c3909ca0e4774d3a672a2dc86f3b7974c8cde67e33ad9cd87c642320d904c7e else (if page < 8 then 0xa955462a4351da8d671b6479cbce3ec93393b26a5266da96db1ba5c66cf681b17d8cd20e93f9a3a4de67b61db4fd8651af32998dcc950d287d43aa2be5bb2db399d93ce5725b392c936bb7613ae7c95ec575d3b0599ccc9b225910d7ecb5257b2adc7a6b431e7248 else 0xb625b1ed8d6e4dbd6de2ce7681d44ea2f685a8dd445a0b51db45dbaee3acb3655b2b69e6cd5670d3e6db74f7b8cd2ed88ac3561fb0ed872c83647b22d926c8db29addd706b7fa51ae2695f641a52ae2e9636e5b7eac6d5bb451a27d166897455a29d1300034579c2)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4a2a5112869424a0a50127c93d49da4e527093749a24bd254928492a1c10de86e434a19cfe47f13611b00d7e6be35698b8c2e4ff27e93e09df7afbdadedb6c1b61db1ed8b6c9b65bd25e82f3d79dbce6aa76bda9dbafdd72ebdaa0dabddbf6b36e7b79ea7351f6c9 else 0x1feca987f71c41fce34dc743f31f963395e6409c6518007d6c75638b1c18dec6a634b1a18ccc65631b1498a2c4e625b129890c4261fb0f586ec1b60d3065830c1660a304d7f4bf85fbafb17d4be05efaf797babdc5edaf657b0bd55e8af4179cbc65e2af11786946) else (if page < 12 then 0x6fd37a9984cc165fb2e196ecb4659b2c594eca35785d1ad48aeeafa2bb6882aeb9eb2baa590ae88e32b9f3f0af67272b8ad2b5eea16cf1658b1c571f16dcb6a5af2d59680b385902c7181cae45652b19548c0c53f302de0080b72a2025a508075e420150b07fd3c4 else 0xaebd752b97423a10d0828393bb9dd4ee276b3ae98dcc6262d3129834c0e517289943ca164eb27193645d22e51708b5c57e2b71558a7432ed990c9b12c32218d3d7862ccde1870c28e4c301d8aec47603ae1d6aeaf7573ab5d54e2e715b8a5c38e14708b835c16e01)) else (if page < 15 then (if page < 14 then 0xab25946b2955a92dd1d617cfc54d139a9f28c907cc3245bb4bbdace3f3890cfcc241ac708fcb1923fb24d62cc9958983e5620adf27993b939b47b7cea775356f994d4a68533648705d91e08e80b81f88fa87d21f00dd86dc36aaf5100845834bc4be255be6d1d689 else 0xcf9e413207965cb264032a194fc76e2831ab8d2cdae33734599bc66665b26f933c995fd2fe58eabf863531938c8c2d6137097843c20e0faffb7f3bf8def70b9855c2360e700f801bfb5fbaf9cde16f0593e5f555997cd662b2158f64ab25e4c0c9692fd6496d313d) else (if page < 16 then 0xd88ee0f6d5b10dbeedf3481b7fdbde85f435ae4d0ceb8f6e7ae2db86dbb5adad5d6a67a33f7ac0cfd6dc73f3b52d806cc357babbccee9d3335a96d3969ab475a69d0fe4834378e1d51e3cb40f8efd02e9831e3a5ec7868f7407a38d1be8db405802d0067db3eb9f4 else (if page < 17 then 0x9f160606a4faaa8b47f6a19508c4db731c645e9b158d6103446941e67bb3b6e3dbbcb3573aa88b674904a69768cb615d59c9710f230ddded1a8d146be47d979995c53e8b65d35b0cd262e9d0047aa8bbf186cced94f21966c26cf4969e9b74d9b33d35ee37717b12 else 0xbd1b92638152899927d2bf4a196d5d3c1c81c45afb9c429a751946636e061af9e4a464edc919e54cb230ac030d2720b5a12c0e52bb0d3ca0f7500c57e303439867afdd80afbf758bb455511dc4666c28ac70ff3b2a8e471de5e24052491910b6d41c0ab5f4bc17c7))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xa905602c015f03b01b80ea07803901f00fc07003da6f15b89cc4cca6600841277c93e45f20e5685742be1770b999dd1d27b93dd96b712388dc43e20f10387fc3ee1e70ef873c38b684e585605f2a76e36f0395059f8d5c22cf32d46435e523e44730441dab368eb else 0xaf8c601de95de7fa9edb3d565ccf596a11cf17f7f35f3f3d95f5656a6d8b728f9c0b4bad9c2de4baea341183401aee17e71848e6c4c625495f1a38d4466de3980646f96e2df573bb8e25b216cae31e92b115863d71eb2c1961006921c90c486643421c10dc840161) else (if page < 21 then 0xb0c14adebef878d2c6311ec89583d1eb5ea35ff6f79141e157bf461bd69bff7ef76894d517b18450acd7d9f159d45d17dde8ce366595f61e0358eb90401ec3ce514702316e6a59e46215a949b135b0de1e5481734a14454aea15cea0ebfdde12ff9b006083034ef1 else 0x30123517dce548cacbdc6e568723469705177968ec1b1efb72a070d4b1dafcfaec29a3f841b86355e26d5f1cf1d1b6809f39f79b741b9dd1772cd9b9338aa9b6c0c4912d5d76ed6d5c94e9f731cc70ed7c8f572ea239ab50f343e3d17e7bddb76098b494deb72eed)) else (if page < 24 then (if page < 23 then 0x490a09231c9b7d2760b2e7d7eb1512b5446829f12ad7bcca941b4f94d903859f1c3c059c2c71ba51567c2f1c08f51403ab0f5836676b3bdc8952645b8401e8f73d4f3a7b19e0f24b132911fd507d765c6fde729b899ad8b2bcc0ffa88b5e91451c12e8c1e4b62e86 else 0xb33282e2a39d6379db14a70853146a81cb4f74a5040abe3fd876502290d7d0ed5c583fead4688e70cb35d7fd2b4035d404d9c8d84d945f2fd82b6bc2234aee448155a2acc8ab187044585e1b8793502dd3c45f18b1181e29dd220319fb61315bc4da831732e661f5) else (if page < 25 then 0x301809077a049094aae95727d78df0e825aaf3d1fc26784fa551c72c7ba9d1098c5f5cc1fe6ff4783d7233a47ca3793d41af15feaa93d220f06ecb87d40e3485d4a78ca65ae769b6badabaa0eea074fba8423ef526865448ddcf457a699c48d5502aa85575add50a else (if page < 26 then 0x510d184c676fd7644ef1aef406682814adae60e11fe1c87d8ae60b8c52217e25815ac525c455f31026500f8d1acaed923424c43d384e2ba0ef08c845b989444caf3b1d5bd32f56d37ea7eacbd9cd8d53b5328e12508ce4c478c3c30040ed402001300e805c02a00b else 0x38d9f2cf8f408a871c75dbacc8a87a65116d27c96ea23d1ef783bca3a991cb2a598e91765a12c0122c8dd56cd886c4c532d23770271df55c737713a752fc93340bc48618b0df0a1aea9de62a075d3b21d3022aeba3e1869e65129499c3601c546498af633c08290d)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x224d88443ed39b7dacd9038f490b9bc12f83409a6820cd482ef5a6001fee0013c02f28922d0d658cf4c2a9a2e8a7d1458aa52d629d83bfee6266d7765ce29eea42ba257b4ce1a81c35881b4df4e2c3628a4cdf09768265d0146673a12c5e0e9e251a133ac446a23e else 0x4ae10a1fd05d66d6954cb02d832d9dc5cb6858d71c235ae645f02965441094463ba00e9b0e8030c0c8174d904256b22879ac239a0420246c0e6771a79d5e198b3ba663e85f7a2bea9253ad18f704b83613edf80548a5139e4a5829b0b0782bfaee67aba5551501ac) else (if page < 30 then 0x3d53af037b4114509ff0bb177673739b62ece30080d73ee1b78d8bea0cb42770e1a853141d610e021c83a3f54c7b1056e9c8c6450301665c4d5a88762b4a7a96834d7cfb416a45499258fdb9a04e1f40536d42205c7183c65425e81e1637c3e4ec9098aad53187bb else 0xa2b3cb4ff76628bcdf16b6290bad735c4f231b0325abc4164ad94cd26f8c097a84170272cf27946585100058023b3c3ac9372b033c94c664fb7debe21600b1337cb6945701180956634dbe7fa7853c1a471cd17c67075049d313bdbff86ccb345e43d39ea2f968cd)) else (if page < 33 then (if page < 32 then 0x1279b7e2da094316b36c6fcbef1b609a9bf3177be045985f0b5e1e89ebd77452804f8cf1b22615bdf17f2bc424241bc69d62b5f64989ffb1a024811053871c07d141a0898fb120f9e02c8827a02ebddd9499ee79b3dc814c42af8902246428e20f802cbae40b0007 else 0x3ea013503fa7d4992f215f884b48cc6995fa55705095915fc5582ae15295f6c6e2e6c564a907822aeb1b16aaec75f13269fdccdd1d9d902b5ba5a04d49e5b5888a097b2a8874479ba41dcd0706ac59b90545502883268265aaa78c1c00df028eb4b36a9b8199e43b) else (if page < 34 then 0x5a54360669091c3bd7597a73c1bbe9a52e4f29b1dc3575ce431c3fc9f86b8c7cdae3b19d8f87984f509d33e562aafcad46bc31758a9c53dc1387514796b1e048876b19698c28820599458dab95e30c4086884eea8b4b96205f239818d8c8cceccf5afc461864805a else (if page < 35 then 0xe4a7367ab9cbbe8af57ba39c73e8d73fb9bbc7debff2bfb05cb4e2f74dbb01d02e2df4c3b07d7cec27177a41d21e72762b935c86ecdf18f941c84e5871a79f7d0feabf5c3aabd7ae4cf233a53caee97f50b89d68602b817030205fa64a1f9cf478d16209c0768c74 else 0x1da5e7773838d1d19e2ff29bacbca5eaa71db99bccee717163a7fd1fe80733f901ca4e8bf28f9d1cd2e6b71afa6fd8de2e754f985c62e85f32ba23cdfe89737ba2dd89e66715fabbd04))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0xec5943683d01a25c4a9930d80a82f3491660885c8642141404202523258c6a91615e6a54f8260b57448393518a63421869c100400f92505a1b80407d06e050a71b902e3f43888a0d68f04e9681102884b02c09021c4181d else 0xfc38c0609e3140005b3eca6d464831b41603f8a507c032158200850e42d03108c1481243d0300de17c340040981641c83e1562086104211606c0d0110762403b9c41743311184a00e342b30f50ae0acc64fb089784f99a8) else (if page < 3 then 0x1c008008180a404dfd0ce0ce0a0b99950660241208d0c01600f00608a1c0a68ad24e1844a03107e86c5418e21039831e5b0e85a43303c8d298054e761ac2fc108d81f83745a8ca5d20284004106573d502b604e364b38c4 else (if page < 4 then 0x6a7205513916400d1609f0961502705c01e16c8985316215457089074048058b72305904d8f8069a8ca59e600a32c409331b428c0e092aca0bc4e19d25035f0882302a4a4970387fa13c17051512134232198fa470470a5 else 0x2a21cd478931ce1fc4368a06c63d460e53464304c8db0d40a4500a61a442c2e88f0f62444d0792621e0b5847468384103b47ca69b03c151c4688508c302c4a8328d430a4b1df87514e4e84c137)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x51970789829bacbacc09cbdfee359a1d48646b3242e04230da4cb64189058b1680c923150cab400d92b154debc07c2d9e125d3a8a81a79afc767d74a29641525ab1be607d2f97a7a else 0x991fc28708f996391a288fe089b9b1ac1aaa318587a3705c9c38615ba6612304e9a54caf310d642f47908cbcae239b9dcf6782ed902e653d58c5f7b930cc038c31556430e961106d) else (if page < 3 then 0x494e271389c13c6338741e51a6a19bedde7313bb551382dbf52aa181c9180676d01a1b257c1f012d572c7653011d01472a59a3623c529030560682b831d807014c4d82d00969ba89 else 0x9c1c81c8f9c4e270e49c4e091389c4e271389c4e271389c4e2713899a7a59383f43e2d389c4e11d389436d04906924c53089c48e704a9c2e2704e6f23271389c4e03e80861667138)) else (if page < 6 then (if page < 5 then 0x9c4e271389c409f938804e041386e4e237389c33671069c4299cd353ce031389c4e271389c4e270c29c4e056e79c0a2713878ce271389c4e2712a910be709f109d671389c4e27138 else 0x9c4e271389c4e271389c4e271385ace271389c4e271388cce1340840ce07ce6154e271389c4e271389c4e271389c4e271389c4e26f389c0455338709c671389c4e271389c4e27138) else (if page < 7 then 0x9c4e271389c4e021389c4e270749c4e271389c4e271389c4e04c409c44a713895c3a71389c4e1a9389c4e271389c4e169381c4e27138972803c459c1ee71389c4e20f389c4e27138 else (if page < 8 then 0x9c4e271389c4e271389c4e2713820ce271389c4e271389c4e271389c38271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e270fe9c4e270509c4e27138 else 0x9c4e2700a9c4e271389c4e271179c4e271389c4e270f99c4e271389c4e2713826ce271389c4e27138514e189389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e270969c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c21271389c4e271389c4e271389c4e271389c4e271389c4e2708512ce271389c4e271389c4e271389c4e271389ace2712d9c4e18f389c4e271389c4e27138) else (if page < 12 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e117389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 15 then (if page < 14 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e069389c4e271389c4e27138 else 0x82ce271389c4e271389c4e271149c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 16 then 0x9c4e197389c2e671389c4e271389c4e271389c4e270789c4e271389c4e227389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 17 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e221389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e187389c4e271389c4e271389c4e271389c4e271389c4e12f389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e27138224e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 21 then 0x9c4e271389c4e271389c1de71389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e0ed389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c125af389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 24 then (if page < 23 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e085389c4e271389c4e271389c4e271389c4e04538434e271389c4e271389c4e271389c4e27138) else (if page < 25 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e1a3389c4e271389c4e2701b88ce271389c4e27138 else (if page < 26 then 0x9c4e271389c4e271389c25271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271384e4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138714e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4c271389c4e271389c4e27138)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 30 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 33 then (if page < 32 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 34 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 35 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x1389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4a00d003801800a404c0240045481a4052009a901c80a4013520690148096a4052025004d481a4052027a9014809c01327087d4829c0520279302980cc036017009c044006ce029013801f380dc052027dc052027003de029013801f701780a404f20050018004201e00e006002184082021008c101080640230404201d008c101080740330404201f008c642231802c00e004001900b00500113202100c80566412e01900bcb815c06e0179701b805c00f5c06e017003ee01f00b801eb80dc032017ae01f00c805fe01900b801e2a10fea05501a80566412a01900aca815406a0159502a805400b5406a015002d501a807402b5406a01900ad500c805400b1002800c004001100700300111004800c0040011007003001110048014006001100700300111004801400600200088038019100480140060020008803001122021008802688084022009a202100880361008803401322021008803e4411e011007c3811c04e017007801e00a00347813c02200f9e02f008803ef00f804401f1e011007801e7804401e007bc02200f003c90148064013480640220099202900480169008802400b48044012007,0xd5b0cf70cc80c990c6a0c3b0c0c0bdd0bc70b980b340b060ad80aab0a7e0a5109ed09bf099109630935090708f1088d085e082f080007d107a307760748071a06ee06d806aa067b064c061d05ef05c1059305650501049d043903d503710342031402e602b9028a025b01f701c8019a016d013e011000e300b50088005a002d0000) else (0xa08446800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008204082039010c0810407a0218102080fc0430204101f80f6080fc07a0218103f810407f3e05f01f807e03a01b00b803d7e07f02080fff810407e01fbf02080fc05ffc08203f017df810407e037fe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80dfc8104072029820390148066080e406a0298203901b80a66e1359b84be6e1119b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee037019809edc07e037019f701f80dc067f80dc066017fc06e033013cd425f35094cd423335088cd00e803c01c00d406402400a4d016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a02400a5a81d406a015b301d80dc0676603701a80cf980dc06a033ec06e035019cbc2232e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc07e02f013fe02f013803f780fc05e02bfc05e02b007ef01780ac04ff80bc056027948447a4152069014dc82a4072029,0xdf80de20d7e0d1a0cb60c520bee0bbf0b900b610b320b040ad50a710a420a1409e509b70988095a092c08fe08d008a208740846081807ea07d407be07a8074406e0067c064e061f05f105c405970581056b0555053f04db0477041303af03800351032202f402c702b1024d01e901850157012a00fc00cf00a10074005e002f0000)) else (if page < 3 then (0xab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016aa8536aa149aa84d7c81d40b2055aa03500e805c02c01540a4044aa03500e805c02c0154088014ea05d02a8056c815408a015ba05902a8057a81740b2055ba05902a8116e81640aa053b605702a814ea2117a803400e00600288138098048d10388144023c40c2051008e881c40a2049e20610288127440a204d008f10288134023c40a204d024e10288134093c40a204f008f1028813c0934409e04d008d102781340934e06701b80a004f025011801dbc0be04f025ef027812c08f4d0a4d342834d09ad342234c06601700a004d02501100194c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199605b026812f5816c09a04bd604f026812ed813c09a04ba4850692135a403200d0058028012408c044a403200d00580280124088008c702b811c00f8e04f023801eb813c08e007ce057024811eb813c092047ba0550268117140aa045002e2813408a005aa04d0228016a812408a0059a0490228016a8134092045a084de82135a084be82129,0xcc00c5c0bf80be20bcc0bb60b880b240ac00a920a640a360a0809da09ac097e0968090408d508a70878084a081b07ed07bf079107630735070706d9067506470619060305ed05d705c1055d04f904950431040203d403a603780362034c02e802840255022601f801ca019c016e013f011000e200b4008600580042002c00160000) else (0x3c81d40aa035f207503280d7c81d40ca055f503e81e40ebf40f207502af5039815406bf40ea07302af903a81cc06be40ea07302adc42ab710a7dc429b710a4dc42837109bdc426b71094dc42237004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206c0340140061e20810388147c4102071036f103781b40a3e20ef03881bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0d604ff206902480a7881a4092029f207103480a7c81a40ca029e206903280a7c81a40ce029e206903380a7f817c09e01ffe05f02b813ff817c0b6057be05b02b813fe817409a01ddd03e81740abf40ba05500eee81740aa04dba0550268077e81740aa04dfa06102e8157081740aa04dba05b02a8136b2115ac03600c005902b0150090018f20590248067c81640aa019b20550248067c81640aa049f206102c8157c81640ae019b205702a8067c81640ae055b205702a8126ae149,0xb8e0b600b320b040ad50aa70a790a4b0a1d09ef09d909c309ad09970981096b0955093f092908c5086107fd0799076a073b070d06de06af06810652062405f605c8059a056c053e051004e204b404860458042a03fc03ce03a003710343031402e602b8028a025c022e021801b401860158012a00fc00ce00a00072004400160000))) else (if page < 6 then (if page < 5 then (0x8103e81c40830207d03c8106040fe071020c081fc0f20418103f81f40837f0bedfc2f37f0b8dfc2837e07f02000fe07a03b01b80bdfc0f607701fff03d81dc0df7d0bcdf42e37d0a6df42837d09adf010007d03d01d00d805c01e5f01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81d00d805c01e7e83ec0fa07bfe07d03d80eff81f40f606bfe07d03d81cef2171bc855ef2155bc8536f2149bc8506f2137bc84d6f212fbc84a6f2119bc8446f008003c81d80e806802c00e2f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e4102079034fc81e40ea069f904081e40eb0207903b81a6040fe07903bfb81e40ee037f703c81dc0afe40ee05701bf903b819c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067f2077039815fe41ea07903afa81d40aa035ea06502a80d7d40fa07502afd03a815406bf40ea06502afa81e40ea055,0xbec0bbd0b8e0b5f0b300b010aeb0ad50abf0aa90a450a1709e909d309bd09a70991097b091708b3084f07eb07bc078e07600732071c070606f006da06c406ae06980682066c06560640062a05c6056204fe049a043603d203a303740345031602e702b80289025b022d01fe01d001a201740146011700e800ba008b005d002f0000) else (0x3a41520a7014dc82a414e029e605b02b814e0a2043009b9c1520a7043f382dc1520a7b7054829c10f5e0a9053821edc15e0a9053f08284132021e10508264123c20a104e82678414209f04cef02f814009f04b023803dc20d90508267601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c028013209404400636417209904aec82e4132097a104c825c033720a104c825e6412e09500cec826412e095b904c825c12b4209904b82575816c09e04b824810c016d704c825c02f6e09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10f6a09904a80566412a08500ada826412a0859d04c825402b6a09d04c825674132095042d8028012208e0460220021a00b0050024411808800868824411e011ef06782bc11f9c09e048023c11408600767823c10e00faf047821c01f9e0af047821f3c13e08f043d7827c11e087cf057824411f5e09f048823ebc12208f043cf824411e0878082040e20418103881840830104081e4083020790308106040f2071020c081f40c2041,0xd960d670d380ce20cb30c840c550c260bf70bc80b990b6a0b3b0ae50ab60a600a0a09b4095e090808b208830854082507f607c707980769073a06e406b506860657062805f905ca059b056c053d050e04df04b004810452042303cd03770348031902c3029402650236020701d801a9017a014b011c00ec00bd008d005e002f0000)) else (if page < 7 then (0xeb0678334197b60cf066832f601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c404401239819c0c8063830810c046e606b033818e0c2043011b9c1920c7043eb832418e047d7064831c10f9e0c9063811f3c1920c7043f3833c1920c7d7067832418fa80cc06403141840840227203501980c506102100899a0c504281179419a0c5042e4831410a045e5064831410b9a0c90628117341920c5042f283341920c5fe06002fc1740b604f00fbfc17e0af01fff82fc17603fff05f82ec15f7e0bb05b82bff01800bd05d02d013803cf905c82a4133720b50548266e416e0a904cff83dc17e0b7be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbdc16e0a704bdf82dc14e097b7059825c06fee0b7059825edc1660a704bdf82dc166037bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0a404a00d2f416a09501ada82cc12a035f505a82cc12be40ba05b02cc1440920195d82dc166033bb05a82cc067760b705a82cef81600af055029811c02eee05f02c015e0aa05300bbb817c0b005782a811c02eee05f02c015e0a604700bba01700b00548298148088e905c82a4053d20b105480a6e41620a9014f482a414a029,0xf680f390f0a0eb40e5e0e080db20d5c0d060cd70ca80c790c4a0c1b0bec0bbd0b670b110ae20ab30a840a550a2609f709c809720943091408e508b608600831080207d307a4074e06f806a2064c05f605c705980569053a050b04dc0486043003da03ab037c034d02f702c80299026a021401be0168011200bc008d005e002f0000) else (if page < 8 then (0x10007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b00d00500182000e106e03601a00a00307083741a20a1e106e83641a301070837c143c20df0688287841be0d9068f0837c1ba0a1e106f83741a3fc0df06d035819c09e02f7f83841be09fe106f833c0bffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db067fe03741b40d406602700b9fa0e106e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337f41c20dd06df083741b60cde106c82640b3f20e106c8267841b20c904cf083641ae099de06c035c1a40c604b015bd81bc0d806b834812c056f606f03601ae0c604b015b5c18e09702bfb835c18e097df06b831c12fe40da06a034c1840920294041e20e1068f883841a2051f10708344123c20d10648147841a20c9048f883841a20c9f1070834419bc20d10668327841a20cf048f883841a20cfe1068833c193c20d10678337b81bc0d0067832818c04ede068033c1940c6047013bbc1be0cf047ef833c19608fef06f833c197d80dc06803341940c40267603701a00cd0650230099d80dc066832818808c0266e833418a08ded06e833418b9a0cb0628237a81b40ce065830811404a,0xe5d0e060db00d590d020cab0c7c0c4d0c1d0bee0bbf0b900b610b0b0adc0aad0a7e0a4f0a2009f109c20993093d090e08df08b008810852082307f407c507960767073806e2068c0636060705d805a90553052304f404c5049604670438040903da03ab037c034d031e02c802720243021401e5018f013900e300b4008500560000) else (0xf907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41ea0798083e41ee0e9f907b83d41d3fc0f807b83c81cc0d603b7f83dc1ae077ff07b835c16ffe0f707382dffc1ee0e706bff83dc1e60b7f907b835c16ffe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cffe0f907b83cff01f00f507903901a8074f807a83c81c80d405a01d3f01ea0f20720350168074fd07a839416bf20f505a81d7f41f20f503afe83e41ea0b5fd07c83d41cbfa0f507982d7f41f20f5079c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41d20d1038c041e20e9038f883b41d20718083c41de071f107783a40e3e20ef0748347bc19e0af037ff83bc19e06fef075833c0dfde0eb06782bffc1de0eb037ff83bc1d60afff07783ac19fe20ef06782bffc1e20ef037ff83c41de0afff07883bc1cffe0f107783afe81dc0ec075832815406af807803a41cc0e406401a3e41d20c9054f883a41920a9f907883a4153d20e506482a7e41d20e5054f883a41ca0a9e90738324153f20e907382a7c41d20e7054c001c20de06e03601a00a0,0xe3c0de60d8f0d380d080cd80ca90c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e09f809a2094c091d08ee08bf089008610832080307ac075506ff06a8065105fa05cb059b056c053c050d04de04af04800451042203f303c4039503660337030802d902aa025401fe01cf01a001710142011300e400b5008600570000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xfd05482640fa02900cfd82a413207b0148067e415209903c80a4033ee0a904c81dc052019f505482640ea02900cf882a413207101480678415209903080a4033be0a904c817c052019d705482640ae02900ce982a413205301480674415209902880a40339a0a904c8134052019c7054826408e02900cdf82a413203f0148066dc15209901b80a40336a0a904c80d4052019b3054826406602900cfe82a412e07d014805fe415209703c80a402fe20a904b81c4052017c7054825c08e02900bda82a412e035014805fe415209503c80a402be20a904a81c4052015f905482440f2029008f882a41220710148047bc15209103780a4023c20a90488184052011b5054824406a029008d4826412202900c8046a412a0910148054023e20a904781c405200fd7054823c0ae029007da82a411e035014803ea413208f014806401f0107f03f01f00f00600202020f10708206020f90708206020f90788386020fd0788386020fd07c8386020ff0788386020ff07c8386020ff07e8386000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83dc1be0bfff07d83dc1bf0007e83e81e80ec06e02f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41ea0dd05efe83d41da0ddfd07d83d40fbfa0fb07a8377f81f60f2075036817407aff07d83ac0f7fe0fd07d82ee000f907b03d01d00d805c4001f20f607a0360170078,0x115c111310ca108110380fef0fa60f5d0f140ecb0e820e390df00da70d5e0d150ccc0c830c3a0bf10ba80b5f0b160acd0a840a3b09f209a90960091708ce0885083c07f307aa0761070a06da06aa067a064a061a05ea05ba058a053304dc0485042e03d703a80379032202cb0275021e01ef01c001910162010c00dd00ae00570000) else (0x3500a800bcc04581333009800bc804581232009000bc3045da022c06968034005d700b80174608b8b011d1802e4c1172008b008480040017fe0fd05481fc0fa029fd07c82a40fa079014fd83e415207b03c80a7f41ee0a903e81dc053fa0f105481f40e2029fb07882a40f6071014fc83c415207903880a7dc1e20a903b81c4053ea0f105481d40e2029f907782a40f206f014fc838415207903080a7c41c20a90388184053f20df05481e40be029f906e82a40f205d014f8837415207102e80a7c41ae0a9038815c053f20d105481e40a2029f906682a40f204d014f8833415207102680a7e41960a903c812c053f20c705481e408e029f706382a40ee047014fa831c15207502380a7c418e0a9038811c053ba0c7054817408e029f906282a40f2045014f8831415207102280a7f417e0a903e80fc053e20bf05481c407e029e105f82a40c203f014fd82dc15207b01b80a7c416e0a903880dc053fa0b505481f406a029f905a82a40f2035014fb82d415207701a80a7c416a0a903880d4053de0b505481bc06a029e105a82a40c2035014eb82d415205701a80a74416a0a902880d40539e0b5054813c06a029c705a82a408e035014e282d415204501a80a6fc16a0a901f80d4053fa0b305481f4066029fb05982a40f6033014fc82cc15207901980a7c41660a903880cc053fe0a904c81fc052019,0xfb60f940f720f500f2e0f0c0ef70ed50eb30e910e7c0e670e520e3d0e1b0df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 12 then (0xb402180d2d816803601a7e02b80f802ef805701e005de00ae03800bb5815c0560176a02b80a802ece057013805d980ae02600bb2015c0480175b02b806c02eb405700d005dfc07e011fe028c0f9f00a303c7c01e0047e00a30387801c0047ac0a302b6b0158047a80a302a6a0150047980a3026660130047900a3024640120047860a3c3011da028c06968034011fc024c0f1e00930386b024c0ada809302a66024c099900930245a024c069fc09003f0043f012007c0087c02400f0010f004801c0021ac09002b00435012005400867024009c010cc04801300218609000848010c0216c09001b0042d012003400857024005c010a3048004240046010930480043f811607efe03f002ff011607cfc03e002fe0116078f803c002fc0116070f0038002f58116056d602b002f50116054,0x98409620933090408d508a608770848081907ea07bb078c075d073b071906f706d506b30691066f064d062b060905e705c505a30581056c05570535051304f104cf04ad048b04690447042503f603c703980369033a030b02dc02ad028b0269023a020b01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x7f03c00fc070fc07801f00e1f00f003c01c3f81ac07e02b7e03580f8056f806b01e00ade00d6038015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153581a805602a7f03380fc04efc06701f009df00ce03c013bc019c0700276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099ac0cc02b01335019805402667033009c04cfe06401f8091f80c803e0123e01900780247803200e0048d60640158091a80c802a01233819004e024660320098048fe03f010fe0186078f803c010fc0186070f0038010f580ac043d40618153500a8043ce061813b3809c043cc026010f20186048c8024010ff816c07e01b7e02d80f8036f805b01e006de00b603800db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b7f02d00fc034fc05a01f0069f00b403c00d3c016807001a6b02d00ac034d405a01500699c0b402700d33016804c01a6402d0090034,0xb170ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804e604c404a20480045e043c041a03f803d603b403920370034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 15 then (if page < 14 then (0x1dc0de067f3039f581af940cbec0b604bbe05d02dc7021fd02080f6080f403b0407a0358203d01df6033015fb01f80eff01d80aff01d80ce080c4053da06dbd01eed006ed01efa00dda0259401be8096b006fa02bac04b5602bca029012d2025002ea029012d6023fc03e00ff805c01ff808403fb605bbb01dcf807e7403b6c0776c03bd8077e01d8d006cd00680166804401bd0088036200d002d600bf005e802e3809c00f1c01e0079c01e007b803c00f4602387003c28016c00fc08ddfbb8db7fc0fc03f01f3f81f007e03c7e03e00f8078,0x6950674065f064a0635061405f305df05be059d057c055b053b051a04fa04da04b904a4048f047b046704540440042d041a040703f403e103cc03ab038b036b03580338031902f902e402cf02ba02a50291027d026a025802430222020101e201c301b0019f018e016d014c012c010d00f800e300ce00bd00a5008d005e002f0000) else (0x14a0a3df04f823efc13e08fdf04f825efc13e0979f04b823f7413a095bd04e82567412a08dda05d02781380920456d822eec117b609f9f045ed8276ec13b3a08b9f04ee9824e5c1272a093cd04682167411a0859d04882364411a085cb045c7822e341178e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f8a095042e2823410b2a08d042e1028812408a04302130c10f4608793043c5821f0c10b4608593042c582161c10bec0e6033ee073019fb03b81cfe81b409bf40da065e206d026fd03881b7e81b40d7c40da06bd604b015fb03580afd81ac097bc0d602bde06b025fb03781af7819c04fbc0ce047,0x7850770074e072c070a06e806c606a4068206600617060205ed05d805c305ae05990584056f055a05450530050e04ec04ca04a80493047e046904470425040303e103bf039d037b0359033702ee02d902c402af029a02850270025b02460231021001ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000)) else (if page < 16 then (0xf10768337f41e20edf10768397b41d60cdfd07683afc41da0ebfb07582afec1de0ebef07683af9c18e0a7f7073829fdc1ce0c7ef073829fbc1ce0c7f7077839fa41ce0c7f7074839fbc1d20e7f50728317b41ca0c5e90728317c81d40e60720308145e60a3f3061f3828fac1cfca0a3fb06f836f7c1b60cbdd06d834f4c1878e0c3fd05e8277f417a0b5bd05a8277f417a0bbbd05d82d7ec1760b3bf05d82aefc1760b3f105882a6c4152091b105782a7b01780b00550290119da0bdbd046f682969411b7a0a5ed058d88236f41635608dbd055d58296c4157d60af055dd82bc157ca0a9052d4829410b6a0a9052d9828eac1474e0a3,0x7b0078e076c074a0728070606e406c206a0067e065c063a061805f605d405b20590056e054c052a050804e6049d04880473045e04490434041203f003ce03b903a403820360033e031c02fa02d802b6029402720250022e01e501d001bb01a60191017c01670152013d0128011300fe00e900c700a500830061003f002a00150000) else (if page < 17 then (0xf206b03501a60c2049015c0abae0c9053026411c088043d2019006802b81400920440045f01f808003e81e80d805501e4001fe0e106c035c1a00a00307203501900c506102100aa0498003841bc0d806682800c10007f83841b00cf06682800c10007f83f41f20e106682d413c09c049022bec16c0b30510248065e80bc05c02d413208501a76828012208e0440042000f107703a01a0070b883200d00580280124088008d8067832418e0c205c02d816a0a204f026412408a00c005a980c906282140d805c02a814009a00cf206b02d81660a204b824810c03200b7e83e41ea0ea0730308145f20f507503981840b50515e02e016a0a404980d2000ff075837819e0be04f027012408a03f5f02c015e0a6047023405de40f107783901840af0517703601840be05c02d415e0a2050026412408a04400b8031dc0be057829811c02e8802400a003f018007c02200ce606b033818e0c2043015c09f0007f83e41c20d806b830817c0b805a82880fc0788003fc1f20f406c035c1700788003f41e80ec070833417807cf405c02d416409401a52019006802b81540a004d024811a980e806c032418c08803601700aa05002681200190007f83ac1bc0be057827813809204501fa000ff07c83d81bc0d806102f81700b505101f80f1b00d705c02801320910438063601ae0c205c02d41440a004c824811408800c7e83341780b00518247fc17c0b005782a814c06f0177f83f41f60a304f0273fc1fa0fb04f027012408afa05f02f01760b20557203501980c506102100aa04dbe05802bc1540a603f81c40dffa0e106e82e814609efd070837417409e049022b5016809c04a824810805501afe82f01600a30088036000e106d83601a00a00307c82e014604101ed20190079034015c0a004f0248023e41ae0a304c80da800c002080f806a030014808220090027813405e020008c001e20e80708334160070ee06d02f81600af05302781380920176e034019a0ca0620133ec1e60b3f707982cfdc1e60d3f507982cfec1ea0f3f707a83cff41da0cd,0x1778171516bf165b15f71593153014d9147513ea13a1134b130212b8125411961118109b10450fef0fa60f1b0ec50e6f0db10d680d040ca10bfc0b980b340aeb0a7a09d5094a08a5084207ab076206ff06b60660061705b40551050804b2044f040603af0373030202c60262020b01b4013700ee00cc00aa00880066004400220000) else (0x4001fe0fa07c83b81bc0d703f7c83d01780b50548250069f20e806783341920c2051026412408a0247f83e41c20dc06c034019e060ee070835c1a00cf064823809d4006002fc08203c01c00c005e020f9078838419a0a903852418008002080f00700300105c01e008003e81c40d00500187f83c41c20dc06b8280132060f405e02d415209904a00d3581a27c41dc0ec0680324152070a603300d80500218047f01f00f007083701b00d00600280100060ff07083701b00d00500183e41b00b7050026411008700c5041e008003881b80d80680186602400d805002180c0040008be03f010007f03e81bc0d805501f80f2800c0040010407c03c01800678419a0bc0500274129e80bc05c02d415209401a7f83dc1d40e406b8308145fa0e1050027412808c00e6c035c14009904a022010e018ff07883b01d00e105802bc0e14c06601700a004d0250112f01700a304a00d3e018008003c81d80e805802080f80780380185e01f008003c81d80e80550208067f41e60bc05b82d4152034fd07d03d01d80e105e01f2000ff07083701ae0a004c8182f80fc03e81e40d805c02a8106000fd070836019a0c90500183fc1c20df05d027012408aea05d02b81560a20454001e20ee07603841920b0054f883841600a00488238118088f107603a019e0c905802bc0e1fe0fd07883a01600af03866832416a0a404c822010b0007e83e81c20cd05e01f2000fd07d03d01b807cfd07a03a01ca0c405201936016a0a004c8258110018a603300d805c02d814009e04d0065c01e007903881b00a004902080c2f20c004802000a004101c0080022008f907882d41520a60447e83781b00d406802800c0054fd07083781b00d00500183601a00c90630310152048de06c035c1a40c603c81dc06f1007083441920300100044018008a0030010004101f00e00414c07e83841ba0cc06181b00a004900664025c0ac04800c005f3815c097047822810c04f017e3029812c08e044021fe01e008003c81d80e807103601a00a003801878838414009104602200219809c0480234114084,0x17bb175717011677161415b1154014f71493142f13cc1376135e130812be123411de117b111710b410360fd20f890f330edd0e870e240dc10d6a0d2e0c970c260bd00b7a0b160ab20a4e09f809af094b08e80885082f07d90782073806e2068c061b05aa052c04e30480042a03d40371030002a9022b01e2017f0136009f00490000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x111043011804c016007002000f41043011804c016007002000f79043011804c016007002000f71043011804c016007002000f4d0420110048014006002000b110420110048014006002000b490420110048014006002000b550420110048014006002000b350420110048014006002000b790420110048014006002000b7f0420110048014006002000b290420110048014006002000b710420110048014006002000b748b4e0a204f008803d748b520a20115d42d5827803d6a8b0209c00e5a82bf82700395501140840050012aa022810c00a00366231c82e8075980c6e0ba01d65e31a82e80758e0c1e0b401a68a32f83201840480216610640308090042d14661061010b44197c184042d160ce0276db06d016b6d1ac41a8054d660d402a68b06601336d1acf591a2f2f18df1c18471b183f1a183708175707174f061746d41606d315ffb583e00f1bc0da06c035c1a80c6061025812405602960024010006d028010407002000880234019e0af0500244110010e106e035c19e0cd05002640c1b80b5050027413208cd706782dc14c08e044021f841b80d806b833c19a0a00305f01f808003f81f40e805b02afc03c01d60e906401a3fc1de0c803881bc091fe0ee070833c19a0c6047013b6016e0a9050026411008700c7c03c010007903a01c40d806802c01400700309a03c016807403801540780380120067f019807d03c81b00aa050026811008200cd0054828013a0990488042f80fc03e81e40d80550268107c019807d036ec035c1700b704c8250110018,0x11b9115510f1108d10290fc50f610efd0e990e350dd10d6d0d090ca50c590c270bf50bc30b910b520b130ae10aaf0a7d0a4b09ff09c0098e095c0937091208e008bb0896087e0866084e0836081e080607ee07d607be07a6078e076906df0662060c05a90560050a04a7044303fa03b1034e02eb025401d6014c00f6009200630000) else (0x8003fc1e40f107603901a00c205802880e19c0c8057027811e0860245e01f00f704001e40e806801c00dffc1f20f7078033818e0860387702f415e0a603f810407fa80cc05a01d00b805802a814009a04401e00e006a014ff07e83ec1cc0e4061028a000fd07c83a01b00b803c01d7fc1f20f707503901840a28003c41d00d0058028012208803800435c1700a004c8250110018d606402d812e08f0430122d3832013c07f02d012008203fc40520250118088042ff83c81e20ef07203081450007f83c41d80e705802a40e1fc0ee06002d81600af053027811c03e0176622d482e814409e01d008803da80b404e02541200840086b83241700b70500264110018e7064829812c08e044021fd41a80cc0628308108055026ff82c015e0aa053023805dfe0fa05e02ec16e0aa019ff83f41e80ec06e02f00f9ae0c905c028013209104380635c1920a004c825011008700c7802f017009904281e40ea07002af8035816c09704782180e1da0d00500244110010fb05702ac14408ad805b82801320940440063f41f60e6072030814409e04e0248115fa0fb07303901840b305102781380920455e415c06e01f00c005e02600774035c1a00cf0648264110048d806803241860880246b834019e0c90620264110048bf03f810007f03c81b80bc04101bf603141780b00550217601400990498220031200860420043f011408604201f2000fd07783b01cc0e406e03081780a203e7f83f41e80f105e027813809204501f3e01a8059024806730836818405a0214d016807401e00e006a023aa03901a80cc06402100e805c02b011002a2e07203501980c80420114540e406a0330190084022ac82a80d403a01700ac04400a9f82a80d403a01700ac04400aa083900e806c0340194088024bc83900e806c0340194088024840360110078030015009002800c0040016fa06c01e00c00540240064440d803c01800a804800c9a81b007803001500900194103600f006002a0120032f206c01e00c00540240065c40d803c01800a804800c9a82700b803c010007402800cbe821808c02600b0038010007,0x18101785172f16be165b1605155414fe149a144413c61370131a12b4126b121511b1112710c1106b10080fb20f4f0ef90ea30e4d0dea0d870d170cc10c780c3c0be60b690adf0a7b0a1809cf096c08fb08b20869083a07fe077306f606ba067b0624059a054304ec0488042403c0035c02d2027b022401cd0176011f00c800640000)) else (if page < 21 then (0x3f41e20e80708340160070d805a8264128090044021c06c0180085f41f008003c81d80e805801c639061016808403af1074035c19e0c904c8220091e20e806c033c19208804381235c1920b7054828013208800c78036014009904a02200e003600c5e41f807d03c81b00b8055020cd016807d03c80e006a02900a5e01f008003c81d00d005701c7f83c41d80e106802c015e070fe05a02b808203f01a53019806c02e013c09a0440067f83b81600af055029808203f01be102cc1140860426c02dc16a09904a022010e018be83e010007903a01a00b0038fd07c832013208502400d3f41d80b505802a8118085ea07483901840be05c02dc16a0a6051025806db00d005a8280132091044021c030010d805a828013208f044021c031d00d706803241320880438123e018008003c81d00d005802080f00700300107c03981ac0ce063830810c078027f903c41c80c205f02c015e0aa053028805d0007f03f41de0ec073037019c0c205e02b814407c0377c836016a0a004c822010a018d005e82801220880085e01f008003f81e40e805702a80e3f41f20b504c8214069fe0f1077832009002ec405a8264122088042f703201600aa047012008203f01bff83e81d80eb06502bc0d50007f83f41e80dc04f027012408a03e4001fe0fa07b03ac15e07e01ffe83e41e20e806802c00e1fa0f305c02dc16a0a401a6c02e013209304400635c1920b804c825011008700c7f83f41ea0f1077830816a0a203e4c825c12008702b0043601700b704c825011008700c53824010e07f02080fc0214c0a0033018008002e014009a04402080e0041ac0d4067031c0a8047ff07883b01d00d005801c3a01700b0054828c111fc0c004001fc0f206e02f01040700370107f83f41e20ef07303901840b505101f3d81bc0d7064826410e056d706a03401980c9061026411008702a81340910007e83e81e60ec05a81f3fc1fa0f1068030816a0b0051027813809204501f00e1fc0f807303781b00d706302d812c07602b7f03b818e0b6043810407ffc0ee053023808203f01bdf82ec16c04101fff83f41e20d005802bc0e18c0b70578258122088043e302dc152099047022010f7807c02000f2068030815c070037,0x195218fc187f181b17dc1779171616b3164315df157b151714b4146b14071397135b12f81294123e11e8115110d41071100e0f770f070e7d0dcb0d680d1f0cae0c650c1c0bd30b630b0d0a8f0a2b09d5097f093608d30863081a07b7076106c90680062a05e1055704da048403ed039602e5025b020501af0173011d00c700710000) else (0x1c20cf057828012208c0086b83241700b5050026410e018d8050026412c08802080e40535fc168034e807083241880990488220091c0c0e406d0330136aa02280920290050026000fd07c83d01b80d806102f01700a905101f00f14c06601f40d805b028013c09a00c8003fc1fa0f1074034019e0b0f00600240100071034014008203801800800220088003fc1f40f6070835c17c07ea403200d005702a814009e04d024f703441600af055029810c04f0170047101620940440217841a00cf06682f416a09e04e024811808a0267802f01700b204a02140e0034b4e0cc04e8133e01e008003c81d00e206e03601a00b00380185f01f808003e81d00d805b01e6f02f814e0a004f821f601840b8053828814009904b0248114018aa811004802280a004f018008002200a0047083241600a00488238118088cc05a705d028813c04101f80dc045980b4e0ba051027807402200f6602e982e80757e07f01fc0f4079037010406f550114029008802801355011400a0030013c81e20ea07483081520a2ff07e83d81dc0de05f01faf00f804001e40ec06802c00d6f80fc04001f40d806102a80d76018a0b8050026410a018dc06783341880ab0265c01e008003881b80d0050bb05b82c015e0a604700bb8181c80d40660327f83e41e20e806c035c170078e806102e01600a90530290144099049022a5c0bf05701b806e03001780a401dfc0f703f01e40ee036f305f02e016e0a604b00db31830b841b00d006102e01600a204c824812208a00c0042f80f907a82d410007d0360170079cc0d6067032018e048fc07c03901a80bc05c02d413208503a00d2000ff07c83dc1e40f107403901840b005101c2680b403e815407803801a80a4029e20ed06a033018a0c2042015409b6a8138090042013402000db560c20510278084022fc05a02000fa074036017007803801a809002955011408402a813408a00afd07d02f81760b20557903c41da0e6061028be41ae0be05c02dc14c09901b7f83e41e20e806802bc0e1e00d806a034019e0cc044021c0e0048d806803081700b005102801320920488228030010f107781fc0df7807c02000f207402b8154070037,0x18d5187f181c17b91794173116f216a616011590152c1488142413b3133612fa1263120011ce113710d3108a10000f730f100e9d0e370e050da10d550d160cc00c6a0c060ba20b4c0b030aac0a560a1709b4092a08b90870081a0802075e06ed06a4061a0582051104a1044803fc0365030c02c3027a021701c1014400a000710000))) else (if page < 24 then (if page < 23 then (0x9b02d80f205701f00e006e02600ccd816c07902b80f8070037013005ba01c20d706803241100870246602d3836c14403a011007bfc1f40ec075832815fd00b805782a4148088043c001fe0fd07c83981b80c205e02880f9880c2054828813209404902301140858802400c204d0180080022008ddc57f06102880840228802400a204f018008002200c00444012004f02680c004001100455408803c012008f03800c004000c0047f83c01c20a104c81c33012006c02e013c09a0440178080023e00b704c825c0e0056a0030008203701a80c005e020f007783a81cc0ce057013e200900278134060020008801ff41e40ed0730308145d00b505802a414c09904444410c05702780dc04c00e004001e2208602b813c04c016007002000fd00e506c034019a0c904401228010107f83c01c20c003800e0060020fd07a83c81da0e6061028a000ff07d03d81bc0af03f4441b00b804c825811008402a811004800c0040016800c003e81e408203801800836017009904b02200aa015002f402e015e0a905302901119e0c906102dc14c0a204c824811c08a043ff83b81760b0057823805ddc0be05e82bc11c02ebb05c02dc16a0a404a00d3fc1fa0e106f03601a00cd0306c02d415209904b022010a018a082d00e805501e00e006a005bc03e010007d03c81d80ae05501c4001fa0fa07c83981b80c205e02880f940060020008203501800a40414006002000fe04101b80a4041dc0ed05f02bc11c02ed605b025c12408f02b80dfc01b40ce066032c0e1f00c004001fc0f207402c010406e020f0054829c0fe07002080fef80fc07803300f207002a8107d817c0b805b82a413208701b6b834019e0c906203081440990490228091f80f804001f40f407903b01d00d805801e00e32f169c14403a011007bb81bc0cf066831813e09702770307801c3fc1e20ec07082bc1220709a02d00e805501e00e006a0058003841b80d806782800c1f00f004001e40ec07103601a00b005001c00c3a01b00d006482e01400990440214090018e806b834019a0c906102881320920450123401840af05102801240910450220021f00f005c82000f207403881b00d00580280106000fd07a037014009104702200f8010be03f010007d03c81b00b8035,0x19c4195318e2187f182617dd17871709168c162815dc156b15071487143e13c11378131412be125a121111bb114a10d910760ff80fa20f4b0ea60e420ddf0d890cff0ca90c600c0a0ba70b440ae00a6f09f1098d092908e0088a084107c4076e070a06a7061d0586053a04d704b2045c03f803a1030a028001f6017900e200640000) else (0x7e83d40f2075a0030010004101e00dc060020f907b83d41b00d4066032418c0c204402100aa04d0247f83e41ee0ef072030815e0a2b803c010007103601a00c2030008ff83e41e80e806c02e00f1e20e106c03081700b005102801320920488228030010d605f829c12e092043005b3012006c02e014009a04401800800220089a830010007902080d4060020f907883841520a004882200e00108003f41e80dc05881f2800c004001e40820350180083e018009004001e40e806802c01400820380100044011d20d4064031418408402a8127e41d00b005482981480990447c030010007903401600aa04101a80c0041f00c004001fc0f206802c010406e020bc03e010007903a0160092037014fb02f816e0b5053025806dfe0fd070837c17a09c049022afc16e04101fd7f07c0308144078f907802140f807001a0063e41e009904281f00e0034ee05b82bc11c08d0177030b803c00fe04d0248104053fa0e1068033418808c0266401a00b00500248110048014006002000bfa0f907083341920a00305c01e008003881a009e02f008f0835c1840b805a82881400990490228110018ddc5a706102880b404201d008803dd00e106c03341920880428123341920c2054828812809204502162009003881340400110047f037c1b40d606702780fdb00b8050026412808700c7f03e414208703f5c01e008003881a00a0030006e602d382c015e0a6051027811c04101f80dc05c022cc05a705f02c015e0a6051027811c04101f80dc05c022a603300fa07102a814009a0440066c033c19a0c9062022010e0488883141080550120064018008002c001e20ec074033c160070f107683501980c506102100893405a01d007803701a80900294006001e40e204101a80c0041fa0f907603841b80b503e5701c40a004f01f00c005e0260100044018008e8070836019e0c9044021c0911004800fc06002f013808002200c0044d016803f01e00e006e03501380900297807c02000f206802b8124070037aa8110048022809e030010004401800a0047c032010007903a01a00b00500248110070008b803c00f20710268124082030e106f833c17409c049022bb51c0ff41f20e106c033c19a0a0030578280132091046021c021fe0fd07c83b01cc0e406102d414407ca403200d00580280124088007,0x1a7b1a4c19e8193718d41863180d175c1706167c161815a8155e14fa144913e6138312f9127c120b11b51152112310e4108e10380fef0f890f330ea90e530def0d580ce50c820c120bbb0b650b0f0ad30a6f09c8091408a3084007cf0778071506b1064d05f7056004fd047f040103900303026c020801b2019a013700e100640000)) else (if page < 25 then (0x5802aa8248120010b00092045021810800a0030013f81f40f6066032010804401e00e002a2809402a007003001500245812c05600f006002e0069902c80e403a01b00cc0453205901c8074034019808a2809402a00d003801800af403841b00cd064830816a0a204c825c12408a0245001800b403a0108078038018008002abf8330099f80f806e82000fa07903601a00aa04902080e2980cc036014008800ba603300d8050026811004201d94044012006802800e00600290130080022008ff05802bc1520a0048822010e02e0087603ac1780bb05802901190007083701b00a003881800a2049f907883841b80990488183fc1f20e706c02e01520810388107fc1fa0e106f82f412408a8003fc1fa0ec07303701840bc05a82880f9e40f107583901840b705802bc14c0a203f810407fdc0b705802bc1540a603f810407ffe0ee07402e01600af054829811004101f80de000ff07c83c41d00d806102e016a0b005101e00e1e40ef07303901840ab0515501a807d03c81600aa04d0248052e00f004001f40e206802780c00234107c02000f2074034015c071f00f004001f40f207103401600aa05001c00c3fc1e20e807083401600af0387e83a01ca0c905a829010a064bc03e010007f03e81e40ae05501c5f01f807d03c815409a041b802000e206e0340134060011ff07e83c41de0c205e02d414409e04e024811407cff07883841bc0d806482800c1d00e106b833c19209904401238419e0c205802881400920488228110010ff07e83841b80d705002640c1fa0e1068033419208c0428133e01e00c004001e40e807103401600a004101f00e0061fe0f9074038416e09903c50018007d038810407c0380187e83e41d00e106c02e016a078ff07c83841b00cf06682800c1fe0f905c02dc152099043810407e036f605c02dc152099043810407e036f605b82d414c09602080fc06d4c08e033013806c02e013808803c00f005001a6a08003c81d80e806802c00e2e00f003f81e40e206c03400c005ffe0f1070836019e0a00305c01e008003881a009a030008de010007f03c81d00d005702a80e2f008003f81e40e806802c015c071b00b804c82501100410108046980cc06281f40e205502801340190007f83841b00cf06482800c1c0c0fe07d03d81980c9c0c0e4071036819afa0c0040010407c03c01c00c3fc1fa0e10678334140060,0x1b171ad81a7219f6199f194818f1189a1843179f172216fd1666161c15b8152014a3144d13dc1386131612c0123511911121108a0fe50f8f0f1e0ead0e490db20d4f0cec0c7b0c240bc00b1c0ab90a5609cc09690906085507ff079b073806d5065805e8058504ee048a041903c3035f02ee027d021a01a9014500f900ba00560000) else (if page < 26 then (0xf8078030010007903a01c40d005802801040700300106a03200f206102cfc030010007903b01d00aa04101e0064023f808604201f2d810c08401b6a0218108054f807802000f207403881a00b005002680e0061fa0bc05c02d413208503c81d40abf00c004001fc0f207402c015c08203c01c00c005ff80c2051024811408403e0108009fc0f807b83c81d20d603f81e6e209c02a813408201d00a0046200cf047821c0600200088030011c20d805c02dc13e09904a02222009002800c0040011005da8264110085026012004741043015c08c02f0130064022008003f903b01cc0dc068033418a0c205a828813208c044021409c04c0245a82641100850260120087800ae048020008203e01c00bc04c0200088038011e009004001c40d004d0100044011f80b504c822010a07c0260123f41780b805a82c814807903a80d2bf83c01840a203855408803c01920c205b8298144099049024011408703800c00400110060028011fa0f305c02dc16a0a404a5f41a807402e01600aa04400a7403601860880247802181080708802400e204d018008002200eafc0920450218014006bc83c010007103601a007e03c01800bc04800cfc07802000fa07903881a00aa04d0208047841be0d705d027012408abc83f00fa07902a81340837c07e03841ba0cd04581e40d8041be03f01c20dd066822810c08403c81b00837807e03e01ac0cc04001e40d004c01c00d7c018008003e81e40e206802801040700300105a82b8132088042813009002ed806182200e2051008fc03c01de0e907203200d16a0aaa09c0490073e01e00e9064030c0d1fc0f807803841b80d805002000fe07903881b80d006002b815407c038008f8030010007f03e81c40d004101800bc041fa0fa076038417807c03c81d7c81d40e906483081520a2e106c03341860880247d82ec1700b705a829812c0368083f41ea0e105a8284132095e406a033015409a0450210088014006a603300e406c03301700aa0500278134084022006002800d5f8aaa09299816807401e00e002a1e05a01d007803800ab404201d008803c01c00500180095406a02d00e805c02b011007803800ae406a03301900840220050018009150210088014006002564084022005001800933021008801400600248408402200500180095406a02100e805c02b011002800c004,0x1ac01a0f19d31949191a18eb18bc182517b5171116a1163e15da1569150614af145913db130312ad12091199113610c610870f850f2f0ecb0e8f0e600dfc0db00d180c8e0c380be10b700ae50a5a09c30960091708c108820839074706bd065a060405bb055804f4047803b90394034a03000291021401a5015b011100c7007d0000) else (0x2000f107603ac1a00c805801c00a204d0240046a810007e83e81d80e106a02f00f205502681240295407e83841ba0d403a01600aa04400a5e02d415209904a01e40ea0558003f41e20e106c03341400608003fc1e20ec06402c00c20510240046bf82d814409c01b57021810802e8003f41e20e106f0334140060fd070828013a0940428073841700b5054826412c0880428062000ec070836c1a00cd04c82300c004c8003fc1fa0f207703b01d60e6072038419c0cc05e02a814408503e013c09bc20bc05c02dc16a0a9053826411008501a0063841ae0b705a828013208800c4001fe0fa06f02f816e0a704b81fa000ff07d03b81c20dd06882f80fd900a90538210090036e105c02dc13e09904a0220031d80dc066832411604cce043021009d4c07e83841ba0cc036014009a04400670836c19e0cd0588133b01c20db067833411804cf004802000e2068028013c06002f0088030011d20d6067032018e0c2024d7f0bf03841be0cf04001e40e205702080bc045e00e106e833410c08404001e40e206802a81400820308003c01c20d806b033c1920ae050022c0f207103601800a00410187083601860880260123e010c08403c7f021810807ec804f027010a048017804401fc20c9054826412208e0440217f41c20dd05c02dc16a0a404f025012408a01a4001fe0f6074837819e0c905f02a413c09c04281fa980c906282140e205c02a81340230007f83c01c20d8067832413207003078030015c08003f81c40d004101800bc04000ebc05c02d41640a403c81d40abc20da05d02841320920457083241520990488238118088d805c028013209304478038414209904081e4083e00e105082640fc070ce057027812008f04500475c1a80d006783301920c2054826411008402a81340910007e83c01c20c906002641020790300144023fa0e106682301160710288047c019c0510268047901a80cc0628308108055002ff03e01cc0d605f02e016e0af04c821c0ec036a083500e805c02c01540880148802400a003001000440180078083fc1a00cf065031811c04ecc0430210099dc0e906f033c19a0ca064831409df80f004001f40e807103401700a003c0187e03e01c80d405e02e016a0a904c82140f2034f00570240100071034014009e02f0130080023c80d4066032018a0c202a8123b01780b0052022ebf02481140840050013e018008003e81e40d005502080c0040019,0x1b9a1b021a5d19df197c1918189a185b182c17c8177217021684159114fa1497142613b5136c130912c01291121311ca117410dd10870fed0f3c0e630e1a0deb0dbc0d590cf60c5f0bba0b490acb0a3409d1097b091808cf0879083007da07290691062e05f2058f04f80494043003cc039d032d02a3020c0175011200d6008a0000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x7e033010c08403c81540a00490208033f41e20ee0740384160070c0057024010005002080f807002f013004401c00c0047603981c20d906403181780b5047021c0f8071037812005f7a0b504302100f936077035816c0b005782a812e09203c815c0820370136002d810007f03c810406e026010005af00f805e02d415209904a02000f206802c0154071800ae048020008203e01c00bc04c020008802000f0007f83c41c80de06b830815e0a204f027012408a03f010407e037ec06102f01600a4051024810c084fd05a82a413209403c81d40abfa0e106e035c14009904302100fc0609b02d80fe07902080dc04c016f806002000fe07903401540820370105e01f00e106c0350144092045021810808003f01e40d003801bff83f41e00e106783241320700305e418a08402a809002800c0040017f41e20e9070833416a0a905102140f9f808603e001bf010e07c0027c030010007d03c81a00b005502080e0060020f1072038419a0c805a82c00f80700247c03c010007d03c81c40d005802a814006e030e807083341920c604c8220091c20de06c034019e0cd063031414008e030013b841b80d8068028010c08403f0182f80fc070837419a08003e81e40d8035be05501a808003e81d00d805b02c015408803cf107083701b00d706803200fc0600247f83c41c20dc06c035c1a0060f806002000fe07903a01a008203c01b80c3f41c20dc06a034019e09903f01800a97e07f02000fe07a03c817807c037ff07e83981c20cd06102d414407ce106c03201700b5053826411004802080840237807c02000f206802b8154070037ff07e83981c80e106683081780a203e7f83f41c20dc068033c132060bc03e018008003f81e40d005502080dc0415fc1f80c205101f2000f107703b01c20910387c83841840b705a82881320920450220082021008c001fe0f907a03a01b00b805bf883841a00cd04c824411c088aa80c805a826412a08a03401600a0049022009001800a0047f83f41f20e806c02e016e0b58003841b00d006782e814009c04902280c1c20cd054828012208e0445f418007d03c81040700300106c02dc15209904381040420118003e41b00b805b82d410c08404081c40838008003f81e40e806802c015c08203c01c00c005fc20cd05a82741334806401a00ae0550248118010005e106c02d41320960440104042011f606f03601a40c604302100ad900860420122980fd07083741920c504281c40aa04d008c401c20a104c814006001100600235810c08402b6102e014c099045021810807e02b00da200f1070826411008502800c00400110060022200f107083440a00300100044018008,0x1e571dda1d841cd31c151bd91b271aaa1a0519611888181817b5173816d41657158b151b14aa142d13fe13cf133812bb122411c1112a10ba103c0fa40f270ec40e3a0dbd0d4c0cdc0c450bd40b570af40a690a2a09d3092f08cb086807a7074406b9066305ff059c0511046d043103c0035002ed02be023301c201930116007e0000) else (0x78032018009904001f40e2068028012408804100cf803501980c005b02b810007d03881a00a00490208064019a80b6057015008203fb005002441160880085c01e00ce06602b810007103401400617007c83c01c20d8050024010007d034012406002f0087e838418809004601c40a20490087802d413209503e81e40e20550268124082030ff070833416a09e04e02400f8010ff07e838419a0bc04f027012408a03e7c838419a0b504801f0021fa0e1068031012008c0260043601780b705a82a414e0a004c8250110034d806102dc16a0a9051028013209204502200310007e83e81cc0dc06102d414407ce106682a41400910440043601520a004c824011008701b00600210007883841b00d706782800c10007f83841b80d805b028013209704902180c0016a603300fa055028013409200cff07e83d01e20e607203081780a203e55408802d413208a04401540a004d02280c00400110056e83601700b504e826412c0888b0420018009ae0cf053026411c088043fe02100f80049702b80e206d02780f806002f008ea03300d805b02c015c0aa050026811002800cf8078030010007903881a00ae055028010407c0370187e03000fa07902a81340820380180083e018008003f81e40e805802080f006e030a603300e406c03301900a004f026811008403a011007803800c0056602100b8050026811007a014006002000b410420154088035006002000bfe0f1070833415e0708003841b80d80680264082021008d2019005702a814009e04902200233813c090047821809e01186042010ffc1f20e807083601700ae05382180f00268003fc1fa0f707a03841b80d805e02800f8060c6e17c07c83841b40d806783341840ba050021810808003e81b00c005502100f2f80ff07c83841b00d0067833416a09e04e024811408003e81d00d806001e7802b812008003881b00a004f01b80bc022008ff07c83841b80d806783340c10007f83841b00cd04f82640c1c20d805a827c1320880438063f41f20ec074838416a0a904f027010e07cff07e83e41ee0e607202d410e07c8003f41f20f407603a41b80bc0548278138087f9070833416a08604201f3e41c20b5049021c0f804c0027c83841900b503e0130091840b0053024810c08402080fc06e011007fc03ac196078026812f3c18c0a604f8264110087ff07e83c41c20cf05801c3841700b5054826411008501b805c00ffe0f107083341600af0387c03200f207403401600ae055028013c09a04901c00de920f803c81d80e806802c00e2f00f803c81d80e806802a80dc033e00e106102e016a0a2050026412408a04401c00ac018a004b81e00c005701c0070037018008001c007,0x1eaf1e0b1d4d1d041cbb1c3d1b8b1b1b1a841a141997194118de185417bd174c16f6167916151570150c148f13db1378134912f312c4125311bc110b108e10040f2b0ea10e3d0df40d830d120cbc0c9a0c100b780a76098308ec0889082507c2073806c8063005da057705210497044e03f803a2032502cf021e01ba014900980000)) else (if page < 30 then (0x7c02d010007903a01a00b004101a80900297c0b805b82a413208703c81dc06d1802c00e006e02000c8050022007e406a033018a0c204302100abb00d406402e01680a704e026411008402a8120031b00b8050026411005501a8056c014008b0440042000ff07c83981c80de06102f815e0a204f027012408a03f7c03c010007903a01c40d806802c0140082035f807802000fa07903881a00b0055028010406bd00d805c0288140099045022010c0840245a0218108034bc82d00e805501e00e006a0058003f41e20ec07403901c20d906883081780b005382880f80708003f41e20ec07483841840bc05d02d41520a204f027012408a03e4001fe0fa07b03c417c0af03f57f06402781380850247c02d810007f03c81d00d004101b809802d0007903c41d00e406783341840b0053c001fa0f107603a41b80c205e02d41520a204f027012408a03e52019006802c014409e0490220022000fd078838419a0bf05e02d414009904381f00c1b00b805a828013208802a805400bd00d8064831811005502280167012008700e0040009f00e106a02e016a0a004c822010e07902c81278416a0a004c825811005902a8126000fd07883981c80e106682fc1780a004e021c0f80608003c41dc0ec07083741b20b00387883bc15c06ff305e02ec1700b505202500695c090027813407c03001780a804c020008ff021c0fc004e1050024411c0880288042000fd07c83d01da0e606c03081700b505101f00f0034fc06702b80f8071037e6022810e0550248116c0830814409e04e01080455fc1a80c205102781380548003fc1fa0f907303901b00b805a821c0f8078cc05a7064030814405a024010807402200f5c028013209604401e40b2055a6037419806c02a814009a00c002d301ba0cc03601540a004d0220033fc1b60cf066832418c08e0277f03c01de0ea07302b80fe071f205f82cc14e0920195b0288138092045021006c004aa808a043021001510048014009e03000880300100078003fc1f20ea07403601840b805a82880f155029a08a04201100480140060028011d60cd05e02c015e0a404678032018009904001f40e206802a814009204100c8017f41d80d0067833417409e04e024811808a0267883841400910470220021f407e03d81c80d405a01d007803800afd06682d41600aa05202335816c09e04b824810c037003eb030816c0a204f027012e092045021806d840b60510278138092045021806c006cc05a706d828808203f017808bc01840a204e024811407002d00e804401e00e7c035010007903a01a00b805802a8110070014,0x1d931d091c991c281bc51b211abe1a8219c3192c1895180b17dc177816ac15d3156f15231499141b134f12de123911c91166111d108610160f640ef30ec40e610dd70da80d520ca00c570c0e0bb50b5c0ac40a3709d4096308f2088f082c07e30780074106d0064505c5056f04be042703d1035402fe029b02110194012e00970000) else (0x3bc1ac0ce063830810c08402bd7f06b030814409e04e01e40ee037b8050026412c08802a80d402ba80b403e81e40ebd00e406c03501920c605102781380880438210091a80b4051027813809504382133815c07f03881beaa04401e009004501c00a002f0100066c015e0aa05302380fe071037fc03c010007903b01d00e206802800f40700309a02d007603801b80d4048014e806c033c1920c40440123c015c0900430210100071034014009e02601000468812408a04302100474c06601b00b804f0268124018005ba00a204f027004569813801cba00a204f008803d5f81240900087f037c1b40d606702780ff3607f03e41ee0e605b00f8070037013005b200d0058028013409202400a002000bac0b603f81e40ef7105a01d007803701a8090029fe0c805802a814c08e02400babf83581840a204f02700adac05a02b00e803c01c0030012b80fe07203881bc0c800a00300126412e08604201fc0f20779904b821810805601b6602d4828807402200f7c03601700b4050026411008003c81a00b005502080d4049f00b404001e40e806802b80f007003701a8090029fc0e106f82e813809204501f809dc20dc06c034019e0cd063831014006002662029013a0990440217841ae0d405c02d014009c04c822010e084f007082c01520a205002200e00510248043841520a2050022010c0840260043c01a80c8058028814008802a0146000fd07c03701a80bc05a02a414a07c03ce402e0140099044021c0f205902a81229a08402a811006a024006002000b710420110048014008802000bdc0b0055029811c08604200ba000f007083781b00ce06402801200600284001f80e106d03601ae0d4067828013807d0300157501980b403a01700aa050026812408203c01a8064029f80d40660320144092045021c10807c034014004801900a4d016807d02a810406a02400cfe03c011408604201c40d0055028013408203c01aec03501700b405002701320960440212900d606703301900b403401540a0034d405a027012a09204502100abb00d405c02d014009c04c825811008401aea02d014409e04e025412408402a7e838417809d04c8217f015c07c008803c00fa80b0050025c1180880420150021600a004e824411c0880084d016807902a81040780350120052680b403c81d008203c01a8090029ce0a9053828812408a0426b83241700a004c822010e018,0x1b621aff1a8c1a2919ed194918e618aa182a17c7173016cc167615d21589151814d914b41475144313ed136212e512a9124511e21189112610b6106010170fcb0f0d0e690df90d6f0d260c9c0c120ba20b320aa70a2a09b9095508f2086707c20711065305ef054b04ce045003ed036302f302aa026101f1019b012a00b900630000))) else (if page < 33 then (if page < 32 then (0x2200af047821c0a00300088030011e00c004001f40f207103401840820380180047e01900c004081c4091e00cc04802100e2068028013c09a04401800900280110040017f01f00f0066030012008003e01c4052019008df02bc1540a9053023805d1608401480440136c0b402080e40535f812408a0148044014009f006002d81680a90530238100071034013408203801a80a40480140088022fc0fe06b033816c0b404001c4082034e807303601ac0c9063831018408a0440218108048e606b033818e0c20450218109900b0055029811c07f03881bc0917106002d010006802080f006e03501800a404801400450018008002080f007003701980c004f5407203501980c804201980b80560220054d016807d03c80d4052014a0030016c0b405702000fa03401800a7f01c20d606402c014008804381f00f2068028012405202400a0042e208402681240480140040016900d606402d80d0050024811006c008b803c01000710340134092030f005a02000fa079038813406a02900a0047ac12408a0430212a41320890084001e20ec07402fc1780b0052028811808a0385702400dc050027810406e02f01480440180089b02d815207603480f8070037014805bc41c20d806483181520880245a021c0520258003c41c20c905e82a40e1f00c804001e40e806802c01400920440148067601700a004c82580aa03500af883941780b0054822e20090028013c05e0110060022b812006e02800f805e02600880380180088003841b00d006682fc1740a004e0248114060f106682f01600aa05202335016809c04a82100293607f032016c079024010404c0169a82400a00300088038018008d806a02e01680a20500264110087042006002ba80b8050026411008703c81640935fc1a80ba051027010a054bc82b80dc03e01800bc054026fe04302140fc006cc04902280980060026702b813c091047822810c0848003f41f00ec07203701a80bc05a01f00e95fc1840ae051027813802e8882d00e803c01c00d4048014d406602d00e805c02c01540a004f026811007003500a6402781380870240012bf044012008702800bc04000a00457f064027010e04801d4f02701200870080012bf832013c09c0438123e81d60de06e036c1a40cd02d7c02d010007903401600aa04101a809000ba809e04e021c0a8004f807a83901a80b805b82d014c09603a00db3813c09c043813800928054021008803801800a802800c004,0x1bfe1b8d1af61aad19e2194b18f518b9187d1824173216b4161015ad153d148b140d1383132c12ae11d6117210f4109010060fca0f9b0f030e6c0dee0d8b0d5c0d050c6e0c0b0bc20b5e0ad40a3c09e6099d092c08c8083107c10768070406c8067f061c0591053804d4042303da0367031b02d2028602230199015000c6007d0000) else (0xf806002d810007f03c81a008203801b80d406001600ada021c068004c005b02000fe05702080f0070037018009802dfc0f707903981ac0b6a403200f2068028012408802900cfc03c41c20dc06c03001520a0048821810808003c81c406e035014fe03e01800b404001f40f207103601a00b804101c00dc06a0300127f83e41d00e106c02e013c09704902180f0016f806002d013208003c81d00d004101c00d406002400cf883841b00c906202a4110048be83e01800b404001f40f2071034010407003701a80c0049c0c2e010007e83c01d80e106e028413209204502000f807903a81c409203501800432010806802b814009a04901a8090032008002db02c014c0a004c824410e07f02080fc06c010b883f81800b0053024410e080036013408203c01c00dc060024a003301800a90500244110087040013008203c01c00dc060010b803c01c20a9050024411008703c81c40d804902080c0021e20e106c02e01520a004c824410e0710148042e20f806002d010007903a01a008203c01c00dc06a0300127e83c41c20dc06c02a414009103880a7e41d00a9050026412e0910438043301900b0050022010e0710288123e01e20e106002a414008804382000f007102080f00700370148042e20c005c02dc1680a9053026412c08002080e006a0300148090032014b803f01e00e106602a414008804382000e206802480c0021e20d806b02a414009e04c825012408804301c4053f80b604301f0052027b9054826410c08401b6002000fe07d038814009e04902080e006e029a002a414c08b043020008203f01e00e006002efe07802e01520a304c82180e204101ff702f815e0a9053023805d5407b02d00fc07402b013808803c01c0057f03f0180081038e782c015e0aa053021c0fe071037c001e20ee074038419a0b090034014009e03801b80c005e029008802000b0007e83b01c20d006682f414209904381800997007c03c018007d03881a00a0030d8054829c14009904380a40314c07203501980c804201b00b804e0220037f030016c0b0057829813c08e03f81c40de03e0175c41800af054829811c080036010407803801b80c005c02400666021c02200d8003f41f40dc05281f2e00f006702c01540a604f024010c08404001c40d00119b03c416c0b305481d80e203e01c00dc052016f107083201800a9050826410e080038812006a029008cd819009904b821c0fe04802080e004d700a6044019809004001c40d8068028013c09a044018008002200c88033819809004381c40600200088023f01980c005a024010007102080e00680300100044011e00cc05a024010e08003881a00680290100046200cf064830816e0a6051026412408a04380c00400110040017e01e20e106e03601a00c0050021810808003c81a00c003701a80c3c41680a904001f40f207102b80dc06a02901200522c052011004da02480680290088026200ce05a02400a00340180044018008003db02d012408601a00a404f7007c03c01c20dc06c03201800a004001f40e206802400e006e0350180046e00fc07c03c01c20dc06c03201800a004001c40d004801c00c0023fe0ee070837c1600af053027010e02eb883001600af053023810006c02080f007003701800b804800c,0x25182467243823a1235822e7220f213720a01fef1f8c1ecd1dbe1d271c901bc41af81a3919a218e3186617f6178616ae15c815091465141c13d3133c12a4122711d11147110b109b10440fad0f150ea40e410db70d130c470c180bce0b1c0a8409d30955087c07fe074d06b605ea0512046e043f03f6036b03150222014900cc0000)) else (if page < 34 then (0x7402d01600a904c822010c034014809ea80d403e81d00b605802b8154089f20e807083001680b0054829013208804001e40d005502080d4052008be03f01c20dd066822810c08403c81c4083f20f105482981480990444001fe0f607883b01c20d905b82c015e07e0384d01c20d406803101680a404c822010a07902a013006a029afe0d404e02140a9fe0f107483841840be05b82bc1560a9051027012408a03f78830015e0a90530238100071034013408203801b80d405c029008c001fa0fa07a038417409e04902280f9fa0e1068033412a0850265f01f808003f81f40e406603201680aa04201e00e804401e00e002a8010107c03c41c20c003c010407803801b80c3c41c20d406802d014209904381e40ea06002a013006b4907c02d00f2074034016007803801b80d406002901200235016809904a821c0a803500aea027813808701a806402bf20f107082e015209904b822010e0780384001fa0f4076035016809504201f0029f20f107083601ac0b805b02a414c099044021c0f0070f907883841b80da06c03581700a9053028013c099044021c0f0071014f08354152099014fc02d00f207603a01a00b003c01c00d4048014a003000fe04101a80a40414107e024010007d03a01c80cc0640268108078033018009004402000e0044011ee0f207883bc1da0c20517f83c41d00e106781c3f41e20e106482a40e1fc0b604301f808203f014809e000f107083241700a905302200e1e20c205c02a412408a0440218108048f107082a413208804302100ac04e0247883841a204c0247a03841a00cf06682e016a0a404f027012808702600d3e41d00b0054828c132088880338190090026812006002000880226412e09003f81e40ee010ff07883a01c20b005782980e004101f80dfe01e20ec06c03401800a90500264128088043021010007903a01c00d004101e00a4031fc0f8060021810808003c81d00d004101e00dc061e20e1054828011008604201e00e0010fc06002d010007f03e81e409a04101a80a4028011c005b02000fe07902080f0070037018009802dae0c005b026412e08003f81e408203c01c00dc0600268003fc1e20e106e03601900b6050026412e0920430180091e20ef06f830010007f03c813c08203c01c00dc061fe0f107603a81d00e105e02e81600a404602280e1f00c005a02000f2074034010407803801b80d4060029012002000f2006c02800f00600240088030016008fc06703301900c005a026410e07902481040700340148064019ec0c805902a413208702400dbe41e80f1070836015209903c7e03841520a004401f0098010f806002d010007903a01a008203801b80d405202400a0023f01800b404001f40f206c026810407003701a80a404802200a004401800a9401a007e03801b80cc06002901200226a0f806002000f2074034010407803801b80a4048008fd07883841b80d80680264082021008ff83c41b40be05802bc14c09e04e024805dfe0f107603841920a90387883841b00d706482a41100870245f41f00c004001e40e806802080f00700370148090011ac0c2051027813809204502100ac004,0x23bf234222d121ec2161210b20731fb41f751eb71ddf1d611d0b1c321b9a1ae91a2a19c7197118e7186917b816d31697160015a914a91453140a13c1135e12ed127011f311b7110610b010320fdc0f520e390d950d180c740bdd0b2c0a6d09c90925084d07d0070506a2063f05dc051e042c03ae02fc027f01f5019f012f007d0000) else (if page < 35 then (0xe807083401920c005c026412808804282000a004802080d40520180088030011f80d806403001700b404c822010a08003a015409a04802080a40235fc1c20c8050826410a048aa03501980c804201d00dc06a03301700ac04400a9483841b00c005c02d013208804001d00aa04101a80a6a41320890247c83dc1ea0f107083601a80c9054828811008403881200532803400e0060029013004400be20e1054826410807802a0120053c20d806a02e01680a204c82581240880420150031c20c005482640920410148046f20f8060024010007903a01a00b004101c00c0052020008802000f0007f83f41e20e106c82d415208503e01c25006801c00c00520230047f83f41e20e106e830816a0b0051028413c09c04902280f8070fe07c03c01c20c906002e015209904b824810c08403c81a00b005002080a4011b00cf05c026412c08f044021c10805502200c00480200088030010005f8078030010007f03c81c40d005802801040700370187e83c41c20cd05a82c010e07c0386602aa828813809201d008803c01cfe07c03581800b505802a4138099049022010e08404001e40e806802080fc0780300027f83c417c0b0057829811c02eff07e83c41cc0e407083641840b505802880f8070f807b83c81e20ec07303901c20d606803081600a203b01c3f41e20e106683081780b005101f00e1a809c0420150009fa0f105a82a41440a004e826412408804381c4053f80f106e83681a80cc05482700e2029e106c02e015209904a0244110029008c001fe0fd07c83981c20d806102e016a0a204f027012408a03e01e3e41b00cc06402e016a0a004c822010e08403401540a004c02480a403000c0044a00d004101b80a4048008003f402e016e0af0548290111710420110052014006002000be00cd05482000e206802680a40400110046002000d004101e00dc052024010002000f28034010406e0300148098048008f806c03501900b805a828013208804201e00d0055028012404800c0040017841b40b805b82d414809c04c825012408a04400d003140060020008203c01b80bc053c20d806a02e016a0a904081e00a8041f9070835019a0b503e0153e41ae0b8053026410c08403f810407f0007f83f41f20e607083701b00c2051028012408a03e0183601a80c805c02d014009904402100d0050024811006802400c0030011e00e805c02a414808803800a404e007f007402e01520a605202200e002e888300168074034010406e0350148080011760b705782a414c08e0174001fe0fd07c03a41c20d406683081780b405101f00aa0358003f81f20e706c02e015209e04b824810c07e03c001e000ff07e83e81f20f407303841b00c205c028813c09204501f00f19c09e04e021009c004fc04502100f80048c01600ae0380100064028008003ff02100fc0048003fc1fa0f9073038419a0c2051028013209204501f00c1e009904b81c002fe00e8070836017007803a81c00aa035f005a02000fa07103401540a003c01c00d406002400a7803841800a104c82000e206802801040700300088022e20e106c03001700b4054826411008404001a00a804101a80a403001100455016809603a01700ac04401e00e002be41e20e106682a40f2029,0x24d423d522fd22a42200214e211f20611ffd1f8d1ee91e861dad1d221ccb1c001b011a1c196b18fb1888176f170c166815aa152d14f1144d13d01353127a117b111710c1105d0fd30f490ed80de60d350cd10c540bfe0b810ac209dd096008f00865080f0750069e05c5057c054004cf04a003e103a50328027701c600d300560000) else (0x1f20e106c03201800a904c822010808003c81c40900410148084023900b404382000f207603401600aa04802080a4029c20c0054826410007802080a402380084040015408804101a80a404000c0040017e01b00a9050026411008703c01040720298803a01c20d806482200aa04802280c0040011006002000bf00e807083501700a904c82100f005002401040480210088023b01c20d0067833416a0b0055029013c09c049023011404cf007403841b00b805a026412008804281d00e0055024010407003501800900420110047803a01700a905202200fe07002080ff0016808003a015408203501800a4048020002f803841b00ce06602e015209904402100fa07001800a4040011f9078038415209904201f40f00700240104052021008fc83841920a904c824410a0480148046820f00670330152092048022810007101800a404001100273035819c0c706102d010c034fd07c83dc1c80e106703341920c706102d015209904402100f804c014ec03501700b404f02701320960450220108018fd07c83841920a904c82100f80780240104052021008d041c20b805a82a4132088042815c08c02f0130044010007aa8110067033012008a03880c00400110044d01b00d406602e01680a004c82200fa04c01e00e005310070832415209904402140e205002680c00400110046703300e2051008ea03381980c705b027012e09004281500a003001480980231006a03381980ae04e024010a05402800c0052011a0821008802900a0044010005a0030015208b043021010007f03e81c40820380187f83e41d00e105c02781320970490218108078cc0490210098004f007083701b00cd06482e01520a3050026410c071030010407f3507403841b00c904c825c12408a044021c108055026012005202400a00466a0e806c032418c0880420154048014006002000b3406c02e01680a004c82200e805501e00e006a024a083f01f20f0070832016a0a904f026410a080038812007803401800a4048020008e350b803c019008003f81f40f60710320120060029fc07c83c01c20c806002d015209904282000e204101480478185c01e008003f81f40f607103200c0053f80f907803841900c005a82a413208404001d00e20410148046d385001900c0054829813c08e04001f40e204802080dc0530007e83e41e80e106c03341840b8054828813c09c04902280f8078a083c015209004001c409a0300148080023c20d806a03201700b4051026412408a044021c10804800c0054014004aaa0e106402841320920438123f018008003e81b00b805502080d4052020,0x1dc11ce91c451bd51b3e1ab419f5192a186c175316d6163f157414c3144613871324123f11a810f710380fab0ef90e470e0b0d4d0ca80c440b9f0b080acc0a01090e086907c406b70610055204c503fa0339026001d500f0008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2285 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7590+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7590 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7590 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7590 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7590 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7590 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7590 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7590 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7590 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7590 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7590 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7590 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7590 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7590 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7590 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7590 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7590 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7590 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7590 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7590 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7590 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7590 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7590 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7590 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7590 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7590 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7590 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7590 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7590 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7590 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7590 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7590 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7590 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7590 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7590 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7590 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 45, refAt (2240+i.val) < 7590 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2285) : refAt (i) < 7590 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_18 : i < 1152
  · by_cases hp0_9 : i < 576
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
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_13 : i < 832
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
        · by_cases hp13_14 : i < 896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7590, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2285) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7590, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2285
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117501c08104c078602ef08ea813ec0686020d055d80de41616039b01d480e94181a02a9052382ef40f12068d03928134c05b60a2f026781b8421a601bb02a48180c0ca20fa102a08000403c210fb03d5839da0a9301bb039181c940dc206a506098077403c2027502a082be40ae2100d0302814fe192a002901f3c003412b1027583c48469c168602f10037846a2041b11d501a180f0c22d6117506068134c09f602ef016d80e0408260cc905178133c21a6020d03c380aac04ea03e702ef819ac0b0e0cc702c4833440d1e0b9903a282dd418de0c950562819840bee0655081482b1c0d8a0ed100a4811e612ea0fb881f3c0bbc0a9a03c3086984404096603a50863829b4103e054701ea409d600b6034301e1845ac22ea0c0d010680aac1ebe11d5028f813ec05de02db002b80e0408260cc905178133c0a9a00d103708155403760b9f029f81f641a220dcf01d08386c0a72027502b681dac0eca056b04b2824bc126a047906ab805341a9203fd047081524076603e6823cc1da40ed607150378838cc18460e2d06a08098423450275870d81c5405de0bc501d0845d408260dcf03c380f0c199203430637829840f02069103e7815a4143a0b43074f81e641ae20c950191811e41c720873065b80ecc04ea0d8706a580dc20fb3078708ba833240e62072d034782e6416ea0c6f0327817bc20520fa108d58000c1a9d053f88b584754099e034301e1845d409f60a2f01c080bbc05b6020d02aa82e7c03760c0d015581e1c09b604d30209803440dc210d30352814fc02a60c1300ee807940fb20c0b03b283fcc00520b9d036881b1401f60e5100068002c1aae0d710822830cc19db02f101634302e22ea0413066480d0c0e6a078103e581f3c103a0b430415803ec1ae2037907b48035c10320fe685cec45ac23aa038101e1845d4068604fb017780b6c181a04d3010680aac099e0a2f02aa82e7c0dc201bb060981f6403ca01df00ee8054c0e2e06a503c38104c1992054d0068800a400fe006f05a1835c41f72008f00318355c01f60c27067b830cc103a0cf906d5812bc1a8d07d9838b814fc02a601e9047281a9422ea03c3020983324068604fb05178434c0e62072d015a81d141eee0379041f81f640a5e0c0b02a382e7419da06c5000183ca2173f034301e1845d4181a02ab03c38104c199210d302c08175c19ea114d03d1836ac17320b75000181c5c02a60619032e838a40be5020d88ea80d0c0786116b08ba8303409a604fb017780b6c070204130664828bc21a60fb103af81dcc041a0a6d02ef819ac0b0e0cc70305833440e8a0fc302a08325406f20dcf05638256c0a5e102904b7429b6078604b30519c0e941c71020d81e1845ac22ea034308ea813ec05de02db01c08104c0dc2055500dd8083418260a33077481b1c0c050a338869845ac22ea0381020980f0c068611d5027d80bbc05b606e102aa806ec041a0c1303d18303409a60fb103b981d7c19920a2f02a6803440d8606ed02a08466c020a073506888467401f507c784708410a0f470cf5032881b1e0e8a0dce8106c4754068603c308b5845d4181a04d3027d80bbc05b603810209828bc03c2020d02a083ba4201a107d03a283f0c1da20f2882a0c1b0c0dda0f068106c0784068603c308b5845d4181a11d502698434c1f62077103b9813ec05de02db026d80e040826054d006881b8419ea060707808366c1f8606ed0882829b40cd206190782801cc0cde107b0106812bc0ce20e2f024140e06068603c308b5845d423aa04fb05178153401a206e10869815e40b9e05cd02bb8190c070207a302a08291c0a3e02e90175829041ec20edf0325824b4192a06f100fb82d1c12660ac700f2809841876063f08808191c0376110708ca81c5402ba014d0363821e40c8211930715819320a8307a3034680e0422d610d30321815dc0af2034301e1845d423aa04fb05178133c0dc20601036181bb403fe0be7007f804141e0a0ef5017480bac1dbe0c95056281f1c0c8e07af08808103c0c7e06a508be834540a820a3283e3c1e8c0d1a116b02bb815e4068603c308ba8475409f60a2f03008434c0c8601ff037681b0c070206e105f3804141e0a0ef5017480bac1dbe0c95056282b1c22ee04cf02a6803440aaa01bb08c38441c2322007f08a0818fc02ba014d0257820040796006f00328184c0eaa0d6901ff80e2c0c8205ed069780e44223d07a381c0845ac21a6064308ea813ec068603c30068845d40dc20d8d03e38191c2202040f031f81e8c0f0e089b071182dd40e860d5d0818817b405ba00d701758134c01ee0a3f87ca8000c021e11a483d1c36340c86057702e7815e4145e00d10370818041f8606ed00ff81e8c17cd07c788b583634070210d303218475409f6034301e1845d40aaa07c70711828fc1c2e055f00fb84632147f051f00dd81554099e00d103708054c19ae118706598000c01ea064b07ca81b74089e02ab047e41f1e1b1a064302bb8173c0af20a2f006881b840c020fc3037682e7c03fe07a3808282c44230a0f0481c0c45ac21a6064302bb8173c0af2034301e1845d423aa04fb05178133c05de0c0d016d8134c09b607a3039181e24148e02a9030081b0c0dda01ff078280324015a0381032381ebc2202040f0259843dc0c7e006f0352845f40ffa0a3306fe82e94075a07e7032080e240bda02fb07dc80adc0a770ac7076f832520713064703d7822b405e20fae81c0c4754068603c308b5845d4181a04d30177813ec0f460a47030081bb40d8610d30321807fc1e0a01e1039b80aa415760789016d8189c0af20a2f02a681b840aaa01bb08c88304c095e063f05c382004079603890439819040a7607c703bc82f0c0702076d02f681ee40f560e9683d1c47540786116b08ba80d0c09f602ef016d8136c181a04d308698190c01a206e106c68243c1e5a1031015e8184c0c8a021b08ec8191c0f5e040f02598226c21ee060107e18475c0f4606ed00ff801d4088a0f05083d804140c9a1131051f4476623aa116b01e1845d423b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x745067c83ba4168e0b9f808283f72173b06e103018467c0d8606ed00ff82f9c006a056d808283c120ad70a2f02eb81e8c22d9054983708335c230e0b2f08064083622d6117501e180e0408260cc901a18475409f60a2f0267803440dc210d30177808340e52072505858291c074a05490305833440cd605870361807fc192a0ac708e44152622d6) (ReplayFast.packedGroup 1 0xcb783a2807fc074201bb02a680f0c18660d8700c2808d41e8e0d4101f08389c16720547067c8308e0e2a0b008605c153409f6034301e1803440dc202d9016d82f1409a6))))
def a0 : List (Nat × Nat) := [(262,0x1f20e106002a413208002080a4042011), (314,0x2200e806a03381980c705c02a4138097048022010a05402800c0052011), (448,0x1f20e106403001520990400104052011), (452,0x13607e83a01900af054829c0f2070024010404c016), (499,0x1550114086027804401e00a), (572,0x4802100a004f02200bc0480140088030010005), (669,0x32013c09c049022810a0480148044014009), (671,0x57e088024812008a043014009e0300088030014008), (672,0x9a02d00f205502080d4052014), (676,0x1e00c005a02a412409004001c40d004d02080a4040011), (693,0x1d00e106c03501920b805a026411008402a0130090018), (694,0x14105a01e40e804101e00d4048014), (867,0xe8070833419209904b822010e048), (977,0x3a01c20d4064826412e0880420150098048), (995,0x3c01c20dc06c03401700a90518280132086038818008203f), (1004,0xf007403841b00c905c02d415209904b824812008704001c40d004c02400c0052011), (1305,0x2000f107083701b00c904c8104042011), (1311,0xa0832013c09c04382100aa04d02400a4028011), (1334,0xf907883841b80c904c8104042011), (1486,0x66030016809204202000f20550260104052020), (1487,0x50416807d03c80d4052014), (1541,0x7c838419a0c906383001680a9050026411008403c8104052020), (1553,0xbe03f010007d03c81c40b8035), (1627,0x2f817807c83a01c20cf066832418e0a904c825c11008404001e40e205502400e006a029), (1654,0xd605782a414e09e04b824810c016)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73d0322836dc030a021b012182314226200dd08aa817b20703064300ff800e40702082281a2c017405de007908ea8034422d611750869806ec0a3e03c107e2841b4135e052d01a28181c1dd2100d07e18421420fa0d9b03a2818240d4205fd016f836dc09a2096c81a2c45ac22ea051f01e081044199202ef002e826bc074a106d07e2847540376005f03d7801e401a206e1086981bb411a601ff01a2810d41a22053d007d814a40ed20c0d04e080bf419ee0dc108988404c1a820d7101e680f1c095a0e25084441da622ea082303af81dcc218210130824414f603fe03c100dd80344048601050535808cc0a820d87026880b7c1e8e03b3061a83502086b116b08ea8147c11a606ed0177845d400ba03c104d780e941f8a005f006881b8421a6072d06cd81d1405be04d1078a815040ee60105071c8238401f60435050640d160dda02ef08b5845d400ba09af002f81ebc21a606a5029e81c5c105607cb03fd81e2c159a073503b481d940ebe0fbb041180d1405be104d0607c0ecc112d0acd837681b0c135e07af037081cb40e8a02df026883c540a82076f03b8823f6131608fb836481ea211a706c301d280f0422ea0fc5002e80bbc21a60cf508428366c0e8a0669030c80b7c09a20fb1080881dcc2116066e828fc475403760057003c8034422d606e10869815e40b72062702e7817340aee062504a68190c0c020d8d036181bb403fe051f01e283e24045607f584ad808fc04860c950053803ec125206e307c881d840eba0acc828fc475422d610d303218180403fe06ed0361836340376005f0177801e401a206e106cd8184c1b82064d02568147c0c7e10bd06bb823840c9601a7038a841ca0a3f116b002f80bbc0c0206ed003c84754037610d30321807fc0dc20d8d06cd8184c1b82064d060a81904095a06c300688416c00ba103102e7845d4187201c902f6843b40e7a0295016f813441eea0381879f81dcc117a0644803cc475401a2116b08ba81b8421a603c3027d80e040826020d046982ef411f60079033581fd40a3e0a4105e88216e1b3a0b2083fac234c0e460725047d801e40b0e034301e1845ac22ea11d5027d828bc07020413066481ca419a20c9504ac82b1c177a065503528434c0cd6078901068133c0dc2060b05f3803fc020a0b690448800ac0a820661058581a4c001604d3061980ba40bee02dd089f80b1a00f308fb046981e240e52116b08ba80f0c070204130664847540f5e04b307e2841b4074a10f7021e83f040e7607ed03fa801e40a3e085b047e401e623aa0343027d80f0c22d61175046980e0420da073b016e8136c0f1210f700378104c11f604b301d28219c1f8a053905de81c8c0d1a07250106828bc0dc20079030183e8417ce000104be8002c001a05ef0113c10840c9d0079846981ca40786038108b5845d41f8a0789087b81fb408260cc9047d80e94096607af021e82a340dfa06df0433841b40e7610c7010684754099e04fb01a1803440dc210d30607801f400f201b500dc8089c1a120d4f035280e940e4606e105f3845fc01fe026100a4800ac120a066506ec810841e190d098317817540c0e066f037682f9c020a026100538095c035210cc8607c0f0c11a611d5027d80d0c22d6117501c0841b4157602eb03c4843dc00de08fb086380834145e00d103708434c181e0d0906a7c39140c1d0d478130830ea1a1310d308ea80d0c0786116b08ba813ec145e020d046981e2421ee006f01c0841b4157602eb06078104c11f603a5025981ebc087a06df086381c8c0dc20be7087d8098400020c11848283762181f0725006881b840afe0607087881b0c17ce0c95008082f0e158e007e847dc0e040786116b0209845d411a60bbd039181a340e4a020d066480d0c23aa04fb05178133c0a9a00d103708434c0aaa01bb05e18147c14820c0b047d833540de201f705a381c54196602430130846f402ba025706198151c0ca608f900c28303c0cb50c0b80dd803440dc20153066b832cc00020dd885e1c47540376055501c080f0c22d6041308ba8234c177a0789034681c94041a0343027d828bc099e00d103708434c0a920603032883e840d8601ff0000845dc21f6007f03d582e8e00ca05ee8469c083422d6117501e180e0408260cc901a18475409f60a2f0267803440dc210d3046982e5c0bbe0cc702c4819ac0b0e0cd105cc832540cc20ac704ad82cd40d42078705c882dd401fe05f705a38223c0cfa00df006b819fc1b46061c859ac182c0dda01ff059a82f9a172f0413066481ebc220204b3083680e94087a052f05d14234e041a116b08ba80f0c07020413066480d0c23aa04fb05178153401a206e108698155403760bc30469823ec1a120b97070d8157c03ee0b47038a832cc0486026100a6822ec1aae054706198389c1b0e0c1106a042e5e23aa03810209845ac22ea03c3068480e8406ea052f05e18365411a6078700dd81554041a0343027d828bc099e00d1037082e641c4607d905ba80b6c05ba04d305cb8000c1c320c0b088b42e5e0dc2110700a683e0c0be206c50350825a4234a0975003f82e5c111d0d09846982f0c23aa01bb02aa80e040826034301e1845ac22ea04fb05178133c01a206e106888467c173207d90001846ac220e02da847dc16040bae0651047d844b40cba0c0b80a6832ca11a711d505e18147c0f0e01bb02aa8083422d6117501e180e0408260cc901a1813ec145e04cf006881b8402a60cd706098461c1966007300018403c03ba00f5088a8338c0dba081d02278256c0e6a08d3064a82e641c460b7501558445c1a120f9a85e1c475403760555010680e040826034301e1845ac22ea04fb05178133c21a6054902b582e741b9e0c0b017480bac178605730774832de0e8a11b685e1c45ac22ea11d501c080834068603c3027d828bc099e055500dd8152421a6041302b582e741b9e0c0b01758332401a206e105f38208c03ca0243013080b740e8a0cb706ab8053417860aeb06b88403c0f560d15885c81cd2196f11750209832dc1b9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d04d780d1400ae005f03d7801e423aa00d10869815e40c4e05cf02e6815dc0c4a094d03218363403fe0d9b08188184c0702008301e6804141622054100538256c0072009b064a80b7c12520f91015a825940ec20aca81e6c1b8401f61131006d817b42166064c81c0c190c03fe0d8d037681b0c135e00d10370837040c9a04ad01c080b7c057a) (ReplayFast.packedGroup 1 0x435802f80bbc19ea066f08428366c1732074507bc818640cba02df086f83ec41742076303ae81dcc020a08e101fe803ec176e10a3050640e060dda06c30177845ac22ea))))
def a1 : List (Nat × Nat) := [(60,0xf907083001520990400104052011), (275,0x1e20ef06602bc09c04c), (418,0xf107083001680a904c821010007102080a4042011), (448,0x3c41c20d806403001680a904c821010004101a80a4042011), (486,0xa003c41d00e106403001600a604001c009004101e00e006e029), (538,0x7e03c41d00e106c03501a00c906383001680a904c822010808003c815009004101e00e006a0300120084030011), (670,0x2820f807883841920c705a02a4140099044021810808003c81c40c005502080d4052018), (1018,0x19802f20c806002d0144092045021c10808003a012008203c01c00d40600240110078014004), (1069,0x7e03c01980c003e81e40e005502080e0060020), (1149,0x1d80bc058029011802b), (1150,0x4d41d80bc058029011806c01e00c004800c), (1434,0x78030016808003c81c00aa04101c00c0040005), (1483,0xf907883841b00d406482a411008403c81c0090029), (1489,0x1980ae02600a404e007), (1505,0x155025008a03400e0060029013009002200a), (1541,0xfc078030012008604001e40e204d02080a4040011), (1543,0xfd07083601ae0d0063828012e060), (1544,0x17c07e02180f206c02a8134082006), (1627,0xd806a031c1700b404f027013208a044021c108018), (1674,0x3e41d00c205802a4132092045022010c084), (1699,0x5041f807d03c815409a041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x601037681b0c23aa10d30321807fc078a005d017781ebc00f200d108ba81b840376022b077f808ec047e024302688029c01f6008d017080cfc05fa030703098390c226200b50326817b400fe04ad020e8298c003a10390364818fc0e2e09868046c45ac026e03c102e68189405ae072b04a681ca400ae11d503008434c0c8601ff006881bb40d86007901e2806ec0456023f005381b84048600fb037183d0c0a520503077f813440476057701df819140f120723034681c940e4e005b002e8017c05de07af08ba80b540836061306ad802340c7e10bd03aa81ffc16e2052d01ad8242405fe04030219810e406720d6902a98265c0c9a046903ea811640df6055702ac80f2c119e0a3682abc06ec0456026701248190c0aee064b038a82c6c1b8e055704fbc1c841d1d09978677817b4102209f7046a4242622d6061308ea803440dc2007901158090c01f606e3011d818940aee05cd03d782abc00de02f1003f817b400020d9706428193418ea04ad037e8039e13c604468046c184c049a057702e681ebc0d4a0717061c8261c039a06c9004681c24132e05ed007380bc418a1041b826c8148c016a02c7003f81d7405970cab0563404de05ae072b039181c9c00ba005f0177801e423aa116b08ba8434c026e06070300810441f8a106d01d282ef40e76035903018270405be06a501658431c0c1e0f79037881c6c1212041b00a481fee14ee06048165c180c0d4a10d3030380e040e2e0153082680ecc112e09090307404de05ae072b039181c9c00ba005f0177801e423aa116b08ba81b0c0dda0137020883f1420da0bbd039d80d64138202df0165807fc0ff610c7020d829dc058a03b3061a8322419760615031082edc0c2d0cbb806881b8411da00750854432260d0a065b033382ede1876019f038d81a94159b02630532423b60e4600d10370837041f460685032d8000421060c3a820dc431c01a206e1020d823b40c2a0621030d8188c1876018507a9829ea11db08ed033c81a140cb60acb865d82a0211db0e43006d8061401f6065306a3819da083703a50208812b4182a0c35043381de4083602c7026b80dc20ff702cb002e845ac22ea02ef016b804dc20da073b016f8270406b2041105de80e941f8a06c3039181c9c00be007908ea803440dc210d300dd80e04209a0a7701d9846ac186a089701db818540c4206a5038b82422076f01ff0376837040d0a065b0835830ea0703076703ae81de407fa089708a440b2e00ba116b08ba80bbc05ae0137083681cec05be09c1020882ef41f8a06ed036181c8c0d1a0727002d8017c00f211d5006881b8421a6062f02ea815fc0ca20619035280b2c218e066f07bc81c6c21220c7900cb8322400ce004b01c080edc07660195061a8390c0ce10381830c819a4058e107b03bc830d40ce102cb88b5845d405de005d016b804dc20da073b04e08434c0c32041105de8194405be03a507e281c8c0e4e005f003c8475401a206e100dd813640596104d01d9830d4113206710337841fc215502cb83b381d740ef2089908a480ff2026f06ed036180b5c0d1a005d002f80bbc0f5e007908ea8034422d6117503708434c0b9a057703128190c03fe0381016583034138202df017e80c1c0c2603cd00808041c048600ff0082804f40a8200a7004e804dc00ea007d00da82a040c8a088b06f281934095a0c15047680f6c1026064101fc818fc075a03ab03528068c00520fb90006817b4192e06df0465404de013601ff0312815dc0b9a06ed03618015c00b6005f006881b841b820233011581934017a016d00b5812b4182a007f04098190400020021000e818fc191e0129009b40b2e070211d508b58434c0c8601ff037680b5c0f12072b039181c940e4e0729002b8016c00ba005f017781ebc00f200d108ba81b840562073701a28150400fa0083011f80414015a00fb056581914059607fb016d40b2e059602c103098036c2262064d02f6822b41c76117d031f42b2e0f5e117500c2808c40426021b03268184c095a0c15019f8204c0c8202db0557818fc056e02f10352805240bda09fd045883ee2070311d508b58434c0c8601ff037681b0c05ae072303938015c00b6005d002f80bbc00f200d108ba81b84037604cd01a283034138202df017e8184c20b60dc10326812b4182a0641056580ae407b60e3501fc842f4187201c901c042b2e22d606ed003c84754037610d30321807fc0dc2061306e081934095a00d108ba81914209a09e90535838940486063f089880e0621da05ec81a2c07fc0c4a072b04a6815dc0b9a06ed036181c940e4e07290068845d40dc202b10154815041dfe010500c2803ec0c8a0345016d80cfc0c261093006984564158d034582bb81b0c0e4a0727006880b0405720613076f83fbc212502d7802b8017405de07af003c8475401a2116b08ba81b8421a6034501c080efc078203c503228190c0c020d8d036181bb405ae0435004181fd4159602e103fdc0cfc05fa07fa8565c0aec0e8607fb81e68184a0feb060100ff8034422ea02430082808c40a82021b03098174e067e02bb07bd410d60c0206ed00ff836340c4a062704a6815dc0b9a05cf02dc815e414d60f8903fa40b5e0c0206ed00ff803440dc202d7001c81504047e01050118803ec043a021b060f8184a07030345002e80bbc00f211d50068845ac22ea10d304d780e040c0e06010774840341f8a106d086383f0c210a107d06cd81d140c1e060903508044c0bfa02df010d800dc12da0b3281c0c0bbc22d61175002e826bc068a005f03d7801e423aa00d103708434c0d8606ed01c08104420da03a5086383324086a01ff04698174c138202df067b81dfc210e10b106a0801d41c8600db00c2803ec1b0e01070162837920eff07fb03ff83be20ba70cf9001c8208c0a82075f03b781dc404be0735061d81dfc0f060fb302e94234e074a117507e281044135e108505cc81d1405be08230415c1d8c0eba077303e5c23840ed303fd028fc3d64176d043581d2845d41f8a04110376801740869) (ReplayFast.packedGroup 3 0x5dc432410260641031f80524002606a5005d801f4036a02d50325806ac1876020f053d40b56095a07250393829fc07da04a306b6820ba0357063f0312815dc0b9a064b061d8067c0e360263064b8046c130100bb837681b0c03fe00d10370808ac0476023f01218092c00fe00a7007d800040dc60c850647831d402c601ab0107805fa011b0601037681b0c21a6064300ff819140f120725039381ebc01a2117503708390c04360a810326823140482023f01218037401ae05410053817b4056200bb005a8023405c202fd018380f32011b041d03d782ca41bea030b059e82cfc1656079703c780bfc2141001d88b5804dc0782))
def a2 : List (Nat × Nat) := [(14,0x7883841800b4054826410007102080a4042011), (70,0x7c03c41c20d606403001680a9050026410a08003c81c00b004802080dc052018), (93,0x10007f83e01ec0f107403841b20d6064030017c0b405902c01520a004f025010c08504001f80f207403801600ae055024010808203801b00d405e029013008803c01c00b0044014004), (115,0x4001fe0f207883b01d00e406803081600a2), (155,0x7883841b00c005a02a413208002080a4042011), (213,0x1f80cc06402180f2072033015c0aa050027812008202600b0038018008), (357,0x5a804e024811402900e0044014009), (362,0x7f83f41ec0f107403841b20be058028013c09404281f80e001c), (363,0x7883841800b4054826410808002080a4042011), (418,0x1f00d806403001680a9050026412a08504001e40d0055024010406a02900f0070030011), (448,0xf107083601a80d006602a414009f04b81c40c0029), (475,0xfe07e03e01980c005a02000f2071034015408203801b80d4060024), (538,0xf8064030016808404001e40d005802b815409004101c00c004801e), (655,0x1fc0df06d035819c09e), (745,0xb70548280132088043815406a015), (948,0x3f81c20dc06d03601ac0d0067028013c060), (959,0x7883b41a80c50610218108055), (997,0x1c20dc06d03601ac0d0067028013c060), (1018,0xa083e01900b4054828013208704001e40b005702a8120082029), (1021,0x1e20e806b83241680990440138090034), (1045,0xe106c03581a00ce050027412a060), (1129,0x7883841b00d406482d01520a004c821c10806002a812006a018), (1142,0xfe07e03e01980c004282000f2074034015408203c01b80a4048011), (1227,0x1f00ee070836819a0c806002f81600a6050027812809204001fc0f207402c015c09004101f80f0070030), (1275,0x1f407e03d81a80b403a019807803800a), (1381,0x7e03e010007d03c81d00ae0550268104070037), (1382,0xbe83300d805c027813408800c), (1604,0x1fc0fc06703300fc07902a8110082011), (1629,0x7f03f01f00cc06002d815208504001fc0f207402a8104078037014809002c011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8304c48095c04b60149036481ba40e1a01a90390819741916099b04cf80da419be0c7880d7c475400f2001d037082f9c048600d1086980234026e10c7033783de414d6007d008283f7401fe03a501e0845ac22ea0fc5020882e640e8a10df032e804f416d2065103ff8421c11ce0671010982a0c035e0231050d806240c3201cd819f80b72027b02ed026280b7a026f116b08ba8023407820411066480e94003a07af08ea803440dc201bb0266804dc15f205b702e3815cc201a0c95009e829dc16120603080c846c4096207fd00ee8111c039a0c38809ec434c026e0607004680f0422d611750836814b423aa01bb020883324074a0fc5000e81ebc00f200d1037081824030a0dd50307812c40ffa044700e6804f4040202d101268090c187200f5030181b74108902d183fe81ebc088e07e50304806140b6e100d02b882be4099a01bb06db808b40bfa0213019f8184415da041d0302846ec0bd2014d039183f0c20fa02bb07c981a841691013d82db84034099a01bb020881ebc01a2117503708293c04560be50368808ec029a007f0302829d421fd0137804680f0422d611750836814b4099a11d500dd81044199203a5000e801e401a206e1086981bb417ce01e50121803fc020a013d009b829dc0b0a01ff05ef815041622016b016881c9c0e4a0bbd069b83e8418d60001064a846c205a303b7086981b8422d6001d004681044074a117501e08332423aa01bb0266841b40a5a0be700f2803fc027a0079012180414026e0a7702c281504007200d1037681b0c03fe00a701198150c210a01030080813d40f5e077f085f8053405a202dd019f833dc1b6200b906a0812b4088e01cd020e8076c1c960d708168c45d40eb202c10168833dc218200bd07f9801fa076f10d30370845ac003a008d020880e9422ea03c1066484754037604cd0836814b417ce01e5007f804f400f202430082804dc14ee058502a0800e417be016b084281b0c0a9604f507e280344138202df029e80ecc177a0d37061a8225c076e061482c2c16040bae05bd032e82c24029a0651035281c5c203901378376813340a9601bb08ba80f0408220cc907e281ebc01a206e10869804dc03fe05410535808cc1622003902ed816140b7e0583037e80ba405d60f4d064a82b1c12b60bb905de8194a0dfb05bf02a5813d4078209c1016f83d4c0e8a0679082681de41869013781e083324074a058102eb816f40cd20a6b07bc819bc096207fd0223807341872065105de835dc21c607348046c00740f5e007908ea8034422d6117503708434c0c86060100ff81b0c0dda0be700808090c01fe0105013082c440a8200a70046804dc077e02e501e2819140fea0bdf01188363400fa0083010981934095a10c90409819040c7e01490349c1a941b05013783708475417ce0101012180984011a116b08698190c00620033001c803fc0dda06c300ff818940aee05cd02dc815e40f5e00790068845d405ae0645020d83634026e02df016e80bb405d202eb019f80c1c1dbe0613064a8027401360ac704ac844e400ce01b500dc808640c7e10bd03ff829fc143e064b0326837cc122e00470873408660c2606e1035282d6c005606410349843240aae064c809bc45ac1b1a06e108ea8034400f210d30321807fc17ce0243007f800e402020261004680b5c0c8a0031037681b0c0aee05b902bc81ebc0582088b015c8184c0aae064d02568086405da02eb076f83254158e0959089c8020c026d021988b58475400f210d3032181b8401a201ff05f38090c01fe0039008080984011a02d7032280b040062088b03098155c0c9a04ad004e804f4020e06c303d7845d41dea030708648204c0c82063f00a481a941b06007d0115833f402d6021882abc378c00ea0df2810cc45ac0c2610d30321801e423aa11750370818fc0d4a0219003a801f41bca0d8303268055408d304ad043b408660c7e06a50312815dc0b9a05cf0313816e40af200d10370808cc1b620219005e8193400fe04ad01ed8432400020ac701fc81904192a03ad064b82db408b30af503444106e057a02df017480bac1f2902d788698190c0f5e117500c282a0414d602310309801f401060213019f81934228e04ad009bc43241026064105b4818fa011b116b08698190c00620033001c81b0c23aa01ff02bb816e40af200790068845d40dc201bb0115829ac046603c500b581914011a0d8d005d80b7c05ba02e9017580cfc1dbe0613064a802f4178500bb838f806ec0c4a057702e68173c0c4e05b902bc803440dc202c1015c8184c043200bd003f82b1c192a0b6d076f81a2405d607530467830141176064a8046c45d4204208cc800ec1ebc00f211d50068845ac22ea06e1086980bbc00ba02d7039481c9c0e4a072b03c4804dc077e03c101e2819140c86060100ff81b0c003a008d030980cfc01760f7b02a083bfc047e00ad012f801f40106023105578084c05e2064d02f6812b4219208130320818fc029200130352800a407560a7f01e6402ee026e03c108b58475400f202ef002e80b5c077e03c5000e802340c26033f030081bb40d8610d30321807fc0c4a072b04a6817340c8a0789039281c9c0e520057002d81ebc01a21175037080b34058602b707ae824b4126600bb017f8020c080604090115808fc0486024901258099c014e00fb037182f540836075501d181ffc16e2035d022c80c5c12aa0953049a8253c125e093b04b2824f41ebe076304678251421fa064a822cc184c067204590256811a413fd04598322808740aee05cd0326833ac0dfa0c750649806b602c601ad00bf4106e0c8606250395825340b9a0725039381ca40c7e0d07079c827941ebe07a503cb82de40eda03170416826fc079b0c3b0325402ee026e03c108b58475400f202ef002e80b5c077e03c5000e802340c2602b7016180b34067e060103768434c0c8601ff0312815dc0b9a064503c481cac0e46068d039281c9c0e520057002d81ebc01a206e10557801bc17e202f1019480cc40bda0cef0326812b40175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67700b581c7c18761181065a81b7c0e26071905de8421c1b0e0ebf034780844191501af800e81b8423aa0be701308041401fe0243037681b0c011a01370863845ac22ea03c102088332420da0fc5003c8034421a6058102eb818bc0baa057f02de819a40cde0f7907ee829ac014e0075003e806d4037201af039a81a34177a073b032881a940e36) (ReplayFast.packedGroup 0 0x4230be701308090c0dda10c702088034414d60a4f0119818cc0b06))))
def a3 : List (Nat × Nat) := [(14,0x3c41c20c005a02a413208002080a4042011), (70,0x3c41c20c806002d01520990400104052011), (93,0x17c09403841ae0c804c825c12808503c81dc0e205c02a81200820330148090038011), (155,0x3c41c20c005a02a41320800388104052011), (158,0x1c20d8054826412c0940488220052011), (214,0x15606b01fc0ec05b02c015c0aa016), (215,0xf107083581800b4054826410005402080d4052011), (230,0x6c02dc15209904b0250110018), (264,0xf807883841b00d6064830015208804001e40e8070034015409004101a80cc060029011008002a004), (268,0x2200f807883a01c20c806002d815209004001e40e005502681200820290100044010007), (363,0x17808803e01e20e106c032015209904a02000f2074038015c09003801800a4040011), (486,0xbe03f019007902a8134090041), (525,0x3841b00d706402641280880438120030004), (556,0x6ef03901b40cc04d), (564,0x7f83c41c20d806b8340140060), (683,0xf806002d815208003f81e40aa04101b80a4040016), (841,0x8803c41c209904402140a004d0180080022008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110041808cc02c20d8d015783b7c04220c95030982b1c2272095880b0c147409c206c301a0845d4057a0f95016e8000c006a031d003f802ac017a10988008c1b8423aa0047000e80d0409c2116b0313845d4077e0a2f02bc8173c178202ef05f3803fc05d602e902bb80234098e051b03d7801e4002207230157835ac1dbe02110162832540c2605570563825640c9a021900afc12b4026f0813031f40046003a116b08ba81ebc16ae006f037084754008e034102708189c077e0a2f02bc8173c178202ef05f3803fc020e02eb0174815dc011a0515028b8131c0a3607870068836341aba068f015e80bd416ea0f9507c6817b40d420003064a8035c1f260cd9071e82e440a26001100878190402be10c900b08193418ee0de48046c0074068204e108b5845d4008e03bf05178131c23aa06e10869816040bae0631032182f0408220fc501d28421414ee02ef017582c2419ea065d05f3819441ad600ff00a4809d2008f001d028d81bb4068207af003c8475401a2116b08ba81b8421a6004700ff802340782041107e2841b4218e0cc905ab8143c0e8e07ed01b884324023e0bbd01578303417ce0261009b819dc18760652809bc090c01a206e100c2829ac0462007d010980edc0cb5011f86c381dfc1a8201850457833bc1ae1008d88ea8011c03fe001d02708131c068207af003c8034422d61175037081914030a008d05f382f7c048600ff003e8020c15020b57008f8184c1aba06b3035180bc4055e002b02f68356c1a7d008d8023845ac0c8a008d08ea806140c4a062704a6817340b9e05b900ff8007409c2051b037681b0c0682078703d7801e401a2117503708016c00ae011f017f8020c08120a6b011d8090c04ce00fb0285804dc1b1a02af06b5806c4096207bd02908459c1e1e064d07af8390c19de00d50309817b416f202b706668214c102101b186c6803440dc200fb02bb816e40af2064b01e6818fc1b2a0f5f00d48184c056e0edf064a82b1c12b2007f0032817b41c76064d048b8279a035306e100d4404de003a06ed08ea803440dc200790023807fc22d606450041829ac048600fb02858099c047e023b02048100c05fe008d00c28173c0c4e04e1028d80d040f5e1175009b818fc079a052108a98193404260e4306778184c1a3205ec809bc1bb401a206e1007d80b941b2a0137017080aec0c2601a98721844c40c9a0e0b02f6404de0aee05b902bc81b0c059a02b3018e802ac0dc60f91064a82b1c00fe00b5019d8184a023f004708b581914011a11d500c2816e403fe001d02708146c0dda034103c381ebc00f200d108ba81b8416ae0103039180abc1ad604d505f88047c01f6013701208099c0352064b01e6818fc217a07ff06ca8287c1ebe064d048b8390c13ce0d5b0309406a600de05cf03138146c0f5e04b103fe81ef414fe0dfd02908459c07120ba501f9814640fce0a48809bc0d0409c2117506b581354055e072303d782d5c00de02e500c2807fc0a3600d1053582a040462007d00da8184c0426051d01078356c05e2064d016a817b4095a10c90409819040c7e00130352805240355011f815780b94030a01ff02708146c068207af0068845d4048602610540808c40c260213028e8356c0c9a02d502568192c10260c3b031f4040e01a20d8d06ae82dd4150205ed0121844c2011b11d500c2807fc003a051b03d7801e401a2116b08ba81b84011a0be705ef8090c01fe0083054080b5c16ae02af06ae4023623aa018508b58173c0c4e05b902bc807fc003a04e1037681b0c068207af003c8034422ea06e10177830341b720ef5073280aac055e0b5703098363401060a81010d8388c1f2a023b011f823140006108f00554011e003a04e101a081ebc23aa116b08ba81b8421a6058102eb818c40c86057f02de819a40782041107e2841b416ae050f003781d1c0fda073501b881cec1ad60abb06068135405d202eb05f38218c21e202f1064a817cc158e11b304ac4007600f211d50068845ac22ea06e1086980074011a03c1020880e941992013708638011c0c0e05b702e3815cc0c1e0b470121809841876060303ff82c24210e0609061e81842008f008d009b8431c22d6117501e081044199203a50836800740f5e007908ea803440dc210d3036181bb417ce010101218040c01fe010501308047c210a0a7700d4807fc0a820b1104d08029c0072003300188084403620bbd01ac8094406d2007500da806e4008e04ad08438310410ce06df0762809641bb2066502fd80034088f00d700494096623020abd00d38370a008f11d5012881c940e4e007908b5845d40dc20c89065d82c94058a016b009e8011c1bb2065905ad81992008f0c3b012c818a41f42057b0023831ea06d3072503938431c01a206e10119802f411da007f0843800040dbe0dd9048283e8204a30615061d81882036303c10108807fc0dc20be70121809bc0dda10c701d28034421a60e4d03bf838cc1aae1087047384444150601af003a806d403720c3d067b802741592025104ce806c20423033f0480406c61c660cf70854826cc058a01b1063b81a2c18f501af81198378c1e8e01cd067b406a614ee03c1066480e940b0205d70317817540afe05bd0337833d40cba0b0907bc83f740d1a073b032881a940e360149012b8360c03520007000083e02023f001d03708475417ce026100828090c04de06ed036180234026e10c708b5845d407820411066483f140f5e00790068806bc03fe0541058882684014e00390019800c40422007d01b481ca40e4e0725039181e24177a03b70329819641f420a8105998047c0c2a0213019f8196c155e10c9017b80dc2076f0261007f8090c0d4a0c3b06c1819dc029201850332808c421920213034240da603fe10c701d280f0422ea0fc5020883934187602d103ff8421c11ce1111048b82a0c06d20c3d06c340da6222203c108ba81cc40e5e072d034782e640e8a02df016e80ba405d6033f07c183d4c1d420b33004d826cc03620f4a8168c16ec233d021180ff81b840421) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f010782ef4055e0d6b010883034058a02fb05f38310404c20c89065d80942041f07af01a081044143a03bf051781bb40f0e077f039a8421c0b2a0d05018f8084405ba01618853833da002311d50046807fc003a03410270845ac22ea004701df828bc0dda06c3003c803440dc2057903138173c0aee0bc1017780ba405d60be700808090c020a) (ReplayFast.packedGroup 1 0x8c034422d6117503708434c0d8606ed028d81384008e03bf0046807fc0022041107e2841b4074a10c70842829dc19920b57050e81fb40a1a))))
def a4 : List (Nat × Nat) := [(8,0x3e01e20e106002e016a0b0054826410007902080d4052011), (14,0x1e20e106002d01520990400104052011), (129,0x3e01d00c806002e01520a7052022010808003c81d00ae0550240104078029), (143,0x3f81f00f107403581a80cf06483141840c0058021810808003c81d00e005502080f0070030), (155,0x10007883a01c20c805801c0098048), (175,0xff07883a01c20c805801c0098048), (176,0x35c1800b604c825c10c08404001fc0f204101e00e0060026), (212,0x2800f8078838419a0c806002c010007903a01c00b004802080f006e029), (215,0xbc03e01b00c00548264128088043021010007f03c81d00d005502080e0040018), (216,0xbe05002500fc07c03c41c20c806002d416009904b821810007903a01c00d005802a812008203c0148090038011), (264,0x6c035c16e0a904c8250110018), (296,0xbe03f01980b603c8154082036), (360,0x660210098004), (475,0x2820fc07c03c41d00e106b026411008504001e40e807002a81340820380180080022008), (547,0x12e05701b808203701800bc04c00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd076c826fc0796082505098220418be0ac280b3c000c01a206e1032582d1c0e2a0dd501308469402ce08ba8083c040c08120403004180bfc22d60d8d02e78189c041e0011000e80d040f0e07af003c8475401a206e1032280614020e038901218099c09820515018d83754111e11530210819340c260213007280aec1462047305ec40c6e003a116b08ea801e40f5e0341010783634020602ff02018102401a20083032280e24048602670260814540f7a07fd02588041c05ca05cf0313816e40af2001103c3845d400ba0517030980aec146202e1056180aac0a3611530326833ac2132031b045f8124c0fe20ec6828dc12c408120403017f803440dc206f1007d814ac17b2033b010e811cc062609f304f1815840a3308b702504145e00ba001d08b58475400f207af01a08083c1b1a0103017f8100c081200d1004181914071202430133813040a2a07bd01208041c05ca018502e78189c0022078708ba81b8421a6021b028b8374c22a6064d006d803ec0db206d103758146405c208eb019280aec057e02b5080f8112c01860063056180c540bda078f01a78292a0a330d8d0814818fc0aee05b902bc80b34056602ab013a83e4400420c9504ad8043c12d905178258810240806008302e78189c0f5e00d1037081bc403ee00fb0898837040a5605ed03268107413e60a0701f6812820a2b064500c28173c0c4e00d103708192c079a06f100fb818fc217a00fb00d481ffc0c2602bb05ea82aa40666021d08a84130622d611d50068801e4003a020f00818020c08060409032280e2404860237011d8041c05ca0185017f836340aee05cf02dc815e40f5e11750370813340866051506ea803d4111e064b036881b5c0dd6052908a583e44192a0ac7003f800ac0982008f0185817b20a2b0103021c8152c09ea116b08ea8034400f2001d01078020c08060409032280e24048601070172806141b1a068f02e78189c0022034103c381ebc22ea06e1086980f7c0ab207bd028a8184c05760a3101708145c0a520ed5007d840a420aa06d90375809d20a2f07bd02ac81024080602ff05ec80cec0aa60473018d8395a0a2b005b08b5845d41b1a05cf02dc8041c05ca001d08ea8083c0d1e010300418034400f20403020481914071203df08a583d7c0f7a0057021c810ec086604f501218090405fe001101a081e1c0a46021b028b803ac0a2a02b3017080c9409b21022828bc18940c4e094d02e68173c0b7207af0370803ec226205290069817b4109e0b79014a820420a2b055902a5808ec1b1a057702dc815e40f5e06e1036881b5c0dd60f91064a82b1c12b6007f04b68018c0a5a010f02f6818fc17920ec90289c1e5c061d03df802b8016c04ce0243011d818940aee05cd006881b840c9606f100fb8309c0e2a0879056c81b9c191e06c503508000c130e007f0364840fa07130a6b00fb8192c0f7a03de8083c083c23aa116b0322806140206040902018020c05fe0d8d02e78189c0b720579000880074068207af003c8034422ea06e1008380e241baa064b025881ff40f7a03df01218223c08420613046080aec17aa0b1f019d8087408e60313062a8395c104a031b0672410860c9607bd03fe812c40b9e062705ee8037401ae064d02f68315413e60a1906af829a207bf064b00c28173c0c4e0a6b01168080404260e57032640e26020604090041845ac1b1a020f000e80d040f5e007908ea8034422ea06e1002e830341b360e23015980aac0c260f9506db81b140d42000304b6808ec00fe010f0031818fc0bda0dd3071d81bc403ee0dc103264041e041e11d508b581914030a010302048100c010602ff06c68173c0c4e05b902bc80044003a0341003c8034422ea06e1027a810cc086e043907118041c1baa064b03de809bc14d602430447814a407120613052f82304163e02bb01558154c08e6033b018d8269a0713064b03de8173c0c4e05b902bc82f7401ae064d02f68214418aa09f3018fc0fac0941026f83de80d040f0e020106bc834c4117e02ab04de4041e22d60d8d08ba8007409ea0e230081810e40a960083017f8083c0682007908ea8034405de005b06c8830341b36073d015980aac0c260f9507af836dc0d8a06a100018090c12da118b00878192c1aee063e8081c45ac1b1a05cf02dc815e4041e001d01a081e1c0f5e007908ea8034422ea06e105ab82dd400de0f0306ae81d1c05ea074302f68035c0206064501df836e401ee01010137803fc04c20107018f80f34096207fd053f82e9407560369840a81902063f0645031f842f40ffe0a1f0221819341d8a021504d98096607be0a0e8083c0efc0b9e062702dc815e40682117500dd813d417820e230175845c41f29010388b58007422ea07af05ab835741b1a034103c382dd40bda00d703a181cfc0e8e05b902e7815e41e06006f0107801e423aa00d103708434c030a010701728040c0dba06d9036681b5c0dd606f10325812c40ffa025908ad829fc174a063f01d680eac0c820ec1013ac18fc1b1a06250313825340aee05cd02e7816e40af2005d002d8015c05c202b3015583d7c1f220b79058c83254129e095b049d824f4128a010f0724409660bda01bb06fc83e941b6d010386c681e1c16ea05ed06ae81ebc01a2113100818090c03ee020106db8192c037604b103fe81ef414fe021981f98124a020f11d5010d845ac003a034103c3845d416ea05ed006b81ebc16ae0743017a801bc0aee020f003c803440dc20db9007b8041c048600ff05bf836dc166602dd08188388c00fa01bb03258456c055602ed07c683e4c14fe0155031f4083e0022001d01a081ebc00f211d50068845ac22ea06e10869816040bae06310321815fc0b7a03c1020883f1420da03a505ab81d1c0fda0cf505de80abc0e720357032883034228e06a5002381e9c0dba07b703dd803d41f4e00ff064a82b1c12b20bb905b4800ac001608e70046c1974084205f28023c0abc068207af0685823ac096207fd052c8112c189608b28008c0074068207af003c8004423a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9fa821bc0efc057a0d9102bb816e40af200d1037082d1c1baa0d01007f83cb41c4602ed017583e341f2a0c9503508000c1722002b032080e26053a0e4e818dc041c077e116b08ba800741b1a02bd06c88040c0812040300418173c0c4e05b902bc8083c0682078703d7801e423aa04f50266810dc08720bc1071180b7405d60f9501598059c0ab2) (ReplayFast.packedGroup 1 0x9830d63027981314000e0e5d085b411ce0c9607bd02588173c0c4e0de3032680f6c13e60e57050c8129c0402))))
def a5 : List (Nat × Nat) := [(8,0x1e20e106002a413208002080d4052011), (35,0xf807883981c80e106a03241840bc05a82a414409904602140f2034), (70,0x1e20ef06a015009c02e), (129,0x7883a01c20c806002a41320840400104052011), (131,0x7883841ac0c806002a41320840400104052011), (179,0xfc07c032018008404001e40e206802a81200820290100050022005), (263,0x1e20e106002a413208002a0104052011), (268,0x10007e83d01d80e106c834417807c), (300,0x7f03e01cc0e106c035c18c0b604b01d80be056), (311,0xfd07603981c80e106102d41520a204f026412408a03e01e40ea055), (314,0xd406603201700b5050026412c08804201b00b005702a814009004101d008402200c), (397,0x7883841900c005482641080800388104052011), (399,0x10007f83e81dc0e106e82f814207e), (436,0x110067032012004d02400bc040011), (452,0x35c19e0a604c822010e00f), (495,0x5e41f80c806002000f207103401540900410148084022006), (528,0x7c03c41cc0e407083201800b505802000f807903801a00b004802080fc06e020), (539,0x7c03841ae0c806002e016a0a604c822010e08003e81e40d00550240104052011), (569,0xbc03e01e20e607203841ae0c806002d410007c03c81a00aa04802080e006e020), (608,0x4402000f107083601ae0c805b82d41520a004c822009a04801800a4040011), (649,0x3b817c0b0057829811a02e), (652,0x4001fe0fa077038417c0ba04e024811407e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x341050e8332420da020f000881e1c21a6077f0083833e40f7a085906f54041e21a6020f008180f0422d6117508368104419920fc5000e81ebc16ae074703bf801bc0fda0341050e80e940022007908ea803440dc206f100fb8041c14ee0d57008f8431c087a0a1f06a080554168e0243007f80984187a0c3b068880d4402be0b09053083bac0eae075903ad8210c07e203bb04018116a02bf03a5006881b840e960ff306ac8369c197206db05b58248a02ab03c10177801741b2209d900b04047e020603c108b5845d41f8a001d03d78104416ae074708ea801e40682020f0836833240fda0107053b8355c03ee06f100378287401a206e100dd813d40a9604cd00a6828bc0e6a0ff3008f82d1c020200ff06314047e078202ef06c88276407660cf7061a842ba020f01f703788434c0efe07af020882874074a03c1006881b841b0e010702218287c023e0f7e8083c361c030a01f7006881b84037604f502a5814cc1baa0a6b051780dc405de0243039a83054234605948081c083c0022001d01a081e1c0f5e007908ea8034422d6117503138173c0206072301578041c077e0c0d08a38057c0c9604b103fe81ef419e2086b01928112c08aa01a906e980cac0c7e0083056180b5c000e019100aa40b5e0c9607bd078781ff4096203bf01578173c0c4e05b902bc80d040f5e117505e0835ac042202e901628184c1db2055701fa828440c9901a983258112c0f7a07fd025880efc055e05cf0313816e40af2034108ba813d40a060bc106b5808440632086d01628184c0f62049702ab80fac0c9a0a2b02504057e003a0341008180abc22d61175008380efc181a05cf0313816e4041e001103c3801e423aa00d10370807dc168e024300af806a4096207bd027f821ac064a0d6b010880c6c0896048d028480b140c260083018c8155c046607b103268156c15d101a98370845ac23aa00d1003c80074068201030157845d4020e03bf060682d1c0486020f00fb803fc02be02d7013081bc40e4605cf0313816e40af2001103d78434c079a063f085e81d540ffe0d9505b880d6c153e07b7065e806a41a020cfb0041813e416ae0443050f81f9c0c9a0215030980b0419ca03b905708139c06e501a9800e81edc22d6063f06ca81ffc02060755085e80abc22ea0341008380efc228e0c0d02bb8173c0c4e05b902bc8083c0f5e007908ea81b8417820d6b010880ba41a5e02c5030983b7c15c203c702ab832540c82064d056382b4c095a0d7506e14057e01a206e105a380984077e117500dd813d40a960559038a80844079a08bb0309842f40a8a0de306e24041e003a0103015781c8c22d605cf03138083c0022034103d7801e423aa00d108ba8434c0c8a018500d48041c0c9604b103fe81ef419e2086b02258115402be0dd3031f8341c147a032d000380cac01060ac300aac2f9402aa0d7e8195c1ef40ffa04b103d782d5c14fe0dfd0195801bc0fce09a9042980fd41cce02fa8196c192c068207bd0435811541e1e02af02e78189c0b72057903d78034422ea031b00418100c09820a6b03098090c0842088e818dc0d040f7a086b022a8112c0e4607af05ab837f400de0d6503f38214c05f5015f827a80c6a020f01a901078475422d6064500c28040c0022001d03d7801e401a211750370807dc168e0dd501218041c00fa01bb0041830f409fe03b700af819320353001d008180abc0e46116b02e78189c0b7205790107800440682078703d7801e423aa1175086980174181a0d6b00d48192c096207bd0678821ac1e1e0325022a80c6c1ba6116706838193413ca0797019580bfc0982008301968184a098307bd03fe812c406820787026040cb60c8a05b9002680cb41dba09e901638018c0eee04338188817b2065707bd03fe812c40f5e0b570772829fa0637064b01a081ef410d60455015781e1c064a0f0f067881ff40962117506b5819140b9e062702dc815e40f5e00d10869806ec09b2050305358090406360b5706ed810cc1a0e09e503cb80cac0c2604c1859d8356c1dc5032b826c819140b7207af00688148c04360b29051d8030a0637034108ba801bc1aca061300d8c086c018101a988b58475400f2001d00088083c02060645002e80d04055e1175060680c6c1ad6005b03918173c0b720787006881b840de200fb00d4812c40f7a04dd0295821ac1e1e03250225812341ebe0509042f818940c4e094d02e68173c0b720579059d8356c0656076d035c83a1413ce05ed0770819320353116b08ea801e4003a001101078040c00ba03410157845d4181a031b006881b840de200fb00fb835ac00ae005b00c281c8c0f0e07af0239806c401060b5702608184c03520a81031f8099c079904c18157818940c4e094d02e68173c0b72057901a081e1c22ea0b3b06ad8359405e207bb02f683d7c1d0a076c80d8c03440dc206f1007d811cc03ee018503128189c129a05cd02e7816e40af20a6b011d8099c036203cd036a818fc10f20d9500d481b9c1ebe061305bc844ca08e701f70378818940c4e094d02e68173c01a201bb038a829ac04ce03cd043c82b640c7e06e706ca810de1d5e0f5e818dc0614068200d101218041c0c9604b103de833c414d6023100dd8084c22ce064c8083c09840486034103d78034422ea01f7061e829ac1502064d00dd8020c0c2604ad05ab83594102607bd01e6818fa0207116b02e78189c041e0011000e80d040f0e07af003c8475401a2117506c68040c05fe0083020181024020e03bf015e83644063604370325811cc111e04c10309828c417aa0bd9052b811bc0c9a00df0629817b20983064b025880efc0b9e062702dc815e41bc60421006b8193403220f2d02f680f6c1c4602eb06f6411ce22d6001d03d78040c0812031b08ba8475400f2034101078363405fe00830083810dc1ba6063f032581ef40ffa04b101df80af41b22040302e78189c0b720579000881e1c01a206e10121803fc08e60613026080ba40a2a02eb069d83b620a2b0d8d015980aac147d04c181df845d40981) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbbd034681c940e4e0fc503d782d5c0e8e006f01d2803440dc201f7061d8336c19c20fa10635815ec00020c95008f8194c14ee036d0327846c4001a0b91050f825f40db606d303518196c058a0879056c801fc166e024f0129806d40372004108734047e03ee0c3d05358196c037610868083c040c0782116b08ba83f14003a07af020882d5c0e8e) (ReplayFast.packedGroup 1 0x20c03d401fe004106ec81964000206a505ad82ee4005606650005822bc0bf500418130803fc0486010101e0845d4068202af08a3830340822))))
def a6 : List (Nat × Nat) := [(32,0x3f01f00f107603a01c20cc064830016a0b0054826412008604282000f2055024010407803801800a4040011), (129,0x1e20e106403001520990400104052011), (131,0x1e20e106002a41320840400104052011), (216,0x13605b01e40ae03801b80c804c016), (405,0x1fa0f207883a01c80e106102d41520a204c825011008603e01c0068029), (537,0x6402f81600aa053023809002e), (539,0x33003201840a204e016809004201d008803c01c), (569,0x1f80f8070832016a09904001f40f207102b815409004101f80a403c01c), (608,0x1fa0f107483841840b705a82a414409c04c825012408a04401f0068018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39060980b7c0d8e02d0808fc07fc0dda0fc3039981cb40e6201bb01e08017405de09af037083d04181a0ef507568061410460541033b8186c0ee201e106e08304c0cf2065308cd812a4223901038044800740022007908ea8034422d6117503708434c0c02064706c68192c0d8606ed00ff806ec20de011f007a82f7c020a03c500c2815041622010303224047e0c0201ff083781bb41b1a05b908ba80bbc00be0057008f81914077e02bd06cd80b7c0c26082306e081dcc185e064c808fc061408690089800e8004423aa00d108b5845d40dc210d302c08175c0c62064302de819ac0c0e0cf5033780f04037606ed0044803d403ca00ff060981944074203cb008f819a4057a0b09018380bfc10fa015f027981314000e04bb0575800ac029a06a1032e8453405d6091880afc33d40c0e02db016e80bac21be0fb0808fc007421a6066f0008819ac0dc211d500dd803440c0e06ed0044803d403ca0c13032880f2c22d6064301d08090c00f2015f008f813cc098a000700c482bac157e014d0109836fc0cb9015f88ea8004421a6066b00dd845ac0c8603c1067a801e401a21175037080cfc060e061905cc828040cba014d00af8441c05d6000308a64047e003a10d303378475400f200110335806ec0dc200d1030381bb4011200f50121829ac17fe01e50609819441002116b032180e8401fe03c102de815fc0c6205d702c0845d40ad6040702068047c05da02e90175845341d6609bf03508000c192a08bf05c881e940f720e93032e4047e21a6116b08ba800440cd606e108ea806ec01a2060703768022401ea01e506098190c0782056b018280c0405fe001d0337801e404860a6b05ff819440796080101d0833d40bae0581048783eac176a02db030c83ec421b202bf039e80ad41402076f03b8812a402be03fd01c581ea4117e0671032e8270c20f600db01c78018c13bd00898869833d422d6064308ba80bbc00ba011f078080222023f10d308b58190c07820cf506cd8186400ba02ef08188017c0c5e063104a0824ec12960607037681b0c23aa00110335806ec003a066f02de815fc0baa05d702c08034422ea06e1018180c1c1732065d00a68057c03ba01e5007d844c41cf600db0338812a411720651081481c5c2002073d014a83ffc05be0f11056381d84023d015f83358053418260ab703288070c074203cb00aac23840ce100898869819a4003a066f08ea81b8401a200790008845ac0c8603c10335806ec0c0e06c301778017c19ea0d9b030c8022417fe005d0818818bc0c620941049d8252c0dda05bd02bf817540bae058108ba830341f5602db07d880afc0e7a02b503b181d840ee6076f03b8805540ca2056b01d0820040716030101828226411c208bf03d4819c40a3e09c3083d8036c071e006301a780c2a02ab06ed036181b8418260fed00f282b1c01f6011f864a82b3c12510089830381bb40cd6105b06e08304c0ce206510020c12a41171001d8008801e423aa00d108b581b8421a60f79037880074078200410044817040c6e0cc702ef816240b0e0cd1030583f0c192a0ac704ad81a84166a00350588825bc1b36023f008781874150206550849819cc074200830584402260082001d01e081bc421a611d507bc8004400f200d108b5845d40dc201bb038a83ff40112015505a3832cc1baa0d0101218041404c2015300ae80534023e0ee906888355c0a8203d9001c805ac035e0b01059c83502023f03c108ba8434c0e5a02bd008f82dec05d202eb0183846da02ab008908ea806ec0082001d01e081bc421a60f790008801e401a2116b08ba81b8405de005d008f83ba40d860155019f80c1c19ee0c33082d8311c1aad0155877481b0c00ba01bb0378803440dc20ef504ec8150422120cf7001084232023f03c108ba826bc21a6072d07e180af406d609cb0780840c4110e0f15018381d74055a0b9905288373c075203a70814840cc22120d2500ee840341ffd0089838a8475403760041000e80f040de210d307bc8004400f200d108b5845d40dc2008905a3832cc1baa01e501218041404c2014d00c280764046606090319817640b060d87032f81bfc0d86054105888029c0d1e0b9900b6805ac0e3e040d04ca80974020f070506454022623aa01bb002080074078206f1086983de4002200790068845ac22ea06e10177802241dd20d8703618061414d60eed07a0808ec047e0243001080cfc00fe00a70613802d419ed0089802e80bbc0e2a11d500dd80f040de210d307bc8004400f200d1037083f0c1b36103100448182420fa05fd00c2829ac0d420dc106e88090c130e061100a683f6c226206c9030281eac053209d28044c0f041b360fc3017784754037606f1086983de4002200790068845ac22ea06e1004480c1c17320107030d8197c20b60c468083c06ec0de200d103708061414d60eed011d808fc0486014d00108029c184e108f030b40226037606f1006881b841e820ef500c2844240c360021084940106003a03c103788434c23aa0f790008801e401a2116b0370818bc0baa057f03358181c19ea01bb038a81b0c0d1e106f07fe8010414d6022b033480654057a0c8703508000c020e0be700f280404020a098900ec801fc014e06c90374802240e1209988083c1b8423aa10d3030381b0c00f200d10008819ac0376106f08b5845d405de0d9b016f8186421be10928020c181c0d86066b037881b84049a023b011f8090c11de00a705978309c00420d9b003f802d40c31001d83788434c23aa0f790008801e401a2116b08ba81b840c8606010323836340d8601bb0837800740c8a03bf002082f9c020a054105888040e0072041a8020c36340c86001d032280af4077e060107bc841bc0c8e05b902bc81bc422ea02ef06cd80b7c0c260f15082d81dcc200d001d80c2810d400ae0dd48008c01e423aa00d108b5845d40dc210d303d7800740682001101078040c0782041107e2841b419920b57050e81fb40e8e010705de80abc0e72035706068451c008e07a7036e81ef40081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5fd0307836dc049a023b01398304c00fe0603003180e84079605e9047081eac0c220feb006d80d9c1c22029908168329a023f010301e08366c1f8611d500dd8017c05de0089000e8004400f200d108b5845d40dc210d30376807fc023e030700b0819dc0c36105b06e08304c0cf2004103294058603fe005d017780f04030a0a6b077f83e24049a) (ReplayFast.packedGroup 1 0x23f005d0177826bc00be0089000e8004400f200d1037083f0c1b361031008f840340c12))))
def a7 : List (Nat × Nat) := [(8,0xf107083001520990400104052011), (14,0x3841800b4054826410808003e8104052011), (32,0x7f83f41c20d80668324140060), (68,0x3841800b4054826410808002a0104052011), (129,0x3841900c005a02a41320840400104052011), (131,0xf607203781980c8042011002800c004), (143,0x3841b00d606483001680a904c822010e08404001e40e206802080a4042011), (170,0xe106e03601a80d005001f80c0054), (175,0x3841b00d405c02d013209604402100a8018)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc09015b83d7c0c0a082f04b28229c125e03d3041282544026606b700cbc04a414f1011f802e8017c05de11d500dd801ac003a072b039181a340e4a072703948004400f200d108b5845d40dc206c300ff8047c077e019700fe82ef40742035305dd80c1c06f602b107a083ab413b2117701d981504112e03fd012f80f3c1846104b06ec8083e0002007e80fec07fc0dda06c300dd803440dc2016d07d08000403fa033f084f8185203fb01ff0361803441dea09d908498185203e303bf08ba8057423560c3304da80c1c1575016d80ff806ec0dc206a506098054c0e2e01e100f483bbc0a82016d00f5c05ac02610197808f80efc23aa006b00ff81bb40d860057002d8017400be02ef00dd80074002200790068845ac22ea06e101a2808440c26105b06e08304c0c9a063f01ed821cc0952064b080281c5420d60dc8808fc1b0c00be02ef08ea806ec00d6001d039581a340e4a072703948004400f2116b08ba81b84023e03c100cb82ef40eaa03a101a982eec060e02b107a081504030a01e1012f8304c179208e3033b806be079e0c2280cbc07fc0dda06c300dd803440dc2012d03298304c03c2105b02a08186c032b033f077a404b603fe06c300dd803440dc20185053583d04049a023b019f8304c0c2a0fa1000084502023f11d50035807fc0dda06c3002b8016c00ba02ef00dd800740f12072b039181c940e4e07290008801e401a2116b08ba81b8421a605cd02bb81894129a064500c2829ac1dfe024d011d808fc0486003906098029c01f6063f037181d541e860b7101ad80d74023e064b046783d7c12ba0b79064a82b1c12b2007f08a0801bc00ca061302f680cfc1ab60bd503d582d0c195a0810808fc099c0492024d038a8310c1b8e01d9000f83304130e0089836481c241919006b800e81e240022007908ea845ac22ea06e10869819ac0c0e01bb0044819a4023e0c130035804b2023f066b00dd8181c0c86072b039281c9c0e52065103aa80e8406a60bc9058e843cc0cde065d00f0805342065006b802b8016c00ba005f01778434c01120669030381bb40d8611d50008819ac0376116b032180f04003a00790068845d40dc206a506098054c0e2e01dd00ef8079403d60985007d81b94023e066f00ca807c403fa006a80cac093403c206ed0346808ac1e0a0195015880516032e0c78808fc19ac0dc201bb06098181c0dda06c3006883de41fa2105b0158808440c31008988ea8004421a6066b00dd8181c22d60643000e81e2400f200d108ba81b84023e0c130044804b603ca0be6808fc181c0ca2075501d080d4c179210f30337808fc02070f7905354022600ae005b01778434c0c0e06ed0361847540022066b00dd845ac0c86001d003c8034422ea06e103528304c02a6071700ee8077c03ca01eb01268261401f60a6b037283de403e201fd0337801ae00d6075301548233a00d706c903528434c0c5e072b04a0824ec1296057f02ea81c8c0e4a07270394843c41ebe0c95058c82de4158e095904a4801fc0d3208e9034a801ac00ca094300148267c0be60945069e804b40e12029300a281972003b0011003c8475401a2116b08ba81b84003a0089008180f04023e025300dd8083c052a0ee9067c81b0c03fe0be705ef841bc03ca024300828062c182605410688800e4074201af06a080b5e07b60b38814ac1b8423aa00d1000880224023e02530107806ec020603c108b5845d40e5e0fc3015e80dac052a100d083e81a8405ae02ed08838405c02ba014d06e7822540c0a0307017f80d5422be0e4e816bc0074052a060f0397840340dc211d50068800440112011f01298083c0376010308b58058409e604c5080b82bac0796014d048f81812052b010303708475401a2001100448047c04a6020f01b580af41f86072d0397806ec0782007908b5845d421a601ff05f3841bc03ca0161060980ba405d60b9d08db80c1c1b9d025382e0818dc0bbe058902c383344166a0d028107c047c0112007908ea81b840376020f07748361c049f018505ef4083e23aa01bb008f8040c07820089000e8004400f200d108b5845d40dc2072f07e18083c201a0609083e8183c030a06a1012780bb4220e101700ad80574029a03cb030282e6417520db3018380d540c220de30109817f4045a02bb05a2825b2049f001d030781cbc201a0733039681cc423aa01bb008f8040c078200890008801e401a2116b08ba81b8421a6024f02fe80cfc05ea02bb048780b8c1e3204f3026281dcc0ede0549080b82bac0742080100a68225c0716060501c882d02049f01bb006881b841bc60db7030880934048604a90609803d4173a06d905fb822e2041f0733039681cbc0e6203c10376807fc17ce0bdf0837807940486010500c28062c1826023305888160c0cee065304ad80e8407960c9500da80ba405d60f4c80dac243c11c201a987a9819e2023f010301e080224002211d508b5845d405de005d04d78047c0352063706638177c0b12058706688182c1f860f0101b58272c192a030706e7800e4158e095b0814846640a8101a9808f8017400be02ef008180f040112001d0008801e423aa00d108b5845d40dc210d300dd805841dd20cf9036181bb403fe01a9019f833dc20b60dc106098350400820d1080d4c3ba403fe06ed002e8017c05de03c1060683bd413b20fb1067b81dcc1b820de680b0c06ec0782117504d781b8421a6072d07e183c042062036b04e580c1c10fa0dcf01bb83c54173211ab01d381d74055a0d2500b081504201a107d0301818141da20ff880b0c40a403c200ad060983ffc000602d0808fc040c0782116b08ba8017405de09af00448004400f211d500688047c0c6e0cc702ef816240b0e0cd10305819cc1b360c950376807fc0c3a095b077382a02023f005f01778040c07820089000e8004400f211d50068845ac22ea06e100dd8047c1dd20d87067c81b0c0dda01ff00c2829ac1f120f4101268090c067e0c13007d833dc05a200db01d080f2c1b95011f88ea806ec020603c108b5845d4023d) (ReplayFast.packedGroup 2 0x723039281c9c0e5211750304807f4177a03a101a982eec080e037b08dd80a5421d20f3b030780f3c1ef207150537829aa052b018500a981c5c18860b0d03078084c04a70c010308407f6030a03c102e2817fc0e560725039381ca40c0606a506098054c0e2e01e901268310c121a0b0d06db8183c0402021302fe81844067e09c1025480b6c0552))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x60e812ec12a4112e0c0901d38402a04ab0c130132807a403ca0717035281bc4197e019f0613804cc04ba070b012a81c7404d606e7018cc1bdc1d1d0295830080f040e56) (ReplayFast.packedGroup 0 0x4bb11410368803ec01b6061101ed80974197e))))
def a8 : List (Nat × Nat) := [(14,0x1c20c005a02a41320840400104052011), (53,0x1c20c005a02a413208002a0104052011), (68,0x6f02d00e805c02b011007803800a), (129,0x2f00f806a02d010007d03c81a00ae038), (143,0x7083001680a904c82000e204101a80a4042011), (150,0xf807803601980b405482801320920450220100079038815c0aa04101a80a4022004), (162,0x56412805400e006002a004), (176,0x3c01c20d706482d01520a004c821c10808003c81c40aa04802080a4030011), (182,0xf8078033016808003c81c40aa04d02080d4052011), (202,0xd805b82a4140099044015406a015), (203,0x18e418404f026812c08403a), (212,0x1fc0d605b01e40ee056), (215,0x2f80fc070837419a08003e81e40e2035), (218,0x3841b80d806b03401520a004c822010e07903b81800ac018), (245,0x2980cc03601640aa050026811002a00c), (248,0x1c20d706603241520a004c82140e205102400a4030011), (254,0xf807803841980c905a02a4140099044021410007903881a00c005702a80e006803000f0070030011), (263,0x12803400e00600290130090022007), (295,0x3e018008003c81a00ae05502080d4060020), (297,0xfd070833c19a0b405001f80c0034), (298,0x78033018008003e81e40ee07403881a00aa050026810407003000f007002200a), (302,0x14009404401e00e106c035c1920c005a028010007903881a00c0055028013408203801b80d00600290088030010007), (330,0xf807803841ac0d405a02a414009904282000f207103401800aa04802080e006803000f0070030011), (363,0x7f83f41c20d806b834019a060), (396,0x1f407e03d81c80d404b01d007803800a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa301e0847540376001d01a08004401a21175037082bf4145a02ed0175845340d8a0003066b8441c0ca2015d00a68373c06f6065d017f80d5406e5003f80518434c19ea006b08b58190c078211d500dd80074068207870008801e401a211750370804440ca203a106ca845340d8a06a10001800fc09e604c500c482bac029a065d05cc80d9c175202ff070880d5403f210bb027b829ac046e0231067380b4c110d0231832e80b8c0576073d030c8373417ba023080fcc1a84056602cf01b6400fe21a6001d0088819441b2a114d000181b1422d6064301d08028c19ea006b01e0815fc23aa01bb01a081e1c002200790068845d40dc20e2301ae80bb4220e014d032e82e6406ce0ba9017f80d54007e0a6b01b9842ec03f2039185ff819ba06e706a1015980b2406db097506738221a007f0003035081b140d1e06e1011d808dc0486096d003f800ac19ce00f5044780acc0d7e008f000b81bbc007e0c7081aec434c003a0d9508a68000c22d6064301d08028c19ea03c108ea806ec068200110068845d40dc208a3048780b640e7a0745030c80acc1b3e037b057580d5402b6014d08d281974165a0dcd0118c0f840ce1011180518434c19ea006b08b58190c078211d500dd80074002200790068845d40dc206a506098054c03ba01e50126832cc01ea0a6b033781b740da20bff047580acc0556114d000183ca419ae1107044880444098a08a303a282252014710d3067a801ac22d6064301e0816f40baa063102eb8160423aa01bb000e80d04002200790068845d40dc202ef002f8017400b6005706c8830341b360bc108188388c057e073d03a280acc055606190334845341ebe021b036281a84000609650497824d40146065103d180e84060a0407020680dec06aa113d04b6825ac12d20a6b003f8018c0be6023100a6819741b9a03e101f182e2c0ce209b30131c1e341edd023182de818c40bae05810819807540cde06df008fc1ef4017709bf06514028e000606a10362818640c5e063104a0824ec1296064300dd81e1c01a206e106098054c0e2e01df00f183ca4110a007f00888018c06f205f30182840040dba06eb0378803ac12aa066f006180c5419a5006b88b58434c0c8603c1000e80d040f0e001108ea845d40dc204c7003580abc11560c0d03288461c17cd006b800e81384098e06c308b58434c0c8603c102de815fc0c6205d702c08475403760011003c8034422ea06e1067a8388c00d60be708c380404048600ff032883654229a0eb303508000c192a002b003f82e44097a006f032e82ea410fa050d03348469401460a6a8035c007409c2116b08ba8434c0c8603c1067a8388c098e06ed0317818c41282093b04a5816f40baa05d708ea806ec06820011006881b8405de005b06c8830341b361031039e81d14056602ab030c845341ebe06a10001801ac0ca207d901d080c1406f6050d08d2803ec2262050b05d6839ea00d70619037681b0c0dc20c13038b8079401f611310815839ea003b0011003c8475422d611750370800740e520727039281c8c0e56006b005d8191c0b0e0cd1030580f04192a0ac704ac8047c01060bbd032a81a9404620c33033083474001a026305f380d4e01fe002c8131c45ac22ea11d5000e801ac002200bb03238182c0b0e0725039381cac0e520cd1064a82b1c00f2011f004180f04177a06550352808c418660d1d0391825640cc2000d0196801d403fe06ed03618177401a206e101778017c00ba005b002b829cc0c3a02df0886842a40cfe03db01a78029c0136026302548225c117a03a701e980f4400520e83009c825fc0252011d046480d6406f10263832a8161c0bba06e1033e82c841206019f01308098c131e0133089880d4615de06c9088140d3e0caa06a500568097c00520b2101a2c0e9c112d032d837081cec05620af707d6815020637011b05408012412f5023188ea801ac002200bb0305807fc0dda06c308b58191c078200790068845d40dc2067300c280c6c17ce02430082808c41502054104858084c0c3a0039033f82d941381031b88b5845d423aa007900088007400d600bb03238161c0e4a0727039581ca419a20c9505638047c0106060b00ff81b0c078200d1037080bbc00ba031b019f82aec15ee11c8818dc017400be02ef00358475401760011033980614003a116b032380f0422ea007902c381c940e4e072b039483344192a0ac7008f8020c177a0655035281c8c12b2060b00ff81bb401a206e1030e82a041c860237011f8099c0cfe05410590800e41bbe02df033083474138e000d069e800a2023f072303928161c0e4e072b039483344192a09590305807fc0d8603c1006881b8420de011f0339809ac0c3a0211053980ac405de0bed02a0409ae0dda06c3006881b84213d011f83708182c0d8601ff0068841bc030a0a6b05ef83bfc047602ef001c8450414e100bb8035800740e4e0011003c8475401a2116b08ba81b840376011f005d81804201a03c1005e8180c0eaa03a101a980dec1792060f065983754029a0185012ec181406c60608805ec304c02a601dd08d6402ee023e11d500dd801ac003a072b034681c940e4e07290008801e401a2116b08ba81b840d8606ed00ff82f7c17ce106f01e28061403ca010101218041404c20c13011981504014e00390019805ac03e20211005d82eec1f4206150000844e2017701bb039281c9c01a206e102bb802ec0c2602df005e80ba405d6053b003f407c60e560725039381ca40c8a0bbb03294047e23aa01bb0035800740e560723039281c9c0e520011003c8034422d6117503708434c05de005f002e8016c00ae011f057c818040ae2100d064a80f0412b2029505398402403e20bbd01d080d4c060e037b058e80b6c06da03b3030280b14112e014d00068183c12f2103280f8c047c22d611750177801740c0210d303708475401a2007900088007400d601bb002f8016c00ae02950539817f40e46072502b881c9c15f20c9504ac80f04201a060300f881a94182601dd00ef8079404b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd03de82b1c1e1e006b887883252007f006b08b58434c0c8603c108ea806ec003a034103c38004400f200d108ba81b8419ea00a3001f819a406d6011102628001c19ae0aeb032880574029a0d9506e780dec0cba114d017f80d541c9e03d9036281a841c2201f906738285c21760237027c813dc0465011188b58434c0c860cf5001f819a406d6) (ReplayFast.packedGroup 1 0x7f034103c38004422d6117503708434c0b02064302bf816f40782003f039180abc11560c0d08a3819441816))))
def a9 : List (Nat × Nat) := [(14,0xe106002d01520990400104052011), (31,0xe106002d415209904001e40e206802a0104052011), (53,0xaaa0d404e024810a054), (93,0x3f41d80e607203841840bc051027813809204501f00f2075), (94,0x3c01c20c9054826411008504001c40d004d0180080022008), (143,0x3f41d80e607203841840b5051027813809204501f00f2075), (248,0x3581520940428158098048), (302,0x1920c705a015809c034), (305,0x5d82c015e0a604701fc0e206f), (309,0xf806002d010007903a01a008203701a80a4010007), (397,0x1f008604001e40e805702a813c0700370130038010007), (406,0x3a01c20c905a026412a08804281e40aa050024010406a0290088038018008), (418,0x7e83841bc0d80648280122060), (423,0x26a0f007083781b00cc06482800f207003001540a0041018004401c008), (424,0xa603300fa06c028013c09a04b01d00b805602200f007001800a), (425,0xa081400600200088038018008), (438,0x67831814c096044021c10804401800900400140088030010005), (441,0xcf06302d414c0a104c825411008704201100600240100044010005), (456,0x1ea0d403e01e40ea054)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7330398806141c8e0c4300758455c1b760e4c80dac06ec0d8a0ddd0794829ac04661033033b80f2c0369016783528059a01ab0733039681cc4037600d10370840a402ce02d10329818a4127e061503628252c1b6e00d506ee8391c0313015d044a4059e03760c1301268038c02230ea106db8420201c7010f089e403560ba200d7006e82b3c0bde078d07fa40286007e11d500dd8007406820011003c8034422d611750370815e40b72057706c68028401aa0ac7064a824a4015602eb06ca80aac0f760add0796835e402a60cfe806ac028422d60d8d02bb816e40af2003f08ea806ec003a034103c38004400f200d103708035401c6063f06ca802ac192a095b03628062402ba014d03208044405d2016700ff808042175016788b583634014200d502bc815dc0b72001d03708475401a200790008806ec007e00e3031f8365401560c9504ad81b14022202e500c4805340c82015d00ad81a840682117500b380f2c1b66064d06f1808c40c260d5d048d80aec168a01fa80b3c06ec01a206e103258059c0de2071505a38375404c201f980b58095a0223116b03708475401a200790008800740376003f0071818fc068211750796837540c9607bd06bc804420313116b03708475401a200790008800740376003f06c68028401aa00e3031f845d415d6110700c481cf41b3d00e381a0845d41826015300f280934220e00f5079681b741be100d58050845ac1b1a057702dc815e4007e11d500dd80074068207870008801e401a21175037080acc055600d5089d802ac192a095b036281a8402ce00e301e58441c02b6015d00a6819041b66064d06f18184c1aba0231048d8191403f601850109807fc03f2022c8118c0a64053a0d3302f6407ee0c9a0de306ae8184c0af2057702dc8363401560c9504ad80d040f0e064500c2829ac17be01f981268090c1bba0a310118402ae015606ad07c84038e22d606e108ea8034403760079001f80284003a034106c6845d41e5a0dd503258004401aa03cb040081ef4227602ab0159816e40af207870088808041a6208bf04e781ed4101a064d06f18184c1aba02bb00c48056c02ba014d03208247c171606450109808b4049a02370121803d4111e0231036b8038c01ca0ddd067380b9c1f290189800e80d0422d60d8d08ba800fc23aa0f2d00508173c0c4e05b902bc806ec00220079006881b8415d601f9026282f02022301bb006881b8419fe022b05278056c029a024d011d808dc048606d9036b8190400fe088f00ec8300419ce006f0048819340bda00e500e38410201ab02ab0159836340aee05b902bc81b840c7e102906098054c03ba0ce900558325412b60e55089e4028622d60d8d02bb816e40af2003f08ea806ec003a03410008801e401a21175037080bbc00b60f2d005080084158e0c43064a8192c125207bd00558365405560add06bc833ca0157062502e68173c0c4e00ab07c64028e0d6200a28050c45ac0b72001d01a0815e40c4e005d02e7845d405de0bc103228015c00b60d8d034781894129a05cd001f84754037607870008801e401a206e1005080b8405760743015f81cf4056a061306db8086c049a023b01208090c07be0c1303de818fc11aa0f5f07ca825940d8a092f003f824d400c605ed03d582ebc01f600c3037681bac064a031504aa4028600b6116b06c6818940aee05cd02e78189c0b720579000e80aac014206c504ad83e54192a00ab83b383e4412ba06b104b18028e128a092f049e824d41276094f049c4028622d6117508ea801e40022001d01a0800fc0b7205790313801740b9e02ef05e0836341e5a00ab01668434c0dc200d100dd81914022201f900a681904003e015d00c48016c05560f5f01598015c00be057703c38028c03ee0201032581ef410020c010698822fc0c9a080d0109808b4049a023b01398090c00fe006f0050807ec04620ddd04ad832541f2206eb006a803ea03f7006f032681494064e00630564817b4038e07ab014c80c2a0143006f040681ed40c4a062704a6817340b9e05b90309821b400c600a10283817b416f20489048a82d0a0147116b08ba8475400f20011000e80d04007e05b902bc8189c00ba05cf017782f041b1a0f2d005580b3421a606e10068806ec0c8a011100fc805340c82001f00ae80624055602b3002f81a3c0aee07870535809340476023f012180f7c00fe03cb0600801bc0c9a02130051807ec0c260a3101188377412b60c9507c881bac01aa08c48118c184c0c9a03cb04008173c0c4e05b902bc80d040f0e0bc901c682ae40f36037d0557833ac21320b1f018982f540eda00fb014b81b641fca01d880fdc1b8401a201bb011d801fc00de024d06c6815dc0b72057906e08018c0db206eb02f6807641f2207ab014c832541fca095b06ee82ae20147006f006881b840dda031d0051823140c26050b019d407e60c8a01bb006881b841886064b03de82004079601f9036a82c34121a021301008044a03f306e10068806ec1886064b01e5820040f7a064500c4836340d1e062502e6807e4040201ef00fd8273c0c9a021308ae808b4161a0d5d0126808ec0e220ab7003f81c0c038a102e80fcc192c0c8a05cf0313806ec0f0e00d10370829ac121a0c2b0126808ec046e06db055b801fc00de009102f683ffc1686088703f082a84082a0dbb01cc810bc0fae0a0d05e682f2203130c1300a981c5c04ca0c43058682434079a0213010081ef4100203cb0089c273c0c99011181a08363422ea0f2d031f840a418260153038b80794049a0b0d013a836dc043a06eb030982c7c17aa00fa8055c45ac0b72001d01a0815e40c4e005d02e7845d405de0bc103228016c00be0d8d034781894129a05cd001f8475403760011003c803440dc20db906c8830341b360e23039e80acc0556061307ca83d7c1b6e06c503508000c049a023b04b680f7c1826007f0089818fc00c6080101e5817b40f560baf072380574029a089701c6823840c82038f04ef4028e0dda01ff07f0802aa007f11d500dd800fc0039) (ReplayFast.packedGroup 2 0x1c700e28030c1b7a06d104c98277c0ade072107a4407ee0d8a0ddc80dac29ac0466065f07a98373407c206788075c45ac23aa00790008800fc014203c108ba8017405de09af000e80d04181a02b301558016c1ebe0d9b0780840c41c460d91039e81d1401aa03a101bd80d541b9e0407018281ccc0e5a0731002f806ec01a206e100da83a842102))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd501d080dec06aa0dcf020680c14057e068f039681cc400be01bb006881b8401d6014d00da809cc048201fb075083e0c1b9a03e101f183afc13660215006d83704039e) (ReplayFast.packedGroup 0 0x1d7))))
def a10 : List (Nat × Nat) := [(31,0x1c20c0054826410007102a0104052011), (80,0x3841900c005482641080800388104052011), (81,0x174c1b40c8061012008403b), (85,0x57f064027010e048), (106,0x2d383e01e00d806b03301920c606002d81520a604f027012408e043821010007903881540900410148050022008), (113,0x171042015409a02900a0030010005), (117,0x169c1f00f007083601ac0c9063030016c0a9053028013c09c04c825c12408e044021c10808003c81d00e2055024010405202100a0044018008), (136,0x17807c03581840b6051027813809204502101000790340154070004), (137,0xfd07a03b01b80c805e01f80f8048), (179,0x1f00f006b030816c0a204f027012408a04202000f207102a81340700300148050022008), (196,0xd806483181880a90388144090011), (218,0x5e01f00e106c03581a00cd063031416c0a004702000f2074034018009c038), (252,0x2f80fc04001f40e806c02c8154078015), (253,0x17906282100aa02900a0030010005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f100368252c0f560bae80bac0a74053605f080b1c1a74030a068f015f81cf40e8a0017044a801c41922035500b14010e0e66072d039781cc4003e00a101e0800fc23aa01bb000e80d04002200790068845ac22ea06e108698073c0742031505758056c029a0043015e80dac15fa0b0907568340409de02ff02038103410fa04bb00b9805d4077a03fd027681f1412490175839981cb40e5e073101ee80f6401d6066480b9c293c045606d7011b800aa0087001f08ea803440dc2001100dd845ac22ea001d005080f04039e03150575805341b2a0733039681cbc0e62003f00b9807dc04020043032f819dc1732036703de8200405fe040702068384400a709bf045f4010e007e11d500ba8007c01a206e10008806ec22d61175000e80284078201cf018a82bac029a068f01a0801e4064e02e3045180acc066a024d011c808ec046e024300298459401ea088f00228010c0db206d1036b8076400fe002b0048801bc0e06031c819ac0074014203c108b5845d423aa00d1003c806ec007e01cf01938228c02ea01f7000f81b840022031505758053402b60d9501d081cb40e5e034106db808b40426021d019d80bd417b20335027281ec41f6a00f7007f80d1c112e04a9079e40d1e0e66072d039781cc4222a1015033240cee0c2e062106008188a064f01f701d081ccc0e5a072f039880f0406821175015d80ad40e8a0c6f044a8101c081a00eb088a818840d420ed300fd836da062b04c505298367a02e7001d00e783654014203a1039981cb40e5e0731000f80f04007e11d500dd80d04002200790068845ac22ea06e1018a8056c029a0173032f82e6406ce0ba9017f8384406aa1081036281a841da6097500fd8339c140601b480b9c1b8422d6117508ea8034400f20011000e80d040376003f000f8073c062a014d034780284078210d300c2829ac149e024d011c808ec046e024301248092c0db206d1036b81bac0dde01d908b2801fc111e006f03818024402e602e3045180acc098a00530015801140d7a031d834e812ec1835017380c280e840d1e03c108ba80afc0e7a074506cf8225400560355034e81afc002e007106488058e00da0163010d805cc02ff06f500bf40c5615d60cff06cf81cf41d5901cf800f802840782003f08ea806ec003a03410008801e401a2116b08ba81b8421a6030b026282734039d030b83998335c15d602d100ae846ac1732036702068346c112901cf839981cb40e5e073101e080d040f0e1175086981eb4098a03a708a38130c1c460e650451840c40556074505578059c112a040d068d80b42003f00a101e0800fc23aa01bb000e80d040f0e0011003c8034422d6117503708434c05de005f002e8016c00ae0d910606826bc0556001f00e78403c00420215064f80e841a92073505308238404ea10430166830ac19ee01850169c29cc1b0d021586888085418260d870126806141b6e0a6b01168310c19ee0201013a83d1c19f20297815b808c6062600d506a04073e003e001d01a0802840782116b08ba830340556005d0177826bc1b22005f001f8475403760011003c803440dc210d300e780e84052e02d306c380b0419ee02e70118805d4059902e783a681d2c0ed603a100a680b3c1aae0cf9079180d8c1a2604b88169c0a5c014201cf01d08007c0782116b08ba8017405de09af000e8364400be003f08ea806ec06820011003c80344030a02310167833e411c60715065c807dc04cf0267053540b3e0e920d1e814bc0284039e03a101e0845ac22ea0c9f000f8007406820c0d01558017405de09af06c88017c007e11d500dd81e1c00220079006881b840e6a0a6103c1809d4052e02c1015c833dc059a015300a68355c137209b5048f80c14070e038508e540b361a9208e106a083d1c1eda0dc0814bc4754003a078701a0800fc003e00a101e0845ac22ea01cf064f8298404ea005d0177826bc0e6a03a1060680aac1b22005f00dd8004400f200d106c38061414d602310139c09cc029a0d56813ac07dc1bee0d308139c361c0ad20e9f064a81a440f06078101398099c04aa08e306d980ff420860d4103bc80f5c17160d4b06538071c1ae207ab07b782044068e0b29067b40956079610f88118c0e84078201bb03708352411c2116080e7c007c003a0341005080f0422d61175060680aac0566005d0177826bc1b220057002d8017c007e11d500dd81e1c00220079006881b8421a60d1103528304c02a601dd00718073c1b0e021503a581d240aea0e510696800a4001a0d5701cd8348a042b02c1067b834441826024d00a980f04042a01f700ba833e422ba07bd06f081e141a61021587e780b0419ee02b906888304c049a071700a980f04110a0f47010f835041bc203db03e7815a404aa0cf90254820bc18120b4b025382d741aad01cf801f80074068200a101e0845ac22ea0c0d015981a940dc2001108ea806ec182600e301268077402a6001f01558017405de09af06c88017c0f0e00790068806141b6e0a6b06218458419ee0201067c80adc0f7a04a906988302406260d57006a81d2c0e920e51069683a7201ab04a90417843aa003f001d01a0802840782116b08ba830340556005d0177826bc00be003f08ea806ec00220079006881b840e62072d03998366c1e020e23000f8000c00420ea10840806141b6e0c4308ae809341c9a0ebf0609812a4117202d0800fc02840782116b08ba800741b220745039e801741c4602ef081880d041e020d9b039981cb40e62005b060680aac1ebe02b304d7800fc23aa01bb0008801e401a200d501d08373c06f6040702068007c03ee00eb06eb819dc0c420db70350807ea01d701f70400809ba003f005d08b5845d4014203c1000e8388c068202ef078081ccc0e5a0731060680aac135e003f08ea806ec00220079006881b8401d606db034d81a84003e090d04ad806141e9a0c948075c45ac23aa00790008800fc014203c108ba8017405de09af000e80d04181a02b301558016c1ebe0d9b0780840c41c460d91039e81d1401d5) (ReplayFast.packedGroup 2 0x37308e9801b4168a036c8036c197c06ce0733039681cbc0e62034103c380aec0e7a061b06f1819e412220ea70211834bc194207b707614005e0e66068f0398806ec01a2117503708061414d60a4f00b9808ec04860249012581b640da206eb037781a7422ca088f056d801fc1ebe06bf0048801bc0e06016300ba8221c002e036700388251c0c56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1100dd8010c220e014d0869845ac22ea003f005080f04003e02ed018580bac05d20733039681cbc0e62001d01a0801e40cbe108105cc80d9c175206c5035080bfc06aa) (ReplayFast.packedGroup 0 0x36c475401a2))))
def a11 : List (Nat × Nat) := [(11,0x7c03c01b00d606a034019a0c906002a413c09c04c824010e08003c81d00e205702a81380900410148080022008), (15,0x3841800a904c821010007102080a4042011), (33,0xe106002a4140099043821010007102080a4022008), (41,0x1fa0f407603981c80e106102f014409e04e024811407c), (54,0x3841ac0c0054826410e08404001c40ac04101800a4022008), (106,0x1fe0fd07a038417409e04e024811407c), (117,0x7e83981c80e1066830816a0a9051027813209204501e40ea055), (185,0x3e018009004001e40e806802c0104070030010004401c008), (186,0x8f043813805c00f), (191,0x15606b01d80ba05b02c015c0a4016), (266,0x3e01e00e106a03301920c005c02d41480a004e026412e092045021810808003c81c40d006002a81400820380180078038011), (280,0x1fa0f407082dc16a0b304f027012408a04302100fc07c), (298,0x2f80e106e833411408604201e40e2041), (307,0xbe83e010007903a01a00ae038), (313,0x2f20f807803841b00d606803341800b8054828c14009c04c825c12408a043021010007903881a00c00550288104070011), (314,0xb805a82c814808604201e40ea055), (331,0x3f41e80e105b82d416609c04c825c12408a04302100fc07c), (358,0x7c03c01c20d806803341800a004c825c10c08404001e40e807103401800aa05002080e006e030), (359,0x3f41c20cd04581c40a2011), (361,0x1920b7054828013208804302100ac018), (371,0x7c03c01c20d806b835019a0c9060028013808b043021010007103001540a2011), (389,0x3c01c20d806a03301920c0054824011008704202000e206802a81200820380180080022008), (394,0x70836019a0b50548280132091044021c052011), (403,0x1f00e1066832416a0a9050026412e08704202000f2075034015c0aa04801c00a4022008), (413,0xe106682d814007e03e018009c036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x341064f8298404ea0215017480bb4145e07350039832cc1a920cff067c8062c0f7a00f707b381eac10420231028880f64118e0323064d80ffa046307ab03c181e041c6a102500ee80794004e088f00098274c208500f780c58061407821175064f81cd40f9e078101d0806ec06820787006881b8421a60d5704dc826d4060a00f6810ac358c11460cf706f18350407b6021500ad8225c046208e0810ac33fc031602cc8021c0074068200a101e0845ac22ea00190003828bc201e000300008005c1c66001f001f8475403760011006881b841a2206a506098054c0e2e01dd00f2807a4196600f50447833e40dba06eb03778010c05da02e901758338c109a0c7d04af8258412620937010a81724136e0c8f01cd8066411420d56810ac2a9c14c2073504ab81e0c2086048501a5820b2008706e108ea80344003e001100dd8005c1a220c1300f2803d40dde088f01268077402a6001d01a0802840782116b08ba80064000e0a2f0807801b4007e0787003c8434c1ac609eb0451833dc05560de3006c8035c1bc2021506b881e040b9604c903d5838541989001980368005c003e00a101e0800fc23aa01bb000e80d040f0e0011003c8034422d6117503708434c0086001901768441c19ae015b00ae80534195e0d1106ab826e4136a036301ec80bfc060a0407012a803dc0e96027383a680e5204ab075903ad80ef201ef0a61013a8355c07b2036307e781cd40f06024b067c803dc1ba9024b86ab80f2c1b660e8d06a080e0c072a016581cb80a841d4900f7839a81f4c1aae03d901b180f0419f206f1038a82d1c053602430130808cc04aa025b012b80ffc04d20165025c83614085a0893068780df40761001980368005c003e00a101e0800fc23aa01bb000e80d04002200790068845ac22ea06e10869834ac00320c9f06ca803dc0e960d9f05758056c05cd00f7839a803dc02b6014d06ab8247c07960231812a8367419f100f7865982bac19f207ad03de820d200db0017000f802840782003f08ea806ec003a034103c38004400f200d108b5845d40dc20d8700c282f7c1baa0cf903de82164008600070807801b405d202eb007b835141a220a61039a80c9404ea032305358326c048608a90447820c4208500f780c282f7c1baa0cf903de8216418260153038b8093419fe0b0d06db8080404ea02130118833da00db0d8700c282f7c0f0e034106ea833e40f7a085901e0845d405b208a30155801b41a8a0d11053081cd4074202750535833fc02b602728036c061417be0dd5067c81ef410b20c1300a981c5c049a0cff0586836dc04020275010980a5c19ed004388ea806ec0dc20079000f800fc030a0bdf000e81e1c0682001700688375419f207bd042c802840782001108b5845d4008602ed08838335c02b6015d00a6832bc1a220d5701e580b3c1b660a61039a8410c04ea0c45007b4010e23aa01bb0370801e4003e003f00c282f7c003a078701a08005c01a20dd5067c81ef410b200a101e08004422d61175000c8327c0742113b040080f2c1ab20a61039a809d414d60cff01218056c0f8e088e800cc005c003e00a101e0800fc23aa01bb000e80d040f0e0011003c8034422d6117503708434c1a2206a506098054c19ae01dd00f2800b40f5a04c902628451c0986088f000c81afc15a208a30155833a40e920214800bc007c014203c1001f847540376001d01a08004400f200d108b5845d40dc20731039781cb40e66001700038000c1c460043057e828b405da02eb003680e8416120163020380b2403ee0341057e80bac22ea03c1071181cc40e5e072d0399828b40742016305848101c05920cb300a683e0c07b20b4701218092c030a02330185c285c042f0217010f811c4155502c98175839340f7a080101e5826fc066a04948125c375404960cfe8036c000c0e66072d039781cc422ea10d308cf8304c02a60a1500ee80e6c198a0ce307c182b1c102a0015064a821f405e60f9a8021c45ac22ea00a101e080074002e000707118000c0e66072d039781cc4003e003f08ea806ec00220079006881b84008602ed017584204030a0dd50726801b405a203a104008058c04960cff01378101c06de0dce8125c45d4078203a100b1839340796080103de80bac1c460733039681cbc0e62015b00a683e0c17320db3020383afc137e0de3024a822a41d420c9b052f401b60dc200d100dd806141baa0e4d03de81cb40e5e073106098054c0e2e11870126833fc161a088f06db835e4043a0ea1016480bd418390043871181ccc0e5a072f039880d04176a0e65015583a8421020de306db806141d7e024d012183754182600f5072680b440dba0e6c800bc1ccc0e5a072f03988007c014203c1001f847540376001d00088034422d6117503708434c008602ed017480bac220e0cd7018580574029a0163000b80dac16120895017f8101c06aa006d00ff807dc01d6031d0038401b60142116b08ba8005c0dc211d50068800440376004308838057421a6003f01e08007c05da030b039981cc40e5e072d058480bfc10fa001d01a0801e400da024b051680644097601728125c028422d61175000b81b8423aa00d10008806ec0086110700ae8434c007e03c1000f80bb406160733039881cbc0e5a0b09017f821f406d6089501aa80af4029a02eb0174800740566024b01ec8285c077a0809065081fe406fe0397021581fc40536029d072681ef4117e0335864d822a205370715046e82d1a0497072d07c1834940d8a06a1014d825d40055006d806881b84030a04bf00b94005e22d61175005080f0421a606e108ea80344002201bb001f8007c008602ed01858441c02ba016300a68335c05d602e9039981cb40e5e0731000e801e400da0185000b82f7c1baa007101648092c0e7e074106e782254080e0355007580c76222a0665014ec1b1406e5024b839981cb40e5e073101e0845d4039e00eb033282e6406ce0239817f8221a039f02f904eb4058e081a0b508038c08040682078706bc842ec0f7a06648036c1b8400d9) (ReplayFast.packedGroup 2 0x17801f847540376001d01a081e1c002200790068845ac22ea06e1005080f04003e0017003680064000e100f051783f3c00860c9f01d081cd40f0607cf00c58056c029a0d57007b826e4136a036301ec83754060a024b067c4062e0dc2116b08ba8475401a200790008800740376003f005080f04003e0017003680064000e100f002180e840f0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1c30326822dc0952034d024f4010e0c7e080103aa81c940e4e064105c582c5c1d25001f81cc80fb40c8201c3032680d341581001986098054c0e2e02650486837a40799) (ReplayFast.packedGroup 0 0x3f0a59020a81e340fbe07e103ee8007c0086))))
def a12 : List (Nat × Nat) := [(11,0x1c20c005482641080800388104052011), (12,0x3e01e00c805a82a413209404001e40e206802c015409a04802080e0060011), (15,0xfd07c03c01d80e907203841b20cd06402d41600af04e025c12408c04502140e206f034013009003f), (33,0xfd07703841a00c806302e81380970428138098048), (56,0xe1068033416a0a904f027013209404381f00f207502a8138098034), (177,0x7283601a00cd06482a4110048), (178,0xfe07803a81cc0de068033c1940c604781fc0e204e), (231,0x39c1920a904b0238110087), (267,0x7b835c0f2077), (284,0x748318152096047022010e029), (298,0x1bc0d806b8318126056), (313,0x3781a00cf063023811604e), (333,0x78030010007d03c81c40dc06802080e0060020), (334,0xcf06302d414c0a104c825411008704201100600290100044010005), (389,0x6f035c19209904381e40ee056), (410,0x3f41f40f507083341780b5050826412a07c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34103c3801e423aa00d108ba81b84198e095b036281a8401ee016f004182e6416ea066102fb8084c0caa03a106e7831bc06ea074705a280d5416ae097503d682e42042706610009816240b0e05c1031b8177c19a20c9504ad81a84021e0d1d0016803fc12ea088f07698037c1a4d016f88b58475400f20011000e8005c01ee058902c3817040c6e05df06688325412b606a103628331c158e064701e08434c0cd6034108ba81b8402de03a10109819cc057a036b058482d14112a02ff01aa821f412ea0b670176813141399021380b7845ac23aa0079000880074002e00f702c48161c0b82063702ef83344192a095b03508331c158e10d303358191c01a206e100c2837540cfa03cb011980bb416ca067f06f18084c0c3a022d017a808dc199d02338869819ac030a064701d0816240b0e05c1031b8177c19a20c9504ad81a84198e0ac701e080d0422ea0ed3018a8085409e608e1033f8084c045a023700fd82e4404630ba9033040856068210d30335816240b0e05c1031b8177c19a20c9504ad845d40c8e03c107698331c121e08a3030e81d1401420db680b7c005c00220cc708b58191c0782117508698195402de03a900e3c2a1c1a39016f80088434c002e066b02c48161c0b82063702ef83344192a095b032a8043c22d611d5003c8007401ee06a103628331c158e064701e08034422ea06e100e3828540ce60185010a80bb41b12092305f2825d402de0bee810ac16240b0e05c1031b8177c19a20c9504ad81a840d8a0cc7056380d041da6097504b6800941b6e04c5048781872038f058902c3817040c6e05df06688325412b60655008781a84073603a7044881984113a0923009c825d414ca01bb80b7805ae02d6022a80adc216c0cf900f782c48161c0b82063702ef83344192a095b035081b14198e0ac7032380f0421a6066b01a081e1c01a211750177801741b220d9b041b83b4c20620745030e819cc01420db7004182d5c17320ed105ba80ddc0f5a066104ba817dc07520fb88050c16240b0e05c1031b8177c19a20c9504ad81b140c8e01fb04b6800fe06f6002180878007e07420654800bc0074068207870008801e423aa00d108b5845d40dc201bb001f8005c0e520727039281cac055e001f001080f0405ca03c505ef837540032064b031f81ef4100203cb067881d541b2a03250435833fc04560a4f05b88201c08aa015b00ae80534049a0243036c833740c82088f03e6830040c9a0de3060b803940c2605ed059d80bdc16860e93002fc0adc14ad0021800f80074002e02af039581a340e4a07270394800fc23aa01bb01a081e1c00f200d108b5845d40dc211470010822ac0142015300ae846ac1f420001007b81ef419e2018b0329826d41372073901828101c00be0ccd01088328416b2019103d4805cc0f1e000b06584017e00be02e9000b81c9c05d60725007b8008422d61175005080574003a07870455846ac02a611d5003c806ec007e001f015780d04228e068d07d081ef419e2018b0329826d406ae07290395826e4080e09bf018281ce407b2000100ad803440c2a0de300338196c09520db304128071c11a207f7062f4071e0f0e117504558196c0e4e0725034683e841a720b4b0504837bc1961018b8000803440dc2018508b4829aa01ef001d03c38005c22d611750010822ac0e4e072503468028402a60fa10000846ac029a015d015780d04228e001f001f8475403760011003c803440dc20cd50378807dc0e2a0b4706ea83404053601010121803fc04c2018501198096c0ca6026901088196c0c2a042d08a0823dc0da600d38007800aa00bf001d03c38005c22d611750010822ac014211ab00ae8056c055e034108a38007c0e4607250393800fc23aa01bb0008801e40dc202d90171813841a020ff7002781ef4112e0f0f002f40286003a0787000b845ac22ea0021045580abc06821147000f81cac0e46068d039281c9c0e52003f08ea806ec00220079006881b8419660aeb00038000405b20fa106ec80ba405d60c13038b8461c0f7a0cf100ee80934110a0b2f04478338c14d603250563832541e9a021107438378c017200d7010f83e8c10da0f9b0036c0f6c09520b4a8010c0074002e02af08b5845d406821147000f81cac0e460725039381ca4007e11d500dd81e1c0022007903708434c0aee002100ad8054c02ba014d031f819040eaa0d9505b880d6c00da02e9076f82b84192a0ac704ac80284100203cb0749836cc0c9a0de3030982cec09c20bdf0108806140c8900a1815780d0401a2117503708192c1a1606f106ea834040d86113900c28184c042206448036c0abc0e460725039380d040f0e1175037082aec05c604e106808013c0c960897002fc0f64171607790021c2cec058d002182bb80abc0e4a072700dd803440dc20cb305758192c000e0ac703de80b64192a0f0f017483b7a003f001d000b80abc007e11d500dd80d04002200790068845ac22ea06e101778017c00ba005b002b83034078203c5000c8007c02ba014d00108010c03ee0d7903de8192a00870641031f81c9c055e0725039581ca40eaa0b7101ad80d0422ea0bc1032280b8403760787006881b840456024d011d8090c00da080101e58300407160d51032680dfc008600fb06e08365c01ca061302f6833341ab607ab017882d0c0faa07dd04cb4010e0c82063f01e581d541002038b01bf81ef40e4e02af039281cac0e520b7101ad836540376034103c38034422ea06e1036c81b440dda01d9060b801fc064a086b00e3817b400de080703d582d0c0faa0a5903f081e340085006d806881b840c96047306134007e22d6001d01a08005c055e1175060680f040dc211d50068801e4002201bb001f80f140032063f039381c940e56072903aa82dc406b60d950312825340aee05cd002e80bbc05c20057002d8310c0c9607bd0678808ac121a0c2b0126808ec0daa0ab7000f801fc158e0c95076f825741ab60f4300698184a003f063f040081d540e4a072703c3801bc012205ed03d58007c1685) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2af060681e1c1156015b03de82724228e05c1031b8177c19a20c9502c3816240d1a0ac50563801e40316067300b782d940cfe0de3030e80844032211690115405be0b1205df031b8170401a206e1041b80b8c032202c101158293c0c3a023b03688450201ef0011000b8161c0b1205c1031b8177c19a20c950563845ac0c8e03c10869819ac003a) (ReplayFast.packedGroup 0 0x5be0022001d01a08475401ee10d3033581b8401a2116b032380f0422ea))))
def a13 : List (Nat × Nat) := [(11,0xe106002a41320800388104052011), (15,0x1e00e106883240e004c), (16,0x7803841a20c9038015408a005), (31,0x7803841b00c9063031011007002a812008a005), (33,0x6b02ec1700b5052027812e0940490218068016), (47,0xea07483901840be05c02dc16a0a6051027c132036), (54,0x7f83f41f40f6070835c15e07e), (80,0x2f20f0070836018c08804201c00aa0480148050018008), (105,0x110048023c0600200088030010007), (123,0xe106002a41320840400104052011), (173,0x3f01e00cc06001e40e005502080e0060020), (181,0x2f00f804001e40e806802e8154070015), (183,0x1c20c005482641000700340104052011), (221,0x17807c02000f206802e8154070015), (227,0x7803601a80d0066022010e0700288134090011), (266,0x3e01e00e105a82a414009904202000f2070034015c0900380148060018008), (280,0x1e00d8066832418808804381c009c048)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x290039802fc012605ea804ac1b3c0d4a009502f74030e0d3a069704ac83e84192a071706b983f1c03ad0069839183e8c0cce011b033c4008e22ea02ef01a18017405b600ef0078803cc0512027b013f80a2c050606e108698190c0c96064d0300831640d861129088780f4c0c7e06a500a981c5c00d2008301828103c081609f30057812042232046304f781de40eee061302508244c0846042500eb83c940bda01df00318008c00fd00af822881244091e08fd0052401a60c7e06010361818940aee05cd023e811ec1852046502308114410ba06130322802940df6004d0064804ec017e00c300988019c00d2009d064c4005e22d60011003a80a2404f6027f014580a0c22ea06e108698005c025600af02c58178c0c760bd302e1816340cda068103418350c192a0ac704ad81b140d4202e7017680ba405d6082f01aa804e4069607bd04548195c02a6071707558398c092e02f9020381e7416ad034b82c68162c0b86063b02f182f4c192a095b036281834019a06ed01a540d560b86063b02f182f4c192a058d02c58224417220bb903318195c069b03cb06d940d2e0b1a058b02e1818ec0bc60bd3064a8256c0c1a00350340802b412ea0b1100878082c0cae034781e58229a05cf058d02c58170c0c7605e305e98325412b606a1045c830240cae11ab038b8043c068e060d01a083b4c12ea0977017340d1e021e06a1001a83cac12ea02e78755808ce112208e08057c04ac002e116b0008801d404fe028308ba80d0c082602330176802bc0f0e0c25081e833e40b221115061482e6416ea06a10001818841d72066502fd805341f91022d80318057e01ae0fb68057c0bac05d2015f014580a0c06860413023d811f404f6117503708434c045a0567039683fcc0ae605950411846840d8600cd03768082c18520461016e80b3419ee0d8700188061c1ca200a5005783bea045b015f014580a0c06860413023d811f422ea0cc90144809ec04fe10d30116833e41a820c59023080b9c07960dcf071383f9a05cf0cc90688827541fd20bfa8166c1a84006a0b1100568473c12dd022d817580ba405da1175020983324068606e1086981cc417320fc305d9830a41fe202cd0228811341eee074508db8001c063a101b005680b9c20fa06ed011640b9e168a02e6818ec13a4237102e783508406c015a097500878092c0c0502cd8370844540c1e066503508000c0dda020b058880534015a0d888119c04ac08260343000b845ac002200750144809fc0516028308ba81b84046607870612840f419f20591088a830a418120b7503508000c0c42066502fd8053400c602c7806b82e6a0467116b08ba80d0c002200750695804ac0826027b01418434c0466076503af81cb40b2a11a1078c408ce22d6117501a18004400ea0d2b000b804ac02be028b01418104c08fa047b0401833240512027b0869808cc178a02c7039a835041a2207cf02308302405930fe705fd40b1e05120bc5014580a0c06860413023d8114404f61175086983f0c2052029703088196c1d7e025b077a8043c0006096e814bc1cc40516028301a18104c08f6044d08ba834ac0512027f062c805ba04b70611075f80334049706ed0588408ce00ea0cc90144809fc051602830370840f419f2111502f2836bc0b1e060f0614830241f860003001a832540dda020b0310819941742045700a6802b40fb60af705694057e0516028301a18104c08f61175066480a2404f6027f03708434c0b0205d702bf816f40cde0671067a844bc08a2044d062c830a41732060707e183fc40cba06ed00a6805bc05da02e9017583acc1f0e0f77064a8000c0e8a0ad300af802b4045b10dd0052405be1992112901e883c64056a015d83a283dda0257001708b58004400ea0289013d809fc0516028303708434c0af205b903138173c1ff6064306c68192c0c9a0343062c804ac05da02e9017583e54105e06a100018446408a2044f022482d340c0200cd037682c44015a0d8905dc805740c7e10350454404ae0022116b003a83fec0686027b03268316404fe064b06c68434c0c86057702e78189c0b720579000b80a24051606e1003c844a4221e04c5000380f4c07a2063f00558054c0e2e0c95054882fba002f116b0008801d40512027b013f80a2c0506117503708434c05de005d002d8015c01e600f1000b826bc00f200f702c58178c0c760bd302c681a040d060d43064a822e418120d9b05638256c0cae10290331846ac0c3e06c5038b8043c02560341071183b4c05b211cd04bb80aac080e0eab04178398a0257065700878350c2052058b02f081834006a0f2b04ba825bc132201310755804d41ed606c900cc82384025603a707dc8323201ef0017002e80bbc22ea10d301a18104c236a02db0664811f408f60cf903a28373c17f60658803cc01d422ea09af0144809ec04fe028b0141815e40c4e05cf07fd836340c96064d01a18316405b202db089481dcc056a1145078a401d6078203c307fd40076082207af08ba8434c06861097085c845cc08f900178869819b40c8611b503374004622d6117503708434c23aa00d1003c80044003a078701a08005c0b82063703238177c0b12066b02c38334407820c950563803dc0d1a02af045582b14181a1147032a8056c0d4a07bd04e4805bc0106007505b2819fc045a0a430339830cc0cc20b5b007f8471c111d022d811b8090c0056088f000582c8c2245007580b78020c00ea00f703708475401a20011000b8434c0cd6001d01a0845ac0c8e03c108ba80abc181a078704558056c0f7a0f0f04e481954228e05c1031b8177c19a20c9502c3816240d1a0ac5039182b1c00f202e3016c8443409e604e1056f8137c045a0c330160819841a3a061d043682d6c001a089d02ab8026401fe08c3033f8380409f203db05a782d2a045b03c101a080b8c221a07bd0352830340b1205c103c3819cc0426089703bc80b1c1cce0b3b05a182e2c116e05f7068e819fc001600df06fd4084e0736089103308062e001a0b5280b7c005c02dd) (ReplayFast.packedGroup 3 0x97c02b40257007f05ca803f202370717035281144015e00a503a780366015a0bb88061c18040dda063f01e980f440aee05cd023d830a408a2085d02458123c0c2600a5037d804140276098304c5803f416be0133036481b9401b205ed0646804bc16ed002381a181e240e560723034681c940e4e07290144809ec0516028308ba81b8421a602ef002e803cc01e200ef060682aec05b60a47015481cdc056200230209846fc1616106d05de811f408f6037907b480ea40fd203b501b8846ec09ae0535029b81b0c014a01e10064802cc015a00690614841c41cb6076703bc81ddc0a6203d5042e8122c0942042702128030c012a))
def a14 : List (Nat × Nat) := [(8,0x7083001520990400104052011), (11,0xe106002a41320840388104052011), (14,0x10007c83c41c20d806482a413208403c01c4090029), (17,0xf9070836015209904282040e204802080a4042011), (52,0x1fc0d606702140fc047), (58,0x3841b20c004c82040e2048), (60,0x1c20d406403001520a004c821010207102a8120082018), (74,0x12e06602b80dc03e018004401c00d), (87,0x7e83e41ea0dd05a02c014808c03600f0070035018009002800c), (97,0x8003fc1fa0f907403981c20dd06c03301900c206002e01680a204c81e00d80500240104070030012008002800c), (108,0x4d41200710268080022008), (123,0x4001f20e106c032415209904201f00f004802080a4042011), (141,0x3f41f20f506e82d01600a404281c409a03c01c00d40600240100050022008), (149,0x14009a04a01800b4034010407803801b80d40600290120080028008), (151,0x14009404441800b4034010407803801b80d40600290120080028008), (174,0xe807203601a80c90510278138097044021c108048), (175,0x5702400dc05002080dc05e0260088038018008), (183,0x8003fc1fa0f907403981c80e106c03501920b805a0288140099049022811008704201f00c0048), (197,0x111043015c09e02600b0044010007), (265,0x3c01c20d106482180e005701800980400160088030010007), (278,0x5702400dc05002080dc05e0290088038018008), (281,0x11007f83841b80d806482800c00300100044018008), (293,0x9a02d00e805502080e006a005), (301,0x13407f02d010e07e03a0154082029), (331,0x1fe0fd07c83841b00d406482d01520a004c822810e08404081c4090041), (355,0xae038814009e04101b80c005e0260100044018008), (356,0x1f20f707a83981b00d606a03381980c90610228110086042015409a048), (358,0x3a01c20d806482d011008403a015409003c01c00d40600240100044010005), (398,0x1fa0f907b83901c20ce066832418e0c205a02a413208804201f0052019), (419,0x4001fa0fa07a038419a07c), (422,0x7f83f41c20d00678334132060)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20b00fa808240096061f05ea8022c016a0a730160811bc09be0336805ac198c0e46072502c581c9c0e56072905e98325412b20649033a8212c06f2083f055d805a42225008b817b811b4155e0339019982fa4062e02b704124012e0e2e06e1036181bb4131a06c9007f8205c0dca0139004281c8c00ce114105af802dc12fe01b304cf804740e1e037901ac804d200470723039280a0c0b160727039581ca417a60c9504ac82b1c04f60683013f81a0421a6066d0324817840c7202890145845d40dc202ef002e803cc01e208b906048195c0cc611ab035281c5c001a002301838020c08220407060682aec055e02b103068012c005203a701fc8225407b60a4c8025c1b0c03ba008500568263403ae007f0052802a40d9201c103818072403ea020907ef4008e0e46072502c581c9c0e56072905e98325412b206490177830240cc6000d032b81c5c0d4a11ab002b8016c00ba0ac7049382e240d1210d30336817840c72078908ba81b840046033f01a08187c0c1a004b001480e9c15ee03f9039d80f6c07ca0e8b009e4012e0d860067038b81cac0e5200850056804e4228201b300db8012c007a01f507b58390406b20115079c804cc1ebe012905df4012e027200ad039180294014e02b1004d8027405be0e41002580d64010f097f0026c047406f10023839181c940b160727039581ca417a60c9504ac800340cae06a5002b8016c00ba02ef05638249c171206890324817840c7206e1060682aec055e02a9015882bdc0c1a0f5f001481b0c015a013904c6802a40dd20bbf0007c066411410001800b81cac0d1a0725039381ca422d60011003a80a2404f6028b0141845d40dc210d301a18008c010e041308df82ef408fa047b004580ba405d6000f061281144089a00b9062c8118413de06fb005a801dc0002100d07d081bb40d4a0153038b801340d3e098d0671401360e4e07250346800041f4206a5080681bb40e520c29039181cac1d0e000707f882b1c192a0f4d007e80294056202dd0026841c201fb06ed0370804140276098b040b82d7c11ca06c9036081b94190100ed839281c9c0afe10f107f7402d60e52047b022681cac08fa09ef037d8309418520ff102308119408a202eb017482ef40e46068d039281c9c0dc200b5032883e8418d60603030a8194c00920067064a841c40186064f00c5846c2018706ed039281c9c073608f907b480f8407a60825039d80d6410ae02dd0504800c4030e0d17007e402d61fe202eb017482ef40e560723039281c9c0e5206e100a981c5c177208db0062802d415f2057102fe8182420120c9504ac80124017e00dd006b817a41de203ef01f0846ec06ed00b585dc802b41fe2072b039181c940e4e0729036181bb4014a02b1005a818641d1200c2805ac1b840d860153038b81a940dda109d07f882ee4015a09a10053803fc102e00b5005b8046a0173116b0008801d40516028301a18021c0826047b00078113408a20c25004580bac05d2047d000b845d4177a11bf001181e240e560723039281c9c0e52027b013f8434c0c22067107d18196c0d8600cd037680004177200ad009c8029400720031016e8446c10ba09bf037d802e406620be103cc82b8c1b160b30805cc18440d8600cd037680004177200ad005381b8401fe0817031e8164c0bce062308628012c0172011a8007c022c05d602e908b58004400ea028b014180d0c010e0413023d811f4002e117505de846fc0046072b039181c940e4e0729013d809fc21a6103d0337837640cb20c2902328118400020bb90825818840cee00c500568032c009200bf0838803b401ba00d702fd81eac029a0e9b03c781094107a030d01f08003c053d014d830781b0c041600a5001c8030e006202dc8045c45ac00220075014580a0c068600870209811ec08fa001708ba82ef4237e002303c481cac0e46068d039281c9c0e520289013d809fc0dc210d300618309408a2044d00a68316418120c290230827bc225211ab07f881bec07a602f90003801dc0002100d055d80b641f4206ed01bc81cdc056206a5038b80dc4015e00a5037981e44020a00ad04c58205c19c60cc5036081b9401160c80817cc3fc423560723034681c940e4e06e1017c83e8418d6057b030a8193c0ca60c9500248019c001a0b53056940be62356072b039181b840e2e0bb905f7802b406b2037901b8846ec144202e7836181bb4232d014d8391818440ce20fa3032d81b0c019a06ed077a800041f320bb88061c40f41bb206590604830a408c2000105dc8199420960621033b8003416a9008788b58004400ea0017001180d0c0e560723039281c9c0e520289013d809fc0516028303708434c0aee064b032683164018602ed017480bac1dbe082f064a84464158e095902278113410ba06010361803340dda02e70041811d4010e063f01e5836d41c4e07b90320822dc029a0ad3025182d2c01fe08f502f64021e0c9a06e1035281c5c17720085007f8263400fe00fd0043828d40bd902e7832580ba405d6082f088c821740df6044f03008113408a2044901768190c0c4a057702e6811f41852046502308184c0c8a00490033821fc0236063f01e5836d40f720d2f045b80a8e0d720f8a808dc1bb4019a06c3037081a940e2e0bb90062803fc131a1121005f8030416be06c90372806cc036e11788061c004404fe116b03258005c00ea117500618290409c20a468061c45ac0022007501a1809ec0c9a0c59013f80a2c0c960017039580a240e4e072903928443c0c7e071700a981a94225203d108698190c0aee002303c480a0c22ea06e1030081b0c019a06ed077a8030c05fe008301828103c081609f3008d8001c158e02d9016d832540e6e0edf005780adc07ca077702408184c094209ef04898109403ae05ed00f282d7a023706010376803340d860153035281c9c0e4a0729032581cac225206e1008d8120422320463022e80f940c260b59044b822fc0f2a012f0012800b4073e02a303208004c1e9d012f8376803340d8606e10042803fc025d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf5e805ac01bc00ca0b4302fc4022e01ba009f054782b3a00ab116b0008801d4002e0001001181b8422ea028303248162c0e4a0727039581ca417a60c95056382ef40cae015308d6803fc0c1a08170376803340d8601390056801540e2e06a503918256404f60683013f81a0421a6066d02f0818e40f1202890145830241dea06630052802a4001a) (ReplayFast.packedGroup 1 0x8ac0b0c03160674807ec0e6c1ed20d8b06d9402e6105e06ed006e802e4007a020b005480354013f009f0547402e60dda00a50053800cc0116))))
def a15 : List (Nat × Nat) := [(0,0xf907083001520990388104052011), (7,0x14c06601b00b6055028013c09a00c), (17,0xf8070836015209904282040e204802080a4042011), (37,0x8883a01b00cc064830011008503901c40c8050027813409004202080dc06a033014808804000e0060028010007), (38,0xe806c0324188088027812008e007), (42,0x7403841800b805a02a41400990388104052011), (67,0x2220e806c0324188088043013c09002600b0038010007), (69,0x6602d383f41f40aa051027808203f01b80d4066022), (79,0x7e83e817c0bb05500dc06a033), (90,0x1f00e805c02a414808803c00a404e007), (92,0x66009a03fc1fa0e105a02a814409e04e024811407c02a810407e03801b80d4048022), (97,0x4001fe0fd07c83ac1d00e106c035019e0c906002e016c09e04e026412c08804281f80e806002b815409004101c00d4060020), (118,0x35013808502a00a4022009), (126,0x14c07f83f41d00e106c033c19209904402140e206002a8134090011), (138,0x11107c035816e09904b82180f004f0130044010007), (151,0x4441800b4034010406e0350148080028008), (337,0x3e81d60de06e036c1a40cd), (371,0x13406c02e01680a004c82200e805502080e006a029)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27d0142813ec099e022500648104c177a00e90079804cc1a52066b02c3833440caa0bd1052383024192a06a5036181bb41dea0f05033082b1c027700ad05c8404ce082604fb039581c8c0e52034301e1845d41f8a106d01d28430c21920539039d82a2400de07ed016e80bec058203708079c19fc218e06848074c104c0e4604b501a180f0c22ea10d3017782aec20da037907b4819ac0cfe09f900748120a0193034301e1845d40c8e064d032581ebc081e10f703fe837f4115a006f04f080126083202fb042e836a20017002303c481cac0e460725039381ca4002204b501a180f0c0002116b08ba81b8421a600c90209846fc177a047d023d8200c026a066b02c3833440caa0c95035282b1c12b2112500748002c01fe00f3033f82d9418520461030e819cc0092018b010981984161604f30604403ce04ee10cf05e7400ae1482060a8005c1a9422ea002500158224416de0d1d000580ddc06ca09b902fb82d0c05e20d35083c403a60b0e0725039381cac0e520cd1064a82b1c078606e101778017401e60a47030581b0c041611c88064c008c0f12072b039181ca4002204b501a180f0c0002116b08ba81b8421a60643032381ebc081e10970479843dc08fa0803031f801bc0fd600f7054680eac073a04450320803240236064d013b803a40c960a5b02268205c10a600ff040a817b2023708cb0718403260e520803032381cac0fd60a8d039180f0c05de005d0079803c401de0c0d06dc80b6c05620601019881b0c04160613017d80294119600c9083c80b141ead00238008812d4068603c30000845ac22ea06e108698008c01a20279013e808a4050a04fb0267828bc02360b970209834a40c6e05df02c4819ac0b0e0cd10663819fc0cfa02db046f822e420620c09064a834840e8a061d033082b1c12b60ed101bc840dc06be05f703c582d0a0237062702e78191c0c9a064b03d78103c11e607fd06fe827840832085d0241827bc0df2078b0452814bc06c100238008812d4068603c30000845ac22ea06e108698008c023604130664811f408f60803009a817040bbe058903358161c19a20cc7064a82b1c12b601330362804ec0cfa0c2502288182c019a06ed0166404ee0b12058702e0845d40786041306648177c19a20c9504ad81a840d8a0ac7066382e6421a6066b01a181b842386027701d08373c0cfe037503a282d94174e02da809ac104c0f5e03a5085c803da0267034301e1812d40826047d023d8200c22ea0cc9001181b8421a60731039781cb4026610c70612811440cd60587066883f0c0c160c95006681bb4059a095a8099c104c22ea03c305cc81cb40e5e07310664812d4068606e10869804cc11e603a103358161c19a20661033e8058c192a027701038256c0cfe0457035082d94062a0b908099c45d417321029044880ddc0e8e10c308e1819f20237116b000080044096a002301a180f0c22ea06e103138173c0c8e0d8d000b81ebc081e10970479811f410061029007b80eb4075601150012803fc015a011b032583094089a0601054e804a6219e064c808dc0d0c078604b503238103c08fa109703d78005c1b1a10d303218173c0c4e11750378809dc040e064d0626830a408c20fc303008184c21ae0f1d05d083bdc055a02dc808ac15dc0b720579000382b1c230602da807bc10fc2196043c8025c0eb41b01002381a180f0c22ea10d30177801741a5602db000b803dc082611c10664811ec0f5e10db08b78204c20da10c104ea815f2002f034308ba8191c21b60d8c8000c004422d6117503708434c0506028b013f809ec00ea0017039481c9c0e4a07230395800040b160bd30324819b40d020683064a82b1c12b20023002580c1c05fe0083018281044080e040d04f9802e40d4a0153038b8015403ba013900eb804540c1a07bd0157836ec1cc6086b01e98123c0896086100998328416e20707021381e5c1c260416808ac03fc010a06e10361803340dda081708a0801fc131a061f003281b2417aa083302fc402e60cae00a983aa8027607420c2c802ac054c2359004b88b58004400ea001700008008c0e46072501418162c0e4e072b039482f4c192a09590563809ec0d06027f03408434c0cda064902f0818e405121175037082ef40cae06a500a9846b4010a00ad009c803f40cc6000d002a80cfc06820081030f8183400ce06c30376801fc036e004b001ec029c007a00a88025c0274009500558000800440506116b08ba80a2400ea001703248434c0cda027f0340809ec0d060bbd032b81b840b160725039381cac0e520bd3064a82b1c0046015308d6804e401fa0663038b81c8c12b207890145802d400aa07bd015783c3c017201150174820bc0236061f059d820941cc60497017b81e74155d011b834181c940e4e068103de83c3c05d2082f08ba81e240e46058b039581ca417a60c9504ac802d4001a0139004c81924177a0657035282b1c1c1a018b04bf819d4023a03db01bb80de407ea03590731804d408d6014105a58128c155a05f8808ac0034027206a5032480b8c05b2004f00c5825fc0cea011d045e80f4c107d00b9800b8004404fe0283000081a0400aa07bd078780abc22d6117503c481c8c0e4a058b039381cac0e520bd3064a82564016a0289003a8192421a6066d013d81a0c177a0657037082b1c0046015308d6804e401fa06630006803fc010a028b03618033409c20817003f80b641ad6050b00db80ba409aa0c3f04178062c12fe0675028780f6c06ee04a3025080fd411a2046b03f7826a200ab116b08ba800440506001703c4800040e46072502c581c9c0e56072905e98325412b200b50144801d40c9210d30336809fc0d02027b034182ef40cae06e105638008c02a611ad009c803f40cc600ad007f81c5c0d4a0639049382e240d120687049e824ec129605e10306801540d8600cd03768205c05d202eb04c6820bc0d9200b9030f80454014a00a90105803540f7209d0808ac1c8c0e4a058b039381cac0e520bd3064a8256405620031016e808440229) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64b02e78189c0dc20201051583f0c0c0206ed078282d7c0072003105138184a019310d3017780174181a02db081880ad406120b5707ba81e7c0ee60f2e8011c45d40cf6063b0324819b40f5e04b7020880e94102603c1021e80dd4153206568005c00040022116b08ba81b8421a603c301a1812d400460729039381c940e46072b03c48002c04f2) (ReplayFast.packedGroup 1 0xe9853f80eac050e0813031f81ff413c20d8d03218173c0c4e05b902bc845d40dc200c9040a8026401fe00ad0074804cc155e006f0223835720267079f03c58395a01d3))))
def a16 : List (Nat × Nat) := [(0,0x7083001520990388104052011), (5,0x7c83841800a904c8104052011), (11,0x1f20e106402a413209704201e00e0048), (17,0x1f00e106a02a413208404081e00e0048), (21,0x3f41f20f004c82140e0034), (30,0x9a02d00aa03c01c00d4064024), (36,0x8003fc1fa0f907883bc1d00e606c03081700ae053828810c026), (37,0x11007883841a20300100044018008), (42,0x110070832415209904402140e204d0180080022008), (78,0x3f41c20cd064823010a04c), (84,0x1fa0e1066832410a04c), (92,0x3f41f00e106482140f004c), (100,0x8003f41f00e807083601700b0054828813208804382100f807902080a4042011), (116,0xff07e83e01e20ef07403841b00d406403001700b005702a413208404081f00f2070037013c09004101780a402200e), (121,0x3f81c20c905481f80f8070), (123,0x2000f707903c41d00d006102c0144070), (138,0x7083601900b804c825811008702400a4022009), (141,0x1fe0f907883b01d00e106c02e01600a704301e00e0026), (148,0x14007f032018004802080d4052020), (153,0x1fe0fd07a03c41cc0c2054829414407c), (154,0x8003e41ee0f207883841920c20548264110070), (157,0x155026a090045013c0600200088030014008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64d032581ff413c20e0f03208434c0c860577039581c8c0e4a0727039481b84002a02ef017680ba405d60edf071a8325412b2013905b48043c0f7a1163062a4043e01a2060100ff8043a0273064b0323818fc217a114f05eb82ce2021f060103618020c05fe07af032681b84010a00ff0890801fc102e0613003282f540bda009b887780c42002b064b032381ebc0ffa09e1039581ca413e60e0f03208434c0c8607250393845d41aee063f068381a940292001503de80abc14320a1305b881f54012f079706b3400560c8e064b0707819040ffa0643039181c940e4e06e103008009c03fe00ad06c180174181a02db039b8018c140e041d058983ee400520ae5000a81e540f1a084f07ce81ddc104900638320817b41f72088904584015e0c8e07af03268192c0ffa09e107078190421a60643031281cac129a057702e6803440e460725039381ca422ea06e10409829fc115a0dfd031f80eb4075605ed076281a9400260097019f80d040c26060100318035c0d8606ed00ff83edc0126000705638026401660c95040a82e84014e02ef002d8015c0562009b016f83d0c214a03d104ae4025e0f5e10d30321815dc0f12072b039181c940e4e072908ba82abc00de02fb004b8001c158e0c9508bd81cac0e4a0727039482b5405b202b7015483b7a012f0723039480bec0bda0013076280eac075a064b0326803440e4a0727037083ee41f6e0085004c802b401c20097036481b2c00fe01b9007881804004e0541017480bac07de02b10018820bc1ac202dc8078c1ff40e56072903de82864145609b104524009e0c020ef502a04008e0e560723039281c9c0e52117503708434c0cf6058b05e9819240cda07af025b81044074a10c70409832540782037701ba810fc087a0681032b82b1c12b2035903f281b7c0502027700cf81a940d0610c903318047402920a6501b8804e407b60d89061a4000e001600010008845ac22ea10d30011809e404fa028501438000c078200f3001380c1c082204070206834a40b82063702ef816240cd6058706688331c0cfa09f3045c832541a421029032a82b1c12b606c50087803240f7a0ed30731825c41d3203d3075581b7c117e020100b88061403220e028064c16240b0e05c1031b8177c19a20c9504ad81b140c160ef500644009e000200110869845ac00160023013c809f4000600f301e080a1c050a11750664800941a5205c102ef816240cd6058706688331c0cfa08b90604832541a421029032a81984158e095b03628043c004e03410305800d40193096f02a04009e0b12058702e0845d407820cc902ef83344192a095b036282b1c198e10d303358009c0f5607ad02fb83ee412ea002f076983eaa004f058902c38170422ea03c106648177c19a20c9504ad81b14158e067d06638434c0cd600d1037080324004e078705ab83b4c16ea103104ba817dc098a0f708013c16240b0e05c106648177c19a20c9504ad8182c0dda01ff016640096199207af0863841b4210e0813033782a640cb1000380088434c22d6000100058008c050e0285013e809e422ea057902dc8189c0b9e05770323836340c9a064b03d78383c0ffa064104f08009c060e02ff00418102413e6000301728454c030e063f08148052401e20025056383254015607bf00dbc0f44092d002583218180403fe06ed06c683f0c0c8e064b03fe81b84004a00ad089083c14006201b68012c191c004a002d05898004c0bd900f1832381ebc21a60023013c8193404fa064b070781904050a028702bc816e40c4e05cf01728061c0c7e014906c6840a40c8607fd04f08454c0c0201ff037683f0c077e064501e2827cc01a2117503708017401de01b7010d808bc21a2023b0120808dc1ef602bb015f803c400e600be8078c191c0c9607fd003f8023c00c600f080dbc18040c960d8d03218184c05760f8507bd806ce21b202e080ccc086c00c609bb01174061e229e0c5706b74023e0c8e064b0707819040ffa002907dc800540bda09d3050381e5407e604968001c004421a6116b00008002c0046027d032580a1c0c8e07af013c819340ffa09e103138173c004e040904f98020c060e0e0f0320836340c86057702dc815e4050a117503708000c011e0dbb050c8398c0c7e10290220836b407a203f5005583254158e095b05c881b141da601158087825d2011f0d8d0321815dc0b7205790068818040dda008f000382b1c022a0c95015e80aec01560645030980bac043601528047c180403fe06ed02bb816e40af200d103708023c05da02e90175802ac1f2a0c95009dc1a8402760b108047c18041f86064703fe803440dc20d77077a818fc2052054100a4802c4020a00ad003f8205c004a002d0047803c6162605ec8001c09f40c9607fd06c68434c0c8605cf0313816e40af2028701428034422ea02ef002e803c4181a0d9b06bb83cb405b60613031f840a4057a02b503228086c02a602b30155809bc1f2a022f03628043c0006096c80a9c36340c860f2d02e783f0c0c020fab00ff84342004f00110869845ac0002000b001180a1c0c8e07af013c8193404fa064b03fe827841c1e064106c68190c01a206e10409829fc1bfa08ad081480eb407560419020f817b40026002701df80b94078a03f303228054c067e034103098180401ae0063010d807fc01260fb7011e801f4045d015382f68192c1b1a057702e78189c0b72057908ba8053400de0d5d006b83edc000e0ac70074802ac1929014d818482d5c0283079f0797403a60ec207bf045a831541e5e07a9055781dbc018f074301704009e22d60001032381ebc002210d300058008c04f2064d013e8192c1c1e06410456817b400260dfd020f829fc075603ad06c680a1c1026102903218034422ea06e1007480cfc0682061307e18180401ae00630376807fc01260fb70063802640166000700018009c1e0a02ef001c8106c05be0645015f82df201d3116b00008191c0f5e001108698002c004602790326809f40c960e0f0320822b40bda001306fe8107c01d1) (ReplayFast.packedGroup 2 0x2fb015b80cbc066202d48003c004422d6000100058000c00460287032381ebc04f2064d013e8192c0ffa09e102bb80a140e560725039381ca422ea005701838102413e60015000382b1c192a117b032680b6c05b202a9076f80f940eee0897021881282002b116b00008191c0006001100058008c04f2027d014280a1c00ae0409017f80c1c0f5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5ed0009837f4083e0a7f01d58180421a6064308ba83ee4015a0541000a80cfc045a0612800ac00cc056207af045680b940f12072b039181c940e4e0729055783dec00de) (ReplayFast.packedGroup 0 0x15e115a))))
def a17 : List (Nat × Nat) := [(1,0x7083001520990420104052011), (3,0xe106c03201800a904c8104052011), (10,0x1fe0fd07883a01cc0e106c82e015209904402140fc07002a80d4052015), (17,0x7c038415209904282040f00700240104052011), (18,0x2000ff07883a01c20d806a032415208804201f00e0048), (19,0x13406c03201700b4050026411007902a8120082029), (43,0x7f83f41e20e807303841b20c805a02c015209904281f80f2070028013c0900410148044018008), (49,0x2200f107083381900b0057028012e08c045022010c0500240044018008), (71,0x22010007f83e81c20d906402c014c09003e01c00a00480180044018008), (75,0x4001fe0fd07903b81d80eb07303901c20ce06602f014408d04281f009e04d), (77,0x1fe0f107483841840be05b82c015e0a9053028813809204702280fc02e), (99,0x5c029c14009904a022010e018), (100,0x7803601700b4050026411008403c81c00aa04402080a4018008), (116,0x2000ff07e83e01d80ea07403981b80d406102e01600ae054828814009d04c824811408804381f00f2018), (120,0xff07e83c41de0e807302d41600aa05202140f8064), (138,0x111042015409a02400a0030010005), (157,0x2aa02d012008a03a015409e03c01c00d40600200088028010005), (160,0x2000fd07c03701a80b405482940f8079), (166,0x2000fd07c03a01b80d405c02c01520a604c82200f8079), (169,0x1f00d806a03201700b4050026411008403c81d80d004801e00e0052018), (195,0x4001fe0fd078838419a0c2058028814009204501f00e0060), (204,0x3e015c07903a01b80d005802b80f807003701800bc05200e), (217,0x4001fa0f407603501700b4050026412c08804201f0030014), (219,0x8003f41f40ec07082f013a07c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ad02da800340f0e0c2505ba816cc0b3a06f1073a8037c03ca08d708988397a001b000104d68434c0b56000300de83f340dc2059f07e1803340dda0ef50011812bc08f6020b00528041401f600db006f816840b3a08df03d5800240019002382cf81bb4019a06e102d981c54153601e100828097c03b208d9007d400360002059f037680334135a0fc30869816ac0b4a000300de83f340dc2047d023d8200c041611770052801fc03c201050037803ec061200df007281e840f26078b02ce820a410ea0457073982ada0007000107e681ebc09ea000301838103c08760a2f02d88178c0c76058d05524000e0f5e01bd00008434c0006000d017780bb405d202eb02cd8165c0b5609ad02d883d6c1f1e0343084b830a415620d730002804340aa205ad00658008c04fe01d302d9821ec184a012501258167a004700cb0362800040b6203430869816ac1f9a06e1000881e1c184a0b5705ba816cc00de059d03788006e00fe00138080844c2001b000302a5813d40f5e000107e68434c135e0ef3000980d040686000d0306816c40b1605e3031d82f4c0cda0d4300e9807440d860e6101d58220c192a0657075b823840d520af304ad83cac1d55001387e681ebc1de604f504d782874002605b1031d82fca00270fcd027a80b6c135e04ad02a58434c08fa0ab1022e8004c135a11a1073080eac07010013884b815441f9a04f5016d80b6421a6105d081880ad421ee089b03c58276c08ae076301e884352000701bd00008006c04f60003000980bb405d202eb000283e3c1359001b82da81a0c1a8202ed01a184172002707af000083f340dc210d3000180bbc05da02e901758166c0b2e05ab04d6816c40b6a0f8f07ad80d0c212e06c502a880044184a0b5702d9801bc144a02f50378803e41ae60101089b400460d8a06e108e28167a000704f503d7800041f9a09af077980034143a0003025980ebc0b62063b05424003600020fcd019f80d0401020343030f8350c20a6000b83768183200070fcd03d783bcc0a9604f508698287405b202db02688000c1f620b5703a1826b41e660d43073080eac18b6081f06128001e19ea09ab00cf80f520007076303ae81dcc0ede0b0f01fd8220c0a3e02bd04d6400060dc210d308b5845d40022000100058000c0e520727039281c8c0e5600230068809e404fa028501438001c078200f30009834a40b0e0cd1033e822e418120c950690819540cc20ac704ac81a94001a001b01838020c080e040d04f9800a40f7a02af07318303405b202e301e4800b409c2004f05938026401fe086b02258123c194206fb051c817dc1c020065002e400a60cc2072303928161c0e4e072b039483344192a09590006819540d4a0ac70869819ac078200d108ba81b840c1606c30376807fc1dea0f050058802b4069e007f001480f6c0d3204c501d380dc415760894800dc000421a6116b00018004400160023013e80a14050e0007013c803cc002603c10694830240cc2072303928161c0e4e072b039483344192a09590006819f411720655035282b1c1a4200d103c4845d40dc2005b018181eac0f5a1125000d800a4055e0099007f8303405b202e307008013c00bb061d00c582d8200b700010869845ac0006001100058008c04fa028501438001c04f200f30009818d40e560b15034481a1c127a093b04a580f041a520c09033081c8c0e4a0587039381ca419a20c9504ac800340cfa08b9032a81a94158e0d2102ee819ac01a2117503708016c067e0341017e818740c160067036181bb403fe032d002e800b4013200ff00568205c16be0e0102a08029c121600b7001980b7c1cb6018b004980f440ce60f5f015c838d4175d005d839181c940b0e0727039581ca419a20c9504ac8187400ce0279013e803cc050e03c10142834a4181206610006819f411720655035282b1c01a206e1002e803bc05be110d0049800a4010a00c5003f8088c017d009381e081c8c1a7a03a704e38023e07b60896802dc1c8c0e4a0587039381cac0e520cd1064a82564158e03c106048198411720655006881e2422ea06e1055784494003607bd01578303405b21147017182d6c09c2004f006280c9410d60e67072d8062c09be044b0245818740ce600c1075180f6c043e04a2800dc1c8c0e4a0587039381cac0e520cd1064a82564001a06a505638434c0cd603c108ba81b840c1606c30376807fc065a0ef506068451c1e0a00ad05ad4004e0782072b0391845d40f5e041101d28431c1f8a106d08438204c2192043f0620819bc0cca0dd9032c8047406b206df03f2817ec06e203db06e1830d4034602ef017682d8a000f001108b58000400160003001180a1c050a027d013c81e240e560725039381ca422ea10d302bb8190c0c8e064d032581ebc000e02e508b38061c0c02063f036181bb403fe06a50009810241a0e0f39000d82b1c192a0edf03b381ad400c6095d002d800cc0342098307824018e0c4a094d02e68258c01460f42800dc45d40f1210d303958190c0046027d014280a1c0e4a072703948191c04f2064d032581ebc05ca01870009810241a0e0f39004180c1c22ce060100ff81b0c077e064501e281ff40aee00d1039181b8400360085011b802b400fe022f02a08086c043a0f7b0309843d4056e05ed076f8015e00ca0cc2800dc008c04fa064b01438191c0f5e0279032681ff413c2072b03948004c081209f3004180bfc060e0e0f032080a140e4a072701728061c0c7e014903528434c0c8611670300807fc077e064501e2803440e46117503708023c1b06074f000d82c4c1b5a04cb0458803bc00c605ed04f1827f40332077b05548184a0027064703d78008c04f2064d013e8192c1c1e0641014280a1c0e4a0727039581ca405ca0187031f805240d4a10d303218459c0c0201ff01df81914078a07fd04f08034422ea06e1053f822b41bfa03ab02f68107c002600570039801f401260541000a80cfc0c2600d700cc4024e002600b300568024c01de0814802bc191c0f5e064d07078015c0c81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1d073c839841a56000300de81b8421a60733082b83f0c18620afb016d80b8c1e3204f3001d81dc40ee6076f048383c24170a04eb039f839dc17c201e10138800a41e3e04af0578811f407f610270228813e409e204fd00168096c0ce1002d87b9809b2005301e507e1806f40dc20e7f061383adc14ce1051073d40036000601bd000083f340dc2) (ReplayFast.packedGroup 1 0x5300290799833d41dd2015107e981b0c019a06ed077a83c6c03c200a50257827c20053000107e6800340f5a))))
def a18 : List (Nat × Nat) := [(0,0x3841800a904c8104052011), (1,0xf107083601900c005482641080780388124082029), (3,0x1f80dd06d035019809c045021810804d), (5,0xf805a01e008203d), (6,0x3f81f20e807083601900c005c02a414009904802101000780388124082029), (8,0x30016809004001d00aa0410148080020005), (9,0x94830010004101e00dc05e029), (13,0xc004001a008203c01c00dc06002f0148098048008), (17,0x1f80f006002d012008003f81c40d005502080a4028010), (20,0x3f81f20f007403841b00d406403001700b40548288140099045022010808003c01c40d004902080c0052010), (22,0x2fc0fe06702b810007f03d01d80e205e), (43,0x2bf024811408601780a404e00a), (49,0x16a41b40c8061028809001e), (71,0x7f83f41c20d806b8340140060)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd07e681b84032202d103018196c0c9e0005001a81bb40386014b055b801441fc6061480c8c3f34019e0fc300de81b8402a2071707e98079c030a06ed078b841f4057a000505a283f5a019f00cf048783fc2030b01e700f283f0c1f9a06e10831803ec02720bd5002882a2c1e2d013988328188a01af01bd07e681b8421a6104f00f08035c0c061095006681bb4235d00d780f483f0c037a06e1006b8375c0c1e0005001a83f5a01af015103788067c1cb20d0d03538081420f900ad80de83f340dc206070328803340dda0fd300f2803ec00a20e7b030c82e14051e1131006e8215200a306e1006681bb403ca00f507e180aec11be00510828402960002008100068102c080a00030869816940b5609ad05f180294015a028b013f809ec0b660eb102da402b6000210d302d5816940b36040b020283f34060a0ef3009c812ac015a044f04f981ef40902045d070f82d640292049901e58169a015b0139025580004020a10d302d58102c1f9a0305077980bfc037a06e102d9802b4029205a706ca8035c02ae014b00b4c21c40b5100d782d981c540de204ab02d28166c11de01e501328309c01ea0879035d81b9c02d2020702408118c13de05a102438035c01ba059d02128400c0941016982d9823bc04ca071503788158c1a1a0ad900ce806941d9e0e950636405260b4a059b0695806f40dc20151008483f4c1cfe01e7016c820dc1c4602ab02d683e3c000a087a809cc0004020a05a302cc8166c0b4a0fcd069583d6c16da06890869816ac080a0305077980c040b6a00ad02578113c0f7a0481008e839ac15e205a7075b80f4407a60151038b82f2c03ca01e90511804c418ca06a70767404760f7a0d2b027f81484121e083701918202c20f100ad8000804140b46059902cd816941f9a0d2b07ad82db40d1210d302d580c141de602ff00de81b840b6606f100568055c0296015900a8816a40b4e0d9500878309c01be00db008c816740b420477014c82ad41b41010f82d981c5403ca02610087821e40406118e808cc039401b60b1f02d04043e0b66071500f28098403b2025700d38031202030ccb012b402b60b6600ad0080836540b4d010587e68033c01960e5e8080c23bc03ca06f10613803d401b605a1046f839fc00b2010d0767402b60b6607150378823bc04ca087900f38168c0b32059b02d2834ac1eb60b6d034480424033e0e7f0686820dc040605ad060380464108100a58000826b421a605ab02d1816640b4a059b0205810141f9a0305077980c0405fe0d2b03708167c1f8600cd037683bd4015a05b50255803fc152a00a5013f80a240b66110f0894827cc0b4e03d1088c81c5c11020a97005740296000205b502558434c0b560fcd02cf83bd40dda00cd00de81b8401de00a500ab8052c02a205a905c38169a014b040b0202800040b6a05a502cd81b84037a10d302d58167c019a06ed07e683bd4095600ef04f980c141de60d2b08848446408ea020b042e8029403c2010507e982adc01f605a702138443c0a4e04a4807fc1d74056a0f188077c167c0b660715010282a4c2212019d00d383172015b00010869816ac1f9a059f077a806f40dc2027b0011812bc015a0fd302d380f2c018a0ab700ab83172018b05a700e1807140b52059d005bc2ae4207500ad82cf81bb4019a0fc307e681b8403ca00fb006d8168405761051046f40206037a0fcd086980d040102030301a1818341de605b102c58178c0c760bd302e1819b41a8606c303768398418620c95075b8195c0cc60af304ad805440e2e06a7001a802b2001b01bd000083f3421a60d2b0006816c40b1605e3031d82f4c0b1a066d06a1847440f5a00b38730830c4192a0eb7032b8198c15e6095b00a881c5c0d8a06a7089a818340dda00b1877a802b61e560f5504b782994009f016900524003600020fcd069580034000601bd086982fd4185204ab023e8118408ba045f0027809fc0512009903d6839841cf20a1d005683094225e0b57067c8375c0cb21031036283b4c02a20f1e8056c3f340f5a0a1d073c8398409560d2b00de8434c1fe200930799833d40e6a0ee9067b8361c02a20109036181bb41dea020b00c182e8413ea012500d182b9c161e062c804cc12ac08fa045f0230830a417ea0d2b02cd816940aca05ab04d6816840b5a05b300658060c184a04510887844a40b3e05a7075b80f4c0dda0ef50032c054413e9004f8255811f408be045d061482fd4037a000107e681b8421a6006503d6839e4143a009903c38309408a60b57002783ccc19ea09ab00a881bc40147019f0686402661f9a07ad050e812ac037a06e108698024c1e660cf50774833dc1fa606c3037683bd404160f508049c3f340f5a0a1d03998415c05b602e3078c813dc0ee20773078481cfc17c2078b022b813fc16e500658255811f418520bf5000083f340dc210d302d5826b40b42006503c38309416ea05b302ce81bc4010b0e750033c0794226100658065816940b360fcd03708167c1f8606ed077a8082c174201050898803ec0b3a07ab017982d0c189e078b05fc40036000601bd000083f340dc2000d019f80d0401020343030f818340b620683006d81bb41cc2027b007d8195c00bb01e507e940036000601bd000083f340dc210d30695800340b62058b02f1818ec17a6058d03368350c0d060e61064a83adc04f6065705798256c02a20fd3035381b14226a0967002dc00d40c19000d80de800041f9a10d30006809ec207a05b50888835040ce20c25073081b14000a105703088196c05b60fbd00a8800a6031e0f548006c000c037a000107e681b8421a6000d03d6839841cf20a1d001481e1c184a0b57002783ccc19ea0d4104d5805441fa60717008481bc4033e01e90132839fc17560aa3016d81aa408fe02a5019880e7c19ee0d5700658411a009f006f000083f341cc207ad00de81b8421a6105705ba8413c206202f5039f82bec03be0009015383af400fe06a90362839f41c990029800083f34001a07ad050e839e4000601bd03708434c0051) (ReplayFast.packedGroup 3 0x35e0c5a039f0490402b600020fcd0052839840102000d020581014060a0ef3017f834ac000601bd03708434c0e62073307e1803fc186200ad075b8035c095e00cf00c8827cc034a02d103018193c000a003503768052c2212111902288465c03c20bb104b7406960002000300408003405fe0305005283f341cc20d2b077981cc40e660c310869802b4032200d7025783adc080a01bd0370805440e2e0fd300f08079403ce01e900ce81b740dae06f100d0c355416e5019d8205810140e66073104f9800041f9a00cf025780c141a560ef306188434c01fe0fc3073081b8401f6019d088c811d408a21197078b820e407b6050102728128a033b0731027f83eac10720a9b078b406461f86))
def a19 : List (Nat × Nat) := [(6,0x3a01c20d806403001700a905002641080780388124082029), (20,0x3200d0055028013409202400c8050010005), (39,0x2680b402e81640aa03c01c00d4048014), (40,0x17107c83601800b805b82d01520a60500264110087040010406a029), (45,0x1f00b403c015402a005), (46,0xa083c01000710340134092030), (50,0x3501980b403a01c40b805802a813409204401e00e006a014), (51,0xb8830010004101e00dc05e029), (64,0xe106402e41520a004c82100f00710248104052010), (66,0x1f20f007083601800a004802000fa068024810407803701800bc052010), (73,0x4001fe0f907a83c81d00e606c03501700b405482801320910438210052010), (76,0x7f83e41d00e106c03501700a004c824011008403e01e00e20600248104052010), (81,0x7e03c010007d03a01c40d00550280134078030), (82,0x3e41c20d806403001520a004c82401080780388124082029), (86,0xf907083601900c005a02a414009904382101000780388124082029), (88,0x6c03301900b805a028013208804201b00d0055028013c09a04902200f00700350120030010005), (89,0x57e07c03841b00d406403081700b00548288140099049024411408804382100f0071034015409204101c00a402000a), (91,0x6e033c19a0c405802bc14c08703f81c40de04c), (98,0x3701880b0053024010e07f03881bc098010), (103,0x1b00b405482801320880438104072029), (107,0x70830c15e0a0048822009c010), (119,0x4001f80f007083601680a004802000e206802a81240780380180090028010), (127,0x1b00d405c02d014009f04c822010e084), (128,0x7e035010007d03a01b00b805802a8110078014), (130,0x1b00a9050026412008702080e4052010), (135,0x1c0c2820fc07803101600a6048021c10007f03881a00aa04c01e00c0052010), (140,0x1ec0b8054826412008703f810407e010), (142,0x3f81fa0f707a03981b00c205c02d41520a4051028013208a044021c0fa029), (156,0x7f02d81600a6050026412208702080fc06c010), (164,0x1e00e106c03201800b805a8280132090045022010e08003e81c40aa04d0248104052010), (180,0x2000ff070836019a0a0048018009c010), (194,0xb883f81f20d806703301900c005c02d01600a9053028013209104382000d806802a814009a04101e00e0052010), (206,0x52028013407f83f41f20e907083601900c005c02d01520a004c824410e08404001e00d00550280104078029), (208,0x14c08003fc1fa0f907303841980c205e02880f806c028013408800c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x715003d816d4194a059d017982d0c17c6040b00528052c0b5200b3005681eac021d00ad8257802b20167059d014c816940b360bfd007c8168401ca02bb0427810a414ad00ad822781ef407960801070e40296068601d500f28079c17fa00f9043d81684023200818233816b200f705b1073581c540b4605a502cb83d6c0b32059b05b681a2406860f8f02b2812ac10de003700f28049c04c208ef00ec821e402ae014b00ac81c140b520e2b00f98114c04060ab3024081c0408c20d9302d6400de06860bfd007c830840b41002f84d683f4c03ca0fd705fe800dc005e0a7c8022c26b41f1e05b102cb815940b4a059b02cf8004423a6020b010281a9c0b6605a7025784622006b05ab04d683e3c021a00050362816c40b2e056502d28166c037a06e10145809fc04f605b302da820bc18b21119042e8113c08a2044d02cf821d4019a06ed001a82c4403c2012504b781aa40db606a70734839cc07de01d7043d8109c11fe05ac8006c06f400020fcd0869802041a56000d018283bcc008a05b102c58178c0c760bd303368350c23a200b28022c00040102000d018280bfc000601bd07e681b8421a600a50730801ec0516027f013d80a24015a0cf506a0801141dd206ed00c8401160512027f0779826ac04f60d4100e28355c1a220109038b8054405160d2b022781ef41b3204810717833dc08c2046500d18361c03060ae7008b8079c027e018100eb82994119206a900a180a9c02fa0b29002280b6a03230ef304d5807141aae0d11038b8054419ea0d2b00de81b841dd206c30066806440e6a01c100eb8078403ce1197057381144108e0d8680c8c3ba41de609ab00e28355c1a220cf5069581f0c0f820191057380494027e119702288120408c60461067b8074407a2088d078c81aa4165202a680e8c0fec0397049b045340716073e01c381f08225a03830783077480544039601c90793835c40522030f01a48209c07f608bd024e8361c09020ae70228802c6024a11968056c01ec0512027b013f80a2c00020fcd0052839840102000d020581014060a0ef306958000c037a10d3039881ccc186200ad075b802c405a2064f032c8196c0d8a000500a5827cc22520eb101e8803fc019e0603079b844640dda020b03298465c01b70125071b402c600020fcd004080034060a0ef3005283984037a00030202801ec0516027f013d80a24015a0eb7039981cc4081606e108698054401b60fc3005881b740dae06ed0308841f40c1e0b7300028068c224e002f071f4036e0e2e015107e683bcc1cc20eb7069581cc40e660c3100de8036c1d620dd700e0800140d4e0ed300718075a03830665075c8072418c100db838b805440e660731081e83afc0f7a01a50362800140d4e0ed3006bc25dc1d5500b1838b805441f9a0ef3073083adc01020d2b039881ccc186201bd03708434c1f8600ff0067802c401b600d700e48075c03c201e700e0827cc2252111901e8811441e6e1197078b407061f86060f06eb83bd401bb000507eb4035e1f9a00ff039981cc41cc20ef30695831840bd200d702fd4036e01fe07330398834ac0c0a0665006bc3bd413e61129088c80f440346020b078a83c84176900b187e183afc0cce0611000281a9c016100ad839981cc41a5610d30798844bc0c0e06510337819c41f8600ff089480f441e6e0f7508a6819a4176a00050833401ee00020fcd0052839840102000d018283bcc06020d2b0001806f40dc210d300568036c19ea0d1100a881c5c02120fd300f4801ec0dba06d7037681bc4026209ab00cd8068c095e044f058180fec114e0323047581df40f6a07c9015581db200f7000107e6806f401b600a507308344402a210d3067a804240dc2000307e98079c00f601e900f281c5c0102000d018283bcc05fe0d2b006e81cd40f8607c1007d8035c0956019105738355c073e03e1015281004034f06a90754406461b0e04610065c0f6c1b1d007b803d8032c15f6087b07a2403760dc201bd0001800041f9a00a507308036c1a220fd300f38079421a60cf5008480544015a0081000680c141de602ff069581e0c032200fb006b812ac034e048102318118419ee0d8708988037415ce0d7101888355c0542030e80d3c113c08a600a302f24064600f600cb043d804e610320d86806dc02b400020fcd0052839840102000d020581014060a0ef3017f834ac000601bd037081cc40e660c3100c883adc01b606dd036c81b440dae06f100d380b440c9e000507698259c027101a7839981cc4037a015107e9807a4026201a300d28375c000a0ed307eb40696095e044f05784036e00020fcd0779839841d6e0d2b039881ccc186201bd03708036c0c9e014b009c8079403ce01a5030a8032c20c1013980a581ccc0e62104f047780754156e06df00e182e0c0cb500db800083f341de60e61075b834ac0e6207330618806f40dc20151038b83f4c03ca01e700d280704027204ab006d8069c0c2e0ae7030d81184107203db0272820ea034f04ab039981cc4226200dd0630817c415ce084902fa4036e01b61064809cc1b84027201a700658418c0d8a0ebe80e0c34ac0dc200fb046b801ec0196083707ea4069e01b6013880d2c0aec11be0ecb0004804820323000107e680204001a0305069583bcc014a07310399830c4015a0e610001806f40dc210d30328819740e2e0fd300f2807a4034e01a500c8819c403720463046f8138c183d01b9873d8186422620c6080d3c19440e660731036e81b5c0dda06f10337812bc089e08eb057880aac07a60f6308a6406960dc200fb046b8032c121e061880c8c1ccc01b600df0072818640be602bb058f8119c1a9a0a048056c00041f9a00a5073080204001a0305077980bfc1a56000300de81b8421a600ad067a834441dd2015107e981b0c019a06ed077a8078403ca01e7078d8465c01f604af02288120401ae04630230833dc1b0e113107f182b9c1ae2000906ab80b6415fe076f078a4035e1f9a0e610688805441a821043006f844ac0e6a0d7106c382b9c01ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2db03d6839e41cc20a2f02aa81534050600d100de81b8421a60e3307e783444171a0151038b8042403ca01e700f4807b402420b81063383124000a0dd902578003419060035036e81b5c0dda081d009883ba40e6a054703c380aac089e07d1058180fec114e032303ba815740f6a07c9041781222006b00f5007d81aec18ca00608006c1a441ec9000380008434c0006000d017780bb405d202eb02cd816940b5609ad02d883e3c068600050086800d4008a007b037681bc40b6604af06128113c080a0ebb0710401ee0002000d017780bb405d202eb0869816ac0b62034304d683e3c000a010d0001800d4008a078702d1816940b2e0f5b02cc8166c16da06890362806f41f9a06e100178169c1cd6) (ReplayFast.packedGroup 0 0xc3))))
def a20 : List (Nat × Nat) := [(1,0x7083601900c005482641080780388124082029), (6,0x920450218108023), (23,0x1e00d806002d41320900440210100071034015409a04902080f00600240100040010005), (26,0x29814009003301800a004001b00c0050026811008203c01c00c0030010), (27,0x2800ff07c8300152099048021c10004101e00c0040010), (34,0x3841b00c005c02d015209e04e024010808003c01540880410148080020008), (48,0x7c83841b00c806002e01520a004c825412208804302100f207102c01540920410148060028010), (64,0x1f20f705b82400ac010), (88,0x14906c02e01680a004c82200e805501e00e006a024), (101,0x1fe0f607083601ae0d20630218108056), (107,0xdd06602100d8055028013408802400a0030010005), (109,0x135064015c0aa0500278124088008), (110,0xb8821009a0490148090028005), (156,0x3e414609904302100ac036), (210,0xfd07c83841b80d806102f01700b505482880f8078), (211,0x14c06e833011a06c02a814009a044), (220,0x2800ff06a030016c0b0054828012208804382000a804101f80f0052010), (225,0x7f83f41c20d8068033c140060), (226,0x7f83f41c20d80678280122060), (229,0x8003fc1fa0f707a037c1b807c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f041c819ca006710ad06634000e00020fcd03708434c037a0003006880a0c00c200a502cd816940b3205a302b1815940b2e05ab04d680634006602ef017480bac1baa0bdf075a83e3c0b66059f063f81b14000a010d03de81e1c068200fb03d7812c40ffa00f500a5805440b5205a701e5822a41db20493040280c2408aa0eda807ac063402420b8f0093835e401ea06d706d2403ee050605ab00c680bbc17be059f01a081e1c0b6607bd0174826b405d60f8f00868165c0aca05a507e6801ec0b4e03cb0737816d417ba05a1017a80aec168a006f00a5805640b5200a7069780c4c16760c9d019a80c8a014f0d5301be80c2417c6080e8037c2f1c024206db00f38227a0067000300008434c014a05ab00c681694154e09ad02cb815940ac6059902cd80184050600d100de83f340dc2006f01a08167c1f8606ed00ff82f7c1f120eff0837808ac12b600390019808fc04860c7f016f83b3c014e00fb049580ad40ec200e1837181aec13b9006f80018000421a600a502d580634135a059702b2816940b360061014180344037a0fcd005f81e1c00de07af027a8152c05b21031048782f041c4604d1015580c240b4205ad07c7810ec08720b93036280014021a03f70122825b40a8a0121035383a04029605a70091816a200df000107e6806f40006028300308029421a605ab04d680634017e078702cb815940ac605a302cc816940b3600e102d38365400de010d0087c256c01230ecf07c7831fc0d5606ad035781d9c00ff092b04d183d0a00df000107e6806f40006028300308029421a605ab04d680634017e078700708169c1b2a00d103708043c02ae014b00ac816a40246022b002c81b14000a0ed30037825b40db60ada802cc3b3c1f1e06ef071180164149d006f800180a0c01a201bd00008434c014a05ab00c6801841f9a09ad005f81e1c01c205a706ca8043c02ae015900a5816a40246022b0121808ec0b4a06e10362800141da6096d003f83a040d5206d7003780f3c01f608e30048839cc0b3a0be305a14048e0b2e056500fb808040b6607bd04008225c1a6208bf03da82e2a021f01bd014180634017e0d95006881b84188605b303de80f2c1002010f036a81b640db60117076783e3c1c461077002c823c2022f0005076982f1a021f06e100c680344037a02830621816cc113e090d05868079c0402107704e780b6c01f310b502da40386037a028300c6802fc0aca00d10370805440e2e010900a48243400f605b300ff80804000a000903de80c841c4602ab07c7402fe0b3e0fc307a040296000602830068806f400020fcd03708434c0f5a02ed0730839e4014a05d70318816f419ea06510618805440e2e065d005f80cfc068202fd07e18181c0dda00e1082f8076c075600e580e482c1c0be500e1830c81eb40dc201e50831806e401f500bf88698029400020fcd03d6816f405da0e7902eb818c41862065d0730819440e2e0151067a815fc00c20003014180344037a06e1082e83ea4171a0b0d00f28079c017e010b04ad84534192a076103a8824a4170a0f0b00708394c123900e182f9818bc0c620941049d8252c19ea05d502eb803fc0c0e06ed007d82b3c1cf600e1077e402fe02461077008b820e40cd100a5800080bb40f5a0fcd073c8398400c200030141806f421a6018d005281cbc1d6e00b301a083f0c018200bf027a80eac1d220907039e803361e2a02de8060c0b441f120602805fc0634050601bd0370805440e2e007b05828001403fe107c8059c3f340f5a072f0176839e40e6207330618839841d6e018d00de81b8420ba00b3005f80b440c9e06c5000283b4c0296012105e38079c0db6105e805fc1ccc0e5e0731017680a0c01a201bd0370805440e2e0b8d003d82c3403d2000500048319c12b602d90487820e41c460c95015583df41ae500b380c680a0c037a06e107e183d040c06107d0002801ea014b000300c6800041f9a02ed073080184050600d100de81b841a220151038b8042400e6033f01a0833dc1dd201ff048682f6c1106107501238069a00e70fcd0176839841a220109038b80544031a07ad073c80a0c01a201bd0869834ac00e604f501d58220c1d2202d9016d8241c148a09c5035481e840eea04d1078a837fc0962105900d18209402620e8100bd834c40f6a0d7c8039c34ac0212071700a880634050600d100de81b8421a60b0d05c68243400f6024d00ff800241dd202db03c383d1c04ea078505308378419520cf7019480c2200c30003014180344037a000107e681b8421a60343027d815340aaa0a2f0030815940b5609ad00c6801cc05de02e9017583e3c000a010d003d8169c014a014b00ac816a400220e6b03788157c0e2a01f705a380a6c04860261011a821e41c5600ad8134816d20023059f00ff80042014b06e100de80634000a010d003d8169c05de059b02d2816640b460f5b05b681a240aca02830068832cc024205b307358079c095e03cb04008167c20d20010803dc2e3402a208648039c000421a605ab00c6815540a9a04fb01a180a0c01a201bd07e681b8405b202db08188243c09a604db015a80af40e7a05a102d68086c00e600770155839ac1f1e06f102af81c5403ee010d011a8093402020243044f807640a8e00fb00ac8153c11c20a0a803bc03440b3e01ff060c8150200e705a10347806340aca056302d1816640aaa02830068806f40dc205a7075b82e3402a201e300f3809340242023500398001403fe01ef0060802fc190a05050371831ca00c30343000083f34000604fb051781554037a06e1086981eb405da0e61073c80b6c00c205d7031883cc419ea06510785830c410720b8d03a8819740cd201e708a68001410350061800083f3406860003027d80bb405b602d903d6839e41cc20a2f00de8434c00c20839015a81cf420ae0eb7078480a9c1d7a0869078a81aa400ee02d100028450a00ef018d026981554037a0fcd037082e341ce201e707108048400ee0fd88030c000c031a04fb000083f34068602ed016c8134c00c1) (ReplayFast.packedGroup 2 0xe3d0872401f61f9a02ed00198033c1f8607ad073c839841d6e0733039781cc421a600a502c3833440caa060b0030832540dda0ef5003e8020c12b6110b0353825bc162100a5817683f34006603ab074882fac120e073d07898183200c30fc3039981cbc0e6202ed03d683f341cf20e6102c3833440caa0f350305832541dea0af304ad83d540306))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa5800080bb40f5a0fcd073c8398400060033075b81ccc0e5e073103708033c00fa033f01a180c1c0c3e067b02c582f4c0c1a03ab0441832540dda09ed035482bcc12b6) (ReplayFast.packedGroup 0 0xf5833e819cc184a02bd004183b2c022d))))
def a21 : List (Nat × Nat) := [(1,0x3841b00c806002a41320840388124082029), (8,0x30016809004001e40aa0410148080020005), (25,0xe1054828011008604201e00e0010), (44,0x7c03841b00c005a8270132090044021c10007903a01a00b004101c00c0020004), (48,0xf007083601900b805a02a413209104382100e006802a8124052010), (55,0x3c019007903881a00b005002481100820300120050010005), (57,0xf807083601900b8054826412208604201e40e20550248104052010), (59,0x5a024010007903b01a00b005502080a4028010), (61,0x7803200f2071034016009a0490220104060008), (62,0x7083601900b805a02a413209104201e00e00550248104052010), (63,0x58106d030814405a02100e804401e), (72,0x15541840a204e02481200870210088020004), (82,0x1c20d806403001680a904c824410807802a8124082029), (83,0x1c20dc06d83501a00cf06683201840b805482981480880420154098049), (86,0x1fc09003d81dc0de010), (89,0xf807083601900b8054826412208704201e40e20550248104052010), (95,0xf806c02e01680a004c824011008704001e40d005802a8104052010), (96,0x7c033016808404001e40d005802a8130082024), (102,0xd806a02d014009c04c825812408a04402100aa018), (112,0x6622d482e814409e01f80cc044021), (114,0x1a80d006102881400920488228110071037815009e010), (122,0x7c83c01c20d806402e016a0a9050026411008703e01e00e005602a81400920440148090018005), (124,0x3f813209704801e40ee010), (135,0xc20510270124090045021c1080420110040014004), (139,0xd806402e016a0a004c82200d005802a81400920440148090018005)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x28506bb816ca007705ab00c6806fc0aca05a7075b8312402e205b300cd8068c096203f7058780eb40b5210770573828a405b5000984d6804140b5e07af0869816ac0aca05a502cd83f340b620343086d823cc0966040f084b80b6c05c605a7075b811f409ee018f001d80024184a0c4d02d9816d40de2071b00cf8020e04ee01008004c16bc096605a502cd8200c01ee039d02d480eb40b4e09ad02d58167c01fe0f7507cb81dcc0ee2019f02d981ff41bfa044d03f1826a2000b0003000083f3421a607ad0176839841cf2008300df800240bae063102bf816f40cd60cf50328830c407560883074882fac0cba0907035481cf4051a014708a683acc0d8a000500858325401a2034107668369405c500d188a6833d40bae060707ba80b7c032610dd05e340026010601bf000080bb40f5a0fcd073c83984000610d300c6804840f0e03410695803440e620733075b830c401be03ab044183a4414aa09070522827140d52073f039e80a340012030901718100c081202b300a48042405a2064f0362825cc1dad0109839981cc4031a014707c181b1412e20c4900848199202930d2b00c6806fc20ee00fb00bc8467c18920e4d0084c12c4137e0d7c806fc3f3406820d2b02c3833440caa0f35064a8256c0d4e00fa8068c0484010600d1000080bb40f5a0fcd073c83984000606e106638344407560883074882fac148a09c5035480424028e014f06ab8305405260d4106b8809e401be0143067c81bc418060c3a80a1c0eac096208970091c0e4c1b590109868880424198e03ab017680d041a560787006881eb421a60dff02588048c027e0143009881dd40efa02db027980fe20287018d00df83efc1d0202b3016c404fe033601a301fb404c603ee0201013a8124c117e012783da8209202470cc701d5809e4050a0d41044b83054140e077d07cf40486010601bf00688000405da07ad07e6839e41cc2000303708434c014a0731039781ccc1d6e0fc3061880184067e034301838045c0756088307488241c14fe09ed035481cf4051a0f75025b80b7c213601ff08374045e031a01bf006881b840b0e0cd1079a8182c0c3a0c950376807fc15e610e100904018605da0fcd08698018407560e910483804360e7a0f188052c0634037e00d1000080bb40f5a0fcd073c839840dc210d30663834441dd203ab044182fac021206c3035480294067e0307067b829fc13da0cf906ff812dc0e360c6900a78404a014b0ee900ff81bb41e820ef508cb812dc04fa028500bb80fdc1af609aa8041c0bb40006000107e68434c0106066d05f5819aa0107000107e681eb4000602ed001981cbc1cf207310399830c41cc210d3075b802940f0e0341007a80eac11060e9105f5829540d52073f02c582f4c0cae066304d280c24192a014700418256c01f706c5008b403d6068202ed03d683f341cf20e61001983adc0e5e07310399830c40cf605870668819541e6a0661064a82bcc12b606c5035383b4c12ee0973072c838dc01e9) (ReplayFast.packedGroup 3 0x14f83fe81ef40682078703d7807dc04020d790698822fc0556080d044081ea40fe609c3056182dd2029704fb08188226a006301bf0000804140b5e07af0869816ac1f9a06e102cf83f0c0dda01ff006880cfc0686030702d0800c40ffe03a304098287c096e0dc102da400c60b56059f00ff806340b5e05a700a4829fc075a003080a4c16cc028f027d001cc29741875003182b2816ac1d6e05a702cf807fc031a05af025881ff4174a05a90090800e4006202df015e838240b590125810d8381a024305a702d58167c03fe06ed086883bfc13ea0221010d80a14034605b50085c22f40b5900d18869816ac0b3e01ff037683f0c031a01bf008283f341dea11970092805dc00761101005f812dc04fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d90159800ea02af0fcd02d78166c0b4a05650869816ac135a000900a781ff4096207bd075b8052c0f0e07af02cb809e404fa05b504f08315407a203c901f4822040f52015705ab837f41f960ad7061b4055e0b6a04b100df8434c0b56059702b2816940b360fcd0204810c413e604a1025381ecc067a076d02d08388c043e107700a8c09141c09) (ReplayFast.packedGroup 0 0x3b875b80634037e022b07df809140492))))
def a22 : List (Nat × Nat) := [(2,0x3841b00c806002a41320910420124082029), (4,0xe106c02a414009904802100f00700248104052010), (24,0x3841b00c806002d01520a004c824010e0790380124082029), (28,0x7e03e010007d03c81d00d005802a8134082038), (29,0x7c03c41c20d806a03301900b805a8280132090045022010e08003c81d00aa05002480e0052010), (48,0x7083601900b805a02a413209104382100e006802a8124052010), (65,0xfc06a01fc0fa07403601700b00550220104078014), (82,0x3841b00c005a02a413209104302100f207002a8124082029), (104,0x7883841b00c805c02d01520a004c824010e0790248104052010), (111,0x1e00e106c03301900c205a82c01520a2050026411408403801a00b00550248110052010), (122,0x3c01c20d806402d415209904882100f007002a8124052010), (125,0x6c03201700b5050026411006802c01540a004902200a4018005), (132,0x7883b01cc0e4070835019c0bc04f027012408a04382100f205502881340920440148050018008), (133,0x2000ff070837014009904801800ac010), (134,0x3601a80b805a0280138099047822010e084), (139,0x3e01e00e1064030816c0b405802a41440a00490228110079038015409204402080a4048010), (144,0x8003e01c20d406602d014009904801e40d0058028011008203801b8090028010), (145,0x10007883b01c20df067824411e070), (146,0x14907c01e40e806802c015c070037), (147,0x7e83ec1c20dd059827812408a), (152,0x8003f41d80e105e02e016a0a404f024811408604201e40ea055), (159,0x8003841b00d005001740aa04d), (161,0x3f41e20ec070836019e0a0048823c0e0060), (163,0x3f01f007d03c81d00d005802a8134082038), (164,0x7e03e012007903a01a00b00550268104070010), (165,0x3e41e20d805a82a4140099044021c0f2029), (167,0xfd07883841980c205a82a4144099048022811008704201e40ea055), (168,0x14907c01e40ec074034015406e019), (171,0x3f41c20d806883301900b5054828013209004202040e00500248104052010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2285 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2285 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2285 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2285 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 56, outRef (256+i.val) < 2285 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 312) : outRef (i) < 2285 ∧ newAt (outRef (i)) = (i) := by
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
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 312 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 312 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 312 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 312 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 312 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 312 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 312 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 312 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 312 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 312 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 312 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 312 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 312 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 312 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 312 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 312 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 312 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 312 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 312 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 312 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 312 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 312 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 312 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 312 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 312 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 312 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 312 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 312 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 312 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 312 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 312 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 312 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 312 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 312 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 45, newAt (2240+i.val) < 312 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2285) : newAt (i) < 312 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_18 : i < 1152
  · by_cases hp0_9 : i < 576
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
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_13 : i < 832
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
        · by_cases hp13_14 : i < 896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7590
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7590 < 312 := by omega
    have rr := routeEq (i-7590) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7590+(i-7590) by omega]
    change Replay.Sat f (wantedMask (i-7590))
    rw [ne]
    exact good _
