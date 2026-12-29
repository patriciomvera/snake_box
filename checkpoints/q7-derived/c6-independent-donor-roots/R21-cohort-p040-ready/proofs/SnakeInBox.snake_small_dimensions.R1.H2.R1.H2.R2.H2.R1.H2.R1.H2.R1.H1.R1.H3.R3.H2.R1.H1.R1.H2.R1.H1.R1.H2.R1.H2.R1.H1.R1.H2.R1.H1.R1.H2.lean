import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x59012e09564a427bad759164f5dcf31897e63111c72fc47163891c32d50710b50587ad64260b4e0f5ad243d4b4829498f120a63e48a9f790c285e43107903be85f076038cfce0e006f9f801ba0dc10f08904744e009086e03681b10d78e106fa0ad055829c34419d else 0x9907ea24e1f889307da23f0e9087c3dc2170ee084439c20f0e6872efa37bfbd0de2283dad6a2b50da861534a9054abfedfe2ff64eab49de1cf0568cbe5925abed4962f2d24ebca5f2af9178fbde410a0e50448296ec2d7f79dbc2dd01e3d5fe7903ce6efdba2dd0) else (if page < 3 then 0x422211a269133dfeef8a7f13eb86b1ef8f7e7c13e220090028084004e7a73bbc02c19d9ce631f33979cba3de74b9704778e3f1dd8ee1d58e4f1e93a4cb723b3bfc9a292f8a2312edfdefcb7c3ba4226116249bbf1df06f4778bba38678d1c69234c1af8d5c72311e else 0x70839fdcfd400a0639f680ae7ca01703b813c00dfb6fb37cbbcadd4b685b72da56da36a2afd3869c4ce2ab675ab9aeb5366b8d3fad935326b7359615b0a98b4c5562c315d552aa04e1a76a69344b9fe26a25cf3f0971c81d2ea9678fc4f9e3ec9739f047d7827bfe)) else (if page < 6 then (if page < 5 then 0x84b427ec610a4b1b5b4f84fc26e126fe5fb6fda7ecbf5e009c25e11f02f805bf8df3bec1f7efb17db5bb2dd4f9bac9d943845c1ae0b702b803bf7df6ef9b7afbcbdd53d528b2f607af3d61eb8f59a335196cf96777985151e42f29a27d9e9e59453a28ef72cbf3b4 else 0x63c3201681857d05e82956197fc8c65cf2ee9c9cc061c11c28e2471a3c11d188cca22141106882cb021ff093848440e5772b984740b204aff1945bfb9768bbc4d226a148f08584029314931f98fbc1e60ec8dc397c46dfa306509b8414216c6b090a97425213d62e) else (if page < 7 then 0xc2f45130bbad9d6c43761b710a884603220f80a885e02337b05e80540333579add256a13491010cd7e9373559acd24ea5f497a83cc2660f3039827703b5f2d196bd0b659f2d5966cb4b909ca0e4774e3721bcba6467e642b425906c8464170f8c7b642320d8eec81 else (if page < 8 then 0xaa3ed5b64d9b6a5b66c7637b40d8bd27f34749bd876d3f61946bcca6637325443cb765c32db3ac9bb4e3e72b92d9c9649b5db929d84eb9f257b15d74ec16673334997e44b21badfd7ecab257b2ad9594bfb59b247924499b5f9afbd7d46b635f1b58d8eb1622f85f else 0xdbcede2ce5681b3f6a23683682d476d176eba8cda1ee3acb3656d3cd9ab4f1670d3e6db74f7a7adc66976c4561fb0e591ec8b5a1ad156fab83a50ae1695f6415c0d2957176435c3d2b6c7f451a27d166897455a29d130003457518a90d47aa3b51ace46c9738db23)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x49b24d5266930497a4a124a87043721a90d08673f91fc4fdc7ec3611b00d7e6ba35918b8c3650228093f89f24f8bd7decef6bab0bdb6ac76c17b7d596d876c7ab3db16d936cb7a4bcede73553aabd556e16ec175fbae5d7b541b57b73ea6f703a8fb64db12d8f6c6 else 0x627b135896c4a621310187ec3e61eb0f1870c3661930c185ec2d613b09583ec17608303d81cc0d606302d814c09604301d80cc056023009802c005ffaff17f6bf95fc2fd57c0bdf5ef2f757b6bd25e7af11786bbf5dc2ed528c9454a1a50928093f49f24f5278937) else (if page < 12 then 0xba35a915dd5f49eb2baa5911c6573c1995c8e4eb4ad7ba78b1c582216dcb6a5af2d59680b385902c715f8c0e5722b81594ac655230314fcc0b72a2025a508075e42014f107fb3211fe4a987f71c41fc902a0863f671d0fcc7e46001f5b1a98d0c6362a314d8a4c51 else (if page < 13 then 0x945ca2650f28593ac9c64d91748b945c22d715f8adc55629d7a1bb3432ad990c9b12cf5e18b1c986040d606502f816c09a04501f80d41b5d8aec47603ae1d5eead7553a91c5ce2b714b871c28e11706b82dc02e536fa37a9986cc2660b2e196ecb4659b2c595cca3 else 0xace3f3890cfcc241ac708fcb1964c11fd932c8a58983e5620ae156f27349e299f3f351ed3ba9ab7cca76d3529a14cd921c17647805c0fc47d43e90f807743761b710084583e9c4bb7cda3ad135d7aea572e847421a1050727773ba9dc4ed675d31b98c4c5a625303))) else (if page < 16 then (if page < 15 then 0xcd7668b3378ccccb5fd31d57f0c2d6137097843c20e0faffb7f1bdee1730ab846c1ce01f0037f6bf75f39bbcde19d53781bbf64c97d55665f3598aac563d92d25fac92d9627b564881d6521890c185f42f5cd6fc54d139a9f28c926edb241f30c916ed2ef8d34bbd else 0xd0be86b5c9ae3db9edc35adad5db5eb536d19e8cfdeb033f3b6cdb4ed9b5fdb52d806d4366199dd3a666b53d99cd39ea5b4e5a95d356a63475a1fc90687b4378e1c7b6a8f1e58efd02e9831e38f0d1ee8df46da02c0168033ed9f5c81e5972c9900ca863b71419b5) else (if page < 17 then 0x818beab11150c669373255ce322f4b8f2c56358209e7b91b2da7cedb8f73aa36271633fd9d25e7420e269c9777747e23451aed9479e5d15cc772bc53cba6af8e4fa79e53717447aa8b8d993c961367a4b4f71fa6bdc6ee2f625b11dc1ec436fba40d81e8ff605b7f else (if page < 18 then 0x7a15851c93054a9457e9b566e847938fe9a75194661eba2263454a4492a4936b6c9db92132d60195c10da1a564b720b5a1ca5761b4fd3ca0f78afd0e580ac1d75841d5da11dcd85c3fd47238e2409fd91933799bbc0ab5f60925e06d3214af8f3e2c0c0d4984147d else 0x571a46d5903d559d2c1d60ab0658401a487243821b85642ac07d03b01b80ea07803901d00f807e03801ed378adb4cca66004c042093d54615f0bba3a4f727bb7a6e24711b87fc3ce1df0e7870a015a9d3b65a58db9f8d42665a0d74641f25af288d30441dab36d86))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x2fbc2e9172f462e41585c6d5ebbec401ec3ce51b9a967cad561bc3cdcd22a5750ae758030351802565778f6d9eab2e15e73d65a847397125d97cfcf657d536c5b946565f2cb12ebbe85d768027992fc970f1848e6c4c679eb3f1a38cde0191be5b8b7d12f281b0bc else 0x1b7809f3a19cfbcdb67d176573966cdcaa9b6c012f624b18740ed5c94c4a60e2046f14c9f72e2795f9eacb6c5c6239ab5157a52d3cb1e6b3dee3578b378dddb6182e2c6951ed5e77179eb6eff3237a89305bde4b42283d2ef7e8c3c58e2aafc653550abf51e948ba) else (if page < 22 then 0xc3d03699da31a418391116f3e1ce8dcf53ce7237f50a5489107d765a6e2bcd35507fea7ea22d7aaaf228a38304c7c7e4f2ef19792e896f91bb0652d8a3fd7dc8cb72a086632b2f71b95a1f4b9797bcb4762fb72a0963d822f3305618ab5fa6b0fae47f5865e3a36d else 0x44723b59aebfe95a01ad1e350184ca33d1b0db68be5fb056c5e3213234b0c24558c3d85f4b717369f28151d974f8c5873ddd233f6c262b7158194e26b916a0c5ccb4cd0cc3ea0d672566e67f49b7d2760b2fd6ad556d0a7d21c35cb94e7c4117878ba667c14500ea)) else (if page < 25 then (if page < 24 then 0xae437299527ca370b935af0dc9a7d342de91078cdc0b74f6f5038d2338cba831272ce5e067d0e4b4dddf9aeb6aeb61d41dd3ed0c8288d52a246eea81292eabb50ac15b046ccca0b35b4ffa2a28536e5a0ee0be5a726b28223fd876502290d7d0d97c583fead256a3 else 0x93387ce122d5c574805e8908c845a889da09014ff576816c9fabd2d1cb39b1abca38e732623ba0040ed402602000f807003601a00b8054024603024c2cd5751be1d04b55e7a3f84cf609b3c08fa4585a7ae2b058b064ad96ae351392c262e6029113062f4527a44) else (if page < 26 then 0x383a3dd6494bebca53e1d4caf2472dc08a3f31d809cb42580245b3d8311b1114cb48ddc0932d30a059302ef98906c561be14315094a3601c5515e1d2e33c082a2104703a0326d3181bdbf5d902db9de0745af9406682814856b5f32626388f7b1acb49d76ef64e4c else (if page < 27 then 0x1f048d0532f43452cc44dcb023419a9040ff70009e017944919e0b7053a614fa29d6b58a3f2eeb908c842e62eecb9c53dee895ed16c93573a88421031c89a09974051c4e13eb178c2a094711f4263829f2cf8f4bda045439dbacc81360b72a1f78798ba2da4f888f else 0x69e9759b5a1372aa3448b465816c195c4b665822da163566858fb53a35ae645662f816b4aff51042553d88c71e1018017699420950f0b81ac2338b038b5c69f0cc7ee8ef8dc8b3b09f0025f7b017a9253ad18f1e6c14d8583c15fd941d745eaa449b10aca04e23db)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x73739b5c60d49a34052245872c906a0cae1d4c5075843808653c8404c269af4c7add3f780c14df2ccd73435d8cb453291adfd8c1ad443b15a43ab9ea5a0d35f3ed2e3852809c8541f40f98573721c59cdb71516b81cfca84baa56e2f4168b1beec97c595a0f7695c else 0xc9ca5424fb7debe2160311c5869be5b4a2b94ec3cac8d642472909544ac1194cb16c4dbf04e91c7345f19c1c3e7a091a32ffeda4a116739aac59a172355c2220ca05e9790f508cd3d9ba089008b43d51904f640bcb89344736ed7b0d9044eb6e7fc2ec5dd87460e9) else (if page < 31 then 0x2d90b329ca17f3e89a2cfb120f3451a2517c55f09e901805d6523dc814cf4a04407b83e1d4e0583c44c0a2ba7fbb3145e6f8b2fc2d262523610b766220fa70406a749a668c090934171476c7a0a204e22a640b679a2059e26c18934dcac11606cc03c935c2b99631 else (if page < 32 then 0x6c7b6b86e254a57d97362b254f2bb1e08abab5581d0c3c64ccee4a3d902c75a5a636baf5b5936e445092dcb447981a0df16960678b68df97df16617c1ebec72533294027cacebbb19d3644c2abf4bdf17f2bc475941bc69d62a9315a0dba04902cd19d89869c2562 else 0xaf81cd9cea61d309474cc4031c19109ad10b5c63e698798f8ef304195bcb7906e777a7a84cd62aafcc9b6bc31758a7cb04b58559755909dd5169704d9540b1118674a816809ba7d2a6a4c924cc765f080d10965770c914d8ab69198d33634a8eafd48baff4a92daa))) else (if page < 35 then (if page < 34 then 0xe87f55fae1c9fe56f4e79afc91e6af50faf5c8ce4f72238ffcd4ea15a16d0c25c02e1a9c31a05f3c5d3250fce7a0c6062c00c78d1d6832445a1cc94f05ec2d6c74342061c6290d81998cd1fd803535161dd86a1905e9cf0596cbc9a858b08296611305cc40e68613 else 0xe6273dba25d09e89f413a15d15e84757b94fc7eebff46390bcafea47607a3dc6ce4df2fb8ebcc7e7371d39cfd62e86f603b0fd0ee3872cfb09c5de9071c7afdcaaeccf4779c9cdceb0f4cb9e9cdbe33726398dc86ecdf1bfb3bc64e31f1978f1d58e6d71a79cbd9e) else (if page < 36 then 0xf3e78dfc47e4ff4af9cbd51ecdf5576d3d03dd9ed6f6cfd29ea5ee3785fc3fe32ed5f867d47e5af1e7b4fd4ded0f22f6bbd0ddcfef2797fc63e3df5cfb6fd6fdc1f6b79dfc3de3af15f2439d7ceae8cf1ab94bd3fe74f403a37d97e8bf4539b1d4ee2e730ba17d11 else (if page < 37 then 0xf2876a3b53e49ed57823cabe04f01f6efbc5df9efdf94bbf9db5eec76c7b79ec9ef8797bcbbdfff2e799fc1de2ff007b63befe0ff02f833bfde6fefd7883c95e30f367a77cc1dd6f4877d3d65e3bf657907cafe56f61fb17bcbe4cef6fae3c8de87f49f8fbd23dd5 else 0x7b7bc03ea9f33798bc1be80efc784bc0fe06f32774fc13e9ef53f7f7c15ed7f30f6ebc17e02f0af98fd2ddb9))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x1c207d0040c603a0211d503304003403e0491bf02904a0240282190500011fd06604e1ff0970cc08d10f01104300900605900d1a906e21a1ca20307f05818e21e07e01201a0c00100c402b0b00ad02001e07401608001b00f03b1530810ff00c else 0x5e04c06a0071ce24e0000030760620aa14e0140e80ac03d1d41661565231ba04106d0720e70ca01803f18c0a200203204d04212619506322304b1c00a315900a06006100b09c0540052185dd08a17402c01f09f10d1f401c08c9551551fe06b) else (if page < 3 then 0x1d0390520690920711af0830860ae08702e16b0b10f718803c10006c09e24405f09a0e60f805c0480ab14805d1700640cb03805702209405604401900e0230980964bc4b41520b704507c0470ce08e1b31b20c105b1ac0700dc0df026008065 else 0x130c90770460150350371b806820107b08505a220067))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x643570af043bbe9ec8cfc9363860cfcfcfb4cf4a0ecf322fcf82cf30969c3a0b490abf4506129865cf08ca73ce13231005971e00525521817c204f3d78612c79 else 0x18143e8ec4cfcfcfcc77cf09cf68ba85cf1c69ad407dbcc6c02a80a05b765354aa7fa2a687c21f179d9acf50cfbdcf2dcf295f7e593134a58dcb8f99225e6a37) else (if page < 3 then 0xcfcfcfcfcfcfcfcf90cfcfcfcfcfb20dcfb60c71a475cfcfcfcfcfcf5762cfcf48accf51cfa9cf952794cf9bcfbbcfcfcf8b2544cf4ccfcfb5b7c3cfb8cf0207 else 0x1cfcfcfcfcfcfa7b1cfcfcfcfcfcfcfcfcfcfcfcfcfcf7267a8cfcfcfcfcfcf83cfcf84cfcfcfcfcfcfcfcfcfcfcfcfcf8ccf269f66cdcfcf3ccf0fcfcf8811)) else (if page < 6 then (if page < 5 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf5dcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf24cf47cfcfcfcfcfcfcfcfcfcfcfcfae else 0xcfcfcfcfcfcfcfcfcfcfcf4bcfcfcfa1cfcfcfcfb3cfcfcfcf6ecfcfcfcfcfcfcfcfcfcfcfcf56cfcf6d42cf0391cfcfcf74cfcfcfcfcfa3cfcfcfcfcfcfcfcf) else (if page < 7 then 0x33cfcfcfcf6bcfc7cfcfcfcf8a89cfcfb9cfcf86cfcf1dcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf5ccfcfcfcfcfcf16cf63cfcfcfb0cfcfcfcfcfcfcfcf else (if page < 8 then 0x28412bcfcfcfcfcfcfcfcf46cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf396fcfcfcfcfcf7bcfcfcf1acfcfcfcfcfcfcf3fcf58 else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf5acfcfc1cf15cfcfcf1b2e4ecfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf19cfc5cf)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf7acfcfcfcfcfcfcfcfcfabcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf) else (if page < 12 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else (if page < 13 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf))) else (if page < 16 then (if page < 15 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf) else (if page < 17 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else (if page < 18 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcf93cfcfcfcfcfcfcf92cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf6ccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf) else (if page < 22 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf)) else (if page < 25 then (if page < 24 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf4dcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf) else (if page < 26 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else (if page < 27 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf) else (if page < 31 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else (if page < 32 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf))) else (if page < 35 then (if page < 34 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf) else (if page < 36 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else (if page < 37 then 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf else 0xcfcfcfcfcf43cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf))))))
  (v >>> (8*(i%64))) &&& 255
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede02f013803f780fc05e027de03f01780aef015809c01f29088f482a40d2029b905480e40532803400e00600290130090011520690148026a40d2039014d480e4052009a901880a4013520290128026a40d2029013d480a404e009a901c80a404f520290138096a414e029013c9814c06601b00b804e0220036701b80a404fb80a404e007ce02f014809ef014809c00fb80bc0520279002800c002100f00700300108202100e80460808403a0198202100f8046640b202100ccc80840320159902c806402f3202100c805e6412e01900bcb815c02e007ae03700b801eb80dc0320179502a805400b5406a015002d501a807402b5403a015002ea01d00a8016a80d4032015aa01900a8017500c805400b1004800c004001100700300111004801400600110070030011100480140060020008803001144042011007c3811c04e017007801e00a0034f017803c00f1e011007801e7804401e007bc02200f003c9014806401324052011004c9014802400b48064012005a4022009002c9014802400f48044012007,0xdc40d600cfc0c980c340c060bd80baa0b7d0b670b380b090aa50a760a470a1809e909ba098b095c092d08fe08cf086b083d081007e207b50788072406f606c8069a066b063c060d05de05af05800552052404f504c70499046b043e041003e203b5035102ed0289025b01f701c9019a016c013f011100e300b50088005b002d0000) else (0x146063019809c048023810800d8e049023801f1c0ae049023d7024811c00f9c0ae049023cf024811c00f5c09e049023d902a812408b8a0550228017140aa04d022d5026811400b8a0550248116a812408a005c5026812408b34092045002e5026812408b5409a049022d0426f4109ad0425f41094d0010004101f00f007003001050018008002080f807803801850018008002080f807803001050018008002080f807003001050018008002080f0070030010608204082021c102080e40438204101f80870417e04101fc081fc08203fbf03f810407ffc08203f00fff02080fc05f7e04101f80dff810407e0378203f01b80bff810407e03bf20390148067c8104072029820390148067c80e406a029e406a02900cc101c80d4053e4072037014c101c80dc053c80dc06a0299b84d66c0b601f00e006e032013005a6c0b603b00f8070037019005a6c0b603b00e006e032013005a6c0b603b00f8070037013005bb80fc06e033fc06e033013cd425f35094cd42233405a00f007003501900900293405a01d007803801a80c80493405a01d007803501900900293405a01d007803801a809002933090f301b80d4067d80dc06a033,0xda50d410d120ce30cb50c870c590c2b0bfd0bce0b9f0b710b420b140ae50ab70a890a5b0a450a2f0a190a03099f093b08d70873080f07e007b107820753072406f506c70699066a063c060e05e005b205840556052804fb04cd049f04710444042e03ca03660302029e02700243022d02170201019d013900d50071005b002d0000)) else (if page < 3 then (0x2ac0d603b01600ae052023005aac0d603b01780b0057023005bb815c0a6047be057029811eaa149aa84d7e81d40ba055f207502c8156a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01600aa0520220052a80d403a01700aa0520220052a80d403a01700b00550220052e815408a015b20550228056e81640aa015aa05302280579815c0aa053b605702a814ea2127a803400e00600288138098010d10388144023a20510248047440e2051024f10288124023840a2049008f10308144093c40a204d008f1030814409ba2051026812688134092011e205102681270814409a049e205102780468813c092011e205102781268813c09a011e205102781368813c09a049a78527881bc0a204fa703380bc050027812808c00ede04f023803f7813c096047a685269a141a684d69a111a603300d8050026812808800ca603300d805c028013408800cd604f026812e92141a484d69212fa484a692111a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d00580248118088008a403200d0058028012408c008a403200d00580280124088008b204902280268813c092047,0xde20d7e0d1a0cec0cbe0ca80c920c640c360bd20b6e0b0a0aa60a420a1409e609b8098a095c092e091808b408850856082707f907cb079d076f0741071206e406b60688065a062c05fe05d005a20574055e053004cc049e0470045a0444042e041803b403500322030c02f602e002ca02b4025001ec0188012400c0005c002e0000) else (0x17407a01f00ea0720320150069ea07502a80d7e81d40aa035fa0750328157d40f207502af903a815406bf40f207502af5039815406be40ea07302adc429f710a6dc4293710a0dc426f7109adc425371088dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187882040e20698103881a40a3e20710368147c40e206f028f883bc0e206f8103f81c40dfde07f037813fbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027f1037819c09fe40d2049014f10348124053e40e2069014f10348194053e40d2067014f1034819c053c20810308087840c2051010d781bc06002f81680ac04e00f7f02f815c03ffc0be057027ff02f816c0afba07d02e8157e81740aa01dfa05d02a8137e81740b6055ba05b02a8137c81840b2049f205902a8066c8154092019f205902a8127c81840b2055c205902a8126c815c0aa019f205902b8156c815c0aa049ab8556ae149,0xc190bb50b860b580b2a0afb0acd0a9f0a710a430a2d0a170a0109eb09d509bf09a90993092f08cb08670803079f07700741071206e306b406850656062705f805ca059b056d053f051104e304b504870459042b03fd03ce039f033b030d02df02b102820254022601f801ca019c016e0140011200e400b60088005a002c00160000))) else (if page < 6 then (if page < 5 then (0x8103f81c40830207f03c8106040fe079038c081fc0fa0418103f81f40e30207f03e81e6fe17dbf85e6fe171bf8506fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0de03fbe85e6fa171be8536fa149be8506fa135be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfd07d81f40f70207f03e81eff81f40f603bfe07d03d81aff81f40f6073bc85c6f2157bc8556f214dbc8526f2141bc84def2135bc84bef2129bc8446f008003c81d80e806802c00e2f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e410207902cfc81e40ea059f907b81e40ef0207f03c81dfdc0f207701bfb81e40ee057f207702b80dfc81dc0ce037f2077033815fdc0fe07903bff03c81dc06ffc0f207702bf903b81cc0af75099c081f40f2075ba03d00f807803a81c80c8054,0xce00cb10c820c530c240bf50bc60bb00b9a0b840b6e0b0a0aa60a4209de09b0099a0984096e09580942092c08c808640800079c076d073e071006e206b4069e06880672065c06460630061a060405ee05d805c2055e04fa0496043203ce036a030602d702a80279024a021b01ec01be019001620133010500d700a9009300640000) else (0xa90538224053720a905380a79816c0ae053828810c026b7054829c10fce0af054829edc15e0a9053f08284132021e10608284133c20a104c82478414209d04cf0828413e099de05f028013e096047007b841b20a104cec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c826412a089d904c825c12bac0b604f025c12408600b6b826412e017b704c825c02fae0b704c825e6412e08700beb826412e087b704c825c10f3e09904b805f5c13e09904bdb827c1320979f04c825c10f6a09904a80566412a08500ada826412a085b504e826412b3a09904a8216c01400910470230110010d0058028012208c04400433813c090047822810c00ece057027811e08a043003b3c11e087007e782bc11e087cf04f823c10f9e091047803e7c12208f007e7827c12208faf04f824411f5e091047821e7c12208f043e6027012008d045021001952099044802724152099044d48264112085a904c822410f0104081c4083020710308106040f2061020c04102079038c081e40e20418103c81c40c30207d0388106040fa079020c081f40f2071,0xde40db50d860d300d010cd20ca30c740c450c160be70bb80b620b330add0a870a3109db0985092f090008d1087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba0564050e04b804620433040403d503a603770348031902ea02bb02650236020701d801a90179014a011b00eb00bc008d005e002f0000)) else (if page < 7 then (0x35c1920c7043e7832418e047cf064831c10fce0cf064831f5c19e0c9063f203501980c80628308089c80d4066031418408402272831410a045cd062821408bca0cd06282172418a085022f2832418a085cd064831408b9a0c90628216000c105f02f01700b00504001820bc05c02c0140040ff05f827c07ffe0bf05780fffc17e0af04fff82fc16e09fff05f82dc15ffe0bf05d82defc1760b7057ff830417e03fff06082fc13ffe0c105f82bf0417e0af04fe082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7f905c82a4133820b90548266e416a0a904cdc82dc152099f605f02e016e0b205300dbd817c0b805b829812c036f705b829c12fee0bf05b825fdc17e0b7053df82dc14e097f705b82cc12f6e0b3053825efc16e0b304bde02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b50520250069ea0b505980d7c81740b60598288124032bb05a82cc067760b705a82cfb817c0b005782a814c02eef05f82bc11fde0bf057829efc15e0a7047df82bc15608faf055829c11fd00b805802a414c0a40447482a4112029e905c82a4053d20b105480a6a414a089014f482a414e029,0xd960d670d380d090cda0cab0c550bff0bd00ba10b720b430b140ae50ab60a5f0a0809d909aa097b094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b065c060605b005810552052304f404c504960467041103bb0365033602e002b10282022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (if page < 8 then (0x1c20df0688186020e106f8377841be0dd068ff83841be09fe106f833c0bfc20df067827ffc1c20df067ff83841be0d7e106f835c19ffa0e106e8177f41c20dd04ef0837419a05dfd070837419bfa0e106e836f841ba0db066f08364132059f90708364133c20d90648267841b20d704cfb03781b00d706903180adee0d7063825fdc1be0d704bef835c18e097db06b834c0a7e00d10670330190090028708344122051f107083440a3e20e10688247841a20c9028f08344192091f10708344193c20d10668247c41c20d1066f0834419a0c9e1068833c123e20e1068833f841a20cf064f0834419e0cdee06f034019e0ca063013bb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf047ef833c18e08fef06f833c18fde0df067832fb01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c404601337419a0c5026ee83341960c5ea06d03301960c2045012ba81b40ce065830811404aeb067832c097d60db066832fac19e0cd065ed833c19a0cbd8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e9064831c18bcc0d6067031c18408602373832418e087,0xe310e020dd20da30d740d450d160ce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a5d0a2e09ff09d009a1094b091c08ed08be088f08600831080207d307a407750746071706e80692063c05e605b705880559052a04d4047e042803d203a30374031e02c80299026a023b020c01b60160010a00b40085002f0000) else (0x2020f907a83a7e41ee0f5074ff03dc1e40e606b02d80edfe0f706b81dfe41ee0b703bfc83dc1ae0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707982dfe41ee0f306bff83e41ee0f3fc07c03d41e40e406a01d3f01ea0f20720350168074fd07a839416bf20f505a81d7e41ea0e505afe83e41ea075fd07c83d416bfa0f907a8397f41ea0f305afc83d41e60b5fd07c83d41e70007883b81d80e806802c2000f107703b01d00b00384001e20ee07603401600708003c41d80e806802c00e10107883a40e3e20ed07481c7c01de0ea073033815c06efe07783a81cc0ce05701bbfc1de0af037ff83bc19e06fef073833c15ffe0ef07381bffc1de0eb057ff83bc1d60cff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0cff107783ac0dfe20ef07582bfc41de0eb067fc83a41920a9f10748324153f20f107482a7a41ca0c9054fc83a41ca0a9f10748394153d20e706482a7e41d20e7054f883a41ce0a9e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e10688286020e106c8347841ba0d1050f083741b20d1,0xdee0dbe0d8f0d390d0a0cdb0cac0c7d0c4e0c1f0bf00bc10b920b630b340ade0a880a590a2a09fb09cc099d096e093f091008e1088a083307dc07850755072606d0067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a035b032c02fd02ce029f0270021a01c3016c011500be008e005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x6582a413204b01480672415209902480a40338a0a904c8114052019c1054826408202900cdf82a413203f0148066d415209901a80a4033660a904c80cc052019fd054825c0fa02900bf882a412e071014805f2415209702480a402f820a904b8104052017b5054825c06a02900bfc82a412a0790148057c415209503880a402b920a904a8124052015c1054825408202900afc82a41220790148047c415209103880a4023de0a904881bc052011cd054824409a029008e082a41220410148046a413209101480640235209704880a402e011ff054823c0fe029007fe82a411e07d014803f8415208f03080a401f820a9047810405200fb5054823c06a029007c041fc0fc07c03c01800808083841820818083c41c20818083c41c20c18083e41c20818083e41c20c18083e41e20e18083f41c20818083f41c20c18083f41e20e18083f41f20e18083fc1c20c18083fc1e20e18083fc1f20e18083fc1fa0e18003fc1f40f607703780fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83dc1be0bfff07b83bc17ffe0fb06f82fffc1f60f7077c001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07a837417bfa0f50768377f81f60f2075036817407aff07d83cc177fe0fd07d83ae000f907b03d01d00d805c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078,0x10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d708800850082007f007c0079007600730070006d006a006700640061005e00589053204db04ac047d044e041f03c80371031b02c402950266021001e101b2015b010400ae00570000) else (0xfd06f82a40fa05f014f8837c15207102f80a7e41ba0a903c8174053e20dd05481c40ba029f906882a40f2051014fe833415207d02680a7e419a0a903c8134053ea0cd05481d409a029f106682a40e204d014f0833415206102680a7f41960a903e812c053e20cb05481c4096029f906482a40f2049014fa832415207502480a7c41920a90388124053de0c905481bc092029e106482a40c2049014ee832415205d02480a7341920a90268124053de0c705481bc08e029ff06082a40fe041014fe830415207d02080a7ec1820a903d8104053f20c105481e4082029f706082a40ee041014fa830415207502080a7c41820a90388104053de0c105481bc082029e106082a40c2041014ef830415205f02080a7741820a902e8104053b20c10548164082029d706082a40ae041014e8830415205102080a7341820a90268104053960c1054812c082029c906082a4092041014e3830415204702080a7141820a90228104053f20bf05481e407e029f105f82a40e203f014e482fc15204901f80a7f416a0a903e80d4053f20b505481e406a029f705a82a40ee035014f882d415207101a80a78416a0a903080d4053920b5054812406a029c105a82a4082035014fc82cc15207901980a7c41660a903880cc053820b30548104066029f105782a40e202f014e082bc15204101780a7fc15209903f80a4033fa0a904c81f4052019f905482640f202900cfb82a41320770148067c415209903880a4033de0a904c81bc052019e105482640c202900cef82a413205f01480677415209902e80a40339a0a904c8134052019,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 12 then (0x1f80a303e7c028c0f1f0078011f8028c0e1a80a302a6a0150047980a302664028c09190048011e0028c0816c036011da028c069f009303c78024c0e1a809302a64024c091800930207f02400fc010fc04801f0021f009003c0043c01200700086b02400ac010d404801500219c09002700433012004c008640240090010c3048004240086010c004801000216c09001b0042d012003400857024005c010a3048004240046010930480043f011607cfc03e002fe0116078f803c002fc0116070f0038002f50116054d402a002f3811604ece027002f3011604ccc026002f20116048c8024002f0c0178008b0206001000176808b01a5a00d00175c02e005c8022c02120010005fe83c415207d03880a7e41e20a903c81c4053f20ef05481e40de029ff07082a40fe061014fe838415207d03080a7e41c20a903c8184053e20e105481c40c2029,0xa2d0a0b09e909c709a509830961093f091d08fb08d908b7089508730851082f080d07eb07bc078d075e072f070006d106a2067306440622060005d105a2057305440522050004de04bc049a047804560434041203f003ce03ac038a036803460324030202ed02cb02a9028702650243022101ff01b6016d012400db009200490000) else (if page < 13 then (0xfe06601f8099f80cc03e0133e01980780267803300e004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700246b03200ac048d406401500919c0c802701233019004c0247f030c0fdf80c303e7e01f0087f00c303c7c01e0087e00c30386a030c0a9a8054021e4030c09190048021ff03000fc040fc06001f0081f00c003c0103c01800700206b03000ac040d406001500819c0c002701033018004c020618300081fc0b603f00dbf016c07c01b7c02d80f0036f005b01c006da80b602a00db3016c04c01b6402d8090036c005b010006dfc0b403f00d3f016807c01a7c02d00f0034f005a01c0069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30c168034c005a01000696c0b401b00d3f815c07e0177e02b80f802ef805701e005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bb0015c0400175a02b806802e,0xb240af50ac60a970a680a390a0a09db09ac097d094e091f08f008c1089208630841081f07fd07db07b90797077507530731070f06e006b106820653062405f505c6059705750546051704e804b9048a045b042c03fd03ce039f03700341031202e302b4028502560234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3b40db7a03dda00dda03df401bb404b28037d012ed015d600dab015f602f015e5014809690128017501480973011ce023fc04201f8403e00fba02100ec201d00aed816e7c03f3a01db603bb601fb601dec03bf00ec680366803400b3402200d8803400b5802fc017a00b8e027003ce017003c7007801e7007801e1c00f0a00586007e046effe07e01f80f9fc0f803f01e3f01f007c03c7f03c00fc070fc07801f00e1f00f003c01c3f81ac07e02b7e03580f8056f806b01e00ade00d6038015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153581a805602a7f03380fc04efc06701f009df00ce03c013bc019c0700276a03380a804e,0x7d207bd07a807940780076d075907460733071f070c06f706d706b606960676066306500630061005ef05cf05ba05a50590057c056805540541052f051a04f904d804b904a604950484046304430422040203ed03d803c403ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 16 then (if page < 15 then (0x5d827f6c13b7609d9d045cf82773411a0859d04882364411a085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c504a82165411a085c2051024811408604261821e8c10f260878b043e182168c10b260858b042c382179814c067ec0e6033f6073029f703980cfa81cc067dc0ea073fa06d026fd0368197881b409bf40e206de206d032f103681af781ac057bc0d604bf606f035e7023809f7819c08fdc0de067ea065022f581ae9810e5810e3810e2810fe80f406bf408203d8203d00ec101e80d6080f4077ec07602bf603b019f6033015fb01f80eff01d80aff01d80cf880c4053880a402304062029,0x7870772075d07480733071e06fc06da06b80696067406520630060e05ec05ca05a8055f054a05350520050b04f604e104cc04b704a204810460043f041e03fd03dc03bb039a037903580337031602f502d402b3029202710250022f021a020601f201de01ca01a90188016701460125010400e300c300a200820062004100210000) else (0x73831c14fee0e7053fb839c18fde0e7063fb83bc1cfee0e9073fa839418bda0e5062fa83b41cbd20e5062fa83a41cbe40ea07303901840a2f3051f9830f94147e60e5eb072f383976c1a60cbfb06f836f7c1b60cbfb06e836f741b60d3fd05e8277f417a0b5bd05a8277f41820bdc105e82770417a0b5fd05e82eef41760b5c105e82efec1760b3fb05f82eefc1760abf105882a6c4152091c105882a6c415e0a9ec05e02c01540a4046768237b417b7a08da5046de8297b41636208dab046de82afac15e0abbb05782af941520a5a90528216d41520a5b3051d5828efc13e08fdf04f825efc13e0979f04b823f7413a0959d04a82376817409e04e0248115b609f,0x80b07e907c707a507830761073f071d06fb06d906b70695064c06370622060d05f805e305ce05ac058a056805460524050204e004be049c047a04580436041403f203d003ae038c036a03480326030402bb02a60291027c02670252023d0228021301fe01dc01ba019801760154013f012a010800e600c400a20080005e00150000)) else (if page < 17 then (0x7c838419a0c005a81f00817c07e02000fa07a0360154079840a9051026412408a044c001c20de06c0334140060ee06382f815e0870177d82d81660a204900cbb01b80cf066831011804cf405e02e016a09904280d3b41400910470220021e80b805a825011a0348003c41dc0e806801c2e20c803401600a00490220023c012008003881b00a0049014808002200cfd07c83d41d40e6061028be41ae0c205c02d41440a004c824811408800c5241e008003881b00d00500187c83d41d40e606102d4145780b805a8290126034f207883bc1c80c2057828a900c803401840aa05002681240110007e83dc1e80f305c02d40f8034ee07582f81600af05300bbb817c0af053023805da00a00488238110010ab03580ec05e02b815409204600b6d02bc15609e04e0248115e80b805a82c81280348003fc1d60de05f02bc13c09c04902280fdb00d706102e016a0a205002641240910450063601ae0b8050026412208700c6c035c1840b805a82881400990490228110018b802000e206e03601a009e04d0187f03e010007f03c81d80dc06802f016007c038f006082bc14607cbc03e010007903401600aa03801ae082bc14609003e7f83f41f609e04e0248115c80d4066031418408402a8136e01600a303c81c40d3fa0f905e02e01460348003e41c20dc0680304132060d405a028c138095fd070837417409e049022bf41780b0051804401b00070836c1b00d00500182900c803c81a00ae050027812401140060010407c03501800a40410007883a01c20cd05801c3b81b40be05802bc14c09e04e024805db80d0066832818804cfb07b83cfd41e60b3fb07a83cfdc1ea0f3fd0768337c41da0cdfd07883b7b41d60cdfd07683afec1d60abfb075832fbc1d60abef075832fec1de0eb,0x144b13f51391133b12e4129b125211fc11a6115d111410ca10660fdc0f860eef0e8b0e350dec0d960d250cb40c5e0c150bcc0b5b0b050abc0a31099a093708a0082f0798075c06eb06af065905f605ad0564050004c4046e042503ce035d02f902a2022501dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 18 then (0x2f00f804001f40f206802a81240710007f83c41d80d006782c00e1f20f405e02d415209401a7c83841820bc0548280081fe0f907083701b00d00678183e41e20e106682a40e17007802000fa07103401400617007802000e206c0340124060011d805c02d414009d04c8220031e80b5054827413209401a7e03e01e00e106e03601a00c005002000c1fe0e106e03601a00a00307c836016e0a004c822010e0189a02d00fa05502080f006a02900a73037c19c0c7061025c10c0469481a00b00500248118088008a0030010004101f00f0060019ef06f83681960c2045012bbc1b40ce065830811404a8003fc1f20e806f836017e0b803c7083341780a004e8253d01780b805a82a4128034fd070828013a0940460073fc1e20ec07403841600af0387883b01c20dc066831011804ca681b007803001500900194c06601700a004d0250113a183c80e5780b80518250069f00c004001e40ec07402c010407c03c01c00c3f41e60bc05b82d4152034fd07d03d01d80e105e01f2000f907b03a01920c104c81e2000ff07083701ae0a004c8182f80fc03e81e40d805c02a8107fc1c20df05d027012408a8003c41dc0ec07083241600a9ff07e83c41d00b005781c3f41e20e806803041600708003f41f40e106682f00f97105b01d807c03801b80c802d0007e83e81e80dc03e6c02d414009904b02200317007801e40e206c0280124082030f907882d41520a60447e83841bc0d806802800c1b00d006483181880a90244401c20d106480c004001100600234018607d02e8156980fd07083741980c3036014009200cfd07c830417c0bc05c02c0141e20e106082f81780b805802831814c096047022010ff00f004001e40ec07403881b00d005001c00c2000c105a82c014009902078838414009104602200213507802000e206c0340140061fe0f907b827812e092043005b301380900468228109e40d606a034c18409202b81575c1920a604c8238110087a403200d00570280124088008b802000fe07d038814009e049014df01f808003e81e80e805c,0x178a171916b5165f160915a6155d14f91488142513cf134512ef128c121b11b8115410f0109a10440fd30f8a0f340ede0e7b0e180dc10d6a0d450d090c720c1c0bc60b620afe0a9a0a4409e0098a093408dd0879082f07d90768071f06c90673060205c6054804e50482043903a2034b02f50291022e01e50182012c00c800570000) else (0x4d016807401e00e006a0239a02d00fa05501c00d4048019a381c80d406603201080452105501a807402e01580880157907301d80dc068033811804d4907201d00d806803281100493507201d00d806803281100494107201d00d806803281100497907201d00d806803281100490806c02200f006002a0120050018008002df40d803c01800a804800cbc81b007803001500900197103600f006002a012003292086023009802c00e004001e6a086023009802c00e004001efa084022009002800c00400169a084022009002800c004001622084022009002800c004001692084022009002800c0040016aa084022009002800c00400166a084022009002800c004001682084022009002800c0040016f2084022009002800c0040016fe084022009002800c004001652084022009002800c0040016e2084022009002800c0040016e9169c14409e011007ae8169c144022b5458104e0072d415fc13801cafc08a04302100140060025540450210014004aa808a043002800dd08e060e607201980c99841900c2024010b451984184042db60da02d6da35883500a9acc1a8054ed60fe03f6da359eb2345e34306e0e2e9e0c2e8da82c0da62bfd0018004101f00dc06a0300106a030417e0ae03f0150052027e106e035c19e0cd05002640c1b80d006181337016a0a004e82641197c07e02000fe07d03a016c0ab0007f83841b80cf06682800c1fe0ee070833c19a0c6047013a900c803401600aa050024804400bb00b705482801320880438062a80d403e81d00b00550268124029f00f004001e40e807103601a00b005001c00c27412a05401a0063401520a004e8264122010be03f00fa079036015409a041f006601f40db7007801f40f20710280124082030,0x140b13b4135012f91295123111cd1169110510a110170fc00f690f120eae0e4a0de60d820d1e0cba0c560bf20b8e0b2a0ac60a6209fe09b20980094e091c08c30884084507f907ba078807630731070c06e706cf06b7069f0687066f0657063f05db0578051504e6049d043903d503720301029e022d0196015a010400a000710000)))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then (0x6802f4140091044004358197c184042d806082d414009904402140317807c02000fe07903a015c0aa038e606b033818e0900430043f41f20990480214068010fd07c82d413208501a7f83f41e20cf04881c31016a099048822010b0007f83e81ec0eb05781f807ffa0f907883a01a00b00387e83cc1700b705a8290069fe0fd07a83c41de0c205a82880f9ec0de064826412008702b00429c12008703f810407e010ff07883b01d00d005801c3a01700b0054828c111fe0fd07883bc1cc0e406102d414407cd706a03401980c9061026411008702a81340910007e83e81e60ec05a81f3fc1fa0f1068030816a0b0051027813809204501f00e1fe0fd07883401600af0386302dc152099047022010f9c0c8057027811e08602450415c06e01f00c005e0260077f83e41ee0f0067031c10c070d406602d00e805c02c01540a004d02200f007003500a7f83f41f60e607203081450007e83e41d00d805c01e00ebd00d80680324140091044021c090010ff07c83dc1d40e4061028a000f107403401600a004882200e0010d705c028013209404400635816c09e04b824010c010e406a03301900c5061015409b880a404a0230110085ff07903c41de0e4061028a000ff07883b01ce0b005481c33116a41740a204f00e804401ed405a027012a0900420043601820b7050026411008700c4001fe0c105e02dc1600a004cfc03d41ce0d405a01d3d41a80cc0628308108055026fa839412808c0440217fc1fa0f4076037017807cf005e02e013208503c81d40e0055f805a02000f2074034016007803801a8090029da0d00500244110010d605b025c1240900478218021f60ae0558288115b00b7050026412808800c7e83ec1cc0e4061028813c09c049022bf41f60e6072036c1840a2fe077839819c0ae047821810806ee806b834019e0c904c8220091ae0d006783241880990440123b018a0bc05802a810bb00a004c824c110018900430210021f808a04302100f940097030015c080037010407c03801800bc01df20bc05a82a412807d03a81576d1984184042,0x17a7175e172c16c91658160215ac1563151a14d1146d141713c1135112ee1298124211f9117c10e5108e0fdd0f870f310edb0e770e140d630d0d0ca90c2c0bd60b580b020aac0a490a0009aa094608e0088a082707c3077a071706ce067806080571052804c50489043303b6036002f0028d022a01e101980169012d009500320000) else (0x2aa02280520190050026aa02280140060027c83c81d40e906102a4145e40f107503a41840a90517f83f41ec0ee06f02f80fd7007801f40e20680308140061b00c505c028013208500c66831412004902280437019e0cd06202ac0997007802000e206e03401438181c80d40660327f83e41e20e806c035c1700788802400a00200088038011d00c205c02c01520a605202881320920457782fc1560a20457c82e016a0b104a01f40ea055cc60c29c03801200300109c04c81c00900180087e03e01e40e406a02f01700b505902900e8034b8050026412608800c6002700e004800c0042f80f907a82d410007d0360170079f20f407403601700b705a825c12807801a7603ac1b80d0067833411804c9a02d00fa05501e00e006a02900a7c83dc1ae09003f0043dc19c0c704b824010c010b5409c048021009a010006dab061028813c0420115ab061028808403a0114e02440e004801c0060021f80b404001f40d805c02a80f00700350120053f016808003e81d00d805c01e00e006a02400a7903c41da0e6061028be41e80bc05a826410a034bf03f810007f03701780ae04101bfd02f81780bb05b82a80677807c02000f207402b8154070037fd07883a01c20d005801c35817e0b304b824010c010f1074035c19e0c904c8220091ae0c905b82a41400990440063f41e20e80708324122070c205a022810c08401a4d016807d03c80e006a02900a4001fe0fa07b038417c0ba04e024811407e8083b81c20d0067831814208e0275e01f008003c81d00d005701c53819c07f037015c09e04d023003bf81680ae02080fc0692e057010406e03001780a805200ea603300d805c027813408800cbc03e010007d03c81a00c205501c6102cc1140860426c02dc16a09904a022010e018ff06d030417e09c049022b681820bf057827012408acd06482d4132088042ec034016a0a004c824411008700c0043e018008003c81d00d005802080f00700300107f03e010007f03c81d80e806e03401780b003ebc03e010007903b01a00b205501c7c836016a0a004c822010a018,0x17ba176e172f16d91683162d15c91573152a14e1148a144b13e81391130712cb12681250121411cb113410eb10a210310fa70f440ed30e8a0e340ddb0d8f0d430ced0c560bbf0b760b200aaf0a5909e80992093c08d90876082007d7077306e80677061305a2055904e80484041303d70374031e02c8027f0202016b00d400630000)) else (if page < 22 then (0x7402e015e0a905302901114806401e40d00550280124022005ff07702ec1600af04700ba5006801c00dc06002f01480900113605b01fc0ec04101c00dc04c016bb05c02dc16a0a404a00d36016a0a904c825811008500c5e01f008003f81e40e806802b8157f41f20f207683a41840a90514001fa0fa07c83981b80c205e02880f940060020008203501800a40414c06601b00c20550268124023e00a905381fc0e004101fc4012004d02480c00400110047e03300fa07903601540a004d02481040197c07e03c01980790380154083ec0be05c02dc15209904380db2f169c14403a011007bfc1e20ec07082bc122070b803c010007f03881a00c204f9a02d00e805501e00e006a005fa07703ac1940bd8003841b80d806782800c1f00f004001e40ec07103601a00b005001c00c38181f40e406d0337403601a00c905c02801320880428120031d00d706803341920c2051026412408a0244001fe0c105b8280132040cc060f05d00eb8419a0c10500274129fe0fd077038419e0b704f027012408a03f7f83841820bc05b82c0140099d006102bc1440a004902441140880086802c01400910440214021f20e1060826412c0910440062000c105f02e01400408003f41e80dc050024411c08803e00435c1920c205c02d41440a004c8248114018d8050026412c08802080e4053f20c905b82801320880438062bf82d00695502900c804501a00b0050027813409200a0047403841920c404c8244110048e06072036819809b55011404901480280130007e83e41e80dc06c03081780b805482880f80788003fc1fa0f1074034019e0b08003fc1f40f9070835c17c07e8003fc1f40f6070835c17c07ea403200d005702a814009e04d024e202c4128088042f0834019e0cd05e82d413c09c049023011404cb4e0cc04e8132000f1076038419e0af0384001fe0f6077036c17c07e8003e41820b705802bc140040b881a00700300148098048008f807802000f207403881b80d806802c00e0061c0c0e4071037819009f7c07e02000fa074036016c079b00c205c029c1440a004c825812408a00c4001e20ec0738340160070bf03f80fe07a03c81b8082037aa808a0148044014009,0x191318bd184c17f61785171416be165b15ea1587150914a5144113eb138712fd1299123611ea1194113010cc109010390fa20f630ed90e4f0df80dc60d7d0cf30c900c130bbd0b5a0b100a920a0809a50942091d0883082007e1079506f0068c062805c4055305170480044e03f703a0033c02d8024101f50191010700b0004c0000) else (0x1f20f004281f00e003400c7c838418209904a0220031dc0b7057823811a02ee0617007801fc09a04902080a7f41c20d0066831011804cc803401600a0049022009002800c0040017841920c105c026412c08800c7e83e41c20cd06482800c1f20f607403601700810388107841920c206082dc144099049022810e018e106b83081700b50510280132092045022003170074832415208003881b00a0030e8070836019a0c904402140919a0c906102a4144094049022810b1004801c409a0200088023841920c10488230110010d406601f40f207102c01540a004d0220050019b00b8050026412808700c7903c41de0e4067821e980cc03e81c40aa0500268110019b00cf06683241880880438122000f107603a019e0b00384001e20ec07583a01a00cf0587f03e41e20e106302200fc048b803c0100071036014009e02fa003000f207102080d4060020f906b82dc1320940440063f41f20ec070837016a07ce8070836019e0c9044021c091100480134092030017804400f7807c02000f206802b8124070037f806402000f207403401600a004902200e00117007801e40e204d0248104061c20df06782e813809204570837c1b40cf05d027012408aa403200d0055028013c092008003f6a381fa02f016e0b50520250069fa0f9070836019e0cd0500182bc140099048823010e0108003e41e80d806b82dc132078ff07c83601ae0cf06302580ad4806401a00b0050024811000f4806401a00b004d024804400be80c105a82a41280348003fc1820b705a82c014100070836019e0a003e81740ab980b4e0db05100e804401eff07d03b01d60ca057f402e015e0a9052022010f880c205482881320940490230114085ddc57f0610288084022cc05a905d028813c02288024009e04d0180080022008a003000fa07902080c0040019a403200d0055028012408c008fd07d03d01d80e106e827812408a03e7e83c81da0e6061028a6a08402a811006a024006002000bd00b505802a414c0990447e83e81ca0e105e02d40f9fa0f507903b41cc0c205150018007d03c81040700300106c02e0132096044015402a005,0x185517ff17a9176016fa16a4161a15b7156114fe147413dd136c13091299124211ec115510ff10b610450fe20f8b0f270ec40e600dfc0da60d500ced0c890c180b810b1d0ac70a6409f309db0985092208cc0868080507a1073d06f4069d063905e00597054104c40478042c03c8036403000283023a01c90173011d00c700630000))) else (if page < 25 then (if page < 24 then (0x2000ff07c83c41d00d806102e016a0b005101e00e1e40bf05b02cc1440920197f03b81800b605802bc14c09e04701fc0820370175501a807d03c81600aa04d0248053e01e008003e81e40e206802a8124070030008fe83b41cc0c205e02dc16a0a905100d3e01e008003e81e40e206802c01540a00380187a82e816c0b30510248065fa0e106c03341920c10500183e01e008003f81f40f2071034015c0aa030017de01f008003f81f40f205702a80e2f80fc03e81e40aa04d020ff83841820b705a82c01414806401a00b00550268124022008d406602d00fa07402c01540a004d02200f007003500a7f83c41c20de06c0324140060e8070835c19e0c904c8220091fe0bb05802bc14c08e01770833c1840b0051028012409104502200213503400e00600290130090011c0c2f00f804001e40e206d034019807003701aff83841820b505802bc140099f806402000f206802b814009e04901c00dc011d80dc0678334118055026012408bfe0f9074038416e09903c4001fe0fa07b03b81c20af04e024811407ea003000fa07102080f8070030fd07c83a01c20d805c02d40f1fa0f907a03a01c20d805c01e3fc1f20e106c033c19a0a00307b02e016e0a904c821c08203f01b5c01e007f03c81c40d806801800bffc1c20c105b82640817106401a00ae0500248110011fe0f1070836019e0a00305c01e008003881a009a030008c001fe0e106c033c1920a00305c418008002080f8070020e0607203881b40cdfe0fd070833c19a0a003067832416e0af04c822010f4107201d00d80680328110053fa0f503c81d6800c004001040780370180083c019008003881b00b00500248118052011e0607d03a81a80cc06402afc83dc1ea0d806a03301920c6061022010805502681235817e0a704b824810c016f705f82d81660a204900ca6c0b603f81d808203801b80c802dfa0e106082e01600a00207c83c41c20a905002441100700086702fc14e08f045021801d4006002000f204101a80c0041d20d4064031418408402a8127e41d00b005482981480990447c030010007903401600aa04101a80c0041f00c004001fc0f206802c010406e020bc03e010007903a0160092037014dc01e008003881a00c204d0187f83f41c20df05e827012408abf05b810407f5fc1f008503c57f07c0308144078,0x1a8219dd198718e3187217db175e16c71671160e1577150614af145913e8133712d41271121b1191112d109310300f990f290ed30e480de40d810d1e0cbb0c4b0bda0b910b2d0ad70a730a0f09b80979092308cd0869083a07d6074c06f3064205ec0596052504cf045f040903a5034202df025501d80167010300a00071003f0000) else (0x57e049022810c00a0037e03e01ea0e406a02f01700b505202500e8034fc07802000fa07903881a00aa04d0208047f019007d03c81a00aa04d0248104022008e106f835c17409c049022af00f804001fc0f2074034015c0937807c03581a808003e81e40e806802480e2f80fc070837419a08b03c81b00837c07e03841ba0cd04502181080790360107c018008003e81e40e206802801040700300107f83cc16e0b5053026412c036d805c028013209300c78030010007f03881a00a004101c00bc041e00920450218108070a603300fa07102a814009a00c002f8030010007f03e81c40d004101800bc0415fc1fc07efa07583781b80db069033c0b5e40ea07483241840a90516c03401860880244041fa0f507082d414209904ada804e024811408402680340155f8aaa092e406a03301900b404201d008803c01c0055a02100e804401e00e002800c004aa035016807402e015808803c01c005454084022005001800975021008801400600257c084022005001800953021008801400600254408402200500180094b02100880140060024cc084022005001800921021008801400600243c0840220050018009600aaa09204800422809402a00700300150025481a407202d01580a60429902c80e403a01b00cc045d00e106c03341920c205a828813209704902280914006002d00e804201e00e006002000aafe0cc0267e03e01ba08003e81e40d806802a8124082038a603300d8050022002e980cc036014009a04401080773c1920af05302581100878003fc1fa0fa07c83dc1e80e606e03081780a2f906b82e016e0a004c82200310007f83e81f20e905c028013e09904782200fc0188003e41e80e806483041320788003f41e80ec05f82f013c09c04902280f9fe0f906082e015e0a00207f83c419e0cd06082c00e1d80df06e036c19a0c40460133a01700b00548290110029013d2019006802c015c09e0490220022980cc03e815409a049008ff83e41ce0d805c02a4102071020c001fe0fd07603981b80c205e02d414407cc804801a00b0055026812406002000880232012006802c01540a004d02480c002200e0046f83681820bf05e82481159809003e815409a04901800800220088003c41d80e8070833c1600af,0x19af196318cc184217b8176216f1166615f5156a14d314701427139d135412e31259123411d1117b113f10db107510500fc70f580edb0e910e470dfd0db30d690d1f0cd50c8b0c410c020bab0b540afd0a5909dc09b7092008d60872081c07840721067c0618058d053704e1047e041b03aa035302e3025801ce013700e100640000)) else (if page < 26 then (0xfc07883841a208604201e40aa0490208047841ae0b705a828013208800c4b81e20ef05701fc08203001780a804d0007f83f41e20e106e03401780b005001f00e00608003fc1f40ee07083741a20be03f4001c20de06e0340132060c8054829c10804801b548264112023e105c02dc13e09904a02200310007f83f41e40e6072037017808503e67832416e0a604c8248114087007e7021810804ec0054826412808502a812408a040e106d833c19a0b10267603841b60cf0668230099e009004001c40d005002780c005e0110060023dc16e07903be402400f206802a8140092030010004400be00e106e833410c08404001e40e206802a8140082030e106c030c11004c0247c0218108078fe04302100fde00c005702000fe071034010406002f010003afc0fe06402000f2057027812008202fbc05c02d41640a403c81d40ab4e06701dc0dc057029813c09a0460074001fe0fd07b03b817c09e04e024811407ee106d02e8142099049022ae00f003e81c40d005002080c3601700a004c824c111e00e10508264102079020eb83501a00cf06603241840a904c822010805502681233010c0840267e03c010007d03a01c40d005c02800f0061f80f807203501780b805a82a413208503c80d3901a80cc0640314184055024554064024011408603401600a004902200c005e020008802bb01780b0052022ebf02481140840050013e01e00c004001e40e807103401600a004101c00c0041900b805a828013209604401a00b00550280124088024006002000b700b5050026412c08802a805400b4806401a00b00570248110010007bf03f810007f03b015c09e041017e00218108040fc04302100f96c08604200dbc019008003881a00b00550268124022008d404302100a9e009003c81c409a04902080bc022007f807802f01700b5052025010007d03c81c40d005802800e0061fa0bc05c02d413208503c81d40abf00c004001fc0f207402c015c08203c01c00c005ff80c2051024811408403e0108009e009004001c40d004d01000440115fc1e00c205101c29c0ce03f81b80ae050027811801dd80bc05d82c015e0a40467e03500fa07902c015409a0440208053a01b00c30440123e015209904481e3c010c0840384041f00f00708300103ee0f305c02d4128034,0x1a28199e193b18bd181817a71750170716d8167515f71587155814e8149f144913b2138312f9124811ff11d011a1110a108c10290fab0f200eca0e660e1d0dc70d160ce70c5d0bc60b630aa20a660a1a09690891082107b0073f071006e106b2062805f9057c04b10441039d032d02bd027e020d01b7013a00fe00c2009300490000) else (if page < 27 then (0x14a06501bc0b404e0258108015c80d4066032018a0c2024ea033019009004302100d005802480c00400110045e01f00bc05a82a413209404001e40d005502480e3841840b805a828814009904401e40b204900c7883b81d80e106c833c18c0b004701c009d1007083001420990268124080030008e002d415209904a01f00f207502a81026c0b603f81e4082037013005be018008003f81e40d005502080dc0417906282100aa02400a0030010005fd07883a41c20cd05a82a414408503e7e02180f8006fc04381f0009f00c004001f40f206802c01540820380180083a01c20cd06483181320880246402180d0055027812404c016008802000f90086034015409e049013005802200e004001f841bc0d8068033c19a0c6062828011c0600275f02a80d404001f40e806c02d81600aa04401e70836413205602a7c030010007f03c81d00d004101e00dc0618a0b8050026410a05902a8127e01e008003f81e40e206802c014009e03801beb03500f2059024dc028013209604401e40b2049ff07e83981c20cd06102d414407cbc03e0100079034015c0aa03801bff83f41cc0e407083341840bc05101f3fc1fa0e106e034019e09903057f07e030814407c8003c41dc0ec07082440e1980c803e81a00aa04d0248118022008ef06f82b813c08f045021801d0007903c41d80e807203401840af0515581ac07f03b01600ae04f023005aaa032016a09904a82280d0058028012408802400600280114c06601c40b805502681240238008003f81e40e806802c015c08203c01c00c005fc20cd05a82741334806401a00ae0550248118010005f607083601ae0cf04b015808fe00c004001fc0e206c028010407803001780832010c0840247f833c16e0a004f821e200e105082640a00300088030011b40ba05b8270132097049022b5810c08402b4001f80f1074038416008604201e40e005502481040235408003f41f40ec070835017807902a8134092014aa03f41c20dd06a01d00b00550220052000ff07e83c41c20cd05e02c014007c0380182f016a0a904c82500f207502ac001fa0f1070836019a0a003057f05b0288138036ae043021005da80c803e81e40d005802a813409201400880233019007d03401600aa04d02480440110007e83c41c20de06682800c10007f83f41dc0e607203781840be05101fbf01e20ef03f01f009dc20b805a82a413209604402140310007603841b60d006682641180600267082f01700b705a82a414e0990440214068018,0x1c791c151bbf1b1b1a7619df195518d7185a17f617791708168b165c162d1596153314a91412137b12e312a7121d11ba112310e7108410140fa30f260ec30e840e2d0db00d4d0ccf0c5e0b9d0b390a950a5909e8098508ee08bf0876080507a2077306c1061c059e050604a3043f040003d1033a02bd025901ce0185011500970000) else (0x5341e008003881b00a004f017d8028012208b0440042e00f0067033015c08003881a00a0030c40520250110085026001be41700a904c824010e04101f80d805e010a0030010004101e00e006e02ffd070833c19a0a004801f80c0010fd070831012008c0388144092010f005a826412a07d03c81c40aa04d02481040617c07e033012007d03c8154082010ff070833416a09e04e02400f8010ec070836c12008c0388144092010f9070833416a09003e0043f41c20d0062024011804c0087803201800ae04001b00a004f024010407003701364831c120087038814409a010ed60fd07083601920b805a82a40f1b00c205b82d41520a2050026412408a0440062000fd07d03981b80c205a82880f97807c035812008003c81a00aa03801b80438419a0a90500244110010d604801fc0f207700870834419a0480084001e20e106c035c19e0a00304001fe0e106e036016c0a004c825c124086030005bfc1e20e106e034019e09903053019807d02a814009a0490064001fe0fd07c83a41980b805a82a413208503e01e009a0498b0420018009f808403e0012000ff07e83c41c20cd05a826412408a03e0183c019008e03c81c40ae050027013409204202080c005c02200f003c014008fc06001f40f20550268104070030010780320100079038815409a0490088023e018008003f81e40e805802080f006e030f004001f40e206802c014009204602200c0011fe0f1070833415e070f907883a01c20cc06402e016a09904802181080780248104022008a403200ae055028013c0920440044302100877e07f03841be0d7043021010007603880fbf81f40f6055024811c08a02200f0070015c20c8060028413206802b814009a04402000c0023fe0f907403841b00b8057029c10c078013554064024011406802a814009e049018008002200a004001ff81f40f6042011007803800a0030012f80ff07c83841b00d0067833416a09e04e024811408003e81d00d806001e6c03081800b805a8288140099049022811005902b0154092040ff07c83841b80d806783340c10007f83841b00cd04f82640c1c20d805a827c1320880438063901a80cc06402d4148099046022010a04d024e7831814c09f04c822010ffe0fd078838419e0b00387082e016a0a904c822010a03700b801ffc1e20e106682c015e0708003f81e20e4070830816a0b005101f80f80700264001fa0f1072038419a0c205e02c014407c0384441f007903b01d00d005801c7e033010c08403c81540a00490208033f41e20ee0740384160070f006002b810007103701b00a004101f00e006002f0137c03c41c20d406402e016a0b0052026412008604202000f206802681240700370180060022008a503280de05a025811c08400a,0x1f571ef31eaa1e2c1dd61d4c1ce81c781c081b711b001a901a2019ca196718c3186017ed175616e5165a160415bb157f151b1476141313af12f012c1129211fa1108108b100e0f840eed0ea40dcc0d5b0d390cae0c250b810af70a3609ba08c707fc0799073506d2063b05e5058f051204bc0417037f031b029e0248019700640000))))) else (if page < 33 then (if page < 30 then (if page < 29 then (0x1f00f004001e40e807103601a00b005002080d7e01e008003e81e40e206802c01540a004101ada0218108034b803c00fe07903881b00d002ff806a032010c08402cfc032012008003c81d00d005802801240700300088030010007f107483841a80cd064030416a099049022810c08403e0126000f107483841a80cd06402c013208604201f40ba05102480470416a0a004c822010a07902c8127e016c08003f81e40e806802080dc04c0168003f41e20ec07483701840bc05a82a414409e04e024811407c8003f41e20e106682fc1780b5050026410e07c0306c02e016a0a004c82200aa015002f403601920c6044015408a0059c048021c0380100025550610288138092048010804401c0087c03c41cc0e407083341820bf05a826410e08103c01800830007083781a00cf066831813208e046818009d0007f83841a00cd06082fc1380990438182000fd07883981c80e106682fc1780a004e021c0f8060f107782b80df0007e83b01cc0e105f82f016c0b5057027410e07c01f7f021c0fc004ff070833c19a0c105e02e01600a004e0248114060e1050024411c0880288043c01d20e607083041700b505802801020790387f83c017c0b005782a80e002e008803c00fac0b604b822f841b00c105a82641140880430150031f00f004001e40e807103401600a004101f00e0041fa0f407603a81c20c105e02e01600ae052028814009c048022810807cea05f82b81560a20457e033815c07c03881bf3011408702a812408b6041840a204f0270084022aa8171064024011406802a814009203001000440155fc1a80c205102781380548003fc1fa0f907303901b00b805a821c0f8078cc05a7064030814405a024010807402200f5c028013209604401e40b2055e605b02b81520a7051024010c0108802400a00470180044018008003db0288138092045021006c004d605f82cc12e092043005aaa022810c0840055540b8833019008a03e81a00b0055028013409200aa483c012008003881a00a00200088023fc1fa0ec06e03041780b8058028013809204501f3fc1fa0fb06082fc1380920457c83c01c20dc06603201820a004c82400c00508003681820bc05c02bc14009c049022bfc1f20e806c035c1820b803c554048823c11404f007802bf41d80d0067833417409e04e024811808a02678833c1840a2050024812208a0440043e41c20c806283001700a9053828813209404281a0080010f1070828012208e0440042000fd078838419a0b504c824812008a03f01f00c0010fd06682d41600aa0520233581840b60510278138097049022810c036a983e80fc07b03901a80b403ad604801e40ee0370087c035010007903a01a00b805802a8110070014f0064030013208003e81c40d00500248110082019,0x1f8d1ef61e5f1e301dcc1d831cb81bfa1b2e1abe1a34196818c3185317f017a71727166915d115461494146513b3138412e0128a11f31169113a10bd10190f340eeb0ea20e590e000d590d000c680bdb0b780b080a970a3409de099f08f8087a07d6077306dc065e05fb05a2050b048e03d0037a02c8027201e80184013b00a40000) else (0xafe093f807802d010007903881a00aa05001a8067841b80d8068033c19a0c706202800c004cc40520274132088042f0835c1a80b805a0280138099044021c109e00e105802a41440a004401c00a20490084001d80ea06082f01700b0053829014008c0457c03841520a004401e0098010f006a03201600a205002200a80518003f41f00dc06a02f01680a905281f00f3900b8050026411008703c81640aa048ff07083701ae0c105002640c13405a01f40aa03701a8090029d20d4066032018a0c2024fc03841a80b8050026412808802c8126900f806b032011408604281e00d00550280124023b00d706082e014409c04c825c114088043021406c0180037c033811408604281e0092047a682100aa04401a8090018008002c001fa0e106c03341820bf050027012408a03e0182e2100070837c1820b8058028013c09c049024011408604201c40ac05002781040220088003c01c20de06c03381900a004801800a1b00d405c02d014e0a004e02641100879a02d00fa05502080d4048019fc078022810c08403881a00aa0500268104078035d806a02e01680a004e026412c0880425201ac0ce066032016806802a814006955019c0bf053824411e08a043013c015a80b404e025412408a0420157f01b00c805c02d01440a004c822010807c03401540a0024008fe838417809d04c8216920f003881b80d806802800c3841be0db05d027012408a03f015be41ee0ea074835c1840a90517c03c010007d03c81c40d005802800e006a030d4058028012e08c04402100a8010f006603200fa07003401600aa0110047e03c00fa07103401840aa05001a80c2980dd06601b00aa0500268017200d005802a8140092035012004400b9006802c01400920440120050022005b0050027412208e0440042680b403c81d008203c01a8090029ae0c905c02801320880438063e01e00b404001e40e206802c01540a004101a80c0029f00f5073835016805501ad241e008003881a00a0030006df82e014e0a004c825011008400c7c02d010007903a01a00b004101a8090029f00c8061028812409004502100f005502800d40600240100047e01e00b404001e40e807103401600a003801a80c00292008402a81400920300120080028011002ff83f419a0c105d027813809204501f38181d40e206f035015406a02fff07e83041700b00578283e01e00ed04001e40ec07103401600a00380186a03380a8011007801f5016809c04a82100a80058003fc1f40f606b833c0fc06fd805c028013208802a80d402b600a004582200210007f83e41cc0e406f030817c0af051027813809204501faaa035011408403a01700b005502480900280110055c0280132096044015402a005,0x1ef41edc1e521dc81d7f1cf51c6b1bd31b701b001a7519f81995193118db185e17b916fb169816271582146813dd136012fc125811db115d10dd107a0faf0f660f020e920e2f0d980d280cab0c2e0bca0b4d0ad00a7a0a0909a608f5089f083b07cb0741067605c5053b04be04580402036b032202cc0268020501c9010a00630000)) else (if page < 31 then (0x7883841820bd05002200f8010cc06402d00fa06802c01540680110044001e20e106c03341740a004e025c114060a403200d00580278124022008003ea02d01380950420053f01e20ec07483841a80cd06082f01680aa0548288138099046022010e08404001f40f206002480d4048011d806a02e01680a20500264110087042006002ba80b8050026411008703c81640930007e03e01c20d406403041780b805a02c014c099044021c10808003e81e40d004801a80900230007c03501900c105c02d01600a605002701320880438210100079034016009004101f00d4048011b8050027c132094044021c031c20bf05a02c014e0a00440214068010fe04302140fc006a904c822401798092045013000c0048003f41f00ec07203701a80bc05a01f00e9a80cc05a01d00b805802a814009e04d02200e006a014c804f027010e0480027c02d010007d03c81a00b003801a80900293c09c048021c020004f805a02000f206802a81240820350120017e016808003c81a00b005502080d4048005f606402e01640a604c821c090036ce04f027010e04e0025a02000f207402080f80780350180090040014ee06f035019a0c6047015009df20f707a83601a80cc064831818408804302100aa048b8050026412c08802a80d402ba80b403e81e40ebd00e406c03501920c605102781380880438210091a80b405102781380950438213901a80cc062828813c09c043821009bc20dc06c034014009003f0180021fa0fb07903a41920c2054828813c09c049022ba01b00cf0648310110048c6a0da06102e80fe07d03d81980c8042c105b82a411608604200baac0fc07c035810007f03e81e40e806f03601600ae04601e00e002d9809003881840a390084034015c0a0049022009002800c0040016000fd076037017807903a80d6d302700395f81240900087f03f010207c03881066c0fe07c83dc1cc0b601f00e006e02600b48823c10c084027803f841820b8058028010c08404081fc0e3f00c805a02000f207403401600a004901e00e006a0240040017200d0058028013409202400a002000bf00d805c028013209104381e00ac018f807803301900a2048021c10007803881a00b0049d605b01fc0f2077afe0d6061028813c09c02b4c825c10c08403f81e40ef9c0ae04b823c114086042013e000da06082e015e0a004f027012408acc05a905100e804401ef807803841920c105c02d013208804382000e006802a80f0049f00d805c02d014009904402000f206802c01540820350127c03b81600aa05302380f002ef805a02000f2074034015c07803801b80d40480149a83f01f00f004001fc0fa07903a01c40d003c01c00c3c01c20c105c02c014008103f81e40e1c20c105c02c014008604202040f2071,0x1f731f101e931e081d971d4e1bf41b5d1aed19b9187818151798175c172d16e4165915a8155f14d5148c14021378130812bf122811c5111410b110750fd10f6e0ef10e810dea0d940d140cbe0be50ba90b120aae0a890a570a0e0983093a08bd07f2077506f80654061805bf056905060488043c037102b3025001ac00fa007d0000) else (if page < 32 then (0x5c01e00cc06402c014008804382000e206802400c2e00fc078033010007103401400615f812408a02480a4014009f107083601700a9050026412208703880a40217107c030016808003c81d00d004101e00e006e0350180093e41d00a9050026412e0910438043301900b0050022010e0710288123201520a0048822010e07e02400b8021f20e106c02a41200880438138090010b883001700b705a02a414c09904b020008203801a80c005202400c8052e00fc07803841980a9050022010e08003881a00920300087e02d810c07c014809ffc1f20f7060027813209704301025006801b80d406002901300900112803400e006a0300148098011dc0eb05f02c015e08e0177303581900c706102a41320860148067f81f80c004081c7f818008103e81c6000f107703a01c20cd0587f83e41ee0f107703b01c80e106f83381980c205502a414408a03880a6000ff07e03e41e80d805c01f00f0036b803e01e00c003e81c40d00500184001fe0f007083701b00cc06402801200600286c02a414e0a004c821c05201888030012008f043814008003000880300117807c02000f207303400e006e035cc043804401bfa0fb060027813809204501f80816809201a00a4022009b605a024810c034014809ffc1f00b0053024011c08403c01b00a004f02200f006002400a0044018008002fc032018008103881222c1080290088026d816804101c80a7201600aa05302380fe0710378122e20c005a02000d004101e00dc06a03001480900280089a02d00fa07901a80a4029f00c004081f40e3f80e106c03081700b0051028013209204501f00900180087e03841ac0c8058028011008703e01e40d005002480a40480140085c410804d0248090028008002ff024008203f01b8043e01e008003e81e40e206802c014006a030014fe03c01980c804001c40d005802801240880300045c01e008003881a009a0490187802d010007d03c81c409a03501480500237e08003f81e00e106c03381900c1054828012008604202000ec060028010407c029eb049022810c084a904c82240210007883b01d00bf05e02c01480a204602280e1be0d1047821809e0119b02d815207603480f8070037014805bc41c20d806483181520880245a021c052025f806402000f207403401600a004902200a4033de0e605f82d814e0a2043009bf81f60f5077836817407a8802400a004f0178044018008fd07c03c41c20d806403041700b0050021810808003c81a00c005502480d4022008f806402000f206802a814009a04901c00d40119009003401600aa04d02480c002200e0044001c20d8068033417e0ba050027012408a0307883841680a00440218068010,0x1ea31dfe1d8d1d341c9d1bde1b6e1afe1a811a04191e185f181617a6173516d1167b15fe15c21586152f144a13cc135b12c3126011d51164113510c5107c10260f270ede0ea20e660df60d440ced0cb10bf30b1b0ab70a6e09d7093308cf0845073806fc06cd063505ec056e050b04dc044503e2038c0328021c018500fb00630000) else (0xfd07c83d41e40f107403841840b005782880e14c07f03f019807e02a8124023f20f506a01d40a8035f107082e01680a9050026411008703c81240820340148060023f00f107082e01680a904c825c11008703c81c009204101a00a4028011ec06e03501a00cd06403081700b0054829814808c04402100aa04c024c001e20e106c03501700b4050026410e055028812406a018008d241f00b403c81d00d005801e00e006e03501800a4048008f806002d010007903a016009204101b80d40520240047c03c41c20d405c02d01520a6050022010e07903801a00b0055028012408203801a80900280110047c03c41c20d806a02e01680a004c822010e08003c81a00b004101c00d4048018f907883841700a904c825c11008703c01c2000fd07a03b01a80b404a82100f8014f107082e01680a9050026411008703c012408202900c0047841aa0a904c80a6f00f803f81f40f207403400e006f6808403e81e40880350148050018008002f883841800990440214080010f107082641220880428042bf83000817807c01e40e806802c015c070037a003000fe04101a80a40415501fa0f107403841900b8054829012008803801a00b004d02480e00600290120040011fe0f1074038419e070fd07883841920a90387883841a204e0264001e20e106482e01520a604401c3c41840b805482481140880430210091e20e10688130091de0ec07583701a00cd04601326412e09003f81e40ee010a003fc1e20e807083001600a604802000e004101e00e006e03000866026412e05602600dbf019c0cc064030016809904381e409204101c00d00520190067b03201640a904c821c090036f907a03c41c20d805482640f1800b404202000d004d024810407003701a80a40480140040017fc1e20e106682a414008803800b8021f80e1054828011007c0260043c41c20d806b83241520880438122000fd07d03700f207501aeb030814409e04e024811408402b0012d010e0340027f03dc1e40e606b02dbfc1800a9050022010e0400170042900c803c81a00a004902200a4033e00ce066032016809204501e40e205002080d0052019e906c02a414009904b0250110029a403381900b604f027012408a04302140d0050024811006c029b883201800b404a02000d0054028012408804101c00dc06a030014807003000a0040013fc1f20e8070836017009e04b824810c07800b7c83841b00a904c824410c0840240042e20c8034014009e049022002000fd00d806803081700b0054828013209204882281100180085041f00e106c031015209004402000f207403881a009a04801c00c0021f00c005a026410007903a01a008203801a80c0048019f107083601920c405482200917007083601920c606202a411008003881b00d00480187083001420990480218100068024810407003701a80c0052010be83e01800b404001f40f2071034010407003701a80c0049e00c004c82000e206c034014008203c01c00a404c02400cdc019a0a903c81c409a04902080a6e00f90708360152090044021c10007903881b00900290085c01f20e106682a410007d03881a00a0030,0x23b8232122bd227421a920c41fdf1f131e541da31c631b641ada1a5c199e196218f11867180417ae1789171816c115a5155c151314d7146613e913ad134a12f4121b11d2110710a410410f760ef90e960e260dcf0d520d230cda0c6a0bf90b480ad80a0c08f2085b07de076d06af05c9051804b504030338027901bb014a008b0000)))) else (if page < 35 then (if page < 34 then (0x140060020008203c01b80bc053c20d806a02e016a0a904081e00a8041f9070835019a0b503e0153c01c20d806a03201700b504c824011008704001a00a804d02481040600180088022900c803401740b0055028012402a008fc07c838419a0a904001f40e807103601a00b805001e00c3e01e00cc05a02400f20550248104068029008d5407c032011408003c81d80d005702a81400920380088028011f00f006402d014808804001e40e005502480f007003501800a4023a809904b81e40b205402480da000ff07e83e41cc0e106e03601840a2050024811407c0307803a01700a905202200e0029013801fe01e00ce06602d012007803881a00aa04901e00e006a03001200500220089a83c01200800388124070030014809002200794044012006d03401400700300148090022008003c001fe0f807803841900b4054828013208803e01e00e2068030015409203c01c00d4060029008c001fe0fd07c03a41c20d406683081780b405101f00aa0358003f41f20f406e03601840b8054828813c09c04902280f80788003fc1fa0fa07c83d01cc0e106c03081700a204f024811407c03c6402400d0055028012408c0200088038011f808a04201f0009f20f007083201680a9050026411008103c01c40d0055024810406a029008d3419006802a814009203801800a4048008003ff02100fc0049a04001fe0d806a02e016807802a00fc07803801a809c0480148003fc1fa0f9073038419a0c2051028013209204501f00c1e009904b81c002fe00e8070836017007803a81c00aa0359a83200d005502801240700300148090010007a404a019006802a814009203801800a4048008003c7013808402e011007801e00a0030013c016808003e81c40d005502800f0070035018009002955016808a04201d00aa04901e00e006a024008802ad010807402a812407803801a80900220058803841b00d705c026411008702800c003001100600233019007d034015409a04901c00c0052024008801fb01b80d0066832410a04ca4832012006802c015409a04901c00c0052024008802000f2803400e0060029012003c010007f9078838419a0a903c80a7f01e20e1066832016008603f01f00e006802c013c09203801800a4048011a481a007003001780a4048008003d240d003801800a404c0240045501a807d03a016c0b005702a8113a01c20cc06103001680b00548290144099049022811008003c815409804902080d4052008f907403841800b405802a414809904402000f206802a810406a0290044001e20ec070834019e0b004302100e004101ffc03c41c20c8058028012408604202000f207003401800ae055028013009203801a80cc04e02200a8044010004f107083301900b4054826411008604281e40aa04d024810406a029008fc83c41520a60520264111fa0f10708324152049014d201c20d406402e013209404401e40a804902200a404e008003cd01c20d406803101680a404c822010a07902a013006a029afe0d404e02140a9dc0d405802a814c08e02a00ba520f807083501700b4050026411008504001f40f204901c00d40530007f83841b00d706682800c1ee0f507883841680a905382180f007002a812406803000880232012006802a814009e0490180044018008003fc033016807d03c015409203c01c00d4048014008c001f00f107082dc1680a904c822010c078034012408203501480600280118003e01e20ec07082bc0f00700275301f00cc03e81e00aa049008fc03c41c20b4054826410c078034012408203701a80a4028011,0x2889282527a82752264625c8250a247323a522cd226a21ab212e203c1fa41eff1dcb1d0c1c401b671add1aa119af191718e8181c175d172116a4160c156714ea143913921308125611b2115c109d102c0fd60ee40e730e0f0d9e0c780b930afb099408af0859080307370678063905d604fd049903ce0337029301a0012f00cb0000) else (0x17007f83e41e00e106e036019a0c805c02a413c09704302000fa078038818009003001480580237008003e81f20f007083601900be05c02a413c09704302000fc07803881b0090030014805b8185c01e008003f81f40f607103200c00534107201d00e206c0328110052024b803c010007f03881b00ce030014fe030010007d03601700aa04101a80a40410007e03c41c20d805c02d014009904402000fa07403601800aa04801e00e006a0249483841b00c005c02d013208804001d00aa04101a80a68013407083601800b805a026411008003a015408203c01c00d4060029012548264112048fd07803841a80b00548298144099049022811208003401400980300088022aa04001f80f1070832016009004501f80f807003401600aa0490180080022008003c001fe0fd07883841b20b505482140f8070a003f41e20ef07483841a00c005a82a413208504001f409804101c00a69012806401a00b004902200e0060029012002000f2803400e00600290118023f01f00f107083401980b004c82000fc07d03c81c00d006002a813809804902080e3fc1fa0f107083741840b5058028814209c04c824811407c0387083241700a9050026412808802480a7e01e00e106402f016a0a9050026411008703c81c00d00550280124070024008802000bfa0f807803841a80d0067832016a0a9050026411008704202000f207003401800aa04c02481040700240060022980cc036014009e04d023811001e00cf806402f016a0a904c82000f205502801240700290088017e01e00e106a02d41520a004c822010e079034015009a04902080e0060018008fe83c41c20d406402a413208604201540a2049008fc03c41900bc05a82a413208804202000f20550280124070030014804400b00078838416a0b004381f80f80700288124023e20e106602c00fc07c03801380997807e03e01ac0b605a82c01520a604c825011c07e03e01e40d005802a80e0052027fd078838419a0b5058021c0f8070fc07c03d41d20d405981d3fc1e20e1066831816c0b004701c009c029013de410805502480a4028011002fc03c41cc0e407083581a80cd05c02c014c09904382000f207002b815009204101f80a4048008fd078838419a0c205e02c014407c0386a02701080540027e83c416a0a9051028013a099049022010e071014fc03501900b805a828013208804382000f205802b81500a004d02480e00520180088017e01d00e106c82d41600a703e01e00e1f00cc06401f40f005802a812408c0440088023dc1e40e807203341840bc05c02bc1520a40510230111f20f107082d415209904281e00e0049014f083601700a904c82501220880148047e01c20b5054826410207803881a00aa04902080a4023ea0d4066032018a0c2024ff839c1600af05502a411c02e9b02d80ec04101c00dc05e02900b7c83c01c20c805a82a4132088043821010207803881a00aa04902080a4023f80f906c03201840b805a8288140099049022811008403e01a00aa050024809003000c00400169210007803841b00cc064028012007e03881a00c005502681240880300088030011f00f007082d415209904282000f006802a8124082029010806002328034010406e029012002000fd00b805b82bc1520a40445c410805502480a4028011002f403601a00c90618222e208402a8124052014006002000b710420110052014006002000bf20f006c03201840b805a8288140099049022811008403801a00aa050024809003000c0040016aa032012008a034015409e049018008002200a004001fe014809404402140f00550248117e01e20cc06402d41520a004c821c0f006802c01540920410148047e01b00d406402e016a0a004c822010807803401540a00490120030010005fc066021810808003a0154092041008f603841b40bc05982c01480a104c824811808a,0x2be92ab5298e29012890281f2795268825d624e324b423c222b322282142209d20461f3a1e6f1df21cd91b721af41a361937189317a117091699158c151c14c6142f13cb1298121b11df113b10220fa50f0e0e5d0dd30d560ca50c4f0bec0b7b0a89095608490771070d06b70653060a059905350402034e02de0206011400970000)) else (if page < 36 then (0xea07483901840be05c02dc16a0a6051027c132036d605d82e016a0a404f025c12809204300d002df00f006402d415209904a02000f207103401600aa04d0240104070030008f8030010007d03c81c40dc06802080e0060020e506c034019a0c90548220091c20d006682d415209e04e026412808703e01e40ea0550270130069700b5059029010c08403c81d40abfe0fd07a038417409e04e024811407cfd07303901c20cd06102d41520a204f026412408a03c81d40ab7906282100aa02900a0030010005bc03e01c20d806b034019a0c606282d814008e04001e40e80680300138071f00f006b030816c0a204f027012408a04202000f207102a81340700300148050022008bc03e01ac0c205b028813c09c049022810808003c81a00aa0380025c410805502680a402800c0040016bf832013808702455506a027012408502a7c030016808003c81d00d004101b80d4052008003fc03c01c20d606a02d01520a004c821410007903881a00c005502401040700340180078038018008fc03c01980b404001e40e2055026810406a029008ec02dc1520a004c82200aa03500afc03c01b00cc05a02a4140099049022811008003c81c40ae05502080d40520110027803841ae0c905a02a4140099043821010007903881540900410148060023c20dc06c03501a00a003f01800a9fa0f207883a01c80e106102d41520a204c825011008603e01c0068029fd07883a41c20c205b82d41520a204e026412809204502200f803400c4001fe0fa077038417c0ba04e024811407efd07603981c80e106102d41520a204f026412408a03e01e40ea0558003f41e80ec07083641a20bc03e6c035c16e0a904c8250110018cc04201300097c07e03200f20550268120083f80cc06402180f2072033015c0aa050027812008202600b0038018008b5009c049022805201c00880280134107c03201680a9050026410e08003c81600ae05502401040536e0a9050026411008702a80d402be20e106c03501920b4054828013208704201800aa04801a8063841b80da06c03581a00ce05002780c1fc0df06d035819c09efd07083601ae0d0063828012e060be03f010c079036015409a0410037c83a01840b0054826412408a04402181097c07e02000fa079038817006be00e807083601920b805a82a4132097049024010e08003881a009804801800a4023ac0af054829c13c097049021802d3405a01e40aa04101a80a4029e00b404802000e2066032013c09a04201e00e006e03501800900440140088038014008fc07c02d0100078036015409a03c01c0090029f80b404001f40d805502680f00700350120053e01b00a9050026411008703c0104072029e906482a4108080038815409a02400a0044010005f007403841b00b805a026412008804281d00e00550240104070035018009004201100473035819c0c706102d010c0349a02d00e804101a80a4048014d806a02e016809e04e026412c08a0440210031fa0f907083381920a9050026412e09504201f00f006002400a7dc19c0c7061025c1093406c03501980b805a028013208803e8130078038014cd01b00b805a028013208803e815407803801a80a6200ce06602d015c0920480140068029008df01fe0f907403841b00d006782e016a08003e81e00d805501e66024810804c0024d41d00e106c03241320970490228110087042015409804801480900280119a03601700b4050026411007402a80f00700350126350b803c019008003f81f40f60710320120060029,0x2800275c26c525d3253c24d9240123912314224921d820e51fcc1ef31e821e431df71d531c131b6f1aff19f31901189117ac16c7163c156414f31490146113fd131812a511d91169109e10210fd80f680ef70e6d0e090cfd0c8d0c290b100a7909e2095808b4079b073806d4063d05720529047703d20347027b023f014c00a70000) else (if page < 37 then (0xcc45a905d028813c03f0198088043840a204e024812008a043821008402200800280095541840a204e02481200870210088020004b020da06102880b404201d008803df00e106c030016a09c04c824011008704001e40e806802c01040700300080013e01b00b805a0280132090044021c10007903401600aa0410148043e01980b404202000f206802c01540980410127c03841b00c805c02a413209104382100f207102a81240820290087c03841b00c805c02a413209104302100f207102a81240820290086002d012008003c8154082029010004000be00c803c81c40d005802681240880410180022d012008003c81d80d005802a8104052014008530280120066030014008003601800a004d022010407803801800600212408a04302100474007f83e41800a904c824010e08002080f00600200087803601800b504c824011008404001c40d0055026812408203c01800900400100040017841b00c005c02d015209e04e024010808003c01540880410148080020008dd06602100d8055028013408802400a0030010005b8821009a0490148090028005fd07c83841b80d806102f01700b505482880f8078a604001fe0fd07c83981c20cc06102f014407c036014009a04400652028013407f83f41f20e907083601900c005c02d01520a004c824410e08404001e00d00550280104078029d805a02a4140099044021c082039014dc41fc0f906c03381980c806002e01680b00548298140099048821c10006c03401540a004d02080f00700290085c41f20d806002e016e0b40548298140099044021c10004101a80a7f81fa0f707a03981b00c205c02d41520a4051028013208a044021c0fa029f605c02a413209004381fc08203f0087e035010007d03a01b00b805802a8110078014d8054828013209004381040720290086c03501700b4050027c1320880438212000fc07803841b00b40500240100071034015409203c01c00c00480140086e03101600a6048021c0fe0710378130021fe0f907403841b00d405c028013209004402100f807803881800920410148042000ff07c83d41e40e807303601a80b805a02a4140099048821c1080290087c83c01c20d8060028012008003e81a009204101e00dc06002f0148042820f004001c40d004d02480c3f01e00c005a024010007f03881a00aa0410148050021c20c00548264082029008da906d03201840a2024007bfc1fa0f107403981c20d905c02a413208804281f80e005501a80a402bfe0f107483841840be05b82c015e0a9053028813809204702280fc02e8003fc1fa0f207703b01d60e6072038419c0cc05e028811a08503e013c09b3406c03201700b4050026411007902a8120082029f006c02e01680a004c8220108079038015408804101480300110007f83c41d00e106c03501920a904402100f80700247c02b80f207403701a00b005701f00e006e03001780a401d0007f83f41e20e106683081600a2050024811407c0380183e01b00d406402e01680a004c822010807903b01a009003c01c00a40310007e83e01d00dc06a02e01600a9053026411007c03cc001fe0fd07c03b01d40e807303701a80c205c02c015c0a9051028013a099049022811008703e01e40310007f83f41f20f107783a01cc0d806102e015c0a7051021804dfe0f907883b01d00e106c02e01600a704301e00e00268003e41ee0f207883841920c205482641100708003dc1e40f107403401840b005101c35013808502a00a40220098003fc1fa0f907583a01c20d806a033c1920c005c02d813c09c04c825811008503f01d00c005702a812008203801a80c0041fa0f907a83741680b005202300d803c01c00d406002400a0033fc1fa0e1068033c19a0990307e83e41ee0e4070833819a0c906383081680a904c822010807c0148067fc1fa0f907083601a80c905a02a4140099045021c1080810388120083d00e406c03501920a204f027012e0880438210091c20d406403001520a004c821010207102a8120082018e106c83001320810388123e01e00e105a82a414009904202000f2070034015c0900380148060018008,0x2ed02e5d2db92d2c2cb92bba2ae22a4b2973289b2811277a26e325fd25c1250f23f62304226021fc2158207f1f241ea71d3f1c661b741af71a6019e31966187317e916ea15f7151214ae13fd13a7134e1269118410910fec0f210e6f0db10cf20c0d0b5b0a0d0941089007f8077a0724059504ca04670382029d01f9014800f20000) else (0x3e01e20e106c03501980c805c02d4140099048022811008704001e40e805002480e0052010fd07083601a20cc06402d41520a004c824010808103801400920410148043f41e20e1066030816a0a9051026412008a044021c10807903a8157e41e20d805a82a4140099044021c0f2029e106c03201800b4054828013209004381e40e004902080a7f01f009003c81d00d005802a81340820380087e03e00fa07903a01a00b005502681040710007c03841a80cc05a028013209003c81a00b0050022010407003701200500210007f83841b80a004c82400c00560087883841b00c805c02d01520a004c824010e0790248104052010e106c02a414009904802100f00700248104052010e106c03201800a904c824410804902080a7c41d80e607203841a80ce05e0278138092045021c10807902a814409a04902200a402800c0047803841b00cc064030816a0b0054828814009904502100e006802c01540920440148042000e106c034014005d02a8136000fd07603841780b805a829013c092045021810807903a8157e01e00e1064030816c0b405802a41440a00490228110079038015409204402080a4048010e106c03201700b4054826412208704201c00d005502480a4021b00d405c02d014009c04c823c1100870427083601800b4054826412208604201e40e00550248104053b00c805c02d414009904401a00b005502801240880290060017c01c20d806402d415209904882100f007002a8124052010e106c03201700b4054826412208403c01c00aa04902080a4021c20a9050022010c08403c01c0021c20d8064030015209904201c4092041014f083701b60d4068033c19a0c806102e01520a605202201080550260127c019007903881a00b005002481100820300120050010005,0x14761350125e118610fc103e0fa70f1d0e1d0d9f0cd40c300ba60a73095a08f6082a0704063905af04f104260368029d022d01a300be0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2395 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7903+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7903 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7903 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7903 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7903 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7903 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7903 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7903 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7903 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7903 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7903 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7903 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7903 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7903 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7903 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7903 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7903 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7903 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7903 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7903 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7903 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7903 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7903 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7903 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7903 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7903 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7903 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7903 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7903 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7903 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7903 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7903 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7903 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7903 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7903 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7903 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7903 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7903 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 27, refAt (2368+i.val) < 7903 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2395) : refAt (i) < 7903 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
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
    · by_cases hp9_14 : i < 896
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
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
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
    · by_cases hp28_33 : i < 2112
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
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7903, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2395) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7903, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2395
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b707ce837f41bae0e3d019d81d6c0eb2075d05ed806dc016203df01f080f6c0e020b3f00a081cec24d601e900f582fcc12160c29000482a9c03ea01f706b28314c0f9e08d5015c80a8c0863029d0428821bc080a11c88151c1d740eb60f51054e83c5a0043123507ce81edc00e6075b009f80b9c1bfa075903ae82f6c07ee01b700588375c07be03e103808418c1f2602a3033a8355c0d020621009981c54054e03c904488383c120e0abf036281d94053a1139030583d0c001200e305ba82094004201130171801a406720049031940a9e0d1a0b3f014481cec03ce0243006982b4416860215031980a9606720bc28151c01cc1f26123507ce81edc0eb6013f0173837f40eb2075d05ed80fdc01620dd701ef80f8407b61063071e804540792089107078241c133e0abf036281d94053a0ec70151810c4054a11c5015381872054b01330152410c61f2600b107a88187c054f0009038a807d416160ad68152c48d41f3a0e0f014e81d94112206c501e48267c13fe090703db837f41bae0e3d03ad81d640eba0bdb00db802c4054a02a7018382704098602d7011082d04047a000906e58359205af01f500f9818a2054f01b7005880b8c204a103d008b83d24234d02a583ae81d640eb601b70831812d414620a85018381064132e02e30812805dc1a3a002307a4840aa054701b7005881c040512050b093980b8c0282073b0183805bc03ba01cb0226812d415c60e3e80b7c07a40486083b0765404561c7a0f9303ae81d640eb601b7005883e740e02011502d7832440c4a0679077a84a5418a60339016482a9c12820f49078f404560512127300a081cec167e090b00f4807d41d950073891a804fc07ee01b7005880b9c0f6e0f9d06fe8375c07be03e101ed81c0420c60c9f065f83484128603c904488383c13fe099f036281ea400e6097f025a81ccc089201150099833a41b2a0a95085180a9c08620cd50688809f4041202230119808e41309011581e481edc07be00b100db8418c193e0cbf04bf828c406020307025a82a14089200df01ed8348407c202e703808045402de022105a0808cc0476005b054e833a4152a10a30153810c400f60d1080b7c327c12fe04b501e48037c04fa028301468335413e2042d067c833a407da00f3054e83c9404760177009880894199a016e808ac0f7c016201b708318327c197e097f025a80f6c1a42070100fa807cc03ee0d17042e8230405ae0709094b81bbc054202a303c780a941a220e5706748264c153a049d008a82864066a0ca284bfc329412f3028304b4c2fa404c208fe8399c48d4027e03f708318327c1f3a02e701f080f7c07b60d2104a183e0403ea0715003980f24133e0e0f06eb832fc016207b706fe81c04096a0a31018381ccc02660ce906ca82a5419aa0d11013e8325a0e6704b500db802c40e020969066a827c40e660ce907a482a74022e11a684b4c07d40e2a027d064b831d41a22023b054a82a7419d1073384f882b6c1e260ce88039c48d4027e02e707ce80f8407be03f701ed834841286089103d481e840d8a03c904cf827fc1c1e1063064f8375c197e00df06d8806dc016207b706fe81c040282073b01448142c0b020d8902c6812d400e6033b052b849940e12022105a08090c0476023d00018002403ba0a9d061480474023e0c4100cb815a41afd0709865f807dc199e1297024a8284c0546089d06748049c15390073814481cec0162070107c081b8c0e2a01f501108090c046a0239011e825a403ba097f09338034c185207090399801cc12f1094388318327c1f3a0dd7065f8037c036e00b103db837f40e020c8500a081cec167e126b014482b4403d201eb01218000c00120d4905f98242c04120a9d06148328c130e01f5066a833a412860339073d812ac07760eff03ca81f3c10a2099f015184a5a07ef02e703db83e741bfa0dd701ef80f8407b60701083181a5c0b6605fd032d8179c0d1e0cd7033d82f6c17020e3d03428314c026600f3055382504021a06e50361807a4024e095b06e5800b40d46062703e781e5406760e81016081d940ed60e0f07568214410de030b034e810140802006d07d28126404fe08370352404fe246a0701083184a14253e05d702df8172c0b7a05c902e9826240f72013f017980bac05da0a4507ac80ea4016201b700c780fdc13b210b1052382eee228a05da8523c0a0c1ac509d9891a84a14253e013f0176816f40b9205cb02df80bac148a098907ac80ea4016202f308318174c0e0205cf04ec827761b7e05da84ecc04fc05da129f091a816f40b9205cb02df80bac148a05cf052384a1420c605d302eb81ee405e6098907ac80ea407ee033b03ca8063c036e00b102dd838ec187200090372816441f3a0701025a8203c25621053020f8104c0832099704ee805140266044902e88365416b605dd04ec809f41ac509dd80c78039c0b22058f078f804141a6e00230580808ec142202cb0112838140b8903f780c7806dc016200e7000481b940bae05c3093681c5403ea002d013e80a0c010e05dd02ed8045c1b2a0109008280fa6020205d081d4c418c0ba600e7000481b940bae07b904c48172c0b7e0f9d02ec80cfc20d208f5025d8107c20720b0102e78120c148e081504ab8257c242a03cb06e58176c08ae045908cb8170a027f1285091a84a7c0bae07b904c48418c0ba605cb07ce81c04248e12a100db8063c255a0795019d84abc027e081101df834c4075205db095580a0c03e60221093b808c4047e06e500048039c1cce006900b38254c00aa03e90362841d2075307b9025a845140b0a0d14809fc3e740bae0989095084abc20c605d300c7806dc248e07b902c88172c0b7e05cf0955812d4101e12b104ee804fc028a01330205811240ba203a901fb80fbc1776042f021880eb40bba05c104e9809f4017a0f19050244aae0bb601f30955427761f3a05d704c484a84255e033b092381ee420c605d302c88172c0b7e04b5040784ac4256a027d014184acc0bba0a31022482a14083209dc895ac16442569) (ReplayFast.packedGroup 2 0x2a302d7832440cf20695077a81a0c18a60a9d0553825040476025b037281b0c16ea0ae1069b83a040f9e02c9068b8415c0c6902a3817381edc1f3a0dfd06eb838f40f2a075b03ac81d7417b603f700db802c407be03e101ed81c04051202a308e2819dc0ce606e50004804e425020b4107d382f4c005e002d00fb81f3c166a06308151c0a2405ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdc5037283eba088b0445020c8104c07be03e108318472c1cd60579070140a8e05ce07b707ce837f41bae0e3d019d81d6c0eb2075d05ed80fdc036e00b101ef80f8407b6) (ReplayFast.packedGroup 0 0x44d80a082d7c088a))))
def a0 : List (Nat × Nat) := [(16,0x3841900c005a02a41320910420124082029), (57,0x3841900c005482641220860420124082029), (138,0x1f00f0070835819c0cc06402d01600a9050026411408704201e40b00550248104052010), (159,0x1c20d806403001520990420124082029), (183,0x2e20f806b03381980c805a02000f206802c01540a0038), (337,0x3c01c20d906402d4152099048821c1080550248104052010), (338,0x7b02dc152099043810407e036), (339,0x3e01e00d406002a413208703c81a00b005702a014009a04902080f0070030), (363,0xfc05a01e40ea055), (468,0x16a81c20d8054827013209004201e00e004902080a4020005), (500,0x19c090028812408e010), (507,0x7083641900a904c82441080780248104052010), (536,0x7e83d01c20d905e028013e091044021c0f8010), (546,0x1fa0f107603a41c20d906102f016a0a90510278138099049022810007c03c81c40d005502200e0052014), (550,0x1e20ec07483841b20d606a03301900c205e02d41600a9051028013c09c04c8248114088043821010007903881a00b00550268124088038014805002000c), (1185,0xf807803841900a9050026412208604201e40b00570248104052010), (1204,0x3f01f008003e81e40d00550268124082038), (1212,0x1f80f803e81e40d00550268124082038), (1215,0x3f01f008604201e40d00550268124082038), (1262,0x3f018009003c815409a04101c00c0040010), (1315,0x3e018007d03c81a00b005502080e0060020), (1501,0x1e20e106682d416009004381f00e0010), (2389,0x3f01f009003c81a00b00550268104070010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa09016d81e24197e0c85039d80504036a006b066b802c4031e0def01448362415a2090b045283c5403ee129701fe801ce134a0cd48035c108c222611ae8029c0bbc246a002101e28241c1f3a085101ee813f4131607b706fe8375c0e02106307638456c05c20999003580cfc0eca0ca3066b832fc190a0e7b00db82cfc051206e3038a807d41fed0021891a83e740e021063009f80f6c05ce03e101ef800840b9605bd02e9826240baa05d90357802c4036e007503dc801cc054e06e500048038401ce081101df80514016a0bbb038c807cc1ac608ff05a0808c4047601a900348042400aa0101007b82c240ba20b9300e784aac02ae015901af817741a660dbb002940d7e095e08fc80e7c0efc102207b902ba812d407ce0d0b00e6c1124017f03a7040e402d6246a05d903dc80514077e01b700588418c0ba6058f03808142c0b02035f009c8073c039a05d102268176c0e3201f306b1830ac11fe0dcd011c809840bba0bcb0544822ec016a00bf0263c0674185d044d82c0817640f72014506988204420c605d302dd816440b9605bf07ce812d40f9e03e702c68370c1a16049502ee815f407ea01f70104828141cd609e3058440d7e0bb205bb02c8804141682023b00f98088c0bb602090174c12d41c190145814480a0c177500e1891a80084054e00090372801cc0676007503dc804fc07be05d900db802c407b605d504c48418c0ba6059102e5816fc07c202e707ce81c040b9e0e3d095584ac4096a080f03e7803840d8602a900a2804cc1462044902e88106416b6042b02178114c0bba05c1013e82bc41a660953038a80afc11a902a782e58297c0b76059102c7817240b7a05bf04a080a9c1872077d03bd81ddc124a0b17049c824b4125e0937036781b34136502a982ec806dc0dca0009078f804141d02023b016480894042605c48070c1764036e00b104c4816ec0b7e0f9d014480504226e0b41000480a9a00e7007503dc804fc07be1235001081764036e00b101ed817541312106302e9816ec0b2205cb02df80f8405ce0f9d02e183e4c00e6071500fa80a240986027d014180a340bba05db06ca8488c0ba205cf009982a740476011701128021c042611bb02e2401d6027e03df091a800840bb201b701ed817541312106302e980f8405ce05d70144801cc01c20d3101538039c00e902a784c4816ec0b22058f02e4816f40b9605bf093e401d60042123502eb804fc05ce03e101ef80f6c0baa106302e981764036e0289003980e3c027205d100a88052c131200e1019d81e5401620f9d038081b9400120075036980b0407ea02a9065680ba4054e05db039c830ac11fe0cf5011c8131c06be0bca8153c175c027205d100a581764176205dd01048088c0486044d04a9401d6001206e50010848d40bae013f017380f8407be03db02ea8418c0ba605d900db80a2400e6038f009c8174402a20989007080a9c1a62033b03ca802c40b76059102e583e740e02031b02ed81c640e7201f30615823fc151a0231011c8098400d20bcb01298015400ea02630941817040bba078303d980aac17b9031b800481b940bae038f009c8174402a2014b08318174c131200e10153834c40676079502ec80a24036e00b102dd816440b960f9d038080f9c0f9e0bb102ee80824044602430118808dc00d20055094181e0c089a0953015f83a04005a0325057a80b3406360b9d02e2411360bae098902e98172c0d8a06fb06f882f0417260b1d02e040e3e20c605d304c480384054e0d3102ec8175c051201b70058816ec0b22058f02e4816f40b9605bf038082fcc0bb603e7022681744076a04e500748039c103a0941073180e3c187206c70364413961a62033b02eb817641312106302e9816ec0b22058f02e4816f40b9605bf07ce813940f0206d3016081c2412820e63061c81b260d9206cb093c41cce13020f0e8384c06dc0e0206e50004832b4250104e582e880ed40e02106302e9817640bae02890058806dc17e60d3107ac81b940012128105a080afc005a11f48226c175c0b7e05cb02de817240b760f2b058c81aa40bb201b70058816440b1e07010079806e4021e0b110073849ec154d01b98144807a4047608a90536808840e6a073700dc807be03de0a6a8153c17640bae028900db802c40e02100502b684aac0282073b00f482a7415a205d10104837ca01c305d902eb80a24036e00b102dd816440b1e05c902de8172c0b7e070102e7838f425560b3f00a081cec24d607cf00f48090c153a0ad10553835e4168605d10104830e4057205c502ee8349c1c75007382ec802c40b960a5f04c4816ec0b22058f02de816fc0e0205c307c981c5403ea0f5505c78268404420941036b808d404720c3907318022c01a6092503bd81ddc24fd0021809f80f7c07c202e7091a83e740e02106303db8375c1bfa03f70058806dc00e6075b03ac81d7417b60021019d80a8c0b56067506ab81a0401e60133007080f2411220e0f048381b140eca029d089c838dc0dca000900718314c1e3e0825069b808ec023202e30285813d4007a0b13043681a4413ae0bab0349809f4044100e182d5817d40ca606af034682cfc054e028900f48090c0e2a071901108088c021e069105d581d0401c200e300ffc312403fd02a3819d83e740f6e075b0173837f40eb2075d05ed80fdc036e0dd701f080f6c1c7a02a301e4822441c1e090704ff8267c0d8a076703b280a7416120413020c8113409ca11c5033b819cc0dca00090656803cc12b601088272c38f40676075901738418c09ca013307a880024195a129c8272c38f40676075d03ac81d6c036e00b101f080b9c07b61063024e808ec02ee012706e5813941b8a06e50004832ba09cb033b01ef80b9c096a0997068e80afc1d0209d706bc809f421a1049d83ae81d640eb60105000483d44153a102c8226c38f40676075900db802c407c202e707ce80a240a1602e3027281134238a0c2d02d1819cc0dca00090629804e41a6d044d871e81d740eb2075b00db80f8405ce03db07ce8418c0899) (ReplayFast.packedGroup 2 0x765074680b8200a7002101ee848d41f3a04fd01778262c078a07b706fe8014c08421113003a80cec2029007580108014c0ac602ef091a80f14120e0f9d042880f7409fa098b03db837f420c60ec7017081d94251e12868029c48d41f3a07b7017780084078a02b303d481b14133e09ff042880f7409fa098b06fe8375c0abe0701002980cec1156))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5bf02e5816f40b9205bb079582c640d520009037281b0c23ca103705bc80a14247e05dc8029c008409fa03dd091a83e7420c602ef01e282144120e0053064f844e41412) (ReplayFast.packedGroup 0 0x1d60152))))
def a1 : List (Nat × Nat) := [(16,0xe106403001520990420124082029), (41,0xe106002a41320910420124082029), (53,0x7c83601a00c905802a4132092045022010c084), (57,0xfd07a03b01b80bc04302100fc07c), (58,0x7c83c01d00e106c03501800b805a028013209004402100f007103401800aa04d024810406e0350148050020005), (95,0x77837c1b80d0067833418804c), (162,0x3c41c20cd05a82c012008704081e4082010), (220,0x1c0c2920f807801e40e206802c01540a004f0248104070030), (230,0x8003c41d80df06e034019e0cd06202c00e004c), (247,0x1c0c0f207503501980c8055), (255,0x7a01f00ea0720320150084034011002800c004), (337,0x1c20d906402d4152099048821c1080550248104052010), (339,0x480210020004), (340,0x7c03201700a004c824011008703a01600ae055028013409204401c00a4020005), (372,0xfd078838419a0b504c824812008a03f01f00c0010), (397,0x7e83e01e00e106402d41520a004f026412008402c015c09204402080a4020005), (431,0x7f83c41d80e1068033c160070), (455,0xf807803841900b5054828013209004201600ae0500248104052010), (590,0x14806b033819009e04e022810e08403401600aa0500268124088029), (611,0x5001f40c005d02d015407402100f006002000a), (921,0x36d16a41840a202100e804401e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d08f18427416120f5d0629819b4082604190372803ac195a00b107758085414820a7f04ac82584238604b504cb814441bb611cb068d4085605de0f9d019d81e541c1e0767084e819b41dd6076501e48241c053a0f5d06568375c0cc600eb03db82c2400da089103628267c13fe05f10328817841bfa106307fc83fcc1f7e0b5f0222819ba03ef0021091a83e7405de0dd70331834a40bc20053019d81edc1bfa0701033583fcc0e7602b301ed80f8407be12030334819b4016201b305f98242c15a2066f00fa807dc04260209010a81f3c0c5e0671081d82b7c11aa031901ac80ae423e102b38010848d41f3a02ef06eb8198c0cd6073b069481edc1fe6059f02f8819440bc20053019d837f40e0202b3033683efc01620eeb00d982fcc12160fff0337807d403ee024303e782354057e02b908f18314c128200eb03618443c14fe090f0423818bc1a9206688159c0084246a0f9d01778375c0cc6066b039d834a40f6e0ff3002980cec0e02106301598143c1dd601b3014480b7405b60d9b07ff81d9409ce02b907ae807ac04be086f007581b0c1d6611c305af82d220567123507ce8008405de0d29017c8375c0cc6066b039d81edc1fe60dfd02f0819440be20bdb03328014c06760795007680acc00ba006d058482c741bc60cf28159c008400a6033b0694819ac01da123507ce80bbc05f20dd7033181cec0f6e0ff306fe81c041ffe01e700f58097c056602e0817cc02bc014a08e7031740ace067602b305e440b860cc6066b039d8193c0ca2093b02f7817c40cde071900cd82f2c10fa00cd065e8294c0dba070b00fd83c3c05c202b9047640b860cc60d2902cf8178423c60c5506298318c128102b3820d810541a5205f1032880cec0f2a07cf02598115c090e0159092c8493413920c2280acc198c1a52059f02f080fac1d6611e30659403b605220285013f819bc0ce20bc906068106c1c690053817780084246a106300298199c193e00e181ee801d6078a00e08029c48d41f3a02ef06eb8008420c6005301e48241c02b203dd02108403c01c20cbf073d8406400ea00ed00548335c14520a4106528073e03260025064540566246a02ef07ce8014c112207a9036280f24120e0e0f03db837f41bae00210831817840b3e0d2903318186c1d8e0f9303b381d94053a11e3084e83d7418a6066d0075800b403ea11a704ab8019c14fe0a55090280b8407c20e9e8029c0bbc0042123508318014c07ba03c50070801d4190900e1848383e7410a2075b04e281d94053a0f430810401d605de123501e28241c004203dd07ce831640f6e0dfd06eb81c0420c60cbf073d840640dc600a9066b806cc051201f508088262c1d8e075f016d81f8c060e083505554014e246a0f9d01778375c0f6e00210380834a40cc6061b033583e4c0e7600a9038a83fcc00a60fbf0336806cc03ea0fff077e8242c1fee03e10487818ba00a7002103358186c1a52123507ce80bbc1bae07b7038080f7c067e0e890029806cc051211a700f183ffa00a7033f01ef80084246a0f9d017781edc1bfa05e102f88194417b6066506948375c0cd60ff3030d802a40cc6073b08318014c00ba006d07fa83b340ee60ead059881d9c0c0a007505a78378c249e062e803ac0cfc1a520291013f82dbc09020671040a811ac247900538177848d41f3a03df00108186c067e0e890831834a4248a0dd703db819ac1fe6071500548198c0e760f9306fe817840be2065105ed81c0400a610c107ff819bc03c601e700f4812cc23060459024080c0424aa12508029c1edc1bfa05e102f88194417b6066506eb819ac1fe60663039d80a44050a027f0147819bc0ce20ff106068070421d601d901f5807ac1d660f5c8010c48d41f3a070108318008407ba04fd0029816fc0b9605bd02e48174c131202a7003a8366c148a00e103dc810840ac6109b05848176c1f9e02f9017980bb40b8a03a90052806dc031e0567052340386004204fd091a83e7407ba005304c4801d41b360521019d81e54054e106302e9816ec0b22070102eb806d401c202f30176805640bb200b100c780a24148e05db03e78073c0b9e0deb040980f9c0bba0b8d02e280be4059208c30159804e40ba20ceb06128334c0b8102b382ec8291c0bb605d70144816ec0b2205cb02df832c418ce01f702e08125c1e7a0afe80e7c0a24031e00b100da8039c001206e5038081b0c0e760141059f8242c129a04e3068b4056601c202f30029848d40bae01b5003a80cec0f2a05bf02e5816f40b9205bb079582c640d520b370153800240dca098908318174c004203dd07ce81c040ace042306ef82c740bb605c1038c80a140e720c610930817740b9e126301de8079c04b2100108c4804fe027205d08070c014c246a05d700da801d40676106302e980a9c01ce00090372826240b76059102e5816fc004204fd01ee83e740e02124707e78243c11560ab50733817140eca05d500708176405120d490121808c404720953003481bec0dee004900ed8034c0b82056102968214a01c305d700da81e540b7e05cb02de817240b760f2b058c81aa4166e070102b38108c1bbe0b1d02ed817040e320285091d401d6246a106300298174c054e00e7000481b94004205c3005481c54005a007503dc810840ac6109b02ed8293412ae06c302e7823d4104205d90261806dc1ead0075891a8014c054e106302e98170c005a07150054816fc0b9605bd02e4816ec1e560b1903548039c001206e504c481644004204fd01ee83e740e0205d700da802d4067e05670211801d405e602eb01768465424be02c9016580a44050a027f05b7817140baa048102ed81774030a0565022a8270c15ae07250048805d412ae006900b581bec00a2015d04b9829aa016b05c302ec8063c05120f54803ac48d400a60f9d04c48008409fa03dd0487817140bae01b501538418c0ba605c30016816fc0abe033f02b38108c248a0b5d07a181e1c00ea05cf01de82dc4081208e9025f848dc0bb9007582eb806d4054e05d302e1800b400e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd703f1820cc016202890667820d411460147065281c6403360905065e80984026a0a1f0674833041a410147866b832140e76018d04858051c026a08a501d5833a2031b018700c6838c423660d2080fbc014c06760795091a80bbc0f6e0f9d06fe8375c0042106302f0819440be2059f06948198c03ee03c904488383c120e099f036281d9c0eca) (ReplayFast.packedGroup 1 0x51e05de0f9d01e2827fc10a2033b01ee8331418b2079503db837f41bae07010831832fc190a0a13080c81d7c0e76))))
def a2 : List (Nat × Nat) := [(16,0x7083001520990420124082029), (41,0xe106002d01520990488210082029), (58,0x1c20d806a03241680a905002641220870420120052010), (90,0x3e016809003881a00aa0490208090020005), (112,0xe106a03241680a905002641220870420120052010), (118,0xf907083601900b805a82a410e08103c01c4090041), (159,0x19c0900388144092010), (163,0x1e00e106482d415209904882181080550240104052010), (172,0xa603f41c20dd066032011408403601540a0048), (231,0x1f80d403e81e40aa04d022010406a019), (251,0x1c20c806002a41320910420154082029), (380,0x3e41b00c805002641100870240104072029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98908318174c0b76059102e5816fc1f3a1247073380b840bb201b30144811141ba602ab061883584070e08ab01c080dec0df206fb039c8001c0599037b8029848d40bae098907ce800840b9a03dd015582d1c0ba201f103ca80cec163a05c100e08418c0ba602a702228374c070e00ef06b080e0405c205d902dd816fc0b9605910618838c41156028900d98399c248e070105468076c03e603a70166c176c1a9605dc8155c48d40042005300f880b84088a02cd07ce8173407ba0dd308fb8175c0bb2028900d980a9c20c605d3019d8399c1312124702e5816fc0e02030101828105c06f606f9037d81ce40bb60d4b02ee80e740326000704518113406fe0243015540e760bb205bb02c88172c0b7e0f9d04878366c0b8a11ef06aa4001e054e00ef02ec81b941312070100038064c1ad6095501ce8088a089b05dd01f38374c0bae05d90144806cc0b9a03dd092380cec20c605d302c88172c1f3a0b57040e84904114605d103b680dfc15b208ab071881754114a04ff01048068c0fae083f01cb802f40182080301c2c21dc0b81037b8010848d4088a0dd300298175c05c205d90144806cc131205cd01ee8491c20c605d301c28176c06f60243012f828541176019f047540dee00a6123501708176420c605d302ed807cc0e32002102228374c0bae028900d98173407ba02a700f883e7406760e6704c48491c0e0201db07e9804bc0ba2037b05ab803bc089a090f0455817140eca0d5502ee81226087609128226c07cc20c6050700c9823ac088f019f070140e16246a0021002981734082e0f9d01ee811141ba611f700f88172c0b7e07cf01f380e141a8e0585047440e16060a0301091a8008400a601f1017081114059a0dd302eb81764051201b302e680f74054e106302e983e7406760e6704c48491c0b76059102e5816fc0e0205dd00df8090c070a00ef01d38243c156a0dd902e240e9e048601e702ec80a9c0dca098903808001c0326094d011181bdc073b050d09258237a070b05d902e680f74074e08a300c980dfc05570dd50111406fe0bba05d701448076c1cf2124100dd806fc0b82038502e882ebc05560d9705fd81712059b0dd302eb81764051201b302e680f74054e106302e983e7406760e6704c48491c0dca05bb02c88172c0b7e07010280815b40d8603ab048782ad41156039d02e281754059a08e906a481774046e0d6b002d835ba088b0053091a8175c05c205d90144800840b9a03dd01538418c0ba601f107ce80cec1cce0989092381e540b96070102e7803ac0d86073b01d580dcc1352041d03f882d1c163a05d102e0804d40382029105a78176c03d6110f03e783acc00b609a506c280ff6017a05dc81d5c175c0e7602a703618418c0ba600eb02ec806cc0b9a03dd07ce80cec1cce06e504c480e9c000e094d01d4c07541bc2100c81d3c1764067605cd01ee816ec0b2205cb02df83e74121e0ab50455817140baa076d06a48090c201902e1891a8014c1312002102e680f74248e05d700f880cec0f2a05bf02e5816f40b9205bb079582c640d520b3707ce81c041fde0423058e817040382035901708176c1bce07cf06ef812cc08ae05cf0287814a4036602890191812240e760ab104558076c0a3a021b02e280b34115d02e1891a8014c131201f1019d81e541f3a002102e68108c163a05c101ac8175c07ba0fef00e080a9c20c605d307338491c0dca0701014281ce405c2029100f3803641ba601db01c38017400ce00ef01b3c01fc0dda095481acc02dc1bed02e1814281c6417960df506fb40a460bae073902e7803ac0d86019b009a837fc142d01f1891a8008400a605cd01ee80a9c1312106302e9816441f3a01f1021083e540eda076f00fb80bcc05d602ed01488176424da02890261809f40506122702ee40a4607ba1063019f812ec232a050b0825407de20c605d301538173407ba0f9d0807803bc1312103102ea80f0c084207b902e1800b4015201f702ec807d4234e0187011a805d402ce029102e782044053a0a3104f08111c0bb605dd026182faa053b03dd08318142c0b0211b88148c4a64033604b502ed407de131205cd01ee83e741f2a076f01e18403c20c605d302dd816440b9605bf084e80b840f32083502e7407c6246a005301538418c0ba601f7014881764246a005308318174c054e01f7014880bb4136202eb01798175c004205cd01ee826240b960f9d019f8108c168e01f106e9847dc1ac2038703b680d9c05be0007092f80a1416de120b02ed40a4605e60cc30936407c60b9a03dd07ce826241fde05d702e7804d40e760423019f8170c0e2a00a902df8172c0b7a05c902dd83cac163206a9015381b9420c605d3038080a4403e2029c8148c0a9c0b9e06c302e9803ac0b86002d038a802a40dca05cd04c48172c0522028505b7812040bb6045905d18021c0eda0957000380b7a03ef0053091a8175c054e106302e98170c005a00a90372800840b9a098902dd816440b9605bf07ce81c0403ee0dd30170817640366028900fa83a7c2022018702ea82b2c06330307075440b8607ba1063019f8108c248a0b4706b082b2c0eda0ecd017280b740efa07870283846da03ef05d701538418c0ba605c3001681b940b9a098902e583e740e0205cf039d807dc0bb201b30144807d4234e0e9f00f18061c03aa05d501e38276a03ef05d7039d80a9c20c605d302e1800b40e2a00a902df8172c0b7a05c902dd83cac163206a902e680f740dca098907ce81c04067e0fef0211804d403ee01f100ea80a74056701e308d3407c6026a073b0361803ac005a06e50033806c4129a095700eb82b5c03e20a8a814ec175c0b86002d0860807540bb601e302598271c15ad01f782e680f74131205910142809fc0bb6120902ee4014e0042123507ce8418c05de0dd70029807dc0cce0c9f010ac0f74031b03c500c6407de00a6033b091a80bbc0f6e0f9d06fe8375c0042106300fb80f74078a0c590662806342092014680c6c3e7410a20c5904e2828240ed2041d01c6813ec06e5) (ReplayFast.packedGroup 2 0x7390580803bc01a201e7006c8076c00ba006701b340aae246a005304c4807c40676079507ce800840b9a0423058e8170406b203dd07f78001c05e605d702df8172c0b7a05c902dd83cac163206a9059b80a9c20c605d302e781cec052205db06ef802c419860bb5080140a460bae028501484001e00a6123502eb807c40676002102e680f74054e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x123502eb807c40676079500108173407ba02a703728262420c605d302dd816440b9605bf07ce81c041fde0423058e817040382035901558374c1bce0c3101c381c64050a) (ReplayFast.packedGroup 0 0x59b040702018376a055705d7039d80ea40b9900ef800380bcc00a6))))
def a3 : List (Nat × Nat) := [(3,0xf007083001520a004c8210082029), (41,0x7083001520990488210082029), (119,0xf907803841800a904c8210082029), (198,0x3841b00d4066032416a0a905002641220870420120052010), (223,0xb803f81e00e906e03241800b0053026412008804381e40d80680260104060010), (248,0x7083001680a904c8210082029), (251,0x7883841680a905002641200840240104052010), (266,0x1c20d4066032416a0a905002641220870420120052010), (328,0x1e00cc04801f40aa04f02080bc020005), (334,0x1e20e106482d01520a004c821c10807102a812006a029), (341,0x5c01e00e106c0310152090044021c1000680268120060010), (345,0xb882d00f205502080d4052014), (358,0x1fa0fa07303841a20c205a828814207c), (396,0x1d20d706482a4140099044021c052018), (450,0x3b818e0be048021c05c010), (469,0xf807803841880b50548280132090042020009a04801c00c0052010), (510,0x1fc09002080fc05e010), (547,0xf806e835010007d03c81d00d005802a8110070014), (580,0x7f838419e0cd06302380de04e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb06eb81e5c0e02106300108199c0cc60665030d832e40cde073b0371802a40e2a0e89077c812cc03aa01e300f380234010e00d3022c8121c012a0671005e802e40c0a062f0150811a4132e10dd058682c3a021707c50460402560cde04b302438272408de10db031780a84012a0de28010c087c0836006d019f80f7c000e123507ce80bbc0f6e0abd01e680f140e9e075303a881d5417b6077106eb81e5c0e9a07010831835f41df209b9015e800840bea05ab033a818840d020691084a83e940dc600a9038a812cc18a601e300f3807a4019a0087006982a9c127e0aad0046841ec0e0e0fb7007a800fc0e86048703198042c05ba032b0393830cc04030205010040086043e006d019f8001c246a0f9d017781edc157a03cd01e281d3c0ea6075103aa82f6c1bae074d0380807140042103306b383ff40d0e00df00018405a038b07010057802a41f76061d061083e9403d20eca8010c001c0ee2123507ce81e5c0eaa041b017781edc157a03c506eb8418c1afa09b9015e83be4043e0415003680c04067e03cd015a81d3c0ea6075105ed81c04004201c501ac8078c03ce01e900f580e740e76037a81cec1d44185a05a3033980e0618a6037e81bdc12cc07be075503a781d440ea60701006f830a40702061f038a8034c017a060901508265c06f5038183aa81d440ea60701054e80dfc18a60aaf037181c54010e00d3022c802f401720d13059783c5c0542060c81bfc1d340e9e0aa7059c824fa06f704b303a681d3c0ea20701037181c54011a0087006981164018200b904568407c1056036783e281e6c1469035987d280a4614da01f180dd819ca038b04b301e680f140e9a070100e2819fc1ece018b05c48037c000608688010c12cc08360415019f80f7c05de07b7091a83e74000e0771015a81d3c0ea6075103aa82f6c0f2e074d04e4800840a260587026880b7421d60789086d80abc1056044f05828124c19190021820d8001c0eaa0753020a8272409660771091a83e740f2e02ef03db82af4078a0dd70831835f4137202bd077c801b40602033f01ef80ad40e9e075105ed81d34038a050701ff81334183e002100f880aba043f006d019f80f7c000e123507ce80bbc0f6e0abd01e680f141bae075503a781d440ea6106301488143c0512021f014182dfc0cd605af0648819e40d1a0e8908d38314c01be0117055380412052304bf020d8105400da033f01ef8001c246a0f9d017781edc157a03cd01e281dc4056a074f03a981d440eaa0bdb06eb81e5c0e9a0701083180a440cce05ab033a818840d1a0d7d039d81b8c01520285013f80a3c1df2069103498425421d609c900298314c07f601d90553824fc004201e10034807c406a7004b030540a46097e041b020a801b40602033f01ef8001c246a0f9d017781edc157a03cd01e281dc4056a074f03a981d440eaa0bdb06eb81e5c0e9a0701083180a440cc6066b030d832e40e760285013f80a3c0dc600a9038a83be40cde067108758272400a603fb00ec8008403c601e500f88460c0c0a09d1022c8307c0f1e0487028682a8408de06690317800c6006211228148c12fc07be03cd01e281dc405de075503a681d3c0ea207530380835f41df209b9015e80a440b5e0c9103418189418a606e3005481c54154e093f007a8431c16220a4d08c18044c0302069f022c8446400d20487031a81ad408de0b2f023b81a840d2a01a3042740a46097e03df01e680f1405de07010142809fc051e02910057802a41f760c21030e818a40c560ecb039d8014c1d8102918147809fc050a04bf01ef80f34078a02ef03a681c04038a0d6707ee81a1c0c520003007a81b8c0e2a0b1108638044c2306111900fe83f52038b03df01e680f1405de06ad03a781d440e0201c50148807640dea06f9039d83d8c0c3a0673033f8000c01ea10c708c182c4408b2011302438446408de06308148c0f34078a074d00f480a440d120f67000182ce2052301e900f080f7c079a03c503b880bbc0eaa06ad03a781d440ea610eb04e480f9407f6002100f8811041016080503d881f140926078302438307c08da046f0006806441d96010503718037c1ec611190318407c60eaa074f03a881d4c062a02a1074240716079a03c503aa81d340e9e075103a981c0400a6062b034483d9c0dc6071500e180704000600f508638184c1622008701508044c08b20997088c822b40c7603e50415806fe06a6081e8029c1d540e9e075103a9843ac139203fb00108070c087a01c50304400860eaa074f03a881d4c094e04a903c7811f421b50007891a83e740042005304c48173407ba01f1000381ee408420f950077c1dbc1611000780f880cec0f2a123500108014c0b9a03dd04c48418c0ba605bb02c88172c0b7e0f9d03808175c000e02f30175803bc0bb200b10661806cc05220dd308fb806fc168e0b1d06b082b2c0ba205c101c081dbc0baa01c105848061c23f207a502ed8472c059b0a8d0156c1be4140d01bf8029848d40bae00ef02ec806cc000e0cc3005880bcc004205cd04c48418c0ba60f9d038080c04037e01f30581831b4148e11f9011c8061c025e022902ea817440596088701f783094055a09e502e08334c08f205dc80dfc48d40042005302e68105c060a030107ce80f7420c6070100f88001c01de05d900588175c0366029106e9847dc198602ed017580bcc131205d302dd816440b9605bf02ed8352c0f9e081301f3847bc132e05dd0460812641ada0c5702e2828440a0201930503808840df2024300df40a460bb20cc3017680bac05e605d7019d81e540b9a03dd0153826240ba605bb02c88172c0b7e0f9d02e781cec059a0b47058e817440b820135063380a44169e05dd02ed807ac0956083703e783acc160e0ddb0170c0e041e8902cd82e980a9c0b9e00eb02ec8330c05e605d702e680f74131205cb07ce8105c083a037301558079c04860b4d05818173c0bb202ed0175817340ba605bb02c88172c0b7e0f9d02ed81f3c132e02cd04ed81754143e0d4908e582fd40b89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x675031081a04212a06e3005482bac18a60bcb0553824fc1c2e0fb7003482ab401ea0633001f830840d1603810349806ec191d03818310812b4219d037b8380823cc03d201e3038c81d44038a0a4d0102c1654012b0aaf01c08187a0043021f020d8105400da033f01ef8001c246a0f9d017781edc157a03cd01e281dc4056a074f03a981d440eaa) (ReplayFast.packedGroup 1 0x38181c08199c0c3600a908c640e060e0208f300f6807a403ce01e300f081c6407be0771017781d540e9a074f03a8835f41df209b9015e80dec0b56))))
def a4 : List (Nat × Nat) := [(3,0x3841800a904c8210082029), (16,0x1f20f007483841800b4054826412207c03c01c4082029), (24,0x26c0b603b015c08203801b80bc052019), (41,0x10007f83f41f20e907303901c20d806883381700a004782140fc07c03c01c40de060), (74,0x148067032016809204281a00aa05002480d005200a), (119,0x74031c16a0b00548264110087), (133,0x3f41f40f4076038417607c), (223,0x3b81b40bb05b82c015e0a604f027012402e), (226,0x3e41e00ce06603201700b4050026411008003881a00aa0500248104072029), (248,0x19c0cc03f81c40de04c), (256,0x9983d00f807803a81c80c8054), (258,0xa403381900b404902140d00550280124068029), (271,0x7c83c01d20e106002d01520990488204082029), (328,0x2e00f0067033010007f03881a00a004c), (342,0x7c030010007903a01b40d005802080e0060020), (358,0x1f00f006002000f207403881b80d005802080e0060020), (368,0xe807383901b00d4064828813c09c044021c108048), (425,0x1a80ae02a00a404e007), (428,0x5c01e00ce06602000fe0710340140092030), (435,0x3f41f40be05d82dc15e033), (445,0xf907803381980c805c02d0140099044021410007d03881a00aa0500248104052014), (447,0x15502900c804281a00aa050027812405200a), (448,0x13407c83c01c80e106c035019c0cc06403001700b40520280132091047822010a08003e81e00e20680280104078029), (462,0x52019c0cc06402140d00550280130092029)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218003848d41f3a02ef03db82af4079a03c506eb81c0420c6002100728199c0cc6066b030d819b40e760fbf0371802a40e2a01f500d980754121601e307fb80f84234e11d903174039600420007091a83e7405de07b7055e80f34078a074f03a981d440eaa0bdb03b88375c20c601c500b780ce401ca067903468189401be06e3094a40396036e00b103aa81ab40e9e075103a981c04051202050329817d40b5606750310818cc167e071500f382ea4020602bd001e81b5c16360c3700728312c0006101c8081c0a240e2a00b1038082cfc03ce00d300f58078c0dc6073b00db802341f6e009700018003415a20c3d00ca8040c24cd02058144806dc0162075503a781d440ea6070100c780814057a0b1b00748087403ea0595030e8025403d20b3e810ec06dc0d5a074f03a88242c1682073b000183d8a02df01c500db802c4000e123507ce80bbc0f6e0abd01e680f140e9e075303a881d5417b6077106eb81e5c0e9a07010831805bc0b5e0c91034181a340c4a0c53037182a9c127e037f08638044c234e0069015e843a41dca0b1a80b7c0714036e00b10003848d41f3a02ef03db82af4079a077106eb81e5c0eaa06ad03a781d440ea60701083180a24043a0a65002a805bc0ca605f502d5819d40c42073b059f81b8c0e2a01e100f18401c00d2000305538312c18a61095036880adc186e08d3051281a4202df021d00e280a24036e00b100108001c246a0f9d017781edc157a03cd01e281d3c0ea6075103aa82f6c1bae0797035681c04031e0205015e80c3407b6016f059f83d8c0c3a0003085340c361d121023016d40876038a028900db8001c246a0f9d017781edc157a03cd01e281d3c0ea6075103aa82f6c0ee20dd703cb81c0420c60301010e816ac0cea0621034082cfc03ce01e905a680c3407c20d57007982094021e0aa700728314c1df210948186c16ac0e9e0751012680c34001a0aa7016d80c4618a602b7084a40c3603d201b7005882094043f021f034540936057a003d016d4087e0c420715037181c041f6e0633016783fb405b9021d80db81d540e9e075103a980814057a0b1b007481fb406e901c580108001c246a0f9d017781edc157a03cd01e281dc4056a074f03a981d440eaa0bdb06eb81e5c0e9a0701083182e0c0b66068f033d81a740c4e0685062981cec036a06e3005482a9c127e037f00f48044c1fa60fa500ec801a4223206a30641809fc038601c1002a818dc0d4a060f019c80d5c15fe02a1018b81e7c0f360ec303c1847c410560a93075282054007707eb067640086000e123507ce80bbc0f6e0abd01e680f141bae0701083180f7c067e003b03338198c0cd6073b0010806cc2456028904474008605de0007091a83e740f6e0abd01e28418c0076066701ef80cfc0c360e89038a802a40dc6066b06eb8198c0e76074f03a981d440eaa0bdb033281e5c00420a65002a80f340ee202b503a681c04038a028500cd807ec149a0a3d00f18095c0966051102678075c04aa02dd05cb806ec049a07890278845f2038b03c5030d81c540cd60663039d8199c07be03cd03b880bbc0eaa074f03a881d4c0cde04b30241812040ffa0815022c81154160a118304dd8078c1df201c500eb82d3c03760605033880c440542030d074282e1c0f6101c5833781d540966048303fe81d4c09020865022a81d340e9e0751013f80a3c0ce20da904e4810d421d60311067b400ee000e075303a781edc0eaa033f03a881e5c00420a65002a80f7c246a0f9d017782af4079a03c505ed8375c20c6003b00db8143c05b602b7015e80872007703df017782af4079a03c503b880ad40e9e075303a881d5417b6074d00e2816bc19220679034181a340c4a10c906298037c0dc600a9038a8460c154e093f070b8045c01ea096300868432c007602dc80e2c0f7c05de0abd01e680f140ee2074f03a881c04036a01c502d5819d40c42073b0371802a40e2a021f034880a141f4a100700f080b6c00d202b701fdc4784154d021f831081b8c0b5603df03aa81d3c0ea204b30240841ec08aa0d7d077c826e4212a02bd06298021c154e0bd880e2c06d407be02ef055e80f34078a074f03a981d440eaa0bdb03a680714043e01e100f1807a403d6039d006f81cec18520095074481c54149a03fa804ac1d44012903fb838081b8c0e2a006900438000c03fa0bc706b34087e05de074f03a981d440eaa0bdb055e80f14079a03df00e2806d40e020cc7010f40716036a0fbb05598071406660b6e810fc06d405de0abd01e680f140e9e075303a881d5417b606ad03808087c1f4a01d507b180e740dea000308554087e036a03df017781dc4056a0abd03aa81d340e9e075103a9812fc04fe028f05b7812040ffa021f01ff818a41ed2062b0432843ac1b5203eb01fd8100e0542084881ffc1c040dc6071500fe801a40753009108c14087e07be048103aa81d340e9e075103a98000c001a0f6706b380b6c05ba10eb06d481154056e078901fd80c441d090021819f80f7c000e123507ce80bbc0f6e0abd01e680f140e9e075303a881d5417b60dd703808418c00da021f00108143c05b602b7015e808740cce06630335848ac0e76088e810ec1d540ea20753010e80e9e0b5e0c91034181a340c4a0c5308d38045c06fd021d83a781d440e02020502d5819d40c420681084a82cfc0dc6071506298078c03d20eab0553808741559020583a880e0403c601e908d380812070300b1035681d3c0ea20701059f822a41ec6061d037a8000c030310c708d34008600da033f01ef8001c246a0f9d017781edc157a03cd01e281d3c0ea6075103aa82f6c0e9a07010831800840cd605af064881a0c0d1a0625062981b8c01520715074482a9c127e037f007a8431c0226018100438293400d2111900fe81a7c0d6a0635025982cbc090e06950237811dc030a0d39035040086043e041b003680cfc07be0007091a83e7405de07b7055e80f34078a0771015a81d3c0ea6075103aa82f6c1bae079703808418c0042071904798078c0701) (ReplayFast.packedGroup 2 0x84b03f080f3402de069d00e2c0f7c090a02db017280ccc032b04f3018e405be0eaa0d7d01b881fb40e0201b500b781a3c0d2203df01428380405b5016f80da81d3c0ea20d5300b782e0c0b6606a3062983f4c1c4a067a80b7c06d407be0481016d812fc001a0fa68072c0cec0eaa074d03a781d440ea604f5026482dac1a0a07890274846a4055d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe09004b80c7202df0021019d8001c0ee2123507ce80aec0eaa09ef017781edc157a03c506eb8418c1afa09a703a781d4c0ea20bdb015a81fb4161200e5043881f0c0f9e) (ReplayFast.packedGroup 0 0x97868280b6c1aee0789019480f7c0446))))
def a5 : List (Nat × Nat) := [(16,0xf007083001680a904c8244082029), (29,0x4001fe0fd07a83c81d20e606e02f010a07c), (74,0xa403381900b404281a00aa05002480d005200a), (75,0x17807903841ac0c205d02e016a0b3054829c1440a004e0264128092047822811008604282000f206802480fc070018), (114,0x70833816a0a9053828013208f044021406a029), (129,0xf807803301800b405001e40e2050026812408404101b80d405202200a0040014004), (183,0x1e00e106002a413209103c0124082029), (192,0x6402d00f206802a814009204101c00d40600290120050010007), (202,0x1e40ba05b02cc1520a204c8248052019), (226,0x1f20f407903a01c20ba05c02cc1520a7051028013209404902200f0029), (258,0xf807803381980c805a02a413208c04281e40e20550280124082029), (271,0xb883601a80c005c02d01520a6050026411008003401580a804101c00a4028008), (294,0x6c02e01400990440214042015), (392,0x15541a809904a824810a054), (448,0x5c01e00cc06402d010a07903881a00aa0500248104052014), (467,0xf006a03381900c205a028812408503c81c00d00500248104052014), (468,0x12906c02e01680a004c82200e805501e00e006a024), (509,0x1a809c049022810a05402480a4014009), (511,0x3d41b00b805a0280132088034015408203801a80a404c008), (513,0x8003fc1d60de05f02bc138092048823c11407e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74d03a7848d40042058f03a88023405da075303aa817240b7a02eb071d830e4127e0aa701798175c036a106302e981c0407260aeb021ec035c023210c481c9c02a40dc60433000381d340e9e123500108163c0ea2008d017681d4c0eaa05c902de80bac1c760c39049f82a9c0bb2033f01ef8175c036a106302e981c04097e0285013f80a3c0bb605dd040980f9c181a083706cf82bb421ba05d103e28219406fe0cc901c98044c163e0069021ac012c0b810433891a800840b1e000703a781d44011a02ed03a981d540b9205bd0175838ec18720aa7017981764067e05d700da8418c0ba60f9d03808173c01be0141021980aec086a09f502ed81c64050a019b0479832f406ea01e9022e82984015e00a50425834140b8a0b4b019481754161204230442410d60866123500108173c011a02eb017981764067e03df02eb806d4000e074d03a883e740e0200a9038a813d406ea0d05025f80a1404fe04e902ed817741b92101a8219c48d4004205d702e78050420c605d3006f8001c0e9a074f02c781d44011a02ed03a981d540b9205bd0175838ec1872093f055380bcc0bb2033f01ef806d40f2e0f9d03808170c0dc600a9038a80dd404fe05dd06068087408460b6f05e7811b40b8a05d5088c8101e030a0395807c82382043b05d901428176c097e03df013f817740ea6075103a781d54106e10db022a8170c015206e302e7805040ba600df03a68163c0b9205bd071d830e4127e0aa700da81c04218e10d306be8087206eb12390066408760b86071502e781cec0bb203df03aa81d3c0ea20753025f80a1404fe05db02ee8265c21b60459004380af4137207ab03628495a011b0021091a81764067e03df02eb806d420c605d3000381e5c0eaa074d03a781d440ea60f9d03808023405760a0108ad80b940a0e00af00c8813d413ea05db038c80a140e7200e502e781dd41a620b1b0538838040272015102e880b1410f2041100cf8087406bb0195022e8294c249202590195c00f401990195827a80aec067e075103a98121410e2084b064080cac0f860194810ec13d4067e03df020a811fc043a08708162c0fbc0f1a0b3d057a826f2043b0751015d81d3c0eaa075303ba82c6c1a62050703a681f0c15320b3d016281e241fbe0d5a8072c0a1401be01410700402360042123502ec80cfc07be05d700da8418c0ba6000703aa81d3c0ea2075307ce81c040b8606e3005481c541d12008d018e808740abe042305b880394218205da818ec175c036a014b009c8174416660bc502ee83f74246d021d8003802340eea12350831800840ba60f9d02ec80cfc07be05c3074481c54015206e302eb806d40f2e075503a781d440ea60701018e80394218205db02598204c07ce021d024181204102a0459022a8021c03c600db05368034c06ba05d10599821cc0a0e0a7281aec12cc037601c100e1817740b8209c30245844bc06ba037183e881f14239900e581ef809fc16de00e5023581772063b0007004681dd4246a106300108174c1f3a05d9019f80f7c0b860e89038a802a40dc605d700da81d540e9e075103a981c04082a041b0072843040bb604b3040980f9c043a030d023e8116410ca008700f18036c14da00d3018e81744076a0a4e818ec06ec038205dd02e08272413d9030d81f38204c0966041b020a81dd4067e03df03aa81d3c0ea20753024382a94115a07d1040d8265c14f6080701d080e8c0ec60a7301da80b940a0e078d076a4087607ce04b3037180cfc07be01b503aa81d3c0ea207530280815b41f4a02db016e821e403c602b703c68460c0ae210dc8072c12fc050a027f01478176c219a05dc8046c48d420c6002102e983e740bb2033f01ef8170c1d120715005481b8c0bae01b503808173c0282008d0211803941f4a10c100f18176c230604b302b28120201cb008d091a83e74004205d901ef80cfc09fa02dd02768108c0abe05d702e78050420c605d3006f8170c1d1200a9000381d340ea204bf013f82dbc090205dd02b282f3c176e0dcf0236817440aba05d500c283d7a011b123500108175c0b9e014108318174c1f3a05d9019f80f7c0b860e89038a802a40dc601b503808023401ca0fa508608078c0bb6118300e2c12cc02df01fd0240403960bae05cf00a08174c01be05c3038a81764097e0285013f80a3c16de048102ed8177408b20fd1023680fb40baa018504e540236246a002102eb8173c0e76014108318174c01be0f9d02ec80cfc07be05c3074481c54015206e300da8163c0b9205bd000381e5c0eaa074d03a781d440ea60701020a8106c1afa0ef9007283e9403c201e300f3807a403d6008d05758034c184e070705218251c18720aa70862824fa01cb05d702e781cec028205d3006f8176407be05c3074481c54097e0285013f80a3c0bb605dd07e88272407da00e500b78076403c601eb08c18232c03fa048702328270c161a043301ca82b541181016f82ee80fcc0bb609c902e7805040ba600df02e1817640b7a05c9079582c640d52043b02548129c08fa046d04e18436c0baa072501ad806140b820e9504e5403960bb605d702e7805041fa203ed02e98037c0b8605d902e883b5407e203f902ea8436c030a0097822c83d7a0043000703aa81d3c0ea20753091a83e740e02106303db80bbc1bae077105ed82af4056a03c501e680084067602bb04f78025c0cce06630335832e40fc207ed04d382c2401ca0871042581bf40f9e07c3033780a140336016f00d9807cc1979016f80e2819b2012f0007091a83e74004209ef015d80cec05de07b7055e80f34078a0771015a81d3c0ea6075103aa82f6c1bae106306be81fb4134e0b090072821c40f9e016f00db8025c0b5e0c91034181a3415c20c53012d80dfa012f016f00db802c40042033b000381dc4246a0f9d015d81d5413de02ef03db82af4078a0dd70831835f4134e074f03a981d4417b602b503f682c2401ca087103e681f0c0f9e06fd042580dc40fc203cd03a681c0405120ffd00f3807a4048600d3081282dac012d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c1057f8105408360445052683b44057a0b4b058d8175414e20185021180422088b05db02598204c07ce0e1504cb811060f8a0aec81c9c0a1404fe05db09068177206cb123500108170c0e2a00a903718001c0866077502eb806d420c605d303aa81d3c0ea20753038080e4c0ab603bd01b282d9416ee04e302ed80a1421810393805481b8c000e) (ReplayFast.packedGroup 1 0x6bc418c0ba6079707ce81c040b8606e3005481c5406ca014b009c80544028205d101c98402c15d605c5006b8036c02320069002a81adc0096))))
def a6 : List (Nat × Nat) := [(16,0x7803841800a904c8244082029), (70,0x1e00e106002a414009903c0124082029), (75,0x7e83e41ea0d406602d00b805802a814009e04d02200e006a014), (107,0x1f20f007083341840c005c02d01520a20508278138099049024011808a04302140f007103401240820290100040010007), (114,0x78032018009903e81c40d00550268124082019), (183,0x10007c83a01b00b803c01d40aa035), (202,0x7c83d01d00d805a82a413209704281e0052019), (226,0x1fa0f907403841b00b803c01d40aa035), (270,0xe607083501980c805c02d014809e04e026412008804282040f00710248104052010), (354,0x3841be0cf05c02d414809c04b82501240900450218068010), (390,0x3f41f20f407803a41c20cd06402a4140099048022010a07c03c0140098029), (398,0x7c83c01c20d806683001680a004801540a204902080a4028010), (405,0x2800c004c820008203c01c00c0032015), (430,0xfc07c83a01b00d406002d415209904b821410007d03c01b00b805802a811008203c01c00c0052019), (440,0x4001fe0fd07d03b81c20be05e824811407e), (442,0x780300100071034013409204101e00e0060020), (458,0x12903401600ae0500248110010007), (515,0x129034015c0aa0500248110010007), (537,0x1e00e1066030015209903c0124082029), (538,0x15c090014809c020007), (542,0xa083200d005502801240700300148090010007), (544,0x2000fd07d03e41cc0dc06102ec14407c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d70003802340b9a03dd07ce8176408460b6702e781cec067e05c3038a802a40dc6106302e983a2401ae00390147c46840bb500398831848d41f3a000700108175c011a05c30371802a40bb2033f02e68108c01ae05d301ee83a2416ce05cf039d81c540e9a07510380812cc09060481022c8460c03c600db00eb82bac0436076301b5829cc05ca0507001f800e41396050305698103c0ba2078d00dd822340bb9021b82e680e2c1e7607fb02e8827dc03760a4a807dc175c0b9a03dd05b38173c0e7605c3005481b8c0e0200fb017980bac05da01c500ea8079c15d501c583a681d3c0b1e075103a981d540b9205bd071d830e4127e05d902e181c54015206e302e680f740ba60701025f80a1404fe028f05b7812040bb605dd0237811b408d6045902e281754137a08650908827dc07160763016f8009414fe008700488446201f705d702e680f7416ce05cf039d817640b86071502e983a2401ae01d508608078c0bb601c500434035e0ba605c302e680f741d1205d9038a81d540e9a074f03a881d4c097e0285013f80a3c16de048102ed8177408da046b022c82edc0baa10eb08c1827dc07da017501c580dac14e600c180c48059a011b123500108175c20c605d3000381e5c0e9e07510380806d4011a00b100c780a2401ae05cf03ba803ec0272015102e88086c067602bb069880ebc018202f3017582e3c148e0deb02ed8177410260e1506b682bd40b8900c181d7848d4004200d702e78001c0ea2077503a781d540ea6021b015d82c6c06da0a71069880cec0bae00fb009c8174402a2008d01448418c0ba6018f0058806d41e5605c902de81c0407ea00c102ed832ec0e32073900f9823fc0f5a0a99011c808fc04c20de9036982f2c049e0d59043e80674126e070b039982512018303f501d7848d4004200d702e78001c0ea2077503a781d540ea6021b015d82c6c06da0a71069883e741416033b02eb803ec027205d100a88052c011a028908318174c031e00b100da8163c0b9205bd03cb81d340e0207cf040980f9c19320bb106bc821c41bd203a3048e817740472023b022980e440baa07e9006081c4c0e2e0a4304a3830e4154e0cab049f4030606760d3306dd8034c0b8205c5006081ecc05ea04390532847fc103d03f581d78001c043602bb019d848d4004205d7007d8052c01ae05cf03ba802340512106302e98063c016201b502c781e5c0eaa074f03a881d4c1f3a0701038a813d403ea0b8f05b5808840baa023901308034c0dba03f502ed846b40e72019900ce821f40867070b061740fd61a62033b009c817440296028907ce8204c17620de902ee834cc1b7605c102e281ecc19de084d070540ebe246a0021006b8173c000e075103ba81d3c0eaa0753010d80aec1636036d0538834c4067605d7007d804e40ba2015100a580234051200b100da816f40b920f2b058c81aa420c605d3038080f7c0a1e052906f3829cc13ea071900f980bcc05d6046500664086e246a002102eb803ec02960007006b8173c0eea008d01448418c0ba6018f0058806d40b1e05c902de81d540d5a074f03a881d4c0e0205c3037181c5403ea021b05c783a7c04421011017980af400560231011c808ec16ca0b1b0069829c40dba0047061e8000c22c5031d835b804220437008d091a8418c004205d302e1807d40dc600fb00038035c0b9e077502eb80a24031e00b100da8163c0b9205bd03aa81d340e9e075103a983e740e0203df019f8159c22e2021b017980bac05da0b4d071d8036c02320c3908d382a9c127e04e7003482c6c0d6e0a7100844086e07be05c3074480c7201f70007091a8008401ae05cf03ba8175c011a028908318174c031e00b100da8163c0b9205bd03aa81d3c0ea2075307ce81c040436033b015d8282c1a620b1b0538810cc17e605db03e7832641af20cb107c882d0404860237011d80bcc1a0a09bf002d82a9c14da010f02ea830e401e600fb071d8174407ea02c303c480b1c076a05c501d7835bc087605dc8219c001c043602bb019d848d4004200d702e78175c011a02890058806d41f3a070101ef8143c1bce02db0179831b204370007091a8008401ae05cf03ba8175c011a028908318174c031e00b100da81d4c0eaa05bd02e481d441e560b1903548163c0d5a074f03808170c0dc6071500fa810cc15d600d301798086c17e60e9b01108176c057a002b011a808ec16ca0b1b04698022c14e2070705958290c14fa044584a3830e20867071501448079c047200db0454829b4045a008b039a81cdc0e52036583a2829aa0437008d02c18143c067e03df091a8418c004205d302e1807d40e2a06e3006b8173c0bae028900c7802c4036a000703a781d441f3a070108c183a2405b602dd00f18036c21821269015b8410c14da00d302ed8086c0bba05890298812cc1b3a0cca806bc48d4004205d7004680a2420c605d300c7802c4036a00070380805040e760b3f00f48090c04be00d7015d80d94255607cf06bc40d9601be018f03a68159c0a520b2b04fa846c201af008d0380848d4004205d7059f8079c03c6073b00a080a2420c605d300c7802c4036a0f9d02e181b8c0e2a01f505758242c05e603df019f8460a011b123500108175c036a000703a981d540b7a05c903a883cac163206a908318174c0b1e079703a783e740e0205d901ef80cfc011a02f3017580bb41c760c390553810cc0eea00d7015d8282c1bce0b1b038c80a1414e2036d01b28052c0272015100a081744153209830222827d41472032502288113408ca00cd05d4802bc0b8a0af506808332419ca0b088232c175c1bce073900f3809641b46087d02ee82eb422f5044d8182829ec101a0de90880411160bae0de7039c80a140e3207010371814ac15d601e7012c825c41b46087d01c9c45ec0bb9036582eb80a140e3208f307008079c03d20ba9044281714169605d4806bc001c0866077503a681d3c246a002102c781d44011a02ed03a981d540b9205bd0175838ec1872093f055380bcc0bb2033f02eb806d401ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb19035481e5c0e9a04b30241812040436045903b18021c01160025016f80bd40ba203b704c8826f408de033302ee82bfc1a5605c0817ac176403760a8b02ee8020c179e05c48019c1764067e05c3038a812fc050a027f05b7812040bb605dd040a8116408aa0c0d05e7811c408da093d02e2817541192003300418026c0142008a801cc48d40042) (ReplayFast.packedGroup 0 0x2f582e781cec067e05c3038a81d4c0eaa05bd02e481d441e56))))
def a7 : List (Nat × Nat) := [(25,0x1c0c1d00e106c02d015209904802040f007103301900820380130090020007), (28,0x3c01c20c005a02a414009903c0140082029), (70,0x7803841800a904c8124082029), (96,0x15406a01d00b805702a8110032014), (107,0x1d00e106a02e01680a004c824011008504081e00e204802080e0048010), (125,0x1e00e807083501800b805a026412008804281e00d00500240104052010), (226,0xe807083501800b805a0278138099048022010a08103c01c40d004802080a4040010), (269,0x7c83dc1d00d8062024011008603881bc090010), (327,0xfc05a024010006c02a813407803801a8090028010), (378,0x4d01fa0f907803a01c20d806603241800b40548278132090044021410007803881bc0c805502801200820380180090040010), (398,0x14806401a00b0049022009c010007), (434,0xe0607703501980c8033), (457,0x7030b803f81e009004001f40f607103200c0052010), (537,0x2800f606002d00fc04201e00e006002000a), (546,0x16a8aaa09c0490240038010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75303e78345c025e0871022f8033403ce023900ed8088404520a1f00c9817541a0a11c705ef8410c0b8a041702ee8085c01f500cd801980cec0f9e00070097821c408be0453001f80aec246a106300108174c1a2e008d02e683e74141605cf02eb81c04016201b30032802bc05e602eb0176802ec026a05d101e381d340e9e058f03a881d4c0eaa05c902de838ec1872093f014480f740f2e00cd03788033c0712099101bc81754132e07e9050f807e404620af3053f801a400aa004b057f81702019f0701091a800840bae003f0144802bc05e600b1006681bc4019e0033019d81f3c000e012f04388117c08a602bb08318174c1a2e008d02e683e74141605cf00d98019405d602ed005d804d40ba203c703a681d3c0b1e075103a981d540b9205bd071d830e4127e073b01ee81e5c06020305020b8316c132e0b0500c48341403f211c704c781714131a00b703ce8170203f302ed016280bac0ba605d504de8222415ea0cc9041581b5418b9018982eb806cc0b1e0193053f813dc04420a8d01188142400d2004b042a81702025f0033001f8001c057612350831800840ba607cf068b802340b9a0f9d05058173c0bae07010058806cc00ca00af017980bac05da00bb009a817440512073b019d80f740eaa074f03a881d4c09ea0b8f05ca83414030e01e7011c8404c0baa01db011480da417be052708218105c0bba00fb84cb812ac1d1500bb82eb80a240b9a0f9d05058173c0e7602bb019d80f740e9e0751007d831b403ce024302ed8033c0f9e0d17011082254143e019302ea83414238e104302e281774042e00bb025580346106e0a9e8057c0194246a002102eb800fc051201b30058802340b9a0f9d0003800cc141605cf039d80aec067603dd08318174c0f2e074d03a781d440e0202db01728141c09ea0193095581f3c1a2e0ec305468242c025e03c702e880b1411490065801f802c4246a00210046817341f3a000700198282c0b9e03dd08318174c0e02050f02948280413ea02f304ee400fe246a002102eb802340b9a0f9d0003800cc141605cf039d80cec07ba075303aa816f40b920751079582c640d520b3708318174c0f2e070102ec8377c084605db038c80a140336003f01e3804d4070e05d101b5826440baa00650179802bc175200d102e282f3c0bba00bd006bc445c0b8100af82ed817640bae01e7012c821f4049e118900fc80e4a00cb0719015d80cec0e020a010172802bc0312035c801fc035c246a106300108174c011a05cd07ce8001c00660a0b02e781d4c0eaa05bd02e481d441e560b19035482cdc067603dd06ef8176c033605d7014281c640bb20423039d80aec0e02003f017980744019a0ba90057801940b8a0d05065e8117414a101d180f38096403aa01d7043e8093c035a01b100b1c1cbc1749003f891a8418c004205d30046817341f3a000700198282c0b9e075303aa816f40b920751079582c640d520b37019d80f741bbe05db00cd8175c050a071902ec8108c0e7602bb03a681c04140202e500578065408ba0a53012f8096403ae00cd0126800fc2492036b079d8086c0ba2048300dd812b40bb900d7891a8418c004205d30046817341f3a000700198282c0b9e075303aa816f40b920751079582c640d520b37019d80f741bbe05db00cd8175c050a05d9039d813d422ea02f30500400ce246a002100468173407ba05d708318174c000e0f9d03808170c0dc600a9038a800cc0366028900fa8035c02c6033901838171416ce0d5507fb8173c0bba00fb05c4804d4078e05d104c880fcc0baa018705c784aac05e608a480b1c1c04246a002102e181b8c20c605d30019807d40bae028900d9802a401ae1011038a802340b9a03dd000381d4c0eaa05bd02e481d441e560b19035481d3c1f3a0039007d80f1c03a202f305c782e54030e0239006d81754045211a7004580af402c6074505b280b7c238e05cf0821817140e760135080981774042e021100ed8174406d203f1021d80ddc22f203b301ec829ac0fb60725039880e6203a305c300fa8175c0512071502e681d4c0eaa05bd02e481d441e560b19035483e7414e61183016e83c2c1146023500c3808a40baa03770167817440b8a012f07e58084403070bb300ed403ee0b9a05d700ea83f4c0dfe073b02ed8173c07ce0dd3085b4035e246a002102e18418c0ba6003300fa8175c051201b30054802340b9a03dd000381d340e9e075107ce81c04067e050f02c18108c16ce05cf039d800e403aa01db02bb804d40b12038901c382b340ba2037703b180bcc05d602ed02ea80b7c172a018704de808e404b2022d08218177411ee0ac302bd846b40bb50039838a802a40dc6070100f18079c22dd0033891a800840b8607150054802340b9a03dd02eb8418c0ba6000707ce81764067e042305b38173c0e760033079980f1c026a038902e880df406ee0039006b80bcc075e000703a681d3c246a002102c781d44011a05c3005481c540bae05cd01ee83e740bb2042305b38173c0e760033079980f1c026a05d101c480df406ee1063019f800e401ae02ed03a981d540b9205bd0175838ec1872093f038080bcc15d600db01368079c0baa038701b480dac0ec60379037183cac163206a902e981e5c0966048302408116410ca00870045845e40e4a0025016f800d4137a088d0199811dc0bba0aff08bb8170414d600bd00de81d2404d500d782ea817340bb2042307ce80f74070e036b03b182d9c0b9e033f02e181b8c20c605d3074482b3405ca0037014780624067e106302598229409060481094c814140a1a045900b38060c02f9003982e1802a40dc600d700e880bcc05d602ed00e2400ce246a002102eb8001c011a05cd01ee83e740bb2042305b38173c0e76033f02e1802a40dc6075303aa816f40b920751079582c640d52106302e98163c0e9a074f0380803ec00ba01ad00d8800e405e602eb0176838ec1872093f001982bac03ce00db00eb80bd4075f05db00cd845d205eb05d702e680f741f3a05d9021182d9c05e9) (ReplayFast.packedGroup 2 0xce150e05dd027780ccc14d209b706d4826741742051707f040086000e123507ce81c0420c6002102e9802340b9a003305058173c007e00b1005780bcc13ba0021091a802340b9a0f9d0003800cc141605cf02eb81c0420c605d3001f802c403660065005780bcc05d602ed005d804d40ba20289039d80aec067603dd03aa81d3c0ea2))
def a8 : List (Nat × Nat) := [(16,0x3c01c20c00548264082029), (25,0x7c83dc1e40f107583a01c80e106c03081700b0054829c1440a004c824812008a04301f80f00710148098030010), (28,0x2e20e106c03001700b404c822010007402a810406a029), (104,0x8003fc1fa0f6070835c17c09e04e024811407e), (107,0xe805c02dc1520a4048022005c010), (177,0x38181f40f607503781980c8055), (193,0xe0617007802000e407103701a00cc030), (232,0xe0614107e03c010007d03881b00b805502800f0060029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1235083183e74000e0021082d8174c0b8601f5038a802a40f7207010032800cc067202fd019f80c1c0b8a00bb082781734036e018f05c5835540472104102ee402ee246a0f9d00038008420b60033019c81714060e033f00328203c096a001508318174c0b8601f5038a802a40dc607b903a681c0403660d5507fb81774018602e708058173407860b67045b82a8c017500c3891a83e74000e0021082d8005420c605d302e1807d40066033f038a80194067205c50380806cc1aaa05dd02c08142c101e04b502c7817240b7a07b903a681ab4007205cd01ee83e54116e0be105db81fe407e209f6801cc07d40e2a00a9037181c04031e0b8b083782e3c1d3e02390001800ac01a60c3d036e8011a006700650003802340042080f025a80054246a106307ce8416c0ba605c300fa81c54015206e302c7817240b7a075503a681d3c0ea207530380800e4209e05cd00db8063c00660e9f0110800ac04620235011c808ec011600d303838290c128e0c39049f82a9c0126006902e88012c152a05c08019c48d420c60f9d00038008420b605d3000a800e4209e05cd00c7806dc00ca008d02e18163c0b9205bd03dc81e5c0eaa074d03a781d440ea603df020f8143c006610a502ee82a9c18720e3b017580b741d1210430934400e600ca00210407812d4002a1235083183e74000e105b02e98170c03ea07b903808162c03660085017380bcc00720b8f00c78061c0b9a05d5021082d9c116e0a2d005dc173c039605d1005bc1cec10810085800a806cc0042058b02c08142c246a106307ce8001c20b605d302e1807d40e2a00a903718163c0b9205bd035681c0400fe03db01ee80f840baa05cd05c783a7c0442002b07a4808d40472024102778022c01a6051b036e81c1c008e0c2f0042830f402b60003007c805fc23be02070619401fe1f3a105b02e183c2c14e6018f08078173200cb0007004680084101e04b5000a848d41f3a105b02e181c54015206e308318174c0b9205bd03dc81d540ea20753038080a2404fa104f02ee817341b2a01b700c78174400ca0339019f80c1c0b8a0a3104108112c116a03cb02e7810b40b8200df0024802dc00f60921017984a9c00560e61003f402360fa20ec2803fc1734031e01b702e1807d40dc6058f03a782a9c20e20092803dc036402320125003f801ec021e06ef03768455200cb123507ce8001c0042105b03dc800540512027d02ee836540ba2106302e98413c0b9a018f00db812d4101e09b5014680a0c0b8601f5038a802a40dc6075303aa816f40b920751079582c640d52079703a681d3c0066008d0911801940b9e03db006f804cc0baa0a9d011d8045c024e022508d38083c040e02bd091882aa40832097506be829ac1372011b0057c1b14023d008d891a83e74000e075303a681d540f2e0021000a80a2420b6027d02ee800cc0f720d9502e88418c0ba6104f02e68063c036e05c300fa802a40dc6058f02e4816f40e9e0751038080bcc05d602ed071d830e4154e0093008980234182600688049c17340e9a074f02c7824fc01ea0aa701bf804240796013300748173c0eea0de48046c0c040b1e05c902de838ec1872093f02ee8170c0e2a00a9037181ee40e020113008c841c400d2082302e281ac400960b850158848bc0b81006582e6812d40b8605d307448460c1a2a011702e78037c02660f5f054e80fb425490033825a81ee4101e09b501ef8107c213a044b045a8015424350015891a83e74000e0021082d8170c0e2a00a903718418c0ba605d901ef80cfc207201fd000a800cc0bb60065047a8173c0e7e019b08ba828f405e6024c8032c0084246a0f9d00038416c0bb203df081c8418c0b8605d300fe80cfc083e04bb0241820540066046103f98176c002a075303aa81e5c213a07fd051d81c5401520739002180bcc22ea057900cd8173c0eea08ce8021c176c0e72058102e181b8c20c605d307ce83a24147a057900cd81024007f03bf02e7400ce002a000703a9800840eaa123507ce8416c0bb2033f020f80f7c0976048303cb842740ffa1039040a828ec00aa05c3038a802a40f72074d03808219400660b550225848640ba2042702ee8170405f600bd023b811d401a605d50136832a200670015091a83e74000e0021082d8170c20c605d302ec80f7c207201fd019f8107c0976048303cb842740ffa0055038a802a40dc6074d03a881c040a160033017980bac15d600dd006d8021c057a02df027780ccc203605c507d583c9a0067002102c08142c246a0f9d00038416c0bb203df081c81d54067e041f025d8120c0f2e109d03fe81d4c10ca0455000a82054147605c308318174c03fa0715005481b8c0f72074d03a781d440e02118305438345401b603330069817141c5e052f005c8300410b6079d02ee83f5c1a110015800381d4c00420755091a83e7420b605d9019f8107c07be04bb024181e5c213a07fd081c820541476005503dc81d34002a05db0142809e4243205dc800ac001c0ea6002103aa848d41f3a105b02ec80cfc083e03df025d8120c0f2e109d03fe840e4102a0a3b002a8170c0b1e05c902de81ee40e9a074f03a881c0410ca0033017980bac05da0e3b061c824fc007e0b550225848640ba204290213817740b8200c3082a80054139d003f801980bb405d602f3091a83e74000e0021082d8176407be1039022a80cfc083e04bb0241820540f2e109d03fe81ee40eaa075308318074c04fe01c502ee8426c043a09b707ec400ce0042123507ce8001c20b605d901ef840e40eaa033f020f812ec09060797084e81ff40ea60865040a828ec0b86106302e9807f400aa0715005481b8c0b1e05c902de81ee40e9a06ad03a781d440e02118300498036c00660b550225848640ba204290213817740b8202fb00618415400f60cfb0199800540dd202e5016e829f4148602b700218111200670021091a83e74000e105b02ec80f7c20720755019f8107c0976048303cb842740ffa0753043281154102a005503dc81d340e9e07510285809fc0065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x715005481b8c07be033f08588173c17d2073f00cd8095c22ea02f308c1400e6002a123507ce8001c0042105b00198176c050605c3005481b8c20c605d302c7817240b7a06ad03808142c0b02073902c5806cc00ca02f3004280ce4060e05c50804800e4120a05cd02e7802ee07ba0b668032c0a0c0e020b8f05ca845d401b6016108d3400ce002a) (ReplayFast.packedGroup 0 0x32c176c0506106302e98170c03ea))))
def a9 : List (Nat × Nat) := [(10,0x7083001680a904c81e0082029), (25,0x7e83841800b40548264082029), (28,0x7083001680a904c81c4082029), (31,0x1e20e10688240098010), (33,0x2000fc07883841b00b805a02a414009904802000e807101e00e0052010), (50,0x1f80f907883841800b4054826412008803c8104052010), (61,0xa083301900ae03701a00b0050027813409204401f00c005e026), (63,0x1f00f107083601700b4054828013208504001e40d00550208090030010), (70,0xfd0708274132085), (73,0xaa814807e83c41c20c804802140d005802a813c052010), (87,0xa6033011a06c0280134094044), (91,0xb802000e206e034013c09a030), (93,0x74038419a0c904c822010a048)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55507ce8375c09f20a57074381c0420c6002103a981d340eaa079703b882af4011a0bdb05b080ad40a7a04cb03c780abc061e0b9707498386c0f620aff01f28202c00da004705c1816cc0d1e069d0342819b40d4a0c53013f80d64012701e901bf4011e07be041504328437200430f9d000380bc41bae10630010800f619ae069d001e8011c042a066c8023c00f41f3a000701788375c0cf607b50743816cc09f2033d052b817f40cb60b810629825040d8606e505ed81a14026a10630347806d40a6e0aa701fb84412007b000703da80bc41f3a0e8702d9813e4067a0a5702fe8196c17020c5304a08418c0d1e0cd70313800b4007a00e10336400f61f3a000701788375c0cf607b50743816cc09f2033d052b817f40cb60b810629825040d8610630347803ac0dca0bdb0342804d419ae01b5029b82a9c07ee0f31078e40086000e07cb019e80bc40f6a04b701b18155409f20f9d052b80f7c1576002103ca8147c08ae0831024380c8c10ae03310019c146417f90021800381f2c067a02f103da812dc06c604f907ce82aec0f160b7d027080f7c0aaa0dd7052b83a1c0a8e0701083183ddc0efa0773048383ab40f0e0b61029e80eec0996076501578103c1a521287073d820f41d2601b50371802a40e2a075f0330846d41e46035901ea8078c090e001582a68021a000f07010831848d41f3a000700108416c0ba60015019d800cc0bb600930058800f40b9a03dd021080f0c201e0b6701b58173c17d20259058180bcc049a00c30566400f6019a00d9091a83e74000e0021082d800cc0bb6106302e98024c03e60283005881c64002a02bb019d8163c0b9205bd03aa81ab40e9e075103a981c04036e018f047f84aac148e0239011d8173c05e600d303ba80efc16ca0d31036e82c6c14e2036d0023832ec007a0d0504df8175401d205c50161838ec15320c3902e882a9c182100e983808355421fe103502ee400f605e605cf08318174c036e08ff011d8063c03e6058f02e4816f40a0e000d0812800f402120e0300808067c0ba20157048e8310c01bb00f902ea4011e05e6106302e9806dc11fe023b00c780cec0b1e05c902de83e7409ea052304df8175401b60047061e8000c195500db80f9800ac033a0e028066c0364012600b1091a83e74000e0021082d800cc0bb60015015d80cec20c605d302c781c040a160581039c806cc01b605cd01ee8108416ce00cd016d4036e03e60283038c8063c11fe0a47011c8098405e600d30127821f4151206dd03858131a01b300930058848d41f3a000700108416c006605db000a8418c0ba6070101ef8143c21620a010066c173c05e60dbe8049c00540676123507ce8001c0042105b03aa8176407be04bb020f840e4090604510049844b4242e05cc8049c48d4000e075303aa800840f720f9d082d800540676003302ed8176407be04bb020f800e4114e048303fe801540e32074d03a881c040a160d050500813bc066602f301758406c0b8a05dd00528021617520065805c803741e4d003982ec80a1404f20bff02ee400ce000e0015015d80cec246a106307ce8008420b605d303dc81e5c0eaa07530380812d4101e07cf0019802c400720085043880c9408a6045f004980334209e05cd00db835e40472006502e780efc1b1a082108b28112200cb00150049848d400420f9d00038416c00660701005881f3c067602bb03cb80214064a087102298117c019a104f02e6806dc20c605d3001c835e404c2023f011c8063c1a2e058f006f801940e32051102c28291c17f2073f00cd8034c1ab202f3036b809540dba04328032c48d420c60f9d00038008420b605d3038080054006600b103e780cec05760797004280c9410e20453022f8024c019a104f02e68037c036e003906bc808ec046e018f068b80234101e04b502c7817240b7a07b903aa81d340e9e075103a98474414f200cf05a08409400b60aa7068280194239e0c3902ee817141ade02c7071d4033e079601330224810940ba100cd87ce8416c006600390407812d40676106302e98163c0b9205bd03dc81d540e9a07530285816341a0a00bd02e7803340b9a03dd021083e5407860b09069d81ffc00aa0329017d403360e7601b303e780aec0f2e06ad08318426c031e0d79006f805041b320243011d808f403ba0b2b008781b141882011d008f8065c0ad20d80805ec1f3c101e04b503dc81e5c0eaa074f03a981dd41ad203bf0705822c41a76099a8049c0054067607cf00038021410e2045f0229848d400420f9d082d800cc101e04b5015d81ee40f2e075503a681d4c20c60289013e80a0c209e113b02ee8474413ce05cd02e783654136a0a7906cc848b40ba10085891a8001c1f3a0021082d800540066003903e780aec20c605d3068b802c4011a080f025a80cec0b9205bd03aa81d440ea60701038a813d40a4a052b068282954209e01b700c7801940bba027d06dd8410c1af205c50462808ec058600bd071d8170418720a9500498174200cb008d03e78203c096a02bb019d81ee40eaa074f03a881d4c22ce09b506058457405b500398294827d2006705d901ef8115c20710015891a8001c0ea20f9d00108416c1e56092308318174c0f72070102e1802a40e2a001500fa800cc0bb60283001c80194019a0085019c80bf4060e05c50067817741b7600b901f08063c032600d302e68297404b20b6705f482a5a019f05db0141812bc20820821012c837b2019b0283005481b8c0e0202f3017682e54047200db04be82954036e08fe8042c0194246a0f9d00038008420b6003302ed800540b8600a903718418c0ba607010042806dc00da05cd01ee80f0c201e0b67074482b3406d605cf0061c064c1915008587ce8416c0bb6028302e98170c03ea071502c7817240b7a0755035681d3c0ea207530808801fc07b603dd01f0817540b9a12ab05c783a7c044205cf015e800ac046a0239011d808fc0eea008b006982c6c0dba07070538842a4185e0c4f00d482caa00cb0015091a83e74000e0021082d800cc00c9) (ReplayFast.packedGroup 2 0xd380da8001c0a6e03df027c80cf405e20f9d052b81ed41d0e05ff06e2840cc0cbe06e50361800240282111e8066c13840f6a0f9d074383ddc0ee60907075683ae40a7a0765065f832941cf607190767400861f3a0007027c80bc4067a002102a58416c1c1e104f05cc84a1c0eca066d0061c0fdc05b90021800381f2c067a02f103da812dc06c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x33d03808034c0e32028500708471400120cbf07ce8375c108a0765071e83fac0cee0e4f05de4038603360141065e403660a3e07c703ca8121c0646033103c981464173d) (ReplayFast.packedGroup 0 0x34e1d0e))))
def a10 : List (Nat × Nat) := [(3,0x1c20c00548264082029), (10,0x9a03d41820b4054810407803801a80a4048014), (16,0xfd07082a413209103c0104052010), (25,0x1e40c105f82d81660a90510248082029), (28,0x4001e20e806c03081700b5058028812008103e81e0082010), (30,0x1f00f007083501980a9050026412208403c0104052010), (35,0x2000fd07c83a81d20e106e03081700a9051027813809904902280f8078), (50,0xa083f81f20f707302d80fe04101c00dc04c016), (66,0x7f03e41ee0e606002d810007f02080f00700370180098040016), (73,0x15502e20c804281a00aa050027812405200a), (94,0x1fa0f207883901c20cd05a82a410a07c), (97,0x7083201700a9050026412c09104402100f004902080a4030010), (102,0x1f80f006a03301820b4054828013209704a82441080710340104052010), (103,0x8003c41d80eb07082c01200700288134092010), (105,0x1f80f907803841b00cc064030416a0b00548280132097048822010807403881a00aa04902080a4030010), (108,0x2000f907a03601820bf05c02d415209704901e0082029), (109,0x7c035010007d03c81a00b005502200e006a01d), (110,0x1ac090024811c020007), (112,0x7e03c010007d03a01c40d00550268124078030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cb025b80d8c0f1e02af074980d1c0ce2062f01058280c1aa100ed806183e74000e04f9017880cf420c600ed01ee80f1416e602db04288241c09c2076507bb8051c193d00ed806183e74000e02f106eb8008401620551027c80cf414ae07b5074381c0420c60d290328817c40cd60667033183bac17b601b3014483fcc0e76066507ff82fcc121601eb0137819bc0a9a01f500ac81f2c096e0495024d8186c156e036303d782dac1232029f070f819a419a206048061c3e74000e02f106eb8008401620551027c80cf414ae07b507438418c036e0537006181d4c0eaa0771055e82f6c0a7a00ed01ed81014021e00fb02d7832440cf2068d0341818940d2a0c53006f81b8c153a0aa7094a8096c1f0e0ae1078181f2c135a06a08087c1d540a6e02bb04f78147c224e0b26807dc008405121063000380bc41f3a07b50743803b407c2053700db802c40aa204f9019e8295c0e02020502d5819d40c420d57034082cfc1d7600f300f481a44020e008d01fd403b60eaa0753029b806dc0aa204f9019e8295c05b602dd04fd81384056e03a70069c1d34036e07010102816ac0cea0621084a81a04167e06e306298078403d2093f055382ab4223210ec8066c0b3c0c6500c38003814dc1f3a02f106eb800840aa204f9019e8295c0f6a0e8708318030c07b603e1006681d6c0eba0bdb006981a34054601148069c3e74000e02f103da83a1c09f2033d052b803340eb6075d05ed8030c07c205370010806dc1bae00b102a881c0420c60289006981f1c0546067507778355c0e760ad101048084c0d260ac103194034e0042028903ad80f8407b60007029b806dc0162055103da80bc41f3a0e8703808418c022a0675031083bbc1aae073b075d82b440d220209010981f2c096e069304d6818ca019b00c301f080f6c000e053700108154405e2094306904030e000e05370010806dc1f3a02f106eb81ed41d0e033d08318030c190a065702fc81a341c7a0f71094d84a4a0187000707ce80cf409f202f1016d813840a6e002100db8375c0aa207b503808418c01860f770066817dc0caa0675089c83bbc1aee06e5007180024250100cd8938849ba01870007017883e7409f2033d016e814dc0042055103da8418c0ee60ead075c81d9424dd002187ce8001c09f202f103da80cf4004205bf02e58176407be04bd05be80b7409c204eb00618152c083e103908348120c0a9a0989040a8153c0f2e09fb084e83e0400aa07fd019981b8c015207150043828ec0b8a00a1090c83eac013100c3800380bc41f3a04f9019e800840bb203df016e812f40186074d0539803340b9a042301c583cec149208be8066c0084000e04f902ec80f7c1f3a02f10061827ec0b860715005481b8c0bae0b7d0270812f420c605d30380806d4019a05db01428490a019b002102eb806d4000e0537027c8176407be0f9d01788030c13f605c3037182df40ec202b7019e829cc0e9a02dd02df8172c0b7a05c9052b83cac163206a9025e8163c0f6a0e8702a381f2c0aaa0df1044d81e2c1db20e3b02e783874187203e50415824fc154e0a0f01a0817740b8a0b7900f08446201870007017883e7409f2033d00108176407be02dd025e8418c0ba605cb04c480a9c0eda00c302e68108c183a038b0732835840fe603728061c0084000e02f107ce813e4067a05d901ef80b74131202cb02ea80a9c0dca124702eb82df409c204bd08318174c14ae054703da81c040a6e01b500048039c030a00c302ed81c640e720285092181f1c06c600d902a6849240a860b230417817440a7a00f306dc4030e000e02f107ce813e4067a002102ec80f7c05ba0989016580b0416fa04bd052b81ed420c607cb044d800f413620457006c400f6000e07b5019e80bc40f96089b02aa812f407be054703be81e1c105e0ad30207814f4079e11b5024f822c200430f9d0003813e405e207b5019e800840982054b082d80f241c1e12870483827040eca0a5d02108030a0043002107ce8001c05e20dd7027c80cf414ae07b5074381c0420c6003d03a981d340eaa0771055e82f6c16c2053d006682e0c0b66068f033d81a740d46066d062981cec050a0edd00da82a9c10c20b108066c001c05e207b507ce800f40ee202b5026582af40a7a0b610743813e4067a0a5703a981d5417b6074d001081c0420c603df05be82aec13f604e10275803340b5e0c91034681a7c0cd6068303128314c0e3206e3005482934127e0aa70863803d400ba09628066c001c1f3a04f905be81384007a02f101ef827ec0ee20b6103aa81d4c00420dd7019e8295c0f6a0e870831803341f62066703318186c0e32090301428066c0dc600a9051f40336000e07b5017883e741d0e003d03b880ad4099604f9019e8295c0ea6075505ed81d341576078901578145409d60b7d015b8138407be09fb025e82af40a7a002106eb81c0420c601b50066816ac0cea06210348842540d02073b0371802a40e2a0285062980754127e0aa700f08078c03da00f5088c801a4010e0633002a8153418420347024381a2c06c6088d03cf81a4c062e01c7050e40336036a0007017881ed41f3a003d03b880ad409f20abb03c482df409c203df04fd82af40a7a0b61074380cf414ae075303aa82f6c0e9a002106eb80334050a037a8066c06d409d604bd0380818a420660d67034381b8c01520715039d8000c218e00f5004382c440a9a01e9024380754111a0f28801ec3e74000e02f106eb8418c007a002107ce8001c05e20dd7027c80cf414ae07b5074381c0420c603df05be82aec019a101903ad81d740eca02c107fa83ec41d5a02b50727801b408460a5b07a181b140cce0663007683d7418c601eb07ff4033607be0007019e8418c0a6e00cd034684a2c251100cd800383e7409f20b7d027082aec097a03df001080bc41bae033d052b81ed40e02106300da803340f8e02b901b1803640a9a00d3064f819d4227210fd07f5803a60dca125a8069c418c000e02f107ce8375c09f20b7d055d806d4019a053701ef81ed401a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x105b06eb8008401620551052b83a1c20c600ed0171826fc09d60765016a8327c197e0f8101a0825fc03ea082b02aa83d8201db04e107bb4030e1f3a000701788375c004200b102a8813e4067a0a5703da83a1c0e0210630061803b40ea6074d03aa81dc4157a0bdb05b080ad40a7a066503358199c0cc604cb00d980a240e7601d501218097c2386) (ReplayFast.packedGroup 0 0xfb844c81e3c09f2054b048382974098209c1020c801b4133e))))
def a11 : List (Nat × Nat) := [(16,0x38415209903c0104052010), (30,0x1fa0f907803841ac0c8054827813a09904a8240082029), (97,0x7803841520990488104052010), (102,0x1ae0d404c825c0a8036), (105,0xf8078035019c0cc06402d015209c04c825c12408c04502140f20710280124082029), (116,0x5c410804d02480a4028005), (118,0xd406082d015209c04a8210082029), (125,0xf107083401820bc05c02d01600a9050026412208f0440104052010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33d03808418c197e0e7b066d8204c03ea121f024a81fac01f500c381448063c036e07010753839ec20560f93007384a02007b0007027c80cf405e20a57029b80084001604d703808418c007a05b30347817f40cb605b5034e8335c0c4e0b8100a7806d41f2600a9038a83a7418a600cb04a0842fc0d7e0eb100168153403f6111102a083b8c1d8a08f1025b81bfc20cd003d8003813e4067a02f1052b814dc0042000b02a381ed40e02106301ef812f416fa02dd007681df40eee07c903c380d8c15a6040f0014800f40d220c9f034681ce4050a125307c980b2c036a08f108da807840aae034d005ac247c00d1003d8003814dc09f2033d01788295c16fa03df016e8418c01da002903bc80084007a0c85032b817e40b5e0c91031281a7c24a60f93062981c5400a301fb085f400f6000e0537027c80cf405e20a5705be80f7c05ba10630076800a4097a054703c3820bc0a7a04e1001081c04036a003d03ad8494c1f260ec5038c81ce4050a08f10860844542055003d80da8001c0a6e04f9019e80bc414ae0b7d01ef80b7420c600ed0014812f40a8e07870417814f409c200210380839ec194a06e3005481c5421aa10c08014c001c004204d7025e8151c0f0e082f029e80bc407be0ad301e781f240ef2077703bd81df40aaa0813001e822c4092a02cb045e8154c102e0f9f024740086000e04f9017880cf41f3a00c3005a8152c0052005100108173414b603dd003fc0adc05b50051801481e5c0e9a00b500618172c0b7e0007027c80cf405e20f9d052b81ed41d0e07c7015d8147c1a0a0b6b044c828bc0649002188318030c0ba6002100c7806dc0052074d0003802d40a9604c100588154409f2033d017883e7414ae07b507438151c0b8606e3038a807d400fe05cf03ba82044077e0821022482a141a06041902a4803ec0bb60283047f83d6c1e160235027083d2407b6008b05628175400a209bd03c181f0401070341044c40146016205db0141806dc11fe05bf02e5816f40b920a57079582c640d520cef03c681714081a02130041830ac159e00f70028825da00ff002108318030c0ba605c300fa81b8c031e01b7001481e5c0e9a0007005a8130401620551027c80cf405e20f9d052b81ed41d0e12ab03e581554011a080f044c801fc07b600cf02ee809f41d3e011987a4813ac0f160ba1016a80c2c06820419041583d82019f07cb01a780d1410560e20803fc1ed405e2033d02e98063c255607cb044c8203c011a05c300fa81c5409820f9d052b83a1c00fe0e8908c1809f402ea05dd070f8347200530007005a8152c01860f9d027c80bc4067a002902e6807dc14b603dd0477400a6018602a7037282624000e00b502a58130420c605d302c78172c0b7e002100588154409f2033d017883e7414ae07b507438151c0e0201b700c78002401ce011903ca81f1c16d6089902ea80314019e081101df834c41776014502248396c0e32055500f9831cc0a920a6302ee809c40472026103d880824122e00d50362820fc04d6095300d28092400520c2e8067c001c0f6a00b5017880cf4023207c7044c80314018604f902df8172c1f3a0e87052b82dac0baa051f03ca8418c0ba602a7007380084031e053700db826240a9604c10058815440b9e12ab02aa8203c256202a9029e804cc019e08b3022482a140ba20a7902178114c13d20e5507214046620c600c302e980a9c01ce000900108063c000e053700db81b94131200b502a58172c0b7e00b102a883e7405e207b5019e8170c2546071500fa800b415ae0f5501ed8045c12ae027d0141817541a5e0885036183dfc0bb6113b008084522016b00c302df8172c0b7a05c90003813e4067a02f107ce8295c1e560b1903548418c0ba600210058815440a8e070102eb806cc051200b5008c8173407ba0b73016d827ec09c205c30371807d4234e0f0b00f1808d4030e022902ea8410c145605dd02e2812c407e20211020582f5c0a7a01d4808cc02d40f2e002100618175c051201b302df8172c0b7a05c90003813e4067a02f107ce8295c1e560b1903548418c0ba600b102a881ed40e02011903e380aec0a3e0d050593835e4064a0243028c82cfc0b9e077504d3832ec096e055501b1822c4064e0874808cc174c031e079702eb80a24036600b102a88151c0e0205c3037181c5403ea0e9f01108138404860261059f8173c0eea09b9029980db401f605db08d6824040e72087d02a1804e412de05d108bd804560bba010f82588245201f707cb025b8155401c703e7040983d82016b002100618175c051201b302df8172c0b7a05c90003813e4067a02f107ce8295c1e560b1903548418c0ba600b102a881ed41d0e0547038082624054e06e5005a8173407ba0b73075482db405b60fcf03b680b040baa05c500c38352424ea0243013080ae41612041d007182fbc077a05db045181c640e7201f3043e822ec0a66096f02a1845ec1e7d00e384c4816fc0b9e0f410155402d6018602a7037282624004205d70144806cc20c605d302e5816fc0162000702a8813e4067a02f107ce8295c0f6a0e8702a381c040a6e018f00048039c016a126b03ca81f1c16d605cf02ea834c4071e013902e8839440bba020901118090c0462023b0034834bc00aa053501858365c1726031b02ed81ce41856124100ed4030e000e04f9019e80bc41f3a0a5703da83a1c0a8e106306eb8030c0982054b082d80f2411220e0f04e08241c13fe099f03628132c00da0421052e822641a82078f018a803ec021e03e1008a817dc0caa05ab064f819d422720e37070981d940dca00e300048314c0d0202e30099834da022b00070178813e40a8e0f9d03da83a1c018604c101e48383c0996054b04cf83504067a09ff044c81e3c062a00fb008780f8407b6054900628241c14ba09c10210801b4112207a9082d8375c004200b102a88295c0e0202a3065f83444055e0d2104bf80eb4252e040d0912820ac06820ca28087c102c14120d3c807dc3e74000e02f100618383c0f6a033d01e4827fc01f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53700108002c0e02014f014482fcc1b7a00c30270803dc0b72098702ff819740cbe0629064a83e4c1d6100f7800380cf405e204f9017181c040aa200b1014482fcc14ae07b5083181f2c096e0363075081e2c01ee075b03ab81d741f261273046b822c407ce081303de8487c092a078303f58153413560994807bc001c096e07cb0144815440f6a) (ReplayFast.packedGroup 0 0xc380588001c0aa204f9019e80bc414ae))))
def a12 : List (Nat × Nat) := [(16,0x1c20a904c8104052010), (20,0x1fa0f907803841900a904e826412e0950490210082029), (30,0x3c01c20b4054826411008403c0124082029), (40,0x55405a022810807d02a812407803801a809002200a), (63,0x6c02e014009d04c822010a018), (65,0xf107083041780bb05c02dc1600a0), (90,0x12806a030417e0ae03f01a00a803801800a4048008), (97,0x3c01c20b4054826411008403c81c40d005802a8124082029), (103,0xff07e83b01c20c105f82e01600a004e024811407c), (113,0x4001fa0f807203841a80cd05e02d00f8074), (125,0x7e83e01c80e106a03341820b405481d0082029), (135,0x7f83841b80cf0668304140060), (138,0x1c20dc06783341820a004801f80c0010), (140,0x10007e83e01e20ec07083581a80c105f82f01700b405802a41480a004c824811408804301f00e805502080d4052015)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e900f5804e40a76087903c6804d406c6014500a38165401290147838c82392028b078d03a681d3c0ea20b3d01f780d0405a90139838c8303c0c3a00a908c7404ae00ee002100a7800f4000e02f1000b80a5409f2033d01ef80b7409d60b7d03b080adc14e609fb025e81d340ea204d702a381ed40e02062906b381b8c0152071508728460c0a9a04870095814ec10f2078d009a80f5406c60331016a404d60e9e075103d681f040f0603e3060a404ae0e020007027c8005c052a02f101ef827ec0c5206e300108053c015201b50005814dc0e9a0d6708698135c0a8e0e1d033e8030e0a860d34803bc0084029e003d0003813e4002e0295017880f7c13f601b5029b8418c050a0691086a818a2007b000701788005c052a04f9019e80f7c05ba04eb05be81d84056e04bd03cb81d540e9a074f03a881d4c0a6e0021026b8151c0f6a07cb02aa8226c1db2078b070e820ac068207bb016a81ec410160491024383af4090100178003814dc0042000b02a380bc40f6a033d03808418c007a02ff014980c0c193e0c8500a7806d4002e07c7028f8217400ee0551005883c04031e0dbd05f9832fc194a0d31025b8204c06c60cb508b583b6405b208c6803bc001c002e07c7001e80a4c190a01b500108053c20c60c9f0184814dc09ae0547017881ed4067a070106438030c07be04bd02408120c194a036302a68153c0e3202850479832f4018a1103013782c8c10f204a307d04005e007a02930642806d40042014f06d88418c193e0f6506788001c0a6e000b026b80bc40f6a033d0380839ec0dc600a9009a815441e02018f00fa8242c04420eb1037d8090c0462022f011d839d4003a001b0536801a416220c3b026581b6c00ee012b000b404d6007a0293073d81c54015206e30642806d40042014f08318327c06120007029b8002c067a0701064380f7c097a048102a68030c194a02850479804be21820cbd00f48046e02c210f68061c00f4190e03df01848001c097a033d024080a4c190a01b500108053c0606053700058135c0a8e02f103da81c0420c607cb02aa8226c0186012f065a8046c0f220839041481ec41a220ce1067482ccc15a603eb0445404be05e2081302488387202370007019e813e405e203df0634800f405260c8500da80084029e0303018480bfc0a6e000b026b8151c0f6a07010831845ac14ca053b036082ee40e760e1d00f582272018704bd02418327c0196027f066a8386409460d21043c806141af5003d8003814dc0042000b026b813e405e207b5019e81c0420c60a57001e81f1c018605510058806dc023605ad02fb81954193e068d0777845441aee0b6b0144819d40d160d31089c81afc020e0691048081ce403be024305d3800741686053502658274c0c650107834680a240b5a01b70058815440a6e000b026b81ed40e0204b702aa80f9c102608b101b1812541c4205530062815340d26022101048090c04e2022f011d829b404d2001d0083820940a9205450265814d41e99011b8061806dc0162000702a8800f40a3e07c703ca813e4067a02f1052b814dc0042000b02a381ed40e02106300c78046c190a065702fc816bc192205b105b58314c0d2a0941037281afc22b2013b00a18054c0d0606790698839440d420f0301048455c0446069f0118844fc03e60069027080154164e032508a182c22024b07eb02314046e0186018f00db802c4000e0551001e81f1c0f2a04f9019e80bc414ae053700108002c09ae07b503808053c05120dbd05f98454c230e0dc50698812dc07ce0813045880d8c092a0cb5070f803140a9a10d104858391404420b41037d8010404860231011781c741cea0a6d08b080074037601bd035d8132c218500c38003800f40f8e04f9019e80bc414ae053700108002c09ae07b503808418c018605ad02fb819540bea05ab064f81a341dde068f00da80f7c097a0b7d016e837741f9e10fd01b180ae40c660b09087c80364227200a5020d810540cea054d022b811440dca06bf03f4843ec0e4a0719039c823cc197a086700ef8078404be0967036c80104003a006905448094c0dd6007103888313201870007001e81f1c09f2033d01788295c0a6e0021000581ed420c600c3034e832140cae05f902d7832440b6203df025e82df416d60c53016e83f3c06c604e1034a82504161200d900c281b940d7e006d02a68115c221a0e83034f804ec164606828061c001c007a051f03e381e5409f2033d01788295c0a6e002100058135c0e02014f00da8030c225205b302fe8196c0b6a0cd705c082dac18a6069704a0806140dca06bf007383c6c12220b75069b807a41d020325047980b240a3206a3043a803de096e08b08061c06d40042014f0003800f40f8e04f9019e80bc414ae053700058135c0a8e07b5038080f7c097a0b7d016e80d8c09c202b903c5803640a9a0457006181d6c0eae075d089080b2c01ee07190479832f403d21115059182c441ea200f30816403de036a014f052b8002c0cba0c95037281afc223d00c380da8053c00160701065281c64050a08f3065e8440c03d211150591821e416220ce9007a803cc1b8e0ed6801ec001c0a6e00210005813e405e207b5019e81c0420c6003d02a8802c4036e00c302fb8327c0c42068d077783dc41f260715014483aec0d2207cb025b80d8c01ee0d57008d8047405c60ea103b280b240c66021305a182f4c15a202430118808ec0d02073b0536801a4110a067502a4801240a6603e705378424a023b071500588154409c209a102a68419a0237068d0144816ac0bea065300db802c40a6e000b026b81c040dfe0813047882e9c1f92067500ef8078401e6086704b38007400d2004100388132c1b8100f78346815440e0200b1031080a241d76069103e581c54193e0f9302fb813e4067a02db016e83dcc135e00ed0165826840c660787034583cbc04260e908061c00f401620007027c80cf405e20a5700108030c190a065702fc816bc192205b1031283e4c18a6071500fa842fa0187003d00c7806dc0185) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb7d016e827ec14e602b703b0800f400ee012b02d581884212a06910371802a418a608f3049f8077c03c211190034818cc0d62004b0161800740c1606c101a3819d406c60157809a821e202570077000380bc4002e0295027c80cf407be02dd027582df40ec202b70270829cc13f604bd00da80084029e053702a381ed40e0210630095823cc03c6) (ReplayFast.packedGroup 0 0x3bc135c0a8e04f9017881ed4067a0701083180f7c097a))))
def a13 : List (Nat × Nat) := [(11,0x7803841520990420124082029), (30,0x3f41f20f007082a41320780280124082029), (59,0x7c83c01c20c1054826412408a044021810a07803881a00a004902080a4022008), (97,0xa603741980c105481c40aa04d0248104052011), (123,0x3f41f40e1066830417807c), (131,0x1fa0f0070835019a0c105e02e01520a004e02480f205802b81500a004902080a402200c), (141,0x14806401a00ba055028012402a008), (142,0x2000fd07603501820b4054825410808003e01e40d005802080d4052024), (146,0x3f01f00f507903a41a8074), (151,0x5c41f80f006402d010007d03a01c40d0055028012407803801a80c0048008), (154,0x3841be0cd062030417a09e04e023010a04c), (156,0xa604d01b00d406602e01680a004c82200fa0550248104052011), (162,0xe106f833c1820bf04e025c10a016), (163,0x9a02d00fa05502080d4052014), (171,0x2000e106c03341880c105e828013c09c04602140c004c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e1025e800a4050a073902aa81c640042054703808418c0cce061b0371802a403f60147051e8078c0a86019b0591820bc081e06630332814f40f1a01d708bf8065e03760670803bc001c002e116d027c82df409c202f1019e80f7c05ba04bd00148151c0f6a1063007681df40eee07c903c380d8c105e0ad30207814f400ee0423045f8128c032703d508da401de050a071908b681c041a520667030d83e4c24a602cb0860846d400da08d88014c001c09f2033d01788005c22da0a5700108135c0a8e07b503808418c005205b30347817f40cb605b505c0819b40d460c5301ee82fbc150202db033d813840d820149039d801dc05760cd704a083f3c0dca11e5007582c2412ba0b69006582d8a00ef0029000380bc40a8e0017033680f740d460bef033d81cec00420149019e813e422da0b73025b81ed40f96036303c580b6c09c204eb02d9816d414ae065b02fe82e0418a60a8102fd8196409ae0701031381b8c01520715003b81ab40e9a07970539829f4020e06a5013f8062400da01ad00d880c2c1e76032d0342818dc002211a480c4c05240d820bb900b0c077c03c2015b885980072020f078b025b81f2c05e209ad01a2820ac1b9d0077831381c540dc6002103608001c09c205b302da82a0420c6068f026b8151c09f202f103da81c0419ae00ed04a083f3c0eca02cb03be81e1c01d60ad3020781a141f8211b48014c001c09f2033d01788005c22da0a5703da8418c07be04bd05be80b74005207c7015d80ae406c6078b006c8115c08b6066f0652817fc084612068014c001c05e2001708b6813e4067a03df016e82df4097a05470831801dc01da003d03c3800a40d220ad308c9401de000e02f1000b845b409f2033d01ef80b74097a07b503a681d540f2e0a73003b803260846038b079d822fc0616053503ff80f5c07050077800b845b4000e04f905be81d84056e079703aa81d340e9e0753017880cf407be02dd027581384097a0a5700108135c0a8e07b50380819bc0c3607cb044d81b8c01520715076c81e2c0cc606c100a481cec1c3a082b090780d04090e0481060d80b5408ce0aee801ec001c05e2001708b6813e4067a03df016e82df4097a05470831803b40f0e082f0569800a408460c1d08c980ef4191208bf033e8464417450029800380bc4002e116d027c80cf407be02dd05be8295c0052066e800bc0084000e033d03808418c00160537000b80a540f2e003d02a8802c4036e007703468063c0192071902aa80a0c1d6e0775008381f1c0576051f065d8269c164d01078877818920193001703a681d3c00ee05af03a881d540ea60c910629824fc007a106303468063c036e00b10003815440f2e053700108002c09ae0547017881ed4067a0701034f81f2c096e008d04d180d8c01920221011d82f941ef20679034181dd407ce0813045882ec419c607b1024a8154c0f7a08170069c2024091d00c9834f81f2c096e036300c783c0c019606a1060480d3c068a0e97033c401de007a01b700588001c0aa2001703cb80a54004202f1019e81c04029e0289003b803240f8e02bb07378326a01930701001e80084029e007704808078c0512000702a8802c4036e0bf7000b80a5405e2033d0831818841f520fb5027083b8a00ef0017014a8001c09f202f1003b827ec01910077800b81d340e9e1063003b816ac0ea2069100468425418a6093f000381f2c007a028900108053c0a6e02f1019e80f841aae00f905d381bec0e760107033a40326002e074d03a78418c00ee05ab03a881a44011a10950629824fc000e07cb019e80bc40f6a04b701b180084029e003d02a880a540a6e04d702a3813e405b602dd076c81d8401a6067505698327407ca0a0d0305401de007a028900108053c036e00b1000381544002e0797014a814dc001604d703808063c1b7a007703e380aec1a2e090b006482d0200ef003d000b80a540042000700ad818a4002e0751000380084052a003d00ad82abc18a60551026b843cc0b2a028900a7806dc0162074f029b8002c05e207b5019e81f2c011a007701ed8188c07ce08130878838840412062a80adc0a240016053706de8063c029e01b70058815440f2e04d70380807d41d4e0e7f05a081384019306fb0299839d41bf100778003812dc067a02f103da81f2c06c600170046800f4031e028900108053c036e0551014a81d3c0ea204d702a3813e40e0202db076c813841d4e10f2801ec005c0f2e029503aa81d340e9e075103a980084000e0547027c80bc40f6a033d0831801dc0d3a05af064881a3407be04bd05be8314c05ba09fb053981384056e0761049f813ac0c4a003d02aa807ec028e00c9009d8050c02a60683033c8102c0f1a0145009a80d8a0193008f005081894015206e3027581a340d3a053700058135c0f6a070108638017400da030b02408120c0ffa0333017d820540a9e0635028a81184013207df03f78031c018a0ae707798299c0d42079f0725400f6002e02950003813e400ee069d05be80adc097a03df03a781d4400420547017881ed4067a069f03e58226c007a0ed90061c050c0cf10077800b81d340e9e07510003814dc0042000b026b813e40e02106300a7806d400ee05b3034782e0c18a6093f006180a1411e601e100f4838e4162200c9088d81adc1fc606268061c01dc002e0797014a81d540e9a074f03a881d4c000e04f9017881ed4067a06a303e5812dc06c600c3015d8147c02570d0505b580c9409d60e288061c001c00ee06a3025b8005c0e9a074f02d981d4417060c53049f8418c0d1e01b500108053c052a053700058135c0a8e02f103808189c0dc600a9038a843840d4a027f006180f6c07c206970770803e402260111087182e9a01870701003b8189c0dc6002100a78005c0e9a074f02d981d4417060c53049f806d400160007029b8418c0d1e00a9086981c540d4604b7019e80bc40f6a07cb01b180234052a04d702a383a241db210e7033d8030c15a5007780da80084029e0017014a81d340e9e07510005801dc000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x725000d805541fe6082f072d8102c1f0605430338815140f760a5307dc809cc146d001b839c80754197a01df00f08097c12ce019900ce8007400360069043e81bac0e2206db00388313200ef000701788005c22da04f9019e80f7c05ba04bd03da801dc0e9a075503cb829cc0192007703a68001c05e2001708b6813e4067a03df016e813ac16fa) (ReplayFast.packedGroup 1 0x38c17c40bde059f033380be4135e0fcf03b280b2c1eba062f0584819a40dca06bf0002801b414f6))))
def a14 : List (Nat × Nat) := [(11,0x3c01c20a904c8124082029), (13,0xfc078024010007d03a01c40d406802a814007803801800a40480220088030014008), (20,0xf007082a413207c03c01c4082029), (30,0x7c83c01c20b4054826410807c03c0154082029), (56,0x4001f80f907a83c81e00e106c03501900c206082fc16a0b0054828013c09c04c825c124090045022010e08003e81d00e206c030012008203c01800a4030011), (59,0x1f20f007082d015209903c01c4082029), (97,0x1e00cc0380144092011), (105,0x3f81f60f206d02e815607a), (131,0x1fe0fd07083601820bf058026412e09204502180c0016), (149,0x1c20c206082fc1780b805a82a41480a20500264128092045022010c08502080d0052018), (173,0x12808802400d005001c00c00520240088030010007), (176,0xb882400d005001c00c00520240088030010007), (196,0xf004802000e206802680e00600290120044010007), (201,0x3f81ee0df06d033813c097), (203,0x1fc0c803881bc09e048)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbf06ee82ad423560631033b8105c083a0d4901098265c046e009906ed8012407ca0a0d030340596000e033d027c8005c22da0b73000081f1c05e207b5025b80d8c0f1603dd016d80ae409c209fb001480a24036600b102a88295c0042070105dc8090c02ca075b03ab81d741d520b6d08f48001423cd0165839d80084029206c10003800040f8e033d017881ed4096e0363027c8005c22da0b73027580f7413f600290144806cc01620551052b8135c0a8e070100b2822541e2a0cd505ea82edc020e0d1102d483ef419c10165801480a240e0201b3001082ee403ca073b00a48001c018a04eb000081e5401620551017881ed4067a017108f982b440a320327078a8328c19aa009f05ea8056600920d10802bc00040052028900d9802c4000e0551027c80cf405e2001708b68295c0042070102d0819440be20b6b03348061c02b20663002b80aec23f50159800381f1c067a02f103da819bc096e03630062813e40be2065108b68295c0b420b6b0334815440a8e03e70409822c41a6200cf024a8154c0ce2054d010482bc404e2026902a28068c19ea007181da8199200af00170694800a4000e04f90178817c40002033d0328845b414ae05a105b5819a4030e07c703da819bc096e03630144806cc01620551001081c040cc60ff307ff81cec23f6090b0568807ac0572054d010480564115a0e1f0338400060052028900d9802c4000e0551000b845b400420547027c80bc4067a07010831800040e320555039c83d1c00ae03dd016d8138400e20621037183e8c1f6a0a3d033a83c140a8600d981de8474a00e30007019e813e4002e116d002b82dcc09d603dd0831800a400020f47039c81554051201b302a880bc414ae002102a3831ec19b200d903a6829cc00e2061d01de82d9c1146041700b2828ac07a60fc3030a8102c1cda04b10315405960c3a0555038c802c40aa20547031184664143e0efb0130805560a86024e8038c001c002e116d019e813e405e2005701ee80b6c09c210630014800041e8e073902aa81c64051200b102a8800840a8e06e3051e8150c00e100d9801480004000e05550010806cc05120c7b000b845b4067a04f901788015c07ba02db027082dcc20c60f4700588154414ae0547007681e1c00e20fc5073d840ac0c3a11d503b681afc077a062301c6801de23da0a1e8038c06cc05120c7b038c802c40e0206e3078583ed421820187078280554027a08e90344819fc123a069a802bc418c0052000107a381ce4000e0555038c80a24036600b102a8813e4067a02f1000b845b414ae002102a381c040b42065102f8817bc0cce061b0038801dc0dc60775002b80f841cfa022107ad804f4048602610270800ac0cca087d08d682b1416360f2d02a18059406da094904b78249c125611810064c043c0ce10057800b8186c0dc610630333800a400020f47039c8001c0aaa07190144806cc0162055108b68151c05e2033d0380848ac1d120f0b0782828f4030e067102a183ba40cd10001801480a24036600b10003813e4067a02f1000b845b414ae0021026b8151c0e021063006480f7405b600d903a781ab4056e000102d58484c0d220621084a82fbc0dc60c53033a8062414f90001806c81d34000e001708b680cf409f202f1006480f7405b604e1001480a24036600b102a8800840e02005703148359c0dc611a70785800040122019980c3801a40d320a2b07f44015e01b2074d035681d3c000e001708b680cf409f202f1006480f7405b604e105b9813ac0052028900d9802c40aa20a5700108135c0a8e07b503808418c0f9604b705f780d8c020e019902ca83f14155e061d03158324c18a60bb900228010414fa01e508ee806241456005706b7818520333028900d981b8c234e11db08eb802441ec6067700008446414560630806cc001c002e116d019e813e405e200c901ee80b6c09c200290144806cc01620551052b8151c0f6a1063007681df40eee077903e481e1c01b205f7032a8327c0d22090907c983aa416da04b7038a81a2c0c66036305698103c1e0e11b5024f840ba01b30007000b845b4067a04f901788032407ba02db0270800a4051201b302a8800840a8e00d905f7818a4194a02d7037183a7c23aa0187034c40366002e116d000380cf409f202f1006480f7405b61063007681e1c0f92077703be813840052028902a88295c004200d908ea80664096e062908ed819f20333028900d98135c0a8e07b5038080d8c08120ad30207814f4236a034d06fd8077c03c611a708c54036605120e7b08ed832fa01930007001481544002e116d001080bc40f6a033d0831816840cce066f030d81f2c096e01f5003881e5c00ee03e70409803ec0eea049503ef81fac1de6121e803bc186c051211db0331401c60052001708318199c0c3601f5038a81b8c0b3e05f1032881684051201b300588001c0aa204f9019e80bc422da0a5703da81c040ebe0eeb07aa808841342094101218138418a60fff05628478a00530007027c80cf405e2001708b68295c004207b503808418c00520719039c80a1400e205b30347817f40cb605b505c0819b418a603dd05b982a0405b604e1003b80aec1bba0cd704a0818dc1f9e076503b68467c0dca06bf0584801b4233a067b01de8228c0a66094f04a6825b400d201db0375801240a920f08803bc001c22da033d027c80bc40cda03dd016d8138416e60a57032d817f417020c53083181a3c0aaa071900108151c0c4e06e30054807ec028e0a3d08d18150c0cf603bd0208801dc0e9a0a7305b380e34082e0535077d8238a00ef05b302da82a040cda0cd704a081db40d7e08a302998255a00e300290003813e4067a02f1000b845b414ae07b5083180f7c097a0b7d016e813ac00ee07c7015d80d8c01b20071021183224161208bf07e782e84193e03d706b083d2a00e3045100038153405e2001708b6813e4067a03df016e812f40f6a07c701b181e2c16fa02b9015d80a140e720555038c8295c004204d702a381c0420c605a106948194400e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5701ee82dcc05b609fb027080ae4013205ff032f816e4194a0dc50421837741b36076d037281afc000a0699031c847a41a92067d06b580ef40719009980008005c22da0007019e813e405e2005701ee80b6c05720b730275827ec0f8e00290144806cc01620551052b8008409ae054703da81c04096e0bef01b1803140f160165066c816940be6) (ReplayFast.packedGroup 0 0xaf04f9019e80bc4002e116d052b800840e02))))
def a15 : List (Nat × Nat) := [(0,0x7803841680a904c81c4082029), (20,0x78038415209903c01c4082029), (43,0x7c03c01c20c105a82a413208003e01e40e206802a8104070029), (56,0x1c20d1066832009c048), (59,0x3e018a08404001e40e806802b815407002900a0030010005), (100,0x1c20dc06783341900c105001f80c0048), (108,0x1c20dc06c035019a0c905001f80c0054), (170,0xbe03f01ba0c105482000fa0740360104078029), (172,0x15c08604200dc052027), (204,0x4a01f80c9054828013208804301f00f206802c81540700300148090030008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x761001e818a405ae0d6706a181b8c0e2a09a10629809f4019611688048c18a40052000100108427c0cf9003d82a5813040f6a003c8047c063c09820e7b065283e241a2a00cb06bd400a6000e000102a581304004204d7027c80bc40f6a033d03808418c005205ad02fb819540cce05ab02f181a3c0c42087b00058419407be0b7d020f823d40dc600a9038a8327c20720483027080adc0cea109502a682054010e06c100a18314c242a008f049f80ee400af0e8f000e400a6000e000102a581304004204d7027c80bc40f6a033d0380800a405320293014a80c240606116d06438208407be0cbf0634840e4090606c102a68205400ae055506018032c2205005782a5813040f6a0821065281f2c101e089b06c3832d416aa054903fb812841f3e043f041c80d0c06960f9b041580a6c0932077d02a98123a0053000700008152c09820021026b8151c09f202f103da80cf40e020a570014816cc0bfa065b02da82e040cda062706298002c20ca06e300548389c127e0797002b80f6c07c20697007c802440132053b040880efc104207750681801b4014a04e1088482b1402120113003484464009606370307833bc1e2100a58843842040c6d00998336819ec01be11308048c19b40cb605fd026081a8c0f96080f089d819ec0d820143006f8043402220b45000e8183c00221084802bc16cc000e02f10000813e40042033d0832816d414ae065b02fe82e0418a60e2703cb8189c0e2a00a903718152c0982054703da8418c05b602dd0744829cc056e0761002b842240a76081101df83dec0892082701d281f041c360803044c839040f61005782da817f40a9604c103da81a8c007b07cb0407822640f62078b07cd81eec183604190415815341ec100298003813e4067a02f1052b800040a9604c100108151c0f6a106301ef82df4083e08f5016e840e409c209df0241813ac20d2054d040a8153c000a00ed03aa81e5c213a005503fe80ccc05f60a3b04688112c08f6085b01eb811540052062f07dd82d440cde061b057b80284028d0029802a81c040016108d0371802a40e2a008700508048c20fa0af7000bc18c4181e06388002c120c0efa077703c38406c15a6019302074000600420007027c80bc40f6a033d000b845b414ae0001032b817e40b5e0c9102d8819ac18a603dd05408001416d609fb06ee81a540ebe0941031a83f3c0d7e00a50584801b408460417034e839342401000580038005c22da033d027c80bc40002066b01ee80b6c09c205af02d88008414ae065702fc8324418a60a81083181a340c4a06e30054800140aa201f508d380244046a0257001481a7c15c20283001e81ab416ce0a7d003684464143e0635051581a52007b0005000081894000e001708b680cf409f202f1033580f7405b604e1083181a34234e0257001481a7c17d2028302a881c540dc60b7302d8817e40cae0a57001081d7c230a006d0786400a60002062500038005c22da033d027c80bc40cd603dd016d8138420c6068d00028469c046a009100fa815440e2a00a9037182dcc09d605af02d88008414ae065702fc8324418a60a81026b8151c0f6a070103e5812dc17de0363033c803140d820029035681d3414fa0107035083c0c13f20f4f034a8466c1456006d088c818d2005305b102d78250401d612288002c00040c4a0007019e813e4002e116d033582dcc07ba1063034680bc40f6a069d025e8108c183a08bf086482054000a0555023081f740f3207f3018583cec07160fcf01998273407ae10288002c00040c4a06e300038005c22da033d027c80bc40cd603dd016d813840e2a00a9083181a340d3a042308648021c011e05af02d88008414ae065702fc8324418a60a81026b8151c0e02069f001e82fbc159a119b033c81b04114100018003813e4067a02f1000b845b414ae002103da81c0420c600290058806cc05120001002b81c640e7200b902d6817dc0caa066705b580f7416e6068b016d827ec1c8e0ddd0275813840572113907e781d940eda0633037281afc000a0213004c819d4077a08a302998253c129a096d00348076c0dd6004902a48424a0133051f03e381e54051201b300588154409ae070100a482ee41926089500f28031c013100b9802b81ce4000e05550000800a4051201b3005881544002e116d00108151c09f202f103da80cf40e0201f3063d8059407ba0b7304fd805c4077a00ff03ab804f41a420cfd06518057419aa10610105802e404e2026106d7831c40821015d82588423a027b07570144806cc0aa207b50380814fc1c920be7079b82fb419a900ff83808001c067a07b5027c8151c0042001708b6800a40aa200b100d98000400ae055500b280f740e7201f30144831ec02e203bd08fb80bc405b602b9027082dcc09d60cd904fd8147c0f8e0795052b8418c033a075b035783aa416da0d9b03b281db411460533007f840b40dca06bf00028253412a608f3009e847aa01ff01f3039c815540e32028900d9802c40aa2054703808061c143e0bf305468380c046e023f012080984027a054300b58094c11d204110391805740e5e054500be805ec0e5600ff004d825ec0dce096e804dc1b840dbe009b02f5405f61e6a017d0109818ea033b075f050981f9c14b101718003845b4067a04f9017880f7405b604e1066c827ec16e6028900d9802c40aa20a57001081c040b4a11c502f9832fc156a06e5035f800140eda0677050f8090c1ad6100c80b2c0a2418f601f3039c81c640f8e02f1052b816840ca205f102f78193c1276066305b5834c40cd20187050f82fcc151a02390130804f404a60a89012781994033a0e510796819c404c60249006a801041c6500578003800040a3e07c703ca800a4051201b300588154409f2033d01788005c22da0a5700108151c0f6a070108318015c0b5a05f7032a8199c0d220ab501ee82dcc096e0bef03458377409d60363033a818cc018a0149039d82ee40426089500f2802660a9a009d028c80c8a00af0001001480a24036600b100038154400ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7019e813e405e202db027080b7414ae00b102a8800040a9604c102a381ed420c6008f038c80a0c11fe0d0f011a8469c231e0597030c8289c102203bf043c81dd414e60449041380266074a0539046e4023e005201b700c780084001600070270802c40aa2000102a58130409ae0547017881ed4067a070108318023c0ea6074f03aa81e5c056e) (ReplayFast.packedGroup 1 0x47c13040042106300058063c036e008f07c983f3c20ee107308364023e005201b700c7800840016))))
def a16 : List (Nat × Nat) := [(0,0x1e00e10548264082029), (2,0x4001f20e807083601700a004e825c12a09204301e00c0016), (11,0xa603f01980b602a812406c011), (20,0x7083201680a904c81e0082029), (30,0x7e83e01e20e106a03041700b405482901440a004e025c12408c04501f0082029), (43,0x4401a80ce04801500a00300088030010007), (71,0x1f00f107083601900c105c02d01520a004c825c110079038015409204101c00a4030014), (72,0x3f01c20cc06402d0152099044021810a07c02a8124082029), (76,0x3bc1d80df06d034019a0c4061030415208c0450130082029), (77,0x26c0b603b00e0046016), (174,0x7f83841b00d70668304140060), (206,0x3f01f00e406a03081780b805a829012408a04302100e8034)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80f004682264019e109503498314c04fa093f002e815341cea0d4d077181d840079005d804681f2c05e20a57060d823040f16034b01718266c0057076103d84003e000e04f9019e80bc414ae00290058815440002054b0260800840a8e07b508318023c07c2000f02d08186c0dc601f5001581d3400ba053b040880efc1042030100368106401f6066f014183d6c1ede0f4903e480b040171005d801581d340052000f030d807d40e2a06e3004780f6c0cd203e100588001c0aa2000102a58008409ae04f9019e8418c1f920663002e801b400f20555014182fa404c202570113828cc0116054f0679814641ea5007982f881684098202f103da80cf40cde07cb0407828c41b0e089902008298c1dda121f03d883a840f0a029a802ec00ac0052000f030d807d40b3e05f1032881684011e03e10003813e4067a02f1052b81544000204c1001081ed420c600670337801740f96080f05408314c23c6077d03bd80fac092a0eed024c83d8413560553040b81f7c0832048f058e8487200cf00b102a8815542551005d801581d340d5e002900078186c03ea071503718023c07b606690327819441276059f02f7817c40b4203e10003813e4067a02f1052b802c40aa2000102a581304004204d703da81c0420c6066f03e58203c113200c5002e83d54237a022104d08047414fa00d5011a83d241d420c5300208022c059202c107b68248c1296062f03bd824a401020ac6802ec1f2c098202f1013e8032c0ce20d9504d6819940c5e0b1501098362a0057002900078186c03ea071503718167c0be2065102d08023c07c203db0003813e4067a02f1052b802c40aa2000102a5813040042054703da834a400f20283002e814ec102203bf041081dd400da0d03011082684046204e1001583d24158a04eb004181b4c00ce123308df4020e077e0811026080bc405aa0783005c8020a00cf059f02f8819440b4206d30677848cc0c5e0945088c831fa00bb0029003c80a0c000e05550007834a40d5a061b00fa81c540dc6008f01ed819a40c9e059f02f780f840162055100008152c004202f1019e81c040cc606c105f48066c0e7e0261012b828f412d60a1f04fc8089c1466008b07a481c3400ba00670036806bc0ce20207028c813ac20a20c330332830fc026e001108e0401e6001e0d2903cb800a40c3601f5004780f6c0cd205a10003813e4067a02f1052b802c40aa20001026081ed420c6066f03e58203c011a08990067819c404fa09f9011a80464234d000f804780f8407b60007027c80cf405e20a570014802c40aa2000102a581304004204d702a381ed40e0210630005806dc001e075b03ab81d340eba0f93083c81c5403ea10bd003c84714102203bf04108112408320549007d8435c050608ff07ad809c409c20f49056281d940eda02c90160840b41c5600b9044c8396c14c610d1051b83dd40a8a01a3072e83d42017307ab03e0802461a060782803cc050c1f0e00cb06044003e005201b700108002c011e03e101ed8001c09f2033d01788295c0162055100008152c098207b5005c81d3c012205550141823fc18f20233011d803fc102203bf03ba811240a92010102ca82abc0c460c53049f803e41ef20109030f814cc152a0c1704398180414360c2b00258003c0dde00788080c03fc0042000b001480244036e000702aa831e4000203bf02608151c102204f9019e80bc414ae008f01ed80f8401720775068181c040162028302a8823fc04621161011d808d420c60f4703cb81d4c0f6a06e308d3801a409c2002b07a482b1413720f2d0275814cc1292010905a08249c0e3e0535008081adc0e5a092b009e81dfc0f820083016a404f6000e02f1056280004077e00b10141806dc0aa208ff0130815540eaa074f027c80cf414ae054b02608151c0f6a0783067781e340f120cf508a08150c18560f67044081cf41e7100ff8014802c40122028300db8001c0aa208ff011d8008400160555063c813e4067a02f1052b8023c07b603e1005c81ab40e9e000102a58151c0f6a0f7d07b1803fc1ef2055708268457a01230007027c80cf405e20a57004780f6c07c200b903cb800a4036e00210005802c40aa2000102a5813040f6a0701004882044077e07750224804340c5202d706b381a640dc600f9009e81384137205330084808ec143e027d08578341a027b0629038a81b8c05ae01b70005802c4234e09a1008b809f41ef20d068086c1d540ea6010783e5844ea01230007027c80cf405e20a57004780f6c07c200b903a7800a4036e00210005802c40aa2000103da802440f96080f004682264019e00ff02ca82abc0c3a062303158314c0286027d0104843c201ff0007027c80cf405e20a57004780f6c07c200b9035681d3c005201b700108002c01620551000081b8c0e2a01f5084f83d8c0cee067f007c809f404120c7504d0808ec04820f490084813ac018f015f00bf402e6005201b700108002c0162000702a8800040a9604c102a380bc40f6a07010831839ec1a4206e3038a807d4013205550141823fc12fe0cff068f8440c1eaa09a10118808cc046a023901308204422c2006900458112421420549009d839c419d2024f054a8428c0dde0d11006a802a60032007c804cc06dc0042000b00588001c0aa2000102a58130409ae0547017881ed4067a07010831832940f96114f040782264013203bf068580f9c11620d19022481f64092a055303de83e32014b0801024740266197e0d7b006583e1a011f002900588001c0aa20001027c80bc40f6a033d083180b6c05ba04eb00478186c245607150050802641a5200ed04d780b2c0f92062f033482264042600c507cb8488201330007019e800a405e2008f09158095c0c3601f5038a81b8c0ca205a1027c80b7405b60a570058815440002054b02608151c0f6a106303cb829cc056e076100528155405060be908b98411c0cc606ff02248209c0132040a8052c17c40b42003d03374023e000e033d027c80bc405b604e1016e800a40162055100008152c011d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ab032a816b4000e04f9019e80bc414ae00b102a88000409ae07b50380819d40d820143001e80a0c1e8e10910034801540616041906be83be4212a0c53049f839d422320d4f006683532007b106300078199c0042014303608327c0f2e002900db8002c0b5605f702d68001c09f2033d01788295c0162055100008130409ae07b5038081a440f96) (ReplayFast.packedGroup 0 0x1ec418c193e0797031081b8c0052066700db800840016))))
def a17 : List (Nat × Nat) := [(7,0xe106402d01520990440154082029), (21,0x3b01780b0055029012a085), (30,0x3841980c805a02a41320880430150082029), (51,0x30415207d03c81d00d005802a8134082029), (72,0x2000ec070834019a0ba04f027013209204602280c004c), (76,0x1c20c8054826410c08403e01e40b0055024810406a029), (82,0x3f81f60f2077836817407a), (84,0x25c0ae037014407c03001780a8042011), (92,0x2000ec070834019a0c105e827813809904902280c004c), (99,0x2ac0d603b01600ae055023011402c015), (131,0x1fa0f107083341840c105802880f8070), (134,0xfd078838419a0c105802140f8070)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22302a28069403420271011c833d404d600d501f180924008a09370796824d413fa0adc805ac050c2269009983e381e54067a051f042e813e40ef602b9059380b8c064a02c9028c82fc20083001908318001c09f202f102d68003c067a065503e381e540a3e085d02fb82dac0d16003d06bb80174193e00b102a881ed40002089900628152c098200210348801e4101e067500a1800cc0d26027d089a844e4057203eb017180c94093202c9028c821d20067080f03da80bc4067a07c7044c8130417aa0b250067826d41ca90019801e806dc0162000702a880174001e051f03e381e540002054b0260800840f6a033d0831800cc10420419005a81554050601f3047f800640132113e800cc00840016003d00db8063c016200b501418001c0aa208ff011d803340e32070103da8000405e2033d000781f1c113200c5011c803540082004501188458404c202330117809c403e605550019820440f2a005d004081d5c0eb603bf02a58130408920a6303d881b140a92082101808151c1a620e5b03578147c10ba04d707298245c00320105000e82c44019606bb06d680b2415060e2a800cc0104008a054b02608151c0e02013b000c803ec0d7a05a7054a801f600fa0592807dc0a0c188e0da501358099c0412054500d3403360e3a071f00844032e001604d7038080074162204cb029a8225a016b000100038152c098207b50019820840832005d001e80204077e02f1019e8003c0f8e089902a3834c41cb608110224814ec09f2075703ae81e540a3e085d03ad82dac031e01b70058815440042070108a28363c21ae0699013e80824229a0223009d844fc0d0e04e105ad8022e164e08190192400ce00ba003d004081d6c031e01b700588001c0aa2002100058003c0f8e0795019e8147c10ba07b5000080bc4113200330141823fc1a1a11c5089f813841d020b27019280b240a32081905fe400ce00ba003d004081d5c1c7a075b00c7806dc0162000702a8800840016000f03e381e54067a051f042e81ed4000202f1044c8152c09ae07010045802d404420b4100a184714227e04e1074082c9c0cfa032501648114c006500b580c78130404fa00cb08a58302419ba11c48045c0174007a008103ab838f400420fc903ae81d6c031e01b700058001c001e07c700008135c25620d17086b819f409c206e504ad82ca2010301b700588001c0aa20021000581ed4000202f1019e8003c0f8e0899006281e540a3e085d02a58130409ae04f903808418c1b620081029d82044077e0d310410832d4089204190932839cc0a92071902aa80a0c03e608ff00ce808c4046602390130816740fca091b044f8035408c60c6f01f182204008a0041019081bbc0dea0e1b05078138400d20d11003e83354227e06b106d240206031e02f103e38226409820cbf06bd8050c01be097f00658203c16820d83065a84a5c06920ca2801ec0174000e000102a5813e405e2033d0831800f40d1e0029064f40176000e000f03e381e54067a051f042e81ed4000202f1044c813e40ea6074f03a681d540576012a801ec00840016000703da8000405e2033d000781f1c113200c503ca8147c10ba054b02608151c09f21063001e8155400ba08f5040880efc1a62082102d9817f40cb605b505c08335c08920a85072d801b408320b6b0629815241cbe06a5034b825040dca06bf004580204013304e10047c31f4164d008180738061412b2095b04a88020402d5008b807381b94030a051f03e381e540a9a017301908138412b2095b04a8805b40103010900bd805e404c9005d8003800f40aaa071900108002c001e07c703ca80cf40a3e085d00008152c09ae04f9017881c04004e075b03ab81d741f920029071e816cc1702067b08418314c1806019b039f80974128200cb012781b9412be054d027080c82007b000703da8000405e2033d000781f1c1132054b02608151c007a08f5040880efc1a620821066b81a8c150a0419072c400f60042000b00038003c0f8e0795019e8147c10ba000102a58135c09f202f103da8009c0eb6075703ae82dac0052069700c28441c00da0b09089983f3a005303df083480b72004f0cd7020f836d2001f00070000813040a8e04f9017880cf420c6000f014b80f740a6e042101e180b6c08120acd03c3803b2001f000700008152c0982002103da8418c00520551000780a4c052a030908b68327c1cf60e77068f815540131000f8014802c4000e055100008152c0982002102a3813e405e207b5019e81c0420c60a570007816b40bee065503338194c0bea093303108002c036e092d037181c541272003d03a683dc400ba0675040880efc10420a8501808106400f2028307a383d6c20d60221027080f6c1aae0231011a808e405c60ac5089e801a4011602c90160844e401aa0633005c8009c008200490040822641e5a060b0041c2c8414190079832a817dc020e0690802ec418c001e0667000380cf405e20029001e83dc40e9a06af031081c540dc601b700108002c0b5605f50329802c40aa204f900a18017405060f4707ad83c8409c20082802ec418c001e066700108050c000e033d0178800a4007a0f7103a681abc0c4207150371806dc001605ab02fa8194c0b5a00b102a880004098204d7027c81ed40d2207cb04078226400ba007907908047413420083889c8312c0da20c36803cc06dc001600b10380809f401960693057283a4c00de00b4802ec001c0f6a0001017880cf40f960899040781d3409f20a5702608418c0a9a0f2f01f5803b41ed60c1a801ec418c001e0667032a816b40052000700008152c09820547027c80bc40f6a033d064f800f40a76081101df81dd408920d03002e815041a9e0a7306e880e940a7208da802ec1c0420c6000f031081b8c004206670005800a4016201b7064f8001c0aa2033d017881ed40002054b001e8017405061091003483d1c077e053b03cb81c540b5605ad027c8295c044209a1011a808ec09c210970562814cc212a1099063f40176021a0690801ec003c0079) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f904a9808dc09c20e8101928473c09d60519004e818ba0053002903364006600ba000703da8000405e2033d000781f1c113200c503ca8147c10ba054b0260800840a8e04f903808418c007a05510058806dc003205ad02fb819540ca605f5064f82dac1aee068b002081c6405060099089c802d40cea081101df8396c0892069302a480824107e) (ReplayFast.packedGroup 1 0x19c1afc0dca0a81032882dac0cd21063033381ed4113200c502608135c0a8e066f0407839a42562003303318222c0ce200eb07cd809f40412))))
def a18 : List (Nat × Nat) := [(7,0x1c20b40548264082029), (12,0x7083201520990440124082029), (19,0x7883841980c805c02d415209904802181080780248104022008), (20,0xf107083201700a9050026411008703c01c0090018), (25,0x2aa03e01e20e106403041780b805a82a41480a20500270132092045022010e08403e01e40e004802080e006802900c0044014005), (46,0x3841520990440214082029), (60,0xf1070835019a0c105801f00e0054), (62,0x9702b80dc03e01800a801c00b), (64,0x3841900a904c821810807902a8124082029), (65,0x330169c1820bf057828813809204500e804401e), (69,0xf306082f01700b50548290128034), (71,0xfc07c03901a80c105e02e016a0a905202500e8034), (76,0x30416a0a9051028013a099044021c082029), (102,0x52019006802c0124086008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93f032381c14036a002700a780f7c067e112b00238021c0eea09b906988339c140202e506a98141c09ea00370595807a411e604bf07ed821e41b3a03f108fe822e2010f063f0607834fc0d82012107164011e0002064700da8009c194e02bb019f80f7c0bbe105906298166c0b32093f08318190c0c96087f04f9818fc09ea0045016d4009e00020ca7015d80cfc07be079702ef8416418a6063d02cc817b40b36106302e381edc05de0dd705ed81dc4056a09ef0172819041c2e07890157838441afa07ed057f4003e0002064700da81c140c92033f01ef8329c0f2e05df082c8314c0b360599049f82a9c20c60643030b8003c029e0027039c807ec003202f3017780bac008a0da7071c818fc0c8208f3053a80764097e0fdb013b8367c087603f301f380f8c19920025002380af4006a00a30316801be08de03550252400d60e3606e300da81c1400690047865381dd40c9209b9016f80db41fce048702548123408c10025838d81b8c036a0705005580094006b10c705264006620c6000103218185c03f6071b03238053c0dc601b5038280cfc07be05df082c8314c0b360599049f82a9c1d1200210023801bc1d6a003504798430403d200a3005582c440c5a00f9000c400d60002106303218177c20b20c5302cd81664127e06170010807ec0e36014f0371806d4067e03df065382a9c097e0fdb043c82f1407e20641032280dfc022e1183002c802ac1abe0035016e401be00020ca703ba80cfc07be05df082c8314c0b360599049f8418c0c8604b3028881614102603e7043c829cc1666057f01d0819040ad6037f0008803d400cf013100964011e0c8e014f00da81c140b32059b02ef8416418a60aa70360813640aea056d00cd8422c197a064105e283f6a004306e300da81c14067e059902cd8177c20b20c530553818fc1a7e10b90010803e4014606450610818b2004f000103238003c029e061700da81c140c92033f01ef8329c0f2e05df082c8314c0b360599049f82a9c0c7a05ed08318190c0c9604b300468009c05e602ef01758442c0c820045031f8204c0eea03e701da821cc21ba03a3070a80db406de044f01c881f14008e08650241844bc08e60603032280614196d0045832381c14036a02ef02cc8166c0bbe1059062982a9c05e6110b03208053c1c7206e301ef835cc0e7600df07d2801bc022201d906d582c4403920645007e81adc0c9a0b2d0167801a4005300a303164009e0002064b03238003c029e061700da81c140c92033f01ef8177c20b20c5302cd81664127e0ca705538418c0c86002903d281e8c0f6607b703018012c004e03e700228019c14e60873032080dfc211601c100f4802060df601d88033c1b8c036a070501ef800040b32059b02ef8416418a60aa708318190c0a0e00ab0599801a40c820053808980dfa004f000103248192c0966000f01ef8329c20c6064300138019a0053000103248192c0966064700078053c036a0705019f80f7c0bbe105906298166c0b32093f065382a9c20c6064300298019c1026077501f3800a4008a0a7305bb821cc0782064101bf83a8c2115006783238053c036a070502cc8166c0bbe1059062982a9c0c7e0fa50650807a403d6018b01bf834d40c82005d81f682b4a00a7000106538192c011a064902598191c001e014f00da81c14067e03df02ef8416418a6059b02cc824fc154e106303218009c1026077501f3800a405ba0a73002282ddc10e603a101e08190406fe108b06d3807a40df601ab00ec821e4039201c300e083e640f1a07d703268180c009b0afb03c140116029e01b50382816640b3605df082c8314c154e06c1026c815b42116003385998190200530001032480cfc20c60643030b80f7c1d12064b03238003c029e06e300da81c14194e079702ef8416418a6059b02cc824fc154e0507026a802ac0a020b3308638190406fe108b008981bdc00d20087002a807f4061a030a8013c00040c92064b02598191c001e014f030b81b8c036a0705019f80f7c0bbe105906298166c0b32093f065382a9c20c60643031f8037c004202dd001380dfc110a085903208191415a60c2101f6818b41a6a00a308694009e0c7e00df032381cec0d8206490325812cc029e01b50382816640b3605df082c8314c154e063d02f6807a4024e01d90574834d4039203ed032684474081e10eb026980fe4082a101a8010c053c0dc601b503828135401560191060382f940d6210aa8007c00040c2e06e30323806d40e0a0649019f80f7c194e059902cd8177c20b20c530553818f40bda106303218171c0f6e02ef06eb82f6c0ee20abd0744818fc0c8202b501e681cec06fe01e900898045c02ee0fa500ec812fc039201c1030180a84001e01fb0773824340c5a018500c880066184206448007c00040c8201c103018193403860649019f80f7c194e059b02ef8192c011a0837000780b741fce0bcc8007c1b8c0e0a033f01ef81e5c0a0e00ab0034801540616041b020a8014a00031063000380cf40f6a0021026b800040982054b00078006405320293014a80c24052e116d064f8208401020026800cc001c0f6a0001017880cf4001e07c7044c8152c098204f9000c80f740a6e042107ca80f0c16e6104b04ef821ac0ffe076d002a80cb41f1d0019802e8001c0f6a0001017880cf4001e07c7044c803140f2a051f042e8152c0982002102a3813e40e021063000c816840ca205f102f78167c0c9e0667069482dac0132066908f18314c15020941037281afc00520551005883bac0066071902aa80a0c03e6006708238198c10220821072d8112400da067102a482bc40412083f0118809c40472026102a280694034601a10034809ac01aa0cf503328091c048a024900228150c152a08bb030281cf4009a0c508033c07cc0aaa06e503da80cf400ce0be90075801b412c200418584800f60ed60e808019c001c067a02f1027c800040a960019002e834a4005200b102a8800840b42059f000781f1c0f2a051f042e817c4013211e30629800cc1281) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2781dc82d4a001f0001032480cfc07be0ca703cb8177c20b20c5302cd81664127e0aa708318190c0c8e070500da8003c0576002700a7844ac008e0739004381dd41372003701798369c1c7206410479829d403b203b507ed823dc087603f301cd80ecc076200fd000984362006f0001065380aec0f2e10630321816640b3605df082c8314c154e) (ReplayFast.packedGroup 1 0x266000205df082c8314c0b360599049f800440e0600550553818f40bda106303218422c1aba02ef026a8134c150d))))
def a19 : List (Nat × Nat) := [(0,0xe10548264082029), (7,0x3c01c20c806002a413208804301e0092029), (12,0x3e41e00e106403001680a9050026411008603e8124052011), (16,0xf906603201800a9050026411007d038815409204001a80a4022007), (18,0x6402d00fa07102a81400920350148064010007), (19,0x8003c41d80eb074038419e0b0), (20,0x1800b602000e406a029), (25,0x1fa0f9070836019a0c0050018009c040), (26,0xc805a01f40e205502801240700350148050010007), (27,0xf907803841900c005a82a41400990440218092029), (30,0xb80538280132088043815402a005), (32,0x7402e016a0b00548280132088043815402a005), (34,0x3e41e00e1064030014209902a813409204001a80a4022007), (35,0xf907803841900c005a82a413208804301f0092029), (38,0x3fc1dc0da05802bc13c09c049023811402e), (41,0x15502520c804281a00aa050027812405200a), (46,0x8003f41c20d806782800c005d), (51,0xa483380bc050027812808c00e), (55,0x8003fc1f20ee06f02ec16e07e), (64,0xb803c00e206e034014006000d), (67,0x1980c806002400fa06802a81400920400180044010007), (76,0x7083601900c005c02a414e09904301a00a004f02480a402200c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x321089d8117c0c7e0d7d03608050c17ca09ef084580444168a00d58320802f6152a0602801bc192c011a080f025a81c0c0c7a05ed02cd8177c0dc601f50056800dc0c7e03bf03ba844ec07ce0b7703e280dbc017a014d009d8340c19ea0b3b0320402f60c7e018f00db816640b3605df082c8314c154e00c505a08044c0476006901128012c043200998301801161b6e064c801bc02b403ea06e303818063c036e059902cd8177c20b20c5305538050c17ca002107c38044c047603c9003480894009602190301827540c99001380008192c003200110407812d4194e105d03818418c0c86000f00c7806dc0f2e05df082c8314c0b360599049f82a9c0c7a05ed02c08053c09ba0037019d80aec0a4a07cf067380c9406420b2b028d8117c08a601110093802f40c7e0f85069a83664168a001302bc8180c0932085b05bd821d2006f014f032580234101e04b503218063c036e059902cd8177c20b20c5305538185c0dc601f50056800840c7e03bf03ba80f9c16ee0cf501b680dbc1ec20b4103e2809ec1172064c8010c1c0c216a0be4800cc0044101e04b500008329c20ba07b90007806dc0f2e03df019f8162c2162041f084e82d540c7e009903204004620c6000103218003c031e01b70653816640b3605df082c8314c154e0647038280084029e0019000883f4c1f6601e907d4804140c2e02bb0673400460002064700108053c0e0a106303218003c031e01b702ef8416418a6059b02cc824fc194e0aa703258004405e602ef06048442c0c7e064101f38204c076a00c50711809ec050e0d450326400460002064b000c8191c0042014f08318190c001e018f00db8177c20b20c5302cd81664127e0ca7031e817b4008a033b015d81f3c1a2e0ce70595808ec002204b9025583e440c9a0b6b000ec31d40c89001180008192c008a0037040980f9c0bbe105906298166c0b32093f08318190c001e018f00db8191c0042014f065380aec19ce0b2b0088808ec022601e903e78345c0676008d000c81c140f2e0aa7031e817b411620495006a80c940f7e001107c882e2c16d6062d0322833bc15e20fc68008c192c0f9e08b101f380cec0c8e063d02f68166c0bbe027b01438193417620d4b041b822e40c820cf5000880f04003a06fb00ec810dc03820603017b82bfc06b607f5053b403560676070500c7806dc0b32059b02ef8416418a60aa7037180c7c015a00b106bc801a404f6005500278012c0c9a062d019b8032e06ae0602801bc00040bbe105906298166c0b32093f08318190c001e018f00db8191c0042014f065380aec19ce0b2b0093804440c9607cf019d802340032070503cb82a9c0c7a063f06de834d4006e028b013d80fb40642064d022f8114c1afa0d990676827bc153607a107c282d140026112503014011600020ca70325802340032064700108053c0e0a106303218003c031e01b702ef8416418a6059b02cc824fc154e06170371807d4015a0037031f80f9c102600c50089808ec00d20221002780a2c0c5a03390022403160c7e077502cc8166c0bbe1059062982a9c06fe01050023c2f440c81004580008177c20b20c5302cd81664127e000f0010800640c960ca700468185c006e063f032381c140dc601b708318190c029e0aa700568431c03ea018f03cb818f40bda004501ed8191401f20b110089808ec00d20221005880154009e004b013d818b40c06064d01ab82bfc066a10df016181f14106e0a228022c192c102603e7030b807d40c8e059b02ef8460c1d1206fd074d8126404f60287032683674106d0037805681b8c0002064700a781c1420c6064300c7806dc0b32059b02ef8416418a60aa70360836f40e760be50145809ec03d20113011d804440c9a01d90034802c400aa06b100278012c003a062d03018136c0672035705e6829dc066a078d041b400660002064700108053c0e0a000f00db8177c20b20c5302cc8166c20c60643026f80114050208f3071c80bcc006e00188022c003c004204df02c180cfc07be000103238053c0e0a106303218063c036e05df082c8314c0b360599049f8329c154e064b0023812cc0c2e06e300fa802b4218e004502b981dd407ce0813006280bcc1b4e064104398367c06de064d0595809ec1c4500c5830b80f7c16661183032081bdc2115004581ef8191c0e0a018f00db816640b3605df082c8314c154e063f0360836f401be004505f2809ec2239002180008191c0e0a106303218003c031e01b7065381e5c0bbe105906298166c0b32093f0553818f40bda05c703db80bbc1bae0bdb03b882af4056a063f032080f340e76037f00f48044c04760fa500ec80a2c04f6028100e1807040c9a064b0301802340542083705e6800840162061706cc802d60f9e0b068058c1b8c03ea00ad003480894009e0cdf031640086000203df019f8143c1fce02dc8007c0004194e079702ef8416418a6059b02cc824fc154e063d02f68418c0c86064901ef80cfc001e07b9025d8107c2072109d0241801540ffa0815051d841740042112d042f8142c036a002705798190409de0d5e8010c00040c92000f01ef840e4194e0797084e80cfc0976041f0241841740162064b0381817b40c7a07fd040a828ec0f72059b08318190c0c2e01fd023081c6c0fbe07f30010823d4077e056f03ba83f640b0201b500a781ce4073e03a50681815e40ad20397021583f7421e90021800081924001e03df081c8329c0f2e109d019f812ec083e0483082e802c40c96071b08318190c03fa070302f6818f40ffa0815051d801540f7205df082c8314c0b360599049f818fc181e073f00cd8048404ba024f0128835cc04960021090c819320163000102f6818f40ffa0815051d8107c097607b9065382194004e06410058818fc077e077507ec80f9c208900b180008177c20b20c5302cd81664127e0011038181ff400aa041f03dc80cfc07be0aa702f68418c0c8606c100a18037c013201b504f58361c07920427000e80bec02220475004ec36cc0c89009980a181b040131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3106828339c137204ef05a080db400b200a7065d8357c0c5a0641067782a62003301f300c7806dc0b32059b02ef8416418a60aa7030b81b8c015a0f5b05a080af419cd001380008329c0022105d038181ee420c6064300078063c036e079702ef8416418a6059b02cc824fc154e063d02f68192c096a080f000c8004c006e0617019d80aec0f9e) (ReplayFast.packedGroup 0 0x1bc142c0b16014f026e816340502008701df815bc0eea0019019d80aec0a4a))))
def a20 : List (Nat × Nat) := [(7,0x1c20c806002a413208804301e0092029), (8,0x1e00e106403001520990440218092029), (9,0x1c20c806002a413208804301f0092029), (12,0x3e01900c005a02a413208504001f40f20550280124080029), (14,0x5e01f00d606002000fe07903a01a0092040), (16,0xc804801a00b005502681240700290120044010007), (27,0x3c41c20d406403001520a404c824811408804302140fa07903a01c40d005802a81240800300148044010007), (34,0x78838419a0c005781f80e0040), (35,0x3b01b80cd06002300aa04e026012408a040), (76,0x78838419a0c003f01c008002e), (78,0x5201ac0c806001540a004f0248110080008), (88,0x5e02500f807b83000f206802c015408003501800a4010007), (90,0x1fa0fa072838416a07c), (94,0x10007883b01c20cf06001c008002e), (98,0x2900ec06e032018008503401600aa0500260124080029), (101,0x1fe0c005f82dc08002e), (106,0x10007883b01c20c0038013808002e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61f07d38385c04ee02af060c818aa005f0001000780cf405e2070501ef833140026075303aa800640d5a08f903d581ed41d0e0b9b083183a24004600df02e783d8c185a05a3015a82f6c006a00250629819cc073a0059005180b7401ea0e1704b280b440c61002380fd804141f4e011700bb809dc1dce090d033f82efc0c610019847c81eac097a0ab903da83a1c173605db08198359c0b6e0d43015a82f6c01be073b05958314c0f1e068707d3807a41c2e01d9015780724183206a68009c000405e208f903e481bf4067a03df066281ed41d0e0b9b0831826241cf60ca507638375c1d1201fb05be832fc015600df05f14003e0002106303218177c0b360599082c8314c154e000f035781d3414fa06e5000c806dc031e001303dc8047c0e0601210075804440276014300a9819040c7e081101af819340256033b0056807cc04ea010900178008c026e02e7050882c040c5a076d03b28029c171602310034801240c06013d854a810bc144101378320816640b3605df082c8314c0d5e0a7d0372818f40bda0b5d017182dac0eda02c903b2819140c5a0d7505788029c085e0231057c8180a0213059902cd8177c20b20c530357829f40d7e018f00db8039c0dca074d0553844fc12b60b8b0115831d40212062d010681914059203db0696402b6228a064a8016c063c036e01f50056800b4227e01318112804b6043202208095c1afc01ce06e502cc8166c0bbe1059062982a9c0c7a05ed030b807d4015a002d085f8417c0dfa0129889d8192a022300eb0000816640b3605df082c8314c001e06af053e8418c0c860aa7037280064036e018f00098047c0d7e07030073818f40bda0afd075883abc04760111030b800bc00460d25019d82dac195a06450164818b4014e021306a48089404060d708075c000420c6064302cc8166c0bbe1059062982a9c001e06af053e81b94003201b700c78004c023e070301ef80cfc2162063f00a183ac401d606168090c00040b32059b02ef8416418a6000f0357829f420c60643055381b94003201b700c78004c023e06bf038181ee401ce063d02f68142c0b16014f026e82bf41d620eaf066e8044c04760111030b800bc05e60fcd03ca80cec16d60e81032280b240ed602c1031680c2c014e021306a48110c0826041900348089404f6028108e58451a023f059902cd8177c20b20c530357829f401ce063d02f68171c05de0dd70709822441c1e063f032081b140eca013305ba83a04005a011d819d8185a0027106300008190c0032018f00db816640b3605df082c8314c001e06af053e8039c0dca0aa7031e817b40c8e00130382804740d7e014f05ba82bf41d62002f0011807a404760111030b83f4c1a4a033b05b5832b40c960645016481f3c0c5a0d1700538415a023b064702ef8416418a6063d02cc817b40b3605c703db80bbc1bae0bdb031f819040282073b0556807a41f4a01d9013d80466038200fb8813819320033106300008190c0b32059b02ef8416418a6000f0357829f401ce06e503a682a9c0c7a05ed032480f7c067e001303dc812ec083e103902418205401f606bf000c823d420d21215031f82c04079603c901dc8257412be0641060783e2c0c96107f030140066001e0013007d81c0c067e03df0000816640b3605df082c8314c0d5e0a7d037281d34154e106303218142c036a014f026e800640c2e08a707e781dac05e60101858083a6201f7033f01ef800040b8e02ef07fc82e620027033f01ef8418c0002064302cc8166c0bbe105906298003c0d5e0a7d007381b940e9a0aa7031e817b40c8e070500da8004c0d7e014f000c8185c01d6018500c881914059608630580825741a4900eb835f8039c020a128d0059c04441a49001f831f82d640e76001e801bc1afc0242095f06928399a003f063f030b81924067e03df031e817b40c9604b3022b81f3c11f60aa5015f849720033059902cd8177c20b20c530357829f40d7e00e703a683ac4005a018500c882574217606448009c00040c8e01b5038280cfc07be10630321816640b3605df082c8314c001e06af053e8039c0dca074d0553818f40bda05c703db80bbc1bae0bdb031f81904028206c300088185c1cce128d0798836820023073b03618050401ce002d076d83eb412b6011f00ec804a41621000f8000816640b3605df082c8314c154e106303218329c127e07970007806dc031e0011082e81c0c002601f3001b8021c11ea081103ba80064067602bb06988339c01d600fb009d8050c0c820ce3007f8007c016600a70682818b401f30af506914007e00020ca700088417401f6013b03208053401d6106303218177c20b20c5302cd81664127e000f0009800dc003202bb067380cec154e01b700c78021c11ea01f30381818f40bda02210118808bc0476023f008481adc0d6600f90034819140de603db08958007c05e6024d05b5824740a060166807fc06dc0dc600ad0110803f60462023b08b1403ee01d6106300008190c194e05df082c8314c0b360599049f8003c0022105d0009800dc003202bb067380cec154e01b700c78021c077e0811047a807cc0f720b2b011d823fc1f220b8b002c834140c5a02cf0168819141abe0af1032080d7c0c9900eb80008418c0c86059902cd8177c20b20c5305538003c036e018f06538004420ba0013004381dd40f2e093f001b80064057609b901b680cec077e081103dc818f40bda04c3013a820840892064d018083644085609b703018190400960d5f06c9818b405a20c6a800cc000420c6064302cc8166c0bbe1059062982a9c036e018f004380efc102208f5038181ee40c2e06e30056800640276064101af8193404ea0f5b047f80af40462023b06738458a00330001030b802b40dc608f503dc8418c0c86018f00db816640b3605df082c8314c154e00190863809d41f6a064d015e8364419ce0603085682caa010f0d0d031f400de001e106300008190c002601f306538004420ba070300c7806dc0f2e05df082c8314c0b360599049f82a9c006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c1019e80f7c198a04bd038281ed41d0e0b9b000981d4c0eaa001906eb816f40b920f2b02ed8170c16320eb50354821e4166e0b3d045c831dc126205d102ea809dc110600f300f482c420033000f000981d540ea600010178823e40f56033d025e82ae407be0cc5038281ed41d0e0b9b000c800bc0b860595055781874056a0bdb06298037c0f1e) (ReplayFast.packedGroup 1 0x17c07640ab20b10800cc1d541d0e05db0314816dc1a86069905ed8314c059e068701bf818e41fd2011307f24004e001e00010178823e40f92))))
def a21 : List (Nat × Nat) := [(7,0x7083201800a904c8220092029), (8,0x3c01980c804201c40d005502781340920350180090010005), (9,0x3e41e00e106402d015209904402180e206802c01540a00490148090020008), (12,0x7e03841900b4058028814009904b824811008604281f00d005602a81400920300148090020008), (15,0x2980e1066030015209904201e00e205502801100800340120030010005), (17,0x3f01e00e106a03301900c105a02640fa07103401600aa05002481100800350180090028008), (22,0x1f008403f81e40aa04901a80a4022005), (23,0xb805201e00ef064031c15207103601a00aa05002480c0052008), (27,0xa683841b00b805a826411008402a81400880300120044010005), (67,0x3301900c003e81a00b00550248100022008), (86,0x1e20e1066830016a0b004381f00e0040), (89,0x14907082841320500180044018008), (124,0x6d02e016e0b5052027013209704a0248114034), (125,0xc0054828011008703f010005c010), (126,0xbc83200d005802481100700300148090010007), (127,0xf806402000f207402c012408803501800a4010007), (128,0x36017009904b024011008402a81400920300120080022005), (140,0x3001520a0044021c0fc071037813c080010), (142,0x1800b90548264080034), (148,0x3c41c20cd06103001780b005101f00e0040), (150,0x17807c01fc0f207703a01a00b0038), (152,0xbc03e00fe07903a01a00b0038), (158,0x3c41d80e1068033c18c0af05082380e004e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xde900fd802ac01ce0ad7008b8221200130001000780bc40f6a033d05cd8002409820893055c80d841f0207ad037e81e9c0f5607c907bf807ec112205bf02dd83cac0bb203df020f842740906005503fe80cbc05f60d13060c80c4c01460c5f0225809dc00850009800781ed405e20e87019e80004014e001900068295c000605b302fe8196c17020ffa8001c0cf405e2000d052b800040f6a0b9b00018359c00c6000900308017c00b60e87083180f7c097a08f905be80b7411260ab9037e81f040f920ec7041680af40f16075503c1802841bae09ff07b180f34120600df004f801a419220ffa8050c16f40b92058f071d830e4154d009f80018359c0e7206d503aa80bc4001a02dd03c58295c00120f63006f8066c00d20aa7062982abc03f6118308608272c0142012300ba8095c04ee01850465805a404a20c5f078b81c840e8e03d1061a82efc06a202d3076f831140dc2009e8053c1ed41d0e01b50036817940cae05f902d7832440bae0c65034e8314c0ee202b505ed81e5c097a0683018583b2415710019800781ed405e20e87000080cf41736001902f28195c0bf205af064883bd40bae0c65034f81a7418a60771015a82f6c07be04bd03418224c15720e1701bf818940f1e0117037183a24055e0ee70548818d20033000f03da80bc41d0e0001000c8052c02a2014107788022605e2033d01ef812f411f20cc5020582ae4104e0c04800cc1c14001e07b5017883a1c0002033d05cd800640f8e0893047c813140bb205b302fe8196c0bce0b81066b81a8c11e60bdb0629807a406fe0684800cc1c14001e07b5017883a1c0002033d05cd8004c0bb205b302fe8196c0bce0b8103138335c0d460dd703b880ad417b60c5300fd81c6c0cf6068500708385c098a0277055c81a940f1e034d01574004e001e07b5017883a1c0002033d05cd80f7c198a0013037981b8c0b860595030c817a40c520e7b06eb82f6c0c3a0095006f8049c16b1001380078000405e208f903e481f04067a03df0662812f40f6a0e870009806140316001906eb821e400b30c7702ea40066001e07b5017880004067a0b9b038280f7c198a001300c28064405ba08f903e483a1c20c60b7d0763820b40032073903aa803c40f5606fd0034801640b860aaf031180ad417b60c53016980b3c0c3e0095049f83f0c01ea0e1704b2401660e0a0001000780bc411f206fd0009803c40f6a033d05cd80f7c198a018500c880b740f920e87083182df41d8e082d000c81ce400d202bd03aa812f41572078b00c581f04005e0c53079582f6c00b10069835e81ae4119a0c28802cc24fc006a00a3081f80126127e06ab00fd81e0c0daa070501788038404ee0ebf020781f4c0faa004901bf8407c159206888024c066c03f6073900f48045c02ee0127012d80764011201690465809440e960c35039881c3c1c0d002f80fd81ce40f0603df0382830b41e2e00e10167831dc04ee0d1302078317c1dce07d303ea811b403c601170254800bc07b1) (ReplayFast.packedGroup 3 0x133031082244056a068d03c7806d41c6e0c5305538385c001a074d0948400360d1a0705055c81e3c0dc605ab049f80abc18320a910349818cc04ee00a3002782a3c11e50009800780bc40f6a033d00008418c0012000d02608224c06c207a703d581f24112205d901ef83b4c2139000d800481d740e9a075903ad8003c0f6a02f1074380004067a0b9b0006817640b66069d05c081a8c1bae0bdb0382806d418a6067b034282a9c12820141037281b0c18c6001100f58189c1ffa04c50449400360e9a0759000781ed405e20e87000080cf41736106301ef812f411f2089303d681bf40f4e07ab03e081f24248a0ed3077b83b341d8e078305c881d9416fa006d015a800340bb605d702e180a9c0baa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfe90008c0d1c0c21000980008003c05e207b5019e82e6c20c60e870004817dc0caa05ab02f18174c0d1e069106eb82f6c07be04bd047c819d40d020893055c81eac0f92) (ReplayFast.packedGroup 0 0xcc1b8c1a1a018500174002e00160d6703438357c0096))))
def a22 : List (Nat × Nat) := [(1,0x1f20f0070830415209904402180d005502480a4020009), (4,0xe106402a413208803c0124052010), (5,0xfc06703201820bf04301f00d005502480a402c011), (6,0xaa810007c83c01a80ce06082e01600a0047822810c07d03401500a004001a80a401c008), (8,0x1f80c105f82dc0f802e), (9,0xf907803841900b4054826411008603881a00aa05002480a4020008), (12,0xafe10007e03e41e00e106603201840ba05a02a41440a004f027013209704902280fa07103401800aa05002681240780350148050022008), (36,0xaa810007e03c01c20d806a03381980c806082e816809e04e026412408a04302140fa07103401800ac055028013409204402000f006c035014809002800a), (44,0xe106f82e813809204802280ac010), (52,0x6601b00a004401e00c004800b), (68,0x1f20e1068030415209904502200c0040), (80,0x30814409e04e024812008a02480a4020009)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2395 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2395 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2395 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 15, outRef (192+i.val) < 2395 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 207) : outRef (i) < 2395 ∧ newAt (outRef (i)) = (i) := by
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
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 207 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 207 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 207 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 207 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 207 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 207 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 207 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 207 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 207 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 207 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 207 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 207 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 207 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 207 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 207 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 207 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 207 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 207 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 207 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 207 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 207 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 207 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 207 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 207 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 207 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 207 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 207 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 207 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 207 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 207 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 207 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 207 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 207 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 207 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 207 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 207 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 207 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 27, newAt (2368+i.val) < 207 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2395) : newAt (i) < 207 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_19 : i < 1216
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
    · by_cases hp9_14 : i < 896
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
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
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
    · by_cases hp28_33 : i < 2112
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
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7903
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7903 < 207 := by omega
    have rr := routeEq (i-7903) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7903+(i-7903) by omega]
    change Replay.Sat f (wantedMask (i-7903))
    rw [ne]
    exact good _
