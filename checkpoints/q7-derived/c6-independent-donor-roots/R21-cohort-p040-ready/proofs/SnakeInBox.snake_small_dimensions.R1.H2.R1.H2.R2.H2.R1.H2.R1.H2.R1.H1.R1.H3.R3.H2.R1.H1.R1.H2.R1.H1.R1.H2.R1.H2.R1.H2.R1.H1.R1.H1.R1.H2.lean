import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2a6468119e066e2458914189c626189499d18f4621273863f18f86226e749590ba02ea24549130e0885e1f587d5218887707881df07641d81f947fd038c7e003740dc1f70683086c224102c23a06f01b813944e413741b106bc38c0e343840dfc37d0de037702b40a706881a0067419c else 0x24a4ef6252cbc7396dbde6f0dba12ccc83920a48752d80dd93760b5f21cdbce6f09bb36e8078f2bfc7901e70dd33750dd13741bc16e7c49f1280b20128c4ab142c4f72d744f61411b9e31883110c5c3180e38bf10e2cb142c44b540e203872d40b592d701ee07b0b4e07ac1ea2d20aab) else (if page < 3 then 0xd5c39648311f147b50f00e490ef44a91290e4c1fd07f113007ec1fa07e41f844981f6448111f43c810c43dc10b43b90ea041d0e56fa1bdf6f41bc46ed5ba2283ca1035aca2b2860a952a50d2d2748f102750d1a349cf0e3c149d33464f963be492d3da8bed24b0bcb249ce652f28be5 else (if page < 4 then 0x4f907be1f307bf1f113f943f93ec43f50fb4e853801d9d3831d791f31cbc72e47bc74b1d292e047747561d5534347a51e84b712db6ff1bf36e9534544404be12fc4cd132451c44c512d6fedbf26f85ba41130465116124d4931bf16f81bd16f15bb66e8d22547d0346433c3470d2435f else 0x2a9caa22a91487517dc1227113544d2934952a89dc4d4c9d74d409d9513134851dd34e51294904ff12e84b9c9aa26952ee4fdc9a74fc92e451d92ed51888a025ac97c25a920747ed1f84fa89744f9d1f6480097951211ff25cd3e04f7dbf46f21ba74448844211913a44cdc066ff5ba6))) else (if page < 8 then (if page < 6 then 0x6f59bca6ea4da136e4da536d0da8370138755f957555d157755d95b3353535c34fd5b2353135b558cd474d65562352935a564558030b0c6130acc5e4890c2a31692234878c5548755563161220315d21f5585c147035c086ffdbf56f91bc96eedba829cd36c29d0a7d29e0a752a99460 else (if page < 7 then 0x6fe1be76eacfb03efcfb83ed9495599d4936fe96ec3e34f8c3e6d479564dc22707dc1a7005bf76f99bcb6ea8f543d80f5e3d70f59519558259f0f313c88f203cc0f213ca544f3cb14533cad3b439fce7939f8e893a58e7d3a213ff3a3ce7c3a38e8d7079c157039c097001bf66fb1be5 else 0x20497f965197f761985da176c5de63fd902148984260fc52563f98fc63ed83c623588b5fa109b54d90824215635424152e54f90874251532427953758b908958f909654cd63054f1636709dc247085bf96eb14a03f6cfda3f64fd740154b03ffd00352bd0017095c237081c17702dc02)) else (if page < 9 then 0x6419905684587c2e6cb9d31ecc84320cc8231f8c773204c783201a1031fda0d6830b6d6164b722db18582dc5a0f615da0b6159a0a2a18aae2ac197f2ab191865cd91565dd916660187023848e224088e323c08e8262c9832619949262595f6510883220996021fd849657595c6528816 else (if page < 10 then 0x46d51b1490123f6bb123a48e5aca6b25238451985f451585e6b65ad8442580d442180c4439107602910c602510b6021ac7417106c42a500c4039a4a6a11a48402d9aa4035a49692cf7c3e059846629983661da216619989688998266219853b4ced73cdd96865ad9673378cfc33ad907 else 0x664598b664d98c6649af1663d43a65b996d65bd3d94f493cd4f3d3d165559586b4dad26cb1b274de137764b538e649d3926499aed64a9b096491ae864b1b154e459256ba59286c19ae66c713394c993274cbdadf6441ade6b752ac4ab52b26c21acd49952636bf188047291ad46b91af)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x5711a576c815c069495c56961b1d6959b1f55ad58868a158a689da2c6895a2a68980006bdd9c254a9518547551a55115415529545550954c55194a352dd9b252e5b186cfd4ba52d9b1b6d01b17521599f52799a16c2d49f6c3949d6ce5b0a6c35b386d3db0c51b146966399946635af3 else 0x6aadaaa6e197625d7d75c5d79aa26d656f56a716cf5b296c45b1d6c65b89a926de56e16d2db4d6de1a896a1d6806a21a8a6d056826a39b456dd5a8c6d0db8e6e4965659a966d59bda786ce967069f1b3c6db5a7b6cedb8c6975622586961c59116415909648590d64956995be69555bf) else (if page < 14 then 0x250093524c092f21bc86e21a8868203880d1dc476f1d4073f1cec7151c386c51b086c11b006bf1aec6ba1ae46b71ac86af1a5463918b861b14004ff13e84f913c04ef5eb57b56ac17b45ed9ab46d81ab56d85ab76d8db886ad9b625ee9ab86d91b896d95b8a6e597a45e8179e5e7579c else (if page < 15 then 0x31a8c683198c653190c633138c4d312cc4a3120c44310cc3e30e8c3630c8c3130c0c2f308cc21307cc1b3060c14304cc0f3034c0c302cc0a3018c053008c013000bff2ff0bfb2fe4bf82fd8bf52fa8be92f10bc32f04bc02a7ca9d2a70a8a260097f25f896d259496425849452510943 else 0x53a93c54110e3e16dc5b516bc5a5168059c164058e15f860715c85701594563154860614fc6055e004045a5040353984004f103fd0ff12a60fec3f9634c3f7410c3f60fd0e3a0fcd8ce2bcc3ef10206000fad52f489d21c486521748511cf44ed10142210843dc0d4634dcd3431c8c6b))) else (if page < 19 then (if page < 17 then 0x40b502a4099022407d01a405906d4048ec53b10ec03ad8eb53abceae3ab4eaa3a90e2e38ace293858e143844e0d382ce01394cdfa37d0dea3308cc132e4cb832dccb432c4cae328cb802df0b785a90aee5488aec4f58aea2ba52c82ba11c62b9d0662b94e4e2b88ae022bc8a72279695 else (if page < 18 then 0x66c0b902b00aa029420104581f40694064712dc4a711d6f95a3968953494ce5311423508542050653bb4ee93b84ed53b34eb931b4c613164c2d3064c0d28b4a2528749f927549c526c45d117245c1164457d15b455514e5b310c9548d0c743193d743150c343091c9430103540c902f else 0x3240f9837686f636f46f52ef869a2ef4d0f1b2959c3f38dc31218fcc120cb1c11f8b19326047f324cb163264c8d2c740fa2c4c0f92c40ae113d09cd13c499c51ecf9d27749ab3e643ff0fd49db0fb83ed121c47d02ec47811d00b80fe83f10fa83e907c01e307741bb06dc1b5068c19f)) else (if page < 20 then 0x66d58cd668999b633199664dd9325fd17f263b17f0101d8d463458c9632185a613584b610d8415ff57f35fc57bd601d8015fd97ee5f38dde4ea8ddf59312fa4be5598556158f32552603258b6944f55645581557565156749693a649650c443050be42f4e6b2680fc52688e6a3e50c92 else (if page < 21 then 0x6dc59f96af9b666bf9b006d41aff6cc1abd6af1abb6ae999d6a7999c6a59a9568e9923697d922687d9206879a46686d8e163d9aa363c9a0763bda0569818f16979a0469058f068f5a0368dda36680980267d59f467cd904640d96464019a86699901658d950653d99965398a063558d2 else 0x18d33e4d9c4c34ab92b938c809858acfb711a59ee676d2e15a956c133a534b5b084cf5f21885118515862249113bf87b466558a736bca703bf431f3a04659584ccf43b69b336e3db8b6c49b0f6c45b836da9b106df1a3e6901b03685da1a6b91a196b8db736b599e867ed9fa6afdb74))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x5e611c022cd5282e8cb8936ac50e177c6e818c9c455464345588d51b64ecfbb244832b10d90d2592d0642e891bb23d169f41ec7122e40db1178588a45ec35e5da18f823b82b128494981770a49415447b17b981535f50491774fa34184e6c5acd6bc0d48be35b2147d2b08faa47f5888 else 0x4468f3a3f0d45d2c38b0d565c22b08b0adb272c99926600260108127557155542b90bb42e533a4ced52b51d13dc4f757a67125c487119c437101c3f70f1c3b70e1c3770c5c3070bdc2e70b56d04e58d9a0ac05f1596c4ea02fd2d2636c2f444444b7327491a1f24d796368b95413495e) else (if page < 25 then 0x67ac5a8347c8e7171117f68212f05f3d9ec67f0f6133854365d7482320b079e1e645f92398f4f62619e7468d19b3c708df4d485b85ced47e5c6571c56819f70f48acf2b34acb2b28ac92b1cac44910c8510e443110d043710844230584152056c1590558158055015e057c06e01c137a else (if page < 26 then 0x5f911a5463197b416c8f622695e716fc7ad44144523d44f0a3d2d7e3468518440e4b773a505f717208ea5c7d73c285158e297d74358797f523817d153592de13091a944d49fd61e4ea250a13ce52117b168c45d71e5cef1296d06017499fd46008fb5c4d9ed1ed8b8f67a99e257a0d6a else 0xc54ad32ead35823f83b0083430826d4e6054ec36d0dbc3d906e4b3c4cfd79b340d92e2a58e834cb0e77367c8bb4dc954d553d6c022b0ad870f467e0978a76624927623785323ee56b151f1af91eac45f17196a26764abd1e5879a3a5c5f815f519746519ef3b6d0383c593af5861627))) else (if page < 30 then (if page < 28 then 0x5d15260ea436e5cf49e71ee0a821c8ca4463711992a002955f7129a5f246ff46fc48b26e13db4d55a9f2ea8fd035e904b22880cd41191c162dcb2a41297d217405d116f890006ad06506641972fb9814316ca6b2370e54467037203144895f5c468697028b0c406c75f6c0865e65056 else (if page < 29 then 0x5afca51585cba434f91b31e4ca0523b04ce4aa4a0349b978f462c13f073cee93610a250ca02855455c4d66f96990c4d6cb50cd29807d466927ac921463836b29c986d28448ef693969c5cf82a22b54f8609e829f24383a828189f20d70ba95f681c24c795b867c178e28a187a5ac0830 else 0x5998a0b1f206b60d80fb527a06b461f491052456ac28d56c5285885339ccd8727e4bbc40b105f2d0c28d5f4ca2e13582a40d8c41a5d28a08193d87604ecd973174ffa36c85f33670ad6535413a2f3421308dc2c62e355014264e781b3918f26c917c5fb02b609ec8d25c9970812059dc)) else (if page < 31 then 0xef4049216116f5f8132208211be15392d511183ae0f6975560984605a608fa288d8bb0a95209416013829dd69d3461789639905d5c787252e80c882c8d5273a2c7a65060d7855b069e1bb0d90438111d364831267616aa28ec6f029b96af5ab82c5097cd06190c6ee19c555d60ad3c6 else (if page < 32 then 0x5dc074e61bcfd1455c1a74a50d7f3600a5052b43a5633ca7c0a9811a288543d51850375bf40393b214d447502db4ef12d734bc3ec27842b562d91ac406048d2de8126627930e4c3490127f82ca5e94b7b003400164c43c60ee80080ed4010004c020006801900600170058012002c002 else 0x1b9d342323c42e2cb01c43bb811e58180c835843b93d4cefb57242ac43309bb2cec13e20bc83f5884f1249bc13c35894291b3ceeb2cb99d4298ca714294488227425d296129527d5178084070a574942608d47863a8ccc809b0edc22d84ad2bc864a68cd2bc49c931d60010134b01691)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x57f09912640d0a1d9858c1d941c33f058cb63041a44f516f836805e561a045407fca390fa157f255814d58cc3ac0ae43af5c842b7278c39f5ad0a6843453404a845d517a0a133b2413127ec5f641cd8d93c60597467cfe86048d6036b43853448d1517bc5f0176445a5d011c25af4a20 else 0x4a314a91ecd53515817524fa0d98075127449cc16a40f47aa468129c1ec81bd05982b80a40b835bfc1e728099b722e04cb1330f27533d9bf56dc71c4f0977312885d801300474f0d42f39b8c9c32981f745d8e304da07c540d865c2ec58c654f517d22c81c50b4da1362d034d476972f) else (if page < 36 then 0x5f509b026689be1d6c29706f87a35308a3d533567965d4b275d05440008c17259e0ef019e92905f0930142d531c522c5f416509ac4f545923e9cbae1ea484038b42006b05939635c9505f788285f10ca4623858444ac09505b4cc60e883e74a012a2355c595166137f39d9728161c7a8 else (if page < 37 then 0x830abf509d2cb253892352a0b0a1e88e7400956625235179530c28e6204faf27cd72256b87841e451b040206da42dd28f1b606881b5c6d61b8898e1b646db1060cc4192d48a198865e5a2d3334e082e209b88930aa466c199430009d873c00cc00f40b82681cf49ad3e983392478e93 else 0x7855aa04e43800df03d809a46df5af84774f60bef1ba437b45982f81ebce052f5c09f15acc2e0ce8d9118544d95ef85fc45b91b82224b8109202200b307d11f60b7e4f012061684195074d20845802bf10193d300b8896166c5ba1725a595a406554fcd3f44ee548933dc09d012c215))) else (if page < 41 then (if page < 39 then 0x691cb4a0c518774f04694052ce750be87f905bc1a916f106e27a92880a715e1452d175382126b61d482027b4f0b1be97253a442c322b814409182f957e0e9569f416207a49194698afd14f491736b83712bed9712f88c9a22408bc590163a696862c18acdac19407b02220e5a11e56a6 else (if page < 40 then 0x7c29f107c1df377bc1f5a7c49f657ea1f927859df978bde4a7b15dd27725e517729de57781dc57ac1dda78a9e2b73adc5874fdd977659d17732dc6b742dd49744dccc7345cc07579caf7541cc97651c5d73cdc86766dd9d71e1c847561d0f7555d9a73e9cab7221d527154191063078d else 0x8096184833e16d83421b68601fc57f5a1597f65fbe7efe0ca817e1df86de1d985e6178877a0dc8592163857619b84aa03582b21ed87560787f81ff2820e0b5851a04d8516008825e08f7f9a1487f860c783c5f0c7c55eef7d55ef17bc9f527c45f097bb9eeb7cd9faa7c99ef47d29ee1)) else (if page < 42 then 0x87220438395fdf824e11380adfe37fc601285f604c83260708712011820204e82220f27fbe085822617f824a084845e10182da19783560147f6e1ec87021ae872e13783e21ad8381fb784f21af81761f086edfb886ca05e84ea1a5844210d82ea0cc83860cd808a11a7eee0cb7f3e066 else (if page < 43 then 0x81061c6814e11683ee07680f5ffd7f921d47fe606186461907f1e06c815e0217f420677fda01a8241fb482de00a870dfd2822a0207fd5ff07f45fc985f1fb18011ff8802dfec8142144844a087823212e818e082816a0ee824614f7fde02f819203883de193838dfbc872603c80e6062 else 0x21f783ae0ea810a08d8256192826a068825212b80ea099860e17586ae098851e003867e1a281e609685c609b83a60e880fe01580ee08e81021aa))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x1010fc0af0990b300d01202207d04314a12d2ac06405b12c6280fd5e304609203713e06506635f0d80520c75eb0571031395b804503f1063973ad0e402106b0a51220e50f302f01b0a60c305602501f13a07b08c3d427c036273079492070011 else (if page < 2 then 0x3e03819f0051340b51b167706904b23f1ad0f801a0b139b02c0863dc1ef14f0f553e0c10ca0f40cb0950ae0850a40840d30600e32fa1231a60750a713c0e10db07210b0a210c1ab04c07f02d08305009c04009b2750591a91091021041b2054 else 0x6ab0550bf0880f70983d92b612709a38e0f928603b0260191420a13430bc07a04400b02406a0f61b40930a34994ff00a00206e0030963b51952023035a50b84f84732d03bf1321120ad11404d00008d01000e0300350470390740d53d201c01e)) else (if page < 4 then 0x14420311667f3690970821b31bc3910cd00613f1737a173602950e54d0b20325915950bb54e2686264ca06304103c0675720620f01ec5ea0ed05f41c0b005a07139507c3b212602707807e0070870c808e0a00bd0ba02065d0c502e0150ea11f else (if page < 5 then 0x4e0f21330b61191371351af08b13b11c11e19912b52d06d1a709132a12130713d0d61171200dc0480ce0230c92471104f909432610d31b0da0282ef3e90760770e614923606c0810ff0343c023800f0b400c88327801708f0511cb0ab042089 else 0x8a2ab2d902b09d48602a0a80182d20fe05304a0091b53bb18638f1304c706826b25f3b103d1651cd04f33505811539216908009e3930310141f60730fa11305c0490c01180d70c433618d03a00435a013008001181033)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xe1fec2e15951d0a7e150150f0ea03aeaa8808b0c9a6fbb5cddf19682c418a8918e02ec605a02f481081c96171835e98554a20e4008a85a24750954a82d94366bd0f9464ea7e848c else 0x273386ed304aac06cf8ac58b284a9151aa01bd27a61110b29cef657009c503271b7af45e6cdeaf54f18b588d5c108357c40b7092084baf4fd1a4f3b5b69d25430b03aaa1b405c449) else (if page < 3 then 0x5ede990ac7431ef496bd4f0f50a1dbb0e2d71e98d1f7a815eaf5722c03c2a61519495cc9bd55eea4a242d878ba7d270c91e520ae5d7a82b2916089bde600bc661b8c460263e62158 else (if page < 4 then 0x87dbc5c3ebd54568735da98d466094faf4ddbd5e9b57abd306f57abd45026182ede8ad7abd5eaf5262ac6af425a5ca5077a2fdeaf57abd491eb7a3299e44cb11de9894a075e8d14d else 0x798a654579b0283f7a9d5ea727b9ea46f567bd5e86830995eaf57a5bb46f57a2d8525927604d2f535bd5ea774c943f6b68ea8242f520bd5ea385129de8897abd06ef4421010c7f7a))) else (if page < 8 then (if page < 6 then 0xbd5eaf57abd5eaf57abd5eaf57a795eaf57abd5eaf57abd5eab37abd5eac17abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a35deaf57abd0d6277abd5eaf4ffbd2bef57a else (if page < 7 then 0xbd5eaf4f7bd5eaf57abd5ead6a57c104f37a9c5e8e97a285e88b7a9796af57abd5eaf57a3edeaf57abd5ea677abd5e9357abd5eaf57abd5ea917abd5eaf57abd5a6f57abd5ea837a else 0xbd5eaf57abd5eaf57abd54ef57abd5eaf57a365eaf4dcbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eabf7a81deaf57abd5eaf57abd5eaf57a)) else (if page < 9 then 0x3adeaf57abd5eaf50cbd44af57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a7f266f57a else (if page < 10 then 0xbd5eaf406bd5eaf507bd5e88f7a025eaf57abd5eaf57ab25eaf4e6bd5eaf57abd5eaf57ab1deaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a90deaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd2e2f57abd5eaf57abd5eaf433bc5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd2cef57abd5eaf57a)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0xbd5eaf57abd172f57abd5eaf57abd5eaf57a8c5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaef7abd5eaf57abd5c2f493bd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd526bb7abd5eaf57abd5eaf57abd4b6f57abd476f57abd5eaf57abd5eaf57a8ddeaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a95deaf57a4c5eaf57a) else (if page < 14 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5e9f77abd5eaf57abd5eaf57a135eaf57abd516f57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a56deaf57a else (if page < 15 then 0x495eaf57ab55eaf57abd5e9377abd34ac57abd5e8337abd5eaf57abd5eaf57abd5eaf57abd5eaf57a385eaf57a0d5e9a97aab569ed7ab42d6f57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5ea2f7abd5eaf57abd5eaf57abd5eaf46dbd5e9737abd5eaf407bd20af57abd5eaf57abd5eaf57abd5eaf57abd5eaf50d))) else (if page < 19 then (if page < 17 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf4d8bd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else (if page < 18 then 0xbd5eaf57abd5eaf57abd5eaf57a4a5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5e9457abd5eaf57abd00af57abd5eaf57abd5eaf57abd5d2f57abd5eaf57a)) else (if page < 20 then 0x50deaf57abd5ea3e95bd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd392f57ab35eaf57abd5eaf57a else (if page < 21 then 0xbd1a6f57abd5eaf57abd5eaf57abd5eaf57abd5ea637abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd3baf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd37ef57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd39ddb7abd5eaf57abd5eaf57abd5eaf57a))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0xbd5eaf57abd5eaf41ebd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5e92f7abd5eaf57abd5eaf57abd5eaf57abd5e9d37abd5e9d57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a1136ef57abd5eaf57a16deaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a) else (if page < 25 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf42fbd396f57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else (if page < 26 then 0x7e5eaf57abd5eaf57a3c5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5e98b7abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a5fdeaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a))) else (if page < 30 then (if page < 28 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else (if page < 29 then 0xbd5eaf57abd5eaf57abd3c2f57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a)) else (if page < 31 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5e9e37abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else (if page < 32 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a845eaf57a) else (if page < 36 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else (if page < 37 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a))) else (if page < 41 then (if page < 39 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else (if page < 40 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a)) else (if page < 42 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else (if page < 43 then 0xbd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a else 0x17abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57abd5eaf57a))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x508184082021a1030808402342041010804708104042011a103080840338408202100cd08084032011c202100c804608084032011c204101080770808403a0118403a019008e1020808403f8404201f008c1010807c0230807c0320118c8446e413203900cc600b0038010006402c01400446013005801c006402c0140044c81640420199901c808403364042019004cc80840320179900c805c02b0806402e0159904b806402f2e05701b805e5c06e017003d701b805c00f5c032017003ee01900b801e6412a01900aca815406a015aa03500a8016a80d4032015aa01900a8017500c805400ba8074032015a104880840231002800c004001100700300111004801400600110070030011100480140060020008803801910048014006002000880300111e04f007801e780bc01e0078f017804401f3c05e011007cf00f804401f3c02200f003de011007801f481240520098902480a401324052019004c480a402200992029008802648064022009a4032011004c9014802400b4804401200592029004801e900c802400f48044012007c8044012007,0xcb30c840c550c260bf80bc90b9b0b6c0b3e0b100ae20ab40a870a590a2b09fd09d009ba098b092708c3089408650837080807d907ac077d074e071f06f106c3069606670638060a05dc05ae05810554052504c1045d03f9039503660338030902db02ad027f0252022401f501c70198016a013c010f00e100b400860059002c0000) else (0x1c80dc052019f204101c80df901b80d4033c80dc06a0298203901b80d66e1359b84a66e1119b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016ee03f01b805fb80dc066027b701f80dc067dc07e037019fe037019809ff01c80dc02f35097cd42533508ccd42233405a00f007003501900900293405a01d007803801a80c80493405a01d007803501900900293405a01d007803801a8090029d4072035019d980ec06a033e603701a80cfb01b80d40672f094cbc2232e03700f806002f015009801d2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c030017809801d5e06f017803f780bc04e00fde03f017809ff017809c01fbc05e02b007ca4223d20a903480a65006801c00c00520260120022500a801c00c00520260120022500a803400c00520260120022a40d2029004d481a4072029a901c80a4013520690148097480e4052025a903480a404f520290138027480a404e009a901c80a404f520a7014809e9c06e02f013ee02f013801f380a404e007ce037014809f7014809c00f780a404e007dc05e029013f082840c2021,0xdbd0d900d620d350d080cda0cc40cae0c980c340bd00b6c0b3e0b100ae10ab30a860a590a430a2d0a170a01099d093908d508710843081407e607b907a3078d072906c5066105fd0599056a053c050e04e104b3049d046e040a03a60342031302e402b502860258022901fa01cc019d016e013f011200e400b60089005c002f0000)) else (if page < 3 then (0x14806401a00b00500248110011920690248027240d2059024e481a40a2049c902c81440939206902481174812408a009c902c812408b92069024811f240b2049023d9024811c0138e057023801f1c09e047003e3815c09e047ae04f023801f1c092047003e7024811c00f5c092047003e702b812408f3c092047003e7027812408f5c09e049023e48314092045c5026811400b8a0550268116a813408a005c502a812408b940aa049022cd024811400b5409a049022d0426f4109ad0425f41094d0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803001050018008002080f007003001060810407e0218102080fc0437e07f01f80bff80fc05e01fbf03f80fc06ffc07e03700fff01f80dc05ffc08203f017df810407e037fe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80dfc80e4052019b903c8104073e4082039014c101c80a4033e4072035014f20350148067c81040720358203901a80a7c80e406e029,0xc490be50bb60b870b580b290afa0acc0a9d0a6e0a3f0a1109e209b309840956092708f908cb089d086f0841081307e407b507860758072906fb06cd069f06890673065d06470631061b05b7055304ef048b042703f803c9039a036c033d030f02e102b302840256022801fa01cc019e01700141011300e500b7008a005c002e0000) else (if page < 4 then (0x3081740b2055aa03500b805802a8148088014aa03500e805c02c01540a4014aa03500e805802a8148088014aa03500e805c02c0154088014d503a81740abd40ba055022ea81d40b2055ea05902a8117a81540a6045ea05902a814e040e2061028e881c40a2011d103881840a3c40c2051008e881c40a2049e2051024804708144092011e206102881278814409a011c20510268047881840a204de205102681278814409e011c20510278047881840a204fe205102781270814409e049e205102781370814409e04da785269e141a78447881bc0a204fa703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede05f027803f7817c09e047be04f025811e9a149a685069a135a68446980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d02200335813c09a04bb604f026812e92141a484d69212fa484a692119a48447a4192069024e883240a2049a401a00b00500248118088008a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008,0xde60db80d540cf00c8c0c280bf90bcb0b9c0b6e0b400b120ae30ab40a850a570a2809fa09cc099e09700942091408e608b8088a085c082e080007d207a4078e07780762073406d0066c060805a40540051204e404b604a0048a0474045e03fa03960332030402d602c002aa0294027e02680252022301f40190012c00c800640000) else (0x4081840be021c205f02c80870817c0ba02181030817c0bb840be05d02cd7c2a75e06f01f80be05a02b013803dbe07f02f813f7c0be057027ff02f815c09fbe07f030817ff81840be01fdf030817c09f840be04f00fff030817c09f840be05700fff030817c0af840be057027ff030817c0b7840be05b027e102f816c0afc20dd0308177740fa05d02aee81740aa04dfa05d02a8137e81840ba01dc205d0268077e81840ba04ddd03081740ab840ba05500efd03081740ab840ba055026fd03081740b7840ba05b026f083640c2059ac03600f005902b0150090018f20590248067c81840b2019c20590248067c81840b2049d902c8154093e40b2055024ec81840b2055c205902a8067c81840b2055c205902a8127c81640ae049c205902b8067c81840b2057c205902b8126c815c0aa019f205902b8157081640ae055ab8506ae129ab8446ac0d603b01780b0057029011aac0d603b01600ae052023005aac0d603b01780b0057023005bb817c0ae047be057029811eaa14daa8526aa111,0xbf30bc40b960b680b390b0b0af50a910a620a330a0509d609a80979094b091d08ef08c1089308650837080907da07ab077c074e072006f206c4069506670639060b05dd05af0580051c04ee04c0049204640435040703d803aa037c034e032002f202c402960268023a020c01f601e001ca01660102009e00700042002c00160000)))) else (if page < 8 then (if page < 6 then (0x171097dc425371088dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187881c40d2031f103881a40a3e208103881a7c40e206d034c081c40da069f103881bc0d30207103781a7c41de071037f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fef03881bc0cfc40de067017f1037819c09ffc0e206f033f103781ac05fc40de06b027ff03881bc0d7e20e903881a7a40d2049014f481e40d2029f206902480a7a40e2069014f481c40d2049e206902480a7c81c40d2029f20710348127c81a40ca049e206903280a7881a40ca049f20710348197c81a40ce029f20690338127881a40ce029e20690338127c81c40d2067b08556c214fb08536c2149b08506c2135b084a6c2119b08446c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083840c205d010f081840ba059,0xcc50caf0c990c830c1f0bbb0b570af30a8f0a600a310a0209d309a409750946091708e808b9088b085c082e080007d107a307750747071906eb06bd068e065f0630060205d305a405760548051a04ec04be049004620434040603d803aa037c03660350033a0324030e02f802e202cc02b6025201ee018a012600c2005e002f0000) else (if page < 7 then (0x2fa141be84d6fa111be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e81d40bbfa07d03d81d7e81ec0ea05dbd8517f41f607d03dde81f407e03e01ec0e406a01d5e81f407e03d81c80d405a01d7f03e81ec077fc0fa07b02dff03e81ec0d7790b8de42c3790abde4293790a0de426b79094de42237804001e40ec07403401600717807c02000f207603a01a00717807c02000f207603a01600717807c02000f207603401600717807c02000f20740340160071f207903a8167e40f2075034fc83dc0f2077f703f81dc06ffc0ee05701bf7039815c06fee07903b80dfc81dc0ae037f207703380dfc81dc0ce057fe07903b80dff81e40ee057f207703980dee80f403e01e00ea0720320153d40ea05501af5032815406bf40ea05501afd03a819406bea07903a80d7c81d40aa035f207503280d7c81d40ca055fa07903a80d7a81cc0aa035fa07503980d7c81d40e6035b88586e2155b8853ee214db88526e2141b884dee2135,0xc320c1c0c060bf00b8c0b280ac40a600a310a0209d409be098f092b08c70899086b083d0827081107fb07e507cf07b907a3078d072906c5066105fd0599056a053b050c04dd04af04810452042403f603c8039a036c033e02da02ab027d024f022101f201c401960168013a010c00de00b0009a0084006e00580042002c00160000) else (0x9904a821402baa09904a82175413a09904ace826412a085d0058028012208e0460222c01400910470230110010d0058024411c08c0440043401600a00488230110010d1067824411f9e0af04f823ebc11e087007e782bc11e087af04f823c10f5e091047803f3c15e091047e7827c12208faf04f824411f5e091047821f24152099044d48264122089a904c822410b0104081c40830104081c40c3020710308106040f2061020c04102079038c081e40e20418103c81c40c30104081f40c30207d0308106040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418082040fe0718103f81c40830207f0388186040fe079038c081fc0fa0618103f81f40e37f0bedfc2e37f0b0dfc2837f088df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f81fc0de03fff03f81bc0bffc0de05f01fff03b81bc07ffc0f606f02fc081fc0be03fbe85e6fa171be8586fa155be8536fa149,0xc540c250bf60bc70b980b420aec0a960a400a1109e209b309840955092608f708c80899086a083b080c07dd07ad077d074e071f06ef06c0069106610632060305d405a505760547051804e804b9048a045b042c03fd03e703d103bb03a5038f032b02c7026301ff019b016c013d010f00e100b30084006e00580042002c00160000))) else (if page < 9 then (0x17e0af053823ebc1560a7047df82bc1560a7e805c02c01520a60520223a01600a90530290110028e805c02c01520a404400a3a4152089014f482e4152029e905882a4053720b105480a7a41520a5014d48294112029e9054829c053520a704480a6e41520a7014f482e41520a7b1054829c053d20b1054829ee41620a9053d7829c10e027e7057829c10f6e0af053809ea414e087013f382a414e087b7054829c04fce0b7054829edc1520a7043f382bc1520a7af054829c10f6e0af054829f801800a104f0270120020e10508244043c20a104c8087841820a104cd08264122021e10508264123c20a104e82668413a099048f0828413e099a104f8264123c20d90508267601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033720990448066e413209500cec8284132095b904c825c033b20a104c825f6413209704aeb826412e017b704c825c02fae0b704c825e6412e08700beb826412e087d704f826412f6e09f04c825ee416a09904ada826412a015,0xd6d0d3e0d0f0ce00c8a0c340bde0baf0b800b510b220af30ac40a950a660a370a0809d909aa097b094c091d08ee08bf089008610832080307d407a50776072006f106c2069306640635060605d705a80579054a04f4049e044803f2039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 10 then (0xe806c03401920c60440123a01b00d00648310110048e90688324093b20d10648127a41b20d1064ec832418a049d10648314093d20d10648317641a20c9062e4831c18a049d7067831c08fce0c9063821f5c1920c7023eb832418e087e7067832418fae0cf064831f5418a085022f2835418a085cd062821408bca0cd06282175419a0c5022e4831410a045e5064831410baa0c90628117541920c5042e6832418a045cd064831410baa0cd06483170417c0bc05c02c014004080030417c0bc05c02c0081820bf05c8107fc17e0af01fff82fc16e03fff05f82dc15ffe0bf05d82defc1760b7057e082fc15e03fc105f82bc13f820bf05b80ff0417e0b7057e082fc1760aff905c8264073f20b905480e7e41720a904cfc8304172099c105c82a4133f20b905a8267e41720b5054e082e416a099f905c82dc133f20b905b82a6e416e0a904ce082e416e099b905b82d4133ec0b805b82c814c09601b7b02f81700b7053025806dee0b705380dfdc16e0a704bfb82fc16e097bf05b829c12f7c0b005782a814c08e0177702f81600af055029805ddc0be05802bc15408e0177782bc14e08f,0xd200cca0c740c450c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae0758070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299024301ed01be018f0160013100db0085002f0000) else (0x1f20d906a8267641aa0c904cfc83641ae099d906b8324133c20d906b8267841b20d7064ec835c1aa099f606f03601ae0c604b015bdc1ae0c704bef835c18e097f706b834c12fe80dc06c03541a40c402a7a03701b00d506902500a9e80d806a834818809402a7a03701aa0d206202500a9e80dc06c035418809402a7a835418a095f506e835412bea0dd06a8317741b20d5062ed835c1aa0d38083c41c20d1f0070034419c0cc0480143c01c00d10670320120050f10708344123a20c90488147c41a20c9048f08344192051e10688324123e20e10688327c41a20cd048f883841a20cdd10668324123e20d10668327c41a20cf048f883841a20cfd106783240a3a20cf0648247841a20cf064e8833c19a091f1068833c19ba20cf0668327fc1de0df067f703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c18c08e02777837c19e0c7df067832c11fde0cf065831f7c19e0cb063f6034019a0ca0620230099d80dc066832818808c0267603701a00cd0620230099da0dd06883377419a0cb062ed833c19604bdb066832c097d60db066832fa01b00d00648318188088e806c03401920c60620123601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048,0xecd0e9e0e6f0e400e110de20db30d840d2e0cff0cd00ca10c4b0bf50b9f0b490af30ac40a950a660a370a0809d80982092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af0559050304ad0457042803f903ca039b034502ef0299026a023b020c01dd01ae0158010200ac00560000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x7f83bc1d606fff07783ac15ffe0ef075833fc41de0cf037f883bc19e0afff07883bc0dffe0f107782bfc41de0e7067f883bc1d60aff107783ac19ff00e907303901900a8034748324152069f90748324153e20e906481a7c41d20c9054fc83c41d20a9e90728324153f20e907282a7a41ce0c9054fc83a41ce0a9f9074839c1930007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b00d00500182000e106e03601a00a00304041c20a1030f083441420618083841b2061e106c83440c3c20dd0508186020e106e8187841ba0d1030f0037c1b40d606702780bdfe0df067817ffc1be0cf04fff837c1ae05fff06f835c19ffe0df06d835ffc1c20df02ff0837c19e05fff070837c19ffe0e106f835f841be0d7067fe03801ba0da06602700b9fa0dd0668277f41ba0d502efe83741aa09dfd06e835419bfa0e106e8177f41c20dd066f083741aa05dfd07083741abc20dd06a8337f41ba0db066fe83741b60d5fd07083741b7c20dd06d8337e41b209902cec8324132059f906c8324133f20e106c8267841b20c904cfc83841b20c9,0xcff0cd00ca10c720c430c140be50bb60b870b580b290ad30aa40a750a460a1709e809b9098a095b092c08fd08a6084f07f907a2074b071b06ec06bc068d065e062e05ff05a9057a054b051c04ed04be048f04600431040203d3037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xff07b83bc17ffe0fb06f82fe020ff07b83be000fd07d03d01d80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e4041fa0dd05efe83ec1ea0ddff07e83ec0f7fe0fd07d82ee000f907b03d01d00d803c4001f20f607a03a0170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41d20798083e41ea0b98083e41ea0e9f907b83a40f3f20f70748367e41ee0f506cfc83dc1ea0e9ff07b835c16fee0f306b82dfe41ee0d703bfc83dc1ae0b7f907b839c16ff20f7073835ffc1f20f703bff83e41ee0b7ff07c83dc1affe0f907b839fe41ee0f305bfc83dc1e60d7ff07c83dc1e70107e83e41ebf80f507903901a80b403a7c83d416a075f907a83540ebf20f507281d7e41ea0e505afc83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5fd07a83cc16bf20f50798357f41f20f5079c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ec07403401600708083c41a2071f107483440e3e20ed06881c6020f107681c7c41de0d1038c041e20ef038ff03c01de0ea07303380ddfe0ef05781bffc1de0e7057f783ac19e06f,0xe1c0ded0dbe0d8e0d370ce00c8a0c330c030bd40ba50b760b1f0ac80a720a1b09c4099409640934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e5058f05600531050204d304a404750446041703e803b9038a035b030402ad0257020001d001a101720142011300e3008d005e002f0000)) else (if page < 14 then (0x1e20a904c81c4052019c9054826409202900ce082a41320410148066fc15209901f80a4033f20a904b81e4052017f1054825c0e202900be482a412e049014805f0415209702080a402ff20e104a81e40c2015f107082540e206100afc83841220790308047c41c20910388184023c20cd048818409a011f106482440e2049008f0832412206102480478418a0910308114023e20c104881c40820118082a41220810148047e415209103c80a4023ea0a904881d4052011f105482440e2029008f782a412206f01480473c15209102780a40239a0a90488134052011c90548244092029008e382a412204701480470415209102080a40237e0a904880fc052011af054824405e029008f0826412206100c8046a413209101480640235209704880a402e011f9054823c0f2029007f882a411e071014803f2415208f02480a401f820a9047810405200fe104c823c0c2019007d4826411e02900c803e020fe07e03c01c00c00404041e20e1040c041e20e1060c041f20c1040c041f20e1040c041f20f1060c041f20f1070c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fa0f9078c041fe0f1060c041fe0f1070c041fe0f9040c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07e,0x10a11058100f0fc60f7d0f340eeb0ea20e590e100dc70d7e0d350cec0ca30c5a0c110bc80b7e0b350aec0aa30a5a0a1109c8097f093608ed08a4085b081207c90780073706ee06a5065c061305ca05730543051304e304b304830453042303f303c3039303630333030302d302a302730243021301e301b3015c010500ae00570000) else (if page < 15 then (0xfd07882a40fa071014fc83c415207903880a7dc1e20a903b81c4053ea0f105481d40e2029fd07782a40fa06f014fc83bc15207903780a7e41be0a903c817c053e20df05481c40be029f906e82a40f205d014f8837415207102e80a7c41ae0a9038815c053e20d505481c40aa029f106982a40e2053014fa833415207502680a75419a0a902a8134053e20cb05481c4096029f906482a40f2049014fb832415207702480a7d41920a903a8124053e20c905481c4092029d506482a40aa049014e9832415205302480a7341920a90268124053f20c705481e408e029f106382a40e2047014fc831415207902280a7c418a0a90388114053fa0c105481f4082029f906082a40f2041014fb830415207702080a7d41820a903a8104053e20c105481c4082029dd06082a40ba041014ec830415205902080a7441820a902881040539a0c10548134082029cb06082a4096041014e4830415204902080a71c1820a902381040538a0c10548114082029f905f82a40f203f014f882fc15207101f80a72c17e0a902580fc053920bf054812407e029f105b82a40e2037014f782dc15206f01b80a7e41660a903c80cc053e20b305481c4066029cd05982a409a033014e482cc15204901980a7e41920a103c8124043a60c9050814c092021cb0648284096049010f882a41420710148087e41c209903c8184033ea0e104c81d40c2019f107082640e206100cf0832413206102480678418e099030811c033c20c504c818408a019e106082640c204100cfe82a413207d0148067ec15209903d80a4033f20a904c81e4052019,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x70024c0c1a809302a60024c0816809301a7f02400fc010fc04801f0021f009003c0043801200600086b02400ac010d404801500219c09002700433012004c008640240090010c3048004240086010c004801000216c09001b0042d012003400857024005c010a3048004240046010930480043f811607efc03e002fe0116078f803c002f80116060e0030002f50116054d402a002f3809c00bcc04581333009800bc8024002f0c1170c0178008b0206001000176c036005da022c06968034005d1822e2c0471802e4c0172008b008480040017f20f107081e40e2061f707883240ee071024fd838419207b0308127c41c20c90388184093e20df06481c40be049f106e83240e205d024fc832c1920790258127c41c20c7038818408fe20e106281c40c2045fd07083040fa061020fa83841820750308107c41c20b90388184073e20e105781c40c202fe106282bc0c2045017f0830415e06102080bffc1f20a903f81e4053fe0f105481fc0e2029,0xb6f0b4d0b2b0b090ae70ab80a890a5a0a2b09fc09cd099e096f0940091e08fc08cd089e086f0840081e07fc07da07b80796077407520730070e06ec06ca06a8068606640642062d061905f705d505b30591056f055a05450532051d04fb04d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 19 then (if page < 17 then (0x7803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c002401030c180040c00218103f816c07e01b7e02d80f8036f805b01e006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b6002d8080036fe05a01f8069f80b403e00d3e016807801a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069860b401a5a010c069800b402000d2d816803601a7e02b80f802ef805701e005dc00ae03000bb5815c0560176a02b80a802ece057013805d900ae02400bb0015c0400175a02b806802ef805401e0051a80a802a00a3001500400147c028c0f1f0078011f0028c0c1c0060011ea028c0a9a8054011e70138047980a3026660130047900a3024640120047800a3020600100047680a301a5a00d00475c02e011fc02600f0018d404c0150031800980200063e0126078,0xaaf0a800a510a2209f309c4099509660944092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a5058305610532050304d404a504760447041803e903ba038b035c032d02fe02cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af0080005100220000) else (if page < 18 then (0x7802400f5006801650048016a009002e802400b0e00785002c3003d801f8017811bbf771b6f621ac7f81f807e03e7f03e00fc078fc07c01f00f1fc0e003f0183f01c007c0307c03800f0060fe06b01f80adf80d603e015be01ac07802b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123801900600246b03200ac048d406401500919c0c802701233019004c0247c030c0f1f0078021f0030c0c1c0060021eb0158087a80c302a6a01500879c04e021e60130087900c3024640120087fc0c003f0103f018007c0207c03000f0040,0xa0f09f109d209b2099309750960094b09370926091608fe08e608ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf029002610232020301e101bf019d017b01590137011500f300d100af008d005e002f0000) else (0xec06602bf603f01dfe03b019f101880478810406304062011e2031014e2029008c101880a7880c405f880bc023da06dbd01ed880c768037680f7d006ed012ca00df404bb405758037d015d6025ab015eb01780ae9404ba809400b94052025a404a005d4052025cc0477c03e00ffc04201f8403e00ff404201ddb02ddd80ee7c03f3a01db603bb600bec0176c03ff005f40171a00d9a01d006cd00680166804401bd0088036200d002cb005d600bf005e802e3809c00f1c02e0079c02e0078e00f003ce00f003dc01e0078e009003dc012007,0x6900670064f062f060e05ed05cc05ab058b056a05490529051404ff04ea04d604c204af049b048804750461044e043b0428041303f203dd03bd039c037c035c03490328030802e802c802b3029e028902740260024c023902250213020101ec01cb01aa0189016a014b013701240113010200e100c000a0007f005f0040001f0000))) else (if page < 20 then (0x6d827e7c117b609dbb04ece822e7c13ba609395049e6823410b3a08d042e6824411b2208d042c5802f2c1175608b8f045c6822f1c14e087c704b821e9c12e087c7047821e9c11e087c504a82171411a08595046821708144092045021810986085a3042c982162c10b0e085e6053019fb039814fa81cc067dc0ea073fa06d026f10368137e81c40dbc40da065e206d035eb02580afd81ac097bc0d602bde067013ef033811fb81bc0cfbc0d2067ea069032f581af9c0cf7c0b604bbe05b029dd02d812e9810e5810e3810e2810fe80f406be80d403bf408203d8203d00ec101e80d6080f4077ec07602b,0x74f073a0725071006fb06e606d106bc06a7068506630641061f060a05f505e005cb05b6059405720550052e050c04ea04c804a6045d04480433041e040903f403d303b203910370034f032e030d02ec02cb02aa0289026802470226020501e401c301ae01990178015701360122010e00fa00e600c500a500840063004200210000) else (if page < 21 then (0x75839f94147ca0c3e7072ed834c197be0db065fd83741b7ba0db065ee836c1a7a60c3cb061e3830f14187fa0bd04efe830417b820bd04efe82f4177820bd05ddf82ec157e20b1048f88304163820b1048f882c4153620a9048e082c4153e20b1057d882bc153d80bc05802a814808ced046f682f6f411bda0a5a5046de8297b41636208dbd058d88297b41575608dbd055d58297ac15e0abbb05782af941520a5a90528216ac1474e0a3a5051ef827c11f7e09f047df827c12f3e097047ef828413f7e0a104fd0827c11f4209f04bee827412b7a09d04aee828413b4209d04aed02e813c09c049022b6c1177608b,0x76f075a07450730071b06f906d706b506930671065c06470632061d05fb05d905b7059505730551052f050d04eb04c904a704850463044103f803e303ce03b903a4038f037a03650350033b0326031102fc02e702d202b0028e026c024a02350220020b01e901c701a501830161013f011d00fb00d900b700950073002a00150000) else (0xd506682901280880428012c00e004001840b805702a814009f6007002000c205e02e015c0aa050a703380dc06102b814009e04600776037019e0cd0620230099d80dc066832819208c0267a02f01700b504c8214069100480140060020008802000b0007883b81d00d00385c41f808003e81e80d805c01e5301920c504281b00b80550280134019fa0f907a83a81cc0c20517c83d41d40e606102d4145c0090038814409b0007c83a01ce0d805c029c0f10007f83e41d00d806b82e00f1dc0be057829811c02ee606b033818e0c2043015c09f0007f83e41e80d806b82e00f14e077831c0dc05e02b814009e00ec2051027c1320970490228109840a204c824812208a044d301d00d8064831811006c02e01540a004d0240033c01d00e006c03381920c604802200a0048c906102881320920450226c00e004001840aa05002680800337e07f03dc10007f037017807c0379a02d00e803801a80c8029fe0fd07d828c13c09cff07e83ec13c09c049022ae00f004001fc0e206b02800c2c00e004001840bc0550280082fc0fe04001fc0f406102b80f806fe00a804001c40d806802800e00600290120023f01ea0f2072035016805501ac4012004f02680bc0400118003c41d00e106682c00e1dc0da05f02c015e0a604f027012402ef606b82e016e0b2053026406dee0f3069fd83dc1e7ee0f5079fe83b419bda0e5066f883b419bfa0f1076f883b41cbda0eb066f883b41d7d60cb055fd83ac157f60eb065f3831c14fee0e7053fb839c18fde0e7053f7839c18fee0ef073fa839418be40ea07303901840a2f3051f3828f9c187e60e7,0x1288123211c1115010df108910330fdd0f790f2f0ecb0e4d0df70da10d650d010c9d0c540bf10b8d0b1c0ab90a6309be093408de086d07fc07a5075c070606a2063e05cd053604d3047c042503a803450323030102df02bd029b027902570235021301f101cf01ad018b016901470125010300e100bf009d0054003f002a00150000)))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then (0x4001fe0fa07c83b81ae0be03f7c83a019e0cd06483081440990490228091b00c706102e01440a004c82481140880420063fc1f20e106e03601a00cf0307c832416a0b00548220051d00af05482901100870145c01e008003e81c40d005001848823c09e043007f8832414009104602200217007802000e206c0340124060011a0030010004101e00e0032011d60689ff07083701b00d005001825206802c01400920460220022000f1074034017a070ff07c83841bc0d806802800c1c20cd05e028013a094be03e41ea0d504001f40d805c01e5801c008003e81840aa0500100066500a801c00dc06a03001780a40114d03600f006002a0120032980cc02e014009a04a02274307901cbe41e20c105e02e0140040e805c02a414c0880147883a01b00d50668324110048d806b830417009f04c82200310007c83d81d00c906082640f17c07e01f40f206c02e01540834c06601b00b804d0248110023d00c205c02bc1520a204902281100289783c010007103701b00a0030d006782bc12208c0440043241840a90510248114089e806c033c19a0c904402140912906401a00b005002481180110007e83e81e80dc03e6f02f814009f04b023b6016a0a004c8258110018bc8300120080028010407002000880238018008003081700b005002080f00700300106e835418607d02ee182c014008e046022002140060020008203e01c0083e41e20c105f02a4140040f1068030c02200dd0061828011c08800863029812c08e044021fe01e008003c81d80e807103601a00a00380184001820b50580280132040f1070826412208c0440042f80fc04001f40e805c02680f3f41f20c105c02c01400408003041700b005000f406bfe0f907a03c41d00b805b81e2000ff07c839c1b00c905c01e2900c8034015c0a00490220023f01c80dc053f20f607a03c41b00b803c5f01f808003e81e80e805c8781c80d406603201080457c07e02000fa07a0360154079c80d4064031418408402a8127081520a204c8248114089,0x170b16a7161d1586152314cd1477141313d71381131012ac1294123e11da1190112d10e4107310020f910f3a0ee30ebe0e680e1f0dbc0d590cf50c910c2d0bb00b4c0af60aa00a3d09d9098f094608f0087207db079f074906f2069c0660061705ce053704e0048a042603d00379031602b2024e022101cb0174011d00b900560000) else (0x10287c20c602377038d05e02e0078038ee071e0bc01e45e21a83600b19f0c54148024cf06260a401249b07601b31404b023811808800b0038018008c4811c08c0440038018008ba05a7051008ae916a413c01eb5458104e0072d415fc13801cafc08a04302100140060025540450210014004aa808a043002800dd08e2e0ea07301a80cdc58dda0e403268a32f832018404802168a3308308085a20cbe0c20216b2344833809da2c19c04edde0e00306db06d016b6d1ac41a8054d660d402a76b07f01fb761b176d1acf591a2f2f18df1b183f1a183707174f061746d315fe4d117fe01dcf1c367e306cbb30cff6419ef6b07c01e3781b40d806b835018c0c204b02480ac052f007001fc0e206c03081700b005002780c300120080036814008203801000440119e0c905782801220880084001f20e8070835417007803aea033815c054008803e3009802c00e006a02000c804400bb80d006181337016a0a004e82641191804c015c09203801b8064028008a703380dc05d02d814009e0469702b80dc03701800bc05400ec105f82d006c0340174d016809503a00f00700350120066a80d403e81d00b00550268124029f00f004001e40e807103601a00b005001c00c3f41aa0a004e8250119d00b80548234110028f907883041780a004c8102c00e004001f40c20500268124082019,0xf810f4f0f040ed30ea10e700e3f0e1a0da80d500d1e0cec0cba0c880c2f0bf00bb10b650b330ae70ab50a830a510a2c0a0709e209b0098b0966094e0936091e090608ee08d608be08a6088e0876085f08480831081a080307de075406ca064d05f70593054a04d904aa046103f0038c032802df026e01fd0166011d00d4007e0000)) else (if page < 25 then (0x1fe0f907b83a81c80c20514001e20e806802c014009104401c00217e07f02000fe076037017806e02fd705c028013209404400635816c09e04b824010c010d606402d812e08f0430123d81dc0e8073831814dfa0f406c0354188094030817409b880a404a0230110085ff07903c41de0e4061028bd01d80e80728310149f00c005c82d015e0a704380e3fc1600af055029811c02eff06c035c1a40c604b015bfc1fa0f4076037017807ce005b02000ec06102f01700b005001f00e006e02600b5e416c07601f00e006e02600b58416807401e00e006a02400a7c02d010007903a01a00b003c01c00d4048014ed06802801220880086c02dc14009904a02200317807c02000fe07903401840ae038fd07d83981c80c205102781380920457e83ec1cc0e406d8308145d00d7068033c19209904401235c1a00cf06483101320880245f81fc08003f81e40dc05e02080df601400990498220031fc0d6030817c09f200860420042000fd07783b01cc0e406e03081780a203e4001fa0f407603801a80cc05e02700f805cff07e83c41aa0bc04f027012408a03e7f83f41e80f105e027813809204501f3f81de0e506702b80ddfe0fd05f02ec1475407203501980c804201d00b80560220055ec0e406a0330190084022ba81c80d406603201080455903901a80cc064021008aa607203501980c804201152c0e406a0330190084022a281c80d406603201080451703901a80cc064021008a9a0da03d01780b805b029012a920ba03d00f807803b01900aafa06c01e00c00540240064440d803c01800a804800ca081b007803001500900197103600f006002a01200328209c02e00f004001d00a0032e209c02e00f004001d00a0032fa086023009802c00e004001e22086023009802c00e004001e9e086023009802c00e004001e92086023009802c00e004001e6a086023009802c00e004001e82086023009802c00e004001e52086023009802c00e004001ec2086023009802c00e004001ee2086023009802c00e004001e22084022009002800c004001652084022009002800c00400161a102c1a0050,0x181517bf174116d0167a162415ce1585151514cc1476142d13ca1374131e12c8121711b3114f10b8106f10190fa80f2b0ed50e720e0f0d9e0d550d190cea0c5f0bd40b570ada0a910a5509cb0974091d08c6086f081807c1076a070606a2064b05f4059d054604e2047e041a03b6035202ee028a022601c2015e00fa009600320000) else (if page < 26 then (0x1da0d50648264110085f1074035c19e0c904c8220091e20e806c033c1920880438123fc1fa0c105e02dc1600a004cff83f41820af05001035c1920b7054828013208800c7c03541920c0050026412208804280e0031fa0f1074038419209103878832414009104402140213405a01f40f203801a80a4029aa0a404c8230110085022d3019807d030813c09a0440065e01f008003c81d00d005701c7f83b81600af055029808203f01bde01f008003e81e40d006102a80e3341920b504c822010bd00d506803341920990440123a01ae0d0064826411008702473035819c0c70600214081d00c005c02981100400147e83701b00d506903100f207501ae802f41400910440043981ac0ce063824010c010d706a82e016e09904a02200310007f83f41e80f106a827813809204501f2000fd07c83d41de0ec07303701840bc05101f38018008003081780b805002080f00700300107f83e81d80eb06502bc0d56007002000fe06102b815409a0208003fc1fa0f407303901b80c205101f3f41f20f10740340160070ec05e02d41600aa0488217601700990498220031aa0c90520264118088042f0033815c09e047822810c060ea06703301960c2045013c09b4e06701b80bc04f026811801dd00d0064830c110048d606a033818e054023ff030010007f03b017809e04101c00bc041d00b805802a4146088ff07b02e016e0a604b00fc06dec0de06b832413208702b4041fa0d806a834818809402a70037c1ba0d406602700b9fc0f80700300103f40ee07603ac1940aad005802441160880084d016807902a80f00700350120052f00f804001e40d006102b80e006f6007002000f206102a814009a020fd07883041700b005001033c1920c205802881400920488228110010fd07a03a01ca0c405267032015c09e0478218091b00d5061028814009f04c824812208f0450062000ff07e83d01aa0ba04f027012408a03e7f83f41f60f107783901840a2d406602d00e805c02c01540a004d02200f007003500a7c83a01840af05482881320920450220051fe0fd07d83981c80c20517e83e41ea0f1077839819e0c20514001e20ec0740324122070a003000c204101f00f0070030,0x191118c818651802179f175616f31669161315bd15591503149f143b13cb135a131112ae124b11f5119f112f10e61090102d0fa20f0a0e730e1d0dac0d2e0cd80c820c390be30b800b1d0ab90a700a27099d095408f1089b083707e107a5075c071306a2063105c0056a04e00497044103aa031f02bc020b0181012b00bb00640000) else (0xb881a00700300148098048008d106352d383081740a204f0108045f20c906102f41700a90510248114028e0607203881bc0c804fd806102e014e0a2050026412c0920450062aa03d01b80d806a832411405401a806402a00aaa811004802280a004f018008002200a00454020008203c01b80d405e029010002330169c1740a204f00e804401ef205b02d01660a204900dc06b0007e83e81d80e006602ec0f8061aa808a0148044014009aa808a0148064014009aa80a9053822805e0270056802c012208c04400bc01e007ef05b029c14408f043009ac00e004001f40c205702a814009ffe0fd07b03b81bc0be03f500180079030810407803701800bffc1b40c105f82ac138092c105f02dc1560990200086f00f804001e40ec06802c00d7b81bc0cf066831811c04ebe03f010007d03601840aa035b803c00fa07103401840a0030d806282e01400990428062e00f004001c40dc06802870303901a80cc064e8470303501980c9fe0f907883a01b00d705c01e3e01c00d406402e014009904a02200b0018ba457f0510278138022c6c5d38003041780b805802640c2021008c40120050010004401c008b003800fa06102f01600a0020e806102e01600a90530290144099049022bf01d80e006a034019a0c404e02300b804cb8050026412608800c6002700e004800c0042f80f907a82d410007d0360170079fe0f907883a01b00b805b81e2f80fc05e82000fa0740360173e81bc0dc06d83481953405a01f40aa03c01c00d4052014e807003601920c604402000d806102e015c0aa050027813409000cf7067031c12e0900430042000ff07c83a81d00d806283081700a203c4001fe0f907883bc1d00e406c03081700b50515ab061028808403a0117e02d010007d03601700aa03c01c00d4048014fc05a02000fa074036017007803801a80900290007c83a01b00d505c01f40ea035f1066828012208800874036019a0c906102881400920488228090010e806a83341920990488220091d00d5067832414409904902441140880247903c41da0e6061028be41ae0be05c02dc14c09901b7b833818e0c004b82140817e07f02000fe06e02f015c082037e606b035019c0c706102180ae054fd07883a01c20d005801c3fc1e20e8070834019e070,0x19f0198c1919189c185017c6172c169f162215bc155914e8149c145013f71394133e12cd1277120611b0115a10f610a0103c0fd80f820f2b0eec0ead0e4a0dc00d740d5c0ceb0c940c300ba60b1c0ad30a8a0a1909b609520909089807c0076a06df064705fb056404cd045c0413037c0319028f024601e3018d011c00ac00560000)))) else (if page < 30 then (if page < 28 then (0x110048014004e020008802000ffe0fd07083781b00d00668182aa044012008a0278124060020008802aaa02280920110050026000fd07d03e41cc0dc06102f014407ca0030010004101a80c0052020a083f016808003e81d00b803c01c00d4029c00c0050827012e09001053019806c030815409a049008fc030010007f03c81d00b004101b8083f41aa0a004e8264119d00d806a83341920910440123801aa0cd06002a414209e04402140411004801340920300100044011aa0c90588250110085ec06e03541a00cd0460214099840a7051025c12408a042500180080030810407c03c008eb834019e0c9062030814409904902280914105702400dc05001f00c005e020008803b2f169c14403a011007be41e60dc06b8354188054b803c010007f03881a00c204ffa07703ac1940bdf106483081700a9052028812408a0145f81fc08003f81d80e206102780fbe01e008003c81d80e206c03401600a00380187f83c41820b70500264081d00d806803241700a004c822010a04800c5c40d803c01a80c0054011002e082f016e0b00578280132040e806b834019a0c906102881320920450123f41ba0cd05d027812408a9702b80fe07101d80c005e026fd07c83041600a004c81035419a0a404c8230110085cf06102c01440a0049024411e08a0440043401840af05102801240910450220021a00b005002441100850086b83241840b805b82881400990490228031100480140092030017804401800780030417c0b80500102900c803401840ae050024802000f4806401a00b00570280124010007d8050026412c08802080e4053a00af0500244118088043ec03401920c404401c40d2029b002000fe06102e015c0aa0500107c836018209904b0244110018afe0b401a7c83c41a00c90620264110048aa808a02480a40140098802400a0049018008002200597044015c09002800f806002f013008002200ed506202a41320910440216980cc03e81b00b605002781340190007f83f41e20e8068033c161e00c004802000e2068028010407003001000440111103400e00600290130090011dc0d105802bc1540a6043013c05c011c405882501100858882100880350120064018008002c001fe0f6077036c17c07e8003e41820b705802bc140040,0x19f91995193218b2186617e8178416f916a3163f15c2157915161499143513ec1389133312cf124511ba116e111810b410780ffb0f8a0ef30e9d0e130daf0d4c0cc20c6c0c080bb20b5c0ad20a5509ff0975090408ba084907d80775071f06bc064b05e805c30560051404b0041803c2035102ed024901e50168012c00bb00640000) else (if page < 29 then (0xfd07c83c41d00d806a82e00f16007001f40c205502801240820208003c41d80e806782c00e1da0e805c02c01520880145c01e008003881b00a004f017f4036019a0c906302200913405a01d007803701a80900294006001e40e204101a80c0041f20d705b826412808800c5c419c06e02f014009e04a0077603ac19e0cd062024411804ca0030010004101b80d4060020f007603801b80cd064031012008c0280133f81aa0b103f7403841b00cf064822010e04890043014008c030013005802200e006002000f100480134092030017804400f7807c02000f206802b8124070037b803c00f20710268124082030a003000fa06102080e00600209402a007a03801800a404c008b805002200f006002000e205002080e006002f0100044011fa0f907083541a00a003076a381fe83e41820be05c02c01410007c83d01b00d705b82640f14103400e00600290130090011f20f607a03a01b00c103c7f83e41b00d7067831812c056eb067833419208c0428132900c803401600a0049022001ec00e004001e40c205702780800234006001fc0c204101b80a40413605b01e40ae03e01c00dc04c019e8070835c1a00c9044021c09155011401900880280136007002000c205b02c0140041c20cd058028012208e04470030010006102e015c0a004101e00e0060020d505c02801320960440063fc1f40ec075832815f0007e83e41ec0d505c02640f10007f83f41f20e606e03081780a203e44012006102680c00400110046ee2bf83081440420116ee31a83681840ba02d01080751004801a409e030014809404001100444012004f02680c004001100450018007d03c810406002000cd54066024011406c02e015409a049018008002200aa003000fa07902080d4060020a0030008203701a80c005e020a403200d0055028012408c008f9064830815e0a9051026412408a0146a83341520940440216200900278134060020008801fb81bc0d0067832411c0870274001fe0fa07b03ac1bc07e037fe83d41e40ed07303081450007f83e81ec0de05781fa800c003e81e40820380180083a01700af0548298148088ff07c83a01c20d805c02dc0f13605b01fc0ec04101c00dc04c016,0x191818b5184417ed1797173316dd1679161515bf155b14f81494140a13db137812e1127d120c11a8114410e010210fcb0fb30f5d0ef90e950e3f0ddc0d860d220cb10c4d0bdc0b790b2d0ac90a7309dc0986093d08d9085b07f707ab074506c7066305ff055804f40490042c03af03660302029f023b01e5018e012a00d400710000) else (0x3f41ea07903ad0018008002080f006e0300105501a805c02c01540a404d0248053c019008003881b00b00500248118052011b883200d0058028012408c008b883f010007d03a01b00b803cf007002000f207103601840b805802800c0052020a403200d006102c0124088029008f402e016e0b005782a4148088f007001f40e206803081540a00300100067f41ba06102efe83e41ec0f407882e0152078f007002000e206803081600aa04d0180083fc1f20f40740360170078a003f41f20bc05c02c014008002080f00700300106b02fc14e097049021802d7c07e01f40f206102680d6e00f003c81c40d806102481040614006001fc0fa06102080c005e020b803c00f207103601840a0030014f883a01c20c906082e01600a00380103f41c20c105c02c0140040c705b02b814e0a20136602400d805c02801340880300100044011aa0c90548264118088042d0018007d030810407c0300106702fc14e08f045021801d7008803c012008003881a00a003001000440114806401a00c2055026812401110048018409204101480440190007e83d01b80b103e50018008003c810406a0300107c030012008003c81d00d005802801240820290100047e41d00b005482981480990447603701a00cd0648214098006b803c0100071034018409a030f907b03d01b00c905c01c40d2029bf05b810407f3507802000e206e03601400619a0c905802801220880085c01e007f03881b00c204f0187022bf830814404201157f07002140c11a085026001a800c0030810407c035014d5408c026011405801c00dc06a02000c80280111006802c014008c0440140060020008803001110048018409a0410180044011f20f105a82c01520870147e83e41c20cd06482800c1f20f607403601700810388106f80fc03e81c40c205501adc01e008003881a009e02f008f403601920c4047821c091bb8b4e0c2051016808403a011007ba01c20d806683241100850246683241840a9051025012408a042c4012007102680800220088803401600a004402140a00250100044011b00b8050026412808700c7e83e81e80ec06682f017409e04902280f90007e83e41d80e606e032c17808703e5c01e008003881a00a0030006fc83dc1e20ed073030816e0a2,0x19d219a3193f18ce184417e0177c16d816671604157a154b14e8145e14081363130d12b6124511d4116310e6109010470fbd0f670f030ead0e150db10d4d0d030c9f0bee0b8b0b280ac40a540a2509c1096b090708bb0889085a0803076906d1066d061705c1055e050704a3044d03da0377030702b0022501cf014500c700630000))) else (if page < 31 then (0x7f03e81ec0cc064021008803c01c00545012805400e006002a0048b02580ac03600f006002ff009904902281120780246a83341480990440217b81bc0d0067822c09d550252097045021808c0370130038014008e8070836019a0c906102d414409904b8248114048e106a0280124091044015009002e00857f0660132f814c07e033010007d036016c0a004d01e0032aa04a015008a03400e006e03001480440155502500a804501a009203801b80c005200a8003f41f20d506682f00f99e0c9057829812c088043d301d00d8067832418808803601700aa0500268120019fe0fd07c83541700b704c81e3e41ae0b805b828013208800c5841e00c004001c40d005002080e0060020fd07d03b81d80eb06e833c19a09e049022a6a0f004802000e206802800c00400110044001f20f407402e013206102c8127fc1f20c105c02bc140040d50668290132088042813000d4107002000c205e02c0140041fe0f9074035c1920c104c81e2800c003c818408203c01b80be000ff07e83d81dc0e6072030817c0a203f7d83b01d60bc0580290119fe0c105e02e01600a00207f83f41e80ec060827813809204501f2980cc03e815409a049008f403941600a90530220051c0c0fa07503300d405e02b9702b80fe07101f00c005e02a0134001c20dc06c035c1a00cf03070303f81e40ea07103780d7f016808003e81d00d805c01c00d40480148003841bc0d806b83541a00c606282580c0056f807802000fa07903881a00b005502800e0061f00f007483201500689404001d00c10580280132088034012408003801a80a40237004001c40dc06802680c00237004001fc0e206c03581a009a0490187403601ae0c90440214090047022f403601ae0c90620220090047e0617004001c80e206c034019009e0490184d40d003801800a404c0240044001e40f107703a01cc0d006102c0145fe0f907403841b00b705481e3f01c008003e81c40c2055028012406a020b803c01000710370134060011b003801ba08003081600aa0500107f83e41d00d806082e016e078fd07c83a01c20d805c02d40f17008803c012008003881a00c204902080c0022008b882b812006e02800f806002f00880380114006002000fe04101e00e006002ff004802000e20490148094040011b803c01000710340134060011d805c02641280880208084023c0c0e4071036819b3c1920b70578264110087f406e0360126054,0x1baf1b331adc1a851a2f19e6199d1910186c17ef17ca173216a5161815c1156b14b9145613f3136812de125311e2118c112910c510620ffe0f730f1d0ec70e4a0df30d9d0d440cd30c6f0c160b8c0af40a5d0a14095508f10873080307a0071306af063105ce054404e0046f040c03a90304027902080198013400d10092003c0000) else (if page < 32 then (0x1fc08604201fa980c906282140e205c02a8134023b00b80500264126088bf03f81e20ec074034016008003f81d80c204f01f7803a01c00d806603241880900440140091100480140060020008803000f980860420133f01e008003e81d00e206803081540a003c0187e03c010007d03a01c40d005c02800f00616007e83b01d60e0068030010a08003f81840b00550280124080020ff06f81840bf55019009004502180d00580280124088030017808002200aec05e02c014808bb003f41c00d40680320144092043021010006102c01400416107802401000710340140060020008802220090044014009004201800a004402000c004401c00a0037c03c018008003c81d00e206802c01400820380180083fc1ec0d806b833c19209602b6a03200f206102ce00218108040fc04302100f9c80e206f033019008402f011004401e00a0025b0218108036e004302100c1b80d4068032011608402a8130093e00c804001c40d005802a81340920110046a0218108054fa07703ac1b80d00678334099fc0c003881bc08002f8802400a00300100044017e00c005702000fe071028010405e02601078024010007103401340400110046d02f416a09e049022ba01b00c30440123e01e00c003481240811004801c409a030010004401db00d006482e0152092045022010806902400a2bf0248114086005001bac19a0cb05d02781380920457f03c01cc0de068033c18c0ae04701b809dfc0f007783981bc0d0067831815c08e037013b601700a004c824c031e00c004001fc0e2068028010407002f0104401c20a104c81340920300088022bf83f80fd3208902400a3c81d40d406602100d404400a003001220090042011006002000a00480180095f8aaa09299816807401e00e002b901a80cc06402d010807402200f00700156808403a011007803800a0030012a80d405a01d00b805602200f0070015c80d4066032010804400a00300122a042011002800c004ba810804400a003001296042011002800c004a3810804400a00300128a042011002800c00499810804400a00300124e042011002800c00487810804400a0030012a80d404201d00b805602200500180091004802100a0044018005002400c004,0x1969193a18c9188017db175116ed16be1627159d14c4149513d4139812d9124e118f10de107b103f10100fe10f4b0f1c0eed0e7d0df30dc40d610d180cc10c370bc70b7e0b420af90a9509fe09b2094f08c5082e07e5075b06ea06c50696061a059d0578052e04a5043603b9034a030002b6026c022201d8018e014400fa007d0000) else (0x3c019808003881a00c20550268124060011f007002000fe07103401840b8058028013ee008003881b80d005001800af8019808003601840b805802801340880200067f03c015c08003f81d80e205e02800f806002f01344012005002680c0040011003de01f008003c81cc0b005501c00de380e407103781980c805a02100e805c02200f007001e00a0037f83f41e20c905781c300120080028012408203c01b8080022005f806002000fe07903a016008203c01b80c3901980c805a027813409604201d008803c01c0055c410007903b01d00d005801c7e03e010007d03c81d00d806802e01600ae03c01bc001fe0f907883a01b00d006102e016a0a203c01c300120080038813408203c01b808002200886042010ed3830814409204302100fe07d03d810804401eff07c83a01c20d805c02b814e08603c009aaa032012008a03401540a004f02480c0040011005002000f3605b01fc0f606f02080e006e02600b5581ac0c003f81d80b004f024810002dfa0f107703a01c20b003873030016c0ae0538218080037ec068030814409204302100a804cfc04301f000df00c004001fc0f207403401040780370187f83d81c20d7064826410e056b803c0100071036013c05e011f807802000fe07903881a00b005002780e006ffc0f005702000fe07903b01c40d005e01f00c005e0268003c81e20ec07403901a00c2057828bc01c008003f81c40d006102a814009e020b8838010006102f01540a0020fe07803801020418802400a0049010006402200ef906002dc1320940440158080018a483c010007103401240400110070022c00e003f81f40c20570280124041fa0ed0430210099e00c004001fc0e206c028010407803001780832010c08402455407803b01c00cd064024010a08003881a00c205802a81240820110050023f01c007d03c81c40c20550208046000fd07883901b80d006102f01600a203e01c35810c08402b4401e20e104c822010a050018008002200c004584138061026810403a014c0054829c10804001b57021810802ed406401f40f206802c015409a04900a00440115fc1840b60510278138036e105c02d415209904b022010a018a482b80dc03e01800bc04c00ea904c8224047e00ae04802000e205002780bc04c020008ff83e81d80eb0678334155f60ec075837019a0c904601333419208b03081740aa04cce043021009dfe0fd07d839819a0c5061028810b800a904c825010a0550248114081d80e106d833c19a08c0267c0218108078,0x1c9e1c141b8a1b261a8f19eb19871916184b1802177816ee164b15e71543149e141413f2135812ce120d118f111110bb10580fe80fb90f2f0ecc0e680dd10d200ca20c180bb40b780b140aa40a2609b5097908e208b307be074e06b6068705ef0598054f05200489043003c0035c032d02a3024d01ea0194016500f50085002f0000))))) else (if page < 38 then (if page < 35 then (if page < 34 then (0xf1074033c19a0b005781c2c0830814409c02100880396041840a204f827008402200e5c010007f03e81c40d005001800bf801900710288047241860b00500220098010f907002a413207102880478012008003c81840aa05002680c0040011003df01c20dd06a82000fa07403600f35816c097045f502fc15c0ab051022aaa05202200d50640290132090045022010a0680280124060020008802800f5fc1a80c205102781380548083f01f20c103f01f2e00fc078033010007103401840a0030cd058028012208e04400433c1920b0057828012208c0445301ba0cc03601540a004d0220033981840b605702a414e0a204f027012408a043001fc01c008003e81c40d006102c01540a0030010554045021810800ae905481c40d37807c02000f206802b80dc03310048014009e0300088030010007c105e02e01600a004081e40e35501c00cc048022810006c03081700b005002680c00400110055241e009004001c40d005001000440115501e00c804502000e206802c014009a0490220044015fe0fd07603701820bc05c02c014009c04902280f9e00e004802000e206803081700b00500100044011800b504c8200050020aa8091047822809e00f0054001fe0f907a03a01700b703c78038010007f03881a00c2058028013c0414806401bc0d005f02c014009e0490225801c0080030816c0b0055028013ff41d80d0067833417409e04e024811808a02678833c1840a2050024812208a0440043c41c20a00488238110010fd070037418008003081600a004101e00e0060020d606102d814409e04e025c12408a04300db0816c0a204f027012408a04300d800d4006001fc0fa04101800bc041e20cf05e82801220880085c01e008604201f40d00610248107b01780b0057829c14808f0465f81fc08003f81b80c205702080df301600a205002441100710308144021d00d5067833419209904401235016c0ae02a010407fcc0c305b02b81520a7051021be01e008003f81e40e206c03401600a003801b80c2e00f0067033015c08003881a00a0030a0030013208002080f0060019004d0018008002080f0070037017f8030010007d038814009e04101c00dc05fc20cd05482641220880087083341520a00488220021a00a004582200214c06601f40d8061028013408800cff07e83d01e20e607203081780a203e7883a01ae0cd06483081440990490228091fa0f907a03c41b00c905c01e38018007d03c81840aa05002080e0060020,0x1c441bee1b951b2f1abe1a821a2c19d6193f18ce189f18561761170816be164015ea15871516147213db139c136d130912981235116710e910350f910eed0ea40e4b0de70d5d0cdf0c6e0bd70b5a0b040a6009d6095908f5089f082e07cb075a06dd067a063105ce052a04ac043b03d7034d02f702a1026501f4017700ed008a0000) else (0x3f41d80c305d027812408c045021810804cfe07c03580f006102ffc03c016808003c81c40d005802a81400820350180053041780b80580280102071030e802d01600a00440214068010fd07d03e41e80ec06082f00f9f20c505c028013208503081640ab7907802000e206803081340615501f00f006082f01700ae054829c14008a04001fc0f00710340140022007fc07003501a00cd06202f413806102a8133f01d80e006a033c19a0c404e024411806102a8133f01900b704c825c10c07c03401840a0026007002000fd80cd06082f01700b0057829c1480a00460228081f00b404001e40e806802c010406a02400a74035c19e0cd0648264110048fd076034019a0c405e02c015e0a404f0214099f00f005a02000f207403881a00b005001c00d40600148c01600700370100064028011003d8410c05702300dc04c00e004001ff41e00e006e824010007103401840b00500100044011c009004001840aa05002681240600200088023a01820a904c8214051fa0f907303341820b0052027813808503e700320100068030815409a049010001e8008003f810406e0350180083fc1fa0c105c02c015e0a0e906482e01480a004e826411008500c78033810007f03881a00c2050027811801d4e06701fc0e2061028013c08c00ebf03f810007f03e81d40dc06102e816406ff20f007003041700af05002040fa060ff07e830417c0b80580282000ff07d03d81ae0cf03f01bf801ae09904281c40c005102400475019c0bf053823c10c0548003fc1f20e6072032c1840be05d02bc14409c049024411e08a03f4b814e08f038813c06002f015009801d600a004582200218807203501980c805402601140840220024b81a80c105e02e01600ae05001c40b4054020009803801100273035016c0ae05382180a9fe0f906b833c18c0a104c82540adf00f004001e40e807103601a00b005002080d6d01520a701b00d005dc00a9053818006c02ed40670150092047003f403601700a2050026411408804302100916808604200d3e01c008003f81f40f2068030815c0aa050b083500e805c02c0154088014fc07c03c01c00c105e02e01600a00400103f01c008003e81c40c205802a80d4040011b504c80a3ec15c0ab0457883041780b805002040fa061afe0c804f027010a048bf05c029c14009904a022010c08400c70032012008003401840b80580280124040011003f002400f206102a81340920410088022000f207883a01c80cf06683081600a7fd06e833417e0ab04f0248115c00c804001840b805802b81540a004f0248110011c00c804001a00c205702a813c09a0498003f41ea0ef07603981b80c205e02d414407c,0x1e761dec1da31cf21c8f1c2c1bc91b591af51a00197618d21821177d16f3169015f9154814d7146613b5131e12d5124b11ce116a11141097100d0f9c0f110e940e3e0dda0d6a0d140c3b0bbd0b810af70a2b09d5096508ce0885083c07f30769073a06b0064c05c20538051604e70484043803bb0317029a021c01b9011500980000)) else (if page < 36 then (0x72835413208c044021777030814409c03e81740aa04201d008803d69813801cba00a204f008803d7007e03c019808003881a00a00118803301240900438140092030010004401171043013c09202600b004400ff00b403e81e40d006102c00e006a02400a7c83c01c00c105c02c014008103c81c40c1f00e004001fc0f2068030815c0a003501070030417a07c0306b02d80fe07903bea833418209d04cdc025c0f005702000fe07102800dc06002f0137f83f41e80ec07303901840c105101f2bf83581840a204f02700ad5c07f03901c40de0640050018009c00d5064029013208804282000d006102e0140092019008802000f3209704302100fe07903bd041f008003c81a00c205701c00dfe01e00d506603081820bc05c02d01600a7051028013809904a024811408804302000e20680308140042011fd076035418608c0430210099fc0fc07903b81d80e607203081740aa051024810c084f707803b81c00cf06402d812e090045814009dbb8b4e0c2051022c0b4042d1066824410c08402776030c11807d03081773c19a0b00500244110010f007003301900b005002441180880280042d385f82f80fe07e03081520a7051024810c08404001c40c2035010807be41da0e607203701ae0d506683101840a202a7803801980c8058028012208804281400217c07c83601aa0c304a02000fa06c02a00f3c01a80c10548264051f00b404001e40d005802a810406a02400a4001ac0c105c029c1400970490218080016fd06082e01680b005782800fc034ff07303081820bf054829c14409c049022810c007afc0c3afe093ba008bf807802d010007903881a00aa05001a80671014809d04c822010b3505b01d807c03801b809802dc20d706a02e01680a004e02641100870426402a414e04801b00ba000ec07503041780b8058029c1480a0046022b841a00a905002441100870270130021f00ce045021810a078024811ee2084022009002801100400163011004801600a00380100064028011004001fb81600aa053023810c08401755406702fc1600a7050024411808a044021809e01000555406702fc14e091047822810c04f0054041d80e1066831011806102676038419e0cd05d02781380920460228099f80f003e81c40d006102a814006a030e006482c014008804281800a2010c905802801220880428144021c00c805802801100710300147f41f00e607003241820a9053828013208503881a00c005902a80d7f41f20f407603341820bf04f024811407cf806482c014008803c01300213405a01e40e804101e00d4048014,0x1d731d2a1c9d1c781c391bc81b3d1ad91a4f19c5193b18ff18c3188717ef1772171916a915d1157b150a13b0134d129c120511ac1163111a10c4103a0f520ebb0e310da60d5d0cd30c480bd80b340b1c0b040aec0a620a1909b5092b08e2084a07cd076a0706066e060b055704d7047303e9036c02fc02990236015e00d400710000) else (if page < 37 then (0x5540880240114050017808002200a0046602e995fc19c0c205d828813c09c0270108045ec0f306c035c1aa0cf04b021c0adaa0d0066832814a04caa03500e805c02c015408803500ccd81ac0d405b01e40a803e01c0098033f00ce03f81e00c205ffc07883a01aa0c905c02d0140099044021810808003e81e40d806102c8093f016808003e81d00d806102a80e006a02400a5e01f00d606a02d810007903a01600a803593045021810800a00300135016807d03c81d75019807d0308177a01c80d806a032418c0a204f02701100870420123a01c00d806a830417007c03c01833012007d03601840a004d02200c00400110047403601aa0cf066832418c088be03f010007f03e81bc0d805f02e00f3c01820bc05c02c014008003f81c40d005002080f00700300178083fc1fa0f406a83041700b0050027012408a03e5802bc1540a604701fc0e206ffd07d03e01e00ec06e02f016808003c81c40d005802800d406001900a4d016803b01c00dc06a02400a74036019e0c90620220091820bc05c02a414008b04302100fe03ffd07803b01c00d506483081820bc05c02c01440a004c823011008604201f00f206803081740a003501800471a83681840ba03f81f40f6066032010bf41d80d5064822c10c0840267f03f01e00ec07403901c00d806a83241840c105502a414e0a2049021810808003c01840a004d01a80c0023fc0fc07803a01c80e006c03541920c1054829c144092044021810808003c01a00c205002680d4060024008ff03f01e00ec07403801aa0c906103041520a7051026412408604202000f0069030813006a030008fe03c01c00d806a832414a0a204e024811808604202000fe06803081400980350180046f80fc07803b01c00d806a83241840a204e024810c08404001fc0c205402600f0060011ba40a204f027004401e00e7803a41c00d506483041520a2050026410c08403e01840a004d01a80c00234007f83f41820b8058028013208003c818406a030008dc41fc0f806a83241820bc05c02c0140099045822010c08403f81d40e206c034018406a0300108044019820b7054822c10c0840177802b812008604202000e2068028013c04c020008f603601aa0cd064830814408604201f40c205db003e41e00e807003541980ca064830413208e044021810807d03c0120040011f907803b01d00e006a83341920c105c026412008b044021810807d03c01a4078020008fc83d01d00d805c021810807e03c7703841ae0cf064823809d9809003881840a37107e83c01c00d5064024011608604202000d00580248044011f00f006a83201820bf05c02d0140099048022811208604201fc0f2068030812404401e00c00440117807c03541700a004c822810c08404001fc0f2068030816007003500c7e83e01e00e006a83201820b004c824010c08403c81a00920350100044011c0cb4e0fe07e03e41e00d506403081820a9051026412408904001a00c204901a8084023f80f907803541900c105a02a413208b04482000d006102a0124040011bf05f02c014809b04d01fc0fc07c83c01c00d506402d01600a304c825c12808604202000d005002480c004402100f0070030008fe07e03e41e00e006a83201700b4058028c14009904a024010c08404001a00920220100044011f80f907803801aa0c806082d01520a3050026412a08a04482000d0049008d202200d5066832012006803201600a8050026012408402201000440140080026a83340c805402601140840220050018009fe0f907403601820b8058028012e09204302100f0040b882d012007402800f006e03501800800280110047e03e41e00e006a83201820b4054828814009904502241000680248046d485f01f80f006e835419a0c305102000fe07d03881a00a0035018008803d7c07e03e41b00d5062025010007d03d01b00c205401e78032010007d03881a00b005002481100600089a02d012a07d03c80d40480198003f41d80dc05e01e40ea035,0x2d332cb32c192ba92b602aef2a712a282936289f281427be2782274626a22632259b253824ba23e2234b22e82203219f214920cc1f721ef21e8f1d351bdb1a9b19821868180f171d166b151d14c71423138c128c1173110310ad10710fa50e650d7f0c8d0b710a8c08f007bd06cb05cb0541049003eb03060211015f00c800640000) else (0xd805c026412c09404400dc02e007fe07e03380f8071037ea832415209904402140980068b01480440136809201a00a4022009afc092045021806e029013802bc01800b404001c40d004d02080f006e035014809002801100478030010007d03c81c40d006102080e0060011fd07c83a01c20d806a82e00f1980c0020004401be80dc06c0354186054b605a0104072029b803c010007f038813c09a030008da02481140340148044013900b0055029811c07f03881bc0917106002d010006802080f006e03501800a40480140044d016807d03c80d4052014ec06e03341880b40460138098034f807803601aa0b805a028013208804001f40f207102800d405371042013409202400a002000bfc0b6048010407e010fc07c03c01b00d505c02d01600a9050026411008604282000e2049014fe03c01980c804001c40d005802801240880300045c01e008003881a009a0490187802d010007d03c81c409a0350148050023600a0046022010c084027804001fd60920450218109520990448043e01aa0bd04c822010c0780247883a01c20d80648318110048ef074035417e0b805802a41480a004c822010c02900c7c030415209904001e405110048014009e02f00880300115c090037014007c02f013004401c00c00466032016807d03401600aa03400880235016809c04a8210029b00d405c02d01440a004c822010e08400c00570415209903080a2bf83501740a204e02140a9c00b805002641100790300164093e20d405002200fa06102e80438019008003f81a00c205c02c014009e049004001f801aa0c805c02d01520a004c821410007f03e81a00c205802480d0022007f806102e01440a004c82481140880308164093900c205c0288140099049022811007903081640915c09004001c40d8068028013c07c02f0088022a4132089005fa03701b20d50690310132054cc04902280980060027c035417e0b8053828013208803c00d8031a80ce05f82c014e0a0048823011008602a0043981820bf054829c14009f044021810a010fd06a828013a0990430042000ff07e83c41d00cf06682c3f41d00d506082e013208604201e22009004582100a00490178080023fa0ec065031011808604201840ba055fd076030c11806102e8156000fd07c83981b80d406102f014407e03e0152000fd07c03501680a905281f00f206102ed7f06102b814409e04e00bb200d006102c013409202400a002000b9801a809c043815007402200257e088024010e0500178080014008,0x1ca81c381bef1b8c1b5d1b141aae19e3194c18e918ad1864182817b7176116f1163f15e8157814ad14491400131b127712131189111910dd10ae104b0fe80f370ee10e7d0df30d760d2d0c960c5a0c010b910b2e0a8a09980901085d07c60797073406eb066105ca054004ea0486041603a5032802d2023a01af015600d900730000)))) else (if page < 41 then (if page < 39 then (0x3f41f40be05d82c815fd00b405802a413208804300d0052027a481a00700300148098048008f907882a414c0a404c8222bf835013808502a78830015e0a90530238100071034013408203801b80d405c029008e402400d0055028013c0920300088030010007f907a83500ea05401ade41800b404001a008203801b80d405202400a00235016809904a821c0a803500ac4410c04f024809802c011004001f541900c0054826412809003c81600a004902000e0052024008803000fe20e104c824411008500857f0600102800c003f810406a0290107e035415209904402180f804c8804001e20ec074038416009004381c009203001000440110007883841920b80548298110070e806a83401320880430210098048f106102e0152092045022010c0840246a82d01520990440218098034d506702a41280880430138099f20e805802a41460990446002d810007f03c810407803801b80c004c016a003541900c005482641000790240104052020ff07882c015e0aa053010407e037fc06602000fa0790308134088035008c001fa0f407603981c80dc061028813c09204501f2000fd076037c1b809e04902280f207501ae0024010006102681040780380180044011f80d806a82a414009904301f00f001890043014009e04601b80c00520160088030010007ef06702400bc050027813408c02f0088030011f00c005a02000f2074034010407003701a80a40480140047f83c41d80e106482a40e10007e83e81b807903a80d7f81ee0f2073035816d71043013c09202600b00380100079401a009203801800a404c024003fc030016809904001e40e806802080e006a0300120067c41c20d806483101520880245f41f00c005a02000fa07903881a008203801b80d4060024f006a8300152099048021810007903881a009204101c00c0040010f0060026410007103601a00a004101e00e00520260120066e00fc078033010007103401400615f812408a02480a4014009b883e01800b404001e40e806802080f007003701a80c0049fa0d5066828013a099c004001fc0fa071028013c09204101c00dc053400548298116086040010407e03c01c00c005db00d505c02d01520a004c822810c03400c6c03541840b805482881400990450218031fc0fc06002040e3fc0c004081f40e30007883b81d00e106682c3c01800a904c82000e204902080a4032011f006002401000710248104052019008dc01f00f006001f40e206802800c3c018009003c81c409204101480800237105a01f40f20350148053f01f00f006c03541700b4050026411008604001e40e206802800a40317807c02000f207303400e006e035cc043804401b0007c83841aa0c905c02d4152078,0x1ef61ead1e301dcc1d761d371c5f1bc81b7f1ada1a771a06192118cb18a6184f17ec172d16bc164c15cf156c150914b3141c13841314129711f2116710dd10600fbc0f250e670e110dba0d710d000c8f0bde0b7b0abc09e4092608b5085c079d075406bd0625059b051104d50499044203b8033b02ca024d01f6011100a000710000) else (if page < 40 then (0x6a027012408a04281500920290050026900ce06402d010a06802a8140092034014802bd41b00b805a0280132088034015408203801a80a404c008b803c01980c805a02140f207103401540a004902080a4029900b403c81a00aa050024810407003501800a4048014004001e900ce066032010a06802a8140098049014d540a4032010a06802a814009e049014802ae00f0067033010007f03881a00a00490187c83601a00c905802a4132092045022010c084fc05a01e40ea055fe04c825c12007903b8042d012008003c81d80d005802a81040520140087e035010007d03a01b00b805802a8110078014b520da064030814404800f4001ee0f207883a01a00c205802880e11007883841a20300100044018008f807402e01520a404401e0052027003e602d383f41f40aa051027808203f01b80d4066022e806c0324188088027812008e007d404e02140a80290088026220c005a01a008203701a80a404001400444410c057027809802c011004001f781b00d7063024c0ad100788384132088042814009a03001000440114105a01e40e804101e00d40480149a02d00f205502080d4052014fc07c02d0100078036015409a03c01c00900294107803381980a9049024011408003880c00520200088013981ac0ce063830816808601a7b833818e0c204b8213981ac0ce063830810c0849a03601a80cc05c02d014009904401f409803c01c00a7c01a80ce0570240100071036015006002601000468208402200a40280110040016680d805c02d014009904401d00aa03c01c00d4049bb8c6a0c802d01200757007802000fe071036019c060029a083c015209004001c409a0300148080023f80d806002e016809904402000fa06c02e01540820350148090023800ae04001fc0dc04101e00e006002f013003aa41320890244a00d003801800a4046008f1070835019a0b6038015008203fa003000fa07902080c00320118003f41d80e9072837017807cd404e02100a80049b03f81f20f407403981b00b805b01e007c03801b809802d28034010406e029012002000fd00b805b82bc1520a40447403601a00c90618222aa032012008a034015409e049018008002200a004001f0010006802080f006e0290120080010007f8052025011008503c0154092045a0030010004101e00dc05e029f906b82e014c09904302100fe04101fe7833415e0a00488223e41700b705a028013208802b00d00316807403400f007003501800a404c02400a00226a0f004802000e204901c00c0052024008801ff81a80ae02a010407f9c0c205d028813c09c049022809c0220030012900c803401600a0049013802000f3506401a00aa05002480e0060029012002000fe00b404001f40e206802a814007803801a80c0048014,0x1f831f061e6e1db01cf11c261b9b1b0e1a8319ec19b0195a18c3182c17d3175516e4166715c0155014fa146f13fe13b5131d12ac124811b110f2108f10460ff00f3e0e9a0e360d910d450cd40c490b710ada0aab0a5409e40980091c08e0082107bd0767071e066a05e00570050c048f044603c90332029a025101ba014900b10000) else (0x14c06601b00c205b02781340196007002000c205b02c013c09b6007002000c205502681240416007002000c205e02a81340936007001f40e206102f0134041fe0f107603a01c20af03876033c19a0ca06482140992805401a005202600880164c0a603300d805c02700352819406a02d0138096042a303180cc056027011c00d4406201900a80480228012880c4032015009804500250018004101f00d4052020d005482741320910087e838414009d04a0233f41e20e806803040e1ae0c9053026411c087ea06d03381960c20257503681980cb061012b701780a004e8250119cc0b6057029c10c026e606b033818e0860237303581900c7043011b901a80cc06282100895206901c80b4056029cc816407201d00d80679c0ae04f023c10c00ed605b027812e08600b7c03001720b605a02a3541920ab04c8217f01e008003e81d00e206802a8134078030008e602400d805c0278134088030008802000fd00c005c02a414808802000a404e007f005a02000fa07103401540a003801a80c0048014f907b83a01b00c906002e016e0a704c822010a0480200063a01cc0d806b03241880c00440214090040e807083601920a0048822010e0480087b83a01b00ce06483101800970440214090040b403e81e40d003801a80c00520260120050011f00b4043021010007d03c81a00b002900a7c02d010007d03c81a00b003501480529006802c014009e049022002000ffa0e106483001520850260102d00fa06802a80dc06a0300148050010007b020c2051027008403a0110072e007f03e81c40a004f02480a70814409e04e024812008a02480a4020009cc036014008803c01800900179009003401600aa04d02480e0052024008802000f4807603701900c004281a00b00550280130092040014e402d00fa07102a814009203801a80a4028008003e402d00fa07102a81400920350148064010007c005b0100072035014d54094832010a06802a814009e049014802a900c8034016009204300478024010007103401340700300148090022008003ca02200900340140070030014809002200c004001e680b403e81540820350148053f41c209d04c8217e41ee0e806c031012008804301c40de04800850419006802a814009203801800a4048008003f80300100071034013409204101e00e0060020f807803301800b405001e40e2050026812408404101b80d405202200a0040014004,0x1b991b351ad11a6d1a0919a5194f18f918a2184b17f4179d174616ef1698164f160615bd1574152b14e214991450140713be1375132b12e11298124f120611ca113310a9102c0f880eca0e400dc30d2c0c950c0b0b8e0b1d0aba0a3009ca096608dc087907d50723067f05e8059f051204bb04170372030e02d2023b01a3010c0000))) else (if page < 42 then (0x7f83f41f20f407602ec13c09c04902280f9e00e006603201600a0044021810808003881a00c205502801240600108003f41ec0f407803a41cc0e407003581840b705782a414408103e01c408203601980a7e019009004001e40e806802c014009203d01c00c0022008003f003201680b0050024811008603c81c40d006002a8104052014fc07803000e206803081540a004001a80c3c015c08003881b80d005001800bc0540260076401a00c2057028012407003701800a4048008003c001fa0fa07c83981b00c005c01f80f0040014809c00fe00e006603201800b0050022010a07103401540800088003f41f40f907303341880c205d028813c09c049023011407c0267803801980c8058028011008502801200210007e83e81e00e006403101800b404281c40d0055028013009204101c00d0052020e0064030010007503401840aa050024810406a0300148047f41f20e9073039019a0bc05d027813809204281f3c019008003881a00c20550268124060008e0064030016808003401840aa050024810406a0300148064029e00e006603201600a004402140a004c0087803801a80cc06403001600a0044021410007f03881a00c205502681240820350148053f81e00e006603201600a0044021810a08003f01c40d005802a81240533506401a00aa05002480e0060029012001ffc1fa0f907003601900b805a024810c08503c01a00c0055028012408203501800a4029f20f007003601900b805a024810c08504081e00e206802a814009204101a80a4029fa0d506682f0160092048822810c0840267f83e41e00e006c03201800bc05c02d01600a004c822010c08403c01c40d005502481040520149a03d416805501e00e006a02400a7803801900c0058028011808804302100fe07103401700b005002080f0070030e10548264053ee0e806c035c1920b805002641100850240063c81b40d6069814a2810c084011c58124022009fe04301f800dd40bf055829ebf83e0184078e905481e40d35fc1f80c203e57f05b027006de00e903480a7e41d2070034f883a40d2028aa800a0030013e417204101cf803a40f2069b005550480043a81740ae055fc83d40fa0758b0030013c41de06fafc0900086b02d812e08f01bec82640c2059f007002000fe07103601840b805802b814005fe00e004001c40d806102e01600ae04f01800bf5c1aa0c205c02881400990490228110018f007002000fe07103601840b004f0180083a01840b805b82c01520920450220051e00e003f81c40d806102e013c060020f004802000e206c02480a404001100678032010006c03401600a00430185a02100e805e02200e004401e004f007001f40e206102a812405202087033c15e06f027007801e0068c02600c204901c006402c011,0x1fa71f1d1e381d1e1c531b881afe1a6719c319111860178716fd15f01532148e1404133912af119610b110260f0d0e010d770c440bd30ad40aa50a0e09d209a309740945091608e408b508830851082207f307c4079207630734070206d306a406820660063b05ff05d0053904a20418038e03110294021701a7013800c800640000) else (if page < 43 then (0x7c03c01c00d606a83301900c105c02c014009904b822010c08504001c40d005802800e006a0290084001fe0fd07a03c41cc0e406c835415209904281f3501a00b0050022010a0540087803801a80cc06403001600a0044021410007103401840a804902080f0070030fd07883041700b005482800e2029f106a83301800a904c82181080790388184092029008dc02000f807a03b01aa0d005c02c0140099044021810807c03901c40de068032018409a04901e00e006a0300120060021f20f006683041700b0052028013208804302140e206803081500a004902000d40520100045c41f20d406402e014009904401a00c205402801240700300148090010007d106683041480a004e8264110085aa8148064022810c068030815c0a00490050022e209c03e818407801d00a0046c00e004001f40c205b02c015c0a16007002000c205c02d81600ae050fc078035419a07d03881a00cc06102a014009204502100e406a033018007802200a004001ac00e003e81840b0057028007c0239e0cd058028011008604200424810c084005dc41f808404001f40e406c032018409a04902100f0066030014809c048014008801a9011006a83341900a904c81a00c806102a014009204201800a4044019008d202200d5066832012006803201600a80500260124084030011008002200a0045901c80b403a01b00cc03c01c0057c83c01cc0e006603201820b805a02c0140099049022010c08403881a00c204902000a402971073038015408003f81ec0e407103401900c205c028012408a04201d00e005602901200880140060027c83541700a9050026410c08500c5f829012807c83d01b00c806082e0140099044021810808003c01c40d0061028013c09203801980a40480180047c835419a0c104302100f96007003501700a004c822010c08504001f40c2054028013c07402200f0070030006fc07c83c01c00c806002e01680b0050026411008604201c40d006102a0124082035014805248114086042002ff41f20f007003601900c0058028012408804302100f807103401840b0054024810406a029003dc419006802c014009203801800a40480078003f41e80f007003301900c005a02c014008804302100e2068030816009204101a80a4028006f006002d00e2068030817c09a04b024811408404101a80a4044014005001bfc1fa0f907a033416009e049024411408604201f00994907802d0100071034014009e04201e00e006a030012008802800a0030013c01d80e006e035419a0c8060021810807103401840b0050024810406a0290088022920f006002d00e206803081680a004f021010406a02901100780380140050023c01c00c806001c40d006102c014009e04902080d40520200047c83c01c00d506402e013208103c01c40d0060028010405202400c801fc01c00cc06402c014008804281800a0010f106403041700b005001f0090040fc07c03c01c00c105c02d01600a004001e40e206803081540a004001a00c3f01f00e006082e01680b005001f00e206803081600aa03c01a80a4029f00f005a02000f207103401600aa05001a80a4029f20f406c035c1820b805a01f80f0034fc07c83c01c00d806403041700b4050026412008804302000e206803081540a004902000e006a02900a0046d384d01fe0fc07c83041700b4050027013207c02000e006a02400f0052bf033c19a0b00500220021f80f907803381900c105c028010a08003e01c40d00550280124080029f906403041700b4058028013208604081c40d006102a814008002900a7c83801820b7050026410207d03881800815501e00ec07003341900c1054821410007103401840b005502481040520110050023f419c0c105c02d01600a004f023c10c07e01a003b801900c105a02a40e206803081540a004902080d4052014008f803801b00d406603201820b8058028013208804282000e2068030815409202900c0050021e00e006603201600a0044021810808003881a00c2055014f003201600a004401c40c2051f006001fc0e2068030814008203501780a7f81e00e006b03381900c005a02b8124091047822810c08504001c40d006102c01540a004902080d40520140024001fa0f4073039019a0c2051027812408a03e7803801ac0d406603201600a0044021410007103401840b005502801240600140084001f20f407803801ac0d406402e01680b0050026411008604202000f807103401840aa05002480c00300140087003201800b404001a00c2055028012408203501800a4028011,0x33af326f31ca316730682ff82f472dc52c9f2bac2b3c2aa22a3e29cd295c283627c52762273326262533243323c3229d214f20df1f771f211e141cee1cb21b7f1af419c018ce181d172a161e151e1453136e12e412741182109d0ff90f7c0e220d3a0ce10bfc0b170a8d097e08da080f06e9062b05c8053e03d7033f023300cb0000) else (0x3e01e00c905a02a4140099044021810808003f81e40e807103401840a00380180053f81fa0ea07483601aa0cd06202fc1780a9050027013208a03e01e40ea035014f483541920c1054828013208a04302100fe07c038818409a035014fc03c01cc0d506483041700b00548298140099044021810807f03e01c40d006101a80a4021f00f005a02000f207103401840aa05001a80a4029d20b4054828013208604201c408202900a6482c014008804302100e2061028f483001680a9050026410c0710148053c012008003881a00c204d0148064023f00b40430210100068030815408202900a7e832416809104602140c205d02a8130069f00f006002d01600a004402140f207103401840aa0350148050021f00e006a030016808604202000d002900a5802980e006602000ea06102e016c0aa0500278136980cc03a81700b20550280134095f00c004081c40c3d20b405482801320860388180052014fc07c03c01c00d406803341880c105c02c014009c04001840aa04c0207c03c01c00d0066831012008c04001e00e206803081600aa0500180080022008f8068033418808c03e01e00c205d02afe834019a0c404601840ba055f8078035019808003c01a00c205002480c0023f00f0070035016808604201c40d006102800a4029c00d0058028011008503881800a2049e906402d01520a004c82180e202900a7e83e01e00e006a83301900b8058028013208804281c40d006102400d4053e00e006603201800b0050022010a0710340140090035014fe83c019a0c806082e01600a4050026411008604282000e206803081600a805002480e00520240087c03801a80c805c028013208804281600a80490148027f01f00d005a02c014008804282000d005801a80a4028010fc07c035016808003401600a80350148053e01e00e006a83301900c105c02c0140099044021810a071034018409204001c00d4052010f807003041700b005002040e2061,0x165e15521453137b125511b1112710b7103a0fbd0f330ea90dd10d470ca20c310bf50b780a930994091708b4081d077906fc067f058d04cf038f02de0220019600700000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2785 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (8696+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8696 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8696 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8696 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8696 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8696 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8696 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8696 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8696 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8696 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8696 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8696 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8696 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8696 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8696 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8696 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8696 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8696 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8696 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8696 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8696 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8696 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8696 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8696 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8696 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8696 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8696 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8696 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8696 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8696 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8696 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8696 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8696 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8696 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8696 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8696 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8696 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8696 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8696 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 8696 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 8696 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 8696 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 8696 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 8696 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 33, refAt (2752+i.val) < 8696 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2785) : refAt (i) < 8696 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_22 : i < 1408
  · by_cases hp0_11 : i < 704
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_8 : i < 512
        · by_cases hp5_6 : i < 384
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
        · by_cases hp8_9 : i < 576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases hp9_10 : i < 640
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := seedPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases hp11_16 : i < 1024
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases hp13_14 : i < 896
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
      · by_cases hp16_19 : i < 1216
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
        · by_cases hp19_20 : i < 1280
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
  · by_cases hp22_33 : i < 2112
    · by_cases hp22_27 : i < 1728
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
      · by_cases hp27_30 : i < 1920
        · by_cases hp27_28 : i < 1792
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
    · by_cases hp33_38 : i < 2432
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
      · by_cases hp38_41 : i < 2624
        · by_cases hp38_39 : i < 2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases hp39_40 : i < 2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases hp41_42 : i < 2688
          · have h := seedPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases hp42_43 : i < 2752
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8696, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2785) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8696, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2785
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x823044b8225410420bd1071383e7c0f9208a506cc80ae417c20fd105128250c160200c104b9834dc2312009109c185064015200cf046e803cc03260629070b8243402ba08d302bd853540cca08df0325819341c0208668060c25cc2992046f0235802ac08e204730ac88178c0bce05db02ef856842b661581081882724138e09c504e5803040afa03fd0267832f419fe0d93098c83a3c085a11ab052181bec244e111b026383d1414320c530286808d40e5612fb09ab81fa4000612550038845620e570111011a825cc136e0b8906e583bfc18e20ef3003884faa0a1b07f30ad8822d2018310310a64811bc08e215a10ac88179c2b6615810239802ac08d6050d00608078c03aa01cd00f281cdc1b66157b04a180424063a122703f58089c18b609ef0265846ec2b0e096708d5813de155604f182638296c149100c18286840c4138a09c70a64811bc08e215a10ac88179c2b66158102f1811cc0156046b04b9813dc09e20b4b006081f14109e08af04a18042413de04cb08d584ddc1f3e0be100da8233c14c60aab026383d14149208d1052d822ec1ba60263000e80b5405fa030b0628806ca036b097309848353a01830b4b0a64811bc08d600ab0238811cc2b2205e302f3856842b6610310286813dc09e209c504e38560412e602270adc81ebc1b3a12e5042583e7c13de04cb05f0846ac2b3e0c4d088d8131c1e8a0aab042c82924129e0a5b04268374c20fa0263000e80b5419c602ff01858091c036a0093008082bd40e5600c105c74296e14b60aab04f782714138e09c90722814b421d604b5085b4338e1ba61045000e80b5410820b8f06e1812cc1e1d0c4d84b38298c27da0ff1042b42d2e2992046f0235802ac08e204730ac88178c0bce15a10ad9840c40a1a04f702788272c138a09c704e48560412e60eb9017e80c1406ba0b4b04278250c021212cf0467848e411a20c550463831340d8615b08626c1f14139609c504e38272422960db109ec84ddc10c612f5005442d2e2b020973075c80c3c136e02270adc809041936028d003882d2c1e8a0859012f821441b62084100808426216970967053184fb428820856854dc098c04be084d0428814d4189904f18ac08338c139609c504e3827242b020973075c80bf40602030b05a581f14109e07ed0abd8250c021212df04f480fd4192e04f10467822ec23560a6309bb83d141f3e08d105f08430415350b4b8ac0825cc1d72030f0113856e40482117703ee80a340a6a084d0131821641e8a0967053184fb41fde0856827bc1434206209cb04e28271c139214c90237811c42b42159102f3856cc2b0205df02ed8178c08e600ab0235825cc0df6010d027b801e40d96114b06df842f4109e08af09ec8250c130a09ef07ab8033c25be074304678298c15560a4908f18234423da125b0463820dc0af20b4b05148314c1d0d10bd8365801e4138a09c70ac0825cc044e15b9086c84b941096085707f18431413de04cb05558298c1582073f086382bdc1e8708590736c098c10990dbf84b983ae41f82030f064d84f6209ef050d08188532408de04710ad0856440bce15b30ac08178c08e600ab027b8338e0e6e15b903f683ac4115d073788bb81f740a7e084a827bc1434021a15b3037d840c4139609c504e3827242992046f0238856842b2205e70ac08178c08e600ab0235825cc1d7202fd018080c2c0e6e07c5042781fb42af60943096f827a407ea0c97027b813c4119e06b9045d8108c23560a1709bb851241f3e114d05f08234415370c5108a341cde2b2205e300558532408de04710ad08179c2b66158104b983ae406ba010d037d840c408e602270adc8090419c6117703ee8215c09ee053504f480fd40846084d035c8285c20fa15148286c40c4139609c504e38532408de04710ad0856440bce15b30ac08178c08e600ab02358119c12e608cd03e68215429760f9f05f082a6c0e6e145b06b482a741b7e08b504f78132c2356159f0286436fe12e60855054d82a7414c60f450471853242b0209b7012083d0c01f201070434833d41b8608d5041e8085c292d0a9d88c7823820a1b08b5054d8560414c60aab026383d14149208e3052d842f40a1a04b5050c8529408460a9d027b814620a1b08b50555828141b7e0af7057a823040a1a0dd3000e80b5404c60e6c885ec08a400e210bd0ace814b41181159f829f80fdc2b3e1107853182aac098e0a49028a8286c220d0f43842a8250c12e60eb9048e8503c05f602fd0185802a4010e00850483821a4107a0f430017812c407c60d5786ab8121a28b70a9b04e38272c29760f9f042a81f34138a09c90ac0825cc230607f3064b83ae4048209e901fa8230405fa030b01878430415fa08d507a1803e4020e123b86d8821a21e8708c104db821541286097306288451c11c60f4504b38298c27950c5184878240c01510a9b80f180754230507378ac88179c10aa09850081856cc0df607cd081882714138e09cb0a5d83e7c17c2094304e48532408de04710ad0856040bbe05db02f1811cc0156046b04b984e0411c20a63091d8460c116a00790365835a413de04cb055583d5c23560a49006780c9c0e6e0217046a836c410d213a1009e8453c0b120b4b07a18238a0e6f08e1045a82aac0d9600790531825cc218a159d039f814b40cea0af5054d831440e6e145a891dc179c0f9a09c504e38272c29760f9f05f08532408de04710ac08178c01560973091d81b2c1ad2140e891dc178c015614c90237811c40bce158104b983ae4061e030b017e809040df607cd04e28271c139614bb07cf82f841392047303f98325c13d20db301fa8230409ee06b9057e8108c11aa040d0203821a4289213a108a68240c228e08e28818c532408de04710ad0856440bce15b30ac08176c0bc604730055811ac08ce0973089084004021215b50aca815f425b60fd70531856dc098e0f4507ff856ec2b8215bd03d683f9c247610308adec3ffc1fae0a630238811cc0afa0ffb02f384004259615bd07f98132423ce15be8ae0c57042001) (ReplayFast.packedGroup 2 0xf5d041d8234c02ba0e170183803cc05e210f90238c372411bd00f38a8c821f2018b14c903e581ffc10460897044a8208417a20e2707cf81f24114a0d99015c82f8410a6094304b98040c01e60a5105298292c0fe2083b087b80214003600a9017e802b4018a0d3b06d78258c12aa02f10095802fa01e714c904298040c130a08db025481f2c0ffe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7cb03ff8208c112e0895041082f441c4e0f9f03e4822941b3202b905f083f44144a0b0104298030412e600c5043e8293c162e0d3708c482374136a14170a138219c088a) (ReplayFast.packedGroup 0 0x5df802b855020bb708db045280ae42a6100c58a648236c0952))))
def a0 : List (Nat × Nat) := [(96,0xe905a02a414009904301c4052014), (98,0x6402d01520a004c82180f00710300154052014), (121,0x1f20e005b828013208103e81c40c0040), (218,0x3c016807d03c81c40d006102800d4052014), (568,0xf1070030416e0a004c81f80c0040), (632,0x7e83b019e0cd06483041780b8058029014009c0460214098040), (635,0x3f419e0cd06483041780b8058029014009c0460214098040), (646,0x3e01e00cc04802000f00710340184052019), (749,0x7803801aa0c805c026410207803881800a00410148090032007), (751,0x17106402640d005002480e00600290120084032007), (923,0xc905a02c01400880428130068010), (1325,0x1fa0cf06683241820bf055827010a04c), (1357,0x3241880b404c824411007f030817c090034), (1358,0x3f01f00f003c01c40d006102a814006a030), (1574,0xf006082f416808003c81c40d006102a8140068030), (1576,0x9401a008e03801800a4048007), (1707,0x30417c0b705802bc14c099047010005c021), (1846,0x19c0b403f81840be034), (1953,0x1fc0ce05a01840be034), (2179,0x3f41a00cd06203041700b0052028012408f0460228098040), (2333,0xf806b83241840b8051028013209204501e006c018), (2605,0x1f00f007003241820b805a02c014009904402140f007103401840aa0400148050020007), (2767,0x3e01e00e006a03341920c406082e01600a4050027012409104602281100800308154098040), (2784,0x7c03c01920b40548280132088043021010007f03a01c40d006102800e0060014)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x897039582324064609b50512834dc01220587058082f44112a082104b9803cc197a009f007c8041c014208670210835341aee0fef05b9811141e2a048904e780fe404a6024f017f820ec11be04c70459836f4148a051508fe82bdc0a7e0127045f84a940fe10cbd842982374131a032304da8236c0b0e07c903e581ffc10460897044a8208417a20e2707cf82f841286097306938346427020301012780ae405e608b3073a82df4152e08bf00b380b5428a60f4d046f403ce11b606ad08a1803cc16920cbb854a85152080f14c907e882894112e07ff041181f2c018208db025480314022e00630527834dc0b0e085304a182c0412e60735037d81d04130a010306a68140424a20733054b822fc28a60f4d0a638237c20760663033280b540d420743046e8033c136a0eb2808bc1ffc112e07cb041182c0421e607f105288462a00c714c90429821f402060985046d812a4018a058703e481f2c0ffe0823044b8225410420bd1071383e7c17c20943058083f4401820973039582324080e0099015c8028c00c60a5105298292c0fe2083b000d80364025608df07728045c064e08dd0067826d42766030101278411c1166021b85be822fa025702d709d84045e10a6087d04c28236c0b0e0fd10772804ac064e08bf00678494402820b6b06a64036610a60985046d80f541d36103b0330819140c82064301938234c10ce00cf00228045c235100638a6480304104607cb03ff8225c1fa200c5046d81cac11920407015c812a40b0e0a250580834dc00c606ff06a68371c0a021251030981d3c152e06630037c531c28a500638a648030410a6094300628236c0b0e04a9043e8040c104607cb03ff8225c1fa2072b04648101c013200a30512834dc01b20985058082f44112a082104b9832ec00de08dd04da8502c2766014101be837d402660b0507838018c12fa03f908fe401be29920973006081ffc112e07cb041182c0410a6094300628236c0b0e04a9043e8040c1fa2072b04648101c013200a30512834dc01b20cbb015c826140f920895041082f441c4e0f9f05f0832f419c608df067f822cc1cea0b7d054b822fc003a021b00b38258c174614530016801bc19ea0c1506bb8011c10cd0cff8a64821f40952058703ff8225c0f9608230580825cc136e021b045f8494413a60d4d078384ed416d50ce38429821f402060985046d8161c1286089703ff81f2c10460ee5034581874064e0623033182c44151200cf03208190c028208670a2a804cc16d613950515817f4023a0d770a4d8120a197b14c904b9803040ffe089703e58208c1602085304a18031411b605870254821f402060fd1039582324080e00990051828941a6e00d9065d80ae4130a07c9044a8208417a20e2707cf82f840d860d4d06e3849440a7e08bf045980074136e012b010d8237a19770853043e8261411b607ff04118225c112a082105e88389c1f3e0fd103e581f240fe209e9075880fd4192e08b3045f826dc2182021b046f83b9402560327046e82d2e049e0d18810dc21f405aa02f30182804cc023e011b0893404ae11b607c903e581ffc10460897044a8208417a20e2707cf82f8410a60ee5034580c9c0cc600cf03208190c11a6086700228058c181d00d984298261411b607c903e581ffc10460897044a8208417a20e2707cf82f84078602eb01ea83a6c207608dd033082a540c8a0641032180c9c15d208d3043385154019e0a2b02fe8011401b200f50075804ac023a011702418526c1aee021b002d41cae0952058705808532407fa04cf0aa783a3c1b2606fd037f83fda080f14c90429821f402060985046d812a4018a058703e481f2c0ffe0823044b8225410420bd1071383e7c17c2094305808030412e6040705288292c0fe2083b06b48021427f600a9033083b94027a03d507868237a080f14c90429821f402060985046d812a4018a058707e882894128607ff044b81f2c10460b010060825cc1a6e0091020382d2c0fe209e905b784e040e5608dc85a5c214c10fa010304c28236c0ffe0823044b8225410420bd1071383e7c128607cb03e4835a427f600a9033283b94027a08df009982dac02360d7702468219a0e5714c907e882894112e07ff041181f2c018208db0254834dc01220853043e8040c130a00c502c381f24112a082105e88389c1f3e0be104a182c0412e607f104f483ac407ea0c970459826dc05e21329017e80c041a9a0d770628802a4019e0a170003818a4197605010332811240bbf056f0a294101e10a60103046d81ffc10460897044a8208417a20e2707cf81f2c0f9203b501ea83a6c11be066103208190c27f6086706b3835a408420d7703f88273c293603f48062c53240f9207cb03ff8208c112e0895041082f441c4e0f9f05f083f44144a085304a182c0401820973045280ae41b3200c500848177c080e0a4f0252834dc256200910054802b401b6019301a884b7c0302017f046e824240e5608c9026f833ac1b260923001681fc20e570a6308678214c021208a5015c81ffc063a14f7058b80d120bbf08a500ef8462414a207f08203c532410a6087d04c280f2c021207cb03ff8208c112e0895041082f441c4e0f9f03e4822941b3202b905128250c1602097302ef8232407fa0e130459826dc0e560463024c812a408da0867097084dbc2742133d072d80be41cba013d03bc80c5c0dfe02e10469804cc212608dd02b981cb40236083b02148237c090a04070517828c41bd60c3c8395c53240f9607ff04118225c112a082105e88389c1f3e07c904528366405720b0104b984ac42a820e5b052981bfc1a6e149300488234c0152015d059c4177e0212094309fb40316299207cb03ff8208c112e0895041082f441c4e0f9f03e4822941b3202b905f083f44144a085304a182c0401820973046d812a4018a08c902bf8553c07fa06ff00838384c116601d302ef8293c24c60d370a97802440d86140f00548450c015a0e5f041d4177e114a01d304db8041c0572094304b9821f4130a05db01788177c2805) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30100a08237428a60d4b00998531c0ada0775016a81cbc1aba08de8031c031429920fd1051281ffc112e07cb041182c04018208db02c3812a4022e00630527834dc080e00f303ac81bfc0d520b2706bb8093e16920489050c81bd4024f14c70a23403ce29920853046d812a41fa200c5008b8018c149e0407058b82374131a00c1041181f2c0ffe) (ReplayFast.packedGroup 0 0x1e707010395835341aee08c9028084944279a1381054b81d44117e))))
def a1 : List (Nat × Nat) := [(49,0x1680a9050026410c0780388180052014), (55,0x7b83a01cc0d8067032418e0b80500264110086042812008c018), (98,0x1900b405482801320860388180052014), (108,0x1e00e807003601700b404081e00e206002a810407002f0130090028007), (121,0x3e41e00e807003601920c206002e01680a90538288140099049022811008604282000f207103401800a004802080f007003501800a4048014), (139,0x1f20e006482a414009904281c40c0051), (147,0x7b83a01b00c905c02d814009e04c825c1100860428120030016), (149,0x6002b810007f038810407803801800bc04c00e), (269,0xf9074038019a0c90610288132092045018009c048), (295,0x2000f907883a01b00c906082fc1700a90538280132097044021810a0780388120052018), (751,0x3dc1cc0ce063825c10c046), (917,0x7c83a01aa0c906102a41440a004c824811408604281c40a0029), (1445,0xfc05a02000fa074036015409a03c01c00d4048014), (1629,0x1ee0b6057029c10c026)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb17816480b3c1f450a1987eb82a94188a09b704a1840b405720973005480bf4052a0193017c855cc051a0181029d8214e035e100883b1c28f4147e0c3f050b82caa0e470a6d053383bfc25420cd6808ac311422420fd9008180f441286102d015c8417c12e60eeb02cf83fcc238e09b7075c8248c0612030f0aa08067c0342153d0146403ce018200630816844841fb2010302a6832bc018a03d1015c825cc2992077d007980454139a1135003c81b6c26150115881680ae400c600c5089081df4036a0fd70aae808c41fb2010302a68261407a2094304b9853240ec60fcb02bf818942a8612eb03b78167c165e0ff30a9f801b400ce0eb9034580c04060a030f07ff8033c01aa0ea701468046c022a031103918096c2aa90763881680ae42242077d00da83f5c04620fd900818153407a20973018e84f342a02150f018080a5c06a601410622827ac15560d4b01a683a9c251a0775019f81cbc0722028d07ff81dcc0d1606808062c44841fb2010304c28018c07a20943081680ae420be00c104b985324200204a900628005c25461013096480f642a02007906c682e8c1f960df502bf80c14027a013900a0839fc05f200a9069d8365c019e00d507eb826a4120e063104de80c841f2a0ee5016383ffa018b100102548018c205a112107ec8040c0a9a098501e88250c057200c104b98532401e60caf00628278413c607bb089a853042a02007907e5837d40afe0305009e80504015200cf0048818c408f20ee50330829041ffe073b036b8184c268a104e839dc3f6407a20d4b0a858495c2039054d87ec80f440572097305288294c188a018b803c805de00220d8c8079c3f642242102d069983fec29be057f07e540316018210010254832bc22420fd900818261400c603d104a1840b412e609cd0062822440afe00f3037f838c41cfe0fd700bb81b5c00f2001106fa804e402820029006782c940c260d1680bbc40041cfe0fd70541832bc22420fd900818261407a209430622834541fe609b70124834640c620d170772819940c260fff01f882c8c147e0479024683f4c2136131f008bc0f8c201100f38800822440afe04a9089083f6402060985003180f44205a02b90060825cc29921547031284bac1dca059f07ff83fcc2a160eb90a0184074060a0079075383114238e011b051f83bbc1fa500c58800812a422420fd900818261400c603d1081680ae4018209730a64808942a020c45006281da41a2a0ff301208051419160323019383f5c0d3a0aa50330815ec204a11030804814ec19aa146306204031629920973081680ae400c60fd901e8844842a020c450a6f80304200204a906578273414d60a67008182614128613810a7e83f5c2abe09eb087082aac251e100900628299414be00f3095c81d8c23a900f38816831e408561025050b8440c22fd00c587ec80f4422420103081680ae412e6098504a184e041fae1001011285404188a14fd04f58532c1ffe068b0aaf8402429be14cf07b2815ec2a06102501938317415f900638060825cc2992082303e482084112a07cb03ff8225c10a60bd107e882c0412860e27051283e7c018a0063015b8042401e60a4f0252834dc01220b1700bb8045c0a9a08c9018e8062c231a0d69089e802a4080f08d30116c0d4419cd018b80c58564a043304a504a181cd40df6073b08dd816241b8d01778a6483f44144a089703ff8208c0f9600c1007981294149e0d3700488018c056e00c50580825cc043204070116805dc1431022d8429804240ffe0823044b8225410420bd1071383e7c128607cb03e48326419de08dd06b4850c202ef14c9052781294162e0a25044b81ffc104607cb069b8214c021202b704a182c0412e611ad0a9381624045a0d4d028082a5c230e0176858bc433c077611ea8203c086429920fd105128225c0ffe082303e58030401e604a50527834dc01220741065e4086601e604a505278532410a60063008480adc018a094307e88225c0ffe07cb04118030412e6077d08f781cac0e8e08c9058b805de287608dc8079c018c056e00c50a6481f240f9607ff04118225c112a082105e88389c1f3e0be104298250c16020fd10060825cc10fa03cb00798045c0a9a08c908dd805dc043208d30203844f408da118c8203c2894299207ff044b81f2c10460b01020380244010a0ae58702820ea0a9b07ff044b81f2c10460b0101fe8133c1d1e0d930572822ca080f087d0429804240ffe0823044b8225410420bd1071383e7c128607cb03e480c74279a11bb09988036c0b12017700548371c1ad2054d03f8403ce29920853043e8261400c603cb008480adc018a07c903e581ffc10460897044a8208417a20e2707cf82f8412860b0107e88030412e600f30231812640952046d04338021c080e0cef06b4802a4267a013d018e804cc272a08c9008d820ec28860cff89a68237a19df0cef03f84101e29920853043e82614079602b703ff8208c112e0895041082f441c4e0f9f04798250c0f960b0103e48101c1192057d01fe8133c1d1e0d93045983fdc28020d990979403ce2992087d04298018c021202b7006281f240f9607ff04118225c112a082105e88389c1f3e0be107e88289412860b010060825cc01e604790702828e414a2083b076781fc4010a08c906b483c84279900f380318532410fa03cb015b803140ffe089703e58208c16020fd10060825cc012200f3065e81d640dfe0cff04648344e0afa1318867fc214c021207ff04118225c112a082105e88389c1f3e094303e581f24279a11bb006d8162401520dc706b48338e0a9607f0865ec018c018a14c903ff8225c0f960823058083f4401820407050cc23240afa03fd026784c641d1e0d93037e83fda080f03cb042980424056e07ff04118225c112a082105e88389c1f3e094303e581f2412e613cd08dd80c0401b60589011680bc4015209b706b4822cc1a2607f08079c532410a6087d04c28018c07960109015b80314128607ff044b81f2c10460b0107e88030412e6058703af81df401e5) (ReplayFast.packedGroup 2 0x231089082614020609730a1783f5c2b5e094308b2803040a9a0caf04e681c8c1dd60b2f003a838c42986155d003c804540b3e0ff302d080c4406360eff082f81a340ec604790048828640016000707c482c940602030501ae803541d4e034703908038c1657097b0a2542c961fae0aa50622826dc0622031b077f8417c05f215730591c14ec2012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x54d06578261412e609cd039183bac0b3e0b2f07f9801d4136e011507ff8488406ba035b01aa80be4051a03930753404562992102d015c8018c1fb203d10079856a4018a) (ReplayFast.packedGroup 0 0x8ac45942b5e14c90ad4803040206))))
def a2 : List (Nat × Nat) := [(49,0xb405482801320860388180052014), (98,0xc806002d01520a004c82181080780388140052014), (121,0x3e41900c005c02d01520a004c822010c0840388140052014), (138,0x3f41f00c806002e01680a9050026412408a044021810808003c81c40d006102c014009204101a80a4048014), (139,0x15e091047821810804e), (187,0x1e00c004802000e2068028012408203801800a4040011), (197,0x1e00c004802000e2068030814009204101c00c0052011), (268,0x3e01d00c906082d01520a004c822010a08003c81a00aa05102080d4052014), (278,0x9483e010007903a01a00ae038), (515,0x2520f8070035810007903a01a00c0038), (678,0x3001620a904302100e20610280124070029), (913,0xfd06e035418609903c81d40a8035), (925,0xb803c01800b0055029811c08604201fc0e2068030814006a029), (1065,0x19c08604201bc0be047), (1394,0xe807002e01520a605202200c002e), (1419,0x1e40ea071037813c084035011002800c004), (1425,0x3c41a209104302100f207503881bc084035011002800c004), (1429,0x2640b203900fc06c033), (1649,0x1e20e006883240c0010), (1655,0x7883801920a004402140c0010), (1663,0x3c41c00b005782a814c07e030010407e037), (1673,0x3541920c205c02a41440a004c822810c018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x863045d83e7c17c20d990860805641ee613a082dcc040c1286007900088095e1c960df48072c0304018a0a2501eb83af40122010304c28250c0952006301e8825cc299200f30003800542a9e02570a6e83aa401ca00cf0180805041a9e0d4b0753837d4209a006d038f81c940eca044d022283d741d6a03970a5f816e42a16083681cbc272c1392068b01cb80b4c0c860ae90311817fc1e91076584e28271c0f6614b5099241c96000e104d000a8272c138a09c9008e8046c022614bf024781f5c0fc60d1d05f481e8c294e0d988247c1a2c144a03d7075e80244095210e100ab8123c0e4a04d680abc43840d1609c906b08055c09ae06550343c190429360422826bc2714138e068706ae807f6143a0ac480abc1a2c1dca066702bd82a5409ae14548072c031429920063051280f5c01820ebd0048803cc000e0257075485374095200150aa78040c130a094301e88272c1392097300728245c122609150492824ac125a092703dc81ea4122207c503d184e04062a032508e4841340f86071f08fd83a4c11d60d7906a580c2c183a01b700ab83c1201cb00c50a648018c144a03d7006083af4012200f300038095c1d5214dd0254800542a9e010304c28250c07a209c504e3825cc1b320f9f00fe80c04060a030f006a83a9c1bea097b049e801b40eca104d031481c7c26ee00e50a5a811141eba02d302dcc16e40fee150b03ed416e607a208f304e28271c21c211c90a844039612f6094104e383e7c130a00e5008d816e41f4d076584a18040c130a00d504a08502c0fda154908e4822ea0b7309c707cf8272c13920629038f81a2c1dca13770333815ec27020a950a2a8135c0fc614250a53407f6018a09c704e28532400c60a2501eb803041d7a00910079836641f3e0007012b83aa429ba04a9000a8553c07a208f304b98353c05e20d4b0826826cc0c52071f09bb80c5403fa14b502228477c07db0fa70169c1a2c217d01fd80628532407ae02570a6e8018c144a00c1075e8024401e600070754825cc1a9e104d038f80f4405e209b304d88352c138e09c506cc83e7c002a010304c28250c095201fd04a081f5c01aa11c900a08206c21260dd3040483e9c0892076480fec271c138a0d9907cf812a4002a154f09bb8001c209a09cb04798272403fa07e30a1083e54133a02cd04d380b3c05a202d307d381fac0fb60ee502dc80fb40af607d38a288354a03fb03d101eb823cc12e610e108e481f4c1f2a098f04c982644132a088d05b88061c0332020300e1837d403fa027b00dc41f4e07ae11c9051283af40952099d016680b3c05a20fa7041a81d961dca068b0222815ec09ad071f853280fe40b4b05a50a2b4135e139609c504e38272421c2149b01ef810ac2a0e030d84e98325204af04a900628532400c60a2501eb803041d7a00910079800542a9e010304c28250c07a2097304db8500c1d72148900368019c06020305018680c3c019e00d50753826f409ae0765038f8095c122a0911060e4095e12f609410003823cc138a09c706cc83e641f120f9f011e8512c051a011b04cc8095c1f4e0ee502bd83bec118d04d780818261407a209730abc85414064e14db02bd83b9429b100f3808182614128603d104e5823cc13920973005480bf4052a00db009e8064c1d7202f106a58033c01aa0ea706fa805fc030214110a6e826c41366094104de824f412f6006d026d8269c1a920c2b08d5823ac28ce11fb04748389c1d260dd705e28547c21720bd505eb4031600c609730816844841fb202b904a180f44130a010302a6803140462001700798126409520fd3026b844d42982007909b7837d4068e013d00a0802a40b4300e7006a4135e09ae056383d38551209af14c90031840b422420fd9008181534018a001701188168401e604a9024c83f4c09ae14c3015c8250c07a21165018d856bc2b520985082f8030412e60563003c800442aea06d706fa8418427ae106d00cc8484a0ac7112107ec840b4057203d1011882cc4285e0fd704a18459412e60c45068a83fcc14fa000b000382a1a09af112107ec840b4057203d1011882cc412861165018f850bc1fae15af0ad48040c12e607d3072d827c413e607a708d8831241fe6057302cf840940ac60e5d026b80d5c26de0e43000582f921663010304c28250c0602030501ae82c9601aa0ea70591c038c068d0a8784db82a9420be02f9017082a141ffe068d05918186a150b09b7079480b341f450a7d84db840b40572023107ec80f44285e0fd70552844841286116500818261420be0973097084dbc250a02f901a380b84065e033307ff81a340c36053b080480b241f460159050cc2ce4274107d38aae8435c1f3e12cb0a6184484205a0231015c83f64128603d108b280c44285e0fd70ad7856a4134a096904db83fcc0b3e132103918273414fa0a85054382d4c0fa600110a9b41f4e22420fd9081680ae4046209a504db83fcc1362094301e8845940622031b0ad7856a402060985082f825cc2abe07d308048002c000e1539090883e5402ae018684d2c040c130a03d104a1825cc1db20dcb018080c1411cf00d5007183a9a0fa70c450890840b4046202b907ec8250c07a21165018d8040c130a105f04b984b8426de0edd072d8352c068e09b107f98269417be155f087082f7420120bc70a9980b6c11ce006d00338407416d20be701ef82f5c17d6011585e0834fa002f102d0118844841fb2010304c280f440572105f04b985324002e12a3080984b2407b21501003c84c2c268a0b3107e5837d40efa157501a2804e40332031b0aab403ce00c6102d0062808c422420fd9008181534130a03d104a180ae4018209730a64803cc2b52142f08b283f5c1dfe05a10699838c4022a11350a60801e41bea0b2f009e80d540b4600a901a38024423b6047903e9829040ec70a3d063141686205a0fd9008181534130a03d1015c825cc299206ff000a801d4262214030a9983fcc06b7155f080440456018a102d015c8018c04620fd901e8803cc285e0fd708908250c0229) (ReplayFast.packedGroup 3 0x1956095206ff0aa780244139609c504e382724299204d7054a8190428aa149b01ef835dc158a0655059b81a0c0eda0ca683d9c25cc07a20a2501eb83af4012205b9008182614128604a904e5823cc138a09c704e48532401520295006d804f4032600cf006a83a9c1bea077904a0825ec127a006d039281f140fda157b0457842d40c2608bb044783d5428fa018103d4c05641f31072584e582714138e09c9076381fa4216a13f48072c25cc00c603d1006080314144a03d7075e802440b72010304c28250c095209c504e38532401ca0225011985264043a154f02108108c118e07c503f6855e407f20f5d08708472426ee))
def a3 : List (Nat × Nat) := [(11,0x1900c005a02a413208904302100f20710308140052014), (98,0x6403001680a9050026410c0840388140052014), (114,0x3e41e00c806002d01600a9050026410c07803881a00a004902080d4052014), (121,0x7803801900c005a02c01480a004c822010a07103401840b0050024810406a0290130050020008), (138,0xcbc5d3), (171,0xff07e83e41d00cd05f02e016c0b0053829014009c04c824411008604281f80f807801b8098030010), (254,0x7f83f41f60df04e024811e08a), (299,0x6002000d004101c00d40600290130090040008), (361,0x7f83f41f20f407402e016e078), (390,0x3f41e80e8072829012a085), (429,0x6682c0140088043021009c010), (459,0x7f83f41f20e807302f81700b704281e00de03f), (502,0x57f07e83e41e80e805c02dc0fc078), (583,0x1fe0fd07c83a019a0be05802a414009c04c824410c08503f01f00f006f01b80a4030010), (619,0x2000ff07e83d81dc0be04e023c10a07e), (689,0x45021810800b), (720,0x2680b403b80f007003701a809c048014), (722,0x3f419a0bc050027412808c), (732,0x300100068030812408203501800a404c011), (810,0x4001fe0fd07c83c41dc0cc05f02d81520a70500270132091047821810a07e03e01c406e029), (835,0x7f83e41ee0d805c02d8140099047822006e018), (911,0x3f419a0a004e8264118085), (914,0x5201e20cc064028011008503401840aa05002480a4020008), (945,0x3fc1fa0f4076037014a07c), (946,0x2d813808502480d8052009), (980,0x16809e049023810807402200f0070014004), (985,0x3e41e20e806a03301900c005a02c01520a004c82140e2068030814009204101a80a4028008), (1001,0x3b81cc0de06b033c19a0c8047021809c046), (1139,0x28013406002d00ee06102080f007003701a80a4048014), (1234,0x7c03c01800b403c81c40d806803081600a004101b80d4052014), (1292,0x6401a00b005002481180820370148090010007), (1346,0x17004001fc0f207503881bc0d004d024810806a030011002800c004), (1425,0x2f00f804001e40d005801f80e006e033), (1426,0x5e028013407c030016808003c81a00c205802080f007003701a80a4048014), (1432,0x2e20f806002d010007903401840b004101b80d4052014)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf5014c804ec02820ac1002d8033c04c600410193822ac05a6085c85efc36e4114211ab038f845cc09b608a904da827fe06460933812184f9a0cd709cb04e48444413fe0933050b84f9417ce09130a4c808a4084500e582548018c07a200c501eb82714138e00c104b980394109207af06ce83e7c17c20d99059c801e40cd60a51052983634261e10cb05eec4ba417af0dab09c7419ae00f209c5042481ebc138e0d9d07cf8366417c204a901e880f5c12e614c909be819ac0dfe06d70aa78213c044a115109cd844341096084d01218091c13de0aa702978215c15ee069d026d8186c1fd20bd582fb820ba0cd7007904e2821240f5e09c706ce83e7c1b320be1025480f4407ae09730a6484c442a9e084f011283f3421b2084b042b827bc1556071f081582f1c27220531041780fdc1ac603e1081a805fc1f8610b706d58136c10b2066b042881a2c1eba12e90a7342f1e138a084903d78271c1b3a0f9f06cc8213427fa0b71800e840d2167307af04e28271c1b3a0f9f05f082124095203d101eb82894139609c904b9853240fba09e9052880fd41d7a0db7042680564004e018b037f834542a9e084b0427826dc22060a7d050ec21440e4e085880c5c0f5c138e07dd04e48271414a209cb04f480fd41b6e084d042481ebc1b3a0f9f06cc8289412e614c908e0836e4109e13fd01838064c05e20d4b04ae80b6c274211288072c018c07a200c50479825cc128609850081803940f7a081304438062c00f20df5018280504019e00d504de8287414a20a5305258363405e20d4b04198000c136209b3016883e52143b098500818250c00c603d104b98062c00f20df500a08033c01aa09bd009c804f405320305007281ef4095200c501eb82894138a09c70060853241d7a00910054835a40006000d07cf8553c11420ac10a0580c9c064a08a9050e81a740cc2057b02c58228c165e025d012f80904113e0a87845584a5411390a1d84e48272c102608870713823ac11e607bd07c2825cc2b1a02f106a5827bc0e3e09630782835e4222202d1044f824cc106613910a41800aa031700e504438204c0f7a010304c28250c0952006301e88031407ae0a2504e5823cc138a09c704e48030412e614c903f3827a414a20db301fa83af41b6e0091044f8062c0dfe0d1503078184c0c1606bd0aa782274114209b701208287401520fa10628829f40cab0655068d822a20cab09c5035e83b2c14a209e9051281ee40ca90a7d816a8451c061602f8832ac22ac09ae0655032182172143b02fd014a80be415fa02d504f9c228c1156072782bd83512031700e5006280f5c138e07e704e48271414a209cb04f480fd41b6e089f0060828941d7a0091008182614128604a9003180f4412e614c90a74836e411421381045481c7c031600a9039380014004e0c51076584524115609f101938033c06020d4b016d8123e091e11a484f8c1f9c13d208a9038f822ac05a6015780ab821720e4f0887040981ef407a209cb047982714138e09c907d082f840452007507cf8244c1eb60287088882f9c04ca09ff09f24062e110e081303de8040c130a094301e8825cc05fa0295006d804f405e20d4b06e98033c01aa0ea706fa826c4136602cf045580c9c062a093d04bd801b41f360ee502c5842e201cb0103003180f4412e600e505288294c031600e505258294c14a20a390081826141286006301e88031407ae0a2504e582714139209730a64852740f4607d703f181f6c1c4e150b047581fdc0e4e07e906dc81fb4044a13810489852dc0e3e092d03d98529c17c213830aa08033c05e20d4b018a8265605a20f0483d9c272c139210fc8393c52740206098504a1812a400c603d104e58030412e61403075c801d4060203050aa78033c272a07ed019380c8c0fbe02d30a5b403960206098504a1812a400c603d1006280f5c144a00c104b983af4012205b9007281bfc2a9e0727068a81fb40f6607f504da84abc1a3507b38a64825cc00c603d104c28040c095200c5007281bfc2a9e00c1051280f5c1d7a009102dc81c9c1a2a07ed01128244c13de071f049681eca1227006d012282cba0f6700c50393827bc0e3e00e5034e825cc00c603d100608289407ae0ebd0048816e41a2a07e303eb81e8c0206098504a1812a4139609c504e4802a401b6013d00c98033c01aa0ea706fa81de412f6006d0330834740af60be903f78529c2ad5072782548031401ca06ff0aa7825cc00c603d100608289407ae0ebd0048816e40206098504a18272c11e609c504e3827240f660007094f826dc0e4e104d0933834640ef2032303e281fb42af60d9904f480fd4216a061307cf81af40cc2137702bd827d407f21449021581114107306f50a2341c9e018a08f304e382714018200630072812a40dfe154f03d98001c253e097301e88289407ae0ebd0048816e40e4e022503f68244c107107278062823cc138e09c500608018c01ca04a9037f8553c0f660007094f825cc07a20a2501eb83af4012205b900818261429920727041c81fb40fbe024100a282cbc1916006d03bc824b41dd203f90246810aa10730aa50003812a40dfe154f04b980f44012205b900818261407ae0a2504e582714138e09c90a64827a41b6603f5085a8182c0d7a0ecb03dc81d94088a0f5d0a2482874132a012b041b820d42206083884cac52fc131f064306ae41c9e0d3a08f304e382714000e129f025481bfc2a9e0973003180f4401820a2501eb83af4012205b900818261429920727048981fb40482014505978322c00da07790330815ec125a09f501fc831dc0855092d84e281e8c1b3214a703f181f5c139609c704e4843ec284109138552823cc138e09c5094f826dc095206ff0aa7825cc00c603d100608289407ae0ebd0048816e40206098504a18272c139209e906d980fd4216a060b035e83b2c0f720913008d83a9c060a0141017c83ca4019e00d5016a80b34128209bd03e18223411760925819283e52122706550a5f41ee613ea0a650852851220cab0727034e81dfc0ca9) (ReplayFast.packedGroup 2 0x369045181ddc16fd0157845580f5c138e07e704e48271414a209cb04f480fd41b6e0a25075e83b2c299214e9044f812a412e6048f04ab844dc1066044500ab4123e115614c901eb81f9c14a214e904e382724138a09cb04f480fd41b6e089f051283af412e60e77024780bca13e307e704f4836e4114203270191827c217cb084904c2808a400ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9cb04f480fd41b6e00c1051283af41d960063025482124299214e905ef836e41142089f04b9822ac0d1609f1006780c04052e00dd01be8055c136a024301bc8357c05e6) (ReplayFast.packedGroup 0 0x6ec0f5c138e07e704e48271414a2))))
def a4 : List (Nat × Nat) := [(110,0xfd07c83c01900b4054828013208604282000fc078038814009003c01c00a404c02400c005002000e), (114,0x3e41900c005a02a414009904301e00e20680280104052014), (197,0xf006402d01520a7050026410a08003881a00a004101a00a4020007), (810,0x2000f907883b81d80ce06603201680a90538280132091047821810a08003f01c40d805c02a812007803801a80a4048014), (821,0x2bf83801900c005c0280138099047822010a08003081540a004802080f0070030), (915,0x7f83e41e20e806b82e0132078), (985,0xb0209c042810804401c), (988,0x3f41d80ce058029c14809d047823010c00e), (1052,0xf106b02d815209e04b82180e2029), (1161,0x70030010006102c01540a004101e00e006001d), (1170,0x1d40e406a0330154084035011002800c004), (1174,0x4e024010a0490148070020009), (1177,0x7e035010007d03a01b00c205802a8110078014), (1223,0x7f83f41f20ee06f02f816e07e), (1226,0xe0607203881bc0da02f), (1273,0x1f20f1074032017009903f01e00ac048), (1279,0x7e035010007d03601840b005502200f006a014), (1294,0x1f20f107402e016809903f01e00ac034), (1342,0x6702000fe07103601a00c2050027811806000e), (1347,0x2000fd07883a019e0c805801f8098048), (1436,0x1f20e806402d01520a004c821810a07803881a00c205002080d0052010), (1464,0x5241e008003881a009e0490100044010007), (1507,0x3c019c0c805a021410007103401540a00340148080022007), (1514,0x1e20ef06782d006802e), (1515,0x14807c83201700b705a028013208803401840a004901a0060010007), (1518,0x5201f20c805c02d014009904401a00c205002481040720340148060010007), (1519,0x1f20cd06402e01480a004e826411808804282000e206102400f006a014), (1522,0x7e83e41d00e006403001700b404001e00c2055028013c09004101c00c005202400c8050010007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d00868018c079202b7006280f5c144a0973025481df40e02154f07ed805dc109208a104c2806d4063a13cd045480c0406a60141075c8352c069a0ea70738822740eea033f039780e4400f209ef05ef822ac0fce068b05288135c07e90177804e81df4021a006301e480adc12e606bf003c81b6c02ed06bf803180274095200c503808553c1fb6077d008680f24056e09cb04b9853240d7e0a3905288292c0fba149d03f681f6c1286098500da852dc279a091301808036c02820d4b09fc83a9c0166071f0496802a20d7f009d03be8018c079202b7006280f5c144a09c504e3803041d7a06bf03d78367403160fb4835fc0304018a0a2501eb83af401220063004e812a40e02154f07ed81df4021a03c9015b825cc2992098500da803cc000e104d035f81fb4279a09130180824b427f2077784f681c7a0d7f009d015b8018c0efa01b50a6480314144a03d7006083af4012204a903808553c1fb600f3000384134138a09c704f4836cc07ea11c1029881afc1d96071f03bb824fe0f8a13fe83bbc0adc0efa01b50826804340792031d09e680c0406a6014106a580d341d4e0775019f80e44297e04bf83458135a013b00c501eb82714138e00630060825cc013a084303da821cc26ca0881015c83e7c09520be106cc80f840eee0093007c8041c10b60f5d043d836ac02ba030700ca8063c097e0a5105298117c14960831000d836bc1822096304aa8103c05e200bf01d9822140da706430656412fe0f6a09c504e384d941f3e0be10439836640572088101eb812a41eba087b06d58063c032a030700ae8553c10f202250512825cc29920ebd0226811141062001b06088103c085609d304e7812fc0da606d7072f836bc10ea0963055380be405b602df016b821dc110a052f0486c1a440c3506d38418821cc0572088104b983be41a9e0d4b04ab8220c05ae00bf01cb82212097f0831000d8271410e607b504e384d941f3e0d99015c836ac0386018f00ca80574110209cb04e4825cc078203b304418221405a6061d070582ba40da60daf04aa802ec017e0397825f80e5a0da709c5043981ed4138e136507cf83664057206d70a7681b440da60e6b043b41b4e0da6018283bbc030400c600c5004e8210c110207b504e28271c26ca0f9f05f080f8410e60d99025480ae41286097303bb8294414a60a4b041880214015202fd00568064c1b5e0dab04b1821ec05e2057b03c041dde018200630062802741086088103da82714138e136507cf82f8407c2087306cc812a40572094301eb8289412e60ebd0048802a405fa00ad00c9836ac10f6057b03bb81e04121a08790aa7801c421d1090d84e2821cc0f6a09c709b283e7c1b3202b904218250c12e6022509f98507428320e17043b821d4110609090555800b412c602f1017c814bc0d3a02e1030d41e06110203b301e982b8411090777844081ed4138a09c709b283e7c17c2087306cc80ae41b56087b02bd8289407ae0ebd0254825cc299206d703618353c2a9e0f5d0441821e410b613f30a76821dc272210510392c191c0cd70663031b8199207c309c5043981ed4138e136507cf83664095202b904a180f5c144a09cb04e4825cc0fc209e9052880fd41d7a0db70048821dc004e0159006e8064c038600a9007c8041c10b6044507ae820c410f60183816d82be201bb09c5043981ed4138e136507cf8366427e601830675821e2013b00c501eb82894139609c504e38272400c600c104b98532407a2009d045381f3410aa14bb015c8250c02060f9f05f08366401ca013d00c9837d400f207f304f48294407ea00dd06db83454233e072500c1833ac119900e581eb82894015213a109ef8126410d100dd84e381fcc139209c504e5827a407ea0db704608229c0f9a14bb07cf8366410aa010304c280ae41132082501e8825cc23820db904668089427e61533048980a6c00ce10b90a9a4027600c603d10062823cc12e600e5004e80ae4014202a701588028c109207bd04098221c130a00dd003c837d4060a013900a080354019e09bd01f08294414a60a4b05d1834ec10660fd5017940f8601ca02b90424826140142009d003180f4412e600dd003c837d4028200cf014c8028c095200c500608532407c206ff036b81de42a9e13450450822741582140b0326822a4113e069d02978363c0cc208ab02bd8123e04be08a281f0c03940572084904c280284013a006301e8825cc01ba007906fa80504019e00d5005180ac4054e009902548031407ae00c101f08228407fa154f070981b0c276a089c81f0c289407ae0ebd04de80f4412e60849003c837d403520141009c80a64060a098504438204c0f7a04a90a6482b042816032704548123c0c9a089f01f084ed417460d3b001480bcc127e091b0335822ac04b602d70561820cc1f3604450063821720cd709ef05558272c1392068b07728199c0b160a9505978091c1cce1007059b40f8611520aab003c82614095203d101eb82894138a09c704f481b4417be13910298820cc07ee0fc301f0822ac0cab14ff085b4193604c6025d04558228c0af60ee48247c01e407a2089d04db824740482019f00f782cba01bb00e5015c82124130a00a1004e812a400c603d1006280f5c144a09cb04e28271c139200c103f3827a414a20db301fa83af41b6e089f006e80ba40dfe0d1501728183c0c26060b0aa78227411420241032a82124130a04a901e8853240f02026300ab83a9c053203a500a082bf4051a039900678228c2932064d019382c2a01bb00e5015c81f9c14a200c504f48212407ae0a2500318532429d20db9045080374089308a90a0580de606fa0e98806ec0394057207bd00628271407ae07e704f48294407ea09c704e48272c1b6e089f0a64825cc00c603d1025480284109209850512853a41b7208a105ef819ac1f3e10c105f0803041d7a00a3004c8027417ca00dd00ab83a9c060a0143009f8050403820eaf08a38255c02c6090d089b8228c10660f5d02bd8112410ba14cd01b4c3b9427450157808d8047c2349) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf9f079183ab20d7f06bd04a1808c4021a03c9015b80f5c144a09c504b9802441d9607b9005480bf4027a019301a880be41d4e017f01a380e4419d6077b026b82342067f00c504f480274056e0177003180f241286023108dd80f5c144a09c504e380304299211c106dc856140f8a071f09bb83e7c17c20d99007980244010e0479024c8218a02ef) (ReplayFast.packedGroup 1 0xe180cc8065c1f3e00a907538035401c214b48397c08c40792010d015b8261412860c5b018880c6c2376097303e282074111e08bb043182f841662))))
def a5 : List (Nat × Nat) := [(78,0x6403001680a9050026410c0780388140052014), (110,0x2900c8060029013208c04402140d00500278118080029), (112,0x155429212806002d816809c04901a00c204101e00e006a0300148090028008), (114,0x4a01f00e8054826410a07803401040700300148090010007), (171,0x3201520a703f812008203f), (187,0xf906403001680a9050026410c0710280104052014), (193,0x29c0ce03881840ae050027811805e00e), (415,0x1e00c806002d01600a90500264122086038814009204101a80a4028010), (436,0x26c0f907a03a01cc0d805c02d80f003e01c00dc04c016), (444,0x4d41f807d03881840aa035), (459,0x3fc1fa0f907403981700b704281e00de03f), (496,0x7c83a01900c0054828013208503881840a004001a80a4020007), (548,0x3f01900b403881840aa04802080d4052014), (583,0x1ac0c803f81840be048), (607,0x1fe0fd07c83d81dc0be04e023c10a07e), (806,0x3e41e80e806402e0132078030817c09e048), (810,0x3fc1fa0f907a03b01a00cf066827813809204602280f804c), (821,0x3f41f20f60740360170078), (863,0x8003f41f00f107703b019c0c806002c01520a704c823c11808604281e40e206c03081500a004902080d4052008), (873,0x7f83e41700b7053025807e036), (914,0x7e83e41d00e706c035c170078), (919,0xf806a03381840c005b02d014409204502180f2071036018409204101a80a4028006), (955,0x1fa0cd0500274132085), (960,0x1d00d806b830017008103c01c40c2040), (1158,0x7f83e41e20ee07603a01a00b0), (1183,0xd404e024811408502a0124052009)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xee5075c805de27e208b88079c0f44130a0913094f842b4136e1403075c80904028a0067018080c24061e028d05aa8507c01aa125304c98266c01c3094107cc40376013a03db0528844d41d62010304c28250c0dfa0759015c8018c07a200c104b98532420020ff302c3812a426a61403075c83fec27de042304e6801b400ce0301018280c3c2aba12cb029a82a0c019e00d50753840240eb609bd038e81ca412f60ee5033083ffc0d66150b016a8098c0236101d0303851e41fa6144b07e581114080a0f9d094b80316126e0ab4804ec018c0182097300628271c138a03d7004e80adc079200e1042181ed410e6136504a18042404620f9f05f0836642a8200f3006e805dc067e031d043c80ff41c2612ed09b440cfe29f20c5a80bbc210c079202b701eb8289412e609e9036b856e41e12087906dc821d201bb09c5043981ed4138e136507cf8366407ae0a2504e5827240fc209e9052880fd41b6e087700ac80374032600a900488021c08f20499042d403ce12e60063004e8038410e60231042180424128602b703da80314138a09c709b283e7c17c2154101e4803040952077d038080f8416da154f036d8258410f2138b064f4038600c6009d01e480adc018a03d70479825cc021a01770070821240f7a081304438250c130a00f301fe80cfc1c260079044e84d3c136e091d0182804e402820c1f078480be401aa094f04d5825fc0dae0ff50015802bc1f05033f80628018c013a02b701e4805dc01c2084904a1803cc07fa0985008680f5c144a09cb04e28271c139200c104b9853240fce09e90528836cc07ea0db7044f8039c0dfe0d1503078184c0c16089d04db80cfc08c60499042e8156429320c9102148324c0dea05f5004b84d4411560721045484cb41dbd072184c28250c0efe0b870562830fc1ad60a2f0647833941dfe13cf0753417d61092098504a180434056e0973099e84b84062e031f017c822a405aa0b870667822aa0ab302b701e482124128600f304c28043412e611f1062d822a4063e0b87059880be405b602d5041982be41155033f869b838c429260c75050b81114192500f3842483f6c237608a08073c1f9c13d2084901e480adc2b7211c106dc8228201c3009d00318038400f200e705288294c261500e780708004400c60079004e808c402ee010d01e480adc018a03d704e28271c018209730a648039c0f5e0d9d09be83e7c17c200f3098583afc221a033f042784d5c09d71345075080d5e12b20d8a819fc271c1b3a0f9f03d78004400f202310086827142216105900f98212c109a0ef102978064c031e02098745802a201e707af04e28271c1b3a0f9f05f08004400f20231008680f24056e03d704b98532413d206d707ad83f7c050a00e9042782f1c29c201f3042583bc42722030700cc8063c1caa082e8074c271c1b3a0f9f03d780f5c144a09c509ab833ac219100e78008801e40462010d01eb828942992094304c2847c4237605b906fa8316c165e0091014c80d5402820199018f811e4050e0347006a8060402fe049901048039c10d60865043183bac0ae603fd026f8158201c30063004e808c402ee010d01e480adc018a03d704e5825cc01c20a3b051b811b414a20a53052581f74293a117b00da8457c0fb614b703f680c7c2a1603fd073284cac18c60d87003a815641a9900e180318027404620177008680f24056e00c501eb8272c138a09c704e48030412e614c90070821140f5e080b06ce81f7426fa117707cf827a407ea0be106cc836dc109a01590860806041822030700c980d5c033201c3005480d14068e114704ae82564128e09bb042c83b7405f2012f0640817d40dfe0613037a81dec059202db01678019c0e5a00e906c1830a4105e068107bd80f7c1fd6076b02de4038600c6009d0118805dc021a03c9015b8031407ae14c904a1847c4237600e103f681fd407fa1297070981fa401e6092d00368092c204202848079c0384018a03d7004e80adc02ee006301e48250c046211bb03f680ff41c2607e904db82724139607e30a4e81f5c1c4e08eb0086847c40fea0985062d80c440636031f05128030412e600f30231812640fbe0b3104d284dbc15c20c9d017c83c8c154a034700c0805fc0fde02e1079b81fac0ef604eb067581d2c0fee0c730165c290c18d610868079c0384018a03d7004e80adc02ee006301e48250c046211bb03f680ff41c2607e904db82724139607e30a4e81f5c1c4e08eb0086847c40fea0985062d80c7c144a09c504e38030412e614c9069b80244015200f3017e8036c027a019301a881bfc154a02f9006a83a9c02fe0347098c83cdc01c6074b03fb81f7c18d6068d0226855f201c3009d0031808c40792010d015b8261402ee0943062d80c440636031f08dd847c4018a03d705128272c11e609c504e3827240182097304f4836cc07ea0db7019f834540c1e061300708001c209a129f04db81c840932072f067584a5c283e076505f082cc41f3e02f905db82b84030e099104d381d3c1012081b05e983e34150a0fa305ec851ac297e02cb072e820d406a6035501ef803541d4e0c3d0562828bc27b908098826823cc138a09c7016480b6c05aa0f950a5f8202415f303df066742b86130a0943008680d5c033201970592427c601c600d48390c001c209a06ff04f480f5c144a09cb04e28271c139214c9069b856241b261493071884c6423fe06f5050b81564288e044d09a440386018a03d7019f83454138e09c904e28272c13d203f506db8027400c6023101e480434056e098500bb8250c18b6031108dd82894018209730a648038411de06bf014d8064c0332019709d0802a41d4e0e71006a80244127a006d04bd81c8408f2144b024c83e7410be147d043041afe1c86018106758449201c300c501eb836cc067e060b03098183c1a2a09c704e482714139609e901fa836dc013a02b700bb8018c079209430118846ec021a11f104c28289411e600c104b984134253e09b7035f811e40932072f067584a5c283e017f05f08064c01c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f5027c813cc235600f303e6852ec23060f9f075c82f841b3202fd0072403ce013a06bb05128272c11e609c704e481bf40eb203db003180304299204a9075e8108c01220a170a2481114067e0225007940cfe138e098504a180ae407a2097303e2822bc26ee0863075c83e7c1b3212e08079c040c128602b901e8825cc01e60007005484fec05fa) (ReplayFast.packedGroup 1 0xdd83ac80ae400c603d101ed8030412e60a510758844d401ba09c904e38272c144a09e906d98325c1d9e))))
def a6 : List (Nat × Nat) := [(78,0x3201800b405482801320860388140052014), (98,0x1dc0be05802bc14c09e04e02480b602e), (110,0x3241800b4054828013209104301e00e205002481040700350148090028010), (112,0x5a02100e806601e00e002800c004), (115,0x3e01e00e006402d01600a4050026411008503c81c40c205002400a4028010), (116,0xf006a83201680a904c823010c08504001c40d00580280124068011), (187,0xb803f81e00ce06602000e20680280130092030), (260,0x9404401a00b0050022010a06802800e00600290130080022008), (357,0xff07e83d01e20ec07403981880c2052028811a07c), (427,0x8881a007a03801800a404c008), (629,0xc004802000d006102681040700300148098022008), (863,0x52019c0c8052026411808804281a00b00540280124010007), (1272,0x2680b403b80fc07803801b80d4048014)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14c904a18040c00de0c4503d281f640fca07d503f98161c0952072b03f6803940fd20b7d073a81fac034e0cd3053c82a04152603678332819ac157501a783f98161c0206098504a180f4412e601a7038e8531c0cca066b019381fd4136a0d1880d3c1fcc0b0e149d03f2807fc048614b703358531c0c82007503fb837d404c60f4e8072c1fcc0b0e0c4504c280f44136e0241038e8108c1a9a125102808348c0cca06630193818dc1a3207f48037c040c130a0943006e8018c07a2009d01ed8030412e614c9052883ac4226a033f04e48271c13960a2504f48325c1d9e0b6f01fa801bc0f9a0825044c82ea4297611830460823341ca20f9f04db84f2c048208eb05f08430401ca0099015380ac40146071d03908118c0932086903ad823540ed6025900368019c0ada01a700f5c15e4053d01a784e58209411320ba90728823ac00ce076b04e4801b40ada019b01208040c130a0943013e8069c060203090ad28033a034f019b049b81dac048209430081826dc130a03d109e582264104a09c704b980bcc1cee0eaf016480b74107a08e301ef807ac028201a7075382d54023a04d508d582ad203d70937008182614128600d500678502c137a01ef00f5830d416aa0c27033680d9a04b3010304c2837d419960265012c815b40eff093104908306a0adb056d074982ef423f60bb904fa847e20ed7010304a18494c0226076580a083a9a053f147d00cd80964053a029f05aa83c9c0371075b857e81cbe02c6115a8390c1f34067e09c704e5852ec1f3e0be104608289413920d370390815e4045608d5057e8058c292a0c09041e801140e530445043441c86067e0a2504e48272c138e0d37076581f3429760f9f05f08230407b6042306a681404152e01670a2981044180e0eaf012b8238a0e3b0075011482cba01cb0ba90728823ac07b609e90767823340482089904128272c1392010304c28250c07a209730a6483ae405fa0301018280c24061e00e5006a8033c1d4e0df5084a82bf4127a097b00368235419ea086909ca820f407be11f905dc82ef42b4e056d8749847ec13f609f907124095e07b60cf502bc82894139609c704e4834dc084614c706a6835841aba056d0280401be013a03db05288030401ba1135019f827a407ea0b6f07678271c139209cb064b8289411e60eb10081826141286006301e8825cc29920587025483af40122006f012b84a7c115e08ad0240801d41bea029900a082b04019e026301938183e1dca08b8812bc028c14a200c1004e80374067e0a2501ed83af4012204a902c3827a41d9e09c70081826141286006301e88532404ae0d4d0211846ac0a020a9701f0822ec0f8a137707cf82f84218201670a298531c08220eb706078181e26e200ce81f0c26dc14a200c1019f8289407b60ebd04e38250c00c609730a6480904090203e107cf82f840beb0917048a8244416ae01a081f0c12a40b0e03db02118285c144a0d4d08d58272c11e609c704e4813e407c2030101878033c15fa032708f08531c0cc904f984468206c17a6138706a082f6424f90481852880304144a03db075e8161c09520d4d028082a5c01460091027c8120419ea08bd02acc05a428a5048182c3835340a020a97027c8108c1392094307698218407ca149b00238531c09ce0480827cc161c1a9a050102118250c004e01670a298531c08220481875b8303c299903e18179812a40b0e03db02118285c1a9a05010512846ac139609c9073b83abc05ba12870a5f811fc088a0ee5080c80c9c293600cf0a63815b406fa0d5d01b9852da04af09b7008182614128603d104b9801d41bea0305014c80504159a00cf045d84dc41d5e0ee50468401be0b0e08f3008182614128603d104b98095c117607c5040e8223c115e09b7075c84ca405fa030106a6802a4019e050107d084dc4152e016700378199204af058704798271c0206098504a180f4412e6138101f081efc253e08ad045b83db4004e0f9f07658095c1a9a042302808285c152e01670a248452428a60481045c8531c0ada0d5c812bc040c12860d67003a8095a07c3058704e58271c1392010304c28250c07a2097304db83ae42652030106a68108c019e11ab050b80c9c0cca14c702468526c215d033f81ed8400401e70587025484d4c224500dd803180f44013a03db04b980ae40eb206fd0079803740ebe010d011880cfc108e07f90406844840f5e0d9d03d881f7419e60f9f05288213c17c20d99039b8325c1d720145042680c1c2855033f80318027401e600dd011881d7c0dfa0759015c80f4407b6094308dd80cfc188a07a503ec81f940faa07a303eb81f8c0fda08f302be80ff41d1e0c5703f4850040fbd033f80318027401e600dd011880f4412e602b9008681d7c0eb2115f01888250c23760985037e80f6c29920a510758844d4067e09c904e3823cc13960cf3064b81f14103a088f0457822ec28020eb90a0180c04060a030f00368019c01aa0ea70a3e81c7412f61554819fc018c013a00f3006e808c407a20973015c804340ebe075908af80c44130a0943037e80f6c29920ff30ad4826dc1d72140302be82694060203050187801b400ce0c4907e9803541d4e155d067a81c7412f610250a2583e74047b023d0ab2403ce0dfa0759015c80f4407b609730a64801e40d9e001107f1836341f820103097484d5c10961121067a8213c13de04cb04288089421b20ac108628215c04ba0247055584b7201bb009d037e81d640572006301e880f6c01820973006e8211c0ff2080d042a844840f5e0d9d03d881f740b0e04a904f483e7c14a2042301fa82f841b32073709be8325c0de606bb075c84cd4109900dd804e81bf40eb202b9003180f4407b600c104b985324130a0103006e831140f4a07d903f281f540fe607a303eb81f8c144a0587025481cac1a9a042303f6846ac044a0913049681ecc294e0be10079838140fb6150b004281fdc27f60ee48079c1fcc0952010304a180244015213fb009e819941dca0ea7024684b5a01bb010304a1803740139) (ReplayFast.packedGroup 2 0x112101e88257c13120857033582a54034e14c70320801d4291a085880d3c213404820847042884f1c1a4900e5842681ebc0f6207f906ce83e7c17c2080d04238448410aa072b0427812a40b0e03d101ed825cc2992071d0211835340a020167054b8514c298e04110332819ac10ae14a301b983fbc01460c168037c0374013a03db00318030412e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a903958289413d20f9f05288213c16de03f5039b84df4192e0ebd04db80904109a10c100d380394021612e906a6833d4089a13c702804069e109a024104db821540b0e) (ReplayFast.packedGroup 0 0x3960ff2080d042a844840f5e0d9d03d881f740b0e))))
def a7 : List (Nat × Nat) := [(55,0x1800b4054828013208603c01c40a004101a80a4028010), (110,0x6002d01520a004c82180e20500248104052014), (114,0xe807003241840c005a02a414009904402180f0071030814009004101a00c0052010), (121,0x7c83a01920b0054828013208a0440218108048), (211,0x3c01d00e006703241700b4053828013208804301e00e206102a814009a04802080f4068030), (245,0x3a01c00d70670330192099044021410006102e016c0b0050027813409000e), (286,0x16007002000c205b02c015c0a004d), (299,0x3fc1fa0e806b832417c0b805802a4140099047822810c08503f012004c018), (300,0x37703801840c005102000c205c028013c09a04202080e806a0300148088040014), (335,0x3a01c00d806b83381980c9044021410006102e016c0b0050027813409000e), (415,0x3a01920b0054828013208a04302100f0048), (435,0x7c83d81e40e807203601a80b805a01e00aa035), (496,0x3e41e00ce06603241680a9050026412208f045021810007803881a40aa050026812007803801a80a4030014), (576,0x1f20ce06482d01520a004c824411e08604281c40d205502400f00700350148060028007), (636,0x15fc19c0c20510278138092045013800c004), (684,0x3981ac0ce06382180ae007), (694,0x6ee06102880b404201d008803c01c), (762,0xcc03601700a004d01e00c004800b), (771,0x4d01f20f506a02d00a803c01c00d4048014), (775,0xf907a03a01b00cc05c01f80f004c), (910,0x70030010006102e01540a004101e00e0060019), (912,0xfd07c03c01d00e006703241700b0054828013208f045021810007803881b00c205c02a8140090030013006001c008), (916,0x1f00af054829c0f0036), (919,0x161043015c09e0370130038010007), (941,0x1c008604001840b805702a814009e0370130038010007), (946,0x4d418006102080f806a029), (949,0xc005a018408203b01b80d4052014), (959,0x5040b804d01e008003a014)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98504a180434056e00dd01e8825cc299204fd07fb8182c0dfe1319062b8118c0fbe01b9075383d2c0e5a048503ed406e6130a030501aa8050405f2130508c08066e06360d7880b2c250c056e03d104b98089c279a13e908dd80c040952077d01788352c136602db06bc81f6c06560e05022281f7a01e7098504a18025c144a09cb04e28271c1392006f008680adc00c603d1004e80f6c12e614c9052883ac413d20c9706d983b3c07ea0b6f0079815e40b0e04ef0a4c856e42356115f03e282074111e08af045d8231c26ee031b0188826dc1d72025d07cf8372c05fa0301018280c2c061e028d014382f8421820331006a83a9c28fa024b00338314412f60f9b0164832da01e7006f015b8018c013a03db004b827a416de01b5052880fd41d9e09c904e582714138e0c97075882614128608f300868037407a200c104b9803cc0f8a081d0447822bc117608cf075c80bf40602030501858460401aa0ea7073880c6c0622097b049e801d400da0165024c812a410c6109d059884b8407ca027d07d08314403720cb700cd80674069b02cf07cd40596139209cb05288271407b609c7064b827a41d9e08bb0447820740f8a03f50512823cc12e6047906a68024422760501005482a5c1f420c5100138451c28a602570468403ce14a2009705128271400de010d015b8037400c603d1004e80f6c01820973011380c74279a15b9018080d4c028204a9038083af41a960eb909938425c069a0ea702118024408fe044501ef80e440dee1447012b822e2012f006f008680adc01ba006301e88027407b600c104b98417c2242094304c28059400f20e710182804e4028201a909e6803541f96094102be816441f8a0097080484944213e04d107f9826dc123a0f0909a283cac1fea0c1f00d18067c00120f8f04d581d84132e146c804bc0f44056e0973003c839c4060a059101ed815f41f7a0139014c8043429920e41081281a34012e12f90006803cc18920cf50231811b4139a0fd3051181e8c1fe6135b029e8352c1d2e123303d2c0b741b1107a384b983c241f720ab9035e84dd42039068d86c6838840c6f0b4d07f9403ce1ff60fbd007984d6414960637080e4164607b60973036b834441e120ff280b2c4484130a006f008680adc01ba006301e88027407b600c104b985324188a0a51089a803942b52057d07de803cc08c6049907e98059417420535080e8313c1ab611d90812405960afa0c45075883fcc136e1135089082614056e03d104b98402402ca0ea7073883d2c0236011d003a840741ffe0c4904e684b2c14460cb906728319c0be603df00da826941fae021f094b830e4158e10250502816440aaf055702d9c16cc1a510165862283ac41fe609b7089080adc12e6030500a083b6405f212df02a580b8405aa0fd7062c83ffc0277068d030d403ce195e11228072c0f6c188a0a51089a803ca00df00dd003180f44013a03db00608532400de0079007282724138e09c504e5804ec10aa0587025481cac109e016505be84944109604d508b980cfe136e091d00d3c090420f1016583d782714138e0d9d07cf82f84139209cb042a81cac109e04a902c384b9400f203d101ed85324109a001d00d38024c021612e906d38353419ea040f02808214402ca0217012e83024050d01a783d782714138e0d9d07cf82f84109a001d04e48272c10aa072b0427812a40b0e12e5003c80f4412e614c900d3834ec0522013905608396404ba0263042b8214410b2022b8320819aa034f07af04e28271c1b3a0f9f05f082134003a09c904e5821540e56084f02548161c25ca0a25003c80f4407b609730a6481b5c14a206c309be83af408460d4d06e381b040a02053f03668212c181a01a70097404ee01ca09cb04e28271c00c6006f003c8037407a2009d01ed8030412e614c904c28040c1bea0299009c80504027607cd0a5d83e7c17c20d69019f823040f460ff507508248c116a0ecf026582cec0a5a08cd01158502c2b360b2e83d1c1f34138a09c704e5852ec1f3e0d69003c837d402820139008182614139203db0a648294413d2053506878313c1d4608cd046a8247428160e33045a823840cdb04cb0acc40cfe0f9a09c504e38272c29760f9f06b48272407b614c906b9800740d86002f067982474119a08b50560814fc04ba022186e0823520277098500818250c00c603d104b9801bc00f20df500a08033c027600e504e582714138e09c9006e8027407b600c102c3812a40e56033f011082cec24a209d306a6810b40dfe000d002584ed400b611730457408860182009d006e801bc01ca098500818250c00c603d104b9801e41bea0141006780cfc139209c504e38272c0e5604a902c380e940532030501ed853240cda08bb09b883b940cca08d1016a8098c050e02210a6381bfc001a0ba3075740886117608d101318161c118e022106838353410c60501032481ad6196614528336c01bc12e6006301e8801e41bea013900608027401ba00e504c28040c12860141006780cfc1f8a04a902c380354137a0941009d80a64060a03db0a6482b0428160327019283b940cca066d0446823141186025f012d809a4210608bd0a638192c001a0229043082e8c1a76091308ae81dac05e6102f09db81ad420e1066d82c38311c04c614c70325852fc10da022908ae40cfe09520587051280f6c14a206c3036c83af41a9a0665054a849440a0214c703668514a01cb00630037801e401ba03d1004e80f6c018209730a64844842002094304c28040c1bea05870182804e4028200cf007280cfc25f20ea10014834ec1fe60919073a85284003a1009084f813841f9610250805838ca067f03050072840040b0e03db025483fec1f7a029904b985324067e112309ac8292c276a101d040c839d40c6e1009084f813841f961025056080c9c04be122a831bc3a5c013210108072c40040952058701ed825cc0dae0a51036c80cfc1dca09e104ef83ffc07ee053f029a81f0425ce10088037c0374013a03db00318030412e614c900378211c01c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7eb00dc815f40b0e149908dd81fb203730b3b092881fa409aa04cf03f68089c063a0241064540596012e09c904e5803cc0fae07e30a4e8389c11d60a2500378027407b600630060805940fda057d00798025c138e009d04e48272c138a00c1003180f6c00de0a2503eb81f8c293a0e270475805940fda03fd074781fa4136e0de303958510c099e) (ReplayFast.packedGroup 1 0x1b984e280f6c03720478812bc2894138a03db025483af403730ecb012b40596168e08568079c025c00de010d015b8037400c603d1004e80f6c0182094304c2803cc02ca))))
def a8 : List (Nat × Nat) := [(55,0x6002d01520a004c82180f00710280104052014), (75,0x6002d01520a004c82181080710280104052014), (114,0x1f20e806482a41400990430210090010), (121,0xc005a02a414009904301c40a004101a80a4028010), (157,0x7f83f41e20ee07603a01a00b0), (178,0x17c07e02d00f206c02e0154082034), (205,0x38181e40ea07203881bc09e035), (211,0x70033010006c03081600aa050026811004000c), (220,0x7f83f41d00d706703241700b00548290140099047821810a07e024009803000e), (272,0xf8074034019a0c9061028813209204501e00ac048), (277,0x7f83f41f20e806c035c170078), (299,0x3fc1fa0f9074035c19c0c905802a4140099047821810a07e024009803000e), (415,0x70033010007103081600aa0500268110040011), (422,0x7203881bc0d406402d013c08403a011007803800a), (683,0x3fc1f40dc06d835c1aa0ca), (729,0x3fc1f40dc06d835c1a40ca), (795,0x1e20e806c03541920880430210098048), (822,0xfd068033419208c04281840ba055), (858,0x3981ac0d4067031c10c054), (978,0x3441600af055029810c071037813c05c011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa51004bc3ac42141006d80728400200cf01e300ed8543414a207e68015c018c01820973004e80f6c0056081104388210c0f6a07fb07ec84d940f6e094307cf82f8400ce0d69003680adc07920109004b8058c041a087902be80ff4099e0ecf07478248c10ea140f03ac81bfc24a20501062b810a410ee0167042d81bd42681020d80848250c044e031d01a28316c06a2034f04af8503202c703c9015b81ed40ff6136507cf81edc1ad20a2501ed825cc0b0e04a903af81c04287a0d4d00548494405fa00ad0133821da012f0843008480f24056e03db036b81b6c0d8615b90679821e200db002b03da81fec26ca0f9f03db8019c1ad20be107ec828941086087104088027407b600630060825cc2992088102c3812a40e56087900368025c287a020d007c8041c0142085b06a68108c19ea040f043d8058c10ee125103ac80574273e0831000d83054180e0e83001640e460eb2097303a9841fa06a710d908628455c11060247043a80cce15560af680b1c1ed40ff6136507cf81edc1ad20be107ec8007402c613d506038099a041b14c901ed822040952009702c381ed40ff6136507cf81edc1ad2084304a1825cc041a02b9019880ccc16761251043a8353422e609b70120801c42199033384408161c10ee0319003883534286604228198c220410860665033580c9c1106032b84da849ba0633088103fd84d941f3e07b703da835cc0522037b05608097404c6087b04428190405cf066b013fc3a641105020d81ed82894110204a90a1e8161c0f6a07fb09b283e7c0f6e0d6904218250c12e600a9017e802b401b6019301098099c10ee027f0038835340846125103ac84b44044a06f301788353c10ea096104b18220c0a5a13bb0016819ac0a12090902b781d740312087b00f6c07b40419027f83da81fec26ca0f9f03db835a410e2081104b9800a41c520963043a80bc40eb20b7c8133c12a40b0e07b503fd84d941f3e07b706b480f6c12e6001d06b9800b400e20963048e8353405e2087503ac806e60a7a0d9a804bc22040b0e07b503fd84d941f3e07b706b48210c1286097301d980f4c0f0208850331819841622087b032181914064e0217042d803e4008a0087004b802a4057202eb0173806e416761251043a813541a9a0241012bc01c41da101b9866d82b42012f00ad006d8084c019e095f07fa800b404fe006f84848082a00db088102548161c0f6a07fb09b283e7c0f6e0d6905f083f64144a03db0367829440d860dc7075e8353408460535029f802440a0206c1043b821d41a1206cd000e826dc0cc6066b060b81b7400d90067801583f64144a0843004e80f6c00c600c103f08294413d20ecf05b7821e400ce02b701e4804242b5604a9075e8024400dd0067801581ed40f6e07fb09b283e7c17c20811043881f8414a2009d01ed8325c10ee0fd904f480fd4004e0a2504218030411020587025483af400ce00f900838216c0846040502228512200cf00c100318027400560fd9051281f8414a20811043881edc07b607fb064b827a407ea088102c3812a41d7a0091003383ac410ea0ecf043c80904136e07b509b283e7c17c20877001382dbc1086094304b98532400de02b900518025c110a0eaf05d280c2c22e6021708a38140409ce087a804bc220410860ee501938025c0cd60f3504414025e0f6a07b703fd84d941f3e0be103218190410b6075b043d401be0fc20a5101ed83ac410ea0fd904f483b3c10f2024104db81ed40f6e07fb09b283e7c17c2081104388325c10ee03f5001382dbc128609730a6483ae405fa030b018780e2401520c5108a382bf4000e00050442821ec0372006d86a88220a00cf07b503db81fec26ca0f9f05f0821dc004e0ecb044083f6413d20843043882044078203b301e98220c110a0663033082c440c86063903118382c15d2145506438216c1ada07b909bf844e41c5d002b804e80f6c00c609730a6480f4400de02b700868025c138e09c50033801e4005607af06ce84b941f3e0be100368363414a606ff00578213c0afa03fd09ab8315c268a0ea1042082564036300ad09d0402be00f202270878842041096085704f78132c0a7a1599014282cbc0522095f0751401b600f2010d015b80f4407b609730a6481b5c0db606c304f484bc41eb60cf3042b8213c044e0c9b0ad680a12005700630033801e4012e006f008680adc01ba03d1004e80f6c018209730a648250c130a0e710182804e4028212df09e68460401aa09410036800ac015e057d00cec133c24a100af803c823cc07a208cf0447802bc115e09ef026582cec15560af70a4c842c2015f013907e282504060a09b7048e83cac1f720c1f07fa802bc129e09ab04bf83e0a00570973003c839c4027203d1008680c1400da0fc5018d80c7c035209cb047982714138e09c901ed800ac111a08c3045d815f407fa04cf076783a3c26aa092304db831c4033e0ff50079c3e2c28d1002b81e88043400f20973073880c140272006d018f80a64130a09cb04e28271c139202b701ed853241c8200f302be80ff4099e0ecf0747815841fee092303b683fd400560ccb097d806c41e5500f384b9839c402720fc501828272c11e609c504e382724021a02b704678223c118e00f300ce84214115d019d879583844162d00f3847982714138e097309e48363413de071f09ec401b6056e03db04b981b5c0db60a510361827a41e120ed90679822bc12c608cf029f81c7c27b20ea28033c025c139609c504e38272400de010d015b8037400c603d1004e80f6c018209730a64803cc108a07af0405836740fba0f9f052883ac413d20c9705f081cdc26fa03f5076782dbc109a002704db8213c1d720227012080bf4060a0309018580c3c06ba0389077382bf4051a107d0a3e801d400da006704288099c10b20cf504208059404ae0dcb05c4841cc066e0333018c8067412be098300dbc41a40341019d842c82134101607af04228043419020f4b008e8044c105e0d5d07cd81814033a01b700d0809f612b60c5080dcc28940371) (ReplayFast.packedGroup 3 0x25b0743018980c841c920ee502b481d141ffe0b2d01ba80d8c025a100908e48471c1fe609230518828fc033e0c1d023c8051c2aa200910999404b607a2148d00968373207cb112100818261407a2074104a1840b405720c450527844d412e6150f09c081ce4239209eb087083f5c0d720e4f055580f7e1436117f02578512200570063006085324005601db00f48078c039a01e509d78422c00ce0cb5003680adc04ce09c904e382894013a122703ee81fac13de0db904a182df4167607ed0a4c846ec0fc1026780f1856d414a20c448036c076c275e01e5065a8078c211601cd003682724138e009d03f98489c02c70b7d03f54027603c6))
def a9 : List (Nat × Nat) := [(21,0xc005a02a414009904301c4052014), (51,0x7003201520a004401c40c2051), (54,0x1d00c9054828013208603c01c40c2051), (55,0x15606b01d80bc05802b805801e007), (75,0x1920b0051028012208803881840a2010), (78,0xc9054828814009104401c40c2051), (87,0x1e20e006483001680b0050024011008504001e40c205502801040700340180044010007), (121,0x18806402a012008a042011002800c004), (150,0xbf05f02e214c09403f01f20f007403981c00d806a83481900c406183041700b00548280122088043021010007d03c01d40e206c03401840a8050024810808203c01c00d4060029012008802000a), (177,0xf907403341920c205102641240900450138090010), (206,0x7403601aa0cf064822010a048), (216,0x8881a00820370148090010007), (219,0x2980cc03901b00cc06402e01680a004f026810807402200f007001800a), (220,0x7c83c419a0c90620264110048), (246,0x2ac0d603b01d40b005702a811808a016), (262,0x7c02d012008003c81a00c205502800d406002900a0044010007), (299,0x6602400d806102e014009a0440180064022008), (307,0xc9054828011008604201c40c2051), (318,0x9401a008e03801800a401a007), (319,0xbe03f01800710308154080035), (371,0x17c07c83d81d00d806002e00f00710308154080035), (396,0x3a01c00d806002e012008003c01c40c2055028013c0800350180080022008), (405,0x7e02d010007d03a01c40c205501c00d4048014), (408,0x3d81d00d806002e016808003c01c40c205502000e0048014), (409,0x3f41b80cf066831011804c), (425,0x78038019e0c4060024011808003881a00c205802a81400920400180080022008), (456,0x32415208003881a00c20550268124052011), (495,0x1fa0ec067030c1820bf049023c11808a043021009800e), (498,0xf907003201860c105c02d01520a0049022010c08403881840aa05002080a4028010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b05278278407ee0973004f836ec1fae11210031840b40572118f07e5815fc002a06c306cf812941ff60d4f01d480c1c060202fd04c680f04081e0943000880304299200a9006a8033c012206d9023c839242a9a0a3d08048131c0a62048b0aa98191c21d900e78031825cc205a02b900158027c149e0dbb07eb8353c002a112104c68463c1f96057f025281b0c084203fb0ab48103c1ff600c106cf8483c1ffe0caf01c480c3c060e03c1000885324298613190541846cc2aa60be703688039c01f20fd307ae84094043a156100c08482402aa11cd05cc4039e002a14c9001581294205a02b9004f8018c12e60a4f06dd83f5c2242118f07e5815fc1ff60a830aa981b4414d606c306a780ea4060e0301017e826340782040f04a180044018200a9006a8033c012206d9023c85534239a1278804fc4484128600150816800440572002b05278018c018209730a6481d0407a2007903658544c130a010307ab83f041fc60fcb006783fcc0e86009f08008487c02d5009f8252853240e8e057f0aa583b94214e0fff017e80c14206600a9009b8409401221392800ac00ac094a0a4f003180304299212c9089a832bc013e09c704e58289408f2012d015b8062c002a03ef042484a9c01ce09430084847c42a5903ef815b8272c138e113504b984aa408c607af06ce81f7422ee0f9f04f482f841b3203f501f782134218201590765806041b5a04c701838184c14c604d186a78215a08c703c9015b8272c138e113504a18042423e20463064c8561c0fea14b703e88184c0a7609e907cf836b4232e08c28231c250c056e010908f880f242b72046303f681fd42b16158280c5c018c025a03c9015b84b240182002b02528293c013e0a25023c823cc138e0caf0a6481bec0e8207470086813440f5e0d9d00c58139e1f3e14ac8268c271c226a09cb007384aa4079202b704a1806d42b72046303f681fd41c6214930ac5855fa08c709e908e0836e42b1608ce8096c4b240182002b02528293c013e0a25023c8272c138e0caf089a8018c12e6012d000a8229c0f9a14bb03f980ae425520f9f04f4836cc1b3203f501f782304233e10c100c083b2c060e0dad02638184c14c60d4f047040056259200c1001581294149e009f0512811e4226a006304b9853241b760015042481f9c1152094304f4836cc136a03c104c680fd407de046308e0836e41142118f01918090c01420d18800ac00ac149e0dbb096480304094a009f0512811e4138e11350031825cc0572001503d7836740fba1177042b83e7c13d209b501e082f8407ea03ef042680564004e0a7d0257c3b2c10b2046d834a836b2002b02b900158293c1b7612c9006081294013e0a25023c8024400c6097304a1811b4095e07ed03fa8553c136a03c1037f80054020e0d7f0178412be144a12c902528293c299209e906d980fd407de04af037f82c9c2a9e113a8257c36cc13d202b904e3844d423820db90ab8855b4127d046d84a180ae400560a4f06dd84b24018204a5004f8289408f209cb06578018c12e6151b0112811b4293a07d703f181fd41c4e09b504c68463c1d3203230121823ac0d520b5103b480e2406fa038500fd84f9c148a02f9006882e2c13820149017083db41af2061b023fc14bc0fd5046d8527844d413d20db301fa80fbc08920463859381af41d950449815c825cc231e151c8096c4b240182002b02528293c013e0a25023c80244139609c7089a825cc2992074100968229c0f9a08550a5d81fcc05720943008183e7c13d211c106cc836e4239200a904668504c1181012d804f8018c0182012d042480ae41671012d8015812940df6009f0aa781d04259200c105278289408f21135003185324025a07e70a7482284239210e1035c83b2c1c9e04488096c040c1286002b025281bec013e154f03a084b2401820a4f0512811e4138e11350031825cc299202b9009681fb42af607c504f48470407ea11c90ab6844ec26ee0e4f07cf8233c17c20d990ab78353a025b02b90081826141286002b025281bec013e154f003180f440e8212c900608293c144a0479089a825cc29921381009681fd414c606a107278118c13de0aab038f8468c14fe129908a94118e044a02b904b9854440af615048096c040c1286009104e58271c149e113504f48470407ea11c9035c83b2c1c9e14b7082681f4411860f9f000384dec27e5009f8060800ac094a0a4f0964832bc226a006304b985324205a1121062280ae41286009f01e4804240462012d0207850bc1fae0a63064c83d1422be15950adc83ffc08c6100908e483fcc238e0eb9051f80bf406ba0479091080244002a00a88231c0f2420fa0dd302d180d740e460c5504e6840940ae60ffa8207c448400560a4f003181df41b76016b80da83f5a025b112100848018c079200c1001581294149e12c90657844d412e614c9037d81d040e8e0d3300da8457c2b2a15af04e683f5c0e860723094b849640b3e0fff07f9845c42441009f881680ae4188a11210060800ac094a0a4f0964832bc226a00630a6484004025a0dbb01f283f2c0afe0ffb04e682a0c013e11c90aa9842a416a1009f8964800ac149e1135006081294195e10010031840b42242012d06dd80f941f96057f07fd827341fae02b90a648402402d6009f007c8041c1fa60f5d078a840941ffe021d00aa83bdc2845016b8804829b415060a67080083f2c0afe112106dd83f5c131a03c104a1840b405720c4504b98103c1a2a09eb06a784b3405fa0301018380ea4019e00d5031883b940ad20fff0596841f42292023300b585532081f057f07fd844841b760fd704c680f04136a0943081680ae41fe61553012481aa4080b0d17068c40f961fae02b90622825cc044a118f074c80c8c1a2a076901c282e2c1fe5012d8800844841286102d015c84b2400560a4f089a8530c188a105f006081294195e006304b9853240df6074101e88261402060d330aae8273414ce0a83053680f941f96129302bf83f5c136a10a7017e80c040612038901d4804b4019d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f0527836ec1fae11210031840b40572118f07e5815fc1ff6155d0060832bc1a9e0389018780c1c05fe098d01e0826d4081e001500088417c299206c306cf81084241e03fb07ff855a423f600e703d581eec025a0093007c83f4c246a0f5d0363840941b7a021d0ab08559c1b560f9907498060420ba0dc504758056c1e7a03768096c039c13be) (ReplayFast.packedGroup 1 0x12d86a780e24061e0301017e826340782094307968033c0d2a063107ff84bac165a12090032809a4051100e780158129412e6))))
def a10 : List (Nat × Nat) := [(10,0x3201680a9050026410c07102800a4028010), (79,0x6402d01520a004c82181080710280104052014), (115,0x3e41e00c805a02a4140099048822010c0840388140052014), (150,0xb520fc07c83c01d00e006c035419a0c306082d01600a2050026411008604201f40e206803081500a004902000e006a0300148088028011), (498,0x3f01520a0044021810807103081540a004901a80a4028010), (514,0x10007e03e41d00d806a82e016808003e81b00b803c01c00d4048014), (519,0x1f20b4054828013208604201e40e20680280100052014), (548,0x1f80f907803381900c105c028010a08003881840aa050024810006a029), (566,0x3fc1f20c105f02e0140040), (575,0x1e20d1066824009c010), (599,0x1f20ce06082e01680a7050023c11408603f010006800e), (616,0x2e00fc07802d00e20680308140068030), (627,0x57e049002800c004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83706d580c1c21f101af84da8004412860973011283a6406460243088c80e24070e037d01c280e0401a201fb00fb80a3400ca02f9070b850441282076704cc82704029207710103806bc134e144d013a830bc058e0272818dc00441b760b1504a182714138e09c90796804b401b6019303e284acc019e0f9f09b882f840cc20dab0181c15ec118d02e1800881d04164e072d0527836ec094a06ff0aa781b5c170606a9051282724138e09c504e5834dc012203d704b985324209a02e1007c821ac1b920f5d09cf8239411ae083f016b836ac003610148170c233c044a09c704e5852dc1f3e07d100088298412860f2d0a0e8064c116e13f307788136c1186027b8297845b2013f0943004480f5c11e60015001581294149e006304b985324013e0dbb013d80ae4014202b10051822a4136a03c104c6804b4114203fd0aa7815fc1c2606c300388227424c2091d0124838a409be1469068c80bec052201a501bd83084240e036b018980bcc28ee0f6b04d5826040e06028981c780d9204f7002b05278027c1b760943004482894094a09c904e380304138a09cb069b80244002a006304b9809ec11520d4f08c780bf41142154f0083800340151027b804f802d400560a4f06dd8250c01120a25025282724138e00c104e28272c1a6e009101eb823cc002a006304b9853240022027b04c68353c231e02fd017f80c1c061e016b0054803e4020e154f043181f141eba139f0463808741b5615670a56844c41f3e0a6109bb409ee002a0011004f802d400560a4f06dd80224144a04a504e48271c018209c504e5834dc012203d70031825cc2992104d013d803e4020e086b0aa783d74273e08cf046b820fc044a04490a70836ac02ba001b045b8063c1df2116904f7825a412c6042b06d78274c07f2116a813dc00ac149e009f06dd84134002a0011005a8250c01120a25025282724138e00c104e28272c1a6e009101eb8018c12e614c9005480bf401b6019305b6847dc25a20dab04b084d8411ae00cf0467815ec064e031d02248548c1c92139103618367c0317048d065d402d600560a4f06dd80224144a04a504e48271c018209c504e5834dc00c603c90356845e4078203b30a8d836b414c2104d04728233c236a057f05714027e01120a25001581294149e09c904e380304138a09cb069b80244002a0063037d80f4400f201030aa78027c057200a30450802d40e92012c805ac040c130a06cb04a18293c12e608a9053181a841dc6013900a084ed4005200cf044e8248c0e860aab08d183d1c0cf1009f8081826140d96007901e88250c144a09c504e38293c12e60093045084e0411520a63072783b8c060a014109da80bc4019e089d04b481d0c13de117508c282924096a11148049c0f4412e60011005480bf4015a0f108044c0054005604a505278018c12e614c908168448405720011004f8022420021581011880424285e0fd7053183264098e0f4508af856541ffe0311018d8024c08d2101301ec8487c00e200650911848941fce0969076c4024e14c610010084840b4046214c90527812942b020943000880ae420be097300498487c00e2006507188476c1b96034704b1826c406ba035101a7800b41a960dd3005484eb4016a090704d484024160e1483080e4024e200209730361834cc1c6211db06e580d1c136e035d01a883fcc29a20d4b00548278413c606d5016b8024423310089804f80054205a0011015c84484005604a505278018c0182097306dd8103c1fae09b501e082634011206ff035482d44164e06d70522828bc147a0a43052e829840e5a00e702328062c012600f907e9837241b020fff080e843e405ae02fb017f80e24075200bd074c825541f96002902bf8345c0cc6037303bd808fe04f6039880c5c44841fae098d01e0826d412860973009683f2c0afe0d1700678346406020249017c83fcc05c2015b830d814bc201202db06c484072025b098d074c80df41a4d00e788908293c1b760fd704c68250c094a0caf0699811e4221e12b902bf8345c1c6212c303308198c241e048903158187c152a0fd308e9803e423960d188044c44840056009f0527836ec1fae098d003180f04136a102d015c8103c002a0011082f81294018209730a648353c231e0301018180c1c061e038901d483f2c0afe008908098056c01f2010707e983eb41e2a0fff00b58039c0f5a09f703dd8486c025a11fa80b5c24c42ad1015b804480f642026097300158027c149e0dbb07eb8448400c6102d015c8463c1f96057f06a780ea40712030f018380c0c060202fb04c680f04136a040f04a1800540022105f025280304299200d50067826f40c62032107728056c1ffe0ff308f3855642ad20fad08fd8039c0f5a07bb090d804b600ca121d082e823ac06ea023f08e74039e07b2101302bf840b4094a0a4f090584854242e04270032848620113097300158027c149e0dbb07eb8448400c6102d015c8463c1f96057f06a780ea4071202fb04c680f04081e105f000a81294018214c9065783fec01ce012d04fb81eac0f76156908fd8022401f2010707e9848d41eba0f150948840941ffe0065012f80b5c20ba11c501cd811e4147a124e8044c53240182006300158293c094a0015004f840b40572040f0657804b4235e0bb905de81eec0f5609e505008280c01ce097306dd83f5c2242118f07e5815fc1a9e03a9018380c0405fa02fb04c680f0412860011082f83cb4015200d5006781a54012209bd031880c841ffe04790724828f4098e124f00ad83fcc24f2155902a8838c42a9a048b07e984744067a0089016c8492c073d015b815c80bf412e60011005480f04136a140f0aad404b612e60dbb07eb84484205a02b908c783f2c0afe0ffb0aae8353c0712030f018380c04131a03c104da8250c0022105f0a618435c139a0f9f0541846fc2aa603fb0ab482f9c025a00f9008383f4c1eba0f15081283ffc043a0b0f06d5806042ac2015b09048558c25d606310068404b612e60dbb07eb844840572118f07e5815fc0259) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89037f8553c07ae0a2500318030412e600b500fd822a41142012d074c803e40712085d06e484e7c115610f90419407ee0056009f03a0802d417060a61052e8293c1b7604a5035482c54011206ff0aa781df407ae0a2504e28271c1392001500318030412e614c9000880b84063600f900d781f142566086307cf837241eba139f05f082344118e) (ReplayFast.packedGroup 0 0xfdc00ac149e009f03a0836ec094a))))
def a11 : List (Nat × Nat) := [(68,0x3201680a9050026410c0840388140052014), (73,0x7802400e206803081240820380148098048011), (79,0xf907803201680a9050026410c07102800d4052014), (90,0x1f20c805a02a414009904302040e20680280100052014), (115,0x2000f907603a01820bf05d02d01540a90520280138099046022010c08404001e00d806102000a4030014), (150,0x1f80b403e81c40c205501c00d4052014), (173,0x2000f107703b01d00cd05802a814c08604201c40de011), (181,0x5c40fa06101e0074028011), (197,0x1ee0ae053825c10c026), (215,0x7e03c41c00d406402d015208003e81c40d006102a814009203c01a80a4028011), (253,0xf906402d01520a004c82180e206802800d4052014), (287,0x2fc0fe04001fc0ec06e030817407c021), (317,0x7e03c41c00d406783341880bd04e01840aa04c), (324,0x17a07d01ec0e406f035017c0b403a), (385,0x1f20d906a02640ac054)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13188044c129407b606fd069981cd40eb202b90527832bc12e614c902c381d7c1b76042102118022407fa134301fd8417c241e09b501e0826341a9e0fff018480c2c0712009f03678004402d611fb00b68277c0f5607bb00b8811e42482031b812483f0406ea0065082e405c60f7600110367825cc0572075906a780ea40712030f017e80bec078204a501ed81bf41a6609430a6480244015200f907e9833d4246a10250948808742ac211c480b6c25cc05720759039a8293c1b76075f037e8161c0112134306a782634299204a501ed832bc084203fd06998108c241e0fff018480c2c013e016b000881b3c071202fb01e0826d42aba105f01fd8250c263214c300b682904147e0a2d08e58490406ea091d07e084b6406c6036101af800b4183a00650a4383e5a02db0a69053d8004412e602b903ac81bf426860d4f017e80f6c094a042101fe83ffc078209b506998250c149e0caf0a64811e401221245005483fcc01f2125f07e98402419ea139f08128407402aa0021053e4027e078209b501ed8161c084203fd0699844d4188a131909f783ac421ea053501248402420fa02d50131805b402e201b300cf8248c25990089837e8129407b60587021181bcc084207350527836ec0ebe0d3303ac80ae412860caf04b98532401120011004f8271413960a2506a680fe41a6e0091004980c6c1a9e118f017e81f1426ee00a907cf803e417c20863067a84e7c118e083700ae8006c180d031b8048800440d9e06f3039a81d6405720a4f04b984134119e0391045b80834118602e182968142422da04e107708131a041b001d09b5847cc005a014984b182db2013f0fd708c783f2a011306fd025280f6c0b0e04230379810840e6a0a4f06dd81d7c1a660759015c832bc12e6113500448272c144a09cf01fc834dc01220093004f8353c231e157b03e281fb426ee053501fa83e7c117606bb06cc84cd417c1009f889a81d640572097303fa841341d620c9701fa8001c21c608c3035d84cd201270a4f06dd8129407b60caf035680f0407660b4906d68413411ca0a9508da4022607ca0fca800ac00ac149e00630a648005403b613af0a8640056005604a505278018c018214c9000a80224139209c704e28272c144a03d7069b8027c2b0200b50049821240f5e0d9d095483e7c17c20149037f81d040dae0c99042b80834255614930718821640dea069b08dc4083610ae09b504e48271c138a09cb042484aa425ca07af042a802d42b02084f09348350c20360243095d8274c139e03f9088682a9c1a6a052f030984ff41a7a01af81c0834aa029307af04e28271c1b3a0f9f05f082724139604a501eb82124255200b50a648293c2b02097300a48215c136a0ef900ae821440356084f02b984b5203570857042a856042052152a80a4c1ebc138a09c706ce83e7c17c209c904e58129407ae08490954802d429920a4f0ac08298c0292084f01fe84d5c01d20e1304db8247413da09e908eb8522a02930a6304e3836741f3e09c5097281ebc1092009105128293c12e614e10425827bc15560a4904a78545c1e8a1167042c820bc003602d70a794024e013e00b5004480f5c139609c504e382724005604a505278018c1286009303a083264029208a7045480424254e11f080a4c027c016a009300158293c094a0741064c81bfc128614c900318560401120a2504e48271c018209c504e5834dc012203d7000a825cc002212a900a480ff41c621493070981bd41dc204c70521833ac1de2019300d5802a4021208e1045a826d4123a108880a4c00440dae00b504b9856140292098d00d74052611c2020d0826402d6056e02b904534024e2992002b05278129400c6009f0ac08022407ae00930453856e4036a08a1045480ff41c26158e8049c532400560a4f02528018c013e1581004482894139209c700608271413960d3701eb8005412e612a90049802d40292118f0ac24024e0122009304e48271c138a09cb025280f5c255200110a648293c2b020a2504b980ff41c2602e105218298c19d612d28170c2724138e09c504e584aa4098e0f4501708042401f20107094e40b86002209430479825cc015202fd006d8064c16da12d106a5850441de2096104d8826cc116a0817045c80b3409be00cf0adc809d60622113280a4c02d411c215b90ac2402d60122009305128272c138a09c70527825cc14c60f45005a80424017f07cd0a5d8565c11c60f9f04f782aac22ce116f05f0402d6002209430048823cc12e600a9017e8036c03260b6d09688352c28220ef100c0825a412c209b104d98269c01aa00cf04a0826f4185600b504578136c28cd00b584e38272413960d4904758389c1f3e009100498293c1e8a0a2504798271412e615b909cb81f342b2e08e304e783e5422ce116e8049c250c0d96010300494027e01120a25001581294149e09c904e380304138a09cb069b80244002a006304b985324013e084903d78367425ca02b907cf82f84029206ff035481d0417060b27036b8553c1b7600b5052281cb4109e0857011284aec048609b5013a8213427fa12ad000e84dcc032a085904aa83d4c017d027582978186c0bee05f90417809ce05f20207800d83c3a03f709c704e284b940f5e0849042684ff426e6019300afc256c01510149804f81ebc011209c504e3836741f3e0be1042480ae4002a12e50512800ac094a0a4f04e48030413960d37004880f5c00c609730a64807ec1b7600b5042b8353c05f602ff0183836ac10a2057b01038213c044a148509fe84aec1c2e12050035824240292015f04b38254c12be04c7001681b24272200bf805f820ba040f07af04e28271c1b3a0f9f05f08212407ae0a2509ab8553c049211dc80afc212405720973042b8353c060e0dab042880e24136a080b03d782114109e148501218385c160a006507f78057c1efe14a309348549203f70849015c812940df603d1003c81b2c21960f0b05ee8024a013f0089001581294149e0063004f81bfc0e82154f06dd807ec057200a10454804b41141) (ReplayFast.packedGroup 2 0xcf50431402fe144a09cb04e28293c14c60f45005f405c62b02016d0adc855ec0fda053504f484a6a02db09cb04e281f34297608cd07cf8516c17c1009f8015800540e6a0a4f02528298c1e8a14c900318030401121581037e81d64057203db0657825cc2b2a100107ff81d5c0afa0e3101188042423b6115f06e5825a4136e0ff309248167c0e46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcaf037e834cc138a09cb069b8024400c60089095481cd414c60f450263853242b020759015c8250c12e601710008802fc021215b900548234406a20d55062a80cbc118e) (ReplayFast.packedGroup 0 0x2fe1a26009f0512800ac094a0a4f00608005407b6))))
def a12 : List (Nat × Nat) := [(10,0xc805a02a414009904301c4052014), (68,0x3e41d00c906082a414009904301c40c205002480d4052014), (73,0x1f20e806483081820a90538280138099049022810c08103c01c40c2040), (79,0xfd05a02a414009904302100e205002480d4052014), (90,0xf806401c40d2029), (95,0x1fa0c906102e01680a9051028013208a04301c40a004901a80a4030014), (164,0x17007802000e206802480c002200d), (175,0x9401a0070030014809801a008), (182,0x3e01e00e006a03241820b805a02c0140099049022010c08503c01c40d006102000a4028010), (184,0x1f00f007003501920c105f82e01680b00538280132092044021810a07103401840a004001a80a4028010), (213,0xfc07c03c01c00c105c02d01600a003881a00c205502800d0060011), (215,0xa483f017a08003e81d00d805c), (253,0x3381900b404802140d005502800e00680300148098022007), (259,0x5c415c090037014007c0300178044010007), (262,0x3c012008604001c40d0050027812406002600b0044010007), (313,0x15c09004001c40dc06c034014007c0300178044010007), (314,0xc403c81d40d4066032015009804502100d4044004), (368,0x7e03a01c00d806a033c19a0c906203041700b00538280138097049022010c06102a8130080016), (397,0x169c2f80fc0780308144092048021810808003f81f40e206c034018409a04201e0088022008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x501039982a5c28a60f4d0a63839240e8600cf01808353c25fa0d4a8032c01241286001501ed800ac094a0063006083f5c136a03c1003284004056e010900da850b4025a127107e54019600560065015b81d1c081d00658031800ac094a001501ed801240b0e00c10527832bc0112112304fb8027c235e0bb905de81eac13ce09e305008277c14060ffb07de803941fae098d01e0826d4128609730a64802c401ce0065005080a9c0562012d00b68095c1fe6135b084f839d4073e04790520848b424620071068c838c40c6213c5075b40e7e1fe604c902528293c07b60caf054b84f0c1e9a124305548144c2385031b86ea82a2204af0fd704c680f04136a105f048e809241a320631018983b941ffe124b01ba80e2406fa0c23078c82b0c01aa097f016b830da02db04a5052780f6c195e05870891846bc17720bbd05008277c13c20a0307fd83ef401ca0fd701e0826d420be09730361837a41b3e03f707f98483c0a6a024907ff840241d5e124b05764039e002a03db00158018c018206ff035482e0c164e0a45051e8039a00cb0fd7005880394094a0a4f01ed832bc0b0e1123097c81eac13ca09e304fb8277c1ff60fbd04c680f04136a094304b985324231e0d4f017e80c3c0712016b08fd8019402da04790048802a401f2010707e9838c408420f150246812241c9204c70315815740abe0a45092382bd41fed016d87eb80f04136a105f0520828f41e8a0fff018d848fa00cb04a5052780f6c195e0587089181eac13ca09e107fd83ef401ca0fd7082f853240d860de906cf83fcc245e120f0124801941ffe105d01ba402c601ca04a5052780f6c195e0587089184be41f7a098d04da8250c12e614c9037d81d04020600790365838c40162016d084f839d4245a13c5052082aa415420e49023c8187c152e0a8880b6c1b2c00f20ff307fb81cc424c100b1803c84be40782097306a780d9405f603050048834ec026e00b1098e4027e1fae0fcb095c804b4020e04208024c02240182002b02528293c002a03db065785324017e009f04e3827141396004902be804a607fa04cf0928813f41d1e0d9302a9401260182002b000a80224013e0361051281294149e03db06578271c138a09cb069b80244017e00630531845e412e614c9002480adc014200a303e6852ec119a0f9f05f0805b4098e0f45047180d8c07ca0257045a827bc1d1e0aab08b3820f405ae0129000d83c3c257a096301cf4095e1e8a08e308bc826dc04820257018480c2c061e0ffd01f7849440af203fa812bc26dc1e8a08e30263845e41e320eaf016b82304107a0dc3025b8104c16761251026a8095c1a99041384348238c0af21499046a845f406760045063040f9614c60f45046682714138e117904f480f94116a04cb038f8567a07cb09e904718272c138a09c704db82474048203e5018480c2c061e0ffd01f7814d41ec20ddb01fdc526422fa028c81f7c2304003a0afd05d28451c11aa0589079240f96136e0f19075780b5c118210df041e40d8e138e09cb0a5d83e7c0f9a09c503f9827a4192e03f508ca8230202db00c10015800540112009f01b080124056e07cd04e28271c139614bb07cf82f84119a00a3005082894094a0a4f01ed832bc1a6e00bf00318298c22f209730a6481bec0e92016d003c81b2c06c608b504f783a3c1556071f052480e6c11c603e501cf8258c1fea0291009c82b04229e123b08be40f960f9a02fb0182849fc229e03d98394820f2073f0a63045a827bc15560a49038f8132c05e60eaf016b82304107a0b3b0296851cc14b6047d0209845840a06051b059a40e6e15560a6308a08431c0b260d5881b1c1b2c00f2098504a1825cc136e0241039c83a841da210cd006b805c603de00ce80b6c1bec06c20a2502528293c07b60caf04e38271413960d370048802fc14c6117904b985324230607f304db8090413d20c9701fa81ae40e4100498060800ac002a0089004f80d84144a04a5052780f6c195e09c704e28272c1a6e0091005f8018c14c6117904a1825cc2992016d0084856e406c604c707a2805c411a2038501cd802a427b203f9063c810ac118e0ee102448012410c5039b817e80d441e120dd3062a822bc11761163046340e16001a06c3003880d9206c7009104e582714138e04a5005f8293c14c6117901ed825cc299206fb01b1801e40d96036509ec80fe413da14570747810840e7e08af039e826dc1de5036584b980d9206c7088f040e81f14012208f3005f8293c14c6117904b9855ec0fda0535029f827a407ea08bb045781ae422760eb908a080bf411a200a908a48240c1f41016d8060800ac002a0089004f80d84144a04a5052780f6c195e09c704e28272c1a6e0091005f8018c14c6117904a1825cc299207cd0a5d83e7c17c20363026383d1402da08e306b4845bc1b86047b0434803e4015202fd017883c2412d208b501b5c27bc1491036384e38272c29760f9f03e680244138a00bf05278298c22f2094304b98040c06c600790365835a406cb00a9017e802b41d91036383e682714138e09cb0a5d83e7c17c200bf05278298c22f2097308c181fcc136e0eb904f48325c07ea02fd046081ae418a20ecb053e8450411c50361851281294149e03db06578271c138a09cb069b8161c1b7606a1072781bec0e8e0b4902118531c0de20ee0804fc00ac094a00bf00318293c14c6117900448250c0182001501ed832bc12e614c9004f84004056e01090aca806d40afa0fbd08918277c226a12f901a7826dc123a0eb9017d80bf4060a00a9091c802441ffe04790ae082904246e124d07e083a8c291a035f829a84022069f0ff3055584922017f0a4f0abb4027e094a0a4f01ed832bc0b0e0dbb089181bec0e8e09f7021084a4c257100898060800ac094a0a4f000a80f6c195e006304b98532405720759037e81cd41a6600890ac08027c22360a43005f8271413960ecf0954856142b720a9c805fc56541fae100102be84b6a013f0015037e80304005604a5052780f6c195e009f04e28272c017d) (ReplayFast.packedGroup 3 0x73c041c1a9a1251028082a5c01ca118f0431822ec19ea0add04634039607b6104d04358230c02ce0cf50a294014e12e602f1018080bf40b0e08f304a1802a40162098d08c780924019e07c5040e8223c2af607ed0a51814d413d203f5072483b94117608d10a4682e9400a6042307d08531c142e048d04808511a016309cb04e28271c12e6104d03fa8314411fe09e9064b80fd411860ecb08a4843941b590093851281294149e03db06578271c138a09cb069b845e414c20092804fc00540b0e00650512800ac094a0a4f006080f6c195e09c704e28272c1a6e004900448250c00c60973037d81d0407a2098500818353424a2))
def a13 : List (Nat × Nat) := [(36,0x3f41680a9050026410c07102800d4052014), (41,0x1f80f907803a01c00d406483041700b4058029c1440a004c822010c08504001e00e206c03401840a004d02401000700350148098028010), (50,0x2d01520a004c821810807102800d4052014), (68,0x2d01520a004c82180e205002480d4052014), (73,0x1f20e806483041520a004c821810a08103c01c40c2040), (79,0x1f20b4054828013208603c01c40d005002080d4052014), (88,0x2500fc07c83c01920c105c02c014e0a2050022010c08504001f00e206803081400800380148090020009), (95,0x7e83c41820b805482800e2029), (114,0x7e039819c0c906382a414009904301f006c018), (115,0xfc07803a01b00d406483081700a9053828013208804302140e2068030814009003901b00d4060029), (148,0x7803a01c00d806a83241840a9051026412408a04402140a0048), (184,0x2680b402c815408a03c01c00d4048014), (397,0x3e41d40e607203701ae0d50620308144054), (423,0x3f41aa0c9045821810804c), (431,0x1a20c9048821810804e), (432,0x7e83e41d00c906082a41400990430214090029), (433,0x7c032417e0b0053828814008804302140f0010), (434,0xf004802000e206802800e00520260120080022008), (437,0x3b019a0bc05802a8148085), (450,0x1e00a904c82000e206803081400700290130090032011), (461,0x7f83f419a0c105c02c01560a004e024811407c), (492,0x1f00a905381e006c02e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db06578018c12e614c902c381cac109e0027015b80f240ebe074703be81c04044e0c4d01b0835341e8a0857092882164136a024305d282132004f00490060800ac094a0a4f000a80f6c195e07b103fc8211c2242072b04278161c144a047900318014c004e075900584009e00c600490060800ac094a0a4f000a80f6c195e07b103fc8211c2242072b04278014c1b7608570121826d40126058703d7836741f3e0be10512811e426fa080b0422825cc2992005102108108c1a9a09cf01fc8009c057202a701588028c24a20501042682a5c02ce13c707a68531c082208590724852341d5e14a301c48301c06e60b09049d824e41efd0027889081294149e03db065781ec40ff2084703958213c00a6009306dd8161c0f5e0d9d07cf82f84144a047909be8532400aa1251028082134152e016709e383d3410b21149000e8009c07ea149c802ac25cc10ae0d4f04278090c136a07af03d881fe41b3a0f9f05f08293c22420a25023c832bc044a06f3002a847cc0722084d01708212a00a30063002480304005604a505278005407b60caf03d881fe4108e112103958213c00a60dbb042b8090c136a009303d7836741f3e0be10512811e426fa09730a64808a4000a00510050801540d86007105ad80a440526119a802ac1ebc0f6207f906ce83e7c17c2112104238527413d20c9701fa82134004e0ba50257401460f5e07b103fc836741f3e0be10002808a4048609b508908211c12e60d4f077680bf40612030f00388015400a2028d0a4e81cdc01520eb104f48325c07ea095b00d082134004e01ad06034014e0b0e03db02528293c22420a25023c825cc0e6a06fb03a080f4406c20d4d042b849440a0209b5012182624109a0733054b8514c1e9a14c7042c839241d5e0743077a401260182002b02528293c002a03db06578018c29920089002480194138e09c504e5828941a6e009100298027c01ca00e7037f8344c021202b70ac08250c036a09b504c6850b4062e0589068c8371c0a7a126680dac0424056e158104a1825cc209a08cf018e8089c2a520345058a80d440c2600a900018561a01cf02b70a648293c094a158101ed806d4223615b9052183b3c119d00e5804f80adc2992002b05278129400c600530ac080124002a03db037d81d04036a15b90467815f4260d009f802980194139609c5002480304005604a505278005407b60caf00318039401ce06ff004f81bfc11c214c90527812942b0203db009683a64048600f901c3821a419ea0dc900b6c235422fa0afa8073c012400ca09c504e58014c01ca08e10a64800ac149e04a50031856040112001501ed825cc223612c7046682a740142012c8072c23840182002b02528293c002a03db06578018c0df6010300968027e1a2608cc8029c0194144a002b02528293c0182001501ed832bc138e09c504e5834dc0122004900448018c0b0e072b002980adc0792010903a381df40e0201b506a68233c24a20501018e8089c11860751054b8514c01ca0db1076983d4c11ca0dd301978419a00a7001502c380194144a002b02528293c018203db06578271c138a09cb069b80224013e00b100294015e155a13368029c030400c6002b000a80194013e009300298028c014204a5052780f6c195e09c504e38272c0e5605870512834dc012200490044825cc00ae00e704da804b40f8a016d02108108c1a9a03f909288140426ee08bb054b83e7c17c2001d00b38514c1e9a041104688301c1d5d016d84da8161c144a04a5052780f6c195e09c704e28272c1a6e009104b9853240d86007100b682df424a208af026a8498202db098d04da822ec277e0f5302228234410c602d5075785234292203a908a28483201cf005700608018c0056001500328027c01260053005180284094a0a4f01ed832bc138a09c704e581cac144a0d370048801240112094304b985324119e016d0361808a400e200e704b1826dc005208b701488035c09960b7d014280a1c235608c301228098c04ca11fb0a908239202db104d02c382894094a0a4f01ed832bc138e09c504e5834dc08460d4d09288140411860a9700b38007401ca1453002383d341826114704724039e296e0f9f03e881294149e03db0657825cc299206c30114801c401ce0b7d045b80904219900e788268161c15a208c3054b8059c2922145307a68239200af009f0029802840182002b02528293c002a03db065780194138a09c704e581cac0b0e0a25069b801240112006304b98532401ce09b5009681f142af607ed029a83ac413d203f5045d8499c22760dad026381a5414c208d109bb83abc174a148d07cf80c2c00ae0be108608451c1a9a13da8073c030400c6002b000a80194013e0093002980284094a0a4f01ed832bc138a09c704e581cac144a0d3700248022412e614c908268233c0fea0eb104f48325c07ea08b704618009c136e02410765836b4098e069504b38239407c2022905d24027e00a600a3005080304005604a505278005407b60caf003282714138e09cb03958161c144a0d3700488012401120943003181bec0e8209850211835340de21251028081ccc152e145307a6836c4298e0e4903a18033c01ce104d04618027c003a0c0e8073c2614128600cf01be803d4060203d104b9826d4025a037701798234420ae0862804fc0304002a03db02c3800ac094a06fb06a684944084209cf04c280284149e104d046781fd4090203f48029c00540b0e00650512800ac094a0a4f006080f6c195e09c704e28272c1a6e0089004f8014c016306ff035482c9c049e04228029c030400c6002b000a80194013e009302528293c07b60caf04e28271c1396072b02c3828941a6e0091002480224128609730a648039c00a603850210835341b8e03f90928802c4015202fd00568353c05e2132708268230c12c6053f0868402c6000613d900968413200a7005304da826dc0fea0eb1045b4014e0b0e094304b980bc400a602fd0180802a40162098d08c784f042af6053f03f64039e139603db04b9803e401cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3db09be844840ff209730028815e410a2005306e580d1c12ba09b701a8802a425ee07368029c298c065a0335042c833e410810051842a804340df60735015b80f6c094a0a4f08908289408f2137d03d881fe4108e0caf06a6849440a02084d039982a5c28a60db1042083b4c208a11b68013c01240f62112103fc8211c0182002b02528293c002a) (ReplayFast.packedGroup 1 0x28c1ec412e606fb00868015400a2085707988213c0afa131a802ac1ec40b120227098d8213a00a30855008680adc149e))))
def a14 : List (Nat × Nat) := [(19,0x1f20b405482801320860388140052014), (36,0x1680a9050026410c07102800d4052014), (40,0x7c03c01d00c906082e01680a9050026410c08003c81c40d00610280104068029), (41,0x1fa0c105a02c014009903c81dc0ae034), (42,0x6482e01680a9050026410c0790308164068018), (43,0x1fc0f707a83981ac0b6), (182,0x5801fc0f8070035810007803081700aa050)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f1044783d44111501b584e5827240d160c870058819e4118e08b10521836e2035b08b907bb82342030f007f04b980f441bea0305075c8353c08e6012502ee8176408ce046f01788258c12d20d4b009c8040c130a14c901a180c7c0cbe0b2f03b784d2400f61201021882844145e01110971822aa024b136104674044607a20973076284cac0fd9008982ee8176408ce046f003f825cc07a20df5018280bc4136609b104b48352c1a9e0eb9014c85324205a105f07eb83fcc1f96062902bf8167c1e0212eb0044830cc0652023103ba8197c26720287090081dcc145e0a65008883ffc2a160263039d8407420120a1101f18110a0223065f032c817740bb20783003d81a0414260ac68044c3fcc1fae03d104b980b3413520fff02dc801ec188a07ad0218854ea00ab098500818250c004e0015003f825cc07a20df500a08033c01aa09bd04a080a64060a04a90a6480c7428160325056080c9c00aa00ab015c80a9c102a07bd08168221c115200890a4c807fc042e066b07728228c0c96063b04558217416a60ac301348096c0ed60d4707cd823ac126213b9060d82ef412360bb903f3810c423f1008981e882b040c9a089f04548221c111207bd040a82504130a09130597838dc048e0241044e827bc15560af7026c8022401ce08ab01348097c1f3608a30063815ec10ba01018325819aa01cf068b003d8027e0c7e06668044c2224102a099f0561822ac0d160c7f033340156130a010304a18009c002a007f04b980f441bea0141006780c9c29920299056080c942816031d006a826f412820199009c80c14095202f1075c8352c12c609b1002a8027c011202250a4c807fc042e07bd0443822a40cd60ee504518192c1156085d0166809a404b6076b0072c3e6c01830931060d40226144a09c504e38258c12d2007f01e882b0409520b2f0123807cc01120e43044e822a40c9a00c104f78227c086a04310528814c4216e0a5f0524819d4145211148044c0f44165e01f30123838dc122608f304e28271c13620969056083aa4253e006d00c381ef4110e064d07ca8227c133a0af7026c80222013f102d082f80894165e01f307218061c02fe09a7000583e5429420562802ac0c74095214c90233817640bba09b304d88258c12d209bd04a0801fc12e603d106fa806640272029900818261415820327002a827241396008904788027c044a149900ff8085c115208a30058822ac059a02690782823ac11d20bc505e182f6c17820bbf05dd80304086a0431060d848f201830ff503f3402c60d160ada804fc23c411de032701e882b04137a094104c28244c165e0e370123807cc1c8608a9003d822ac059a0269012f83e6c114600c70065821740c960ab28044c272c11e609c904d9826c4209a008901128085c0f7a0887045183e54059a02cf04558227c0d160c870049c1904227d008984e5823cc139209b304d880f4412260b2f071b8091c03e6006d00c381ef4110e0f950166822ac00f7068b0662401b6139608f304e4826cc1362099104d383c141f2a08eb04958249c0ad9005586fa80a6415820199008182614205a0fd707f985394044a0c450597827ac048e01f50946807cc160601870028c2bdc10a50027800a85324104607c90410822540f9607ff044b82f441fa2087d05808389c144a0f9f05f0800ac004e077d01e580142004f14c9000a821f4005607cb045281f240ffe0823044b82084112a0bd1071383e7c1b320be1015c8040c130a0fd1051282c040952094304b98009c0bc213790048802a401b6013d00c98033c1bea077901ea819840af6058b06d48234a004f14c9000a821f4005607c903e581ffc1046089704108225417a20e2707cf82f841fa20a250580812a400a203c3081d8009c11ba005504648018e0afe0625077240156078608dd081d81f2c114a07c903ff8208c112e0821044a82f441c4e0f9f06cc82f840572010304c283f44128609730a6b8534c019e022f02bd818a411a602d300ae8286410cd005183e5822940f9207ff04118225c1042089505e88389c1f3e0d99015c821f40206098504a1825cc1bea14030a02822cc1eee08c88013c53240f9207cb03ff8208c112e0821044a82f441c4e0f9f05f082c041fa204a904a180054078603d5081d8009c11ba08c901fe815fc0bb60e2d07af810940c820867002380126141e14468015c10ec00f607f08013c53240f9608a503e481ffc1046089704108225417a20e2707cf8366417c201030a0c82374130a094304b980ae429ae00cf0314803540bba05d907e8812a407aa14d301178195c0af608d300ae80604032600a909d08021410ce14fb041d400560182006300158293c094a001501ed832bc000a01db00f48078c03aa01cd00f2801b404ce009d089a843d40e6e07e9015b8271c144a07eb04f78132c19be0b7d059d846ac2af61499010c8561c14c604f68002c005407b6002b02528293c00c600c10a648012426fa00270ac082154056e0055000281d041932085704da801440af2085102be8019619320857042a8213c24d20243088f821641e8a0dc904b38419410810051837f81d640f5e07b103fc836741f3e0be1089080f6c12e6042306a68371c0dea125102808152c0a7a084d03a781f7410960003000e824741cc1000582528215400aa02b70a648293c2b0207af03d881fe41b3a0f9f05f080f6c26fa112104b980144000a0a43062683b3c109d00058a648293c094a1581088d8131c1e8a0004802ac08d400a90005842c82154056e14c90527812942b0203db0512811e412e600050032810ac084609cf01fc815e410a20053012f802240202084105c784e7c096610428044c298c10aa0c5506e580d7412d209b706e98292410960a5b04264019610aa0489042080404008e032f00928317c068d0005842a80adc29920a4f025285604144a03db0088800140df2006504ae826dc070a07368032c2154056e0973076c8372c05fa02ff0197802a410820b8f04a884e7c1e750051842a80adc29920a4f02528560400a1) (ReplayFast.packedGroup 3 0x3ab07c507c8406d611e608a1044e8061e07fa0afe8088c0f5c144a09cb047982714138e09c9003f825cc29920111021a810c414a20d370048802a4000e129f06f3824fa002f04a9082f83f5c1fe60fcb0314815fc0b3e0f0109758005c06520ee5061980b341ffd001787f9840b40a9a03d1000a801fc095214c9000b80d0c02220caf0143827ac139a104f04f2814c40a2e100903a6842ea0113007f04b980f441bea03050178826cc1362096906a58353c1d72010304c2812a42992046b0239817640bba008904e48271c138a09cb00928061c0c52032900e6830cc059a01ad003d83bac165e0e330a4c806d2039b))
def a15 : List (Nat × Nat) := [(2,0xb405482801320860388140052014), (10,0x5a02a414009904301c4052014), (11,0xb005202200f907803b01d00c806002d015209904302100f807503901c40de06a03401900c20540280130082038014808802800c), (19,0xf906403001680a904c82180e206002800d4052014), (21,0x1c00a104c8180082021), (36,0x1ac0b6050825c10c016), (40,0x3b01b80cd062023010c084037817c098047), (42,0x3e41e00c806002d015209904301c40aa05002080d4052014), (49,0x7f83f41f20e806a82e0132078), (50,0x3e01e20e006a03041700b4058028013208003601a00c205802b8140080034), (54,0x10a07203881bc0da05a0238088038006), (61,0x1fe0fd07c83d01cc0e406e030814407c), (68,0x7c83c01d20c806002a414209904301d40e407103401840a805002080d4052022), (73,0x8003fc1f40f906b833c0fc06f), (79,0x8003fc1f20f4074039c170078), (88,0x7f83f41f20f406c035c170078), (96,0x5040b803c010007402800c), (114,0xa081c80d406603201700b404201e00e804402000f005001800a), (115,0x7f83f41f20f407403901b80c205c02880f8078), (128,0x7e83e41d00d806b82e016e078), (136,0x4a02200f007403001700a9050826410c08503c81c40d006102a013009204101c00a404800c), (146,0x7e02a413208804301f00a804c), (195,0x35419a0a404c822010a004), (214,0x7f029013208804281f80a804c), (218,0x6402901320880428150098048), (230,0x2901320880428150098043), (234,0x5d41a8054021008800c004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9850081837d405320141006781de4001602b908168052c11420ac10a05819341152089f034e819840af6058b045182cbc04be024105434002e002e098500818250c004e03d104b9800540e2a0df500a08033c0ef2013d03be8002c144a03d709bc802440152014b00bf8502c0322104d0003822a2032314c906fa80a641582013d00818250c07ae0a2509bc80244015209cb04c28178414a604a9034e82a941dd20661054a8162c08320b2f04898091c04820b37033982abc14860a65063780644113a064d026c84424113d019184e5823cc138a09c704e4816e4000e092d094f810c409b2150680bfc23cc138e08a103e2816e4000e14ad03f683e7c086a137680a5c0f5c144a137900488272c1392077d037f81784095214c901fe815fc1cfe076907098109416160661037a8283c091a0a95030681824288e1455031d815ac0aca0567026e828240eda0a8902d3828ac00ab0a7105398328a0017098500818250c004e03d104b980054002e071506fa80504019e0199014c8178414a604a90a64840b400aa076901128540428f60e7d059784b24188a0ff307eb8091c03e60caf02a183f3c1c86017f07f28002c0f4e126a802ac417c205a098500818250c004e03d104b980054002e071506fa80504019e00d504de825040ef2037f01d280a64060a077d02f0812a429920fcb02bf839fc16160ee507eb81dec1ffe09b5081980c8405f21025016380b340c960fd303b58046c0296076d004283c042aba005480a5c49741995008581b6809dc07390055859780a1c1c6e024d013483e6a002f002702548250c002a09730a648005c0f6a087303fd83f6426ca07b7015c8289407ae0f9f05f08366403aa005501e480f04076603d3044182214011208790112803340536019301018063c038600850183802a401f2085b03218052c273e02d30331820c40c5204190802807dc02c2044d023c8294424fe07e080b0c090410ea08830311822140c86022503db81fec10e2081105748321c01a2011100b04052e076608850321821e4044a03c1044180f4c03aa08710408817640bba0c8700a5826dc048202f5014583fac1c120689016f820c20297088503218220c10e205d9040881774190e00d1043c8089403aa07b703fd821d413de1507031482ba40222016100fb80a2c200a014b07f58281c0d0a04bb0a754058611060aab03db81fec10e20811013c8091c1c560a2f05328297c201e0a05043b8142c02b20e2f00d980496004a08308088c541c15d20c870321806440bfe028b07a48091c09760e2b053283ecc1ba100d18509828540d0900858442821c4102204a90048850f4010e008502ec8177410b6083106438190c097a14ef020a81242019b0873011281edc0f6a07fb09b283e7c1b320dab070b84fcc1c86087b00b0821dc225a10048044c1edc10e607b503fd84d941f3e0d9904a1838b41ebe0641042d821ec01f214f0802ac07540f6e087303da81fec26ca0f9f06cc80ae4095209730a648015410f202250a70821d4290a0883055580224060e030f0065c3c5c283500898088803e410b601070084821cc299204a9002a821e403aa14850441825cc057207b703da81fec26ca0f9f06cc85384044a03d70512821bc101e087104088250c05e20d4b04ab82584136209b3006680224273e0831016b80b4405be0885034580b4c0c8606230331810540af60419043d840141b56029b00cb8080c15820285071b8034403f20feb0130809141382068907cd8321c0196044d02494022610e602b904b980bc412c60d4b03db81ed40ff6136507cf8366429c208750a6480754290a088305558089407ae08710408812a408ce05d902ee802240cb606530574804940536018f056080644110a0dd307f6821dc0a62002903f040646190e0feb01ca83832024b085b043a82aac10e6022503db81ed40ff6136507cf836641b5613f30a0d821ec10ee066f06858180414260f588044c21cc05720d4b042d825cc0f6e07b503fd84d941f3e0d990a70821d403aa1485044182aac13de02250044822141ba602d7043b820c40322029b056080a1404be0247043d8049415ed00cd807c8216c0212088301eb8289409520629006680c5403d2139f0169807fe1f8e083080f4c21d410e6022500ea80ae410de080f03da812a42992046702ec8177401120885016680b5c10620191014d82b04050a0e37013480e4c071e024507cd8076e126a0c2480c8c216c10ea08830555821cc044a07b703da81fec26ca0f9f06cc836ac2836087b0504815ec1c9a0d0b03388284c097214e28088c21cc09520055043c8089403aa07b703da81fec26ca0f9f06cc80f5c144a02b904a1825cc299215410a6b80bc412c200cf00888064c0152143d02ec81774032101d5821d801f40fc1019184b9821cc05720d4f0441818a405e2096903db81ed40ff6136507cf8366429c2087504f7808940112088506e9821dc0222029b00c88064c1582028500548097c048e090b0043821ec15ee005b042d8049613a60e6e8088c08941c2e0e430628807cc0157029501424022611060873011281edc0ff60871040881a2c00f615070123810c4221a07e0802ac1edc10e607b503fd84d941f3e0d9901eb80ae41286097301fe8384c10ea0eb90183836ac10f60089007c8041c00a9008983db821cc0f6a07fb09b283e7c1b32030706d5821ec05fa00a90aa08021c0466005586688216a002f002702548250c002a09730a64801fc07a209850081837d4060a03a500a08033c01aa094104de80154002e02b7005580ae4054e02b109d7840b4110e08a10512815fc0c6201b5077281984136e08ab0359840bc158608330618830cc1c0a044501948055c10ba070501b880dbc157e023905974005e00aa098500818250c004e0015003f825cc07a20df500a08033c01aa09bd04a0806640272013d014c80c14095202f1075c8353c1a96096904b1826c413660089000b823cc144a03d700e6804940c5201b5008880ca4186602cd04d4806b401520ee50003815fc03a9) (ReplayFast.packedGroup 2 0x25f00bfc0a6c158100cb843980894052a019300654052e001607b703da821cc0ff6136507cf8366417c202b90408821c416020fd9000b81df40dfe05e10013812a41286001501fe815fc1cfe014b07098220c0c62087504da8263404920d1905ae803e40702085b06d5840da0017001703be800540e2a05e105298009c0952094304b98532407a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x52f0553821c4102205e1052981a7403220c85030d407e60572097309f980b6c004a01e9818380656032a0197883d802ea0323087302f083ba41626064b0442821ec1b56) (ReplayFast.packedGroup 0 0x19184398454410ea))))
def a16 : List (Nat × Nat) := [(5,0xf906403001680a904c82180e205002080d4052014), (11,0xf907803201800b4054826410c07102800d4052014), (42,0x1dc0ec07583741b60aa), (66,0x5f81fc08003f81f40ec07503081740b203e), (68,0x2000ff07e83e41aa0c806002e013207803401840a004001a80c0052007), (85,0x94838010006102e01600a0020), (101,0x4a41d80e0064030010a08003401840aa0500260100052020), (102,0xa403fc1f20c806002a414209904281a00c20550280100052007), (104,0x4001fe0fa07b028413e07e), (136,0x5802000ff07e83e41cc0e407003341840b7051027812408a03f01f00de06102c01540a0020), (146,0x1800ae027810001e007), (165,0x1f20d506403001680a904c821810007102800d4052014), (176,0x1600a704001f20f507303801800b705082040fc07c03081740aa0500248100040007), (191,0xa4838010006102f01540a0020), (200,0xfd07c83c41cc0e006783201800b805b82a410007803401840aa0500200080010007), (202,0xb8052415c08003881b80d005001800bc04c00e), (203,0xb804b815c08003881b80d005001800bc04c00e), (234,0x1800a104c8184080021), (237,0x5240f403e01e00ec06402a), (244,0x52415c08003881b80d005001800bc04c00e), (252,0x15501900ae04282000e2055028013c09202f0148098014007), (255,0x1fc0c005701c40de040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ef03db81ed40ff6136507cf8366410e2081104a1831fc0c86064107228216c10f60877007c8011402ba025d0054803560426020a804cc1edc0ff60871040880f6c07fa04cf07478364c10ea0fc103f0401fe07b605e70512812a4287a14c9043e8161c12e6007f0094821e401160ee50442840fc10ee0b3b0928821d41d720241018480c3c1b420ffd043d81f840123053506274022e10fa094304b980424044e0ee7043a8132c09fa053f03f08000c06c9007f83fd84d941f3e0a2503db81ed410e208110a64821f40b0e05e701ed812a41286097303af836640cc20ee5033281acc110a007f0112840fc1dce0877043a827bc0996052d0acc83914192a0509014282a4c052a0a890054818f42829007f837e80f6c10f203fd0267832a4084a05610537815ac156207550a624001e0016058702f380f6c09520943000a825cc2992098500818001c14a60759037f81c54195e0fbd065f8011c0ef200cf006d805041bea136301e880f0c07aa02eb074d81f240f960fd107558237c11ba0643055683e7c154a0623043382f8418da13a1030d8000c19c5004781ed8161c095206ff065f8179c0eb20fbd0529832bc0efa14c90585819840c2604fd027f8011c139a0a2504e984de4084a06f50507812340ade14468023c1c5414a609fd04fb8110c0dae0ca08003c040c130a000b02c38179c09520943000a85324000e03d101e580f0c076a03d5081d83a6c104607c903e581ffc112e0fd10755823740cc20b1103228190c155a064107cf818940c52062305748382c10ce08d305f082324019e0c8700438011401b200f50075820ec09820a4b0717817f41456048303418284414ea051f045f809bc0b7900078081826140016058702f380f6c09520943000a825cc29920007015b80264057200a300488271c138a0a250094801fc119207c9001583aac1bea0f9f01828050c0272014105f08033c064e0eb707728237c011608b304db80bcc205e02d5041d822fc273e125104338274c067a0e01002384bfa011709c7075583e7c0f9209c5015c825cc09960b3b06d1822fc0a7e0d7303f8401fe2992000b02f38161c000e02b90048804a4138a09c704e480f6c1f7a00a3015880a9c056e010304c2812a41286001504b9801fc1bea0305014c804e4028201a9006780354128209bd004582b04064e0eb707728052c136e02410597838cc03de01610477823c403120ac301348096c04c60d4906168064411d60b5500cf8389c28da091d0490852741f3604350218824d4018e0a050287822f40c96086080c4c2614020609730120838cc12860df500a080354128201a904e48161c1f7a0fa705e4823641ca2064b0475821b40ed60259046284944189e0ffd029a8527202c309b70479852fc15860263003682cec16aa141f04c983e520297098500818250c12e60df500a08033c01aa09bd04a0804e4060a02b1015380ae40b0e014b0477823c402c20ac3012f809a404b6026300c8822b411620c4f0325814d410be018903f44070e12360f9a80c8c0ac4054e02b904b98132c16760da3045e814fc0c9607eb0430806260052091b03b583e6a02c309c504e380ae412e608b907d38132c16760f9f06d1823140a7e0d730a4e4052e11e609c504e384a7c297e0b3b05618098c00d9008b84b9837d4060a010304c2812a42992088f09b8819841dca06b3004582342025309c504e38272407b60fbd009440246000e00a3015880a9c057202b70081826140016058702f380f6c09520943000a825cc29920fd1003f837d4060a029900a08033c01aa094104de8024415820327077283ffc04be026308128402409c20c4f073a814d41fe6134506224024620be14c907e8812a412e60fcb0318819841dca06b307ff8022e15860c31061980ca40e0a03710044c2cbc002f0e33011c4001e0206098500058161c0bce03db02548250c002a09730a648001c104607c90410822540f9607ff044b82f441fa2002b0713828941bea0f9f0182804f40272014105f08352c05e20b7300678035412c609b104d9826dc11ba09bd0459818a4011613cd07728199411be014b016b836641076139909cf8219a000f010304c28002c0b0e05e701ed812a41286001504b98532400fe0df507ad80c14027a013900a0806641a9602f1075c82dcc019e00d504b1826c41366094104de8005c144a008b056084f34064e0ee503328001c0122014b045c8374c04be08ad04588313c0a6a008880a5c132c09fa053f07fa8501a012308f304e28271c253e14bf059d8374c059a006d844681f0c1f29000784b980894165e0e3704898091c03e6006d06288001c0311006d847982714138e0969094f801b41d7604cb00c4814fc2356001104964022e01220a2504e28271c0b0e05e701ed8250c0f8a088f045784dc4099611ab09bb83e7c17c2008b0066c13f40a7e00cb87fa852720117075f000380ca40152008b061940246139609c504e38272407b603fd026784bec1d1e0d930044c3fd40fd1001784b98005400fe0df5018280bc412d2098500818250c028200cf05b983ae41a960f5b00058161c0bce03db0254853241fe60fd703148005c1f960ac109e683b941ffe150b06e980b6404be026b080e84024204a0a4b029681384195e139d07ba84f4c1399001787eb818a41fe6058702f380f6c069e059f000b8009c03ea01f105974009e25d60f0104e64005e1fae04a9050f8288426a60e05051b8407418c60fab07ff4002e09520943000a825cc29920027000b817840e2a077d00058204410e207b5043981fec1fb2136503db82c0405720a2507cf84de417c20d9900488032c078203b301e98220c110a0089043c80894019a029b00c98080c038600a9007c8216c089a0b130696805840c5204190802807da01970017000581edc102207fb043882c041fb20a2509bc802440f6a087309b283e7c1b320be1015c81df4002a071502f08009c0952094304b9853240296087908a8821d4154e00cb0054803e410b6139f0226820c403f2087700c883c6c1105) (ReplayFast.packedGroup 2 0x885042d840fc1ce6087704af8042615d612508081c21f412e604cb059d813f410ee053f03f08000c063100f5803f80f6c0bce0a250254850f40ff6136507cf81edc0f6a087104088532410fa058704b981d7c1b320099043c85214044a08830773819ac0c46087503ae827bc099600d90442840fc10ee052d006dc39140a1204e305744036610ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7e0803fc0f6c0bce0a250254850f42992087d02c38250c12e6007f007a804a410f2008b01938040c10ea09b7075c809041dce030101848085c10f614f50335819040c96) (ReplayFast.packedGroup 0 0x22e167e))))
def a17 : List (Nat × Nat) := [(3,0x7c83001680a904c82180e205002080d4052014), (5,0x7c83201800b4054826410c07102800d4052014), (11,0x2b00e006c030010007803081700b2054028012008203c01c00c0040018), (19,0xf406e03601aa0a20450218108054), (35,0x3e41e80f106483001520a104c82180e2029), (54,0xce03901a80cc064027008800c004), (63,0x1f20f006483001680a904c821410007103401400800350148080028007), (68,0x158070036018008003c01840b8054028012008203c01c00c0040018), (69,0x68033c1800af0460220080010), (72,0x74035c19e0c904c8244110048), (76,0xf006a83241800a904c82141000710340100040008), (101,0x2bf04401200500180080018007), (102,0xafc110074036019a0c906202200a00480180080018007), (106,0x9483580ec05e02c015c08c016), (108,0x3fc1f20f7072032418008503b01a00c2058026012408003501800a404c007), (109,0x7e83e41ea0e806c034019e0cd06483101840a2046022010a04c), (129,0x7403801b00cd064830017008804282000f007102a814009004001a80a4040007), (132,0x2980e806c033c19208804281b00b8055028013409000c), (148,0x3c01d00e006c03541920a904c82140a0048), (225,0x3901a80cc06402d010807402200f004401a00a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6309408073c1175011982e48232c02a205cb057781ff408660891040f810dc21ce0f9f021c81fb412ea05c3021f810bc0f8a07c7068182a9414720a530526820ac106e02bf06b48228424fe0ea105678073c115e0af5027f814741175011384658172402a205cb05b182bbc10f2043903f6825d40b86043f021780f3c112207fd03e38207c01fa0ec100e88213c105602bf0086822841c0e0acf0467813fc1a060aa50547844041d8500fd843c80f3c17960bc304488223c103a081f0431803f403c20439021b810fc0fda0b2904ba8044c0232011b084e804bc1cd20e0704688261c109e08cf08fd8430c1bae02bf015b82f6c20de08ca80f0c21e410c600fd01e78078411960151011b801e4165200ed0552825d41c0e08ce811bc232c112207fd03e38207c0fda0a5902a782b5418f901e1843c81ff412ee02b5015b83e94222e084f04c2839c41e96007900e9c3dbc0fd901d18a648445c109e087904c2804140f8e0891040f81ff4160214b9024c803c4169e096505288294c0896044d03f68232c139a02b501e5839c411420b6b021f8160c1b620d4d04638140424a20d048078c1264291d00ed84318232c0236109d006bc51d411a1004d806b803c401da004d056440236001e08f500208023426d501c784b8800640059015184658038c295d0147874481004256d0133829b814d40059011d8402822440ffa07c7040f820ac160205e108aa82d3c1bbe04228075c53241ed10045858780cec028e00eb0022852b201c702c10a5882332018f07c704488207c0ffa0b010a64846f4119609cd02548126410c600e3015a852a4055a02a304508160c1cc608bb00638071c03a208af0069c423c0fd900c784508213c020a12690465826d412ee0891040f81ff40f8e09cd047a82624077e088f03e2820742122083706348292c16ea0a2d04a58289c018e0e1b0099824f4023a011302428121c05ba09d701f380f741d2a02f3073a849940fda030904578513c1262130300a8836441f3100c781828050405e600cf006980b24018e00c9061b83e54039708fd060f406f6066e032f019a82344209208c68071c126410c604a90a64846f4109e010509348232c136a0977047a82624077e088f044882f2c17860bd903e282074037a01cb089580bc4163e0237018080c142646013304a48044c01c6128307c982b241262136d07be4072e0f8e0891040f81ff4160201df00e980784039607ed021c84682037b03bf04c48232c12ee14c908de849a40952049904318412c11a207c704488207c0ffa0b01042780414136a08a1013c8231c081205ab065580cdc163e034b02a480d7406aa0cdd017b804cc037a109d045d811841ec5027981df826241196097709348218c209608d1042780414136a0335067382c7c06ba035502a480bdc026601bd084e822ec04ef06050137c0fa404d705ad07074079e128a01e7000482af204d3097509d44099613d6100302c681b9c0ba1026187df8330204b708f50548817dc21b5025984838243c228d02578518828a42321024f85c08236a049b0b3d02f18523a048f02b907b340916123e0147083c4090e1bc208b48120c13ec0c220f2e80c7c02b4031e00a589c28029204730a7f054c817ac046704e10294408c611c20aa5044d8209c191a0c430471817c424e50077803b801c407e1018181e080f1c0c29002580c280604028e14ad0012806cc293e06190117c0b0c295d022983528298c14aa06e902a78089e03ea145e8043c25c411e609c30a5680074010e004500e4c302c014d014580e480904028a1104807fc03fc023606fb072b804da044b0a55036f832620433094f04a88121408aa00a48054c020c172200b904a882c34015101e580f18079407e1021784008226c29760f9f03e781f341c720d6900c88201a042702ff017d825ac040b00210101c2e4403f309550017407d6154a13a70813407ce1002089b0a5d83e7c0f9e07cd04168359c16b1003384c5800cc04960921060c407c60b0614348098c04c403df095f083c4064e100207cf045383de419c20f030800400de006e014d80a68300a020f0107002dc00e400b50191895a820b20313064f093d405860bca14b280a7c52040466090500a5c2e6c295901238555840340ced0103835082894149e1153006c8176408f100f984b981df41db100d984f78298c1556115302628292414fe14bc8050c250c2719008b80c98063c00ff0dff00544011e22a608a88005c27141f7a07ed087381f1427b20f9f0714835cc115e0b3b045d4001e09520943000a85324001603db02f38161c000e087d03da8203c0ff60fd909b2821bc0f6e01d5051283e7c17c2143d0045801fc0eb206ff03be8011c26f20779007a821e40206087504db8090401b20885007c80284054e02b1019881dec155a0a950a1c84cdc10b60cfd043b8098c15820297014e80e9c019e0ac909298373412be098b00648048c28fe01b6807cc26dc10f207590a64821f40bce03db04b9803e40e96014b043d833f410ee02d50131840f405f1014b81208331c042e111c807cc1d642992087d02c38179c07b6097306cd849440a02054b043b81d3c0fc2001d053e4036610f20875012081a441a5a0d4505888216c10f600f9010b8036201eb0a2501ed80ff4099e042508d58364c1be1008b81e480f04076603d303c08220c110a0661033182c4410f6062503148188c0c860879042d8085c01f2008b0051821d4136e0241006cc50dc029e0c8b00fb8257c040a0aea8051c2cec19b60e748045c190c10b600f9010b819140ff6136507cf81edc0f6a094304b980ae41b32015d006c802a4028a0b64803fc532410fa058702f380f6c0952094304b9801fc056e02b900508028c02520879008180cc410ea09b701208022c110a0ee50320818fc064e087b010b80a14052e029d01508033c03ee095f026a82b4c1ec20cda8045c21f410ea024104db8523410ee125100a78274401160535076881f820117087d043a80904136e0c4f043d8085c292e10790418824740115) (ReplayFast.packedGroup 3 0x5c9027f81e4c05d202e503878070402820139021c81fb403c60975021f810dc111e07c5040e83a441b8209cd07db84e94118e08f504ee8398c095208fb047b823e41fc20477045d82334183e125308c0828b40042025d00dd80ab4054609af0188830da022707fd021982244103e0437087383e7c10f2043903f6825d40b96043f021781f140f8e08cb00a88044c0272037f008c8233c04f208a10567807441ad2082b088b8294c109e0ab7076f822ba04f30151046581ff408660891040f810dc21ce0f9f021c81fb4087e07c503e380afc1bf201dd06fd820ac1f52127f045d8294c115e01e1887f820da03a308a1046581fb412ea089103fe81f140f8e081f0750822bc156e0e91052682734106e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c7040f81ff411420acf016281724085e04fd03c8813fc0272043903f68078c08660437087383e7c087a087904ba810fc10560a53008c83a4401ee0279857884e920233082b03f681f140f8e08af048e83fd4295a0be10479827741e7e144e807bc10f410f21117042781f1c0ffa0891041580b14103e08a105678294c01e20863007b82614085e) (ReplayFast.packedGroup 1 0x170891040f810dc21ce0f9f021e821e412ea043f021781f140f8e08a10567803dc1ad2000b013c403de1122))))
def a18 : List (Nat × Nat) := [(3,0x3e41800b4054826410c07102800d4052014), (5,0x28211007883a01c20d4050827813209204801c40d206102a0140090011), (18,0x2aa053829010007883b019c0c805801c00bc058028013c09a04902300bc014008), (25,0xb882700c204d01a808003a019), (27,0x129042015409a02400c8030010005), (34,0x5540a404d81900b603f81a00ae050026812407c03801b8098014008), (35,0x7c839819a0c806082c014809e04e02140f8048), (38,0x8882d816807603a00f807003701a80c8042019), (45,0x11802c0154070035010006402c008), (59,0x6802c012208c0440184042019), (63,0x12808802400d005001c00c00520240100044010007), (67,0x55405402140ae04f02300e006e0290120044014008), (69,0xa482400d005001c00c00520240100044010007), (70,0x88813c0920370178064022007), (80,0x2d00e806801e00e006a0300148098028008), (81,0x3a01cc0d806b03341920c00440214090040), (82,0x148094032015006802c01400920300148090010007), (84,0x4b82500ae03701a006e03001780a401c008), (99,0x7803841a80b905a02a413208403e81e40a8041), (105,0x70835019a0a904c82200a8010), (107,0xf107603a01c20d405781f80e0054), (108,0x2000fd07c83341820b8058029c14809e04e02140f8040), (113,0x1d20d403801a40a8029), (117,0x2aa04a01c209904501a007003701800a402200a), (118,0xec07403841a80b6038015008203f), (120,0x1d00c205b82c01520990490228110028), (122,0x7003601aa0c906002e01520a104c8214040018), (124,0x17007c82a40f207103601840a0029), (126,0x5002000e106a030016c09903c81a40c2054), (127,0x280128060826410007f02080dc0600290130080032008), (129,0x7e83e419a0c105c02a413c09c04402140f8040), (131,0x11802c015406a029010006402c008), (137,0x1c20d4060028413207903801a40c2054), (142,0x1f20f106c03501820b80500150050018), (145,0x2000fd075837019a0c905e02300f804c), (152,0xa003801980c004001b00c205c02c014009a04402080f8060020), (153,0x110068833c1920300088038018008), (162,0x38019008003081600ae0550278134092008), (163,0x3601a80b805102801320880438210030015), (165,0x155023009802c00e006a02000c8044014006), (166,0x129042015409a02400a0030010005), (167,0x2aa046013006102480e006a02000c804401e00a), (168,0xe906a01c00d2054), (176,0x7483240d2029), (192,0x7883b01d00d005802040fa061), (196,0xf306c035c1aa0cf05b825810e056), (199,0x88832015006802c01400920300148090010007), (200,0x1f00c104c81e00c2028), (201,0xf8067833416e0b505782640f0048), (222,0xe106a032413208703c81dc0a8037), (227,0x11004801a40a0049014804401c00c), (228,0x54021808c03801800a404c02400b0038010007), (229,0xa081b0078030015009002a005), (232,0x2bf04402000e807083601a809004401c00c20540240104040008), (233,0xe106a028012408802a012005c010), (240,0xf1074035019e0cd05801c00a802e), (242,0x58028012208c04401c40c2051), (243,0x78034415008003881b00d003801800a4022005), (247,0x70033010006c03081700b0050026811007a020), (248,0x1d00e10648280132091044021c090010), (249,0x2500f805401e007003701a80c005e019), (250,0x8003f41e20e906e03401840bc05802880f8070), (252,0x88014006002b010004401c008), (257,0x97044015c06e02800dc06002f010004401c008), (258,0x97044015c06e028013c06e0300178080022008), (265,0x2e20ae037014009e0370178080022008), (267,0x1f00c103c0184022009), (268,0x12807702f816e0b005782a00d003001700ac052008), (274,0x7e83c41820b805002440e2011), (275,0x8003f41e20dc06803081820bc05802880f8070), (276,0x3f41e20e106e03081820a204881f00c2011), (279,0x7883a40d2049), (280,0x8003ec1f00f107783901b80bc03e01e00c205f), (281,0x7703781ae0d0067832819204e), (283,0x10007403841a80a004c81c00a8010), (284,0xfb07c03b81d60e907203781ae0d006782a00d004e), (288,0x3e01d20d105401c40d0049), (289,0xf807603701aa0d004602140f004c), (290,0x70033010006c03081700b00500268124040005), (291,0x15502500a804501c409203801b80c005200a), (294,0x3c41920c205c02dc1600a90510248114028), (295,0x5801f00e004001f40f00500268124082019), (299,0x3b01c20cf06682bc15609e04e024811404c), (300,0x14e06701fc0e2061028013c04e007), (301,0xf1077833c1840b6054829c14409e04e0248114007), (304,0x1d80da05a82c015409e0490244114085), (306,0x3b01c20de06d83601a00cf0668280122011), (308,0x50018007d03c8104032011), (309,0xff07703841a00cf064823810e04e), (311,0xff07703841a00cf06482bc10e04e), (315,0xff070834019e0c9057821c0de04e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1200801fc078c013608cd008580f3c02a208cb0005822440ffa07c7040f80afc021a096f045082b3c0b060545027f813f4050a0075011a81c2c007e09cd04e9810b4009600ad0680833f411a208c7012f80cb404160359010a80d241d82012f03888213c12ce0af28056c22440f8e081f03fe8026c119a02bf045082b3c0b06000b00a88232c0a8a04fd001f8273413a6042d0748822bc09a604ff014281c2c046a010b003a825bc03c608bb00568098c04ba08d1046381a64081a0237007e800340d8a00b3809c83882015b08af045d8071412de03cf0465802b405320139012a8233c0d460cf10a04808dc27b20e208056c22ec1196054504b7804341122081f0760804bc1c0e084f04b38257c119e0af30351833c4154a14090310808dc15de104109ec84cfc106d003f804d82334057e08a100a88232c0a8a0583044881f1c103e07fd0567813f4001602850384813fc0e16010b003a825bc021a14c900f180f3c11ea09c304ee8398c19ba09d704ed822ec118e042d012e800fc03820a59052681fb4106e0b9d00068073c1a7600ad009c806fc025e0b2900d982564016600a680e0c0974046a0075046580afc1142054504b780aac021a03cf00a88223c0f8a081d06818233c1cb20299009e80e94027201c1012a838d4156e0aa703f681a640c2e000d00e784ef411a2149f056c8388c014e0f8706258008428dd025584578499c038a028e80f1c042c013608cd00a88232c0016089103fe81f1c103e0707008e80afc11420acf02c18151404a9011d895a820aa0217009b0466805441196000b043c8295c1daa0ed7046782284077a02bf0960820aa0137015104658002c0b0a06a7004d815040a7205450457822840216087906d68295c1daa0b83058e8233c148a09670933826e40c32149f00f181c4c057e011c80f1c233c1176066103318528c155a067f031a82344187603af0131812dc09620373043180eac1595010b84658026c0a8a08a1029c822ec0a8208af02df8153c02a2000b0353808dc0b0a01e3015f8042a03c7007904ba822440ffa07c7040f820ac222e12b505808294c109e0b430078820dc10c60ab9009c83862021708cb0353819840cc60aad003c825d4115e091d04488207c1d8a013901bd8042c14ae078d00f181864151a029303c78298c1999029384578233c131203c5093382c6203c70969052282a94154608cf031a82624222601138933834ba021708cb0353819840cc60aad04488207c02160aa506868233c0c92098901e283bf410c5010b80858232c0d4e0663033082244103e061900f182a34109e0ae70789818b41a3e05ef0467823441db608368085c232c14760a4d00f1820dc109e010b078983b34119d009b80a88002c119606a7011b816141122081f004d80a4c0cc20663055684f8c14ae0879003c8044a052705850005822440ffa07c7040f81c4c057e08a10142c2b3c04ab04ff06e382dea02270971046581a9c15de149f04488207c0cc20663055682a3427c60d0d051c82964149a08370089804e406fe010b00e8817b415d20a89031780952021700ed008f8042a04ab08cf01e2826241122081f0686817b415120a8b01428095406e6096307628141c1141025581248499c04aa05148142c233c0a42051d02ea8095406e609b9028c822ba03a30837045d82e74039e0dd88089c232c1122081f03538198c0cc20aad09f182934106e0aef0546834340509000b844881ff40f8a07c7040f810e4087a04370217810cc087e05c902e58170c0fda08790873825d41f3e000b04658054415de0b630089823340136029706b482284159e04fd027f80744151e0139014d819840cc60293054582ab4039e0a8902f6822ea0537087904488207c095a049d072c8218c119e0e3f094540a5e119a009b0465821e40fda097503e281f1c1bf201dd0149812b4093a04a3042782614052e0aa505538233c115e03c509a240a5e1196087903f6825d40f8a07c7030a803b4149a0c81041b80a560272127e8149c233411960aef043c81fb412ea089103e281f1c103e0661033182ab4151a13e3068682934106e127f009c80a1603c6084f083183c4c11a210ab04674078e119a08790a3284d8c01da010b870182342013708cb044881ff40f8e081f041582c0414a604a9073c818520017043d043c810e40fda0975021f810bc112207fd03e38207c07a2000b004d80ae4057602b504158445c119a0b010427812a4130a0e6905a182d3c1bba0863041b8112c089e105b00634026e1142009b00b0803de21aa082a804dc22440f8e081f03fe82284159e000b021c81fb403c6043d043c80f4408660437087383e7c12ea05cb02e4810fc085e07c5027e803dc056e0df506b482334109e0285025180dec0cc20f1303198233c136a0989072c80dcc0136010b093383a44099a0f7109d281094123204010602403de087a087901e8810e40fda0975021f810bc112207fd03e38207c105611170427826141ce20e69009783774119a08630a55838541c0613888063c047c11a1000b821c81fb403c607fd021982244103e0437087383e7c087a0879021f810bc0f8a07c7009c803dc11420acf0005835a4057a02848005c22440f8e081f03fe810e4087e0433021b8439c1f3e07ed00f1804e401ee08a10567810f410f20975021781f14105605e90005823cc1d2214ad083a822ba001707c5021c81fb40f8e07fd021982244103e0437087383e7c085e043f021e821e403c60139007b82284159e082b02f480a141c721117000580a6407a2097502e581724111e081d04e683edc11ea0e63066e812a41fc208bb05ce8231c119a025d05ba8087c018e028f09448233a050b08a103f6825d40f8a07c70750800a4115e0279848c804661d220be2807bc1fb4112207fd03e281f1c103e02b9015d803da00170139021c81fb403c607fd021982244103e0437087383e7c087e07c503e380b14001602b9007bc0ad41bf2082b0466849fc160204a905a1820da001702c5009c810e40fda01e303fe810cc0015) (ReplayFast.packedGroup 3 0x2b6139a111704278261410c608cb04158294c1602011d00a084db425720a0b05068026c0d460d03082982a94046e0e7b09008153c293e00ed04ba801e4230201d104a582dd20137084f04c280dfc079e08cb0467849a405260df3055b80a0c050206990047c37b411a1004b8465808ec0aee05c509368340c062e08ce801fc05441196000b044881ff40f8e081f004d82334021603cf00f1800fc1056111705808294c169e0475042782d0c01e20a41051e8252c144a09850082820dc10c6109d04e68424c011e09d900a1805040096042302e28171c0c29004b84488207c0ffa07c704e68213c24ea057708d3810b4141a120305c68233c0d46))
def a19 : List (Nat × Nat) := [(5,0x3841a80a104c81a40c2054), (31,0x70835017009903801a40c2054), (37,0x5e01f00e807083641a80b6058026410007903801840a8035), (71,0x7f03e01a80c004001e40e805802a010406e020), (77,0x14107e03e01d00e106a03001680b003c81c00c205402080e006e014), (86,0x14107c03a01c20d406102d81440a004c825412408a04201e40e006102a0104070028), (89,0xa0824009e04d0180080022008), (99,0x1fc0d402a010407e02f), (123,0x1d20d403881a40a8028), (137,0x5f01f20f506a033016a08003e81b00c203c), (140,0x15501d00e106c033419208a0440120014004), (142,0x1a80c104c81840a8028), (224,0x70835018e0c005802a014c0a0047022010807903801a40c205702a013c0880410148064028006), (232,0xa0835019c0ae04801b80c205401f00c0040011), (316,0x2aa03a01c20d80668324114088024004401a00a), (322,0xe806c03401920c205c02881400990490228090018), (329,0xbe03f01a80cc03a01840a8041), (330,0xaa814104802280a002f0100044014008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c50374821e4109e0079073480e940272001300018223c103a000907c9806a412860985038781e24002208af048e8068c183e019f04a7826bc04960f8303b581bb41ef900118526822840a8a089103fe81f1c103e00108009c261400f208a102a285324112207fd03e38207c1ae20e29041b822bc149a00118989837040be608c70007c428c11a1000d8005822440ffa07c7040f8232c02a2003f000682334094e06a70254812b4093a04a3043c808dc105608630427825bc00f2098504a1800a4027a0139000782b5400260e290053822bc01060ab70526820da001f0151001f80034119a04a70256812740952082b043c825bc001608cb0353808dc00f204a304278261400520139009e8250c10c60585044881ff40f8e081f000782734002200ed002e80064014e004b004180ee401ae0836802ec232c11420545067d8320c15de06150a4f8293403a1004b84c2820ac12de08cb06b8820dc149a0ab7030a84c0c27c1001181bf806a40272094304c2801e412de08cd035382244103e09690519828ec148e0aa5054f82a8c154e08cf0149822bc260603c50933826842946031300eb80684183e019f01ba819a4135e0981063f823440236001109f083a8a002308f5044781f14103a0009000883e2c1f2a0f830450851a413460787067d81b8403a10029843c8232c1cb20135046782a9401d9000f80a88002c1196000d046681a9c046e003f025381614095204ad024e8128c109e000f055b822bc123a01d7043c801e41056096f009c806a4015a1023068181854002213d9046782904021611aa8007c20ac1286087904b78218c11960a3b051a8293401da083707538020c027a01a900538004427b2140908d58042c119d000d801f805441196000b044881ff40f8e081f0025808d40e26041d002e8003410561117008e8294c0932084f043c8218c130a03cf008f825d416d6037f000782734015a0d030467849a40526106b055b81a6411a1000f80068047410f21117042782614009603cf001f80174001608cb00a881074023e0b6b00cc804e4027e014301d2825d40d8a007504158126410c60a53020f8105c046a07fd044781f14103a08f500a08111c13ba0453041b84274026e0e3d0450807740552000f06cb800a41b2a11f507c68248c00420aa70a35805ca028308cb008e821e400ea014104ba80f3c10c6082b0529808d408ee0a41051f803b41642070b00b981c340a8a01bd067d84cec11760ff90468405ce0d8a08cb03fe8228403ba000f06f284d7c030a11f503848464a028306c5035b8275c026e08a100ee840e2026f070d09624047e10560a53044881ff40f8e081f03f684d9c21660b1b0087c273401fb09d50027c28fc08ed000d801f8012c083a015104658002c112207fd03e38207c057e08a1000681fb426ce003580f882732001b08cb001a81abc10f2096f0025801d40d4608cf070f8085403520139034c823440d62003f020f81074057e08a102a28054409fe070b027e81c242992005d011a8002c112207fd03e38207c0d8a000d07508042c115e09cd06e0823d419f609dd04eb8231c1176025f0196832c40416083700278293403810035802580afc007e041d00a88232c11420545020f813f40e12005d020d8002c112207fd03e38207c046e0aef05b1825c400e206c500068527c021e087901e7800d4109e0495007e804e41c5208af055b8132c27560a4d04e6833ec03a10035843c8003400e2097104c2837d4268a08af026582d7c274a003509de4043e11960a57024f8517c156e084f0467822bc011f03bd09a54012e007e015104658002c00960879052b81abc023a04a7024f8125c046e0ab7015f8213c115e08a102a28340c119e03bd076f80e2c0706010c8025c00fc1196000b044881ff40f8e081f01e78012c011e082b088b804741602049904278218c01fa098507a581a640aaa083704688046c1bba0db503f64023e0096003f00878232c0016089103fe81f1c103e02bf04b782284159e008f035781a8c0d3208cf0468826241cb20c81003c8047c03a5008f815f82284112207c7040f81ff4159e08cb02a2805440b0604ff04b78012c007e010f01e78002c046e007900478273413ba09d704ed82ccc109e09850760804dc14ae04c3024b8427401da07850067c28cc090d008f80a88002c046e089103e38207c0ffa08a105678232c0a8a0583027e8012c079e003f07488135413a608af062b803f4093e145f042784d2c119d004b801f805441196000b044881ff40f8e081f01aa804e4028201a901bf8012c057e096f045082b3c0b060545027e813fc019e008f03538128c06820237042781bac130a094308c081bbc085209db04e683a4413a208af014983a8428c213d88067c043c112207fd03e38207c092a0c5704278274c130a094304e684db4257200cf0676827d4141a08cf035182a94025f134702ea4023e1142089103e38207c0ffa0acf0465815140b0604ff04b785324079e008f011b80434119e145f0681833c4288a0a39020182ccc28c209db07b882734115e13d90750404361142089103e38207c0ffa0acf02c1813fc09fa010b04e6838ec13b608c705998087c109e126909364042e11420e91026a8026e115e126704dc8075c123a019e8047c2284112207c7040f81ff4159e08cb02a28160c09fe04fd04b7853240d5e05c10a2282ccc13b60f7104e6822bc13a20b97069884f6400f201d709e84012e06fe003f008780f3c02a208cb0005822440ffa07c7040f820ac222e011d05808294c0952049904318012c015a0d030abd8233c01360079093480ffc05260ab7074781a641fb6008e8056c06a40272015104658002c0ffa07c503e3815540a82053902a28153c046e08af045d8228412ea007906f2824741bf6017307cf833a426ee140904674012e079e03550465820ac14a6111704278012c0f8e0891040f81ff4160209cd0056810a413b20409023b8231c14820a3d010f849b4062e08cf03518340c020b05bf0900402b61122081f03fe81f1c0159) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d9054a844ba0007000d037480bbc05d602c5017480bb405ca070f0005822440ffa088f03e2820740f8e081f015b80ae4056202a70466822840b0a06a705678151409fa028503c881e2c094e049d0251821e410c6084f003c839a4074a0143009f804e40026000900018025400320837084e80744017a094d067e83e54118e00c9019c803ba0033) (ReplayFast.packedGroup 1 0x4c002c213a01d1029c80024119a02b500868228419fa08cf04638363c001d000983e381ff41122082b040f82c0414a600f10387816140f4204a903318108c169e))))
def a20 : List (Nat × Nat) := [(1,0xf107083501320690308150052011), (4,0xbf05e029814108003c41d00e106a02d81600ae04c824011008003881b80d206102a010406e0300140080030011), (6,0x3841a809903801a40c2054), (8,0xbf04001e20e8070835019a0af04c82000dc06102a0120082037), (26,0x1d00e106483081440a004c824812208a0440210090010), (39,0x3a01600a90530234110028), (71,0xfc06601f40f2061026811006a011), (77,0xa6035019807d0308150088011), (103,0x3b417c0b0057829811c02e), (126,0x7402c015208f046822010e028), (130,0x2000fd07603841a20bc03c81d40c2035), (134,0x2f014c07c03a01c20d406802d814009904001f40f206102a0120030011), (135,0x7403081600a9051024811e08d0450220108028), (143,0x1e20e807083501400990440150050010), (151,0x2000fd07603841b80d8068028013c09204501e40ea035)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a700a8400be027e018d00a081fec0f6e087109b282044167a0cd905a181ed41f3e083106b281604056a0663054a80164027a0843001c8198412da0b8500be805e41e3a105b0769827540a12010b02648156c10ea008102d6821dc257e0021052880fdc0062002e80a8c294c1e3d008182e9817540dc600810714400e6056a058100c6805bc02fa017b00bc805d4007212ef0039826d411050141843881edc0ff60811043f81a9c14a60dcf052081852027f058100c6821c4102202b9015f821fc0a8a06a70529802e615de0615033181984151a0aad0686400f610e207fb040881edc167a058100c6800f4057202bf043f815140d4e0a5309ae818540cc6044d0740400f610e207fb040881edc167a058100df8030c05f6018d00b7805f402f6017900ba84d941f3e07b5066c82d0c291e044b0227820c412ca0a5305f0821fc003602b5078e8221405ae00bb005c8255c05e606ab098b80e3425de00390299806cc10ed003984408160410e207fb040881edc10520b3d01008030c05f6136507cf81ed410f20039066c82d0c0cc6066106bd820c4152a032704b68359400b20137078e8523c0896064b02468221414a610d705f0821ec05ae001b005d8305412ae004301798200c1aee03ad098b85024086604250311800f418a601f702ce837da026f07fb09b283e7c0f6a08110a2a83b4c11ea09c30284852b402160949002fc00ec1809005985c28527414a2148f01f98010613aa1454801cc017c0ff6136507cf81edc0f6a04ab024d812a410b60803007d800e400b200410a56823cc12920d85048c8247c293a08750086c110421190073808680ad411020581015c820a400be017d00bd805d40ff6136507cf81edc0f6a013f024d812a410b60803007d801c400e60e5302e6804dc1105013f808680ad411020581043881fec102207b7015c820a4167a097901bd80e8c05f6018d00be805e402ea0cd905a184bbc0cc6066105cf820c411060a95030f818ac131a0a89009f8050402a20885098a80bcc21de0a5303cf8174c291e0799063d8216a02a307b503fd84d941f3e07b704188359411020581043882044167a0f1d082d83b4c11ea09c304ec81424295a010b02af825241b0a014382128200a028302e3016b80b6c21de088505bc821da027f088301bd80bec0782079b0179843bc1cee0b5d01bb80b7c10ee024903ce83f2410e9013d825084c0201f700fb07524043610e207fb040881edc05720829059e80ad411020979017d8063402f206ab035381a4c05e6006100ff401a605ae08308030c00741106037b002f80bec02fa017b00bc805d40ff6136507cf821bc10e207b7040781ed41022087f07dd826d412f202b9015280abc021a082904018292c16860b7702558126c1086085b04c683a9400e2007300348018410fa0581009b817340ba20b67035581974110a02f307bf80b54160a0877043c816a41aea013985ca821ea026f01a501008007c00d60595043c804d6064612768035c2d1410e9001f82cc8094c10f1001d80d28017c02fa017b00bc805d40ff6136507cf821c40f6e07b504088007410fe0fbb015c8043410520803052582d0c16ee04ab024d8210c10b60ea50038801cc10fa0e53074e81a7c0b020879043a81734123a09b7086e40076149a0aa5000e8185c0c3602b5034e82202003b0a4d00df805bc02fa017900ba81fec26ca0f9f03db81ed40bee05f30a4f821dc110a001f05f1852b4003a01b30131809b404e2087d043d8340c0d46057504bc81b94057202e902e9820a40b3607970a1f850a2003f05f30442817dc10ee149f052680844037e03a30148805bc02fa017b00bc805d40ff6136507cf821bc0f6e080f03da823b412320be1009b8340c19860135043e83294110204e5013180aa40566087b00d980a1c051a01bb01968007c00d60b9301cc80e84041e097d04d6826fc1f35013783da81edc0ff6136507cf823b417c208f3052680ae4056a010d04148220410060e9f05ba8210c12960d84809ac17cc110a05f7043b8527c149a021100df80a4402de017b00bc821c40f6e07fb04088340c1986087d06528220404c602bf00d980a1c105203eb003882d0c088e0803024c85174164211e9008fc102c20a9011b83da81fec26ca0f9f03db82f8c10e2081104e68111c08b2147104144043610e207b703fd82044057202b50414832241101010b83fd84d941f3e07b703da8247412320875007bc132c17c500ef8446803b609c20892806bc00741ee600c980ac802de02ce05048056c4e9413ea004a8053c180c09d205d7031f8025608ae0c728041c28cc14760c66803cc267c0bfa0adf033e8332200eb09f904fd8223c11220bcb05e182f64103a081f05f682ee4177a005d05e782f3416d20d7c802ec24bc12520d6e8025c223c11220bcb05e182f640ffa07c5040e81f1c103e0be309d2800fc1f3e09f90497824a41ade0bb6801fc22440ffa088f03e2820740f8e081f05f184e941f3e09fb04fc827d4176e0bcf05f682f3417720b6906be82ef200530585025183c4a00330cf7043c4004e0a8e0da48008c0544057a00f68006c3b7c119d000b878c802dc1f710009844881ff40f8e081f087384ddc15ad000380068002c112207fd03e38207c058a000303f682b5426ce011f04e680ae403e208a08001c003405de02eb016281c3c0016089103fe81f1c103e000304158445c023a0b0105298213c10f200f104c2801e410c60efd01aa806a400120613035381a8c119a08cf015a804320013000d01778000c023a0879003c81f1c0ffa0891041580b14103e0b010529803c410c602eb088b8213c130a0efd00d4804e406aa03a5037480ba405da02e503878002c111e07c5040e80024168604a9046680ad41142001102c181514265e08af008681e441d1a091d07dc8233c11fe0f8100cf823cc2512000f85ba827320013000d01778000c023a0879003c81f1c0ffa0891041580b14103e0b010529803c410c602eb088b8213c130a0efd00d480d54074a06e9017281c3c0011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbb305f782fec17ea0bb105d582eb4175e0bf705fe8037c17e10167816b8006e024212bc8000c294c10fe045b0528820c412d6058103da81fec26ca0f9f03db8359410e20811059e8112c0c96064302468435c17c2087b000d800f409fa04ff07488274c02160169043a80764028600010021c010c1cc1003d841881ed40f6e07fb09b283e7c17c2001b086b8221410fe02d704b68077c007a0e5f06d7850a412c60955098b80576168200ba801ec1ed40f6e07fb09b283e7c17c2015d06fc821fc03be0831000d8435c12da0871040882cf405f600c3060a802ec0086095704018405c05ea003d0421404fe0f6a07b703fd84d941f3e0be100ae837e4003610d704e98042c1b5e0c1500218050a0063) (ReplayFast.packedGroup 0 0x1bf017b00b780ad41f76069705fc82c441802145505ff8276413aa))))
def a21 : List (Nat × Nat) := [(0,0x1f20f707403841a00c906002dc1620ae054829c080011), (1,0x3c41c20d404c81a40c2054), (4,0xafe0d404e026412e054), (5,0xb804401e00af04802000e204d01800bc040011), (6,0xbe03f01a8079030815009a035), (7,0x3a01840af05482901440920450220108028), (8,0x7483500d2054), (9,0x70832415e0a00488230110087), (12,0x3fc1fa0d405782800a8040), (13,0x5702400fe06e02800dc05e0260088038018008), (14,0x8883f41d00d0064830015e0880348124080011), (15,0x1c20dd06001f40ba040), (20,0x3f41f20e807082d4132078), (23,0x10007f83e41c20d506803241800b805481a4092040), (24,0x3e41e40f107703a01cc0e106803081520a2), (28,0x4442000f907083401920c005c01c40d204902000d4050011), (30,0x1fc0f907803841920c005c02dc15c0a904b024010c057024810004c011), (31,0xd404201680a8004), (32,0x1cc0b6057029c11e026), (33,0x90043015c0a004601800980320110070030010007), (37,0xd404f02100a8004), (44,0x15f81d00e606803081700ae054829c12408a04400a004c010), (46,0x1980b4e0ba05102780b6022), (47,0x11104201540880350120030010005), (48,0x8883c01d00d0064830015e0880348124080011), (52,0x1800ae03f81c40de040), (53,0x14c06603000d805c0248110080011), (57,0x11107083541a00c906001c40d8069024810006a011), (58,0x5a706a027813a054), (60,0xff07603ac1be0ca057829811c02e), (64,0x11008003841bc0dc06c034019204d02480c0022008), (65,0x1fe0ed057829811c02e), (74,0x3d81dc0e8073831815e087), (83,0x1fe0f9073832415e087), (86,0x6a02100a8004), (91,0xd80680324188088027812008e007), (92,0x8003e41e20e806c03401840b805802880f0070), (100,0x6c03401920c4044013c08e007), (107,0x55409483601a00c9062025c114088043013c06e0260088028010007), (111,0x8bc0ff07803601a00c906303001780b805b02b814e0a40460220102071034814009204001f80f006e0260120038018008), (118,0xcf064831c0ac043), (119,0xc9063815809c043), (123,0x155019a0c90628228014004), (125,0x1550230098045016006e0350100064014008), (133,0x1920c5060010002200d), (134,0x38419a0a90488220042010), (141,0x94030015e0a704201a0080011), (143,0xab035818009904b821c0fe07602c013c092040), (154,0x15406a01f40b805802a811006a019), (155,0x2220e807303601a00c906002d815c0a7044015408804001a8098022008), (156,0x4601ac0c004c012408003801b8064028008), (158,0x8003e41c20d506482d4152078), (159,0xd806483141800b804b024011008602b814009204001800bc04c011), (160,0x3e41d00e106803241800b805481c0080028), (161,0x6c030017009604a0220080018), (168,0x2000f207883b81d00e606803081520a2), (174,0x7802b810007103701b00a003001780a804c00e), (179,0x5702400fe07102800dc05e0260088038018008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x842801dc21fc05ae04f3027a8077c021607fb09b283e7c0f6e07b5086b82f84099e04cb06d7821e410ea02fb00d283ff4136e0f1906f780944076e0f39043e400b614a6087f0525820c405ae07b503fd84d941f3e07b706fc8077c1aca045b0528828d414720a37051d8259410e20811059e821dc257e0021017d8030c037e00df095e802ec0896095705f080bcc02b2038d00d94008e09da04f3027a81ed40ff6136507cf81edc1bf20a53043f8077c02160a4b04188359408b60a51051a828e4146e0a3b04b2821c410220b3d001d821ec004601bf0016821dc05b60021006f8112c0ca20be102b8805640b6e01b28016c259414a2045b0525820c414a6087f00ef800ec00460291017d821ec09da04f3027a816d41fba0e47032883eec02de0d4b017a84c342b4609b704418054c10f90023827a813b410f60c65027981ed40ff6136507cf81edc1bf2010b0438800b424fe12bf0011801c410ee087d02da83f7424520527033d829dc0b9e0f33038c82e9a007704ed0279813d40f6a07fb09b283e7c0f6e0df90529821fc03be010b0525820c41aca045b022e82944146e0a3b04b2821c410220b3d009f8275408a2003b018780a4424fe12bf0038821dc10fa05ad02918149c05be05fb003e83eec05ea130d04db8220c02a70dfd043a401f610fa05ad0279813d410fe0b7900be814441e320874801dc21c40ff6081103db82cf41496083103da84d941f3e0d65027a8259414a2045b0529821fc03be013f04e18407c11ea14ad022882754089604ed00a9813cc1bf2010b022f81174146a0a39051b828ec02de00df0010821dc02e6007d02fd814ac0a4e017d001d83b94056a0d4b017d849fc00e2071b05b0821f20077087f04388204415160ae9057382a2411060843030f826d4129208790179800ec2339017d8279813d410e20811034b834840d2e087103ca80eec079208830742821f41bfa058f0a2c405ce10fe01df03fd84d941f3e087103db81ed411020fbb0111805cc0a46052702fd805ec077615a301e68220c10fa05cf02e9837f40b2e058f02ce821d428b2087904db81c5c1c39017b844080cd410fe0d4b01ae8434c1aaa01798401805d6222e084280b9c16b40b760173043e405be09e604f50529821fc03be0811052581ed40ff6136507cf81edc10620d6507698116c14a20965043882cf405b602df043b801f402de09d50291816b40b7605b5043e821ec043a017380388568c050d016f827a8216c10621051009f82a5402d30fdd043d401f610ee04f3027a8294c10fe01df03da81fec26ca0f9f03db8292c10620d65022d8294412ca0871040882cf400fa013f0723821ea00fb08770529821fc03be045b051b828ec13aa04510291814940b5a05bb02da821f410f6021d003880a1c1a72028b034b8220c1dd60e848038c21c40f6e07fb0408801c400fa0d7704014037e1062087f042d8077c02ce088500168030c05f60811076984af41722095704a88254c17e602f5017982ed401bd) (ReplayFast.packedGroup 3 0x4f3027a81ed40ff6136507cf81edc1bf20a53043f8077c02160a4b04188359408b6045f022e82944146a0a39051b828ec12ca0871040882cf400460885016b800b40076087b009f8270c089609d502288407c01be0121003e80cec0042127f0038821f41f6205af083b84c5c076203b70440819840cd6061d099b400ee021604f502798008c110a002d0529821fc14960831016b813b40f6a07fb09b283e7c0f6e0df900ef8359408b6045f022e82944146a0a39051b828ec12ca0871040882cf4007609c302258275408a2101f006f8008400fa127f0038821f40b520faf0914401f6110a08310090821fc05ae01df017d8030c23ca00bd098b80ec4076603b704ab822040cc2087d017a8189c0072))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8830128821f40046068f02e9816b40b5605b1043b821ec02aa02db065b4008e10fe09b7017d8077c10620885003e80b5c10b60f19017a812340762066b07dd4008609da) (ReplayFast.packedGroup 0 0x8e1b5e0879043a806fc034a0f4107fe826dc1bde))))
def a22 : List (Nat × Nat) := [(16,0x1920c506002c41520a704b0124080011), (17,0x3c01d00d806a03401980c906283001700ae053825c120085038814009204001800bc0500260088038018007), (56,0xd806002e014e0960308100042011), (62,0x11107f03c01d00d806803241800b8057012408003701800a004c011), (180,0xff07b036019e0c906002580ac040), (186,0xc004c8100068028), (188,0xc002000d0050018), (189,0x7c03c018008003701a00b0057028010006e028)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2785 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2785 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2785 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2785 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2785 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 58, outRef (320+i.val) < 2785 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 378) : outRef (i) < 2785 ∧ newAt (outRef (i)) = (i) := by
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
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 378 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 378 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 378 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 378 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 378 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 378 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 378 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 378 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 378 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 378 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 378 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 378 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 378 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 378 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 378 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 378 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 378 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 378 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 378 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 378 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 378 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 378 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 378 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 378 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 378 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 378 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 378 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 378 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 378 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 378 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 378 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 378 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 378 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 378 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 378 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 378 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 378 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 378 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 378 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 378 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 378 → wantedMask (newAt (2560+i.val)) = get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 378 → wantedMask (newAt (2624+i.val)) = get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 378 → wantedMask (newAt (2688+i.val)) = get4 s23 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 33, newAt (2752+i.val) < 378 → wantedMask (newAt (2752+i.val)) = get4 s23 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2785) : newAt (i) < 378 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_22 : i < 1408
  · by_cases hp0_11 : i < 704
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_8 : i < 512
        · by_cases hp5_6 : i < 384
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
        · by_cases hp8_9 : i < 576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases hp9_10 : i < 640
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases hp11_16 : i < 1024
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases hp13_14 : i < 896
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
      · by_cases hp16_19 : i < 1216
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
        · by_cases hp19_20 : i < 1280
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
  · by_cases hp22_33 : i < 2112
    · by_cases hp22_27 : i < 1728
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
      · by_cases hp27_30 : i < 1920
        · by_cases hp27_28 : i < 1792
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
    · by_cases hp33_38 : i < 2432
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
      · by_cases hp38_41 : i < 2624
        · by_cases hp38_39 : i < 2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases hp39_40 : i < 2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases hp41_42 : i < 2688
          · have h := newPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases hp42_43 : i < 2752
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8696
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8696 < 378 := by omega
    have rr := routeEq (i-8696) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8696+(i-8696) by omega]
    change Replay.Sat f (wantedMask (i-8696))
    rw [ne]
    exact good _
