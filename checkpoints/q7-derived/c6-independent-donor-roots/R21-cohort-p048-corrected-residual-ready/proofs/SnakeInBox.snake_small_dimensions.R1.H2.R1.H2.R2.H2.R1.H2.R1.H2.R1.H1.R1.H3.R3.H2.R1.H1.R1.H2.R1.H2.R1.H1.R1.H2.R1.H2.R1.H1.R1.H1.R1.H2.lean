import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4f609c44e627613f27a52be9580b185812c815e4ad25642b49554aa055d2a652c3a7939ca127342861cdaf34749125185849625a12798ccd2869634a852c294149348852012208904418f810a5260d986f83a03721b8904826012e1fe0fe47f03f209584a82502cb else 0x71e82cdc700b271b5f3af877b4bcfa0a905a8386b333bd5a47ec64e2b09590acc3f5b25d582ac764633c4f187603af9e20ebc77f3bf27693b275c3bea762f857b33359a9cd4c69fbe05ecaf383a149a0e907883b21d3905082040a4b2902481a40c4b09022f6379b) else (if page < 3 then 0x32c1974cace4f32a9799e025c277f1751f5eeec2eebfe1deafa8bf2df1af6eff71f20f6c83441e20cdfc2fc97d0be2dedaf423531b38d7afc77cfbe25ed6f402a11510a945622ad71938c6f32e730bbb9dc2e617273785c1cdce6b0b7b99dc820bb72502d816a0b4 else 0x7912819e3aa0778fe02700b801bfe5fd2fcf7d2be45eeaf4b1a8456c09115c8c145ba2c51da8e5474238d1d68e4473dfbcfcb12e3fc4024fe6000867c33a0010fe8021f6cfacfba8463ec9f707ad3d5bc4cf3af103d23c18f4ef0dbdc9a10cfa6b2bf95ee1c56627)) else (if page < 6 then (if page < 5 then 0xbfb5f2af797a7977335e1bace066e33e19f8cfa8eeb3ee51d29e655b2ed954cb365b32e9952cb265bc35d96b7ed5ecaf6a37b812c015ff6feb7e8be9df26f777a65972cc1678b355a647623a32038f7c73d5e101556ec8095df01457547095daa0a791a8263aea25 else 0xa44d2229b5486215109e88543f21453ca9df43da1e50ee33cdf66fcc655bf8e088cc4681bfd19a8d0c697031815c025fe2fd77d6be65efaf52d5a6ac3559aa6d6c89944db033817c0a5fdefd57d5be5dea1a76d3669a4471a86d19940b4723d8d1b940605b027807) else (if page < 7 then 0xa3ba67d36a9a04d12902bb348caec25c92e29754b851512e95eba29a5cebd3452af4231118e8f1a87a3caab156fa85d42aa9d580a86d432aa27123959c7ce326bc35bd12ea87448a23d4fa88c6639fd99867f3463250928c9924a430a184cc1348a306d21cc1f4f1 else (if page < 8 then 0x72fd03ed66e5972f397681b6ae72e5032d576aa6e03755b8cdc270b3852b3ee15acf5a45abd586b31b60eb10d7eb18d60db01664ac2d8b2d0562eb3159d19d0cea674b406ac2d04b01d572c04d06b30557ec0365f63c31c98eb5f6a75aa2d5194fda7dd7c69f55ed else 0xb8d5c66059049a90546aa3351db7a545ea3f51ea8c546ede76f2b8553b1fb4fdb7f33f8a033503a80540aa036e9a7f5b09efef8c7c0be16dcd6e5b7251f1d94ecb76a3b39e5af3979c3cd5e68f337993a19d0ae89a2f5b15d0945c743d16ed776ba72dd045cb5410)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xbb1d81ec1d6dfbb646b63531aa8d5c6be3651ac8d9c4eeb1d13cb835c22e1373a886443eaef579b7c55eeaed6fbb96dbdedf572cb7b437a1c10f2ab35b6ead3563b6c5ca6daf56bb6d5cdae4f6d6b9bc3161690bb85bdcaa0f306c83854d2a71536a9ac1820bf71b else 0xba459a2cd566cb33d9a6e7966dba05dca54f66bb9f5e3250d2879445cc2e5f298b99ddaa52d731bc559164a724b92849364e927193bc9d64df27393d49da4f17168fcc82a41b639b1b5c3ac7163eb87d8eae1776fb1e5c36efb6098f1d822c1f6e1b035832c176dd) else (if page < 12 then 0xaa6d4f2a4e4d31f851ff04769e9dfda86eb76a2b525d7af0d6a0b51da96ebf787b535d82f117949d4ce8a7433a09cf5a4ed2d697bac5a62f0968a9b24d866c12fcb445a26ea366f973cb8a5bf2dd977cbc25e9675979cbd6cf12f8978cbda5f52f297bcbeecfd2f9 else (if page < 13 then 0x2fd17e0bee5f62f9172cb925c82df16dcb6c5b52da16ccb505a42d01678b2c5942c99590abc54e2a59524a8653e27013789b04d720b5e62f2f7969745e4a51b25c8fe5dceeb57568894392e69725b8c5c41fdd6f1b71bb9ad72dd96afd9c2cbd656b265896bcc8ca else 0x78dbc69e32f187843bc1dcee837403955ca6e52704b80dbfadfb6fd37e1beedf46f8b7bdbc4de06eeb771ae2cb46533291464a30517a88143ea1d50b284d420a0f506a8154009fe4fea7f13f69f84faa7c13dc9ed4f1272937c96d4b6232cece6ae32817fcbfa5fb))) else (if page < 16 then (if page < 15 then 0x203192e206d1f3fd1f707083780350dd46e60670b2054429a13309784b423c11b08c029411c08b03481a00ba17b060805f075839615b09582ec0c5fe2fb17c2bd15e22ec188ab9b5c7ada14c2982620a438db0c3761b0c9633f1998cbc65a327135806bf01e9ef1c else 0x9ff4fba7db3ec9f4cf0e7a0b615afc9f64f6fc57e247c23771e7740c70dca92828e2bd39e987d369e9f49a22d10528ad68af8b452bd2724a6a9c755b156956a9b98fa351169a3836a10e0525837b4952d2c700b44494295c6fca52492a9614a0a4c52524b92440a3) else (if page < 17 then 0xba65baeae968bab95a06cff651b0e5a0ec3b516b24d456bff512aff5452c4f5fda68d3a6d1d4e6af2538abc14e5b12538ec415ddb0dd87abb9407ac4d3e29ef544ac0d5fe9eb542a70d5c2a5f4a9b42d61eadd3f6a6ed36e7e5458a25510e88343ea1b50d2867432 else (if page < 18 then 0xadb52ad5224af5da325a9594849e5c82055873e44e52bac20b3a326229d922d526440aec508fa2b2adc92e4778db29dc8af17789b7fdda2dfd782bb35bf6ef977bb10d88ede16efbbf57ead976cabb85b26ed75e3b5c5d9eec95c6bb8ddbaed3765bb0dbb6dd5720 else 0x9211250e6ed383a0be244f23406e52698b5f4194cba6509514859accd5e95add49b6d3a935543aa4d21e1b7225ea0bb7165931ca7ea37425aa2aa88387a6608d2b77d3c2e90601542dbb54cfcf837c3a2604101e5445d20911a4b145912ca4b74811b5d7358493c7))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x7700880480230159f7d21400c0643435890c47712c3eb071836c1a60bb05b04f59188a09a2137086be4971c4cba0fb2c0784a597ef8801308a8a5859b3427099c76d36ca74c1e624c3ab1b7adb854942f1320ed859c1e4094b25869815c49ead3292a1dd536c2a3 else 0x43dad1912c88e85221d616506e222d085d4089d6e2262c93b5d6990504ab995cb651d7088d6b00ae4d2e0e315e54a8beee7a35ca9163eda7aaa8dae24d7e940c92a05b52c0bd3409ae4425da73275e4372598c90419f8d1c68a33107203b01d40e907383981ca0ed) else (if page < 22 then 0x18a327eb641314a4198273e8d67ef2ca9b9ef9f8141d2e36e87d9ae87b516ae6a1df3745342b9d63b5b88984e8ba09d74d8f523d1484925b7c6ff9ea4954883420920a34c6ae0a65f4ae106ad4bfa5b91b10668a3260d84aba5422449225249cea976921347a68c0 else (if page < 23 then 0x7b8076c94efcd83d3df21729af6a3ac316242e96da3730a56db02953f45a254c26d8a4f1b5b3d7255851a0e24998df927090c1236e5920a6d411751322903acc460d79d5918acb8110a2418624c00d44b34b8c9b191334b4e4c190a30843234827092554444a82c4 else 0x76b019017b36822053915b6ed19b616601033669aa3d766caf889674b3e6b484aaca0ce088427b13e4b8e16682924b01f87523aa3443aa915883f4181c7a6d614e04c024a86273c12ca63c55f3de4d5d74109d5c354d16ca682a9c1b096f1d749404d6887d4f9438))) else (if page < 26 then (if page < 25 then 0x962c495b6c32d66e94346f2879412950456723f47bac4658228a543a711b8694d42911e87ccf6715ca108656a1578651c9092b1e22412316424bf5934d9d50af860de008039623c1338bdd67f3f00d54f9c45afd904b8259f1aada77401468c024e5949d02490083 else 0x17051400ea3f44d4182df84425108ca75e605d71ca2c5d66ca89534bd72120fe15883bd1ac31311210890a3936f2b31074ffe22c821a615f4b4bb7e7d4846182ff1823db45d80a818b2b926ad429422cc91b76c9592020f9b82dd222324ca98a21b58495cce70751) else (if page < 27 then 0x118d30045e182177d2c29a83829683fa5f7809f44f3ef66283627bc127c1424b083ad92c95293d25b32848ec4b525e90606c03669a24b5995b35019e04845e2fdd7e700080ed5d1181ac4dc5c2360788f2079293a6412afa67b5b5a3426a5f010279c9cd88b9e1f2 else (if page < 28 then 0x45dcf8d7854951900111c033322568276af93cd8ce114e6a55927b02b0c43406c98f855663a8b41ee8f7928b20916f01e5860c2c5e798a1b394ca081bfd60442101c357c95a2b49084c7ca47323445f2abd588070439bf4e9924ae83922e91732693c18b905d1325 else 0xb2e9beec82b6e609a55d7729cd0c0ac6e43e9240ed06ece50454083ae30c6efc128dc4151d4f0a6cf88a642c13d88b2fca61c18d98809bdac1291a3f24e28fa57d53056f1504d2714aa420f987e22723650f54bb8aa82156b68939990cd166a24433bbb009152120)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x949c84899ecbc43e2ab8e1a858405134936477626d8da5bbc766444225ec0b08003b93281a6013065a46aba92567a05339cc894b717b8b07da3e81f598acd1262d22892b2135338915dbd66455b761904428f0033a3685ad2ad31e07fb330c9cc115f52f00476011 else 0x664815c9124fe75c9d35332e29443be905ec1a1053c89e86029499abe100841a0084050449a1ba21eaa4d33613927c3de862e0a03a606b041ef696cc285ccf83b69a3187d46c56a0f1cdd9ae72de9654fc4898d8a8474085fe732ca69cf3d69f617477000699729f) else (if page < 32 then 0x3bc1de43c42f97c7b0d57945912b59640098d4c69307f43521f513a91553023ce3e321b6a26818054bfa00c0b785d912405502e25e92f24134bceb050e6872ebd84becae577e87442ea2a183c88499fabe0ffb342a1625e56d44b85f3adb181e9a360b4dc02d4cd3 else (if page < 33 then 0x62073d7e67a60ca0a2d86697f40e06745e886175da1b119089342f8b1d8542f293209758462c9271a60c338b7e5ff024d7fac346e9b7212869805b22b9957009421fadd412a0c65b2866c33026a433b070316bee136222489697a1691b0e25a74602a20017ae0ab else 0xd03e2b31d58e8c6de623323843c87e3db1ef90eca7618b3fd894c94664f0df98ac9ee29b1478b1c3fe94b3098bbd0a66bb467933cee68af25c81f194589903446a450a06d7e2b185df0cf862ab7b69cb06d7822f311807d810c19361109ad84c0f41c88384030186))) else (if page < 36 then (if page < 35 then 0xcf4e3972ad85accc646731395ccdee5db2db970ce065b3471853c77e5df2e5a03d2c63fb1a38c1c5963c73af9f5caa6907161a08c51614b3859e5d00621b29b945ca265a72c98cbc66650330d94bc23613b1eb84fcfd61033a59d5ce9e1bb45f9adc46639b189861 else 0xd9fea07699bd9daceb43559b02dc4ecab5fdb4bd9deb73681baad356a43729af6def6e874cdb5bdcd6def6e3b68dc56adb6cfb20d466da75e9b8ddcf6bbb5d3b36de869e3689a89dd4ee4f6bfb8ed396afb79babddc26ebb5f59aac7fe793455971c8564132319b9) else (if page < 37 then 0xe02712f8a1c09e5c741381fc40e7df25f92bc66e4072a7533ac4d38ed7773fab3dbce9bb741bc7d8f6d6b50faa9da46eb7659b2ed95ee5f69fa68d32697f609bd1db1ec03591b12da3ecd366fb65da8ee576ffb3dda4ea1754ba61d3b6b8f603bbfdcb6f6367dbac else (if page < 38 then 0xee8754fad9d93ec3f72fb99dcdecdf4efa99d57eb076c3c55d9cee2f56fb25dc1ed2f73ba9bddee57f023885c45df870db839c70e70f2737e7cd7e02f04793bc59e2b721382bc0ae29f34fa1bc7de6ff4738b5c16e2befbb99bc37e47f4338b1ceadfc70d3889c9a else 0x1e32eccf5ffb71dd8ebf751fa8ddbfeaef703c27d80ee9f60bb91d88f097727bcdd37eecf637abdddfeb5f543ba3da4ef17653bc9d97))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x1b41b20a513b24f0a401405c05e0d51990e808c82c04e0581a503c55b1d909f01d08d04d0ab07204702007513a07401800104a0fd0e509e1310360371c31b823000f38037b10f1a402723d0be00e0bc10c14f0a80d10151da0a02156042b3013 else 0x13209d09a0800dd05d08600600c00706604401c07f00400502901b0db0e91aa0690004510832440121501e31b00760ce0c806f03f1e60880af0961cb1c605202104003d1822972a114716f1461451c42022001c21a60220b021f15212b35e054) else (if page < 3 then 0x680a105010410608b0c619d07c07907e25f2630b40f007701a05309522202f0090d605b0190a20840080710730461b51a137e18f3ab2b20c30c212f10212e0810e21a84110700fa05106e09c00b0ae0b61fd13302d01e04b58601719b1591ad else (if page < 4 then 0xa70260ac0240890320850480160600300a62090cc0de03512110e0aa0b31a004904500303302b00d01113600a0572242390bb3ad23e1e100205514d1c80ad0c406c16a1981801301100c113445903801003b12c03a06710333d17818b1e4056 else 0x15e09315f0d707a07b0621ae0e104221835f3281610941840b10b90b808a0bf04c24004316418d09253f0250910bd05914e0a913506d19012d1c723117a15d1b716221d12811503e45e02c09703108707d06a0341dd16923c08e05a03909915b)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2ec40a62e64b1e04cb0c065e10873bea18f555d010f0e73500df4007bfa46fca0118aa24a02185473372bd4e2041bdc0c3900195c8ca0a031ca774638954a43b1e0e071743683e69 else 0x392d614b79d4ed6d405818446215109946912f23a38d4a0424d4bf631d68140a04e680f6a00dcf4385440e403070b01b240571591ebda00c4512a42879d4f812a85d274944da8054) else (if page < 3 then 0x95836420b6f5025d2da022a80b2765025e452d22dacfd13bb63c087fbd07a3aa02997c041586cfc8da01f60340869655b319f4964540a041052335d4b1f65b859e5f2a533d012a7c else 0xa05003b40a02428140a05028140a050280b1a05028140a0500d834a05003940a02526f40a03c4f74036d0281409e2a46d40a05000f40a018280f2a0502805fa02e680d54d2659d40)) else (if page < 6 then (if page < 5 then 0xa050281401e08a8140a038e3acd441fc34d04c25a34c8215028112a05028140a0501df40a05028140a05028140a05022340a050280cf08bba800aa05028140a02ee80bc62a5e8140 else 0xa05028140a045e80c3a05028140a05028140275028140a034e0d40a05028127a045265409ecfe2d40805010340a05028140a010e806404c7db140a05028140279349940a05028140) else (if page < 7 then 0xa05028140a050280168ad01403fa00fa8062a04e10140a01ae8093a011c5e10a05013eeba05017140415006ad2a05028140a0502811b4ed024d40615028140a05028130a014a80d1 else (if page < 8 then 0xa05011340a05028140a05028140a05028140a05028140a05028140a017280c131d01b740a05020f40a00145940a05028140a05028140a050281402c50280d78c95e804b0b9228140 else 0xa03701d05a0501bf40a05028140a05023015a05028140a05028140a050280e0a02b28140225022740a05028135a05000740a05028140a05028140a0501e740a05028140a012a8049)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a0502814059d0281405a5028140a05028140a05028140a050281401dd028140a05028140a05028066a05028129 else 0xa05028140a05028140a0502814000a6e8140a05028140a05028140a05028140a0500a140a05028140a0502814028d028140a05028140a05028140a05028140a05028140a05028140) else (if page < 12 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 13 then 0xa05018940a05028140a05028140a05028140a05028140a05028133a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa027a8140095028140a05028140a05028140a05028140a05028140a05028140a050281409a1068140a05028140a05028140a05028140a05028140a05028140a05028140a05028140))) else (if page < 16 then (if page < 15 then 0xa05028140a05028140a05028140a05028140a0501bb404e5028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028013 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 17 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05012540a05028140a05028140a05028140a05028140 else (if page < 18 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a043e8140a05019940a05028140a0500d140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0x925028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 22 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a0502814016d028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 23 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a02128140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140))) else (if page < 26 then (if page < 25 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028002a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 27 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 28 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 32 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 33 then 0xa05028140a05028140a05028140a05028140a05028032a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140))) else (if page < 36 then (if page < 35 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140) else (if page < 37 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else (if page < 38 then 0xa05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140 else 0x28140a05028140a05028140a05028140a05028140a05028140a05028140a05028140a05028140))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x5c82a40720299401a007003001480980480089402a007003001480980480089402a00d003001480980480089402a00d003801800a4048008a903480e4053520a7014809f901b80a404f4e037013801e9c05e027003d380dc05e027dc05e027003d380dc052027ce037014809f7014809c00f4e02f014809f380bc052027bc052027003ee02f014809e840c2021008d08184042019c202100c80470808403a011c202100e80670808403e011c202100f806632111c205901080663009802c008003201600a00223009802c00e004001900b00523009802c00e003201600a00223009802c00e004001900b00223009802c00e004001900a0023900c805c02bc80dc0320179701b806402f5c06e01900bcb806402e007ae01900b801f700c805c00f5c03e01900bfc032017003ca815402a0059500c805400b54032015002d500e806402bd00c805400b840a2021008c400a0030010004401c00c004440120050018004401c00c004440120050018008002200c00448804401e00d8402200f006ef02780bc01f3c05e00f003de01f007801e3c09e011007c780bc02200f9e02f008803ef00f804401f1e011007801e7804401e007bc02200f003c480a4032009,0xdf30dc40d600cfc0c980c340c050bd60ba90b7a0b4b0b1c0aef0ac00a920a650a360a0809db09ae097f0950092208f408c60898086a0854082607c2075e06fa06960632060505d805a9057b054c051e04f104c3049704680439040b03dd03b10383031f02bb0257022801fb01cd019f01720143011400e600b9008a005c002f0000) else (0x18a0550248116a812408a005c5026812408b34092045002d5026812408b41097d042534108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203c01c00c00418208102080ff0408203f01cdf81fc07e02ffe03f017807efc0fe03f01bff01f80dc05ffc07e03b017ff02080fc05f0407e02f00fff02080fc06f0407e037017c101f80ec05f0407e03b01be082e4082039b903c80e4033720390148067c80e4052019b902080e40330407202900cdc80e406e019f203901b8066e4072037014f901c80dc053c80dc0520198203901b8066080e406e0299b84a66e1199b02d80ec03e01c00dc04c016b701f80dc02fdc07e03700bfe037013805e5e1299784665e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00eaf03780bc01fbc07e02f007ef017809c01fbc07e02f013fe02f013803f780bc05600ffc05e02b007ef01780ac04f780ac04e00f94846652111,0xc9d0c6e0c400c110be30bb50b9f0b890b730b5d0af90a950a310a0209d309a409760947091908eb08bd088f08610833080507d707a80779074a071c06ed06bf069006620633060505d805aa057c0566055004ec04bd048f0462044c0436042003bc035802f40290022c01c80199016b013d010f00e200b400870059002c00160000)) else (if page < 3 then (0xd502a811402bd40ba05500add02a811402bd40ba055022d5029811402bc40c2051008e881840a2049c20510248047881840a2049c20510268047881840a204dc205102681270814409e011e2061028813f0814409e049c205102781369e141a784a69e119c205f028813e9c0ce03701780a004f025003a9c0ce03701780a004f023003af813c08e00fbe04f025803e7812c08e00fa685269a141a684be9a129a684669a111a603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800ca485069212fa484a692119a484469006802c01400920460220022900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a004902200234812408e045b204902381168e10fc9063812408f8e057023801f1c0ae04f023d7027811c00f8e049023801f1c0ae049023d7024811c00f9c0ae049023e3813c0920479e049023801eb813c092047c9062812408b8a0550228017140aa04d022d5026811400b8a04902280172812408a005,0xc400c110be30bb50b870b590b2b0afc0ace0aa00a720a440a1609e809ba098c095e09480932091c08ee088a082607f807ca079c07860770075a0744072e071806b4065005ec05d605c005aa0594057e051a04b6045203ee038a035c032e031802e902ba028b025d022e01ff01d101a301740146011800e900ba008b005d002e0000) else (0x1e40e2069024e90328124053c40d2065024e90338124053c40d2067024d842af610aad8429f610a6d84293610a0d8425f61094d8423361088c041c2081030d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b00500105801c008003081700b00500107082040c20218103081640430206102e8087081740b202181030817c043840be059010e102f81740435f0a3d781bc07e02f81680ac04e00f6f81fc0c205ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057fe06102f815f0817c0ae04ffe06102f816f0817c0b604ffa06102e80770817409a01dfa06102e8137e81840ba055c205d02a8137081740b604dd90308164033e40c205900cec81840b2049c20590248067c81840b2049c205902a8067081640aa049c205902b8067081640ae049ab8466ac0d603b01780b0057029005aac0d603b01780b0057023005bb817c0ae017aa8526aa119aa03500e805c02c01540a4044aa03500e805c02c0154088014,0xc8d0c5f0c310c030bd50ba70b910b7b0b650b4f0b390b230b0d0af70ae10acb0a9b0a3709d3096f090b08a70843081407e507b607880759072b06fd06e706830654062605f705c9059b056c053e051004e204b404860458042a03fc03ce03a003710343031402e602b8028a025c022e020001ea0186012200f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x2f2149bc84a6f2119bc8446020f904081e6f008003c81d80e806802c00e2f00f804001e40ec0740340162f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206901cfc82040f2039f903c81d4073f207903a81a7e40f207701cfc81e40ee075f907b81e40efee07702b80dfdc0fe07701bff03b815c06ffc0ee06701bff03b81cc06fee07903b80dfc81dc0ae037f207703380dff81e40ee037fe07903b815fc81dc0e6037ba8516e80f403c01d40e406402a00d2e80f403e01d40e406402a00d3e81e40ea065b88586e214fb88536e2149b88506e212fb884a6e2119b88446e008003881b80d806802800c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3c4102071018f882040e2069f103881b40d3e208103881bfc40e206f036f103781b40d3de07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02ffe071037819f881bc0d602ff206902480a7a40e2069024f10348124053d207903881a7c81c40d2029,0xc620c4c0c360c200c0a0bda0b760b120aae0a4a0a1b09ec09bd098e095f0930090108d208a308750847081907ea07bc078e07600732070406ee068a062605f805e205cc05b605a0058a0574055e0548053204ce046a040603a203730344031502e602b70289025a022b01fd01ce01a001720144011600e800ba008b005d002e0000) else (0x34412208f044d0824411e089d1048823c11b2208f04682273c15e08f007d7823c10e00fcf057823c10f5e09f047821ebc12208f007e782bc12208fcf04f824411f9e091047821ebc12208f043cf824411e0878082040e2061810388184083020790308106040f2071030c081f40c20418103e81c40830207d0388186040fa079030c081fc0c20418103f81c40c30207f03c8186040fe07d030dfc2e37f0b0dfc29f7f0a4dfc2837f097dfc2537f08cdfc2237e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0ee05f01fff03b81bc0bffc0f607702fdf42f37d0b8df42c37d0a4df42837d097df42537d088df01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7e81f40ea05dfd03e81ec07bfc0f606b01dfd81fc0f6073fb03e81ec077f607d03d81aff81f40f603bfe07d03d81cef2171bc8586f2155,0xb3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a808780849081a07eb07bc078d075e072f070006d106a20673065d06470631061b060505ef05d905c305ad054904e50481041d03ef03c10393037d03670351033b0325030f02f902e3027f021b01b701880159012b00fc00cd009e00700042002c00160000)) else (if page < 7 then (0xe805c02c01520a60520222e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a404400a2e41520a7014f482a414e0a5a90538294113720a90538296dc14e087013d7829c10e027e7054829c04f520a7043809f9c1520a7043db82a414e027e705b82a414f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829f8014209e04e0260120020e0060028413c09c04c008384142091010f08304142091c10508264043c20c10508267841820a104ef0828413a091c10508274123820a104e8267841820a104ff0828413e091c1050827c123820a104f8266e014009904b0250110018d805c028013209604a0063601700a004c8258110018d805c028013209404400635c16e09700bdb825c10e017d705b825c10fae0b704f825f5c132097043db826412e087d704f826412f3e09904b821f5412a08500aea827412a0859904a821402baa09904a8217401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488230110010d10508244023620a1048804684122089008e88284122089a10488234023a209104682268412208f008e8828412208f,0xe300dda0d840d2e0cd80c820c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c10992093c08e608b708880859082a07fb07cc079d076e073f071006e106b2065c060605b0055a052b04fc04cd049e046f0440041103e203b303840355032602d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x1aa0cd06281175419a0c5042f2835419a0c5c9062821408bca0c90628117541920c5022ea832418a085e506a832418b9a0c90628117341920c5042f283341920c5d5066832418b820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f01700b00500102020c10508107041720a1020c041820b9050e082fc142041c105f82e41430107f830417ffc0c005f82e816c0ae01f7f82fc16e09fff05f82ec16ffe0c105f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16f0107c8304173800b905b02d015009801c7c03001720b605a0260071f00b905b02d015009801c6082e4132039f906082e4133820b905480e7e41820b9054e082e4152099f905c82dc153820b905b80e7e41820b905be082e416e099c105c82dc153820bf05c82dfd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705f82dc14fdc0be05802bc1540a60475f02c015e0aa053023805ddc0b005782a814c08e0177782fc15e08fef057829c11fde0bf057829efc15e0a7047df82bc1560a7,0xde90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b5f0b080ab10a5a0a2a09fb09cb099c096d093d08e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062505cf0579052304f404c5049604670438040903da03ab037c034d031e02c80272021c01ed0197014100eb00bc008d005e002f0000) else (0x1e60d706a834f6c1ae0d5069f803801a20cc06402400a1e20d10488147c41c20d1048f88344192091e10688324123e20d10668247c41c20d1066e88334192091f1068833c123c20d106782474419e0c9048e8833c19a091f1068833c19bc20d10678337fc1de0df067f703781a00cf065031811dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0cf047813fbc1be0cf047f7833c18e08fef067832c11fbe0cf065823fbc1be0cf065e7832c18e08fef067832c18fd80d0066832818808c0267603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099d60db066832fac19e0cd065ed833c19a0cbe806c03401920c60620223a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c4044012364192089024f48344192049d90688324093d20c90628127641920c5024e8832418a049c90638314093ae0c7043811f3c18e087023eb833c18e047d7067831c10fce0d7067831f2418e087023eb832418e087cf064831c08f9e0c9063821f9c19e0c9063eb833c1920c7d5062821408bca0d506282173418a085022f2833418a085,0xe090dda0dab0d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a6d0a1709c1096b091508e608b708880859082a07fb07cc079d074706f1069b0645061605e705b80562050c04b60460040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3e41e20e9072f4839c1920a9f9074839c153e20e90738327e41e20e9073c041c20a1030f08344142061e106c82840c3c20dd0508187841ba0d1030f083741b2061e106f82840c3c20df06c81877c1ae09f02fff837c1ae09fdf06b833c0bffe0df06b833ffc1be0db067ff83841be0cfff070837c1afc00dd06d035019809c02e7e03801ba0d406602700b9fa0dd0668277f41ba0d504efe83741aa0cdfd070837413bc20dd0668277f41c20dd066fe83841ba0d5e106e835419bfa0dd06d8337f41ba0db06aee836c1aa0cde006c83581a80c804c0163e01c00d906a0320130058f906c83240b3f20d90648267e41c20d9064fc83641aa099d906a8324133f20d906a8327e41c20d906af083641aa0c9f906c835c133f20d906b8327e41c20d906bfc83641ae0d5d906b8354193f20f706c835fd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b831812c056f606f035c1a40c604b015be41ea0d906afa03701b00d506903100a9e80dc06a834818809402a7a03701b00d506202500a9ea0d50628257d41b20d504afa83541a6095dd06a834c12be60d7069814f6c1ae0d3029f9836c1aa0d3,0xd6e0d3f0d100ce10cb20c830c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1096b091508e608b708880859082a07fb07cc079d076e073f071006ba06640635060605d705a80579054a051b04ec04bd048e045f0430040103d2037c032602d0027a024b01f5019f0149011a00eb00bc008d005e002f0000) else (0x3e41ee0f506cff83dc1ae0b7ff07b839c16ffe0f707982dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc0eff20f707982dfe41ee0f306bff83e41ee0f3f807a83c81c80d405a01d3f01ea0f20720350168074fc07c03d41c80d405a01d3f41ea0e506afc83d41ca0d5fd07c83d40ebfa0f907a8357f41f20f5072fc83d41e6075f907a83cc1abfa0f907a83ce000f107703b01d00d00584001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ec07403401600708083c41a2071f107483440e30107883a40e3e20ed07481c7c41de0b1038f883bc1a20718083c41de071f107783a40e3e20ef07681c7c41de0ed068ff03bc1d40e606702b80ddde0cf05781bffc1de0af037ff83bc19e0afef073833c15ffe0ef075833fc41de0cf057ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067ff83c41de0e7f107783ac15fe20ef075833ffc1e20ef075fc83a41920a9f107483240d3e20e906482a7e41e20e9054fc83c41d20c9e90728324153f20e907282a7c41d20e5054f883a41ca0c9,0xd260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a3e09e8099209630934090508d608a708780849081a07c3076c071606bf06680638060905d905aa057b054c051c04ed04be048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x19904c65c12d9504a6440218f0076241110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a60d0066032c1940c806383110107c83841830107c83c41030107c83c41830107c83c41c30107e83c41830107e83e41830107e83e41c30107e83e41e30107f83841830107f83c41830107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1be0bfff07b83bc17ffe0fb07782fffc1f60ef06fff83ec1ee0bfff07d83dc1df0007e83e81e80ec06e02f2000fd07d03d01d80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fc0fb07903a81b40ba03d7f83ec1e60bbff07e83ec177fe0fd07d836e000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c8364172079f907482e40f3f20e906c81e7e41d20d905cc041f20b903cc041f20d903cc041f20d905cc041f20e903cfc83d4172079f907a83a40f30107c83d40f3f20f705c81e7e41ee0e903cc041f20f703cc041f20f705cfc83dc1ea079,0xf610f4b0f350f1f0f090ef30edd0ce50cb50c850c550c250bf50bc50b950b650b350b050ad50aa50a750a450a1509e509b5095e090708b00859080307d407a507760747071806e90692063b05e4058d0537050804d904aa045303fc03a5034e02f702c80299026a023b020b01db01ab017b014c011d00ed00be008f005f002f0000) else (if page < 13 then (0xfd07082440fa061008fc83841220790308047dc1c209103b8184023e20e104881c40c2011f106f82440e205f008f883241220710248047841920910308124023be0c9048817c092011cd064824409a049008e5832412204b0248047c418e091038811c023c20c7048818408e011f106282440e2045008f083141220610228047c41820910388104023be0c1048817c082011cd060824409a041008e483041220490208047c417209103880e4023920b90488124072011f105b82440e2037008f082bc12206101780472415e09102480bc023f20a904881e4052011f105482440e2029008f082a412206101480472415209102480a4023820a90488104052011f104b82440e2017008e4825c12204900b80472412a09102480540238a095048811402a011e1060823c0c2041007c02100ff83fbfa0fcfc81e3ee0f6fa81d3e2070f781bbd20e8f08383be0deee8173b2058eb835baa0d4e9834ba20d0e7813b9a0cce5832b92048e3831b82040df80fb720b8db82db6a0b4d982cb5e0aed3829b42020,0xc140bcb0b820b390af00aa70a5e0a1509cc0983093a08f108a8085f081607cd0784073b06f206a90660061705ce0585053c04f304aa0461041803cf0386033d02f402ab0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xfd07083240fa061024fb83841920770308127c41c20c90388184093e20df06481c40be049e106a83240c2055024f883341920710268127c41960c9038812c093f20f106381e40e2047f1070831c0e2061023fc83c418a0790388117e41c20c503c818408be20e106281c40c2045fd07883040fa071020fa83c41820750388107f41c20c103e8184083f60e106081ec0c2041f907083040f2061020fb83841820770308107c41c20c10388184083e20df06081c40be041f106c83040e2059020f0835c18206102b8107c41920c10388124083be0c9060817c092041cd064830409a049020e5832418204b0248107e41c20bf03c818407ff20f105b81e40e2037f106482dc0e204901bf0830416e06102080dfe41e20a903c81c4053ea0f105481d40e2029f907782a40f206f014fc838415207903080a7c41c20a90388184053f20df05481e40be029f106682a40e204d014f8832c15207102580a7fc1920a903f8124053fa0c905481f4092029f106482a40e2049014f0832415206102480a7341920a90268124053f20c705481e408e029f106382a40e2047014fc831415207902280a7c418a0a90388114053f20c105481e4082029f106082a40e2041014e4830415204902080a7e417e0a903c80fc053e20bf05481c407e029f905b82a40f2037014f882cc15207101980a7c415e0a903880bc053f20e105381e40c2027f1064829c0e2049013f882a414207101480872415209902480a4033e20c904b81c4092017c9054825409202900afe83c412207d0388047e41e209103c81c4023ea0f104881d40e2011,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 16 then (if page < 15 then (0x5f00f803ee807402bb605bbb01dcf807e7403b1a00d9a01d006cd00680166804401bd0088036200d002c7013801e3805c00f3805c00f1c01e0079c01e007b803c00f1c0120079c012007f004801e2809400b1402a0059402a0058a00d002d401a0058a009002c3801e1400bc00bc08ddfbb8db7fc0b403f00d3f016807c01a7c02d00f0034f005a01c0069c00b403000d35816805601a6a02d00a8034ce05a0138069980b402600d32016804801a6182d00696804301a6002d0080034b605a00d8069680ae01a00bad01500340145a028c06968034011da0260068018b404980d2d0116034b401a002ff41ee0e103e81dc0c3fa0f107081f40e2061fb07883840f6071030fc83c41c20790388187d41e20e103a81c40c3f20f106f81e40e205ff1070833c0e2061027fc838419a0790308137c41c20cb0388184097fe0e106481fc0c2049,0xa230a0209e109cc09b709a2098d097809570936091508f608d708b60895087508540834081507f407d407b60795077407540733071406f306de06c906b906a10689065a062b05fc05cd059e056f0540051104e204b30491046f0440041103e203b30391036f0340031e02fc02da0291024801ff01b6016d012400db009200490000) else (0xc504a821714112085a50448216541120858d04482170814409204502181090e085f6073019f503980cfd81d40e7dc0ea073fa06d026f10368137e81c40dbc40da065e206d035ef033811fb81bc0cfd40ca045f3039f3819fd816c097740b604bfa03d00efd02080f6080f403bf407a03b8203d01dfb01d80aff01d80cf880c4023c408203182031008f101880a710148046080c4053c406202fc405e01182031017e202f014f681b6f407b62031da00dda03df401bb404b28037d012ed018e200df406388097680aeb006fa02bac04b5602bd603b015eb01780afb01780ae9404b94052025a404a005,0x7480726070406e206c0069e06550640061f05fe05dd05bc059b057a05590538051704f604d504b4049f048a046904480427040603e503c403a3038203620341032002ff02de02be029d027c025c023b021b020601f101dc01c801b401a1018d017a016701530140012d011a010600f300e000cd00b8009700760056004100200000)) else (if page < 17 then (0x7d83741b7ba0db065fe82f413bfa0c105ee082f413bfa0bd05de082f4177f60bb059dd82cc157f60bf05ddf82ec157e20b1048f88304163820b1048f882c4153620a9048e082c4153620af048e082c415f620af054f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5b1046f682aeac11b7a0abab052d882afac1760abe50548296a414a085df05f827f7c13e08fbf04f823efc13e097df050827efc14209fa104f823e8413e097dd04e82377414209da104e82576817409e04e0248115b60bbbb04fcf82773411a085cd04882367412208d9104682171c14e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087,0x80b07e907c707a507830761073f071d06fb06d906b7069506730651062f060d05eb05c905a705850563051a050504f004db04c604b1049c04870472045d04480433041e03fc03da03b80396037403520330030e02ec02ca02a802860264024201f901e401cf01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 18 then (0x3c81e20ef072030815e0a2fd07d83ac13c09c049022bb817c0af053023805da00a00488238110010d605a01840b204901a4001820bc05c028008003f01bff83ec1d609e04e0248115920c2051026412408a044eb830814409904b8248114084ff07c83d81e20de05f01f80df2906401a00b005002481100116007002000c20550280134040019b003d81c00d806b831812c08003081600ac0500278083fc1fa0fb04f027012408afa05f02f01760b20555c01e008003f81c40d60500185801c008003081600aa050022808002b6007002000c205e02a81400417e07f02000fe07a030815c07c037b883f810007f03b01b80bc03ebc03e010007f03c81a00b003801bd20190079034015c0a004f0248022500a803400e00520260046e034019a0ca0620133ec1e60b3fb079834fdc1e60d3fb07b83cfd41e60b3f5079834fec1ea0f3f707a83cff41da0cdfd0768397c41da0cdfd07883b7c41da0e5ed0758337f41da0ebf107683afac1960abfb07582afec1d60cbef075832fec1de0ebf7073829fdc1ce0c7ef073831fdc1de0e7e9073831fbc1d20e7f50728297d41ca0c5f50768397d41d20e5f207503981c80c205179839fac1cfe60e5eb072f38397ec1b60cbdb069832f7c1b60d3,0xe560e000daa0d610d180ccf0c6b0c150bbf0b5c0af90a950a240972091c08d3086f07f1078d071c06b8064705d6057f0536051404f204d004ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800cf00ba00a50090007b0066004400220000) else (0x2000f907883341920b00386802c0140091046021c02140040010407c03c01800a4040019be03e41ea0d504001f40d805c01e5801c008003e81840aa0500100067c41b80d5066832411804c9402a007003701800bc0520240044a40d803c01800a804800cf907883041780b80500103a01700a905302200514c06601b00b804d02481100238c0b7053026411c088043f403081700af054828812408a04400a3a01700b0054829010e028d006782bc12208c0440043241840a905102481140898003f41f40e106682f00f90007e83e81b80cd05e01f3fc1f60f304f027012408ae106082f81780b80580102000fd07d03d01b807cde05f028013e09604776839c1700a904400a3fc1bc0b7050027c11c087ff07e83ec1c20a1049024411540060020008203e01c0083e41e20c105f02a41400408c02600c204902080e003201600463029812c08e044021ff41f20c105c02c0140040ff07c83d01e20e805c02dc0f1e00eb0748320150068ee06f033c194089043813a000ff06082f01700af0204001fe0f907383601920b803c52019006802b81400920440045f01f808003e81e80e805c94044015006802800c0052026010004401c008fd07d827813809204501eef80fc04001f40f406c02a80f2c00e004001f40c205e02a8140093c80d4064031418408402a8127081520a204c8248114089d506682901280880428013c01c008003881b80d806102f01600a00300107a83941a00c906302200916106b01d80bc05802b811802dd80dc067833418808c02676037019a0ca06482300996007001840b805702a814009e020b882a012006802800a404c0200088022500a803400c00520260068022c00e004001f40c20550280124041920c2051024812208a044d801c008003f81840ae0500248083b414009104702200217107002000c205c02c0140041a00b0052824411c0880084001e20ee07403400e1840a9051024812208a044d301920c504281b00b80550280134019fa0f907a83a81cc0c20516082f416807c01a6102bc144092048823c114084,0x178a173316dd166c15fb158a153414c3146c141613cd136913131296124011ea1194113d10e61090103a0ff00fa70f5e0f080ea50e4e0df80d870d3e0ce80c850c3c0be60b8f0b2b0ac70a7009d80982091e08ad084a07f4079e070706b1064d05f705a1053004b2044e03dd0387031602cd0269021301c9017300f5009f00630000)))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then (0x5c410c046013005801c008003c441080440120050018008002ca41080440120050018008002c641080440120050018008002d841080440120050018008002dd22d3828813c02200f5d02d382880455501140840050012aa022810c00a00366031b82e80758e0c1e0b401a63630682d0069a28cc20c20216db06d016b6d1acf591a2f3018e707174f061747781b40d806b835018c0c204b02480ac052f007001fc0e206c03081700b005002780c30012008003681400820380100044011a00c2054828814009d04880423009802c00e006e02000c804400f1804c01600700370100064010007e506e03541a00cd0460132f413a04001a68033c15e0a00488230021ae0cf05b829811c088043df81fc08003f81e80dc05e01bcb815c06e01b80c005e02a0076082fc16803601a00bbfc1dc0e1067833418c08e02760026010005802080f007001900a0044011f00e806002d01600a905202601100380145f02c015e0a6052823805df00f004001e40e807103601a00b005001c00c27412a05401a00623009802c015c07002000c804400fd00b80548234110028f9074035c1a00cf0648220091f20f106082f01400990204001fe0fa07c83b81bc0d703f4a015006801c00c005200d0046783081600a2050024812208c0450220021d00d806803241880870244001fe0c105e02bc140040f907083041780a90500103b81da0af053023805dfe0f906f03601ae0c604b015ba015e0a9052022010e028f9078835419a0c90440122e00f004001f40e206802800c2c00e004001840b80500248104033e20c905002441180880087f83e41e20e8068033c0e14107e02000fa07403601700797007802000e206c0340124060011a0030010004101e00e0032011a683f010007d03a01b00b803c8003c41d00d005e81c2800c0040010407c03c0180067a01700b705782a4148028a683200b00500248118088008,0x15b3154f14eb1487142313bf13731341130212c31291125f122d11fb11d611be11a6118e1176115e10d4104a0fcd0f6a0ef90e880e320e030dad0d570cf30c8f0c460be30b590acf0a7909e209a6093508ec0889083307cf076b06e1068b063405de0595053204dc0486042203b1035b030502a1023001cc0168011e00ba00640000) else (0x5302800cc06002000b8050026811008203801053019805c0280134088031b0038010006102f016009a020b003800c205702a813c09a020f606c035c19e0c604b017c0adc00c004001840bc05c02c010407c0380106d83601ae0d5067831812c056fd06d83601ae0d506202500a9a00cf05a024411808801a00b80219e0c90530258122088043f4036019e0c9048822010e048b00380100079030815c0a004f0107e83c41820b80580280081700b005482981100850146783241840b005102801240910450220021fa0f407403941880a48003fc1fa0f406a82e813c09c04902280f9fa0f40788394192085ff07e83ec1f20f70720308145fe0fd07d83c41de0e4061028afc10007f03e41e80e806c02000fe06e02f010406ffa0f907a83c41de0cf061028ba01b00d506803241840a2050024812208a044012002140060018408203e01e00e0061fe0f907b83a81c80c20517d83681820bf057827012408ad705c02801320940440063d81dc0e8073831814ddc0b005782a811c03701700a404ffa0f406c0354188094030817409b880a404a0230110085ff07903c41de0e4061028a000ff07883b01ce0b005481c3d41a80cc0628308108055026fa839412808c0440217fc1600af055029811c02efd07a83a81cc0d5061028bfc1fa0f4076037017807cfd07d83981c80c205102781380920455f81fc08003f81e40dc05e01f00dfb018a0bc05802a810b7e07f02000fe07903701840ae03eaa03500e805c02c01540120058003f41de0ec07303901b80c205e02880f90007e83e81d80d505e01f2000fd07a03b01c00d406602f013807c02e7403541a00c90630220091fe0fd078835417809e04e024811407ce106f82d00ac04e01a4001fe0f906082f016e0a00204001f00c105e02d01600a80500260080038ba81c80d406603201080451103600f006002a0120032fe06c01e00c00540240065c40d803c01800a804800c8c82700b803c010007402800c88821808c02600b0038010007a7821808c02600b0038010007a4821808c02600b0038010007a0821808c02600b003801000797821808c02600b003801000794821808c02600b00380100078c821808c02600b0038010007b0821808c02600b0038010007,0x198718ef1898183417d0176d16e31680161d15ad155714f41483142d13d7134d13041279123011cd116a10c510620fb10f4d0ef70e940e3e0df50d850d150ccc0c760c120baf0b660b100aba0a6409e70976092d08bc085807cd077606eb0695061805cf056b04e00489043203db0384032002bc025801f40190012c00c800640000)) else (if page < 22 then (0x2aa02a414e08a017809c0157e07f01fc0f406e030813c082037f207883a81d20c2054828b40160091046022005e00f003f782d814e0a2047821804daa0c9052023011008500aff83f41ec0ee06f02f80fd0007c83041560990200087b81bc0cf066831811c04eb803c00fa07103401840a0030ff07e83041780b805781037019e0cd06202ac0997007802000e206e0340142c012208e04602200c202100cf0303901a80cc064e006603000f206102a814009a04902080e00410007e83d01d80db05e01f220090028008002200e0045801c007d03081780b00500106f03601ae0d204b013c0920479702fc15c06e01b80c005e0290077f83c41820bc05c02dc160040b805b82c015e0a90520220051920c505a013408a034ff07c82f81700b7053025806df40de06e036c1a40caf106682801220880087403901a80d006603241840a2049023c114088042015409a048e2832410bfe0fd07c83d41e20ef061028be41ae0be05c02dc14c09901b7f83e41e20e806802bc0e12805401a007a0380148023f41e20e80708340160070ff07e830415e0a00206a830416e0a004c822010e018c40548250118088042ff83c41d00d006783040e1d00d005802bc152091047022010e0280087402e01600a9052023c110087ff07883b01a00cf06082c00e10007f83041780b005000fc0434c06601f40c204f02681100192805401a008a03801800a400bec0d8069031816809602b00d3f81680ae02080fc0694c06601b00b804f0268110019fe0da06082fc1380920456d030417e0af04e0248115d00d806683241840b0051024812208a0440120021f00c004001e40e806802c01040780380180082c00e004001840b805802780834017a0a00488220021f40f507982f81780bb0557c83c81e20ea0748308145ae0cf0530258122088043d801c008003f81840ae0550268082c00e004001fc0c205802b8134041fa0f907883a01a00b003874035c1aa0d0064822010e048e806c83541a00c906302200914006002000da04101c00c00414e06701b80bc04f026811801d6007002000fe06102e01600ae020,0x180a17b1174016ea1687163115db1585152e14d81474141e13d5137e131b12dc124511ee1197113310d0105f0ffc0f990f500eed0ea40e5b0d900d6d0d0a0ca70c510bfa0ba40b5b0af80aaf0a5909cf096c090908a5084107dd077a073106cd06770621057d04e60482043903e3038d033702c6025501ff019c013900d500710000) else (if page < 23 then (0x7603701aa0cf066823010a04c8802400c204902080c002200c00467833415e0910460220021ec0ee06f035c1aa0cf066821c0ac04ef907983701ae0d50620153c81b80d706a833c19a0c7061028812408a0267b03781ae0d506302580ade20c906102e01520a40510248114028bf03f810007f03b01c40c204f01f7c03c010007903b01c40d806802c0140070030fe07802000fe07603881b00c204f01f00c2aa044019e0af04782280a004901000440150007f83041780af04c8103f41e20c105f0280081fa0f106082e01320610108047fc1fa0c105b8280132040fd07883041700b004c81840420118083c41bc0cf06302380e204ebf03f810007f03c81cc0dc03e01dfe837419a0ba04f02481150007f830416e0a004c81025c0ae03f81c4076030017809bf41f20c10580280132040d5066829013208c0440217841a00c104882301100108c02600b00380100064028007f907a03841b80d506202500a99e0c20580288140092048823c11408800870303e81e40ea06a03368030815e0a2050024812208a0440043401600a0048822010a0108802400a004901800bc02200c003c001820be05c02800810007e83d01b80a0048823811007c0087e83e41e80ec06e03040f94806401a00c20570280124010007d8068032418808803881a40536004001fc0c205c02b81540a00208801840a004f02080c005e0110060022bf82d00695502900c804501a00b0050027813409200a0044d816c07f02b80f80700370130067801800a104c02400410007f83b81bc0be03c81dc06fc009003e81e40c205802801340600200088022c00e003e81e40c20580280134041cc0b605a02b814e08601a7083341600a004882200215502500a804501a007002f0148028011fe0f907a03c41d00c105b81e2c00e004001e40c205e02e0124023f20c906102f41700a905102481140288003e41e20ec06482440e17c07e02000fa074036016c079b00c205c029c1440a004c825812408a00c554088024011405002780c00400110050023841920b0050024411c08c04458415009802c00e00600290120080032008003c001fa0fa07603801980bb03e0186b815006e01f00e006002f01500a404c0240044001e20ec0738340160070f106782f81600af05502981231805082600f206101c0064028008aa808a0148064014009,0x1aa71a4419d3197d190018aa181317bd174016cf163815ae152114ca1481141e13c8135812f41283122d11d61172111c10c61070100c0fa90f1f0ed30e560e000d8f0d450cc70c710c000b9d0b2c0aae0a8909ef097e093508d1083a07c90773071d069d063a05c9054c04f504910407037a0317027f020e0177012000bd004c0000) else (0x1f20f1070832418c08802453019807d03601840a004d024803000b4c06601f40c204f026812400bfa0f907603701aa0c103e7403601a00c905802a412208804381200500108003c41dc0e806802c011b7007802000e206c028013c05fd00d8066832418c0880244001fa0fa07c83841aa07c8883c018008003881a00c205002080f80234806401a00c205502801240220058003f41f20d506683040f90007e83d01aa0cd05e01f3c01d80e006e03341900c404802300a004cfd07c83d01d80d506683040f9fa0ec06a834019a0c90460132000f907a03a01b00b703c7e83e41d00d806a83041700788003f41f20ec06e035417807ca003000fa06102080e0060020fd07c830417c0b80580283c01980c004001f40c205002681100820380180080019d00af054828012208804380a00211105401a006e03001480900112805401a006e0300148090011f20f607a03a01b00c103c7f83e41b00d7067831812c05694820008203e01e00e0060020d006682c01400910438042900c8034016009a04900880165c0ae03f813c06e030017809801d2e05701fc0dc03701800bc04c00eb604c025c12408f043005ba01c20d706803241100870245801c0080030816c0b00500107003000fa06102c01540a004101c00c0041c00c004001840b805702801040780380180083541700a004c8258110018ff07e83e81e80ec06081f25c0ae03700f806002f00b801e3009802a812407002000c80163009802c00e004001900b0017a01700af0548290110087a003000fa07902080c00400198c02600aa038010006402c008b805782a414808804380a2900c803401540a004902300235419a0a904a022010bde0e705c02a4110028fd07903b41cc0c205150018007d03c81040700300107c83d41d40e606a8308145dc0be05e82bc11c02ea603c019807d03081340880118003f41f40f907303701840bc05101f3b81da0be057823805d4c07803300fa061028013408800ca603300d806102a8134092011e806c035419a0c904882200912e05701b80da03e01800bc04dd00c205482981480a2049024411402888024009a0490180080022008ee05f02c015e0a9048821c05d9e0cd06102a41440a00490244114087,0x195518ff1881181d17c7173016d91675161f15c8153d14cc1475141e1394133112ce1277121411b0114c10f610450fd50f710f0d0eb70e540df00d9a0d360cc50c540bfe0b9b0b370aad0a1609c0096a090608a2083e07e80784072006ca0666061d05d4058b052704d10488042403a6035d02ec0288022501c1014400e0007d0000)))) else (if page < 26 then (if page < 25 then (0xff07c83a01b00c105c02dc0f17107f02000fe07a03b01b80bdfe0e106082dc132040e004802000f206102b814009e030017808002200c9483e010007903b01a00b0038f004802000e20490148094040011a0030010004101b80c004000db8830010004101f00e004140060020008203c01b80c0041e00c804001c40d8058028012408c029008dc419006802c01400920460047f83f41e20e805781c3d00f807503901a80cc06402a0108068022b803c0100071037014007a030fd07c83d81e80f105c02a40f1f00f005402000f207403881a00b005001c00c00520088003b81820be05c02c015e0a004700bae00f003c81c40d806102800c0053fa0e106082e01600a00206382d815c0a7051009a800c003e818408203e0180083e41e20e1054828012208803800433817e0a7047822810c00eec070836419a0c404601840994806401a00c20550268124011e00c003e81c40d006102801040700300104c02400c204901c00c00320160088032e00f003c81c40c204d014f483501900c506102100aa049f907402c01520a605202641111906001f40c204101c00c00417004001c40dc0680280134061dc0c905f02bc14009104700b8021a00af04882301100870085c01e008003881a00c204d0186683241600a004882200217007801fc0e206c030813c061fa0f907a037019a0c103e7702dc15e08e04680bbf41c20d0066831011804c880184092041018004401c00c0046401a00b00500248110048014006002000b1006802c014008c0440140060020008803001110048018409a0410180044011e00c005402000e2068028010407003001480800115502500a804501a0082030014809003200ab803a41920a904001c40d80500186683241840a9051025012408a042d5409402a011406801c00dc0600290050023a01820b705482981100858802400e204d0100044011bc0cf065032418c091047013a30098030815c070037010006400b1804c01600ae03801b8080032005ec06f836c1a00cf0668230099fc0f007303781a00cf066831815c08e038813805fd80e906e033419208c02601265208402681240480140040017c81e20ef072033c10f1804c015c07002000c80500111107801f40e206803081400616007001f40e206102a81400400198003c41d80e806782c00e15406a01d00b805802a8134028005,0x1ac41a6119fd19b4191018ac183c17d81781171d1693162f15e6155c14f8149513e4136612f5129f125611f21182112c10c910650fdb0f5e0f070ea40e410ddd0d790d090cb30c4f0bf90b950b3f0af60aa00a2f09a5090d08a90805077807070697060a05b4055d04fa0489041803b5031102ae024a0201019d013900c800710000) else (0x2aa032012008a02c014009204602200c005e020008802bfc19e0b7050027c10fc00d404802000e806102e01600aa0500180080022005a403200d00580248110042011007f383241700b705482200519c0ae050824011e08a008c001fa0fa0708334178061026e7832416e0a604c8248114087007f80240100071034014009e02f0100044011ee0b703c81df981ac0ce064031c184049a6032418a08503881700aa04d008e002b810006e036810407c030017808001d7007801f40e206802801040617007801f40f20710340140061e40f107203081600af055029814408e0177f82f815e0a604701bc05de00ec070037019a0c8048022410a0500267f83f41e80ec05e01840ba055ff077035c1a00cf063023809df80f004001f40e807103401700a003c0187203501980c8062830809a049ff07e83d81dc0de05b817c08203fff06f81840bfc009004001840aa04d0248104022008b083c012008003881a00a00300100044011c00cc04001e40e206102a8134088020008fec0fe07dae04b824011e08a04300bc0239e0b70548264110087023803fc01800ae04001fc0e205002080bc04c020f004802000e20680268080022008f107603a019e0af0380147601a00c905c02a412408a04402100d20480147d03b81d60dc068033419404ce106f835c17409c049022bf81e00e606f034019e0c605702380dc04eafc55504951c0b403a00f0070015c80d4066032016808403a011007803800afe07d03d81980c8042011007803800aec06e034019a0890428132aa04a015008a03400e006e03001480440152805401a009203801800a400b5502500a804501a009203801b80c005200ab803c00fe07103401840a002f8003f41f20d506682f00f9ae0cf05b8298122088043d841e00c004001c40d005002080e00600208003f41e80ec05f82f013c09c04902280f9fe0f906082e015e0a00204001820bc05c02c00fe04001f80dffc1e20cf0668304160070e006002000fa06102c014009a04101c00c0041fe0c105e02e01600a00207f83f41820bc05c02dc160040ff05802bc1520a0048822010e02e0084b815c04f01f00c005e02a0136d030417a09e049022b2012006802c015409a0490180080022008f807802000fa07903881a00b005502800e00617004001c40dc06802680c002340060020008203701780800332805401c409203801800a4048019,0x1b321a7e1a351984191318bd186718031793170916da168416131589152514c1143713e1135712f41291120711a41134110510880ffd0f730f500eed0e8a0e000d900d3a0ca30c400bea0b600b3b0af10a6809ec0996090908a5081807b4075d0707067c05f1059b052a04d4043d03e70384030702a3025a01d0013900d500710000)) else (if page < 27 then (0x2920f004802000e20680280080022008ff07e83ec1820bf04e0248115e00e004802000e206803081700b0050010004401155029a08a042011004801400600280115501e00cc048022810007f038817009a04901780440150006d03041780b805782801380920457583341780b005782901197c07e02000fa07a036017001bfe0f907403601ae0c105c01e3b81bc0d0067831815e0910274001fa0f407602f00c205d026f0033010006c03081540a004d024808000be00e004001fc0e206803081600a004f0104001fa0fa07a02f00c205d026c001fe0fd07a03541740a004f025012408c04501f2e20f006601f40c20500268110019fa0ec068033c19a0ba04f027012408c0450133c419e0c205102801240910450220021c00cc03e81e40c204d024808000be20e1050024411c0880087e83d01b60d806b8354128054fa07b03d01e60d205978833c15e09104602200212e05701b80be04f02380f806002f01378833416009104702200217e07f02000fe06e030815c082037cc058028814009104401c40c20510086683241600910470220021c20cd054828012208800853019805c028013c09a047022003e980cc03e81b00c205002681100194c06601f40aa0500268124019fe0fd07a03c41cc0e406102f014407cfd07c83d01e20d806482e00f17807c02000f2074034016006f0007f83f41e80ef07602fc17807ce006602000d806102e01600a004d02200800194106401a00b005002480c0040011006001eaa052019008a04201a00c2055028012402200aff077035c19e0cd063023809dfe0ee067833418c08e030817c09d1004801fc0fa07b03501980c805002100c004402000880280100070026002401000500248104078037010004400bfa0fb07b83b41cc0c20517d81fc0f6072033019008402200f0070015fc0f004001fc0f407603881b80d805001f00c3901a80c80628210089e00ae04802000e206c028013c06e02f008802292086027812404c016007002000f4907802b80e206e034014006e030017803a5c0ae03701b406e030017803bc01800ae04001c40dc06c028010407c03801800bc04df00f004001fc0f207103401600a004f01c00dfe01e008003f81e40e206802c0140070037017ff83f41cc0e407083341840bc05101f2000f207883b01d00e4068030815e0a2e106682a41400910470223e41ce0b805b82a4110028eb06e03341940c40460132220f004001c40dc0680284001fe0f6078837817c0af03f4001fa0f4078837017807c8003c41d80c906282440920118802400da050018004401c008,0x1d5a1cdc1c791bd51b551aa11a2319cd1969190618a3183f17b5172b16c7162215b1151a149d142d13d71374132b12d5125712011190111310bd10670ff60f850f210ea40e410ddd0d6c0cd50c4a0bb00b4d0add09f7096d0917088d07f607ad071606a5061a05b60505046e03d7035a02dc0286023001da0183011f00c800640000) else (if page < 28 then (0x5801fe0e006f82000c205802800831014809d04c822010bd80dc068031016808c02600d2000ec07503041780b8058029c1480a0046022aaa022810c04f024811c015710420110048014008802000bfa0ec07083341940c406082300c2041fd07c83d01d80cd06082fc13c09204501f2c014009d0488238110010e006602d010007903881840aa05001a008000bfc0bf05d02d815c09ee7054829c1440920450213041780b80580280102071030e802d01600a00440214068010fd07d03e41e80ec06082f00f9fe0fd06082e016e0b00507e03801a80d0066831017a09c03081540990007f83041780b805800fc06e02fe004802000c2055028013409203001000440112008402a81400920300120080028011002ff83f419a0c105d027813809204501f38019008003401840aa04d024808000ffa0f907603981b80c2060828813c09c04902280f96007001fc0e206102f01600a0020f006702000fe07103401840a004f023003a9c0ce03f81c40c2050027811801d7107301fc0dc068033811806e0268003fc1f40f606b833c0fc06faa80d404502100e805c02c015409202400a00440154806402d00d005802a8140068011002da02a414a08601a5a0218108034d106482d012204e01a5841a807402e01600aa04400a7e03e01e00e006082f01700b00500200081f60ae055822b20120058028013c0920440100044010007a4838010007f03081700b0050027d801c008003f81f40c205b02c01438012008003f81840b005002780bc0400110045f82b811e08a044821802200e8003c81e20e8072033c19a0c2058029e000c105e02e016007f01f80bef80fc04001f40e805c018d2019006802c0124088017004001e000f1074034016007d036ff83c41d80e806082bc0e1e20e806783341600af0387c03800fe07d03c81a00c205702a8082e008003f81f40e206802800c005ffe0f106082f017003f01b80bf2012006802c0134092030010004400bf00e004001f40f206803081540a00370104041fe0cf066831811c07f0277502fc15c0ab051022b341600a00488238110010f406c03541a40cd04a0152e20e006f82000fe06102c014004160070037c10007f03081600a0020fe07803bc1d40e605701fc0e37807c02000f206802b80dc0335502200900450140092047018008002200aaa80e0066024011408003601840b80580280134060020008802bfc1fa0ec06e030417809e04e024811407c,0x1bc71b561b0d1aaa1a1219b9195518d8184e17f81761171816c2165f15fc1599154314b9144813b1132712aa122d11891118108e101d0fac0f480ea10e230de70db80d6f0d0b0c810c520bc80b570ae60a4f09ec096e090a08b3084207eb0795073f06c2065105ee057104e70483043a03e4038e031d02ac024901e50158008a0000) else (0x3f81ee0f2073035816db00d506102e01520a2050026411408600c4001e20ee074038419a0b0fe05a010407e03701a4001c20d505a027813809204501f80f807801a5b02d012408601a00a404fd80dc066831016808c02701300697807c035816c0b404001a0092034014d54066022810806c02e014009a044012005001800a0045c01e008003881a009a0490184001e20ec07402fc1780b0052028811808a0385a021c0520258802400a004f0178044018008ae04801b80a003e017809802200e0060023681b00d505d02e014009e04c8258114018f107082d014008804300d00214806401a00b004f02480440100078003041700b705a02800fc04001a6c03501700b4051028013208804382100300158003c41d00e106682c00c204de006602000fa06102c014009a04401000465e0fc04001f40f407402e5f01f808003e81e80e806102f8087b01c80dc06a034019a0ca064030811808402a8126000ff06d03041600a104c8248114040fc070024010007d03a01840b805802800f00400110044001fe0fd07c83c41d00e406102f01600a905101f00e16106402400d00580280124040011003c001fa0f806a02d01520a503e01e40c205dcc05a01f40c205d01a7e83c41b80c105e02c015c0a4046021c0f9550220090045014005e0200088028011fa0f107303901aa0c104f027010e07ce006402000d006102c015c0a004f02480800110006082fc1780b804f010007fa80b403e81e40ebe20e806c035419a0c90630222220f005702000fe07102800dc06002f0137403601aa0cf066832418c088f005700c4023fe0b405802a814c08e01a00ba000ff07e83e41d80e6072035419a0c205e028b681820b005782a814c09c049023811402ebe03f01f20d806a831012808003e81e80d806102a00f3c019008003e81c40d005802801240880300045d00510278138022b4c09c00e5d0051027804401eaa811004802280a00300178080032011fe06082e016008704081c40c2040bc03fc1f00f706b82d01000790340160033680b005002441100870270130069aa0cd06082741335f822009004381400920300107f83e81f20f707603901b60cf06102a81457009703c015c08003f81c40a003701800bc04d0007f83f41f20d505d027813809204501f3fc1fa0f407603981c80c206082880f9fa0f906a83341820bc03e5e82e01600a905002441100870140042d816804101c80d0033680b0055029811c07f03881bc0696007001fc0fa06102c015c0a0020a4044019006802c01400920300100044018007,0x1d0a1cc11c371be01b971aff1aa91a3919bb190718a3180b17dc177816ee166416011590151f14881424139a134312d2122e11b010ff104d0fcf0f440efb0e710df10d740cdd0c790c3d0bda0b4f0aec0abd0a5a09c20938088607ef07b0078b074c06cc065c05d10561052504bf0435039d03120295023f01c20179010900980000))))) else (if page < 34 then (if page < 31 then (if page < 30 then (0x3e41ea07d03af883bc0df5f8120010d605b025c11e037e0066030010007103081700b004d0220104070020f007002000e206c03081700b005702780c005fae0d506102e01440a004c824811408800c78038010007f03881b00c205802780c0041e00e003e81c40c205502480a4041b80d0061030414409d0488043a01840b8054828813a08d014500180079030810407c03000cc6013006102480e0032016008d3019806c030816c09e04d0065c01e007903881b00a0049020de01f008003c81d009202900cd801c0080030815409a0490105801c007d03881840bc04d0104001e20ee07603841920a9f206b03501a60c202b8156500a803400a404c011002f0833c18209104702300214606301980ac04e023801a880c4032015009804500243811c04e017007801e006e405a02a014a0890127c83c41ca0d50620293f41e20e806803040e1d40da067032c18404adc05e028013a09404673035819c0c7043011b9816c0a8053821804dc80d40660314108044d4066032018a0840226702b813c08f043003ab813c090047821801d9c0ae048023c10c00eb404e026012a08400a5b0278130097043005b5016809804a8210029c20c906082d012408804280d00215f81c20c906082481180880087e02d00f207502aff83f41e80f107303081520a505101f2000f707903c41d00d006102c0144070fa07583781b80db0690337fc1fa0f407082e813c09c04902280f90007f83c81e20ec07403901a00c2058028b981ac0ce063830816808601a4a00d004101b80a4048008003f402e016e0af0548290111710420110052014006002000b9e0cd0578280122088ce05a012408e034003f402d01600a904c822010c034014809e000fd07a03981c80dc061028813c09c04902280f911043013c09202600b0044010007bc03e00fe07903b01a00c204901c6c03541700a004c821c042015fe07b03781b00c605a02580f207701a7b03781b00c605a02580ac034d505a02a4132088043013006980090040018409a04101e00e00600110045a021c068004,0x177a174b1729170416c81624158d15031479140913a6134312df127b121711b3114f10eb108710300fda0f830f2d0ed60e7f0e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10971090b08cf085207d4077e07010676061305af055904f504ac046303e6034102d0025f01fc017f011c00b9002f0000) else (0x2f00f803e81e40e206802a81240715f8220090028013c05e008002d7e078833c15e0880428042c00e004001840aa0500268064023f20e8070832418c09104401234012208e0440184042019f9074030816e0b0054824811408801453019806102d814009e04d0227e038019808003e81d00c20580280134088020e106d834019e0cd0620132aa046013008a042015409203801000640155501f00a804502000f207402480bc0520190050023e015008003c81d80d005802480e0060029002c001e20ec0740334122070cf06302dc14c09f044021fc019007103701b00d005002481180880300047f83f41e80ec05082740f9fa0d5068033418808c0264c01600a003801800800320160088038010005aa8118062029013008c04402140b005702a808003200a00446013005802b8080032014004001fc015c09004001c40dc06c028012406002f013004400f1804c016006e02000c80500115c09003f81c40a0037017809802200e0060022bf03a01cc0d006102e015c0a905382481140880140098021fe0ed057829811c02ee805802a414c08d04400a22204f02480dc05e019008801e800c003e81e4082019008f6038419e0cd05782ac13c09c04902280995502500a804501c409203801b80c005200ae006602000d806102e01600a004d024808000ba00b004882301100610108066aa053829010007883b019c0c805801c00bc058028013c09a04902300bc014008b882b80dc05002780dc05e0200088022000fd075837019a0c905e02300f804cfd07c83341820b8054827813808804281f00817007c82a40f207103601840a00299483580ec05e02c015c08c016b804b815c08003881b80d005001800bc04c00eff07e83e41e80e607203701840a203e5a02a414009904301c4052014fd07883041700a905001c4053f80f807803801820b805a02c014007103401840aa05001a00c00232803400e00600290130034011fe0fd07c83d81dc0be04e023c10a07eff07e83e41d00e605c02dc10a07803780fff41f20f60740360170078ff07e83e41e80e805c02dc0f1fa0cd050027413208c042e482d01600a004402140980340087e834019a0c406082e01600a4050024811e08c0450130081fa0d0066831011806102e8156c00e004001f40c205b02c015c0a16007002000fa06102d81600a004f8003f41e80e607203341840a204f024811407cfd07602ec1600af0520233901680a80528213c81740b405980cba81660ae055d082440c2021aa800a0030013bc17e0ab0457f03dc0f2077,0x1ce21c711c0b1bb21b411ade1a881a0b19a7191018ba182d178616ef1698164215ab155514ff146813a7133612851221118a10c91080102a0fc60f6f0ee50e580dc10d5e0c5c0bde0b600ac90a5809f4095c08df087c0819074106dd066005d60580051d04c704570399033602c5025401bc0166012a00ee00bf0090005e002f0000)) else (if page < 32 then (0x2900d705b82d014c08e044021c0d006102800d0033e20d006302d011006102c80d00335f82200cf047821c0e20500060022aa052019008a02b81400920460220064015d60dc068033c19a08c0266a02d013809504380d3781a00cf06302d010e07f03881bc09c034b803c01ae0cf05a026010808003f81a0068011b803c01bc0cf06302d010e08003f81a00a00340180046900d706382d010806802c00d00231006c035c1aa0c606082fc16e0b404e025812005602480d80680110040016fc0fe04001fc0f4079030815c07d7c07e02000fa07a03081340794807882d014009104602200d0058028013c0920340080022aa052415008a03400e005e02900500225c12805702a007c03801800bc05202600700229a0a801c00c00520260120023c41c20b4050027c1100340084c80d00519c0cc030816c0a004f026811808800eb404f016807403400f00738018008003f81840b005002781040700370104001e20ee0760324152091a003e01e20ee074830017c0b405482000fc04101c00dc0680300107883b01c20d505a023009204501a0017fc1dc0d7067833418c0af048813aaa030015c08a040018409e04902080f805e026008802800b69c16809e03f81840be03a01a7883341680b0044021c0c205102480d2bf03c419e0cd058022010e010a0833019005f02e01600a004f0268124088008aa811004802280c2049017808002200af106c035418c0b404f027012c07c030817c0ac04f01a78834018c0b404701840be05702700d2e00f107403801980b4058024410007903881840a004d02480d006002f0100017fc1fa0f107402d016009102700d3fc1f20f107703b01a00a9e006702000f206e030815c0a004f024808001d800ae04001c40dc068028010407c038017808001d680b0048822010e0710308144069f20b805b02d01600ae0440218068028ff07e83e41d00e606783341840b805b82a8144078fd070832416808502600d2f016007f83f41f00ec07002f010007903401840aa05001b8083c01800b4054829c10e080030813c08203701a0082c00ff070037c10006102a8140041fa0f907303701840bc05a02880fc07c01a7803000fa07103401840a004101f0083fc1fa0f907603981c80d506102f014407cfe07802d0100076036018409e03e01a00c3c01800ae04001c40c204f02080f805e0260107f83f41f20e606e03081780a203e67832415e0a904b022010f7007803a0168091044021c10006c030813c0680300145e01f00b404001a00c205701c00dc0695f819e0cd0548238110010c906382d010e05601a7882d0152091043810407e03701a7a82d00f207501a7c83c41700a90520220051f20e807383601a80b805a029c0f0034fc07c83d41e40e406a02d00fbec0e106c02dc168099024811c068007bc03e00fa07903401840aa038,0x202e1f891f191ea61e191dc31d7a1cf01c581ba61b351a4219d1196d18ae182e1796173216cf16ad163015da154314ec141313961326126511ff1182111c108410040f530ed60dd60d660d100c790bd50b650ae80a4409ee0922087e080d07830706067c05f2055b04eb049503e30365030c02c30253021701c1014400e100640000) else (if page < 33 then (0x2aa0154032015005001a200f106683241840a20500248114050018008002200c0046e82d00c205d01a6a02d013809804a81540335502e20a804801a00a003801480440140088883c015007903881840a003801800a40119a0c906282d010c034f906483041680b0054823c1100340145c41680a804c01a00b003801a00c00415502e20a804c01a00b003801800a40400190050022aa022810c03700c805c0151806a83241680a904c023011008602c00e0068020f9074035419a0c9048822009160070033816808003c81840ae05001a0083801ba0c00508278130020b0038010007903881840aa04d0105001fc0c005a02b810004101c00d0041f20e806803241820b40580284068010004f883bc19e0b403f00d2aa015c0aa01900b8054015f20f107783681960c204781e40e36104c016007002000c80580110007c83c41de0e606e02f016807c01a5a00d0022009aa80c0048022810005002080dc06002f0100064023f20e8064831c1820b401a00a2aa04441500980340160070030014808003200a0044001fa0f9076037016807c02a00f4069d00d006082d010207903080d2300d605a02600c203801b80d0040019002fc83a01680a905082040f206101a6a832418a0b404300d3fc1fa0c105c02dc160040ff07c83041780b70500103f81e00b405702000ec06102b814007c034018009be41920c105a02bc1100340147c83041680b003e01c40de04001b00d2e00f003f81e40e206802800be500b405401e409203801a00be300d405a026009203801a0080032005f906803241680a004880d0050010b403c8104072034a0835016809802480e006802000c8016aa04601a80b404c01240700340100064014006fd07c83041680b003881bc08003601a5540940460150098034016009203801800a40400190050022aa04a015006802480e006002900b8028011800b405402400f206803081400680290100023c41680b104801e40c204901a0083f41d80dc06082f016809e04e024811407e03e00d2aa05c41500900340140092030014808002200a0047f02d00c205f02b80d3c01800b404802000d005001c00d0040008b003800fa0790308134092020a603c41920b405002440fa06102480d0021f20e805a02200e203401880a2d0092034004da00d0050018f606b835418c09603f81840bf5f81f20e006703201820b805802381100610280100042019a08320130058028012408c0380100064010005b003801ae0b705a02bc152091044021c10006102c014006802e0140082900d706382d010e06802c01400694806402d00d00580280118068005,0x1db21d661ca71c6b1c151b881afd1ab41a3719b9191218b9181417b1172616d0165f15e11557150e14b5144513e113631334128d122a1183110510a210170fa70f5e0f080eb20e0e0dab0d2e0cca0c660be80b780b3c0abe0a2409a708e6085907c2075206ae060705be053404d0044503e203b303840321026001c800e200710000) else (0xe105a02a41320349402d81680a803401040680300047403841820b404882200e00340087403201820b405002200e206901a0043e41d00c105a02a41440a004902281100340140043c41d00e106082d015209103800d0051f20f106082a4148088014554023809c014004b883841820b404881a00a004101a0046e20b405401a00a004101a00640234007c83841820bc05802a414008001e00e0032011b883401900c105a028013009104601a00b005002080d00236809e02d00d005e02b00f0072d015c0a803701a007c03801a00c005200e004001fe41c20cd05a02a40e00348c83e41a00b805b02d012208c04280d00500160080023f41c20c805a02180e205802a811808203901a006402dd00c205c02dc1520a20490244114028d605a00d0032017003f402e01680b0053025c068028f007002d010007f03881a009e04901a00800332805a02a00d003801a00c0048008a4046019a0b403401600aa05001c00d00500200045201900b403401600a004601a0022aa04401e009004001c40d005001c00c00520200088028011fa0f906082f81520a0b605a024411e03701a00a404f5501e00a804502000e206c034018407003701800a402200a8003e41820b7057828008170078033816807f03881b00c20340187c83c41d80e80708324160070f9074032416803400c7403601920c605a022009804801a7003741a80cc04f8173e41d00c905a00d00400188802d012005002780d00600208802d00a0034018008002200e0067f83e41e20ec07403401600afa0030016809e040016807003701a00c0041d00d806803241840b005102801240910450220090010b003800fe07d03081700a004f0107e03e41e20e807003601800b403c01b00b805002780e006803001078832416809103e81840ba034b8034019e0c90630238100071034017c0a004e0268124061d80cf065032416808502600d2980cc04081b00c2050026811004200caa80e106482a0114080038818409a04901c00dc0600290057f83e41cc0dc05a010407a034be03f01f20f504001f40d805c01e7c832416807901a7603701a00cd05a022410c04c01a55404502100aa01900a802ae0110078024010007103401400400110044b82500ae05401b807003001780a404c00e0046a02d006801900a8016aa03c015009004001f40e206802800e00520110050022000f4073039019a0b404f01f00691807083341920b404c02440f207103681300700340100023f41dc0e106782dc16809e04e024811407e01a4c02180b004601c00dc04c02000c8038010007e8064831c1680a9053829013c098047822010c05802300e0068029010003a6010c05802300e004c02000c805801c008003d5406602600c205802a814009a03801b806402200a0040016aa046013005802a80e006e02000c8044014008,0x20241fe81f771f071e8a1de61d691d131cd41c561be51b401a811a1e197a1924187217c1174416fb16981601159014eb147a13b91370130d124c11f51177111410cb105b10120fbc0f580ee70e840df90d480cd70bff0b9c0add0a7a09fc093b08d80867082b07bb076206d7063f05f6054204d10412037b02e401f2015b009a0000)))) else (if page < 36 then (if page < 35 then (0x3c41c20d506482d012204c01a7403601920c205a02c0144092048822811004c02400d00214107883241800b404c02440f207103401840b004101a00a40416007403801a00c905a02c012208003b81c40c205802400d004001900b805400de20c906002d015009804881e40e206102080d0053e20c905a02440f207103401840aa034008f4030416e0b404400d00514007e830017a0b404000e00680300105842000f8073039019a0b404f02000f20680308154070034f106a032416807903881840a20340107883a01b20d406482d011e07903881840900340105801e20e807203801a00cd06302d016009e04b02000f807903081600a004f01a0083c41920b4052028412207901c80d3c41d00d906a032416807903881a40c204801a0083fc1fa0f407883b01780a104f024811407ce006602d010007903601840aa05001a008000b1807883a0168091038816006802801000500236809003c81c40c20340105801c00dd05a02000c205802800d0041fa0f1074034019e0b405801f8069fe0fd07883a01a00cf05870032418a0b4054821410007903880d0040011c906282d0068011006d7e2aa038019009004502000d006102e01600a004901800800154806402dc16809904b81a00c205002480d00117c0b003c41d00de06e035418c0c405b82d015209904b02000f206102f812408a04001a0080030011de06a831816e0b404b01e40ee05f02380d3d81bc0d506302d012c05601a52416c0b404801a00a004901c00d00600290107f83d81e20ee06f030416e07ea4032016806802c01400880340047f83d81820b7054829812c036a004a018008003401040700300148098040008b405402400d005001c00d0060020002df01f80ec06802d010a08003d01b00c203c01a7803b01c00dc066832016809004482180a004c01a7e83d01d80dc05e02d00fc07c01a57e2aa04401e0098048022810007103401600a004901c00dc0400190050022c00e005a027810006102c014007403401000780394907f83c416807c03c81c40c204101a0066920ff05a01e40e20610248104068019a483fc1c00b403e01e40e206102c015409204101a0082800fd05e820008203801800838019808003881a00c2058028013c09a04702200c004000cb8838019808003601840b0050027813408e04401000333c1900c105a01e40c205d02681240820340140067e01e20d5068033c1800b402400e0068028f106f03701ae0d5068033c19a0c406102dc1520a204902280f205602600e40331102a8124048019006002000b100788344168061024810406802f010004400b4007e82f416808001c00d0032011e104882000e2068030816009a0490088017841ba0b403881b406955029011006401a00b005002480c00400110060028009c20c105a0244082034b404c825409a04902280d3a01c20c105a0244082034b605a00d0032017003c001fa0f1074034016006fb803e41d00e1068033c1820b405802000e206e0340140068030aa817106402a00d0058028012407003001480280114807083201680b005002440d0058028013c068010aa80cc05a022810804902280d001529043015c09202600c8038010007,0x242223bf230122352135209120071fb11f331e741df71d531c461bd61b321aa81a111979192318a5183517df174816ff16311599145813ce136b12d3127011ff119c110410870fef0f4b0edb0de60d410cb60c380b860b220a6409b2090e08840785072106890618058e05450491044803f2039c035302fc0230018900e400710000) else (0x2fa0c805a02400d0058028012406803001055407e032015009004001f40e806c03401840b005002681240600290100044014008b003801ac0b404001fc0c205002480d0041fe0f907883a01aa0c105b81e2c00ff06f834410006102c0140041b807c02e81680a804c01d007803800a8803c41a20b404801840a003401800800112808c03e41720b404c01c40b005702480d0040011f905c82d00720348803c41de0b4048014006803001000662210007c83d01d80e005c82d010007c03081600a003400c8046c00f906c835c16808003e81840a004901a0082800c005a01f40c203801a00c00414009703001680ae03700e006e034018008001d980b404801b00c205502480d0060020f105a02640e2034a6033016806c03081540a004401a0016aa052019006803081600ae0550280124014008b8835416809904a8134092034f105b82d011007f03881bc0680108003fc1ec0ee06f030415e07edd06d833416805401a5202000fd07c83341900bc05a01f00d00610280124068011002ff03f00fe07d03b01d00e2068030814007c03c01800bc043ea0ec06a834016809504601300696104001fc0fa071034014006002ff907882d015209901a00ba820c805a02a00d00580280104070034014df82d008203f01a4a01820bf05a02a00d004901c00d00600290047c82fc1700b4054028010007d038814009e04902000e0068029f907883541820b4054829014009901a0062aa05c41f20f106401e40e206102801240700290050022000c105f02d014007901c80d00534c08083c41980c906082d014009104401c40c205001a0043c41820b805a02c014007c02000d3f41e20e806802d0160071037813c069fc0f106782d011004101f80d0021fa0f106783241680a904401c408203f01a00a40214007883b81bc0c005a027813808003f018407003401800bc041fe0d806b833c18c0b704b015a900d606402d00d00610280124068008003ca42000f807883b01c00c906082d012208003401600a003801a0082aa02a011408003881b00d005002780e005e0290050022000f107403401680b003e01bc069d00e106c033c19a0b40440120069e807803a81c80d406603201500840340114a01e20e106082f816809902000d2aa00a404a00a0035201900b403401840aa05002780d0052008ee06f034019e089043813a900c805a01a00b0055028013c0920340148022e008003881b80d005001e80c3e41e20b405782a4132034afc0f1074033c1840b805782a41440920450220021820bf05a00fc06802f9704001e20e806082e01680a904c81c0068021008f8834416804e02600d2f80fc04001fc0fa074037817c0b96008003e41e20ec07002f01680a904001f00e006102c01540a00340104401f20f107003001680a904c82400c204101c00d0023f20f1074033c19a0c005a02c0120070030814008203801a00c0023f20f105a02640c205101a0046f00f805a02000fe06802c00e006e034,0x21ae212320141f891f261eb51e381dad1d081ccc1c4e1b821aea1a7919e11964192818aa181017ac173c16d8168f15c315051495142413ce13431307126f11a4111a10660ff50f360ec60e490dd90d350c690c060b7b0aa209ee097d090d0883081207d3074806f2065a05f605a004f904b0040b03c20351026b01b900e1007e0000)) else (if page < 37 then (0x3a01b00d005a022009e04701a001e5c0fe05a02b80e204101a00c004c00eb8830015c080037010407c03801800bc01d5502500a804501e40d003701800a4014008f907082f01700b40500244080034b803c00fe071034018409f1006802c014009104602200a003001000300115502500a804501e40d002f0148064015d00e106c03341920c205802881400920488228110048b803c01680790308134068029a483001680a803c8184092034014d242000f905a02a014006803081240700340148047c41c00c906002d012207f03e81840a004f01c00d0060020f107683801800b403c81a40c205002080d00614807883201680af04882200d005802801240680100045201e20d105a02440d00580280124068008aa80b404500a404a00a0035a0184082034010d201900b4058028012208803401840ae05001a4a015006d01c00c005202600450018008002080ec070030017d301980b403601840aa05002680d000bd80d8068033c1920c405a023c11008503881840a2034ec06783341920c704782140996807103480d0031b00c105a02a414009904402140e20500148086bf155029209003401840a004902080e005202400500229011806402d013006802c014009203801a0080032008b003e41d80e006082d010005802801340920340107c83a01c20c105e02d015209101a7c83c41820bc05c02440c202100cf883541a20c105c02d01220790308124068019f106883041700b404881f40f206102480d0042019b805a02c014809103c81a4092034b003f41f60f106883041700b404881e40c205c02c00d0041e20d506883041700b404881e00c204901a00a000be20ec07403801980c806082e016809e04e01840a004f02480d005202000c803000b5501c00cc06402280c2055028013c09a049012008003200c005002000be20e8070030416809103c01840920340140047e41e60d706a831812c056e8070830416809103800d00516006f83741920b405082440b005002480d0040011a403341900a404a023011008503401600920460045a025410a03400c8057c41d00b805b82d00e2068030814009204101a00829012807882d015008003881a00b005002481040680290107c83c4168071030814009204001b00d0060020e805c02dc16809101a00a2e210007e03e41d00d506082e016009104001f40f006c03081700b00500200082900f107603541a00b404881f40d006102e81600a004901a5c02000f105c02d012208003f81f40e206c034014008003601a00c3fc1f20f105b82d00e206102801240800340180083e41e20e905a01c40c205002480d004155015009804501a00b004901b80c005202000c8058014008a804c01a00b0038014809804001900b0022a013006802c012408a03801800a404001900400165011805402600d005801c00a4040019004001e920f907883a416808903881840a004901a008002200f8003c41dc0ec06a83401900b405402200e206803081400920340100046000c105d82e016e0b00207882d01200710308140092034f907a03c41ae0d505c02dc0f11006402d015009003401600a004901a00c0041aa0cd06282d010c034,0x23f223822304227921ec217c2125208d200d1f5c1ef81e871de21d241c8d1bdb1b501af71abb1a2319bf195b18dd182c17c9178d16f61642159014eb147b140b137412d0126011a110fd0ff10f090e720e1c0db90d140c6f0c260b820ac30a2c09d608d60817073e069a061d055c04d2042e039602e401fe01a7014400e100490000) else (if page < 38 then (0x1fa0d506482d012204c01a5c4168091047821c0e206c02d00d006002400f007001c00ce006482dc1680b0057028013208804282000f206802800e4068026008d0019e0c005a02b812208003c81c00700340180083c01c007f03881b00c205c028013c060019a403f419e0c805a02440d006102b81400920348003c41d00b404881c00c205102480d2000f107403401680b003801300696008003f41f20e807002e016808002c014009e04d02480d00410007e83e41d80e005a020009a04902080e006803000c804401c008f107003441900b4048815c0aa05001a0080011e00c805b82d01600ae0500264110079030814008003400c004401da00b4057824411808802700d0021fa0f107402d012207003780d005ffe0fd06e833417e0b7049022ac00ff074038019e0b404881c00920340105201e20e905a02a40d0061028012408c0349703fc1e20ef05a010406e034014803ac014807883801a00c806002d012208003e81600a004601c00d0060020c105a02bc14007e03e0100069e20c905a00e406e034014c001e20ee06802d016007002600d25006801c00dc05e0290120023e41ea0d505a01f00697807c02d00fe068030816007003701a55407c02d015008a04001fc0d005801b80d00600290050022aa032418e08a027811c0154c07e033016806102781340880340066082d81680a9050026411e08803881400680180026403041680a004c822010007103701840a004601a0023c018008003881b80d004101c00a404c0200046082d81680a9050026411e08804302140e205001b80a403168091047821c0e206f01a7e83041680a003f010006802ea4032016806802c014009a04901a002000bdc0c105a02a412208703881bc09e034ee06f034019e08e027012408e007f004001c40d006102680c00400110070022d01600af055029811c07103780d005d6e0b405782a812207103780d001f680b0055029811c06f02080fc06800ff907803241680a904c818409204101a0082500b405702a00de06801a00c00520240078022aa05201f20d906402d013206803081600a004901a00280119a0b4050024411006f01a004001ff20ec06082d00c205d02680d3c41dc0e806682440e1600a003fc1fa0f407002d010006102c01540a004c02080e00680300106b02d00fe06102f80d3c419a0a004882381116809104780d001f2805a02a00d003801a00c005200f0047f83e41820b805a0280122088027810006800faa80470078028009820b4050026411006102c81240694806402d0148099046022010a0680280118068008cf06482d0150099047021c06802f013fc83c41d80d006782bc122070d005a024411008602780d001ffe0f907983c41780b404f02700f8034ec06d834016808c0248114068005f806402d010007f03401600a004401c00dc068008e0066032418a0b404001f40bc04f01a0080019680b005782a814c08e02080fc06802e,0x214120eb202c1f471ea21e181d801d021c911bc51aec1a55197d190d189d183a17af172416a615c0155d15071496143213e9136b12aa125111d3112f107e0fe70f290ed30e700de50d680cf80c6e0bf10b810b040a7a09e2092108b1084e0805071f06d6068d065105d3053c04fd048d03e8036b030802a5022801b80114007d0000) else (0xe006703241680b0054028012207103081780ae055028013c09a03801b80d00600160027c83d01b20c905a02440e206101b80d004160070032416809104282000e206102a814006802000cfc83a016808803880d0063f20f406482e01680910388184069e00e807003601920b405802440fe07d03881840a004801a00c0040019f906c832416809804001fc0c205001c00d004001900458413005501c00800320160047c83d01920b404881c40c203901a7402e01680a004400d0050010f407603981c80b805a02c010e0810388184080034ff07c83d01d00c105c02dc0f160070034019a0c405a023010007103081540a00340100067e41e80c905a01c40a2034d005a024411808803080d0042019e806c033c19a0c905a0244090034f907402d012204101c80d0033fe0f907a03a81d00e407083601840a203c7a03a01ca0d806803341920b402400d3e41e80e906482d00695502220ae05402280d003701800bc0520110050022020f9074832416807f03080d31b82d00fe07d03d80d003c01cf007003241680b005002440fe07d01a00c00210007c83d01d20c905a01fc069820b405080d0042011b401a00a4013de0ec06783341920b405802440e206102880d3fc1fa0f407602f014209e04e026012408a03e0082d013209101a5c41c00c005a027810007902b81400680300106402d013209101a4a41e00c004001c40d005002080e0060020,0x10440f2b0ea10def0d990d290c440b930b2f0abf0a5c09b809550896084007d0076006fd067305f605ad050604a2043c03a5034102f802c90232018e015f00c7008b0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2465 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7731+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7731 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7731 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7731 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7731 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7731 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7731 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7731 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7731 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7731 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7731 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7731 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7731 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7731 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7731 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7731 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7731 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7731 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7731 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7731 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7731 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7731 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7731 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7731 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7731 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7731 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7731 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7731 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7731 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7731 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7731 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7731 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7731 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7731 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7731 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7731 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7731 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7731 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7731 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 33, refAt (2432+i.val) < 7731 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2465) : refAt (i) < 7731 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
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
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
          · by_cases hp27_28 : i < 1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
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
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7731, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2465) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7731, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2465
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73c8239c1f9c0e32071f038b81cac122a133b098381c6c08e6073500c9800dc03660041011980794186e01db056d81cfc20f612a5039e815b410a60f988239c1f9c0e32071f038b81cac122a133b098381c6c10ca057302b78159c0e7e12f7099b8104e254a0b9d039e40fd6267e1331038c81c7c0e2e072b048a84c6c260e071b0598832d40e2a042d02178074c00aa01e1039980fcc0fea09f1053582a24082501d3848a842c20217133f099c84cc426360719038f81c5c0e560915099d8430416620cb5038a811cc0216086501d380d3c073e0a7f026381c840e4a072f002a8074c214610b08085c11cc267e1339099884c6c0e32071f038b81cac122a133b098384c9c213a0727092e80b8403c2075703998042c1886072101d982f7c0bd605e5061381cf4040a0b3705ec8419c14a603f500a5813d6172a072e8085c1c9c24ba01e10399811cc267e1331038c81c7c0e2e072b048a84c1c263610c1084e82cc4196a0715027a82f7c0b4e0725008583ddc085a03f303fa827c414d60bbd0209c104c0e6206fd839a8064c006e025f03a54042e26721307099884cfc2636109d027a82f7c07660861039281c9c24ba01e1039981d5c08e60719038f81c5c0e560915086082cc4196a071503398066c0d5a010b03a381fcc1026083901f983c14062a0b87021a800c42536006f0090842120217133f084e84c6c09ea05a7037e82f7c0e4a04ef027480cfc068e0727092e807840e660473099881c640e3e07170395824542676130709938430416620cb5038a827c402160b4b0380c00a41d69010b838a81c6416620cb5038b827c40e56071f03fa81bec0e4e02e1092e842740216041f01f481cbc0fce076f05ea81cf41cee0bef03808035412660f9d069283fcc0e610c43823981cac0e320717038f8310c0ce606ad08174310e10c20473048a83ddc085a0a5301f9819340fea080d0408819ee1e9603188263c11cc03c20733099f84ce42662131b038c81c7c0e2e072b048a84cec260e10c1084e82cc4196a071501d380d3c073e0bcd053f81c840e4a072f02638428c1eee042d052980fcc0cf6066903fa827c414d60bbd039881cd40326003703a5c06cc0def018b00c78305a098f072b038f80b4405ae073f039e815b410f204c707cc40786267e131b084e81cac0e3e074b037b8078405a202e1016b8169c0e7e0727039e815940ada086501a782ee610f20b9d01f1816f41bc506f783a581d5c08e6133f099c84cc426360719038f81c5c0e560915099d84c1c264e10c10598832d40e2a06f7043280e9c069e039f039081c9414fe072f03f38428c085a10b1055bc0694032e1083084081db413e201450483429fe069e0865048a830e40ce6126e837bc1d2c0eae133f099c84cc426360719038f81c5c0e560915099d84c9c213a0727053f81bdc07460bdf03908176c0bd605e5039f8309c0e7a020503f282f64234a0239086241bde0e32071f038b81cac122a1307098d843040e4a03b3043081bdc24de04f5055b41bde10c208170393811cc0e32071f038b81cac122a13070598832d40e2a0673037b830e4068e1079061081fd413e20c3d05d781c8c161b00f1064142ade213a131b02d381c9c08e610c100cb81c640e3e0717039582454260e0b31065a81c541eee126f054e84c741146033f08408310c211d0a7f83a581d5c08e6131b08608065c267e1339099881c640e3e071703958245426761307099382cc4196a0715039781f9c0eb60a7f07828009c23be0145001f429fe0e5e01a5098d8430414fe00f100798052c174e013d001881d8c0f42072501d1801ec0e410a7f8397806940e4e131b08608427423ce0a7f039e805140bca0ba705ef844320eb70ad1007b810b20eaf0473099f84ce42662131b038c81c7c0e2e072b048a84cec264e10c1084e82cc4196a071508078414416020f77021681c84205e104d043080e8c067e04f5039382a7417ee072502d380b840e5e0dc104f78228c15a20813041c81d6c0eae031505c382c8c05da0731074f83f640ade10b3039f8057e02be0dcc83a5c4c6c21820197099f84ce426620719038f81c5c0e560915098384c9c16620cb5038a82c34201e1051058081c8410c203a7054e81c9c0e5e02e100d283bdc11d2074b0568807941e0a09f105a68204c24520ab68586c4c6c21820197099f84ce426620719038f81c5c0e560915099d84c1c264e109d058681cd41772086501da80e7c179a0725001b8010403ca0c05039e821e4186a02d1017081cfc0aca056d05ce816dc0b7a03e301a280cf426110c35839e8065c11d201d50397841ec18690b0d898d84304032e133f099c84cc40e32071f038b81cac122a133b098384c9c213a0b31065a81c54161a072701d380e7c179a07210392815bc0e7e02d1060481d14004e09ef001f8104403ca0083047483d0c217d0c0980cb84c1c0e320b31065a81c5c0e2a0f0504f8800c426810b0d898d84304032e1339099881c640e3e071703958245426761307099382cc4196a0715017083024174e003f001383c1413e20031099e81c9403d6039f01d1803a40e42079f05864302605c2131b08608065c26620719038f81c5c0e560915099d84c9c046601e500788301411d201d500eb84cf40e7a072f083d81fd42542112b0236822fc0822073f02d982cec037201c102f1803a40e620ff3063242ee6032e072705dc81cf405c2130709a18009c181201e509508406403ad134380cb84c1c0e320b31065a81c5c0e2a0f0504f8800cc26831055099e44cfe26721331098d81c640e3e07170395824542676130709938430416620cb5038a812e4095e04a7025a81ccc0e6a1341099f81c94073e03a3039381c8405c20bb9098684cd40e7a073f095084166174e1059060444a8603ca00f1047484a82268304a7039a812bc0e6604b5038c81c7c0e2e072b048a82cc4196a0715092e83c1c00aa0727043280e9c073e0c39053181c840e4a072f0986800dc0fce134103a38009c0f02010503b7835e423bd13418398806cc2681) (ReplayFast.packedGroup 2 0x71703958245410ca107b00d484a94034a073d04278214c10aa08bd048881ccc12ae08b3057a80f8c149e07f50419821b405ce0dea808ec1cd403660725098381c6c006e0049002a83c1c0e5e0721098681c640e3e071703958245416620cb5038a8020c028a018f00c58046c023a09ef0782810c41cd2076f0568801ec027a0b8f0865841ec167a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d7039f8131c05ae01dd077a8090403ea072301158062c078e0219008d830fc05ce09ee8263c15b40aca072b038f82ee40e790431898381c6c00aa0f07092e81c640e3e) (ReplayFast.packedGroup 0 0x11d808e8010c0862))))
def a0 : List (Nat × Nat) := [(133,0xf907a03841920b404881c40c2034), (142,0xaa810007c83dc1e80f007403801b00d606603241820b605a02c01500a004c024411407603881b00c205e02c015c0a004f026812008003801a00c004201900b0040014008), (175,0x14106701fc0e2061028013c08c00e), (233,0xe806c03401920c205802881400920488228090010), (240,0x1f20f406482d01220710308154068020), (506,0x1f20f707a03401920b40580280122071030812006e034), (521,0x7c83c81cc0c206082d014407c030817409a034), (569,0xf907b83c01d00e006c03241820b404881c40c2050027813409003801b80d0040008), (634,0x14c078033016807d0308110068011), (829,0x1d00d005802a414c0a00488238110028), (891,0x1ac09803b01840bc05802b8118070037010006402c005), (894,0xf706b02d0130061027811807003701a0080032005), (896,0x2d013809804a8210032005), (941,0x1d00d8068032416808802a813408a034), (1343,0x7403841b00cd06483081820a20490244114061), (1371,0xaa80cc064831413008a03601840aa05002680e006e02000c8044014008), (1414,0x8c830010004101b80bc040019), (1540,0x70032416809104001c40c205502800e006e0340100064010004), (1562,0x2c00f907a03801820b404001f00c205502800d0040019), (2092,0xaa811804c015c0aa0380100064014008), (2463,0xf907a03641920b404881c40c2034), (2465,0x70032416809104001c40c205702a81400700340100064010004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb5038a81d5c0d061217038683e2421ba096704b6820e40e460faf0405827c41a9e0fbb039741d5e02de109d00cc83f6c0cd206fd038c81c7c0e42072b038b845741212085f01d381c6c05ba100f0598832d40e2a0ce30114839b415ce073d03d781ea40e5e087902f38328c0e66074b009a804e400820baf0782827c40eba07630018820e40e4a102701be80d5c225e127c83a5c1ccc0e5e0817038c81c7c0e42072b038b824241fb6071b080782cc4196a071508a1804ac0aca00fd007f8012c1e0a09f100878380410720a430398841e4134e0825049041bf60466023b02b2415ae0e32071f039081cac0e2e0909042f80e9c265e059101f08212c10a20e0901be8269c0ad603168334c1c8410be03a707ed81c6c1662072b038c81c5c0e3e125d002b801541df6090909978164407c20b3f0425821441c12037d05728269c0ad7129b0629410c60e4a02dd084e805bc260e071b00cd8403c0e320b31065a81c540f7a04c7043280e7c0862125d078380154009a005104a281cf40fca056b08838338c0bda121b072e415ae10ca072501cf825140e7a07e503de80b74213a016f098381c6c0336100f036181af41e6a023b012080aa40256056902b580f040e7e0db30131415ae0e32071f039581c5c1212039f043282cc4196a0715059f80f9c0b22084b042880dfc134e035f06fb81cc204c7073d03f281c94077e09c101e183f5c0426028906928098c0535056983d681f2c192603e7039f80efc1b660fd68263c1ef405ba109d00b781c6c0336100f039384974098e0565011d804ec24d600e903d383cd2098f07bd016e808cc010600f1007481e9c1e6a0abe8218c1ef4213a016f098381c6c0336100f038c82cc4196a071504328131c2286012b02b2808cc0106043109088159e21e208d28218c1ef405ba043082b2c403c2492071a8263c1ef405ba016f038d8066c201e07190598832d40e2a023b009a804dc008210230218c1b0c0d420aed081b82b9a07eb100f038d81c6416620cb5038b81c540e421215090880ed600620f0480c6c4c1c0e3607190598832d40e2e07150783801541e7e0b43040b8440a00931307038d821940e320b31065a81cac0e2e071f038a842742636091500c68042c26621339099f84cec009203a701da80e7c179a07210392810c424ba0f07002a83dd407ea0b4305a282a5c25360f4303fa81c8c07c600a7095f82b5a031b0719038f81c5c0e560915098d84274260e071b043281ce408ea05ed07648151412fe073d042a822dc1162072f099280634201e019b026380b340e7e0ab5058e8293c0e62072502d282f3423de04af0253812d40e660735053c800dc20a9018d898d81ce410ca047502f68151410aa090b038c81c7c0e2e072b048a84274031a031502b282f34085e0ea7044f8159c101a044f074f415960e720475098d8063410ca05ed02a2821540e32071f038b81cac122a0311082e80c540aca1307038d84c9412fe072f048583bf4116208b7076481cf4130e109d0598832d40e2a04b902578129c0e660ac9039a81d1c0fe60f050019819a40b4a0ea70527815a40ad6073f039280b34036a0a8f016483534193202b28334c4a6c0e7205ed048583bf410ca0545042384c1c0e360719038f847bc074e039f01eb801040e42072500f2802941cea0a79057b81cc4160a0991039181cfc0f620bc080c6c1594260e071b038c81c7c0e2e072b048a81ce408ea131b0432817b40a8a0855099283b240e7a10ab04bf81cbc109e07af084e82cc4196a07150828805b40eda0669025c812bc094e073300c68169423de03a701cf81c840e4a07bb084184204156e09f100258290c185601f58411841e2031b07350397805b420a2073902a2822c4116e071b039581c7c1d4e0a4f02b4815ac0e7e0725016682cd4036a0037072b8079403ea018d00bb8011a0cd307390432817b412fe072f00b681594260e071b038c81c7c0e2e072b048a811d426360545042a84c94116208b7076481cf4213a0bcd021683a9c149e0567056881cfc0e6a02cd00c98395a0acb131b039c8219408ea05ed02a28215412160719038f81c5c0e560915084e812d4069e10fb058783ddc179a0669045182034089e0ea702b383b0a098f1307038d81c640e3e07170395824540e720475098d821940bda0545042a84c941d92073d08558213c0f5e097f09798131c0ce610fa8263c1c6c0336100f039781c6416620cb5038b81c5403aa0f4100f283c1413e204c702578129c0846073307ac81cd2098f131b084e81c6c0b420bdf08f78273c0e490431838c81c7c0e2e072b048a84c6c260e071b0598832d40e2a010b00f084c9c26621339099f84cec0092073301d380e7c0e4207250986810c40e62047300cd808141e86121508378079c0062003704f781cd4081a02e902b7838cc0e7e072f0168842a414f50473838c81c7c0e2e072b048a810b414d610408218c1c6c0e320b31065a81cac0e2e071f038a810c4085a042f01f984b2c0fea09f1054481bf208630721098684cec0e3607190598832d40e2e071500cd808141e8612150041804dc00620037001f827bc1e0a0735020881d4c0e9a056f021a804c40e7e03e90168844a40e5d0049899c80e9c0e42130d01cf81c942636109d099f82f340e32071f038b81cac122a133b099884c9c260e071b0598832d40e2a04750233811b40e62072f03f38012408e6019b01028485420de0037061b8104e0e6a011d82b781cfa00930467039884ce4073e072501d381c842636109d099f82f340e32071f038b81cac122a133b099884c9c260e071b0598832d40e2a0049020981cd4023a0037012f806cc1e86010d07994104e260e071b002a83c1c08da072f03f38119c0e620475043281cac0e3e057302b78159c0e7e12f709898104a023b1307038d8012400aa0f07092e811b40e5e07e7023381cc408ea133901d381c84261a039f039284c6c213a133f05e680ed40e32071f038b81cac122a133b099884c9c10ca0b31065a81c540e6a0037012f806cc0239) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68303e181edc2022072302c38166c0a160ae701b980df4174a035706e0827bc0e4a081300188010403ca01350870804ac1672010f008c81cd40e6209a7023480cf403ae0eb3053b40dce0e46072b038c81c5c0e3e0841041c80dcc0fea12bf095941a0e02de109d00cc83f6c0cd206fd038c81c7c0e42072b038b845741212085f01d380b741662) (ReplayFast.packedGroup 1 0x10471131073c41d5e01e2013b02b241a0e1fb6071b03908066405ba109d00b78403c0e320b31065a81cac0e2e071f038a80e9c10be066908ae824240dfa))))
def a1 : List (Nat × Nat) := [(36,0x7c83d01920c105a02440c2034), (142,0x1f20f706b82d00fc034), (198,0x1a00b405802441100610248114068021), (250,0x3501680a104c02540aa019), (305,0xbe03f81f80f9078030417e0b404001fc0f207102d014007803601a00c003c01c), (441,0x1d20b405802a414a09103881bc06802e), (474,0xaa803700c805c014004), (506,0x5a02a013006802c012408a03801b80d0060020), (521,0x1f20f705a01f80ac034), (536,0x7c82d012207903881a00c204901c00d8068029), (569,0x1d00d806a834019e0c905a0244090034), (611,0x7c830016809803c81c40d006102480e0068029), (690,0xa404601900b404c01a00b005002480e0068020), (691,0xaa812805401a008e0380148028010004), (692,0x2c00e006082e016e0b4058028010007d03081600a004001e80d003c01c), (693,0x3e41820bf05a028012207902000d0050010), (820,0x7c830416807903080d0050021), (833,0x3e41820b403c81c40d006102480e0068028), (894,0x5c41900b404c01a00b005002480e0068020), (933,0x2900ec06a03201680b004881a00b0050026012407003401800a004000c), (939,0x5041900b404c01a00b005002480e0068020), (1041,0xa483c416807c03c81c40c204101f80dc068019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34b08d081bac135a03bf07b68272c104106a180eb8244c03820e86834dc1cb4201e0209059884c0c1df6017100cc804ac0e320cb5038b81c54165e1199046a804440e5e0733039a8385c16e601bd065c8075a08df109d039680664041200730134809ac018e071b0981845740e7200db027f802ec0e4a0b31077d805c4201e07bb027b804cc229e012b00f1801dc0bda0867038c832d40e2e07150601815140e620b2f08cc823540222072f039981cd408de04b302bb8239a09ff072d059883bec02e207bb080781c64196a071503d7822ec1172072f08fe81cf201b70073005d81c94213a00c7038d81cb416621303077d805c4201e020903dd813dc0266114f00cc804ac228601e308ff845740e72026b0816801dc0e320cb5038b81c5421fe050b035281aa409fe115100eb841ec0d72114d039983224233a118c8039c01dc213a072d010480664201e07190598832d40e2a00db098180eac1df6115d03dd805c40e72086702f6813dc010200a30099804ac0d7a1195028581a840d5207230039801f40f1e078107828000c021e00a1039881a6c180608bd842980f9200e7073908ca81c8c0a160717039581c7c0e32092b02f68219c16620efb01d583a4c00e6005b062281c94109e084b04b48300c19ea096e835ec2cc41df607bb038c832d40e2a113d02b3413fe213a130308ae81ce40bda0867039682cc41df6017100cc843fc0a16104707648151403aa073d045d8391209ef109d0981845740e72072d059883bec02e20199038c832d40e2e0715090183f04239500db803b842740e5a020900cc8403c1662071b006d83bec22ba07bb00b881ce40bda036b0901847cc23da050b048540dae0e5a004b00998159201b7071b003b842740e5a020900cc8403c0e320b31065a81cac0e2e071f038a8219401b6036b016e809dc05aa02cf039c81cf40e7e0879045c8131c208e054b0634849840a260519082981c8c03da01370482841ec24e20de301d3848ea098f058d027b813fc1a7d036b806d801dc098e07bd03dd81ec40e72072302f681af406d60731023584a340a4602ed048582154133e0b91027b8354c100a09c101de822ce00ce0ec081b5c036c098e07bb03de81ce40f620723035e801dc0bda07b9043281c6c213a072d010480664201e07190598832d40e2e071501b583bf40a42073f00dc822cc117a01ed009a804dc03ae00410469811dc069e076301f0827bc10a2097c845ec1cb4201e07190598832d40e2e071508a1804ac0aca0b2f08cc8043c03ca072f039983c1403ae0817045d83f3a1167073f039c817b410ca071b084e81cb40412100f038c82cc4196a0717038a81674073e07250127822cc24c20b2f0978422ce026a013701628010411a602b3805480aca06d700db026381eec0f7a073903d881c8c0d7a007702f682194213a072d010480664201e08b3009b80dac11a6059d01cf8152c0e4a084708658291a1167073903968403c0e320b31065a81c5c0e2a1261059784b5206d70723039c821940e36020900cc8403c0e320b31065a81c5c0e2a0135009b8010411a6076304f783c1405ce036b05d78267c0e66124102a341af600ee05ed084e81cb404120199080782cc40e560719038b81c7c0d7a050b048480e9c24c6119300f681cc403ae0e3d00dc81ae40e6a073f035fc14840ca3056f08eb4131e213a072d01048066401b606fd003b821941662072b038c81c5c0e3e04c702188208c0d860651048480e9c0d420ce3073682b9c0e7a072f035f82514068a033d079b81fd4257e12b90451c3e440e61082383968403c0e320b31065a81c5c0e2a0c1f01fa823aa098f00db038d801dc213a072d010480664201e07190598832d40e2a073902f68131c10a608bb045c81cbc0e7a082300208159403da0137059281af420450823803b82194213a072d010480664201e01e5004182c940d7a06df01a78471407c504c7803b81ce40bda00db0432842740e5a020900cc8403c0e320b31065a81c54098e0083009a8450c0256126102a28142c155205668263c01dc0e7205ed006d81c6c213a072d010480664201e07190598832d40e2a004102b2807b4026e1023035e8142c248e0f6503974036e00ee0865038d842740e5a020900cc8403c0e320b31065a81cac0e2e071f038a805bc02d2017100b98058c0e72072f0398817b4102e08bb055784a3425e60547058381cfc0e46058d02cd816740a1604ff077e81454059e07b1093882a4c010600a7007980afc0082003f02638208c01b600e30070836ac167e09cb043980cf41042077b021b83f5c0882002508ea4208e0332071b0807800fc0082073f016781c8c0e320b31065a81c5417620f0505d7800a40e660d8f023f828b40e6904c7839181ec410ca07190598832d40e560717038f81c54154a097b05d881f3c13de073d078880cf4178d0077884e81cb404120199080781c6416620cb5039581c5c0e3e0715039380b7c205a125d03dc8131c0e720823038d8228c10d2007700b4805c408f20163039781cc41176128d039184be403d600f10079803d400821271035e8142c121212e1095183f1c236a0efd05d8827ba00ef109d03968066404120727016f840b4104608a3026381ce40f72125d03ab8479c01d2073d03d681e7c117205e3003b807b424d606bd00ea8462420f60bdb0399401de0e72086903968403c0aca1261004182a2c0a1600768451c1c9c0f72125d03968403c0e320b31065a81c541df6017103ab803a40f3e07a509258006c009605648411c131c0e72072703dc84974205a02df084e81cb404120199080781c6416620cb5039581c5c0e3e0715098183bec203e11830810843fc230e119508a8803bc20f611e70074825340e7a07ad0552822e40bc60a3f07cc4131e0e4e125d0816842740e5a0209026384c0c22b9068380cc80b74213a016f080781cac0e320717038f83f6c0e42071b034181c9c0f82125d08ae81bf410c2090903ab8479c01d2094d039e81e9c1dc6022f090b8178c22160f7309308208c0e49) (ReplayFast.packedGroup 2 0x7150039847bc205a00c7005d809a404d6071b039284c0c1df6115d03dd805c40e7204f70433817b403c600810099848242286012b08a78036c09fe046f02c38166c0d36073101a581cbc1b32124707c183c120697109d0981845740e720867039682cc41df6017100cc8325c0e7e06a5038280d2a0d4b09130350810640e69034b823181c640e2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73f01e181c8c262a07cb03c382a9c049a010d07f4847440e620a15039c8219c08c60da48135c154401b704810249401ce00ee109d0396808240332100f038c82cc4196a) (ReplayFast.packedGroup 0 0x49b))))
def a2 : List (Nat × Nat) := [(57,0x3e416807903080d0052020), (59,0x3e41800b403c8184068029), (109,0x7a03cc1b80db06c0354188054), (294,0x63708003f81f80f607403601a40cd063030417e0b705a02b812c08003e81e40e8068030814009204701d80d0060024010807803800c), (309,0x7c83cc1b80db06c0354188054), (345,0x2fc0fe04001fc0ec06e02f00dc04e017), (437,0x2220c805a02600d005802800e0068020), (611,0x1fe0fd07c83c41d20c205e02880f8079), (808,0x10007f83e41dc0de06b830415e07e), (833,0x1f20b403c81c40d006102480e0068028), (848,0x5801ec0e006c031816809604001fc0c20580280124068020), (850,0xb003d81c00d806782d012c08003f81840b0050024811c068020), (862,0x9402d0150090034014008e03801a00a4040008), (863,0x10007f83e41e20de06b830415e07e), (1041,0xc805a02a013006802c014007003701a00c0052020), (1105,0x57e06682d015208e0440138068010), (1113,0x39816c0a8053821806e029), (1118,0x4001da0c105f02e0160040)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1279009b804ac0de212610364846fc00ee05ed00898219400ae125d04a282cfc07c2073d04298214410e607e508e1825f40626022f0398827bc10660efd04e4800c41672054d06f583acc0e6a059b05e54019600ee05ed0598801cc0042071b002a83bec10ca0057006384974213a072d01048403c0e320cb5039581c5c0e3e0715003282514167e03e1039e8214c10a2123f079f8151c12fa0313048483bf413de129b01c481c8c0f62119108724019600ee05ed008982cc400e60021038d801541df6086500288013400ae00c7092e842740e5a020900cc8403c0b3a058901d380e7c25e6024d013081cfc00ca0f650601815140e5e0731023b84984254a0db48032c1c940e5a0199010481c6c018e0b31077d84bcc04c2073f012781cf410ca100f039481c740e2a0853042a822ec07c6072f013b804dc04fe02a5055f8234c04ea0fe700328090c195d0277859883bec0e5a12f3080781c64196a0717038a8450c0256126105978313c01f2090b04be80c4c0e6207330782820cc08a2044f059c81d940e6a0265875982dca04c3072d080781c6416620cb5038b81c5404c20853045d8268c0e5e0723058f804dc24c20b2f055a81cc204c30865080781c6416620cb5038b81c540a8a0da3093083f8c0e45024d8598801cc0042071b002a83bec00ee05ed084e81cb40b3a12f301d38044c10ca0057092e808240332100f038c832d40e2e0715045c83b241eca0c03023b849840e5e073100f6804dc254a01dd0938806e425790113803b82cc400e60021038d801541df60865002b849740e56071f016e809dc05aa02cf039c81cf40e7e0879045c8251416ca04c702c7834e40a9500218039801dc213a0b31098180eac1df60021016e80b540e720b63039e400861662109d098183bec00ee03ab00398044c0272002108f0817b4049a050b08c7409360e3a071f003982cc4213a1303077d8014c24ba007701a680084135a09cb0711827cc13b609e9043380eac16be073d02f682cfc022602a50162804dc009e07bb039680824201e0719065a81c5c0e2a1279093481c9404d2026505ab80f0c0e7e1315008bc394c056d00218089804cc026e023b05988427426060efb03dd801cc0042007701a6849740e5a0209080781ce419c60c5d057381cf40f4607a905a98007410b6085f09554044e1662109d098183bec0f760073001081cb404120199080781c64196a072b038b81c7c0e2a0261012681c940176032503998044c12561279083b802040696072f008b81ce419c612d1023740d2e0256076d05e284a5400390117838e81c7c00e60b31084e84c0c1df60053092e801dc069a09ad04e58388c13e609db04f4821441096085302f682bc410ce11e1038a81c5c0e320cb503968403c0f760209001080984049a072503958044c1256127900408079c064a073300cc804ac228603ab039780ffc1d960117023183c1413e2010f03b080d2c0e610463839a82cc41df60719065a81cac0e2e071f038a81d140e8e09ef07f68201410060801091880c6c0e620f7d067081c8a0637046306058151a022f072d0807806642286072f01ff804ac0e320b31065a81c5c0e2a010d008b82ce40e6209ef07828118c1242080107e783ef420f60b1a8089c0c940e66109d03968082400e60b31098183bec00420261012681c940176100f00cc804ac228607bb002a801dc069a03ab092e81c64196a072b038b81c7c0e2a0bb5077980ccc0e6a031b0888826d4021a025303fa827c40e5e073101918044c24f21077013e809d41f16046f04d6822ec08c60851043984a1c1041046f83dd801cc00420077084e81cb4041207390671831740e7a07af05f14044e0e52072b038f80c940e66007305988427426060efb002a801dc0756034d05da81c5c0e32072d01048008404c20333018d81fd40646071d00278014c136a0e2304fa8277413d609df04f38278413c6074103a181c54196a09f103b4839a4049a0725077981cd404a6100f00cc804ac022600bb03dd8497421fe085f05a981cf408de0739067181f9404820285078a809d41fae0b4703e581e2c1425046f84d68212c23810325884e81cb404120073059884c0c1df600210130809340e4a100f00cc804ac2286004f002a801dc069a03ab092e81c64196a072b038b81c7c0e3a0715007b83714233a11dd007f81cbc1e0a09f1074081cc40e6a0761019b80c941c4209db04f480d2c21fe092b042f820e4249a0b5306fe81ce4135a0463073e8377a069700bb059883bec009e005303dd800840e320cb5038b81c5424f20081014f800740f5207a501a58478410ce0b5f045d8118c192e073d089d84c540e7d034b83dd81c6416620cb5038b81c5421920738819bc0cd40ff203368130c42740e5a0199080781c6416620cb5038a84aa2049b109d003982cc426060efb001081cb4201e020908a78066402561143002a801dc069a03ab092e81c64196a072b038b81c7c0e2a0b13019a80cdc125607f90888827c41b8a0103013080efc076e024c8130c2cc41df6109d039680824201e0719065a81c54167e058502f68179c07260739039e802ec2121024d838e81c7c00e60b31084e84c0c1df60053003b80d3407560055019b826d41c4609f304ed827a40e660335039581c5c0e3207f903fa8201c0e5e004f03dd8008424ba072d01048398c0ef604bf07eb809340926047d0441822040e6a08d1008681cc4127e0463039c80d2c0b0a026102b882cfc0e7e03c300da83fbc042a08d881a5c1ce400e60b31084e84c0c1df60055003b80eac069a0335039581c5c0e32071f019b81fe40fea080704958013c00a607bb0010849740e5a020901a5817740bce073f074481cf4036a0fef010a84c5418f9034b839c80eac16ae10c702d481cfc1282089b06c4409361662109d098183bec0e2a0719065a81c5c00e60055003b80eac069a0335019b81fe413e20769039581c7c0fea080707348013c00a607bb0010849740e5a020902c08162c1f16058d02ab8122416ae0b3f0863809340e79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58901268214c10aa08bb045c80f8c12fa0313039781cf413de083300d48313c00620b3900ee81ccc1d660735038482dca049b05ed059883bec10ca072b02a683bf4045e07e703f281cbc0e7a0b3b040b8110c0986105701894090e00ca109d03968403c0412016f00cc81c540e2e07190598832d400e60021038d801541df600c7021881b0c0f7a) (ReplayFast.packedGroup 0 0x90e026e11430095849840dda06f10121816740b1e))))
def a3 : List (Nat × Nat) := [(16,0x3e416809903c8184068029), (50,0x7c83c41680790380184068029), (137,0x3e416808103c8184068029), (139,0x17e0be03f81f808003f81f40f407603a018407c021), (289,0xaa81700b004a42000f907883801900c105b02d01600a004c024411408003c81c40d006102c014009204001b80d006002900c8040014008), (304,0x2000ff07883a01900c105a02a014009103801a00b005002000e0068029), (306,0x3d81bc0d706a831816c09e04c02180ac016), (397,0x2000f207883b01c80cf06682c010e070), (411,0x3601700a004c825810a018), (421,0xaa8148088032012006802c014009a0490180044014008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81108a440b2600420721016281ce40a1601130431801940e4e125d081680b7c1fb6071b084e81cb40332100f038c82cc4196a072b038b81c7c0e2a075704a680b540e7a0267054582cac24c20909016440b5600ca072708168497405be109d0396800841fb6019903ab825340e4202c5039c8142c10c6071b080781c6416620cb5039581c5c0e3e071508f383d1c0f660efb03918242424c602c987b9804d40e4a094907c6841aa058b00650393840b40042109d0396807fc0d050113803281c9c205a02df001081c84213a072d080782cc40e560719038b81c7c022610e303978099c0f9e02a50484819f418a902a5877d809de0f7e0e828133c00840e4210e303978218c00ca0727092e840b405be109d03968403c1662073d045c82a2c08ee04ed077d827540f7e11e3082483a0a0227002103908218c00ca0727092e840b405be0fdb038d842740e5a0199080781c6416620cb5039581c5c0e3e071500898167c0b1e03a303928099c0e7a08b905458300c0a960731077e83f540e7e0c69051f81c8c1d5207b306418034c03d600f1007a803bc14d211f704a482ec421720735001c827bc170e081104ce4099e00420721008980e8c0e4a0065039384974205a0fdb038d842740e5a100f038c82cc4196a072b038b81c7c0e2a024d04848099c1596072f06ad840541e0a01e5013ac00c412910267839384974205a02df038d81cb4033207bf07a3832540eae072f093283d920227002103908218c00ca0727092e83f6c0e36109d039681c6416620cb5039581c5c0e3e071500898093412120f8904b384cbc109e0839039183d1c0a8a09f1007784472049b002103908218c00ca0727092e840b41fb6071b084e81cb40332100f059883bec0f7e0f470593803bc0e5e10b908c281cc20227002103908218c00ca0727081680b7c1fb6071b084e81cb4201e072b038c81c5c0e3e073d045c8300c0e620113048483d9412ce132f039781c8c0f7e000b09764044e00420721043181cf411720c030398801940e4e125d081680b7c1fb6071b084e81cb40332100f038c82cc4196a0717038a83bec0f7e0b1100f18012c01de01d700ea82eec25de003f0074844ac0376107b03be81f24231211f48032c00840e42109d039680e9c10be0065039c817b40a16026d01338044c049a02df016a846e202270b31084e81cb400ca073902f6800840e42050b01368044c1df60267042f80e9c201e0719065a81c5c0e2a10e3036f826840e5e094b04298212c0eda06cb06018152c12ca037b039883bf413de069101c2800141cca07228136c1ce416620171097983bea04cf00210390801940e72050b0821817b410be03a7084e81cb4201e07190598832d40e2e0715008983bec049a10e3036f80d0409e6072f04c3815141216076d04ac838ec109e0efd04b280dec13de069101c281c8c04c7000307324093616620113077d800840e420065039c8142c0bda085f01d3819a4213a072d00cc8403c0e320cb5038b81c5404c6096504f7809340e620c03045d822e40e5e073d0593840540352079907248099c1c99024d8126800840e420065039c8142c074e085f0131825941b8207fd038a81c5c0e320b31065a827bc02260efb02f6819a41fb6071b084e81cb40332100f039581c7c021e0db7000282b7403c6004b00998075c03aa0a690095806e4037a107b039a809b40e7e09d105a6815bc0e4a017b01e081ccc16ee05c907658290204c7024d001081c8400ca07390285817b410be0669084e81cb40332072b038c81c5c0e3e084f0420820e406e20c0302a581fd40e620efd04008098c0e460a3901c681cfc079201b900eb80b2404d30a3104e04098e16620113077d81c540e320cb5038b800840e42083904f881da4049a072b038f81fd4100e0065039c817b410be050b04278300c0e6203a701b8843640a96083b03c2819a41fb6071b084e81cb40332100f072081ed418f20db1088f81cd40e7e0733091882902049b0b31008983bec00420721003281ce40a1605ed042f80e9c0cd2109d039680664201e0719065a81cac0e2e071f038a843cc22e6096704b68213c10960839039281c8c1f5e036706018152c13e20731077e81da41b62000b039f8366c1cc90113801081c8400ca07390285817b410be03a7033483f6c0e36109d03968403c0e320b31065a81cac0e2e071f038a843d4121210f3042781e141072054507b28300c13e21241039781cc40ede123503994019600420721042f80e9c0cd20fdb038d842740e5a072b038c81c5c0e3e016f016e807fc22ba06830484840b4017e07250910834340b1a059102cd8142c0a0a1209003280d14067a034f04108044c15ce1027039e8338c0f6e0209839180dcc15a50113801083f6c0e36109d039680664201e072b038f808ec0482114300ea841ec00e6101504bb81cbc0e66081701ff809ac0926089104418342a00e7072b038c81c5c0e3e0e91039e4019600420721033484574074e0fdb038d842740e5a01ff0341802fc0e4a122102858164404d2102d016e805bc10be019904a282cfc07c210c7039e815ac078207ad07188338c0fca0cd7033e81cfc048202a9058a806b403ae01bf013140086213a072d00cc8403c0e320b31065a81cac0e2e071f038a8082400ee0073092e800840e3600c7002b801541df608650089801940e72016f03de810c4049a0945039e8389c19c60235011d8441c02560909034b809d4102e08130881409d616620efb080781c64196a072b038b81c7c0e2a09a7018b81cc42196010f08cf801f2049b0065039c81ef4213a072d00b7801dc16620073001081c6c00aa0efb04328015c018e125d010480664201e0719065a81c5c0e2a059702c780e9c220e0aed0624831740e7a072f03d7821e4167603e302db82b7c09a60d7d05268090e0e7e1035039140196022600770598801cc0042071b002a83bec10ca0057006384974213a072d010480664201e0719065a81c5c0e2a05ed0032805bc0f7a0431038681b0c237e127903648079c0485) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x949001f800c41e0a075303a6804f2059308bb07b24099e05920021039080b140e72050b00898218c00ca0727092e840b405be0fdb038d842740e5a0199039581c640e2e071f039e8099c11720b2b060183d9412120731039783dcc15c20725039983f540aae073f063483d7c147e072301a983aa41906082f0414848f4170e01eb02c482c8c14d2) (ReplayFast.packedGroup 0 0x68311c7006a81c8c0e7e0ac1029080c041722054a8192c03c40296))))
def a4 : List (Nat × Nat) := [(16,0x1f20b403c8184068029), (50,0x1f20c105a01e40c2034), (57,0x2000f407303901b80b404f02700f8034), (137,0x4001f20f107402d014007903801840a0034), (260,0xe905c02dc1680b0054824411007103780d005c028), (289,0x2e00fe07802d015c07903881a00a0034), (294,0x7c83c41d00e005a02400fa07903801840a0034), (305,0x2b812006e02800f805e0260088030010007), (307,0x8003e416807c03c81840a0034), (308,0x17e07f030417e0b404001fc0f206e02f00f806802e), (310,0x8003a01680700308144092034), (314,0x230098030812408203801b8064010007), (315,0x180090040018409a04101e00e0022008), (338,0xafc0c004802000c204d02080f0070008), (354,0x1f20b403c81c40c2034), (356,0x2000f10740334122070), (362,0x7c82d00fa07903401840a0034), (402,0xaa814106602600d806102e01600a004d02481040700370100064014008), (416,0x2000f907883a01680b005082440e004101f80dc06802e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x729039581c5c0e3e071d038a83c4c02ce01bb00d9806e4037a0735039f815bc079202c90397806a40fd201d504ca8015c00aa00510393810c40e46047d023a811ac0902054b077e804fc02a607b1024c812fc23de039f013081c9403f201fd002d8131c07c60b6502e681eb4051a029f015084252051b07e900d480a5c1fce07ed014680a2e05160cb08263c1c8c0f62072f01e580f3415ae0fd700a481e1c17f60150825fc1c8c260e071b002b801540e4e015303d88056410d2011309218299c167e05a503d680f041dfe0725014b80a8415ad0499802b821a41212094b01d380f2c24861009042582ac41d750153839581c640e2e071f03908242421ed015183918403c0e320b31065a81c541e0a0e810087800c400d20a07004b404fe0026015300a883c140ede00f904c0804fa0903073f0393810c40e461307038d8014400ae08690429822e40a62124301f1840f4155a05cf01d380f2c0e4a072107eb8016c0f6207cb03c380a341fce02a10646411f60e4e086904c381514132203e3042a80f2c0626097d023cc4a6c1d7503c9898381c6c0336016300b3806e40e7e01b3039a815bc1e26015904348044c0e56071f01e483014153211e90399806a40b4e072f02ad8154408e208bb075040f260fca01b9039f806cc0e6a056f00de806ec02c60159098381c6c0e560719038b81c7c24ba0057002a801440e4e03c9021881c8c08f203cb01e683f5c0f0e07b7023e8081409120721023a812020913072b038c81c5c0e3e02050390840bc09030909087c411f60e4607e500b184c1c0e36019b0807808bc046e023b011e8026c202601530868411e60e4e100f038c82cc4196a0717038a8252c167e072108f7808142351043181e38341a0793073f010b823b4066303c703914059e260e071b04348075c03ba0057002a841ec0352072f040b811c411760acb04be8426a02b31307038d817bc0bda05eb02f1817640e4e073d039f84c84049a01eb00ac81f0402ce016f01e480cc202cf043102f7817b40bc6073d02ec81cfc049a01eb0393849740bd6072d00b3811be215601d48198c1cc40862015902a1817b40e4e07c102f78178c0e7a05d9039f80934027600f100f584974260e071b0990817ac0e320b31065a81c5c0e2a100f04a4805bc07f6033100ea82b6c0e6a0725085580704006212db04f78107408c702e905ae411260e5a04af0224410c602b2054302f681c9c0f8205ef02f181cf40bb2073f0126807ac24ba1307038d84c840bd601a100cb8066c0e66072d00b38112424ce073080acc17bc0bda05e3039e817640e7e024d00f581c9c24ba05eb098381c6c02b20977039980fec0e6a04a302188066c0e5a04750855811cc088b10af0398410c602b20331039284c1c0e3605eb02f181cf40bb2073f02f681c9c24ba05ef0126807ac07f6073504bb81ccc01e21321039581c7c03aa0fd5083d842ac03520731039681cbc08d6100f04a48205c254608bb04e6800e41fee051b022082244088a12308198c17bc0bd61307038d817b40e4e125d02f181cf40bb2073f0126807ac12ee073301fd81cd40946013b007884c840aee0431039084c340f7203c90398811ac0892019b04a482654066210ab035284b6a08631307038d817ac0bc6073d02ec81cfc0bda0727092e817bc049a01eb01fd81cd40aee097703998128c01e2132104348044c0e560719038b81c7c121203a307b984c340f7203c90398811ac240a055102188066c089304730396410c60e360727092e80fec0e6a0977039981cac0e320717038f8075415b60041064a841ec03820331039782dd416e503fb80c98380a07930727092e84c1c0e3601b909338075c0336072c81e1c1c640e3e072b038b824240e7e11c70552803641d360357016ac21041072090101c6409360e4e125d098381c6c2642094d08f3803540f720725039080e8c2441015982f681c9c24ba1307038d84c840bb2073f02f181cf40bd605ef043481c6416620cb5039481c5c0e3a0715023c805640e42130d03dc82f6403d600f1007980b0c01ea016700cd805a402c6024d04a4800fc0e5e073108118205c254608bb06d0807e403fa0efd028d814540e460aa505d8827bc1e0a0e6904018201c175e0023003d81ccc00b60725016a80e16036a034d801780b7e195e02b4816ac1cbc0e56071f039a8128c2462057704488126407f602c582248110a02cf047902f681c9c24ba05d9039f8178c0e7a05eb02f784c1c0e360869039581c640e2e071f0396824542156016d039a8129c135e073100b38058422f9016d80c982a0202b3047902f681c9c24ba1307038d84c840bb2073f02f5817bc0e560719038b81c7c1212024d0396805640e5e016d00b081cc4236a094d00f5826bc0e6a026780c982a3202b305e3039e817b40bd60719038f81cac0e2e0909012681cb421560727092e84c1c0e36132102ec817bc10d2106703998065c04ce073100b38056415320a9d053a807ac0b260aa508f381ee412cd0267845d8178c0e7a072d0855817b40e4e125d098381c6c264205d9039f817ac0bde0cbf099182a94094e129f053a4093608f20727092e821a4260e016900b88058c0e5e0731040b84a8c11760acb06a7811341056106302204044e1662072b038c81c5c0e3e109d0396800840e4202c5039c8218c0a16011300b4805c402c6026d039783bec0e620597045d8242421ba0cbf07e283eba02270021039080b140e72050b0431801940e4e125d016f83f6c0e36109d0396806640e560719038b81c7c0226058502ca817ac0bc6059702ec81cf40e7e02d50126848f4121210dd041c8259c12da072503fa81c8c1022080f0641807ac0d410113801081c84058a07390285801940e4e102d016f842740e5a100f05988099c0f9e0113012680a94068310e303974044e04ce0021039080b140e72050b00898218c00ca0727092e840b405be0fdb038d842740e5a0199080781c6416620cb5039581c5c0e3e0715048483dcc0e4a02c90397806a40fd2032504a68320c0681) (ReplayFast.packedGroup 3 0x2b03c10391811f40e4a07b1002d811d408d600b901e4800540932014905fd83c141d02010f00188281c140a0fe080a4c1ec4028e014907f040f26260e071b039380f040e4a00b901e381c8c00b607b103978403c0e560719038b81c7c053e0bfb03c08051c0292007b056b82424074e12968150c4c1c0e360057016d81c9c00aa015300e58056405ae02c9039780b340e7e100f04348252c167e03e308f780e7c10a6072506018152c1b460efd039181ec400b6029f05fd81e041fbd029f880781c6416620cb5038a83c141d02010f0009800c4141a0a828130c058c260e071b00cd8403c02b20869038c82cc4196a))
def a5 : List (Nat × Nat) := [(10,0x2bf15502000ff07c83c41d00e006603081820bf05a02b81440a0049024411407d03801840bc050027813409204001f00d005202100c8040014008), (137,0xf905a01e40c2034), (159,0x15501980c8036017c0b8058028013c09a049017803c014008), (164,0x29a0ae05400f807002f014809801c008), (168,0x5a02b80dc04f02480f806e034015006401c004), (169,0xf907403041680a004880d0050010), (172,0x8083e41e20e805a02440c2034), (179,0xb003c41c00b404882000fa06102f01600a0034), (182,0x16007002000fe06102e015c040019), (294,0x5001f20e806002d012208003f81f40c2034), (304,0x16007c83c41d00e005a024410007d030813c092034), (307,0x16007002000fe06102b8134040019), (325,0xfb03e81ec0e4066032016808403a011007803800a), (326,0xbe03f01f608003e81980c806102d013408403c011007803800a), (335,0xce05a01b80bc04f026812406e0340178098032004), (336,0xf907883a017c0b404882040fa0610278124068021), (354,0xef076037c1a00cf066831011804c), (362,0x6102f81600af054829814a0a2049024411402e), (367,0x5f81fc08003f81f40dc066032017808403e011007803800a), (408,0x1fe0c105f82d006802e), (416,0x3e41c20b405481c0098034), (422,0x17e07f02000fe07d03701980c805e02b810807c02200e006402e00a), (450,0x17e07f02000fe07d03701980c806102b810807c02200e006402e00a), (481,0x3f81d00b805b82d01600a9048810407e034), (509,0x16007001fc0fa06102b8140040019), (536,0x8003fc1ec0f106f030415e07e), (546,0x5801c00ce05a01fc0fa06102e0140068020), (548,0xf907403541a00cf05a0244090034), (561,0x101078837819e0c6048821c0e204e), (567,0x16007883801920b404882000fa06102c0140068020), (572,0x6702d015c09e048823c10c034), (580,0x7c83a01a00c105a02801220710348124068010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d10108808d4057e09c505b780774045e0257012c841ec0fc60d2702da414c60e7a072705b2821a414ce0399039280e9c23de0879045c8403c0e320b31065a81cac0e2e071f038a8268c0612072302a5815340f62020507a1813fe026e126081bac0184002a073d039382d9410d20a6701cc81c94074e11ef043c8098411720163098381c6c03360159039581c7c0602073f04d181c8c0f62030902a581534040a0475041140c2610f208b9028c8144c0b82090506f140c06002a073d045c8058c260e071b00cd8056406010061800a81cf404c208b900b184c1c0e36019b00ac83c1c00c20727009c81cfc060301b900eb8076c05a212a5016481cba0273033d01a2800540e7a08790783822e402c61307038d8066c02b20869039581c640e2e071f09848360425120a2104728155420f6073305208075403b6091d02a580b44037a09ab039a401861e0e0015039e8098411720163098381c6c0336100f00ac821a4022607190598832d40e56071f038a84c840f720351016481514162e0c0302a581cbc1dfa04c7039f831a40a26072301ba81464120a0f5f0030815bc0b4e05a5025180f740e66035300d2803dc217a0a2507978212c14c20ebd03a383c14021e0013002e804bc026e0139084a401860e7a08b907af80c2406020f0700b184c1c0e36019b080781c6416620cb5039581c5c0e3e0715039a833ac021a12eb00d981ccc03b6107b0952835ac1e5e0353042583b2c10520405007d81fd41ff20e6904a3804dc00c2007a81bac21a4002a073d045c805641e0e035102a584c1c0e36019b00b180984098e073f02898151406120301016481cbc18060b1703dc8403c0226072b038c81c5c0e3e0a3f048283aa409ee0f5f039a833ac25d601b303998076c20f612a504ab83cbc06a605bb0765820a418c6040501ba8251c0fe904f78395800540e7a071f00ac821a411721307038d8066c02c60f07026381cfc147e054b0289824140592011302b78126420f6082506318169c074e04a3085e80d4a098f01b9025fc0b4c03ad049980ac80b240e5e0869000a81cf41172054b058b84c1c0e36132100b18066c201e0113039581c7c0ade0a3f06348144c20a610a10391824141096087906318169c1e5e03a30251829840e4a0733007d8034c034a0a5107e18076a06a307b9098381c6c26420015039e8098402c6019b00ac8044c0e56071f010280b84153201d7083d806cc037201bd039a81cfc0ade048103ab80d442256069f07cc825340a32069902e4412060ade08b90434811d4094e054d05628169a06a302e1010281ee40e7a071b00cd81cac0e3e082308e481c942256122707cc80e7c0a320cd304a64098602c61307038d8066c201e0159043481c6416620cb5038a811dc157a110b037d819e40f7a0205035d809840902035101a78488c264202e108e4803a4220e11968240c09840e4a0163098381c6c0336100f038c82cc4196a07150882804d4026e047d09908408c1291047d839380e7c18b5026180b184c1c0e36019b038c82cc4196a0717038a802e41046048106534005602c61307038d8066c10d207190598832d40e2e0715000a80984000a06fb033c811f40f7a00b9010281aec1e8608230240c04dc00ae1104823ec00140cf2047d01a78054a08fb0005038c81c7c0e56071703908242420220679038381bec08ee0163098381c6c0336100f00ac821a416620cb5038a81c9c2642125d05ec803c4029609490018800e4006e0f05039a82ebc200e04a5039980e1c102e08bb072c839ec1a8e04c502748110415b2070304548220c1d8d038785fd81cba000b01590434811dc1b4a0163098381c6c0336100f038c82cc4196a072b038b81c7c0e2a02c902a28242c0e5e084f042a806a4000a0721091782e1c12120727079f84c8405b607cf01928262c190602a1818a80e1c0e45000580ac811dc10d20545045b821541216098701648369402c61307038d80a840e4e034f092280f8c000a005504be80c4c2536045301e6c0e2402230833075d4001610d20477000284c1c0e3600b903978066c201e07190598832d40e2e07150020800c413de0f0504be82fec0f76014d0088400160e5e100f098381c6c0e320b31065a81c54028a0bfb078283a04021e003100318280c25360005018940446260e071b005c81cbc08ee016300cd8403c10d207190598832d40e560717038f81c5400820031001c800dc13de0f05039a825f41cd200f905fd82ebc0ce6012f00a381ccc0222007b09188016c11fe07228150c4c1c0e3600b90397806a40336100f038c82cc4196a0715092e8444c0f72032505ec4098602b20869000a811dc1b4a0163098381c6c03360113039581c7c0e4a0261015084c8424ba111303e780f240f720bd90078804ec054603cd016482af40a8a072f045b822c4035201df014b806cc03720eff039a81cfc23d2131e81e6c1c6c033606fb0102815920793072b038c81c5c0e3e0721048483dca054307250130811dc02c61307038d8066c02b20869039380d3c073e096f059f84884130e03c104e081ef4040a06fb033c81cfc1b3a023b08824098608ee0159016680b5c05b6073f04c381c9c069e103c800ac058c260e071b00cd8403c02b20869008980984059a02d7016d81cfc0592072703978005415b601b300de81cd40ade0431039180a840ede0bfb00a28051c0792072501cf80f0415aa0c7f091082cfc10a609cb025380cf4246d03c9838d83d4c0ea2002703998128c0b4611ef01d381c840f6209728150c1cfc0e4e043103918403c260e071b043481c6416620cb5039581c5c0e3e07150782827c41d02010f000980a840e4a0031003484214039611ef0390824241f5d02a1840981c9c0e7e1307038d821a40e56071f01cf80f0415aa11f904a182cfc0b9a05c904e58261c0e6608c30184841e414760a4080e5c02e42111001580ac80b5c0592072f016d81c9c059a073f00b18403c260e071b038c82cc4196a072b038b81c7c0e2a0057002a8072c02a602a101e380f340029) (ReplayFast.packedGroup 2 0x2c90397821a41172054b043c8403c260e071b038c82cc4196a0717038f81c5407120a4d0413813441bde0e6b039981e140ff609f100138303209ff0879045c8378c144e05b505858153c0aaa10bd015fc23fc1bd50259880781c6416620cb5038b81c5409fe0ca6812bc1cfc0372073d00b181c6416620cb5039481c5c0e3a071503de808141e86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xad706a283cf2016700b30436821a41172054b045383bf4180602c9039281cfc01be1307038d8150c0e46052f06f58016c113e08a1041b842f410620b2d08a44150e10fe) (ReplayFast.packedGroup 0 0x52f839981c8c01ee))))
def a6 : List (Nat × Nat) := [(2,0xf907883a01c20b404881f40e0061027812406e034), (10,0x5801f20f107402d012207d030813c092034), (48,0xb003e41e20e805a02841220610278124068029), (89,0x25210007f03f41f60f107403801ba0c105f82d81680a004881c00b804901c00d0052010), (136,0x19c0bf057023c10c00e), (156,0x2c00ff07c83c41d00e006082d0142091030813c092034), (229,0x4c02180b004601b80a404c02000c8038010007), (299,0x16008003f81d80e005e02d015007c03881840b004f02480f807003701a00a403c01c), (300,0x1e20d105a02a012206802c014009203801b80d0060029), (304,0x7e83e41e20e807082d01220610278124068029), (336,0x3bc1a00b4058029c12208c04400d005c010), (351,0x3f81e40f107783901840bf05d02d814409e), (384,0x2c00f907883a01c00c105a02440fe0610278124068020), (388,0x1fe0fd07c83c41de0c206082fc14407c), (424,0x2c00f907883a0168091038818409e04902080d0052020), (442,0x16007c83c41d00b4048818409e04902000d0052020), (451,0x14c06602d00fa0610278124068005), (484,0x7c83a016e0b40580244068028), (486,0x1de0ce05f823c10c00e), (574,0xfd07c838416e0b40580280080034), (576,0x8003fc1fa0f907883a01ae0c90610288122078), (588,0x5801fe0f907883a01c00dc06b82d0152091038018409e04902080d0060020), (607,0x16007001fc0c205e02c0140082020), (611,0x16007001fc0c2058028013c082020), (635,0x16007c83c41d00e006b82d01520a104881c00c204f0248104068030), (639,0x10007f03f41f40f907883bc1c00cc061030417e0b605101f00c205c), (663,0x155029c14c0a404b82000f1076035019c0cc06402fc1680b005701c00dc05e02e01600a004f026812406e03401800a4014008), (664,0x4001fe0f907883a01680a004881f00b00500248100068029)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b80f48079c201e087900ac84c1c0e360869038c82cc4196a0717038a8497400ae0055092182ab4143a09a300a9847bc074e072503918016c0f62007b07a181e3c25ca009e8030c079c10f20159098381c6c0e320b31065a81c5c0e2a0061092e8015c00aa1243050e8268c02a611ef01d381c940e46013903d883d0a00c301e5098381c6c0336100f043c8044c019e0721003084914246500cf80f684c1c0e36019b0807821e411720159043481cac0e320717038f803ac068a033d08b184a240aaa0a4100678152a01d701ed00758079c260e071b00cd805640272016f0102814c405c21224809cc07b401d601e900f384c1c0e36019b0807822e402b20869008981c6416620cb5039581c7c0e2a026d016482c5c1806054b0634814c40e5e0731077e814640a260723099081ee4254a0905058e81c9425ba005b00ae84964027d00eb845c8056410d2072b038f80e9c01d60f2b086680c240a9500eb898381c6c0336100f043c822e402b20869039581c640e2e071f01a280cf422c6128902aa829041c9600cf82a6805bc040a12608030c21e4260e071b043481cac0e320717038f81c8407920153048480e9c0e4a0345019e8259c1f5e0f5305108424c1d010015898381c6c02260015039e801840e4200cf043c80e9c248a1243091980c0402a60139039f4033e10d2006101e481c94002a073d045c8058c260e071b00cd8403c02b207190598832d40e56071f038a81c9c2642125d00dd8033c01d60a8b02a6842d4058602e1028c81c8c1f320a9906418445c099203250397403ae019e01bb0393803ac24ba1307038d84c8410d2006101e481c940e32071f039581c5c0e420909000a81cf41172016300cd8403c02b201130598832d40e2a0477023a811c403aa01db039780b840366054b0634828fc0e6a0513048283aa40ade0499027b82e1c0b4e0b2300de8128c1d02080b02d581ccc09ae108306f74033e037607270075821a400c203c90392800540e7a08b900ac81c7c0e3a107b013081ccc0aae0a3504ab821ec058604710397806ac03460e230067827cc05a709e904ed40b0e0e32071f0395801840e420717042582e1c10a201bb0393821a4079207250484800540e7a08b900ac82cc4196a0715054581534216a02e1028c81c8c164600d3003583a0410160fcb018a4098620f60727092e84c1c0e361321039e822e402b20869038c82cc4196a072b038b81c7c0e2a01a503978205c08e202c9022083c5c0a9a10b50170822a40a320723048283cbc19060401007883daa03770727092e84c1c0e36132104348018407920725000a81cf402c6019b0807805640e320b31065a81c540e7e02d3026380354129a0477007880b0c1516110b002082bf40062070f078282fbc206100eb892e81c640e3e072b038b801840e420909000a81cf411720163098381c6c033601590434840440f6605450391811dc18d200e7826381cfa019f0719038f81cac00c20721038b8212c170e0015039e821ec10ea07ad02ab81c9c24ba1307038d84c8410d203c903928058c03360159006781cfc037202d30263844ac08ee04ad01618442c14ad00cf8393849740e36019b080781c6416620cb5039481cac0e2e071502d58239413ca09e304f08279c13da00cf0528803c400820031001c800dc13de07350408815bc016704e305b940186002a073d045c8058c260e071b00cd8056410d20113039581c640e2e071f01308018401661321092e81ee406a204c7016482c5c0a96073f0397814840a32051303918241401ce037502b882f7c037a05ab052c816fc0b5a00eb00d2835ac0e66084b043d83b2c080a0a5f03fa803de05ca09508075c1cbc0e36019b00b184974098e073f080781ca40e56071f038e8076c035e01bb00d9827940e6a09e30251827840e6609e7007b83f0c076600eb0068827b413d209db0710827cc10360e23001281dc41422003e81d9c1f240f9a10a1085e83f5a037b072f00b184974098e073f039e8403c0b6e095703d6841ec03b601b300de81cd40b9a04a308e381ccc14a200f707e140dd601ce072b000a81cf40e3e1307038d8066c02c60261005984974098e073f0434822e402b2035102a58144c0a320905029081c8c1dfa02c9039781ee42642100f038c82cc4196a071503928034c00b6037502db8255c0f5a107b0528803d41712032481bac02cc260e071b00cd8058c002a073d013084974098e073f0434822e402b2035102a5814840e46072500698039c0e56071f028981464120a02c9039782c5c0f721321008981c6416620cb5038b81c540b760a5906dc816940b4e03b307548298401f60375083d8428409320a51039a804ec0713010d07fc40dd60e5e00fb092e8058c201e01db00d983f0c0e6a00eb025181eb4145e0ebc8073c1cac002a073d038f84c1c0e36019b00b1809840166125d026381cfc10d208b900ac80d440a960513028c824140a420723077e80b240e5e07b9099080184201e0113038b821e406121247095282cec163a0de308668039c03b6072502dd836e4035e01bb00d98016c0b4e0735025182894217a0775041383f5c10ae078703c282c2204af00a7003d402ce00c20015039e8098411720163098381c6c0336100f00ac821a40e320b31065a81cac0e2e071f038a81c9c16ca08790533847bc074e0399039280dd400aa004d0028814c40e7e01b9006f8095c0592054b039784a9409fe08a7005981e5c0f3607b1039180f140712051d082982414193a08270268837bc1cd6073303fd803dc13e20a7d0013835e20167086d043481cf41172054b045383bf40592072f0601815140e7e0725043c84c1c0e360729039581c640e2e071f038e81c5404b201f900fe802cc02ba072301e280e240a3a10530482821fc193a082706f7839ac0a87078507668222c0a5f05b10147c0a3c1a4d015d88078016c053e0781003d402ce10d2073d045c8152c1dfa02c903978300c162e0725043c8403c0e320b31065a81c54014e013700a3805740166105305fc814740a5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe8101b380d94004e0733091c848cc1e9d00138030807b404821307038d8066c201e015904348004c0fca016f016b81ef4040a022f09308442a0027007b0030807bc260e071b00cd8403c1172015904348044c0e320b31065a81cac0e3e071501648300c0a960c69039781cc40a320513039182fec120a0f05074082c74021e0013002e8072c0e49) (ReplayFast.packedGroup 0 0x9c1c7c03ca007b000981c840792090901d3849140e4a096707d7825b41ea6))))
def a7 : List (Nat × Nat) := [(9,0x15f82c20ff07e83e41e20e806103041780b4058026012409104501e00c205802480d0032008), (10,0x2c00f907883a0168091030813c092034), (89,0x7f83d81ae0d5063027c12c056), (115,0x5801fc0e005a01840b00500278104068020), (123,0x3fc1bc0b7050027c122087), (174,0x9403381680a8037017809e04d02480e006e03401800bc052019), (299,0x9782a00700300148098048008), (327,0x1f607f03d81980c8042011007803800a), (361,0x31b1744168034), (452,0x15502900c8045015c0a004f024811003200a), (663,0x1fc0fb07903a81b40ba03f81980c8042011007803800a), (673,0xfe07d83a81b40ba05a02a014a08903f81980c8042011007803800a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x715066780dd4056e02c3039a812f4087e0961067b8381a05870733039080e9c10be072b025380b0c03c601d5083d80e44109a0839049682f9205870b31077d81c64196a0717038a842e41f8207310391810540a4e02bd81ad82922056f0721059880794009601d5070a841ec1b82083901c84039605c200af092782cc41df6005500ff81cec016205570399809840f86016f090380814040e100f00728333c076500e5816180b84015e124f059883bec00aa01ff039d802c40aae0733013081f0c037a055500b78481c10f205e7010283f6c0336100f038c832d40e56071f038a81b8c099206dd04af81b84057a09050689828a41156073f007281b540aee0725005b8035421020b6b002581cc4143e0add0230818fc08ad00e58371821e40e3e01ff039d802c40aaa072b00578493c16620efb002a8155c0e6602610807808141fb602e102f38257c0dc202bd068981cfc120a08ad026481f0c037a0a29036e80b0c0a9e016f090381c8410be019b038c832d40e2e0715039a839fc036a06c50202810fc01ca0b6b069280adc0e620213015d81c8c1382035705b480e3a087f0baf0215c26cc1e090405877d8012c031e0e1506c28062c0803003304f740af60ada057502b981cfc0e4a0735001b802dc01aa08db015e82e9a07670557039982cc41df6005507ed8066c201e037502b6815d40ae6073f039281cd4006e00b709998244a06eb05570399806f40aaa0559043c8179c0e4203a7042f81cac0e3e090501ba841ec034e0b93045580e44109a0839079c824b4087d0391839081cac0e320717038f80ddc12ca0961089c40dd60e660b31077d81c64196a0717038a8075419f601e304f883f04107208190180c35cc0e4502c38170802bc249e0b31077d8015403fe073b00588155c0e66026103e1806f410f20205039080e9c10be019b0103805bc201e0719065a81cac0e2e071f038a81e8c0f5207e705be8078c223e09f1041c8206406f60377042b822940ffa09050457810fc1be6115a8130c2cc41df607c3039781f9c23c501bd83d7822fc23c500b18598802bc1df607c309278015410f201ff039d8179c040a072101d38217c1fb6019b010381cac0e3e05a102d28127c037a0dc1041c80dec06ee08a5021581fe40ffa07f70130802c4097a06e3027582e4c1a520b3a8058c0b84040e02050390820e40ffa0a610215807fc0e76049f039a82cc41df607c309278015402de120700cd8403c095a02c300588078c1852072f02678337205870b31077d81c64196a072b038b81c7c0e2a07af05ce822fc1192072f06b28360a04c308a5024f821e40bce094501f2813c4105a0391025e80d5416460825049e80e041cfe0857046581ebc117e11e30248406f603fe073b02f38081c040a072101d3816840b4a049f039a82cc4015e0efb03e18493c00aa0879042f83f6c02de100f07408385412ca076900f18213c0f0a083b088f81ccc095a00b104a280f94105a0355041282cec0b7203fb02de81cfa016301ff039d8493c02de072b038f80b84132a0913083d81cfc14b605b88057c07fc0e7605e7010281c84074e085f07ed8493c03360207080781cac0e320717038f824240792096707d7826c412da0725039180d9c10160ae500de8155c17ba05a5025181cd404be0037013084c8401a600410058802ba04c3026100ff81cec0bce0205039080e9c040e01bd02ab8169410be03c9039282f7409460735012f8493c00260719038f81cac0e2e090904d88259c1f5e096d040582b9406ee083b042780d9406ce0723043c849140272019b00b780f94265a1191081d8491c1c5a072e8130c07fc0e7605e7010281c84074e020700de8155c0b4a085f01e481c9417ba04a3039a8097c0092124f000981c640e3e072b038b824241362096707d7825b410160ae501bb820ec1082084f01b280d9c1d020723009c821e41fb6019b00b78403c03ca01ed07a98305c0ea6132100978251407ca132d008680d14067a1191081d81cc414660e130550406f6040a0721042f81c640e3e072b038b82424249e020700ff81cec074e09b101e48259c1f5e096d040582b9406ee083b03c28213c06ca0e8103f981c9410f2124502f383f6c0336016f080781ccc004e00fd07a980794028a018504fc830140f52076908ef8054c068a033d06e98423c20f601bb82ac8060200270721042f81c640e3e072b038b824240e7603a704d880f2412ce0faf04b68202c15ca0e81039283f6c0336100f003d8004c03ca1239084983d4a00270879045c8056410d2072b038c81c5c0e3e0ec902a6804e400260205039082424074e096705cf801820273072b038c81c5c0e3e07bd0808824240e410013809c81cc40026073f076480b4402de086900ac8442c00f601ed00f480904260e071b00cd8403c10f208b9038c82cc4196a072b038b81c7c0e2a022f03ca81f9c0fca072f040b8328c0e6601ab048a81b4c0cea004906a483cfc2446054f02aa84a6c1a2209c30391406ae0252012b007e8068e021e0f04809cc004c0e7e0ec90168805bc10d20159045c815342216007b00f6807a404821307038d8066c201e0879038c82cc4196a072b038f81c540a2a0523028d824140e460061002481edc040a0d9d0117804a4025607e703978328c0e6600fd078281d8401d7005d0798401ee0026073f098381c6c0336100f043c822e402b20869038c82cc4196a072b038b81c7c0e2a00150398811ac1806110b02a6805bc05a2051502918146c120a0723002481edc00c20205003d847bc074e039f058f8441c0e4a00a7011780374019f005b05c4401ee117201590434800540e620c03043c811ac0a9a0523028d80184040a072303db81cac0e3e05150482801240026073f0168805bc22161307038d8044c248605a102d28127c0e6a12f50489808ec2211006184348044c1662072b038c81c5c0e3e072101e482424074e124507d7825b42466036707a74004e10d20013000a83ee200271307038d8066c201e087904348044c1662072b038c81c5c0025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87902f3808140e4203a707ed8081c201e0719065a81c5c0e2a02e100728168c056e04a50371813c412be0735086681b84238e02c303928270407820e41039f80aec036a0213015a40b0e00aa085f00cd800dc016e0c4b084081e9401e210ea815bc2cc41df6005502ab81ccc037a0555039080e9c10be0fdb00cd8403c0e320cb5039581c5c0e3e) (ReplayFast.packedGroup 1 0xade0e3e057702ba848240e6a0ed90482828cc1d4a08208072c02bc249e0b31077d8015403fe073b00588155c0e66026103e1805bc240e))))
def a8 : List (Nat × Nat) := [(9,0x7e83c41d00c105a02440f006102480d0050019), (48,0x1f20f107403981a00c105e02d015c0910308124068028), (61,0x5801fa0f907883a01820b40488184092034), (87,0xfd06082d01220710348184092034), (88,0xfd07a03041680710348184092034), (103,0x12e05701b80da03e01b80c005e029), (114,0xfd06082d00e20690308124082034), (117,0x17009702b810007103701a00a003001780a401c007), (156,0x3e41d00b404881c4068031), (209,0xaa804f024811c014004), (213,0x15502900c803401600aa0500278124014008), (221,0x2a80fd07c83d41a805c02c0154088014), (222,0x1fa0ed05a02400c205502480d0060020), (304,0xcc05a02400e206102a8124068020), (347,0x8003f41f20f707a83c81c80de06e035019a0c206082e016e0b405802781380920450154080034), (350,0x3d81dc0e8073831815e0a9), (384,0xeb06682f01680b0052023006802e), (442,0xfd07c83d41e00e8073038019a0c105a024010006102c014009804901a00c0050020), (456,0x3c01d80e8070037019a0b805a02c01480900280130068028), (512,0x155011408602b806402e00a), (514,0x2bf15502320d604802280ec05e02c015c0a0049018008003200a), (533,0x155023009802c015c07002000c8044014004), (543,0x2aa046013005802b8154092038010006402200a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a704d8825b40792096707d78202c15ca037704258491410220367042781c8c0e4a00af039e80b5c0fca039100cd805bc046201e30051808ac17e601d7092383844043607310397834bc0e7d001b805781cf405ae07e500ff81cec040a072101d38217c040e039107ed8493c0336016f080782cc40e560719038b81c7c1df61207002a8006c22e6096704b683ebc0e4a072307408202c06ce0811070a83484046201e300258028c02860731011583d4c1c22021b03a981cfc09ea0aef04df837fa0037124f059883bec00aa016f0903802bc0e7a02d703f2807fc0e760205039080e9c10be020701c881cac0e320717038f8006c06f60841041c81fd410020e150118808ac012a12b303914025602de1207005781cf40fca02d70103807fc0e760391092782cc41df60055039581c5c0e32071f010281c8410be03a7000d80dec107207f5070a808c40456004b00f181c54201e00b103998201c10020cb504f8820ec1096084f086c825841fb6019b010b8084c04360731039f81774012a025d02d1835bc0e6a0c17005b80f94192605c508cd82bbc09e6047a812ec1cec0bba0731039581c7c092a04ad02d28075c248e0a4f066881cbc04b70439049f405fe26560495063f402560e4a057108a04006e040a0721039581c640e3e071704b08493c16620efb002a805bc240e0369005781cf405ae07e500ff81cec074e020701c883f6c0336100f065a81c54100a09ef000d81c8c16460e41057f8078c1eaa0213010d81cfc0bba0571099580f0418fe05c9024a847a409ce04bc800dc20141b8207fd03fb81c540e2e07190598832d413de0205039080dc4249e0efb002a805bc240e00af039e80b5c0fca01ff039d80e9c10be020701c883f6c0336100f04c180d740e4a003101d981cc40036073f02ee80f1c0a52017f012d808c40096022b0020802dc167e093d043b80974172e00950507804540e6a11e906b7409760e2a0717038c82cc4196a09ef080780bdc10560bbf050780d54022a0119026d813c4133a0734812dc2cc41df60055080781c64196a0717038a83f04170a0b6905c881cbc18be0b97049080f9420f604ef04ca405fe00aa019b00f1807941f820b69002082e5c016e03e4800dc1c540e2e07190598832d4201e016f0103807fc0e760391077d8493c00aa0805010281c8406ba09ef01b880e9c13060725001880ecc0e620dc103fe81fdc0e8e1207005781cf405ae07e500fb807ec0e52071d00bf81ccc034e025b01208078c054e08e1000d834b41ae1025b892782cc41df60055039980984015e073d00d3805bc240e02d703f2807fc0e760205039080e9c10be020701c88066c201e0719065a81c5c0e2a0c05059a8077c0be20461039a812940b4205a3077f82304093e049902b083db400360fc105b482224112a07a5049080a5c09de04cb0154837e4153e022b010a82e5a02ff0dc103fe81fe40fee0747038a81c5c0e320b31065a827bc040a0721039581c7c12c2124f077d8015402de120701b4802bc0e7a020700ff81cec07220fdb00cd807dc03f6100f039481c7404b60eff02ad81544092a089100bf80974093e072f026281242093f02d700d48077c1836049983f2808c4053a118b0115412460e5e08b5021dc1184195903b384f783a3c1621025d816b81f941de201d50398841ec0352072f045a8248204b7124f001882cc41df60055005781cf403fe073b010281c84074e020700b7809740be2043b025181cd404b603b2821dc493c16620efb002a805bc240e073d016b8081c03fe073b01c8808141fb6019b00fb807ec201e0719065a81ca40e2e071d038a805fc180a01d5083d8123a02ff0055016b81f940336016f01208078c03ca01ed01538238400360d85069683d4c0f4a012f00bf838a20767019b01d9409760062019b039d816840b4a04ad0251809740767073500da80fec022a092281c8c2cc40f860139077d40da603fe073b01028081c16620375077d81f0c06d10375839080e9c10be072b038c81c5c0e3e090901e48259c12da036507d740da603fe0207039d808140e4203a7005780adc0e7e073d016b81f9410be124f00b782cc41df61207002a8097a0587088f044383e12056f088f04468221c0e7a073b039581c7c0bba0a4f02d28168c1dfe049502b04097e040a0721010382cc40e560719038b81c7c04be07f506f48385412ca096d01188210410020e0501154097e16620efb010281c84040e0719065a81c540e8e0839078280dec06b6036903918039604260f548058c3bec196a07f504f88385412ca076903c28447a015f01ff039d808140e4203a7042f83f6c249e019b0103805bc201e07190598832d40e560717038f81c540bce0879005783bec240e005503e1802c40aae073300de8098401ca094501f2820b404be0355077582094056e088d016181cfc05a20ddb01c881e14107209f101a4c009c1bb102c3843c8217c07ca0b31077d81c64196a0717038f81c541922093d039281c8c1b260e41042b8012c1072109907a940ade03fe073b010281c84074e085f007282514249e0b31005783bec00aa087902f380f94105a0fdb012f80d54104a00b102ab81ccc04c207c300b78481c03360207039581c7c056e02d7016883e8a056f0557039982cc41df6100f06ed80dd204bf01ff039d8179c01ca0205039080e9c10be0945043c80f94105a0e3b00578493c16620efb002a802c40aae0733013081f0c037a055500b78481c040e072b038c81c5c0e3e04f10264813cc069204e902d180adc058605b506798097c0fca02d7038981bfc0ade057307ce824140e62043907fb823441032092c8161c21b411ca0a330410837ac114a088504b380dec12c2084d041c8394204bf0725039a8097c0992087902f381c84074e085f039581c640e2e071f02da833cc0fca02d70161815b4113e08a507ce80dec12da0731041c80e3e233607f48161c153c120a0e7f02e182a840577043b065d40ade128a087902f380f94105a05570399815540a9e072b038c81c5c056d) (ReplayFast.packedGroup 2 0xb8103b48007c068a033d000582bbc08b60c110292810dc0bba0891052782a84104205af054a8169208c3072f01b8c06a41e81035581c8809740e7e0cd100eb8090403ca0bf30398817740e320717026e8137c0e6a0c17099080f9419260345055040976042601c1049340256040a0721042f8006c0e32071f039581c5c1212124f0103807fc0e76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x72501b480e441fb6100f05988025406aa047b039883bc41f2a0217039f808cc046e023b012083cec0bba0f5300eb835241bba075306a8804ba08f7090901d3811941f22) (ReplayFast.packedGroup 0 0x4ac118410220367041d821040e46))))
def a9 : List (Nat × Nat) := [(13,0x6082d01200710348184092034), (74,0xf907803a01c00c206082f01700b605a02c015c0a90538294144092048823811408804382000fa07803881b00d206102c01400920340140080032005), (87,0x7e83041680710348184092034), (88,0x2bf03a01840b805802a4144092048022810805502801240600280100064014008), (114,0x1e00ae04802000fe07103601400920300178098022007), (191,0x7f83e41d00d506082e016e078), (301,0x7703ac1bc0cf066822410e04e), (302,0xf0070037c10007f03881b00c205802800c005e020), (303,0x78039c1700b4058024010007f03881b00d205002480d0060020), (347,0xff07e03a01ce0c105c02d00f0034), (349,0x7d03b81d60dc06d834019a04c), (353,0x3f01f20f5073835016807d), (420,0x24010805502801240600240100064022005), (440,0x70033010007d03601840b00500268124040005), (442,0x7c83a01ce0c105a0244068028), (455,0x3b81bc0d00678308144092045022410804e), (456,0x1f20e805a01c4068031), (473,0xaa809004502180a004f02480c004c02000b0044014008), (541,0x7603841b80cf066822410a04c), (560,0xe006602d010007d03601840b005002480d0040005), (573,0x15f82200f907803a01cc0e406f033c19a0c606103041780ae05502a4144092048823811408703c01c40a00300178080010005), (591,0xb003f01e009003f81f40e807103081600a004d0180080022008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20b039f815c4072e05c902e382bcc119e05db039e83c2c03aa0bbb03e7806b418ae07c5065881fc4053707ef014d4086602de0023090382cc41df6001b039380b8424ba020700ff81cec07220205039083f6c249e019b080781c64196a0717038a827540432072501d180bc41b8209ef041c8001c13060add039183ae40462004b00778206c1066022b04d982f64129a0213010d81cd40e7a0aa502bb83c9205e3080b0400825b204330023000d81c9c05c2100f092e82cc41df6016f04ea8481c040e01ff039d80e44040a0fdb09278066c0e320cb5038b81c54209e0723004a827bc1e0a02f101798385405ea0f5b069581cc4046201e30077800dc0f9e0c3701158253421660735039e81cfc043211c705dd815bc038704d905794025613a200070014c012c15b90023800d81c9c05c2125d010281c841fb6124f00cd807fc0e760207080781c6416620cb5039581c5c0e3e0715043080f2426420725001184a6c00520dc104f7820e400620b870020801bc01e20a0306418043c0e46006b817681cc200530023094d807fc0e760207010281c8410c203c903928493c00360727099080b8424ba039100b780ba4257e02e7039881c8c190600d3093d807ac19ce001501154008e03fe073b0103808140e42086101e481c94249e001b039384c840e32071f039581c5c121202e1092e80e441fb6019b00b78403c16620cb5039481c740e2a006b03d68212c18de0b8700f5803c401ea0f530020800c40072003704f783c140e6a099b01b382044175e0023001481c8c0e6604a300e18075c17760095039e821d410f6055707118355c13e6082104f28276c09ca09e304f48267413c2073f04f382d5413d900958807805bc249e01ff039d8066c040a0fdb010380e4400360721043081c640e3e072b038b82424079207270990801ac109607150598832d40e4a125d017081eb418de00f10020800c413de099b05c3820441e0a0baf00e181f94012a046080e1c1c940e4e0723006981ccc24ba02e103d6831bc01e20f53038a81c6416620cb50020800c41e0a0029001b81cd400720851038b80c5c0e7a07e500e1811dc0cf20314818bc128c10ea087b02ab832e41aae099d041080f4c067e09548035c07fc0e760207010281c8410c203c903928493c00360727099081c640e3e072b038b8242405c2125d01c883f6c0336016f080782cc4196a0715003583c1413e200310409820e400820b8700f2803c417b2094d064181cf401aa0723039f80d6c1f32107b00ea813bc09da03188035c07fc0e760207010281c8410c203c903928493c00360727099080b8424ba039107ed8066c02de100f038c82cc4196a0717038a81d1413de031703d381f9c0fca0c6f039781cf403d600f1003583d4c175e0041060b800a40e660039039a8328c099e05570251817940b0605d102478075c0e7e03e9080581074200d0317838a81c5c0e320b31065a81d1413de01ff039d8081c040a0721043080f240e4a124f000d81c9c2642071f03958242405c2125d07ed8066c02de100f01aa80c5c1f1a0477037d819e4129a100706a780c5411f201eb00a58049c0dde072f03b9813a4002a0141039881c0c08b50317838a81c5c0e320b31065a81d1413de01ff039d8081c040a0721043080f240e4a124f000d81c9c264202e1092e80e441fb6019b00b78403c062e072306418070c20550317838c81c7c0e42072b038b8242410c2072701708497413360359042682104038a0655018a813cc062d01c580e281c9a06ab0715038b81c6416620cb503a2827bc03fe073b0103808140e42086101e481c94249e001b039384c840e3e072b048480b8424ba039107ed8066c02de100f004a81cbc08c20f4106b481cf420f6073302ab802bc0386072304cd80d64108201c5895980e34045611c706384070e0e2a0717038c82cc4196a074504f781c9c05c2125d0641808e401e2022b05f980104182e02130398800e40e6a073f020b8048e09460bca8057c1cf402b20d04804ac1c540e2e07190598832d40e8a09ef00ff81cec040e02050390821840792072509278006c0e4e1321038f81cac121202e1092e80e441fb6019b00fb805bc201e00af00ac84a741f1a0471045d8353c012a094d02a6819d40ed201eb0078803d401de100700ea8075c1776001507a98305c003e066b076981df40efe067703988251c024601c506598148c06ce0ecf05aa8070a015f006b038a81c5c0e320b31065a81d1413de01ff039d8081c040a0721043080f240e4a124f000d81c9c2642071f03958242405c2125d01c883f6c0336016f005782e1c13360367040883e9c0e46073106418034c1a320f9100f5803c401e6021b08f88075c15de04e1039a402be00d60715038b81c6416620cb503a2827bc03fe073b0103808140e42086101e481c940e3e072b04848006c0e4e02e1092e80e44249e019b042080dbc015e0731077883e540e7e02390641838ba015f006b010281c8406de0841038a81c5c0e320b31065a81d1413de01ff039d8081c10c203c903928493c00360727099081c7c0e56090901708497407220fdb00cd805bc201e0f9105c080254128e0a6d05488106c0e6a1007001b8305c129a0f5b011984abc045500958393849741052003900208079401e20bbb0859401ae0e2a0717038c82cc4196a074504f7807fc0e760207010281c8410c203c903928493c00360727099081c7c0e5609090170849741fb6016f04b380ddc12da0723041d801ac101e081106418034c03d600f105d78305c0e66073509188128c012a0f9b066181cc41796073e804ac1cac02b2001506d681cc20037020503908493c033601ff039d8081c02de072b038c81c5c0e3e085f01d3802bc0e7a07e5016b8006c121203c904b380ddc1362096d07d78212c1d02080b092282b9408c2009509198353a012b016f09278066c015e073d03f280b5c03fe073b0103808140e42085f000d80f24074e071f039581c5c0e32090904b383ebc1d0203770425849141362096d040582b940129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1207059883bec00360727017084974040e01ff039d80e44040a072109278066c03ee01fb080781c64196a0717038a8086423de00b7017881c941b8209ef041c8001c13060add039183ae4046201e30051803bc053a0cc7040e81ddc10660835017a81e54043a0ce7004e82a9400da0ace817ac1c940e4e02e1092e81ca40e3a071501158084c0436) (ReplayFast.packedGroup 0 0x8660046))))
def a10 : List (Nat × Nat) := [(13,0x3041680710348184092034), (17,0x2d01220710348184092034), (20,0x464120050010004401c008), (53,0x1680af048823c09c034), (74,0x4c024011e05802800e006e02000c8044010007), (87,0x3e41e80f107403701780b404881f00c2034), (145,0x7f83e41ae0d5067831812c056), (225,0x7f83f41ec0ee070835c17c07e), (226,0xf006002d01600af055029811c08003881b00a003801a00c005c020), (268,0x5a023c0e20690308140092034), (333,0x17c07e02000fa07a03981b0078033), (376,0x1d00b8054823c10e028), (378,0x17c0b805802800f907803781800be05d02e016809603881b00cc06403081600a003601a00c005e01e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6db03698066c015607c101708497400460b31065a81c5413de0f0507c6803b40f4e07cf011781cf41dfa12bf045c84ae41a9e0731039783d04254a1125039d4035610460720805bc1c6c033600ab03e080b8424ba002300b78403c0e320b31065a81cac0e2e071f038a802dc0e42121508378412c104600310573830ec226a0915032e827bc0e5e08650069c4afc1a9100b7838d8066c015607c10170849740046016f080781c6416620cb5038b81c54016e0efb08ae844d40e760231002580dac0a2203a70576825242102073d001b81ccc17ba04a1039a402de10be071b00cd802ac0f8202e1092e8008c02de100f038c82cc4196a0717038a8444c016e06fd011482b9c187607af03d181e9c0f52072f00768205c238e00d5006981cfc0e46052b05c1827bc0062004100f28020c026a01d5074e804a40256074b083d80ffc021e0e72805bc444c0e36019b005581f0405c2125d0011805bc201e014b0020808cc03ca0229061d807540f5e072f083d8205c08da00b700fbc41cc0879014b88898066c0f8202e1092e8008c02de100f038c82cc4196a0717038a800c4006e09ef078281cd4082200b7039781f9c01f2076f0736808ec047a024100988050403ae1127036681b440e6202e9060c402de0cba069d038c81c7c0e56071704848444c10be02e1092e8008c02de08170367835241872080b095f80ba407ba037d057381cc405e2084f012082a6420f60c0e805ac1c6c0336006d0392802ac0f8202e1092e8008c02de100f038c82cc4196a072b038b81c7c0e2a02390078803cc01de075704a4843f40da6096100188217c226a0ae7061d827bc0cba12bf06a481cba00db0725005581f0405c2125d0011805bc201e07190598832d40e2e071500fb801b4260e023900f5803c401e6013b00a581c6c129210fd00cd800c40072003703ab83d4c13de0f05001381d4c0e9a0733005a8313404520c3b039e81ebc0e5e08170267811b407d20dfa805ac1cd409421307038d8066c02de100f0011804c408220719038f81cac0e2e090903e080b8424ba1261037d81434086a01d7071b80fc40df2072f089482dcc093607e700a081cc4119606f301748302c08b900ab805b802d42019006d8392849740f8202e1063781f3c0e7a07a70011805bc201e094d006a8034c0e7e072300fb84c1c10ba071b00cd801b40e76112f0055822e40ba60521010c84984040e054c810cc4c1c0f82125d0390845dc1045020784a68034c0e4600d5039f81484238e0fd08102c41bc0a1a06fc8055c08a416da023300558010200db01f7098381c6c033607a703e080b8424ba002300b78403c00da12170980808a421fa0511037e401b6260e071b03928034c0e46085d006a81cfc0f9e073d03d381f04201e07190598832d40e2e071500368081c21fa035904f7800c400820233009a8081404510207842e81f04201e013709808081624c208b9085a401b6260e071b03928034c0e4600d5039f8471c0f82100f0036807fc11f6052b0290808ac258602330054c02a4008101ff898381c6c0e4a100f038c82cc4196a0717038a80bb405ce02ef086581cc413de01fb80878072a00db07230056801b203ef02e1092e8008c02de100f09038405a015b0721039581c640e2e071f01738370c170d006d839181c8410b2072b038c81c5c0e3e08fb051c8148410820b87080b4008e02de100f038c82cc4196a071700ff8493c040e0205039d81c840722001b03938497405c20023077d8481c0432006d070a808c401de00ad0392802dc209e09d504a681c8c045611c7006a80d6411f6052b039f402b6201e016f00ff8493c040e020500cd8006c00461207010c801b40e76039103938497416620e1501188012c01de01fb017081c840746035f019780874129a00ad00fb40876040a0721039581c640e3e071700ff81cec07460207003680d7c12da09610807805bc249e019b000d8008c240e021901c881c9c24ba0b31070a808c4009600ef00fd80cbc1df60e8103b481fcc05c200b7001e807dc130a0c5703d681e9c0f3e073d01158447c13fa0733007c8040c0aae072f078f822fc17ce04cf039f817940426021505f2830cc0e4501fb874081c9c05c2125d039d80e440e420fdb00208011c23de00b7001381c940e66035f04b68200c03ee0985062b81e9c0e7a022b02ab83c7c0e7e0213039182164130608410959407de0e4a072108e380e4c0ae2073f0552803640287085904dc8260a00db0b31001183bec00360727017084974040e01ff039d80e44040a0fdb09278066c0e320cb5038b81c5413de006d0392802dc011f003104e88312c01e20c728036c08140e420dc1041c81c540e2e07190598832d413de016f00118481c1df6001b039380b8424ba020700ff81cec07220fdb09278066c201e072b038f80e8c1306072307208000c046200a300778087417e6022b03988084c0436073f02b88023c130a0c5703c881cf401420f1f0790801b40ece076302ab825b406f6073304b0820fc04c20fad04a68437c097a0127820a82922011f01ff039d8081c040a072106e0820e4074609830391805bc00461207000d81c9c24ba0b31077d81c540e320cb5080781c5c1c820231017080e44043a022b010981cfc0ae2021b05f981cc4053a014300778078c13de000309278413c0432019b00fb807ec238e00d7004780c5c06c20f23039e8049c141e0033001a81cd4072e04df017a821c40b8d012783988049c022a0119027a834c40e690317839d815c40e620143038a81c5c0e320b31065a827bc1b82100f01c9800d4141e0127008a804640e6a0a49026f83c8c15de04f5039e4087600360727092e805bc16620023077d81c540e320cb5080781c5c040e0205039083704107201ff039d80e8c1306072307208028c009601e304f78000c05c2039107ed8493c0336072b038f81ebc0f2a07e703f28087419ce009d039781cf4154a006d03b381d8c103205d1078f815c412da004702d18155c12c207fd062881ccc11be0cfe810cc05bc0431) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16f080781c6416620cb5039581c5c0e3e0715038d8066c016a00b7090381b4c0db60663043481bf401aa069f0484803b40e8a003104f8801041026083900f280294026a027b08798075c02561263093081cec04e21181036c81d840ece07230188809540e7e0f31010d80f7c07b205c88076c1c640e3e016f090381cac0e2e0909034f821a40cc6) (ReplayFast.packedGroup 1 0xb78867831d40e76072f01188020415da10fd074e81cf4255a0f05043c8179c23a500b5803681c94015607c10170849740046))))
def a11 : List (Nat × Nat) := [(17,0x1680710348184092034), (54,0x6002d81680710308124082034), (71,0x30013009004001840b004902080e006e0300100064022007), (84,0x23009802c00fc0700370138080032008), (85,0xb402080e406e034), (86,0x7402d015e0a6048823c068028), (90,0x5b02d01300710308124082034), (91,0xaa8148078030416c0b404c824010007803881a00c2050026012408203801b80d00600290100044014008), (105,0x3341920b4058024411008703881bc068010), (106,0x6402d015009803401600a003801b80d0060020), (147,0x3d81dc0e8073835c19e0a6), (161,0x1d00be05c02dc15e0a9053023805c028), (251,0x1d80dc06803341920b40460218098034), (253,0x98043016009e04901b80a404c02000c8038010007), (255,0x16c0b4057824411e05802480d0052020), (258,0x17107883a416809803401600a004901c00d0060020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ef073a81a2c06ab0031005c8066c13a20c4b004183c9a0677115d039d842ec16620efb03e18008c02de100f0740838541cd2076901188447c06330aed00dec1ccc0e7a0115825782f72016f003b08ae81cec0a2210bb003681c9c074e0b31077d81f0c0e560719038f81c5c12c2085f0011805bc201e0715081c83ebc1632037704b681fcc1c2a084f041d80d9401620231039982bb4016b0f9f039e400ee00da0727042f81c940046016f080781c6416620cb5038b81c54016a071b00cd802dc05ba02e3016b80b440e76073d039f80e9c10f20945057580f940e46082d071d81edc06320efb07208012c0146013301b583d4c0252012b005c800ec0ea60f0504f883a040006006907a4804540232083907d783acc01420731039a82f2c0fee078d02518215c037a0732818cc02dc05ae073d003681c9c05a2073f043c80b740e7603a7057581c8c0f6e02e3042f80f94077609450416802d40e36019b03928008c02de100f039581c640e2e071f048480d141bae072f03f380c64045a0233011d81bf41ea60129005c81d4c04310319839f81c6400da0727039e821e407ca071704a280d1415420d7d057581c8c0e36019b03928008c02de100f039581c7c043602170398813740b9e056f02b681cd41f320037097a81304026a073307a980104004e00b9010cc3a041f5d00b78036802d40e36019b03928008c02de00b7010c81cec017e06fd057380c640e5e0c3b03db81f0c0676118101a1c09ec04fe0564819dc1c8c0e4a071b039d802fc0336006d03938217c0046016f080781c6416620cb5038b81c540e7e03c7029582e0c1b8209ef0409800c4008201e5009a809ec165e0b39013881cc40e6a0255026f80bb41daa0af3080a81cf20633002300b7801b4016a071b00cd81c940432073b005f81bf415ce036b038c81c7c0e560717005b824240e4e085f080782cc4196a0715018b804a40256056503ef8079404f60f93069d809c42302073503ed8092c0e7e0319039180f1c0a560b8304f780464021e0fcd039840c8609be0d6c818cc1cec1f160817057381ca40e320717038e81edc042e020b04cb808a40e620a19039e81ebc0f5204650122821e41766127304a783ea2062f071b039d802fc0e320b31065a81c5c0e2a0135013f83d4c00820f9301388460400620735012a81cfc13de0f05095f8009c0e660261010d8085c0e6202f5826f82de204c3072301ac80f1c19bd021d842f8175c07aa073d067181edc0e46052b05c1408660e32071f039581c5c00da00b5005b824240e360727042f81c940046016f01d3808640bce05f102ee81cf40e7e07e5086b81cc405de08170232808740476022903db81f0c14dd021d817781f940e32071f039581c5c1212071b00cd8008c02de100f0094804ac043a0229057384cec0f6e0373013040bbe0fca0719038f81cac0e2e0909038d8066c0046016f080782cc4196a071503978118403520f0504f8807541baa0813041c8079403da073307a9804a40642022b807d8290a0433006d039380e9c0e32071f039581c5c016a00b7048481c6c0336085f03928008c02de100f0598832d40e2a0219039781f9c04560129009582cbc189e00fb007c81cc40e660f0504f883a0400620b39008c8204c10720a43039a80c7c245204a307a9808cc03ca0229057381ef40f6e07c307d784384134e02ed0296811a4067a1247075982e44053b0a73054f408ae0432072f03f3801b40e4e03a7038c81c7c0e560717005a802dc1212071b00cd8217c0e4a002300b78403c0476013500a6808a415ce0f5303cd81ef4267607b701b98141409f6072305d28370410261229052183354080e0a7d05c7841ec0e7a094502ab80d14067a0072810cc01b40e4e03a7038c81c7c0e560717005a802dc1212071b00cd8217c0e4a002300b78403c16620cb5038a808ac0e7a07e5010c808ec03da0135011482b9c1ea607bd099d81edc0f86037303918098406fa0ba501ae8370413de1229001882e8414160733095380d3c18090219811581cf400da072701d381c640e3e072b038b802d4016e0909038d8066c10be07250011805bc201e01290095808641096026104cb81bf4043a00b901a78343c06fa0b3f040580e0c1f5d0261840b81c640e3e072b038b8242416620cb5038a81ef40f6e07c3039182e9413de010f05bd81cc2043307e5040b801b40e4e03a7038c81c7c0e560717048481c6c0336085f03928008c02de100f0598832d40e2a03e501f080d3c043a0229010c81ef40f6e07c3042781c8c06fa0ba501c1827bc1f220e94810ec1c6c0e320b31065a81c5c0e2a02330120808741ea5022b8036802d4016e0817039380e9c0e32071f039581c5c1212071b00cd8217c0e4a002300b78403c16620cb5038a821e4128a08bf01f280d3c068a033d00bd81f9404320233011d809041ea60129010ec30140ea6073304f8848a417410219838c81c7c0e5607170484808a415ce07bd099d81edc06e60723042b8081e0702037c80bdc1c9c10f203a7038d8403c0e320b31065a81c5c0e2a0ca3079b81ccc13e200fd00138450c0297013507a9402de0e36019b003681c9c0e4a002300b78403c0e320b31065a81c5c0e2a0efb08ae833040f860d7f039d81cbc0252012b06c2808c400960229057683d4c0f5e073d03a9821e40bce0f0504f88328c1cbe0819020181ccc0e62017b04908445c1af500b583938217c0046016f080782cc40e560719038b81c7c260e03a5049583bec22ba073b005a833041afe072f007681cf416a60343019d8179c016d00ed89838008c201e0b31077d833041fb607bd038b81cac0e3e07190495843fc02de0eef04cb81ccc04620e150742402de0e4e08790011805bc0e320b31065a81c5c0e2a0ca3079b834cc0e6500b58983845740e760727038c81c5c05c602d7016881cf40e7e0b53072780d0c0676081f06eb809841c1e07328036c1c940046016f080781c6416620cb5038a8497405c207c10055801b4016a0fdb0983847841df6115d06608451c016d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73f016881cac0e320717038f8259c12da072301b28084c15ce0d8d065b402de0e560719038f81c5c00760961003681c9c10be072500b782cc41df6115d03e181cec074e0511019d840e41f5e096d005b81c8c1c2a0367039f838741c69033b801d845740e760511085d801b40e4e03a7059883bec0f86072500118403c0e320cb5038b81c540676) (ReplayFast.packedGroup 1 0x677072703928008c02de0673086b81cc408ce040d017480cec0cb203a708c080a1405060ff108fd40cee0e62))))
def a12 : List (Nat × Nat) := [(29,0x1e00c805b02d01520710308124068020), (54,0x2d81680710308124082034), (90,0x7f83e41d80e607203541840bc05a02880f8034), (91,0x1e00b605a02a41200710308124068020), (118,0x3c01680a904c82000fa0710308124068020), (138,0x7e83e41d00d50648304170078), (165,0xa482600b00370100064028008), (189,0x8003f41f20cd06402d015209e04e026011007c03401600a004902000dc068020), (222,0x1f20e806483041700b403e01e00a8034), (259,0xbf05c02c015e0ab0548290110028), (268,0x1f20b805b02d01600ae04400d0050004), (270,0x5c02020ff07803041680a9048821c0f207103781a00a0034), (277,0x5202501180880428134092045), (304,0xff06082d015208e04381bc06802e), (334,0xd806b835419e0c606082fc15e09c04b0248114056), (375,0x3801980c805a02a413009104001f40e206102480dc068020), (378,0x1fe0f6077035c1aa0cf066821c0ac04e), (395,0x2920f806683041680a904c024410007103781a00c205801b80d0040008), (396,0xb803e41e00e806483041700b403c01c40d006102a0140068030), (400,0xff077035c1a00cf06302bc12204e), (413,0x7f03c01d00c905b02d0152098048822010e08404001fc0e206102c01240800340140080032011), (417,0x5e41900b404c01a00b005002480e0068020), (426,0x130090034018409203701800a404c02000c8044010007)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72b038b8242410d210f3083882432062f006d0393800ec01aa007b00bd81c640e3e016f090381cac0e2e090908f081c940026073d018b81cec0a1610f301d380dd41096096709228018408e202ee818bc01ec0026073d03f2801b40e4e003b006a805ec0e32071f00b78481c0e5607170484847840e36019b03928008c201e0065005f81bf40686031f011783dfc0e66035900ea80bbc08e208bb018b8487206b3034f033c8356406ab12bf07304004e00da0727001d8035402f60719038f805bc240e072b038b8242423c2071b00cd81c9400460013039d802fc0686031f0967809bc0e7e0f8b00ff81c440677029500ea407fe0bd208b9043c81c640e2e0bb302d9816b420f601d501a7813340cf20fdd07514004e0226001280bdc47840e36016f090380b7405ae073b039e8004e0a160012803dc0354007611e1038d8066c02de1207003681c9c0e4a00230357802e403fe073d018f805ec05ba073b0285801ea02f7016f0011800ec23c2071b00cd803540d5e0725005c80c7c0686006d039381cf40bd208b9043c81aec240e064f038c81c7c0e5607170484821a403aa107b02d9816d4063206c1046181ccc1dbe072f040b811c41a9e0acb021e83bb41056089700bd8158a063f01e500f6815920633073d043c82fe40b66073b07c5834ea03ff0023001d8478401aa06af038d8066c02de0725005c81bf40d761207032781c640e3e072b038b8242410d2100f0598832d40e2a07e5016b80bbc045e0471045d8353c1dfa01ff095f81c8c13de0213001881cfc00820fb700f2804d40e760d9700a2c0754243a0732806ac00ec23c2071b00cd805bc240e006d039381c940046100f038c82cc4196a0717038a81c840f7a00b9090a8307c07ea082300188079c010606fb078283d4c175e074d0399803540e7a02d70237403560df6014708f081c6c0336016f09038008c117205e9097f81bd40fce013d095281cec05ba11aa801dc1c940046016f001d81c840f7a03190983805140e36019b005c803520633003b039081ef40e4a002300b78403c0e320b31065a81c541df6101b057681cf40632073f0168831d417a21096818cc01b40e4e087908ae81cec16620efb039081ef40e4a002300b78403c0e320cb5038b81c540bba024b070a83f0413de0e75039182d9c06aa071a8125c1c9c10f20721080781c6416620cb5038b81c5401020ca7005e82bac2632072280a2c00ec0e4207bd003681c9c0e4a002300b78403c0e320b31065a81c5c0e2a1307038d8066c0172121508368307c00620aed004183c140e7a0baf039984bfc1892073b02ab801220077006d039381c940046016f080781c6416620cb5039581c5c0e3e0715042f800ec12c200b7098381c6c0336033b00a281e740f7a07b703e181c8c207203c7039d80b74017e024b0782827c41d020031040983abc06c2004101198079404f60ae700ea8075c1f260d3b0138814ac20f60cd1039a83e2c04aa05c905798171c0e7a0b25039783c6c08da033d01ed830240e5e0839039581c640e3e071704b081ccc07e60a43018f812840926047f06fd8273411e6095304484092e0e4603c7098381c6c0336072b038c81c7c0e2e0961042f82cc4196a071503a2827bc191e02e701ac80d3c068a033d06a483d34071a072f023083d041086073d083d83602028b033b005b84c1c0e36019b001d801b40e4a002300b78403c049607f30740805140632073301bd80e0c0f5e07e703f281cbc0e7a0817023682f820707071b039d802fc16da022901298095404660241039a801040822003901c0c2dcc19a204d900eb40dee0e4e085f039581c7c0226004901d3814440bba04af02ab815440ab6093b039e822440fca0aed090f841ec0352072f040b811b407d2036f845a810f2063300fd001383d4c0466022903d181ea413f10145898381c6c0336006d03938217c0e4a016f080781c640e2e02dd017180b5c0e76073d002480e9c10f2094502ab80f94068a033d039980eec01fa002706eb83d4c0e5e014503f38477a0497033b005b84c1c0e36072b038c81c7c0e2e003b04b0801b40e4e085f06e08204c1072024b016e80b5c0e76073d002480e9c0a22087904a28155c06fe0aeb01a281ccc1646107907c38094608460a428125c1c94016e1307038d81c540e2e07190598832d413de003106e080cec0336003b003681c9c0046016f080781ca40e3a0319039d802fc0082023300f2809ec15da02290736834ec04e2073d03d781f8c0fc20fab07c58092c04a2087907d48319a06330725005b84c1c0e360715038b81c6416620cb504f7800c41b82083903a38066c0e56071f001d8258400da0727042f8008c02de100f008980e9c0a2203770356802e400820c09011980c6206c30725038d81c540e2e07190598832d413de003100cd81cac0e3e0961003681c9c10be0023080780b440d660369081c80e9c1f5d033b805b84c1c0e36019b039581c640e3e0717001d8258400da0727042f81c940046016f080782cc4196a0715039f80b4406760dc104f7820e40062036901d38144406c20377039881ab41acd0369838d81cec017e118101b2c09ec008103618233837041072081303a380b44260e071b039581c640e3e071704b0801b40e4e085f0392805bc201e03a701bb80dfc0d5a00b90325839d4266a0c0904b1831640e66035d81f9810d20677073f0168802dc260e071b00cd81cac0e32071f038b800ec12c2006d03938217c0e4a002300b78403c1d02035d028880cec0d5a064b086b81cc408ce02e9018a8352410aa072f03f384a941e81035d838d81cac0e32071f038b825840e7600bf01ae40cee201e016f001181c9400da0727001d802dc260e071b00cd81cfc05a20361039581c640e3e071704b08217c1662033b04d880bc41d5a0315086b836fa06c3071b039581c640e3e071704b080304074e073b01aec46041a2e0d15013d81cc40e46004101adc00e41f2d033b83f981cfc05a200b7098381c6c0336072b038c81c7c0e2e003b04b0801b40675) (ReplayFast.packedGroup 2 0x1207006a801ec062e067501b081cec0a1a06fb023a805ec0e32071f039581c5c121211e1038d8066c10d2072500118213410720315018881fd42536082b017384afc068a02e904068202405e20723039880f6c1f6a073501bd81cf4072e01d500eb8391c09420fbe81cbc090403d2038d868d808ba06f707e508558243c045d0361823a81c640e3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d3823a81c640e3e072b038b824240e360869039282cc4196a0715040582bdc1b8209ef05a1800c407b6004107e980794117201d5085581cf2078f006d0393800ec02de) (ReplayFast.packedGroup 0 0x3d586b5815741c7d))))
def a13 : List (Nat × Nat) := [(9,0x1fa0c805b02d00e206102480d0050020), (29,0x7802d81680710308124068020), (61,0xb605a01c40c204901a00c0052020), (106,0x5b02d01500710308124068020), (162,0x2c014807883b01c00d005a024410007d03401840b00540280124068020), (189,0x1e20c105a02a41020710308124068028), (255,0x16007f83f41e80f106082d012208804001f00e206102c0140068020), (293,0x8883fc1fa0b405401a009204001b80d0060011), (296,0x6c8324148094046022010a049), (395,0xc805b02d00e206102480d0060020), (396,0x17808003b01b80d506082d010007c034016006e034), (399,0x5841900b404c01a00b005002480e0068020), (413,0x2c00fd07002000fa07503081600a0020), (426,0x3c41c20b4050024411e08803881bc068010), (428,0x1e20e106082d012208803881bc0c2034), (429,0xcf06482bc15208804380dc032017), (430,0x7403601aa0d00648318110085), (432,0x1f20f106483041680a904880d0050010), (434,0xbc82600b0038010006402c008), (436,0x7c02d013008003f81a00b003701a008002c008), (439,0x3ac1b80d0066831011804c), (445,0x7883801920b404882000fa07103701a00c205802800d0060020), (448,0x16007f83d81ae0d5063025810006102c01580a0020), (449,0x7f83e01e00d506482d013008704001c40d806803081600a003701a00c0040008), (454,0xb804b815c08003881b80d005001b80c005e00e), (459,0x58415c08003881b80d005001b80c005e00e), (483,0xb605a02940e206102480d0060020), (489,0x1e20e006483041720b605a02a414e098048823c10006102c01400700340130080020008), (490,0x4001fa0f107603981aa0c105e027813808703e01840ba04d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6900158371a00e302ef000982cc41df60055038d801b40e4e130f0011805bc201e0719065a81cac0e2e071f038a808c404760071049581aac2526034a8038c05bc00460725003681c9c16620efb03b6808c4046a0305080780074055207e700098013c00a6130f038c832d40e520717038e81c5420ee0bcf093c802f400e2079f03c081e0c0e760f0504a281d841682073d039180b5c03520299064d80f540e7d02ef800982cc41df60055038d8013c00a6006d039384c3c0e4a002300b78403c0e320cb5039481c5c0e3a0715039781f9c0eda02ef0118808d40476023d015480074171a073308ed80c1407a607230199841dc179e1279005e801c40f3e078103c181cec1e0a0945064d81d840e7a073f016b806a4053203d58657808360fae020d06e540cce0e360b31077d8008c02de100f038c832d40e560717038f81c54074a092b019984a4c0962034a81e9c08d404620b31077d81db4261e100f038c832d40e2e0715002d82d0413de0f0503f9839a41dae00f90969837d4074a00bb0745812cc0e750305859883bec201e0719065a81c5c0e2a085b042f81c8c179e0b41092f40bbe16620efb039781db40fce0013002a81c6c00da07270987800ec0e4a002300b78403c0e320cb5038b81c5415da098d062481cf405c601cf016881cec10f20b53039f82d9c10be0723098c8016c16820f05076b8087e01f2010d80a3825aa00f7003b0009801b40e4e002300b781c6416620cb5038b81c54260e0865078381c6c00aa007b010f82b941b220773040981cbc13e207e7007c804340476014d0852830ea021b0013098381c6c00aa006d0393821941e0e007b010f836440e5e0715038c82cc4196a071705728204c13e200f9039581c7c0fea0e6903f3821140ee6085106f781c940172019b001d8008c02de100f08a1804c414c60421021381cc4021a07350113808d4047a0e990653801f425a60b8f08ef81a1c00ce0723039e81ccc14e20e2a8113c1f9c0e4e0c3b0116849d405c602170110c1cfc13460722810fc1c94260e071b005c8066c00260f07003681c9c10ca003b0011805bc201e07190598832d40e560717038f81c541212091501828307c220e0137057681cf410f201770397822fc08ca073100d5849d40e66073f02678324c17f203ae80bbc01b40e4e016f0011800ec0e2a07190598832d4260e071b00cd81c7c0e56071704848403c0e4a00b9048a8441c15da073d043c8307c026e1143000983c1c10ca0c49061d8313c01f2073b017180b440e6609f101f181cfc0aae07f901dd80f2c1ac5007b839284c1c0e3600b900098015403360f07003681c9c10ca002300b78403c0e320b31065a81cac0e2e071f038a83dd406260909048a8205c10260c1f0397827c4026e12ba801dc004c0e4a002300b78403c0e320b31065a81cac0e2e071f038a84784240e0869038d83c1c03360055001d81c840f7a00b9060f80964026e007b07ba80c4c122a081704098440c2285007b838a81c940e320b31065a800ec0e420023038b81ef4201e11e1038d802e4183e00a7011a8066c02de1207012c8004c00aa0f070434801b40e4e129b0865801ec100202e7095f82a5c0e460ad707988035605c603e2803dc00ec0e42072500b78481c2196129b038a81c6416620cb5001181c5c0f7a100f08f081c6c01720c1f013e804dc014e0083011a8066c04b20013002a83c1c10d2006d039381cac0e3e0dc104f78440410260de5001881cd40ffa091505df8010c140a1143008c8043c0e6202ed0391803540e5e08bb021e8110c10fa044b0226810e404420f31010f8084c00f6073f03998177c02ee054d04ec813ac0976056f054983724119a04968110c1c8c0e6a07bd016e80b8c05ae02d1011081cec0a9a073d039f82b5c17ae017b82cc82f2a01ab073500cd8008c02de100f03f38313c0e66007b016e80b440e760123039f401ee0e6a022f010981cfc09be0b7302b78386c0e75003b8009847840e36005500cd805bc240e0f0703928008c201e07190598832d40e560717038f81c5412120acb06ae81cbc0e62003b03de81abc01720b2f009b801ec253610cb003e81e041cd20f0500188347a00f70023038a8403c002611e1038d8015402de1207078381c640e2e071f0395824241aba07310598832d41596072f00cd800ec0d5e0b2f00f6808ec0f7a07e70434801b40e4e0ae507ba8204c0a82053903fa800542572073b016e808ba0077016f09038004c1e0e11e1038d801540e32071f039581c5c12120acb039781f9c1aba073100288013403360869003681c9c0e4a00230807805ec00760ae507ba8204c0a821261029c81fd404760bd3095c808bc0f6e0722801dc05bc240e0719038f81cac0e2e0909056581cbc0fce0d5d0398847840e36019b001184a6c00760e81017280b9c257e00f9039181edc045e0237011e8270c1ee210e6801dc1c640e2e071f0395824241aba073108f081c6c10d2100f0598832d40e2a0dc104f78204c10720de500188043c1fca05410505801bc170d0013803681c9c0e4a002300b78403c0e320b31065a81cac0e2e071f038a800ec23c21207038d8066c01aa0909003d81ef40f6e0723000984a6c05ce02ed06e0827bc0e62083900188043c21e6073b005f80104210a0135003784b7c01590013803d81f0c0076022703de81c640e3e016f090381cac0e2e00d50484821a423c2072506a780f4c1b820813018a811dc08ea02ef000981cf207a70719038f805bc00761207039581c5c01aa09090434801ec0f860d4f039781edc0e4607bd03ce81e6c23c2071b00cd8008c201e0e81007c80f1c00261263039e805341a8503c78434811d40a1a0ab2818bc21341335007b838c81c7c02de003b090381cac0e2e00d50484847840e36019b0434801b40e4e0725080782cc4196a0715003d805ec062e0475033a81bec0a1a0361039d802fc078e0b7105c381a3c07a60d4f018a823e40e5e085504288204c102a033d01ed81f9c0fea09f106f48118422c20f41039e80f540e65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e7065181ccc01fa0beb04fd812dc11e20e5a8015c0bbc00260b31077d801540e36006d039384c3c007607250011805bc201e0719065a81c5c0e2a07e703b6801c415da098d062481cf405c601cf00e880b440e760879045f8328c0e7e03ab05a982d9c0e660b3f04248217c0e46131901dd80f2c16820dd705ac837c413de0f05078e83b140ab2) (ReplayFast.packedGroup 0 0x38c05bc201e072b038c81c5c0e3e))))
def a14 : List (Nat × Nat) := [(9,0x2d81680710308124068020), (21,0x16c0b404801c40c204d02480d0060029), (29,0x3c416c0b40388184092034), (56,0xa404a41fa0f906683041780b805a028013208704201f00e2068030812406802400c0044018005), (61,0x16c0b404882380e206102480d0060029), (106,0xc105f02f01600a004081c40c2040), (134,0x9483300d805c0268124088011), (187,0x5b02d012208c04481c40c204d02480d0060029), (189,0xff07c83a41ae0cf06302e412c056), (262,0xb881fc0e2068033811806e026), (271,0x9483300d805c0268124022005), (272,0x10006082f01680a003f010006802e), (275,0x2e00f005e02d014007103401840a004f0268100068030), (375,0x1980b605a02400e206102480d0060029), (386,0x25011006082d0162090034014009203701a00c005200c), (395,0x3a015e0a9046822010e028), (483,0x1e20c905782a412208e044021c050010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4903988010c00c6073f0168849d4042201b90096808dc047e02cb00ab82714021e07d504f780b9405ce0fd7039181f1c1385006380218019c00da0727059883bec10ca071f000983c1c0e320717039582d240e62003b0011805bc01be072f003182bb4120602268031c037c0e5e00430033801b40e4e0b31077d821940e3e0013078381c640e2e072b05a481cc4260e071b00cd84a6c0e4a002300b78403c196a0715011d82cbc01f60723017382d1413de042900188043c13fe00630037802b201f7023d039781cc400261307038d80144009a0067094d83c1c00da0725080781c6416620cb5038a803ec0e7a0bfb078283a040062010f009ec01a413fd00fb83988085c047a0237039781f9c253607270432821e4157605d701f18270c1066078f03c983aec1dca12fc806fc010c00ce006d039382cc41df60865038f8004c1e0e0719038b81cac16920731098381c6c00a2004d00cd84a6c007607250011805bc201e0cb5038a82c84187200df03918085c1a3a01290868806ac021e073304f783c140e9e0755007d808dc047e024104e181e5425fa01af00ab81f4c03ba02dd017180b5c0e760be9039e403ee15da0ae7039e80b7405c60879065181cea01bf1307038d8066c00260f070033800ec00da07270011805bc201e07190598832d40e2e0715017382aec13de073d0087831ac15d900438033801b40e4e0b31077d821940e3e0013078381c640e2e072b05a481cc4260e071b00cd84a6c007607250011805bc201e0cb5038a81e6c0f3a07bd03db81c840e4602e705a28370413de0747041c800c4021e012d039f82aec0e7a00df061c804ac026a027f0505801bc06fa00c101d38010c0e76122907bf824a40e6500df803380bec0e421307038d8066c0e4a002300b781cbc01be00fa8096c0b441b9d00fb839781c540e2e07190598832d400ce02e704f78043c0e4a1307038d800c41b82083900cd8004c1e0e006d03938008c02de100f055d81cf4035200bd007d8290c2452004301d4802fc1936073a806fc1c540e2e07190598832d405ce09ef008784c1c0e360031094d8403c026a0a030597801bc085200ac805ec04c40103014d05514019e0026006d039381c940046016f080781c6416620cb5039581c5c0e3e0715003381eac0f7a07b703e183f6c0e420723077d81c6c1e0e090900cd83dd415ca0d9104268204c0e5e07f504f88323c13360ba5007c81cfc085200c101d380b4425090067801d8004c00da0727001181c6416620cb5039581c5c0e3e0715003383f6c0e42071b042f8015c00aa0efb048483dd415ca0d910488821440ee6084d040981cbc0fea09f10040830ec05ba0de701d381cea0103016f0011800ec0e5e00f9003d81cf40fce0719038f81c840e56071705988004c1fb6071b002a83bec1212005700cd801b40e4e085f03928403c046e023b011e80a140262012900a08477c027a0a63021481ccc20f601cf039882e1c17a6031900a780d9c0e460bc302eb81cfa00f70d6105764019e00760013003681c9c0e4a002300b78403c0e320b31065a81cac0e2e071f038a801ec1df60055098781c6c05de002b0033808c4046a023b01548020420ee0bcf093c802f40f46078503cf81e840f020783039d80074060a0f0504f882d4c0ec20003039e81c8c05ae0c9b039f8037c11e207f903fe831b41746012d076880674039a07330124838a4052e097901438091a01bf073d040c81c6c16a21291039984304034e1317084f84c4201030067016580aa4050a0241011d801ec005602ef000982cc41df60055038d8013c00a6006d039384c3c0e4a002300b78403c0e320cb5039581c5c0e3e0715042f843fc074a092b0949802040e7a00df064981eb410ee01c706e0827bc1e5a031d06108292c235901c783f28004c00aa071b003681c9c261e1293014280904009e00530740839a40ed20a1300e382ed41fea033880e3c0b5c00da07270011805bc06520323039a839c41e2a0c9b07eb81e1c0e4500df839e80b5c0fca0717038d81cac0e3e07190495801b40e4e03a5042f8004c0e4a071d039f8037c0f5a0843043b8388c13e609db04f484c541262029903998071c176a0e8504e28203c1c0900df839e81c6c21fe02d700b7801b40e4e0717039581c7c0e32092b094981cfc1b6603a5042f800ec0026072501f3836ec01be0215039a806d411b6092f014481ccc1fae0bb5019183a12042b0717038d81cac0e3e0719049580e94095203350926823ba01030727043c82d4c1bce0c93039d81cfc00e300bb046b4019e00f6002b01778004c16620efb002a81c6c00da07270987800ec0e4a002300b78403c0e320cb5039581c5c0e3e0715057681cf410f203ad00388217c074a092b05a98379c192603e7039d808a415ce073f005d81e8c0f520213010a849d4259e07230398809f404f2027f01e280ee400fa001d05ac8018c00ce0e75078280e2c10820ae905d58040c084a0cf88038c01b40e4e007b0177805bc0046003b057680eb40e7a0b31077d81c94201e007100408092c179e073f03d180b44131903ad839e821e403320195039d8382c0e650071803d80bbc02de0023001d82bb40e7a08bf003681c9c10f20013059883bec00aa071b098781c94201e0719065a81c5c0e2a007101d680eac1956073b00f3809f405ba0c6108c0809c415ce0f8b039f828d4176605d7055d841ec10fe04d3026481c8c16360aa1010d80eee19a20b288038c01b40e4e016f0011800ec15da073d043c8004c1662007b077d801540e36130f03928403c07760723002d801c40f5207a103c98005c131a0bcf01718029c11ea00a081ddc1c9c10f207190598832d40e2e0715042d82aec16a60de7096681cfa066700bb00e8c31dc24f1007180b78008c00760aed003d80bbc0026006d039382cc41df6130f002a81c94201e0719065a81c5c0e2a005b073382d040e6209ef0782839a41dae0137013e801c40e7602dd081a82b9c1ce2073f010d8400c1a610071809b81fcc0e7a0879038d8008c00e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x865078384a6c0e36019b00218242405f20801048a80bfc0e420dc104f781ef4219600b903fd81ff400620177060f8441c0e5e0a0505768043c0e7a0731043c822fc1e3202eb04908215c075e0b5902f3821ac07c50043800982cc41df61307038d80144009a0067094d83c1c00da07270432800ec0e4a002300b781c64196a072b038b81c7c0e2a) (ReplayFast.packedGroup 0 0x21c1c9c0e4a002300b78403c0e320b31065a81cac0e2e071f038a83bec260e))))
def a15 : List (Nat × Nat) := [(33,0x3c016c0b404781c40c204902000d0042010), (51,0x2d816808e0388184092034), (56,0x17807c02000fe079034016006e029), (61,0x3c019807d03881a00c2050026811006000c), (64,0xa483300d805c027813408800c), (94,0xcc03601a00b8058028013c09a0490230110018008), (150,0x1e00ce03f81c40d0061028013c08c00e), (158,0x171043011806e02f00b0038010007), (232,0x15501f00a804502000f2076034016007003701800a4014008), (409,0xaa80f8054022810007903b01a00b003701800a4014008), (470,0x66830416807c0308164092034), (477,0x10007f83b817c07903b81840be037)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x127101d0825140e75005383918005c001e072703e18001c0046016f080781c6416620cb5039581c5c0e3e071503f280b5c045e02310119808d4046e023b011e809041f821307043281c6c0336004300048000c0016001904f783c140e62004f05c081c8425320e69093883b5c0742073b00428284c0f5a07d1093b815a2009f0bfd03974010e260e071b03918403c0e320b31065a81cac0e2e071f038a842dc0f26076903b6802741e0a09f1039781d9c0ec6005d00958011c0e42064306104003e0f8600070011805bc201e07190598832d40e2e071501098085c0e7e0731000e81cf4001e000300488022c13de0f0500218481c180e0e408021c1da4000e001d039e81f940e4e03c103e18008c201e0865002180f8c167e07ad01d080e6c0e4212990734825c200871307038d8066c05ae07e503e18008c02de072b038c81c5c0e3e05df02f082bb408c2023505c083b5c0e41000f80038084c0e7e001d039e80b5c0e4e03c1010b81cc40f86002300b78403c0e560719038b81c7c001e0fdb039081c6c10be039b00cd82cfc192605df02ee8178410a60851057684ad41e52073b012081cbc0e66115d00ea82e0420f60b7f06e0400760e4e03c1043c8175c207a03e3039d8219422b9000f83938001c0426073f01e081f0c0046016f080781c6416620cb5038b81c540fca000f002e8021c13de0f05073481da4003e0231050b82bb40f5a120704348177c07c5000f83938001c0426073f01e081f0c0046016f000781c6c0336001d01cd82cfc0bbe05dd057681cec22ba00c7032581bf2003b000f038d8066c05ae072700038084c0e7e03c1010b81cc40f86002300b78403c0e320b31065a81c5c0e2a001d05768481c10d21219033c819d40bbe046b039d80f8c237a0f6909388214c063e0e39009b8487403a9001d8118808d4123210b68007c0b5c0f8600070011805bc201e130708f08003c01da091a800bc1c9c0e4607c300038008c02de100f038c82cc4196a072b038b81c7c0e2a0055038d83f6c260e11e10007808c4046a0043039e81f9405ae005f010981cfc16ae0c7b02ee81cec03320017000e81e840ed20f0504f88017400f2007d042f824ac25f612e8800bc0904046a0727002a81c6c073a0fdb00278014c0e320b31065a81c5c0e2a0017000180244011609ef078283b5c1cd2085f02b48284a00bf0043039e80b5c02de0023000381f0c0e460055038d8003c046e0235011884c1c1fb60727080781c6416620cb5039581c5c0e3e0715001d8000c001609ef0398839a400c60055038d83f6c0e2a0717038c82cc4196a000304f7839a4000e0327000581cc41e0a0017000680b5c0fca016f001181f0c001e023b0118847840e4e039d09838403c00b6036d00468021400be0cf1050982fac0f960733055c8201c01420f610636803e4033a019900c881cbc0e760735070b83fac158500a18011808ec0e2a07190598832d41e0a016f038b827bc0e620055038d8001c19e20beb039983f6c1cd20327016b80b2c04820231039380e74009e00530807802ec0142073f063d80f0419fa039307eb815f41e2a07348050c1c540e2e07190598832d413de0055038d8001c0e4e00230782805bc17d60733055c8201c05ae004f002981f0c00da00a0805dc1fcc033a01250745837d201430731098381c9c201e07190598832d40e52071d038a833e4069601010397832bc056a0d9505ab401b6036201b500374010e02de0023000381f0c0e460055038d8003c0596023b011b808d40462130707ed8013c00a60727080781c6416620cb5038b81c5416c2073f01688084c0076000d000b8000c13de0f0507348002c0e62004303f2801b400f2008d00428017c251e0a1305f581f2c05260733015a82ae4039201b100da8201c2002006f865983b4a00db0fdb0003805bc201e072b038c81c5c0e3e092b066281ac425890043802a81c6c1fb60715038b81c6416620cb50001827bc1cd20007039382d840e7e02130168805bc004607c30007808d4201e072b038f8010c00c7007904958331406be0cf109624010e000e0055038d81c540e2e07190598832d4000609ef019383c140e4e0b61039f8084c05a2016f001181f0c001e02cb011d808c423c2130707ed8403c06da008d002f833c417d60733055c8201c0086072f06bb80734069500438011805bc17d60733002a81c6c000e072705b081cfc05a2087901ce84c1c009e005303e18403c0e320b31065a81ca40e560717038f81c740e2a03ad045f8385c099e0cf9080080d2c1c460bf90081804040e760921042480f9c076e03bf0410827d40ef609dd07eb827ac16b609df04f38278413c6074103a182b8c052202b5015c807042295003b800e81e4c0ed2009d0015c01741e09000f88f081c9c15da073d05b0832940e7d00078011805bc201e006d03938004c00760067002180154261e07c3038d83f6c260e02ef00158001c0e62000f00378018c01420801075b401be0e36130707ed81f0c0e4a072b038c81c5c0e3e0231011a80074017607a1049582f3a00c707270576849d425b10007838d84c1c1fb607c3039381c9400de0007057681cf401be00a1042d80bcc16a60dc1039d84b0400c500a1839381f0c15da073d043c81c6c1fb6072503918016c029a07a903c9802ec04520c5d005380b8c0e7600a101d5823d2029b0fdb03918016c260e07c3039381c6416620cb5038b81c54003a0f51098c81cfc021f085f007dc0e94192500df800680bdc0e450007838d84c1c0f8607190598832d40e2e07150118808d401760ffb000e8001c13dd00bb838d83f6c0f86072503d081da4258e0bce8037c4c1c1fb607c3038c82cc4196a072b038b81c7c0e2a092b0400827bc000e006f0118808d4003a00b983d082f3a00df0715038b81c6416620cb50400827bc000e0dc103fe820640e56071f049584c1c1fb607c3039382bb40e7a0879045f83c74124204c3003181cec075605e706ba836bc167d006383e1802ec18ba107506804010e00ce003b0009801b40085) (ReplayFast.packedGroup 2 0x2300b781c6416620cb5038b81c54260e0865038d8066c00c60ae70118808cc046e023b0021800340006005f04f74018e16ca039905334017e260e071b039382194000e001d039f80b440046016f080781cac0e320717038f808d404760241002f80e6c06be0909062d83ffc23f5005f898381c6c0e4e0865038c82cc4196a0717038a81c842532))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2300b78403c0e320b31065a81c5c0e2a001700078014c0e7a001d039f80b4400be1207003cc34241c81005f80038005c00a6073d000e81cfc05a20723000781c9c0f86) (ReplayFast.packedGroup 0 0x7c1c8c000e))))
def a16 : List (Nat × Nat) := [(3,0x16c0b40388184092034), (7,0xb405702800e20610248100068011), (14,0x1fe0fd05b82d01400710308100068020), (21,0xaa802f014809c014004), (29,0xaa812e08802b812006e02800c005e0290088038014008), (33,0x14809704602200b405702440dc06802c0140092034018008002200e), (39,0x5301980b403e81b00c205002480d0018005), (49,0x3f41e20c105b82c0140040), (54,0x6301fc0cc06102f813808e03a00f0070014006), (55,0x3180cc05a02b013808e03a00f0070014006), (60,0xaa80f0048022810007103701a00a002f0100044014008), (92,0x9402a00d003701800a401a008), (111,0x19e0b404780d002200f), (125,0x7f83041780b00548280132040), (135,0x3fc1820bc0548280132040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73f03988021421a20b39008c833640e690085800381cfc0782073103b681cbc0e2a07190598832d40e2e076904f883c14069e1307038d8066c061e0303018380c2c00b2016f08078454c010a073d016b8245c15b601d50399819c420f60aef06fd81024109e0735057a83d5a010b073f039780cf4068a0307038c81c5c117e05d7047282484245a05ca8004c003400be0727019e80d14069e0241011e808ec04621307038d8066c061e0303018380c2c00b2072303e18001c0046016f080781c6416620cb5038b81c54003e000900018002c13de0f05039881fcc010a073d004480244081a009d06fa8009c0e6612ff0337802840fce066d00a0402860e621307038d8066c02de0459022d8117c0ce20dd1039f4027601f200fd0049c4bfc0e6500918011805bc201e012905e282fac0206072f0045c3d740e650089811d808cc260e071b080781e040eaa075103908450c008e035f0322829b2010b0241011d8008c02de100f038c81c5c0fca02d7048b81184177601d50399841ec035201ad07eb81de40f0e07cb04108284c086e0755046880fa42285005f811e808ec047202370119808c4260e071b00cd80034060e030b0186801640e4607c300038008c02de07190598832d40e2e071508768017c0e7a07e503e780274010a004300018002c003209ef078281cc406be004f0045831341f4200c300628022406fa078505094022e0472009d001184c1c0e36016f087680b840482019b03e18001c201e10ef032e80e6c0c92065f04ca8389c06fa107b00818213c12410085802f81cf40f9e07e5001184c1c0e36016f0876808ec04720231000680c0c06160059039181f0c000e100f038c82cc4196a0717038a802140e8a076904f7830bc06be0093004583ffc18ae0a13039a819740eaa09388042c1c8c042e0731010d80b840482023b098381c6c0336000d018780c0c00b2002300b78403c0e320b31065a81c541e0a008508778197403ae10d1033084ada010b0023098381c6c02de10ed038a81c6416620cb5038b827c410720f0503918084c0472005f039e8027405c20241011d808c40336000d018580c3400b207c30807831341f420f470061803140e76037702888434416720091039a4017e05c20241011d808e4046e0233011884c1c0e36019b0006801640e4607c30011805bc201e005f0021830bc04260217010d81e940eda07310397822fc00a603d908e38261200bf0023098381c6c02de10ed0170808ec0466000d018180c2c00b2072303e18001c201e07190598832d40e2e071500018002c13de073101af83ffc0e6a12f50206819cc14da065d07b180cbc260a0949039d8005e0a2213208006c1c8c0f8600070011805bc0e320b31065a81cac0e2e071f038a8003c24ba02e1000b84c1c0e36019b002f808c404660237011d808f4048210ed043082424014200850021800340006000b000c827bc1e0a0731070c82e0406be0bc5007c844640fce014107ff8119c081a01d7033681cd4036e045a8042c005c260e071b00cd81f0c0046016f080781c6416620cb5039581c5c0e3e071501098085c04360731004281f9c0eda0c2f00068000c13de0f0505c082f1401f201410233810340177066d022c402160e7e073d000381cbc117e0085002940286001e002303918005c260e071b00b78017c21da023d011d808e4046e023301188066c24ba07c303f280284008600bb039d840b41752065d037e402ee00460017098381c6c02de10ed000380e8c0176064b0288848820177125d017081f0c0046100f000b808e4013a016f011e84c1c0e3610ed03f280284256a072f010b81cc408ca0231061781dcc04260719038f81cac0e2e09090430809040476019b08688496c21d2073507d08024623d200908050c1c6416620cb5039581c5c0e3e071500018002c003209ef078281cc41702004e8048c034401ae11c7039f8001c0e6a0577000b84c1c0e36019b0170849740f86016f08078085c043600930398830bc083204df08d781dac0b92032b02ed844ca00bf072300078005c260e071b00cd849740f8600070011805bc00be073d0672819d4013a0757081680242013b0663098381c6c24ba07c300038008c02de0bd907a3802460cb6073b0046c485c244d0087898381c6c24ba016f009d844bc17b2073b090b84c8200bf072300078005c260e071b0170849740f86002300b78017c15ce0c8501178198c0d0a072f03d381ea4102e04710046804ec010e0aa504c2402360e5e0471040b819d40cf21307038d8066c0f86002300b78403c0e320b31065a81c540252066707ae81ccc265200fd00f184452010f0869033184c1c0e3602e1092e81f0c02de100f009d804cc2262098b0617849cc0e76120d09904017e002e1307038d8066c05c2125d03e18008c02de100f039481c740e2a0213010b8086c0416020f039f81cc400be06630434819e40cea046b0342822e40ba6054d090b81cec205a113101a180c7c0eae094d0094809bc04e20bbb04c58495c01ae07db03f581f341961005f810b81cc40426073f010d8005c260e071b00cd80b8424ba07c300038008c02de100f073683394045207af00428014c03ca01ed002f821940cba0de1006681592010b072f02328205c260e0719038b84b8c07a203cf04908357c10f60ec5051a81ffc091a0eb103208190c00fb089706914014e0e5e0465040b81cfc260e071b00cd8001c0046016f08078014c0ce605d506188136c0b92066502b88450c225e073a802fc1ea40f4e01e300f5830bc012609848029c1cbc08ca0817039f84c1c0e36019b017084974000e002300b781cac0e3e099500eb841ec19a20ff7049082bcc0af6057102bc815f41122073b039a80fac225e12f4800bc0b8424ba07c300038008c02de100f038c82cc4196a0717038a84574240e0e410677833340e760cc1011881cc40e5e0ce5057381cf40426021b039f815c4002e0bed08e382bcc09b60cd1026f823dc03ad0017839f815c40e7a05d1043c80f0419460af303998136c1f49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbbb011483f5c0cc60ad5001680e841dcd005f816883f2403ad0019800c81cfc05a20d8a800cc1c640e2e0cd1026e8075c15b601db041080b8c0e7a107b0439816b412b90009898381c6c0336000d018780c0c00b2072303e18008c02de100f038c82cc4196a07150118808cc046e023b01208017c0e4e000903b4800641e0a004301098085c0436) (ReplayFast.packedGroup 1 0x16c04ac0ef2087301db804d400be073f001680b7405c6073b0042c15c40b91002d838a81c6416620cb503b483c140ed607a9098381c6c033607c300038008c02de))))
def a17 : List (Nat × Nat) := [(4,0x17105a02b81220710308124068011), (6,0x5a02b81400710308124068011), (11,0xf906482d015209102080e4068019), (12,0x5801c00df06783341820b404f02700e206102c0140068020), (22,0xb4e1700b003b81c00de06403041760b705a02c013c09103881a00c2058028012408c034010004401a008), (41,0xb003f41dc0ec06782f816809103f01c40c204c0248104068011), (62,0x1ea0d40640314108044), (66,0x8003fc1f20ee06f02f816e07e), (67,0x14907f83c41800b404881f40e20610248104068030), (69,0xfd06803341880b40460150098034), (70,0xf907882e016e0b403881a00c20500248104068020), (72,0x14807e83401900b404601c40c205802480d0022005), (73,0x3f41920b40488150098034), (93,0x3b81a00cf064831812208e027012c092011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b0397811b4102e04fd028381c8c06ae0719038f81cac0e2e0909042e82b9c18460aed01b981ebc0e7a12ff078781ccc0206039b01de821e406fa0125064880f9c0e7e0345019e849d41abe07308092c4c1c0e3600c7039781c640e3e072b038b8242410ba019f0089819241a920c390076820ac07be116e8081c1e9c0f5e072f08ae84c1c0e36019f016e8044c0e4e102d054d803a4193e00f1007684144137a108d0080c05f403a900ed8397811b4102e085d061c830f400be01f68050c1c840e46085d042080dcc015a12b2802fc41ec09de01d48004c0b7422ba1307038d8014c018e00cb0816805bc033201d700ea841ec00be073d080a81cbc0fca00a1038c81c7c0e56071703908242410c207c300038008c122601b900e081cd40e62046500628370407fa0839089080df40452035700044031606be0ca0802fc1c640e3e072b038b81c841212086103938001c02de0879064881cfc122601b9039a81cc400be02ed01ab80df4138e0dc28050c1c640e3e072b038b81c841212086103938001c24421307038d805bc0e660edf060281cbc0e7a0817045f821e4181e0c91039f806e40e620019049080d5c14ca0c468029c457405ba019900b78014c0e7a00c500768245c014207328076c4c1c0f86002300b780904063e067505764031600a6073d03f284574260e02dd00cc81f0c0046016f0339819e40dfa02288050c014c0e7a07e508ae84c1c0e3602dd00cc8044c0f8600070011805bc201e072b038c81c5c0e3e01d500eb8405420f6072f040b802840cea0657045d811c40dfa034303ab848741bf6022f01388479c026a03fd0157833b4019a004103fa81cfc0c8e035f08a04028622ba0053039e840540e5e0817016e805bc033201d703f284c1c0e36011303e18001c0046100f039581c640e2e071f0062808a416da09090076808cc001206fd0020841a40ca60189080281cd200a7115d016e8066402de0101005083e2c00a6067f019d4028622ba1307016e80664022607c30011805bc201e026f005080a1404f6027f01a1803b40cea01028080c4574260e02dd00cc81f0c0046016f018f819d4018a00ed00924014e22ba1307038d80b74033201130011805bc02020679033a8075406860757083d809c4223600530099c1cfc025308b9051a404060e560719038b81c7c018a090900804014e22ba1307038d80b740f86067900298075c0e4e02b1077440496260e100f01208079403da031f0081c39b40e5e12ff086981cca020302dd008984c1c0e36005500cd81f0c000e002300b78403c0202022905b6808cc0dfa0ced0020800fc0ce6064503218075403ae017d0338806240e66073505b984bfc0942041f05224040605ba1307038d801540336016f080781c6416620cb5038b81c540f4607a903f3804040ce612ff00ea81ccc02f2017d099e800fc13f209f08080c1f9c0e5e07e103f181ea40f5e02dd008984c1c0e36005500cd81f0c000e002300b78403c0e520719038b81c740dfa036b01a181d5c15ce001f01388446c0fba07eb050c8091401fa073f093a840d4055e073103918075c25620e9701a380cfc1e8900fd851a8336c01f304c900ea403b605ba0113098381c6c00aa019b03e18008c02de064b03268193c0dfa0343018f81d5c03aa01d705768317415ce026f0138841ec0e7a07af015783e2c223611368066c0194000e0865004884c1c0e36005500cd81f0c0046016f080781c6416620cb5038a81c8420de00a1004e83e2c018a0679033a8075c068606770138833b400a6073d03f2808bc1dfa02af08a281cfa00a71307038d801540cf201d5014a8014a018b0715038c82cc4196a1307038d81f0c00aa100f00cd8008c0e42104b0837805bc15da126d062e81cf40f4607a906408007c010601370020815940eba12ff0814402860e42073b098381c6c0f86100f0770831840cea0342804ec079403ce10248029c21e4260e071b002a819e40bd208b900ea841ec0b650019800680c34000e001900298024605ba02d7016880b840e76073d039f80166073e103e8029c00340032033d01a280d3c00121307038d8066c061e0307018580c3400b2072303e18001c0046016f039581c640e2e071f00ea8075c20f60053002f81cf40fca0aed06ce8245c0352002d033b81cfc0e66072f01e08177c1fee08bb02a68172c2416095b057d4017e001207c30011805bc00be0089834282bb200bf0879000680cf4068a0009018780c0c060e030d002c81c8c0f8600070011805bc0e560719038b81c7c00be05e9032b819dc117205b50911816cc11860db9047e81a040112051b04488226410ad0089845c81cac0e3e054d022a82274146e008784498158a00bf0879038c81c5c15ce0229010981ebc203900538004800340e4607c30011805bc0cc603d907368339415ce0229039e8084c043607af00294006600320009098381c6c0336000d002c81c8c0f8600070011805bc0e320717039380b84010e005f00eb819e4068e033f067282b9c0e7a021308454021e0e4e02e1000484c1c0e36019b000680c3c060e0059039181f0c0046016f010d800b415ce07a703f28147c0e7a0aa500438261200bf0727017080064260e071b00cd80034061e0307002c81c8c0f86005f03d781e9c0fce07e5039e8021c130a11c7006c8014a010f07c30011805bc0e320b31065a81c5402760d35004883c1200bf0727017080024260e071b00cd80034061e03030186801640e4607c30011805bc201e022f01148084c0cee073f022a819ac02560087089781cf40e76121708ab4006600121307038d8066c001a0307039181f0c0046016f080781ea40f4a076d0397800b4003207270170808bc04520213033c822ec0e7e0995083d824840cce1143009d8021c130a073d08e38014a0033030f018180c3400b2034f01a280cf40031002d810d808bc045a02d1082d4006602de1307038d8066c0eda072f000c81dac1c460715038c82cc4196a076907828001c0046100f038b8115c15de0437008c800b41041) (ReplayFast.packedGroup 3 0x5360a1a067908ba842ac0e6601d505c580a0c09420d87039a405060e5e1051098381c6c017e019f008981c6416620cb5038a81cf425fe073308408079401e2027b088d809bc23020f8b007e81cfa026b07c3082884574260e071b005f81c640e3e0717039582454033e02dd008981f94190e0aed05b6804d40e65013b88ae84c1c0e3600bf040b81c640e3e0717039582454033e02dd008981ebc117608bf04db82db40452073d071c804d6049e0233039f80e0c20d1012581018080412cd006b842e805ac02ea01650397801ac1a91010382868080c0e32071f08ae81cac0e2e0909039180b741876072f040b811b40206017500b284b9a0207115d02868080c05ba))
def a18 : List (Nat × Nat) := [(4,0x5801c00b403f81e40e206102480d0040011), (12,0xb0033c1900b405702440e20610270124068011), (22,0xb803bc19e0b403881b00d006102800d006002f), (41,0xb403c81c40c204901c00d0040011), (44,0x3fc1fa0f906082dc160040), (47,0x2c00dd05a028410006102c0140068020), (53,0xc905a02bc12208803881840a2034), (67,0x3e01ea0f20748350168074), (68,0x2e00fd04881f40e20680308140060011), (72,0x6082dc1680b004081c40c2034), (78,0xaa816105402600d005802480e00600290100064014008), (80,0xb4053029412207103780d005c028), (98,0x35c19e0b70548244110087), (102,0x3041680a804881e40e206102480e0068011), (118,0x5801d80c905a02bc12208804001840b005002600d0040010), (124,0x2c00fd06e833410006102e01600a0020), (126,0x2c00ff07e83d01d80cd05e02000f806102c01540a0020), (128,0x2c00e004001d40c205802a8140040015), (129,0x170074832416e0b405481e40e206101a00c005c020), (146,0x3081700af054828812408a04401e40e2069), (148,0x3fc1fa0f4078837017807c), (153,0xfd07a03c41b80bc05a01f80f8034), (154,0x3c01920b405482300fa07903881a00c205001b80d0040011), (157,0x3b419a0c905a02a40f207103401840a003701a00c0040008), (160,0x3b01920b404882000f807903401840a004c01b80d0040011), (166,0x1f00f106683241680a9048822010007d03c81c40d006102c014009003701a0080032011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61b030f8181c0c6a062b083c81354158e05fb052182b3415a2082107b78238c04da03b708c880f5c07b2061504d78182c0e4a0b23077c8183c0c1a061103118180c0bfa05f28008c2cc41df6050900ac8069408d60869039581c7c0fce016b0083815340a3e051b028a81cfc120a0011077f81cf2020f0b31077d81c640e3e07170395824540a12015900db81c8c260e071b04348298c00ae046b042a822ec116e031500be805dc1b82010700c4400460e7a02d7059883bec0e32071f038b81cac122a050900ac806dc0e46002f010980042036f046b04348258c035f052305fa400be0e7a0727012681f3c131d0011859883bec260e071b038c81c7c0e2e072b048a8357400ae0509023a821a40e3a034501a780cf420ba0e25016981c8c0e7a02d70284804e40e32071f038b81cac122a0475098381c6c16620cb5038a8065c180a037b00f2807a4054e0023014b824dc135e079103e884c540e6a00e100178026c008e0011083f406b60092016b02848056408ea0869039581c7c221608b902a7815540aae055902a684a941482073f016882954260e071b03998065c0e320b31065a81c5c0e2a073100dc8077c03e201f300aa827c4004e0c0080aac1cc40e32071f038b81cac122a0b31065a81c540e8e07f3078284a2c0236015480cec1c640e3e0717059883bec0e5609150284811d40e2a0cb503a383c141ef60731008d821a410260315094d805ac02b201130170806440e7a11b7045c81534216a0517028e81cfc120a01b906e684cfc17be02c7052b81c92032302e1059883bec260e071b028484c840e32071f038b81cac122a0869023a83794102607e7009c806a40f9e019107568042c0e16071104c78479a032307cf00d480b8402d607e702848044c0322004901ee81b940dce0297015383b74215e0a9900d981cfc0dae019986b781cd2032307cf00d480b84260e071b028484c8402d607e7009c805640226072b038f8499c192a0bb7039f812e40e6a04810856406260e32071f038b82cc41df6072b048a821a408ea0de504158204c0fe6016b03f384a6c0a121307038d81c8c1d76017d022481ccc034a0189039383ab4180a133d039e80b4422b10189859883bec08ea0509022481ccc03c21307038d81c640e3e0717039582454135e073500c9821a41bca082b0409804e4264202e100ea8017c166a0ead01a382ffc09d2070b039f8113c081611b108ab8428405460297039e405f602d607e70284804e402b20475098381c6c10d2019b00098008c0df603c90363801d4244600c3036980b8420de0c9500adc469c045d0107859883bec260e071b038c81c7c0e2e072b048a811d410261325038a832d40e8e0f0500b581edc0a12086900f38041c201e0013001180f240d8e005d003a8488c018608d28083c090416620efb098381c6c0e32071f038b81cac122a0475040984c9402d607e703db8142402b2086904d7811240e6a073300c98078402fa054d00168113c0a360515011283ddc08660925044882414020e03ed02a98056a02fb01a5059883bec260e071b038c81c7c0e2e072b048a811d41026132500f08064c054e01ef00f2821a41bca016b03f381424196a07150427822e40e7a02d7077f80a5c0f4a07cf048381c9c20ba0f5880bcc1dbc004e01050737405de0fe6072f039581c640e2e071f00be401d608ea0509043481c640e3e07170395824540d5e0693032780c5400ea084f045d822e4116e072f00bb805e40fe6017d84068288c1592073280bcc1cf40e6e02d70397805ac0e32071f038b81cac122a064f04c9821a408ea0315041584a6c0d1a06af098681424260e071b0598832d40e2a0dc1075d826bc0892073503998064c03c209770360807941ede0ad107ac405de00ea08b9039e81c640e3e07170395824540c9e09930434811d4062a082b094d81a340d2606af03d884c340a121307038d82cc4196a0715075682ffc0e4e06a704068030c0f9e02d904f783aec01d2005d05048055e135e10da803ac1c640e3e07170395824540c9e09930434811d4062a082b094d81a4c0d5e007502f583b6c17fe044f003fc20341d750075838c81c7c0e2e072b048a8193c13260869023a80c541056068d034981abc0f620509098381c6c0e6e015902a68086c02ae00750990801fc25ae1331039381c940122120900bb820341012080b07d8810bc1ffa037b02bf81cf4072a054f034a83c2a02ef06c1023a821a40a12073700ac81534253606af098381c6c0e32071f038b81cac122a0dc1075d8113c089a051b028a810cc1ffa10a7048281a8c07da016b00adc3dbc0e790157823a821a40a12073700ac815340e32071f038b81cac122a064f04c980c541056129b034681abc261a1307038d8055c1b820ebb03a38147c135e0449022681cfc0e6a0733085380b4402d6134280abc1cdc10d20719038f81c5c0e560915023a8193c062a129b04c981a340d5e130d028484c1c0e3607f3074080ba4101a0fb10398810bc1446043307fe8129c267e0733035181cd4112e002700d983afc007e06b700f28056c03b60157083d81ad4123d014f8284821a4162e10c300ac81cda0237127f008d80536094e07348022c2eb4008a014184f8804ee10260135841c82bd20073115d098381c6c0e4a00bf00cf80b74022607190598832d40e2e0715082881f0c026a0721093c8079c0106027d002084204006e027108c08361c00720733012a81cfc07020734809ac4574260e071b0392802fc00260719038f81c5c0e56091500cf80b7402260135009d8143408ea067908ba81ccc1446003700f2803c404f60b2500ea809bc2302073d083d83e2c0e7e08b9088d828d2006f1051038d81c6416620cb5038b81c5413a2004104f7800dc1f1d013b83f381f0c20a2115d098381c6c017e019f016e8044c0e320b31065a81c5c0e2a0c3b05b6808cc049e09d1084081cfc13de03830399404d60f861051000981c940e32071f038b845740e560915098381c6c033e02dd008981cbc102e013b00a0805340269) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x717038f81824122a05090531817d40c5a0159002b818f40c0201b7030281c8c0022063105458053c1216098704c8825fc0c72073d03d78211c109e0855045b822c41dfa051b031d81cfc0c320eff066480c541122062f05cc80b340c66002f094d80bac05d2044f02268114408a608c504618231c11820621087d80d140bee0dc103098185c0c52) (ReplayFast.packedGroup 1 0xbec07f415ae0caf072a4004616620efb098381c6c032e062500d28189c022606370235818740bfe086902fc81cac0e32))))
def a19 : List (Nat × Nat) := [(8,0x3e41ea0f1067832416806102a8134068010), (23,0xfc07c83a01800b404882000fe07403601840b8034), (27,0x4601920c705a02600b003801b80d0040011), (28,0x32416c0b403c81c40d006102800d0040011), (34,0x15502300d506482a413009104502200b0038010006402c00a), (58,0x3e41e20c905a02a412208c03880d005e029), (63,0x19c0c7057027811e00e), (131,0x3e41e20ed06783241680710308134068010), (141,0x1f20e80680324168088027811c068007), (154,0x3541920a9046022010a015), (157,0x3541920a9048822010a015), (160,0xaa80d506482a412208a0440054014004), (166,0x1f20d906482d00ac034), (167,0x7c83c41d80c905a02440e0034), (170,0x14e07c83a01a00ce06482d012208503701780a0034), (171,0x7c83a01a00cf06482d011004801a006402e007), (173,0x5c02000f107403401680b004001f00e206c0340140068030), (187,0x3a01c80d0066032416808f044021c090034), (188,0xaa80cc04502100d805c02a814009a02400c8028010005), (190,0x1f80bf05702000fe07d03a01b80d206602e012408403701800bc05202200f007001c00a), (200,0x1f20f106482d010a07d038818409e04d02080d0040010), (204,0x1fe0f907403601820b805a01e00ac034), (206,0xf907883241680af04281c40c204d02080d0040010), (214,0x7e83e41e20c906082d01220710308134068020), (215,0x8003c41d00d006782c015e08d), (219,0x8003c41d00cf0578244110010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb31065a81c54089204af04cc81cc4085a072f056880fcc07e207f504f8805dc0ede0f750071802bc05ae02e1039e806b40e4d00af838c81c7c0e2e072b0396824541332072f023a811240e6204af021682b440e2a0b31065a80fcc13e2076f098381c6c0e6e03f103fa805dc1eea00e303f3804e414460411039a806cc02c200dd09418075c1a6e073d00f5841ec0aae01ad005784cc422e100e3839b81cbc02c20869005382a2c03de12c8806ec1cb4032e01a100c983ff40e66042d039a81044208100a7839b805640592072f098381c6c10d200a70398811ac00020991054581cfc0e7a02cd00d483de403aa073300cd81122014f073700ac80b240e5e0113098381c6c10d207190598832d40e560717038f81c54002a072d023a82454029e090b0545822dc1162073d00d4842bc0e7e0a4f028c8028c03aa0adb016d806cc0e4e07350253835bc085e039f09658413408220725073a84c3413de128b00e54028e0226072b038f8065c09720733004cc2e640b4d000383da8000c00ba009900538028c126900d9806e8036401c60725039380d3c025f039f059f40466034e02cd00ca806e4035600f380f68077a006b072d00b181cc416620171077d805a40e5e016f00b980ba4006a002506e04025e02de003d83db8473418090025838c81c7c0e560717039d84c1c0e3600c7039082424102e0861005f81c940196083901be80d5c0e4607150598832d40e8e0f05023882be4264a08bb01b181fcc0e66102d0393848840e5a02cf05a782b2c1baa033d01a283aec20f20a43007f800940e7a05e909048357a004b073b016781cb40e660dd5038d8067c097608bb0807838e4034e0d9f0079809cc004a018100c28061c1b4e00468012c1cec017e0725067681cd40e6601a7071c822ec018e07210281840b40e4e00cb080780b3c033e072b038c81c5c0e3e003d00128388c012e01d900f9828040306011900978322c104208570904836e410de083d02f482bec0abe048506aa404be18260483024e4025e0e460719038b80abc056202ad07e481de40f0e0d5f072a8025a01e7073300d3838e40e3a071f07128276c13d202cf00cf81c640e2e0283014080aac03b2018100d8806fc004a0fd7098a81de41abe0936801ac0bb40e460715038b81c6416620cb50174827bc1b82072f040b81cb4201e1307038d81cec033e02cd039581c7c01e60035039983e0404f6027d013f80104007e103303b2848a4121208390915400d610d2072f064b80bb40e4602e906e080bac11760817094d84c1c0e560719038b81c7c07fa044306fd821f4089a043902238112c19160549001a82424174211cf0097400d60e2a0717038c82cc4196a09ef080781c6c0e76019f0390840cc00ba027d08808484c23020e8d039a800d40e4a0153867682dca025f08bb040b8403c10d2073b098381c6c0e560719038b81c7c1212083905d082bec1596085709148121c1b720f0905818355404f60f010746403ce201e073b098381c6c0e560719038b81c7c0e4e07cf006c81ecc1536094d071c803c401e6003f0819848a412120ba08095c4c1c0e36019f01668059c03aa0b2500dc841ec0e5e0731040b822ec05d2120106fd403d610ee08208030c41ec0352044103974016e0e42072303d884c340e320b31065a81c5c0e2a006108f780e7c163e072500538016c013e078d03c783b3410ad0061839081c8c0f6207190598832d40e560717038f81c5400c207f50786839a410ae0f0301f28030c0f9e0bc90612401860f62074703fd83c1410ae005d03c683c0c013e03e5007a800be0f9e097a8000c2cc41df6046b04348056415160c0304c88242c130e02c9039e81ebc10aa073f077e8148c0e5e01a90166801840002002f00be809b40e5a04490024800440e650061839181cfc059a0b31077d80564260e071b0235821a40e320cb5039481cac0e2e071f038e81c5424ba0f07002680144264a072704b780f8c0626097d00a982424122a018908f780e7c1066129b04f784c340f62072d06f58439400c2077900fc807f405820fd70657801a6036202b48000c2cc41df60869023582a2c0e7a0eff00ac8242c0a46072304c881cfc059a02c90397806a41dfa0c03042a81ebc02261307038d81c64196a072b038b81c7c0e2a00010393809340f661321006c807ac01ea0061018a80c4c12120915039081cb4261a019b097982654064a04f105ef81c9200c30723038c82cc4196a0717038a84a6c05d2009904f7801a400ba03c903924000616620efb0434811ac1516073d077f81cac0e3e015904858146c180608b1045b822440fb205230391826440e7e02cd077e821540f5e02c904c38044c260e071b002481cb4033612f300308062402560ed501a78443c0001012b839181ec40e5a100f0397806a40e320b31065a81ca40e3a07150230807541e0a01e900f6807bc00ba0099004f81d840f2607890097804ac1a8207db00fc8468a031300dd06d580e7c0e49017d829181c8c0e7a02cd0397806a41dfa0b31077d84c1c0e36046b043481c64196a072b038b81c7c0e3a07150017805f403120315018983b541212091501a280cf40e42072d071281ec40336046104ed807541e0a09e900f480a9c00ba0297049b81e440fa213150070c0384013d0189859883bec0e7a02cd00178148c0e460efd098381c6c08d602eb02278062402a6000103d881f3c01b202970151825ea0313129b039181cf4059a1307038d81c7c0e3a034501a780bf41c4a0ffd04ed8075413d201e9015380a5c126e0da903c881f44262a00a580708026a00030715038b81c6416620cb5077d80ba413de129b039180564260e071b043481cac0e3e0d5d04b780f8c02a60001048a847bc073e119103d8801740e5a0725004c8066c006200a50020405f60e46073d016682cc41df60159098381c6c10d20719065a81ca40e560717038f81c740e2a125d07838013400a21243099280c4c12fa03e300a9847bc074e039f000082454253609ef08c881ec421ca07250396807e402f9) (ReplayFast.packedGroup 2 0x897098381c6c08ea0719038f81c5c0e560915006e82cc4196a071500d282b4401c6073d060280b5c1dfe01f307b78060402c303ed084c4038e0e6e0159098381c6c0e5a0475038c81c7c0e2e072b048a8037410d208b900d68153c0a9a0727068882904264202e1055281cfc03720a748057c1c640e3e0717039581cb4122a0475039b84c1c0e36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d1046e807ac03e60181083d8247c1152089100b4821e41c860375003a83c3202d31307038d81c9c2642105e80b1c069c180a0eff06de4038e0e6e0165039681ccc03c2) (ReplayFast.packedGroup 0 0x5c61a220a41039181cfc0372))))
def a20 : List (Nat × Nat) := [(0,0xf907883a019e0b40380184068010), (1,0x5702a00dc06802800f805e0290100044010007), (18,0x3e01e20d4066832016809104782140fe06803080e4068010), (23,0x14004001f408203e01800a4040019), (26,0xf807883501900b404781fc0fa0680308144068020), (30,0x7002000fe07d03881a00c205502800bc040019), (45,0x10007c83bc1d80e406082f01680b005702a011808904001f40dc06801f00d0040019), (48,0xec068032816808c03e81840ba034), (52,0x17e07f02000fe07a03701840b603e), (75,0x7002000fe07d03881a00c205502480bc040019), (76,0x4001f20f607503a01cc0d806a8308144078), (81,0x8003e41ec0ea07403981920b40308164068019), (82,0x12e05701fc0dc03001780a803e00e), (83,0x5801f20f107403801680910380140068020), (87,0xf907883a01c00d505a0244090034), (108,0x10007c838416809103f80fc06802f), (110,0x1e20e806802d011006102c8120068019), (112,0x12e05701fc0dc03001780a804c01f), (113,0x1f20f107403801a80c505a02440e204f0268120068020), (121,0xa482000c205e02e01600a0020), (122,0x3681820bd05d027812408a), (140,0x55406401fc0fa06803081540a004f0248080014008), (149,0x5801e20e006a834016809104781fc0fa0790308140068020), (151,0x4001f20c105f02dc140040), (169,0xde06b835418c0b704b01e40ee056), (176,0x554066832418a08a02a806402a00a), (177,0x1f20f507003500fa07103081600aa0500220080032014), (180,0x5001fc0f907403001680ae0488200068020), (184,0x4001fa0f907903c41de0ec07403901c00d406803341920c205a02c0144091046021c10807c03a01c40c205802a814009e04c02200d0040014), (196,0x2000f906082f01680b003f80fc06802f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb01f48353c00ba125309098128421b500d788f081c6c0e32071f038b81cac122a00c100688031c0f7a0201098680d3c00ae02dd00cf8044c08ea0869006b81d140f0210d500f38020c04fa0b0305d6809c402431179029f814f4235500d788f081c6c033e0719038f81c5c0e560915006080344040200c703de841bc261a0b31065a81c541e0a09f1006b803a603ca01e709074035e0e32071f038b81cac122a00c1006881ef404020345019e80d3c05ba11e1038d8067c01ad0057806080b7423c2071b00cf81c640e3e071703958245408ea08690598832d40e2a100f0011805bc000e0675037d803440d5e07bd00638015c13e2081305a184c94067a034508378027401af01d5099e8017c21560733039e822e425fe016303f381cfc23b2022e802bc1c640e3e071703958245401820007006881abc0da606fb033a805bc0046100f016e847840e36019f008983d9c195201e70041804dc028e00d7002b8484403ae0bad05d7804c40df20689039980484229500d784348404c00c6073c8068c1c840a1a11728060c0b7423c2071b00cf8044c0e32071f038b81cac122a0475043481c9c205a125d03e0803040a1a00e904dd82134107207f507d88060400460675037d80c5406220c3d094d80b94257e072301a983ecc01ae00d103ba83f5c1776024100f580616150a022e80c0c1c640e3e071703958245410d200c10089847840a1a07270816803a41376083903fa83ec40e2a0b31065a827c40f0a084103e08497405ba071b00cf811d40302105103b4819e4030a07330013845d4007e116504fc8199c085901858393840b402260a2305448203410220735089181cc420a20727092e840b414d201e300f582ccc129a0183894081c8a0303072b038b81c640e3e00c10089821a423c2050d048a81c9c205a00e904dd820e40fea084d092e811d4062a0bf70406803c6150e116a8074c03040a1a072703e084974205a02dd08f081c6c033e0113038c81c7c0e2e072b048a811d410d2130d010081abc0c9e06bb08bd82e6c129a00e9039e81e9c2366073100b2846dc045e0233011a80904050a0041001f844fc04e2076308bc4030623c200c0804fc001c0e5a073d045c847840e56071f004f814240a02050d027c81cec1c1a00c18390845dc0e4d009f838c81c7c0e2e072b000381cb4122a04750392821a40e7a05d3045c847840e36054d08ab803740a420513028c8027c030a07230060806040306073b051180b7401e2018703f980fcc1d3e04a102164061e0e5a071b038c82cc4196a072b038b81c7c0e2a07f504f882a2420890185829081c8c0a3e073100b281c940e32071f038b81cac000e072d048a847840e360535029c803740e7a0513028c806040e7602dd0078803040a6e0b31065a81c540cf20185052e81fd413e20bbd060a81cd201e3073d08f081c6c03ca00f100ff8320c0e4d0185828c829641a7e0957027782a5a0307073308f081c6c0e7a0513028c803040a6a0007029c81c640e3e0717039581cb4122a00dd0392814840e4607b7028f81cc41dfa0533029d803bc03ca01e900f58060c030a07f3052e84a2c1c1a11e480c2c1cf40e3607190598832d40e560717038f81c540fea09f10013800fc1602072107548259203070733029a81cf40a2605190003806040e7602dd08f081c6c0182072d029c814dc0a66072b038c81c5c0e3e03af01d883aa410f20e0d0530816cc19b603eb01fb842f4144a072f06658458c13a50181839681cac0e3e0905008580784015e07328060c001c0e5a0725039581c7c017e00c1039d824142671013980638032c244100ef828f81cc402ca0521039181edc0a320513039e814e40a6e0533029a814ec23c2071b038c82cc4196a072b038b81c7c0e2a0197001683bec22ba0e1f082881cec00960905007780b840e4e0b1d043c80c240e4a03e500608420201df00ef039d8065c186a11eb03938320c12860724807fc1cec0e7a05370299847840e36072b038f80b4403ae01b900da81cc40e6a0515028d8129c120a11eb069e400b623c2071b00cb814dc0a66053b038c82cc4196a0717038a804e40e5a100f00118004c0e62051f029181cfc0e460019016881edc11d201d50397841ec102e13290220803fc089a1143018a808ec195a002d04f8805f60f4607a9000ec009c1859001383968004c0046100f039e847840e360197038c82cc4196a0717038a800540356073b016e8075c03aa01b9083d81cfc225a0727000e805ce067a017181a28058e10f20d80809cc1cf423c2071b00cb814ec0e560719038b81c7c122a013903988058c00260015033a81cec05ba1061053484cf40e5e073503fa8205c26520d49020880cb407d602e508b44058e0e32071f038b81cac122a11e1038d804240e7602dd0830829a4267a072f097f81cd40fea0817020882fc422d6116508ba80c5202730719038f81c5c0e56091508f081c6c032e053b05988147c0e7e02d1047484cf403ae072f097f81fd4036a0817099483f14081a0735068182fc4135e073b08b2845d202130737098381c6c10d2072b038c81c5c0e3e072d023a824540a1200dd00ac802bc0e6601e1004d81534013e0c05039e8153c0aaa0a41039f80b44267a01d703fa806e418160730804fc059402d60731098581cba01370737045d822e40e5e073d00b5830120023072d03998078402b21307038d811d40e32071f038b81cac122a00dd0434807bc002208bb02a68147c0e7e02d1028f81cfc0a4601eb009c80564013601688008c1ccc0e56072f051e8069419d20010804dc0a9c03e601e9044b81ccc260e071b043481c6416620cb5039581c5c0e3e0715077e814540a3605230482822440e46073d02a981f94034e029703d681e7c0f2207a500c48026c013e075f04f783c140fe601090013828ac13ed00e3839681ccc0e6e01e1044b80564260e071b023a81c640e3e071703958245401ba08690598832d40e2a0165007181cbc102e08bb01f680fbc0a9a07f504f88009c02c6073d02a78156402e1) (ReplayFast.packedGroup 2 0x839060e80c541d36129b075d804c401e2042e8098c103c210d00d782868015c0e32071f038b81cac122a0475043482cc422da016500b583ec4144607310397837041f2208bb09284017623c2071b038c81c7c0e2e072b048a8030401a200c7010084c34033e0475043482cc4196a0715006b845b402ca016b003583ec40e62072f03918370413de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x50d01cd804c40fea035f01bf821341076031500bb8203401e20a9c8098c03040736050d08f081c6c0e32071f038b81cac122a00d100638015c033e0475043481fcc1026) (ReplayFast.packedGroup 0 0x1760e560915023a821a400ba))))
def a21 : List (Nat × Nat) := [(8,0x2c20f907883a01a80cf06282d01220710308120068020), (9,0xb003c41d80e8070032016809103e01c40c2055028013c068020), (14,0x6401a00b0055028012408802400c8030010005), (22,0x5801e20ef07403801a00b404881f00e206102a8140068020), (43,0xf106482d01220790388184092034), (46,0x1e20c906082dc1680a2050827812409104501e40e206102400d0040010), (77,0x2c00f1076838016807102a80d0040019), (79,0x3fc1e80f105b02d012207c0388184068020), (96,0xf1064830016809103c81c40c2034), (104,0x7883241820b705a0220068028), (107,0x7883241680a904881e40e206102880d0040010), (113,0xf907883a01c00d406282d01220710278120068020), (116,0x58415009803401600700290100064010007), (119,0xb003fc1e20ef07002d00f80710308154068020), (127,0x16008883c41de0e006482d00fe07c03c01c40c205802800d0040011), (132,0x2c00f907883801680910388120068020), (144,0x2c012907c03c41c00d006483041680b004882000ee07103401840b005002400e006802000c805c02a006), (156,0x7402dc16809103c80e4068019), (177,0x1fe0fd076037018209e04e024811407c), (184,0x3fc1fa0ec06e030414209e049024411407c), (185,0x1fe0fd07603701820a1049024411407c), (190,0x3200da06802c01540a00490220064010005), (193,0xb405802a814c08e02080fc06802e), (194,0xb8050018008003881b80d005002080e0060020), (195,0x2300e806a834016809804402100c204801c00dc068020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x71b023a81c640e3e0717039582454005a0f75002a821a41e0e0de503fa8202c1872072f03f382d140e4607b7038a82cc4196a09f1053181cc41a96129b0992821340ee60a9700288013424ba00c10089808f423760ee5050d84bf40a1a078101bc400b6018202dd08f081c6c033e0719038f81c5c0e560915023a82cc4196a0715001681c84261a020103de8031c2096003303a38204c1e0a004b002e805d422ea0733002081d740ec610b7046981db403ce072f00ea841ec12e90041838a81c6416620cb5039081c6c261a104b0909801040ebe008304d4842da00bb11e1038d8067c005a072101008031c006607f3038a81c6416620cb503a383c140136071f038b81cac122a04750434801741685009b839084c340e3607190392839d40063003109094012e0cf20b4e8019c1c540e320b31065a847840e36002d03908031c0f7a019f010084c3420da00c1016e81c7c0e2e072b048a821a40fea09f107d8839a421aa0083001f8009c0e66003308bf80d64188100338089847840e36019f016e800b40e4200c7010084c340f7a072b038b81c640e3e07f507348435404fa02710041800fc0e2a0b31065a827c4175a01e7048a821a41f620749002b8030408ea01208016c015c018202dd08f081c6c033e0719038f81c5c0e560915023a821a40a1a003303fa83ec4005a0a23054481034101a0811039a81cc4013e01b3033c8193c03ae117304b6807940e4a00cb00c3400b60e32071f038b81cac122a0869001981fd41f6207150598832d413e2050d002b8030405ba11e1038d8067c08ea073300788009c013e105103e1819e40c9e076908ba8457c04461165065e8079400961161004d83014005a107d01ed83f4a013f0033038c81c7c0e2e072b048a811d4017e08f88019c143400ae00c1016e847840e36019f038c81c7c0e2e072b048a811d410d20b31065a81c540e8e07f30409820e41e0a00330399845b4013e0eaf05a180c5400ba116708b581c94085a0a9d060480fe40e5e0b0103ac80de406ee0af701ed83f4c1172073d075583dba013f003303998143400ae02dd038c81c7c0e2e072b048a811d40cf2115508ba8459408590033841c8204c0a1a0057006080b7423c2071b00cf81c640e3e071703958245408ea03f3057a810b4148604a102558122c0e6a003300ba8193c22be117300f28027c03ad0033838a81c6416620cb503a383c140a1a0057023a81c7c0e2e072b048a8288c07e6042d025081cd4023e11e1038d800cc1026083905218122c095607f3016e8067c10d200d705a18017422ce072508348094c03ca018f00c58027e03aa01b508558027c0e7d00bf806b8143423c2071b002e81c94017e00c101a78015c05ba0719038f81c5c0e560915023a81fd402620a2305448061c081a073500f28419202630715038c82cc4196a071704f881cac0e3e07f5006b8143400ae02dd048a811d410d207330078835241bd900f18406845ac085d005d806080cf400ae0719038f81c5c00b9) (ReplayFast.packedGroup 3 0xdd01c883a040fe61051033c81da4015e010903998078c03ca01e100138007c22be003f07a98011c1cd200c9006181c94065e09f703938199c134a043302bf810341022039303988002c1381005188f081c6c0e32071f038b81cac122a002d039d8142408ea00dd07ba821a410aa08bb045c80c540e5e073d033c802bc1cae01050399400ce005a073b028480e4410d211e1038d8066c000e06c701e48488c0d5e12248016c1c640e3e071703958245408ea086908f081c6c05ba00c100168497400aa0f07099283dd4168a0c39053183794152e084d039181cbc1a96073103fa81edc0fce0217040580134045e023d0019846ec019603e08026c1cac0e320717038f8143c04020b870390400ce23c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x72f03f38056410d2005102a68414c0f9e10ab0388826241555001f839781f9c015e01090399807bc24a9000b88f081c6c0e32071f038b81cac122a002d039d8142408ea) (ReplayFast.packedGroup 0 0x13c3dd4005a073b02848007c096a042d03748042c0e16))))
def a22 : List (Nat × Nat) := [(5,0x78832416809104381c40c205002400d0040011), (15,0x1f20f107403801980b404881c40c205002400d0040005), (19,0x1e20e606e03401980c905e02d012208e04402000e2061028013c09004101a0064018005), (22,0x78832416809103c81c40c2034), (24,0x5402600d005801c00dc0520260100064010007), (25,0x290128078832416809104001c40d00610280124068020), (32,0xb405402600d005802800e00680300100058022007), (37,0xf1070834018209104602200e2061), (38,0x1e20c905a029814809103c81c40d2034), (77,0x2d81680a804c02180d005801c00d0040007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2466 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2466 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2466 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2466 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2466 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 320) : outRef (i) < 2466 ∧ newAt (outRef (i)) = (i) := by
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
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 320 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 320 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 320 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 320 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 320 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 320 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 320 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 320 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 320 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 320 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 320 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 320 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 320 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 320 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 320 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 320 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 320 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 320 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 320 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 320 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 320 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 320 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 320 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 320 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 320 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 320 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 320 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 320 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 320 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 320 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 320 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 320 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 320 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 320 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 320 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 320 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 320 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 34, newAt (2432+i.val) < 320 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2466) : newAt (i) < 320 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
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
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
          · by_cases hp27_28 : i < 1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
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
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7731
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7731 < 320 := by omega
    have rr := routeEq (i-7731) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7731+(i-7731) by omega]
    change Replay.Sat f (wantedMask (i-7731))
    rw [ne]
    exact good _
