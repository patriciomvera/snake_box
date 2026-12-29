import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4f8a68049029b4cf8a691c22964880a5d21e9140b924382de16e4861a2ca2c4b526c135c9604da26c92c4dfe6fd3090a38c2060933199e42ce6610af987cc2a0b530882cc3421a20d28c2836628713e0ea477c0e31dd0ec42881431488a20502085041820026212e else 0xbaa203d5a081743d32099d2877676aa59868ce8548b0c98547e1541b078e287484ce9c4ce7098b387ae3d3149984cbae0131177eba998d4c9663f49119a1240b34599a476ed77522eaa328bd85db30dacc5654b29bb55d4471a3841e78f387b63da48b0f3522b750) else (if page < 3 then 0x7519690b46e9e2d69661d265b374c9681d305ab7aaba42eaefbc7008e3c7283f01f6b866f37792bab0d086a03466f80d985c8edd76d3b66edd75575b89444a42541318975ba2e170c2b868302e110c03821bdc04b0678334196de00653764192dd86ebde26eff76d else 0x91f2a99fa6aa5920aad1fa51f67e8487d3e09c54e227add849c275fa79d386ec14f4a205ffa87d87cbfd90fe88087b3f29f84fc17dfbf1af6d7a5bb01e90f4e7a63dc41f5eb8f6734d1db5d68ea93c09dadd5f0d9757419af3d78386d3808ca3018316c058b825b7)) else (if page < 6 then (if page < 5 then 0x64ec88657f7bbbdadebaf557a1bcb5e3af0d779bb8dd718d4c7963ab1ad8e2c6d642c3f65cac4f61ec399878c4597331321cac49871cb35778ba35d7aee9744bae5dc2edd76d2bbbd6dea6f41795bc6de16ee175b57c2c355f8b0757f4001fff001903c909ffd245 else 0x24497269e63a11fd8fea889441a1f50f4547488a40cff686ed856b5caa1af71c0956b5f6386d878e5ca89afed898e64a91b1b1d1954cc8ef817bfbdede62f1175e89e335199eccdbdf5ef2f577a2bcbde3ef0f772baeb2c595ccaa65644b197b12b99d4cdd920c8e) else (if page < 7 then 0x534a9514b54fcaec51e52ec9ff503a7f940ca05500a7ee914a0050227f2916a0348424ce8aa935aead151269453ae9a212ac3507aac55728da6ca3759b2cdae6d13c8d212a5a798a431e4ea55482a949950d15547343d12a892688aa2550e890630a985026a58486 else (if page < 8 then 0xa3eb9ddcf2e7f73dbb45d9ae04715d175c5545ca2db8a68b5459a2c5a05b92dffb3bb7e9bfd415b3959beb22d3869e3662c93586b04d8c19ff58867cd8299f9585b035902c1162fab4559eacb5665fc30197f2bfcaa6d542bb954caa7d53abb4b71591ac929dca52 else 0xb57c4deafd6e0b55dbe6d5b6deab755c217d0ce85fd55aaa5551aaa5a2e0c104e82bc14ea7153ca9bd4eaa6d539b69c04603d6d1b683fc200d00ca894022a17695805543ad53691a885adad276a6a81da26a0169ea7f5a1ad0af287953cc1eeeed6774da6ed35699)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x96c5b96dc961794c4a565616c99594ade5696ca91cc8d646924db07494e49d251b06c952c2760f912c86a4055e890bd79ebdb5e5af557a6bcd5ecaf5c78eb2b1b98d2c6ca3571a8acf567ed8d13f8af563e2b158bb5ec56ab196eeb5cc572df76bbb7644eeb0357c else 0x485d658ddf54230354129de272be1cf3e7ab3dab2acf6ecad70a9ee595ee1770d9eed962e1970eb87cef2c9d651b29dc22ca96489c24e0a6ff3819984cfec8d6ffb1dcc7663331c98dcb8a5c32df977dbc2c69636b77dbcae3f2c79614b5e5b562d96cd8b2dc56e6) else (if page < 12 then 0x3911c84e3e71e38e9c6ce3471938c1c5ce2c7153889c40e1c67033799b4cd861a2a59524a905462a29504a7e53c29d92e07b03d71ea0f4c78774aba4dd16e8774296548eae411bc8a25c02de90d7832c055feb6b4b52da3ecff66c6a6b36ac78c0cb13586ac04979 else 0x4efa7793ba9d94ec275d3ac9d54ea274139c9cb4e527253909c74e327053809bf4df26f13769ba4dba6d93689b34d926c53609af4d726b53589ab4d526a534e9a54d2268d3429954c9264531e98e4c6a63130a9824c0a5f52f897b3b09ca8e527273931c94e48723)) else (if page < 15 then (if page < 14 then 0xae2b50d170c0445ba2d54d1300742d479a44b6b533d46c8da46b234119c8be451226910c87a434219129060830397f8c086022fb7420be69a2d2017bafcc5ecb6817aa9345e94cc4628c229904a01763619aeed686b2b585ac09f54f9a7c93cc9e54f2278d3c49e1 else 0x7833bd9dd4e4c7253921c8ee4071ab8c5b7b3206de36dde96db06d6b459a26d106843419a0ad036a534057bebde5ed2f597a2bca5e3af11786b625b0ad816b8b595ab2d4d6a0b4f5a72d2d47ea3e51ea8cd458a2b535a8a5444a209d9230a6108c17d93d151748b9) else (if page < 16 then 0x91732f86cecbc4738d791c6a1d50c28794228e806103051bc8b445922c4fb63c930b985222cc9e3de9fb0f763680470d641182f317585d429614905ca31c3200da06282fc113802c00dffa6872f997bc9764b5257855429a14709d7cbbe55f26f8e7c03c31e12f07 else (if page < 17 then 0xa6555daa2f4e5a03500860d4d2a67d31e98d456a26512e88b443a204f828af452a23d0f2827410a00cfad67eb3e95e3dce3d8f7291447adee321e90e2869438a1b77124be4491ea889bb7db58dab5ca1ed196ab935c8acdd42aa1659b15a8ad298029c25fcaa097a else 0xb345c5ee2169fb7e5a86db1667b3255eec5364aabd58a2c7f63eb20d882bc9508af1d7869b54ecb2653aaba34e7ae7d8669d3618b0053a2bf95ceafc57deb9b411ae6570eb855c1ae056269ef4f6aa555269e94e6a53590e9a74d0a905476b1d587a65d46ab01579))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xad90ee462f5aba550984ca0a5b2490e4d6e88c9619cd7695b5ee6612c159989748c2c67d74a04c324c6904d32763f94a214ccb867a6db72db76dab9b5aced65730b8a5caae516a4b51dcb2bbb5e0aefda3ae3b68db3f59f6b6d5c9b35d722cd572dae3d9a6e3d5c6 else 0x93d0cce5748cc5b729954c9385361c6127f258d8c81a5e9681e60d5d78a8cb38c8f22b94f0947c8d486e609ad348c699ee83eadd693122d72a6556f29c4a7cf42398a896697c9bd88c4ced12c893755d1fe337197868196164d05a9f73cb548e9ed03b1204928b69) else (if page < 21 then 0xbf3df96fc532196645f5e771947a6311097238a83acab240896f50f9c0659c6dc3519a8815c6b41772b69d34f57a90c8b6096e9674ab178b3541972e1d01cc918b699a9754a2b038c1158c9797f93a3962e2d71a765597765322434bbd48ea44ae885bb2bcf5740f else 0x9beb9fa6a08b6985d7105ba8a044f0b8541a904469a361da605919b8cb465e33119b0cd421e10803201700c606003101a00c206a0339f2d15c7ad01100e81df1ef8f1479d918c8b6a6352d924d9b6ceb6a9b530d57dac431ea4f539e1e002fff7fcbf95fbafdb7e8)) else (if page < 24 then (if page < 23 then 0xa5bd2bd026d1b5dc926984d3586114db0d913ef7ab0e49c4e912529b32d030c3167530b984f42560b1200be2cd3220a8c2b72e54937a8994e2a2f371992a84155f9b2cd854ab5b38604e00d60ace2ec9270d9d327633526071238273430e4d8ea8b91b11b88df366 else 0x7e8b0e84ea2770125699840cc0ad2a340b6abab57abd1dfd91dca495312cc6401200100d6becce34726724d85da5ddb756b7ad1a61b9b8480924b357d2d694643852e4fecc18e613701a6119f47a35aab30bca5e631f37e0db26bb63433216f32cf1a1cf860588d2) else (if page < 25 then 0xadf4ed103b47705850e261ca62321298e93a7f3a6b87d67ed4397409f1e0be0c4b25d362340adb570ac301440a1692b48e7e152482a91f88e40a86a1349175ae4309526793d8b7b73289e41312f69f98d48e0e1ed73501b493327d69b3d015bcfce6544688334b89 else (if page < 26 then 0x246513cc406c19d04185448aa203cb9687ed28d94b949670eaa32ec20167166d4a271834ffd37a73003f9cbd3110aba24981c191127bd215c94b28d1e00d46b37623dc8edcc546836b4de41a7436981cff914c8ac0fca0216a426008b0ce692d3f89fa3d1a20acb9 else 0x53db4b837e1a68d09594a331918efc7c233255e8214c916eab7796a2024a804ef60ad1c2634b763561b7ccacd3234ac03602464c4bf34f92141ef9f893c5ca43219ba3d289d347341827b99d6af097e4c1c1f66d55273cc4bc02236c19564b62e6352c9f0a800214)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x9fd34bc44c1ca0c9800dea233c8c729158b43ac1e40be26f742f3734c1669c20169bb7b4dc50cf93f1ace7f8d3b74eb60838626b3482baccaeb5d189d2ed64a53a8c64629aac5648d646b449423152c460d83224e1354c2628056256b157cacd4ba9b9ab5e619318 else 0x37c4e49a333457882f99d170360ac2b700dc1b8176a9e03c2a74109c9b441255118dcbe9ced2fd92f4f51a1e0ee7a833929660747643ac1aeab8b40d95c4b7a6ea3fc889e7855a34a039d00142a6a8a8b585aa2d0161801c58400e0080054028009162010d11460a) else (if page < 30 then 0x563d1c40b4c24608aa058253638c44db64d14628bad19c3cae0b03db9441c406f0e6afc61603ae8ce2f094862308ce9455e00b988c4af151883f8376be683d6887690bce83845539e9bc7dc612fb5224e749e1491a2fd1b1e425b62d504f5e26ae02ddd3340a0039 else (if page < 31 then 0x61b4c4892649d5ee5495608a7f590ad90e7aa8047f4678ca634d11015a1118029a392b541c105b28d0a91cdd1723df2b8a47e20610a96d25badc066b1f25b48a978dac5f00f800d54e8ee03781a394b32dc63c11f40f15d0ac264777783f00a8f7e33c45a594b0ad else 0x55e918c12244b2f15608d700882f3cc4eb6061e242cc996c6aaf4b9c09e200102347c11c39c2218c02424b430307299a7e1df0eea6e067484517fa16c73649805504ac5d08b023f6599e729934ce81c4a9e47a20e11740e408e2e73a304166b20ab0e2bf943254ae))) else (if page < 34 then (if page < 33 then 0xd14ed535fbb47da5eca35e3b44d9ce9336c1afcd26e9eb3e79f1cf567e3623b86db1ee0b6d3aa0cf661cb34f903cc1e6833639b3c91628321b854ccde72338b956cdbe4f320d871c39e1d70ed9a3c5366eb28d988cc6608b3159a6c82e42737b96ac568118a4691e else 0xd07680b4a7a0ddc2eb8f3bd9e3d776d4f5dfa86cf6e9936999fbd8de7af4dfa7cd256d7f6c5b4dd516a7f51da8fd3b69d7591b21d70edd3461a2fd2769bb655ad5d316a0755ba92d2468f3485b3cdbfe9ab6b5b72d95eb534bfb50d35eb474ffa10cefed2746fa80) else (if page < 35 then 0xecdf35ba7fd53eca733bb51d41e6ff52f9b1cd1ea076bbbcddefed0f287727c27dfcef83941c93dc7f27b8b5bf4e49718f75bc2fe4eefaf7d1c4edd3f207887beee236edf969c67e2ff0138afcbae3ff0c3863adedb8699f40ba26d2d678743bb2dd166853687a13 else (if page < 36 then 0xf36fb83cf5ec8f6df8ffd93e0ef457987d25ec7f247973c87e57f03f943c89e86f01f947d07e66f2679e7d99eddf0ef873d75e56f15faa7d63e6ff3ef827d59ea6f12fa8bd11e35f43fad7c63ec4f697453b83de4e9175cfbc3da7ec0f4dfa7bdfcebaf5eba39cd0 else 0x3dd3e2af2cf91fd81e55))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x70631c3b02741e18ca39a7362154230ef3183f87612c25635c788c210847cf497324806c530e91481a4b396811e8c40a85f1181f84381d2fa8481d9391d06d8ef20936a55cff03844a708718cc0b49053097527a9102a02d else (if page < 2 then 0x27e050270ea1da1050e19340c384280e03761a01e82a13e6a41a84c1ec9182b05e4b6134469264b876ced095050508de05b05e2dc5d8992961944b14a29225da634d240318411a5084188721ea4c60a45091b0c2394e5a40 else 0x17454caa836088354492424b2078d711e0ba8d83681a0c80843f8de40a0980e1452b01146d8f51f0788ea0c03f81c8098020000340304f0b01c4448dd4a20dcd186c3b27741f0520161e00614c0f41209f02b1605d88a1b3)) else (if page < 5 then (if page < 4 then 0x394010588ae188058120cb23a004018342a207c6180f15a790201280101283b82017a0385b12f0b82a4ca96925212d13a2b17019c398d44be26c6d0df10c6400815e4642d0c38c8288470681c916a2c91c8aa1104e841879 else 0x720f04f1ad2ba564289462a05206b14e1c41d43803f34214c918431340c43a02c1220b90b89431024cbe0bf38888c5c80510a1ec780a210049cdf88e0ae7c87a10139c8e83e23d2c2864f89eb0644b4458251944584c154) else (if page < 6 then 0x1fe304cb01919e025be4a908e890eaa1b3da044eb9ab114954cd8a84042043798d2c89ac24a0717808ce4090300868a79004261b8698660664d119a3444c71cdca3f46a4091c172370088ae17f43a338731b201404851a2d else 0x28658c839a838a4d8eb1314109783500738c39c30017074794181e3452060ee1fa)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x98234e33e0ae1e7e0c492f0daf4abc1e55852dc980128421c08c5f1e2aa08f9b15295ce8792d830a9132c2f982c43e83a7e4ed0ae4d178399348945d0ef4ebc626638fe7aa71ec9b else 0x5686b310d8d21d808a748f665296ca792d31b4d696290cc63444726d560acaf1d12887890e1a166e32e01f3097899a46c019723272754c1f4cc6c6f3aaca86bb8d54cbb9612cf4ed) else (if page < 3 then 0x90661cf632cafe3adb2d3958ececc319fa83cc3f1df98cc311c56ccc0973023a0c608b9837cf731986b4acb10129154c124912e64f600fc50ca1b82dbd2ac30cb4e362b60936d517 else 0xbf8cb3198cc66330a3cc1ad4911cc6605b191a660f631cc1f04813c5514844904cccec746a2b1299852b573198174d574d8ace6330c9bdd1b30087c40f30cc1f13b30fb788b2fca0)) else (if page < 6 then (if page < 5 then 0x3fa140798cc3082998cc64b3156cc6632198726620c3017e61beec8b193302796e63304f152d1eeca226633198cc40b3081cc6633198cc6633198cc6633198cae633198cc53a215c else 0xa46602f21cc6633198cc2080998145333198cc6633198cc661c02010e633167cb6621798cc3427749cc66274a7076617b005f661e737aecd330882b950a7361cce150cbcb97b3198) else (if page < 7 then 0x8ae63305d39e62a34bcc0481f98405106f98cc2d67998b8660dd941c660999848e625f98cc6633198b6e633198cc5f5c3983c66330d2cc662d033cc663312366e633198cc663315f else (if page < 8 then 0xcc037309fcc6033198cc6633198cc44a1398cc662e798841205398cc6630ceec228b3198cc0451d81311851f98b8e46eaa1cc6633198cc43f319820bfd9161a962f271fcc02b3198 else 0xa86621998cc4398b4dcc2ca9f54aab3c3d98cc66281986e66307986ed4c17768f6633198cc6628e79ba57a159892e633198ad85b31981de633198cc660218fb21dd5798cc5af3198)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198b36633198cc663319823e600b986be3b306333e616f98cc662dd98cc6612798cc6633198cc6633198cc1ab3002cc2e00c40 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198) else (if page < 12 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198)) else (if page < 15 then (if page < 14 then 0xcc6633179cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc660a051cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc66331981fe633198) else (if page < 16 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else (if page < 17 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc662f198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198) else (if page < 21 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198)) else (if page < 24 then (if page < 23 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198) else (if page < 25 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else (if page < 26 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198) else (if page < 30 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else (if page < 31 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198))) else (if page < 34 then (if page < 33 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198) else (if page < 35 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else (if page < 36 then 0xcc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198cc6633198 else 0x33198cc6633198))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1d20a903480a6e4152039014ca00d003801800a404c0240045481a4052009a903480e4053520390148026a40d2029012d480a404a009a903480a404f520290138026a4072029013d4829c052027ce02f013801f380dc052027dc052027003de029013801f701780a404f20050018008002100f007003184082021008c101080640238404201d008c1010807402308074032011c202100f80460808403e0118403e019008cc81640420199901c80840333205900c805664032015004cc80840320159900c805c02b3209700c805e5c0ae03700bcb80dc02e007ae03700c805f700c805c00f2a05501a8056a80d403a015d403a015002d501a806402ba806402a00588024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a003001000440180089101080440130804401a009a2021008803e4411e011007c3811c04e017007801e00a00347813c02200f9e02f008803e7804401e007bc02200f003c9014806401324052011004d20190088026480a4012005a4032009002d20110048016900c802400f48044012007,0xd390d0a0cdb0c770c480c190bea0bbb0b8c0b5d0b2e0aff0ad00aa20a740a470a1a09ed0989095b092d08ff08d108a408760848081b07ec07bd078e075f0730070106d206a306740646061905ea05bc058f0561053404d0046c040803a40340031102e402b60287022301f401c60198016b013d010f00e200b40087005a002d0000) else (0x282111a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101e00e0060020c104081040438208102080e70410204101fe0810407e021c105f810407f7e07f01f80befc0fe03f01bdf81fc08203ffe04101f80befc08203f01bff02080fc06f0407e03700fc101f80dc05f0407e03b01bf901c80a4033e408203900cf902080e40530407202900cf901c80d4033e4072035014f20350148067c81040720358203901a80a7c80e406e0298203901b80a7c80e406e035e406e035014cdc26b37088cd816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b7701f80dc04ff80dc04e017ee037019809edc07e037019f701f80dc067f80dc0660279a84a66a1119a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803c01c00d4048014ea0350198056d4166035019f301b80d4067d80dc06a0339784a65e1119702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede02f013803ff017809c01fbc05e02b007fe02f015803f780bc056027bc056027007fe02f015809e52111,0xd4a0d340cd00c6c0c080bd90baa0b7b0b4c0b1d0aee0abf0a900a620a330a0509d709a9097b094d091f08f108c308950867083a080c07de07b0078207540727071106fb0697063305cf05a105740546051704e904bc04a60490042c03c80364030002d202a3027502480232021c01b80154012600f900cb009e0070004300160000)) else (if page < 3 then (0x6881c40a2049e2051024804708144092011e206102881278814409a011a204d02480478814409a049e20510278047440a204f024d10278124023c40a204f024d10278134023c40a204f026d102781340934f088f1037814409f4e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80bc050027811801dbc0be04f007ef027812c01fbc09e04b023d342934d0a0d342234c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199a05d0268116e813408a00da503280d405a027012c08400ad605b027812f5813c09a04bb604f026812e92129a48447c81a40b2049a401a00b00500248118088008a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008b204902381172418e049023e3813c08e007c702b813c08f5c092047003e702b812408f3c092047003d7027812408f740aa04d022d1018806402a012008a04200265026811400b8a04902280172812408a005c502a812408b54092045002e281340920459a049022801728134092045aa04d024811682137a084d682129,0xd6f0d400d120ce40cb60c880c5a0c2c0bfe0bcf0ba10b730b450b170ae90ad30aa50a4109dd0979094b091d08ef08d908c308ad084907e507810752072406c00692066406360620060a05dc0578051404b0044c03e803ba038b035c032d02ff02d102a30275024701e301b501860158012900fb00cc009e00700042002c00160000) else (0x10207f03881bff81bc09e02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04ffe071037819f881bc0d604ffe07103781afa40f2069014f90348124053c40d2049014f903881a4053e40e2069024e90328124053e40d2065024f10348194053a40ce049014f9034819c093c40d2067014f082040c2021e104081840a3c206102c80878410206102cf081840b2051e10308174043c206102f8087840c205f02cef81fc0be04fdf02f815c09ffc0be057027df02d815c09ffc0c205f027d742b35d0a5d7422b5c06e01800ba05a02a01300395c06e01f00c005d02d01500395c06e01f00c005d02a0130039f40ba04d00eee81f40ba055fa05d02a8137e81840ba04dac03600c005902b0150090018f20590248067c81840b2049f205902a8127c81640ae019b20570248067c81640ae049f206102c815f081640ae049f205902b8156ae149ab84d7c81dc0b2057ab03580ec05e02c015c0a4046ab03580ec05e02c015c08c016be05902b814f540ba05500adb02b81540a7a20710288047881840a2011,0xc5d0c2e0c000bd10ba30b740b460b180aea0abc0a8e0a5f0a310a0309d509a70979094b091d08ef08c1089308640835080607d707a80779074a071b06ec06bd068f06610633061d060705f1058d052904c504970468043a040c03a8037a034c031e02f002c2029402660238020a01f401de01b0014c00e800ba008b005d002e0000))) else (if page < 6 then (if page < 5 then (0x7f03e81ec077fc0fa07b035ff03e81ec0e7790b8de42af790a7de429b790a4de42837909bde426b79097de425379088de010007903b01d00d005801c5e01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7903b8164073e40ee07502cc081fc0f2077f703f81dc06ffc0ee05701bfb81e40ee057f207702b80dfc81dc0ce037f703f81e40effc0f207701bff03c81dc0afe40ee07301bf903b81cc0af0207d03c81d7d40fa07501afd03a815406bf40ea06501afa81e40ea035f207502a80d7c81d40ca035fa07903a80d7e81d40e6035f207503980d7e81e40ea073b8853ee214db88526e2141b884dee2135b884a6e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030f103881a40a3020710348147c40e206d028c081c40da069f104081c40dfc40de069028f883bc0e206f,0xc170be90bbb0b8d0b770b610b4b0b350b1f0b090af30add0ac70ab10a9b0a3709d3096f090b08a70843081507e707b80789075b072c06fe06d006a106730645061705e905ba058b055d052f050004d204a404760448041a03ec03d603c003aa0394037e03680352033c02d80274021001ac0148011900ea00bb008c005d002f0000) else (0x3401600a00488230110010d10488234023a20cf048823f3815c09e047822810c00ecf047821c01f5e08f043803f3c15e08f043d7827c11e087af048823c10f3e091047821ea4132089004e482a4132089a904c8244113520990448216a4132089043c04102071020c081c40c20418082040f20718103c81c40830207903881860208103e81c6040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0e20418103f81e40830207f03c8186040fe079038c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2e37f0a0dfc26b7f088df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f42f37d0b8df429b7d0a4df42837d09bdf426b7d094df42237c07e02000fa07a03a01b00797c07e02000fa07a03601700797c07e01f40f407403601700797c07e02000fa07403601700790207d03a8177e81ec0ea03dfa07b03a8177f41f607d03dc081fc0fa07bbd03e80fc07c03d81c80d403abd03e80f807b03901a80b403a,0xcaa0c540c250bf60ba00b710b420b130ae40ab50a860a570a2809f909ca099b096b093c090c08dd08ae087e084f082007f107c2079307640735070606d706a80679064a061b060505ef05d905c305ad0597053304cf046b040703f103db03c503af03990383036d0357034102dd0279021501b101820154012600f700c800640000)) else (if page < 7 then (0x3b817c0b005782a814c02eee05802bc1540a604700bbb817c0b0057829811c02eef05f82bc11fde0bf057829fa01700b00548298148088e805c02c01520a605200a3a4152089014f482e4152029b90548224053d20b105480a6e41620a9014f482a414a029a90528224053d20a90528226e41520a5014f482a414e029a90538224053d20a90538226e41520a7014f302d815c0a7051021804d520a7043809f9c1520a7043db82a414e027e705b82a414f6e0a9053821ebc1520a7013d782a414e087b705782a414fc20a104c8087841820a104cf08284132091e10508274133c20a104f8267601700a004c8258128088d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400626412a08900cec826412a089b9050826412b7209904b806764132097044cc825c12a019b904c825c12b3209704a82268413209704aeb02d813c097049021802dae09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821e7c13209700beb827c132097b704f826412f3e09904b821f5413209500aea82d4132095d504c825410baa09d04c8256c01400910470230110010,0xde20d8c0d360ce00cb10c820c2c0bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a20973091d08ee08bf089008610832080307d407a507760747071806e906ba0664060e05b80562050c04b604870458042903fa03cb039c036d033e030f02b9028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (if page < 8 then (0xe806c03401920c60620223601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41a20c9024e8832418a049e606b033818e0c2043011b5c18e087023f3835c18e087cf063821c08fce0cf063821f5c19e0c7043e4831c10e047e7064831c10fae0c9063821f3c1920c7043eb833c1920c7e4066032018a0c204201135419a0c5022f2835419a0c5c9062821408baa0c90628117541920c5042f283541920c5d5066832418b0006082f81780b805802830417c0bc05c02c01400408003041780b80580280081820bf05e8106020c105f82f7fc17e0b704fff82fc1760afff05f82ec16ffe0c105f80fffc1820bf04fe082fc15e03fff06082fc15f820bf05b80ff0417e0b704fe082fc16e0afff06082fc177820bf05d82bf0417e0bb05bfc82e4152099c105c82a4133720b50548266e416e0a904cdf02e016e0b2053025806dec0be05c02dc1640a601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82dc14e097f705f82dc12fee0bf05b829efc16e0a704bfb82dc166097bf05b82cc12f7e0b7059829fd01780b805a8290128034f205d02d01660a204900cbc81740b60598288124032ee05f02c015e0aa053023af81600af055029811c02e,0xea80e520dfc0da60d500cfa0ccb0c9c0c460c170be80bb90b8a0b5b0b2c0afd0ace0a9f0a700a1a09eb09bc098d095e092f090008d1087a082407cd079e076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f03f903a3034d02f702c80299026a023b020c01dd01ae0158010200ac00560000) else (0x7e83841ba0cde106e83540bbc20dd06a8277f41c20dd06af083741aa0cdfd07083741b7c20dd06d8337841ba0db06af083641aa099e106c835c133bc0d806b834818c09602b7b03781b00d706902580adec0d806b834818c09602b7b837c1ae097df06b831c12fae0d3063825f7c1ae0d304bef835c1a60c7f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b80d806a8310128054f506a831412bea0dd06a8257741aa0c504afa83541a6095d5069831412bba0d50698257d41ba0d5069f903681ac0d306102480a5ae0d5069814fcc1ae0d5069ed835c1aa0d3f006883381980c80480143841a2091028f883841a2051f10708344123c20d10648147841a20c9048f883841a20c9e106883340a3c20d10668247c41c20d1066f0834419a0c9e1068833c123e20e1068833f841a20cf064f0834419e0cdef06f833c11fde0df067831f7c19e0cb047f7837c19e0cbcf065831c11fde0cf065831f7c19e0cb063f6034019a0ca0620230099d80dc066832818808c0267603701a00cd0620230099a20cd0628137a81b40ce065830811404aeb06d832c097d60db066832fac19e0cd065ed833c19a0cb,0xdbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140be50b8f0b390ae30ab40a850a560a2709f809a2094c08f608a008710842081307e407b507860757070106d206a30674061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a10272024301ed01970141011200bc008d005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x7a83cc1aa075fd07a83cc1abf20f50798356000f107703b01d00d00584001e20ee07603a01600708003c41dc0ec06802c00e1e20e906881c7c41da0e9068f883bc1a20718083c41de071f107783a40e3e20ef0748347f81e00ef075039819c06efe07803bc1cc0ce05701bbf81de0ea073033815c06eef06782bc0dffe0ef06782bffc1de0eb037f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0aff1077839c15ff80f007683a81c80cc0367d03b81d80eb06502a80d5f00f007483981c80c80347c83a41920a9f107482a40d3e20e906482a7e41e20e9054f483941920a9f90748394153e20e907282a7a41ce0c9054fc83a41ce0a9f1074839c153e80ec07403941880a40324001c20de06e03601a00a08003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083701b00d00500182020e10688286020e106e8286020e106e8347f81be0da06b033813c05eff070837c0bffe0e106f827f841be0cf02ff0837c19e09fff070837c19fc20df06b817f841be0d704fff83841be0d7e106f835c19fc20df06d817ffc1c20df06df0837c1b60cfe106f836c1affa0e106e8177f41c20dd04ef0837419a09d,0xe630e340e050dd60d7f0d280cd10ca20c730c440c140be50bb60b600b0a0ab40a850a560a2709f809c9099a096b093c090d08b70861080b07dc07ad077e074f072006f106c206930664063505df0588053104db0484042d03d603a60376034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1a70136841419900c65c12d9500a6441218f0476240110007f83f81fa0fc07d83e81ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110107f03f01f00f00600202020e10608206020f10708206020f10708306020f90708206020f90708306020f90788386020fd0708206020fd0708306020fd0788386020fd07c8386020ff0708206020ff0708306020ff0788386020ff07c8386020ff07e8386000ff07d03b81bc0be03f7f83bc1be0bfff07b83bc17ffe0fb07b82fffc1f60f706fc041fe0f705fc001fa0fa07a03b01b80bc8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fc0fb07903a81b40ba03d7e83ec1d607bff07e83ec177fe0fd07d836e000f907b03d01d00d805c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078fe07c03dc1e40e606b01dbf81f00f7079039816c076fe07b83c81cc0d605b01dbfc1ee0d703bff83dc1ce0d7f907b835c16ff20f707382dfe41ee0e706bff83e41ee0d7ff07c83dc1cff80f807a83c81c80b403a7c03d41e40e406a02d00e9ea0d505a81d7f41ea0d503afe83d41aa0b5f907a83540ebf20f506a82d7e41ea0e506afe83e41ea0d5,0xf990f830f6d0f570f410f2b0f150eff0ee90cf10c9a0c6a0c3a0c0a0bda0baa0b7a0b4a0b1a0aea0aba0a8a0a5a0a2a09fa09ca09730944091508e608b70887083007d90782072c06d5067f0650062105f2059b054404ee0497044003ea0394033e030f02e002b102820253022401f5019f0149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x38415209903080a4033be0a904c817c052019d505482640aa02900ce982a413205301480674415209902880a40339a0a904c8134052019cb054826409602900ce482a413204901480671c15209902380a40338a0a904c8114052019c1054826408202900cdf82a413203f0148066dc15209901b80a40336a0a904c80d4052019b3054826406602900cf882a412e071014805f8415209703080a402f920a904b8124052017c1054825c08202900bfc82a412a0790148057f415209103e80a4023ee0a904881dc052011f105482440e2029008f082a412206101480477c15209102f80a4023920a90488124052011c5054824408a029008e082a41220410148046fc15209101f80a40235209904880a4032011f1054823c0e2029007f082a411e061014803f2415208f02480a401f820a9047810405200fa904c823c052019007c02100ff83fbfa0fcfc83e3ee0f6fa81d3de06ef483a3c2060ef817bba0dcec8363ae056ea8153a6052e881439e0cee68333920c8e3831b8a0c4e081037e03edc82e36e036da82d3660b2d782bb52028,0xc7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c083307ea07a10758070f06c6067d063405eb05a20559051004c7047e043503ec03a3035a031102c8027f02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x7c837c15207902f80a7c41be0a9038817c053f20dd05481e40ba029f906a82a40f2055014f8835415207102a80a7841aa0a90308154053e20d305481c40a6029e106982a40c2053014fc834415207902880a75419a0a902a8134053e20cb05481c409602980832415208102480a7f41920a903e8124053f20c905481e4092029f506482a40ea049014f8832415207102480a7bc1920a90378124053c20c90548184092029df06482a40be049014ea832415205502480a74c1920a902981240539a0c90548134092029cb06482a4096049014f8831c15207102380a7c418a0a90388114053c20c5054818408a029fd06082a40fa041014fd830415207b02080a7e41820a903c8104053ee0c105481dc082029f506082a40ea041014f8830415207102080a7bc1820a90378104053c20c10548184082029df06082a40be041014ea830415205502080a7441820a90288104053920c10548124082029c506082a408a041014fc82fc15207901f80a7c417e0a903880fc053c20bf054818407e029c905f82a409203f014c0416a0a904080d4053e20b505481c406a029ef05a82a40de035014ea82d415205501a80a74c16a0a902980d4053920b5054812406a029c105a82a4082035014f882cc15207101980a7241660a902480cc053820b30548104066029f105782a40e202f014f082bc15206101780a70415e0a902080bc053f60c104c81ec0820198082a41320810148067f415209903e80a4033f20a904c81e4052019f705482640ee02900cfa82a41320750148067c415209903880a4033de0a904c81bc052019,0x124311fa11b11168111f10d6108d10440ffb0fb20f690f200ed60e8d0e440dfb0db20d690d200cd70c8e0c450bfc0bb30b6a0b210ad80a8f0a4609fd09b4096b092208d90890084707fe07b5076c072306da0691064805ff05b5056c052304da0491044803ff03b6036d032402db02920249020001b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x61828f00146040c0020008ed8146036b601b008ed0068023ae05180bbe0126078c804981230c127800930205a024c0695c09301751824ff812007e0087e02400f8010f804801e0021e009003800435812005600867024009c010cc048013002190090024004240086010b604800d80216809001a00428c120010fe03f002ff00f800bf804581e3e00f000bf0038002f3009800bc804581232009000bc3045e0022c08180040005db022c06d6c036005da022c06968034005d7022c05d5c02e005d1822e2c0474600b93045c8022c02120010005fe83dc18207d03b8107f41de0c103e81bc083fa0df06081f40be041fb06b83040f6057020fe835418207d02a8107ec1aa0c103d8154083f20f105481e40e2029f507882a40ea071014fc83bc15207903780a7f41c20a903e8184053f60e105481ec0c2029f907082a40f2061014fb838415207703080a7c41c20a90388184053de0e105481bc0c2029,0xae30ace0aac0a8a0a680a460a240a0209e009be09a9098709650943092e08ff08d008a108720843081407e507b6079407650736071406f206d006ae068c066a06480626060405ef05cd05ab0589056705450523050104df04ca04b504a0048b0469044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xf006601c0099ac0cc02b01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700246b03200ac048ce0640138091980c80260123f00f8043f806181e3e00f0043d602b010f3018604ccc026010f20090043fe06001f8081f80c003e0103e01800780206b03000ac040ce0600138081980c0026010320180048020618300081800430207f02d80fc036fc05b01f006df00b603c00dbc016c07001b6b02d80ac036cc05b013006d900b602400dad8086036c005b010006dfc0b403f00d3f016807c01a7c02d00f0034f005a01c0069ac0b402b00d33816804e01a6602d0098034c805a01200696804301a6002d0080034b605a00d8069fc0ae03f00bbf015c07c0177c02b80f002ed6057015805d980ae02600bb2015c0480176182b805d800ae02000bad815c0360175a02b806802efe05181fbf00f8023f805181e3e00f0023ce051813b3014604ccc026008f20090023,0xabc0a8d0a5e0a2f0a0009d109a209730944091508e608c408a20880085e083c081a07f807c9079a076b073c070d06de06af068d066b063c060d05de05af058005510522050004d104a204730444041503e603b7038803590337030802d902aa027b024c021d01ee01bf019d016e013f011000ee00cc00aa00880066004400220000)) else (if page < 16 then (0xed036de80f768037680f7680965006e2025da02bf40575602bec05e02ba5012ea025002d2025002ea029012e6023ac0473808ff010807e100f803ee807402b0807402bb605bbb01dce8076d807ed80763401b3401a0059a011006c401a005ac017e00b8e027003c7007801e7007801e2805400b4602387003c28016180163002d8017811bbf771b6f621ac7f81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070fe06b01f80adf80d603e015be01ac07802b7803580e0056fe06701f809df80ce03e013be019c0780277803380e004ed6067015809dfc0cc03f0133f019807c0267c03300f004c,0x7a80793077e076a07560742072f071c070806f506e006c006ab068b066b064b06380625061205f205d205b10591057c05670552053e052a051504f404d304b404a10490046f044e042e040d03f803e303ce03ba03a70396037e0366034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 17 then (0x2741173e09d97049e6827411b9a08d042c8823410b1600bcb045d5822e3c1171a08bc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c2051024811408604261821e8c10f260878b043e182168c10b1608587042f703980cfa81cc067ec0ea073fa06d026fd0368197881b409bf40e206de206d032ed0358137e81b40d7c40da06bd604b015fb03580af781ac057bc0d604bde067013f581af58197d817c0b7740b604b8e0438a043fa03d01afa03500efd02080f6080f406be80ec06bec076033ec06602bfc07602bfc076033e2031008c10188047880c4053880a402304062029c405e011c405e029,0x7760761074c0737071506f306d106bc06a70692067d066806460624060205e005be059c0553053e0529051404ff04ea04d504c004ab048a046904480427040603e503c403a3038203610340031f02fe02dd02bc029b0286027202510230021c020801e701c701a60185016501440124010400e400c300a200810061004000200000) else (0x1ca0c3f3072f383976c1a60cbfb06f836f7c1b60cbdf06d834f4c1878a0c3fd05e8277f417a0b5fd06082f70417a09dc105e82d7f417a0bbc105e82efec17e0bbbf05d82cfc41620a9b10548247041620a9b105782a7b01780b00550290119da08ded05ede8237b414b4a08dbd052f682c6c411b7a0b1ed055d58236f4157560a5eb05782aeec15e0abe50548296a414a085b50548296cc147560a3a7051d2828f7c17e09fdf04f823efc13e08fdf04f825efc13e0979f04b823f7413a08dda05d02781380920456d82ef6c1177608bdb049dd824f6c13f7609f9f045cf824f6c13b7609d,0x721070c06f706e206c0069e067c065a06450630060e05ec05ca05a8058605640542052004fe04dc04ba04980476042d0418040303ee03d903c403af039a03850370035b03460331031c02fa02d802b602940272025d02480233021e01fc01da01b8019601740152013000e700d200bd00a80093007e00690054003f002a00150000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0xea07303901ae0d50698308145800ae047810002200ff004802000e206c02801240520200088033c81e20ef072030815e0a2fd07d83ac13c09c049022a220c803401600a00490230022920d603b01780b0057023005bb817c0af053023805da00a004882381100108883380dc05e028013c08c00ef906a82f01700b505202640693405a01dc0e803c01c00dc06a0270126082f01700b005782800fe03f01be082bc14609003e7f83f41f609e04e0248115f40be05e02ec1640aabf03f810007f03b01c40bc04f01f5c01e008003f81c40d60500185c41fc08003f81d80dc05e01f7402e01600a30144001f20e106e03401820990304001de0e106e036019e0a00306a02d013809504902100aa035a2035419206402a012008a0420024d816c07601f00e006e02f014805a000e106d83601a00a0030520190079034015c0a004f0248022000f1074034019e0b005781c2800c002080f806a0300148082000f1074038419a0b003877036817c0b0057829813c09c04900baf00f804001fc0f207403400dc06bb80d0066832818804cfb079834fdc1e60d3f5079834fdc1ea0f3fd0768337c41da0cdfd07883b7c41da0e5fd07683afc41da0ebfb075832fbc1d60cbfb07783af9c18e0a7f7073829fbc1ce0a7ef073831fdc1de0e7e9073831fd41ca0c5e90728317c81d40e60720308145e60a3f3061f5828fac187e60ebe7051f3830fcc1cfca0a3,0x103c0fd90f900f060eb00e5a0df60d920d490d000c9c0c390bbb0b4b0b0f0ab90a7009ff099b093708fb0897083307d0075f06ee0697062605c2055e0507048a041903d003ae038c036a03480326030402e202c0029e027c025a0238021601f401d201b0018e016c014a0128010600bd00a80093007e00690054003f002a00150000) else (0x7f83c41d80e807082c015e070a681b00780300150090019d0c1e40729a02d014607401e00e0064024bc05c028c128034be058028c13c0900177f82dc1600a304f024005dfa0fa07a03b01c20bc03e6c035c1aa0c205c028814009904902281100188003fc1c20dc06b8280132060d506482ac132088042d3019806c02e0134092044008c001fa0e106c03341920a00305e02b00f806c02000f207403401800b205402400e0031fe0e106f82e813809204578030012008003881a009204101c00a404001100460024010005002080f007003001000440180088003c41dc0ec07083241600a9f107082c014009104702301110007e83e81e80dc03e7e83d01d00e506202900c97007801e40e206c0280124082030d606401e40b2019f907882d41520a60447e83841bc0d806802800c11007083441920300100044018008f406c030c128054f9078830417c0a90500102000de06c03401860a00304b822810803700be3029812c08e044021fe01e008003c81d80e807103601a00a00380184001820b50580280132040f1070828012208c0440042000c105c02c014003d01aff83e41ee09e04b824810c016f806282140f0049022de01f008003c81d00920380148067301380900468228109ae0c9053026411c088043c001fe0f907383601920b803c52019006802b81400920440047083741aa0ba04f02481157004001fc0fa071028013c092029be03f010007d03d01d00b9fa0fb04f027012408a03dc840e406a03301900840228781c80d40660320108045c80d4064031418408402a8127081520a204c82481140898003841bc0d806682800c10007f83841b00cf06682800c1ec0f306f03601ae0d504b015b4c18e0b604f025c124016fb05b02cc1440920197c83701b00d5066832416a09902a66832416a0a404c8230110085ec06e033c19a0c40460132f81600af055029812e0870176c03401920c604401c40d20298802400a00300100044010005d006783081600a2050024812208a0440043b41400910470220021e80b805a825011a034,0x177b171816c1169c163815fc15b3155d15071470140c13c3135f12fb124911f3114f10b810540ff10fa70f510ee00ea40e5b0e050d940d580d020cab0c6f0c260b8f0b380ae20a8b0a2809df096e092508cf086b080707b1074006e90693063c05e50582052c04d50471040e03b8036f02ff029c024601e30180011c009200490000)) else (if page < 21 then (0x60c2e8dd02d4da62bff6b07c01e2000f907403841aa0b803c01d7841b80d706783341400990307283701aa0d00668230099c20dc06b835419e0cd0500183701a00c30265f81fc08003f81e80dc05e01bd002000c105e02e01600a004000f006a019008cb815c06e01b80c005e02a0075f01f808003f81f40e805b02ae082f01700b005002040fa071f807803ac1d20c80347403081700b0054828813a08d0146082fc16803601a00ba680b404a81d007803801a8090033780b805a829012807d03c81d7841aa0b8050027413208800c51827412a05400c70830c13a09402a0062900c803401600aa050024804400bb00b70548280132088043806360140094044021c0ac018005fc03c010007903a01c40d806802c0140070030ce064031c1840a7043013c093cb0278137841b80a504e8264129e00cc03e81b7701b00d506182500a9d20cc06403141840840268127901980c8062830810804d024de01f008003e81e40d005502480e2980cc03601700aa04d0248047541920c5061028812408a04374035c1aa0c9062022010e048bc03e010007d03c81a00b003500cf403601a00c9062021c091f20e106e03401920c10500183e41c20c105e02a4140040ee07682bc14c08e0177702c015e0a6052823805d7007802000fa0710340140061fe0f107083701ae0a004c8182e00f004001c40d806802480c002340060020008203c01c0064023ac0d137807c02000fe079034015c070019a603300d80500218047f01f00f007083701b00d00600280100060ff07083701b00d005001829a0fc04001f40e806c02e00f2e20b403a00f00700350120052000f1074034017a070cc04801b00a00430180080011d00b805b82bc1520a40147083341780a004e82535419a0bc0500274129e00c804001c40d806802c0140086030f607a83601ae0d5063025812a056be03e41ea0d504001f40d805c01e7e838414009d04a0230039c20d505e028013a085,0x163f1627160f15f715d2156e150b14b51452142313bf132712c3125f11fc11b3114310fa108910260fc30f870f3e0ecd0e6a0e070d700d0d0cea0ca10c720c290bc60b630af20a8e0a2b09c809570901089e084807ff07a9074506e20671060d05f50584053a04b0045a03f60392034802e5028f024601fd01800110009f00490000) else (0x8003f41f40ec06a82f00f9d00d5068032418c0880247f83f41e20d505e027813809204501f2680b403a00f0070035011c001f20e807083541700b503c7f83f417c0bb051d501c80d4066032010807402e01580880157b03901a80cc064021008aba07203501980c804201157415406a01d00b80560220055c41d407a03701b00d604a0155e41cc07603701a00ce0460134441c807403601a00ca0440125e41c807403601a00ca0440125041b407a02f01700b60520254201b008803c01800a8048014006002000b7d03600f006002a01200322206c01e00c00540240064d40d803c01800a804800ca081b007803001500900197903600f006002a0120032e206c01e00c00540240065f410c046013005801c008003c4410c046013005801c008003d341080440120050018008002c441080440120050018008002d241080440120050018008002cd41080440120050018008002d041080440120050018008002de41080440120050018008002cdc1080440120050018008002dfc1080440120050018008002dc41080440120050018008002dd22d3828813c02200f5d02d382880456a0afe09c00e57e045021810800a0030012aa022810800a0025540450218014006e8471707503980d4066e8470307503900d4064e2c6ed07201933118dc1800ba02000eb3018d41800ba02000eb3018dc180040cbc63506001032f18d417403ad1465f0640308090042cc20c80610120085a28cc20c202168832f8308085acc1ac056d64689067013b771b141b405ad646890660133458330099dac1fc07edd86c5db46b3d6468bcbc637c6c60fc6860dc1c5d3,0x12ac125511ff1182112b10c7108b10010faa0f530eef0e8b0e270dc30d5f0cfb0c710c1a0bc30b6c0b150abe0a670a03099f093b08d70873080f07ab074706e3067f061b05cf059d056b051204d30494044803fc03ca037e0332030002ce029c0250021101df01ad01880156012400f200cd00a80090007800600048003000180000))) else (if page < 24 then (if page < 23 then (0xff06d030417e09c049022b681820bf057827012408af806002000f2074034016008203c01c00c0041cc0d6067031c1800850207e83701b00d506903100f207501ae802f41400910440043b81900b0055023809004101f80de000ff07e83d01b809e04e024811407cbf03f810007f03701780ae03e01bc001fe0fd07a03981c80dc06102880f9b00b804c824c110018d5064829013208c0440217a819c0cc065830811404f026d3819c06e02f013c09a0460076b033818e0c20450218108047fc053821c0f8029013f8833c1600af055029811c02ea083f810007f03b01b80bc03ebc830010004101e00e0060020fe057010407e037fe077031c16c08702080fff81dc0a6047010407e037fe066013008203f01be302dc152099047022010f7807c02000f2068030815c070037cf06483081600a2050024812208a0440043501980b403a01700b0055028013408803c01c00d40297e07f03f41f60bb04001fc0ec05e01f7403601aa0d006483081440a004902441140880240042c015e0aa05302380fe06f02780bbfc1f20f707503901840a2d606402d812e08f0430122000ff07883b01ce0b005481c3f81dc0c005b02c015e0a604f023807c02ea0030010004101e00e006e030017df81fc0c105782a812e09104382000fe07602f013c05dae0c905c02dc1400990440063f816c08003f81d80bc04f01c00dc05e02900b73832415e096047022010f0007f83041780b70580280133fe0fd07603a81cc0dc06a83081780a203e4001fa0fa06a834c12a07cff05802bc1540a604700bbf41ea0ea07303541840a2ff06c035c1a40c604b015bfc1fa0f4076037017807cd70648280132094044021c03135060020008203e01e00e0061f00b404001e40e806802c00f00700350120053b41a00a00488220021b00b7050026412808800c7f03e01ee0f207302d80fe079bc03e010007f03c81a00c205701c7e83ec1cc0e4061028813c09c049022bf815c08003f81e40dc05e01b80c005e0290077f02b810007f03b01b80bc03e01800bc04c00ed7068033c1920c404c82200917e07f02000fe0790370178082037d8050026412608800c7f03e010007f03c81d80dc06802f0160082038017ff03c01de0ce05701ba4010c08400851024010c0840084001fa0ef07603981c80dc06102f014407c,0x1a641a0e19b8192118cb185b181217a2172416b3163515ec1596153314cf146c142313c0135c12f812bc1266121011c71171110010760fc50f470e960e260dd00d7a0d160c8c0c1b0b690b060a6f0a1909b5092b08d4087e082807d2077c071906b5061e05d5057f051c04ab042e03970300029d022c01e3013f00f600c7008b0000) else (0x1fc0f007783a818e06e027df81fc07f03d01e40dc04101bd5404500a402200a004d5404500a403200a004d54045002800c004f907903a81d20c2054828afc0fe03f81e80dc05702780f806f7e07f01fc0f4076037015c09e03ef207883a81d20c2054828a680b403d81cc07803801b80d4049a209e047821809e011bc03e010007903b01a00b0035b803c00fa07103401840a0030dc06783341880ab0265c01e008003881b80d0050e0607203501980c9d00c205c02c01520a605202881320920457782fc1560a20456630614e01c00900180084e02640e004800c0043841b00c906102e01600a2050026412409104500600210007c83601aa0b805b82d413209703c00d2fa0fe04001fc0f406e02f00fbe01b00d504c822010e07801b00d0031f00b603c01040720298003fc1f20f707903c41d00e406102c0144070fc05a02000fa074036017007803801a80900290007c83a01b00d505c01f40ea035e806c03541920c6044012008be40f107683981840a2f7067031c1800970428102fc0fe04001fc0dc05e02b810406ff20d806a82d41400990440063601a00c205c02c01440a004c824812208a00c0043c41de07f037ec031c14009904a022010e018ff070837c1820bd04e0248115be0d305d02781380920454d41f00d604802000f207403400e0021fe0f105f02bc14c08e01776835419209904402175c1aa0c9050026411008700c0057c41d00d806783241100870246c03541820b50500264110018f806a83241800a004c824411008501c0062680b403b81d007e03c01c00dc06a024e805c02d41600a90530223541820b7050026411008700c7f030010007f03b01b80bc04101f00f0070030f805a02000fa07903b01a00700350148052680b403e81e40700350148052520b603b00f8070037013005b54148099046022010a045d806a82d415209904b0220031b00d505b82d41320880438062f00f804001e40e806802b80e2fc0fe04001fc0f206e02f015c07daa0bc05c02d41640a401a5c02d416409403e81e40eb4c06601b00b804f0268110019840b30450218109f80f807903901b80d806a831016809403a0152680d505a026412a07401e00e006a024,0x18fd18a7184317f717ab176c171616a5163415de156d152414c0145c141313bc137d12f312b7129f1263121a116910de107a0ffd0fb40f1c0e850e140db10d680d120ca10c3e0b9a0b6b0b080aa50a4f09d1097b093208c2085f07fc077206f4069e063b05a4051a04b6045203fc0399033602d20261020b01b501510115007e0000)) else (if page < 25 then (0x1fa0f507903b41cc0c20514001fe0fa07b037815e07ea003000fa07902080e0060020e805c02bc1520a60520222900c803c81a00aa050024804400b9e0c906102dc14c0a204c824811c08a043ff83e41d00e106c02e016e078ff07702ec1600af04700ba6c0b603f815c08203801b809802ddc0be05e82bc11c02eff06d02fc15e09e04e024811540060020008203501800a4041fa0d5050027413208c88024009a0490180080022008d506482c4128088042e783341840a90510280124091045021f5c1a00cf06483101840a204c8248114048cbc5a705100e804401ef907983701b00d506903100a93405a01d00aa03c01c00d400bf40ee075832817bc20dc06a82f013a0990464001c20dc06c033c140060f807802000f207603881b00d005802800e0061fc0f004001fc0ec071036018409e03e0187030b803c010007f03c81c80e20500185f40d803c01a80c0054011002dc40d803c01a80c0054011002ff830416a0b00500264081820bc05b82c015e0a004c81035419a0a404c8230110085e1066830414009d04a7c83d01c20dc06a8310128054d006102bc1440a004902441140880086802c01400910440214021980c803601a00b80580280134092011002c001820be05c0280081820be05a82c01400990205f01f808003e81e40d805c01ac041d00e1064831811006102452019006802c015c0a0049004001f6014009904b0220082039014ec03401920c404401c40d2029afe0b401a7403841920c404c8244110048aa808a02480a40140098802400a004901800800220058003f41f20f406e03601840bc05c02a414407c03c6a8310152099048822010b4c06601f40d805b028013c09a00c9b02d80fe05701f00e006e02600cf8030012008003881a00a004101c00c004001100470835419a0c906302641100488882100880350120064018008002f083341600a004882200210007883b01c20cf05781c2000f906082dc1600af050010377033017409e04e0133e01e008003c81d00e206e03601a00b003801870303901c40de064027df01f808003e81d00d805b01e4001c20de06a8340140060aa811004802280a004f018008002200a0047902d81680b3051024806e035,0x192d18d71880181c17c6175516cb1668161215a1155814f51491144813e4139b131e1294124811e51181114510ef109810010f770ef70e930e2f0dd90d760d200cd70c740bf70ba10b170acd0a770a1309af093e08db0878085307f007a40740069b064505d4056304bf045c03eb0395033e02da028e01f701ab014700f000630000) else (if page < 26 then (0x7083241820910460220021b40c105f82bc138087fe07c838418208703f00d402bb00b8050026412808700c7f03e414208703f7a03701b60d806b8354188054fe077030016c0b0057829813c08e02080dc05dfc0f007303781a00cf066831815c08e038813805f29042013409202400a002000bb00cf066832418808804381233c18c0a604b022010e00f8003c41d80e806782c00e10007b83c41d80e807382c00e12e05701b809e03e01800bc04c011fd07c83b01b80d506081f2e00f004001c40d805002780be680b403a00f006e0350120052800c003c81c40820350180082000fd07d03e41c20d503e7c835c16e09904a0220031fa0fb07c83a415209e04e021f601aa0b804c825811001800ad0018008002080dc06a0300104001fa0f406a833417807ce8070836019e0c9044021c09120086028011806002600b004401c00c004001f601aa0cf06683241100870247e83e41d00d806a830417007888024009a04901800bc022007f403e01e00ea07203501980c8054021008af00f804001e40d005702480e006f550220090045013c0600200088030014008f806402000f207403401600a004902200e0011c20d5066832416204cb803c00f20710268124082030e106f833c17409c049022bf41f20e106a8340140060ed4703f0075039819c0b005782a814c08e03700ba000fd07d03b01aa0bb03e578280132091046021c021e00ef05781fc0e006fe8070835c1a00c9044021c091c20cd058028012208e0446a82e014009904b0220031fa0fa07a035419a0bc03e78035418a0700228017a01700af05482901100878003f41f20f606a82e0132078c406102a414409904a024811808a042eee2bf83081440420116602d482e814409e01144012004f02680c00400110045000fe07d02080e006e0300107a03841a00cf06682f41700b504f027012809204501300694806401a00aa050024811801111043013c08c02600b0044010007a082ac0d803c0180090019fe0fb07a83981c80c205102781380920456a833415209904402175419a0a904a022010bd80dc06803341880a50267d03d41bc0dc06d83541940c502d4001fa0fa076037008203d,0x18c71871182817c5176f173316d016391595153114ce1478142113bd134c12f61292122e11ca1173111d10ba10570ff30f9c0f390ea20e3f0ddc0d780cee0c7d0bf00b590b100aac0a560a0009e8095e090708b10868080507af0759070306ba066406000583053704eb04870423036503010290023901af0166011d00c700570000) else (0x5c01e007f03c81c40d806801800bffc1c20c105b82640819009003c81a00ae050027812406002f00880300114904801400600110070030011fe0f1070836019e0a00305c01e008003881a009a030008ec02e013209404401040420118003fc1c20d80678324140060e0607f03e81ec0cc064e0607203881b40cdfe0fd070833c19a0a003078030010007103601a009204101f00f0070030008fa03701b009302a6082f01700b005002040fa079f906a82f016a0a404c80d3e41aa0b50590264069fa0f503c81d6800c004001040780370180083c019008003881b00b00500248118052011f004801c40d0050027813405e020008dc41f008003c81a00c205701c00df541920b805a82801320960447f83e41e80e806c02e00f1fa0d505a82a4132034d806a82e01400990440214031c20d505c02d414009904400635817e0a704b824810c0168003041700b00528280081b00d505f82f01700b705a829014009901a0063d41be0d3061025c124052f506d03581a60c2049014a6c0b603f81d808203801b80c802d7007801e40e206c0308140060029fd07083041700b005001031c16c0ae053828804d9809003601700a004d02200c00400110046a8324152099046022010be009004001c40a004f02680bc040011e806c03541a00c9044021409110048018409204101480440190007e83d01b80b103e7603701a00cd06502f4099f00c004802000f207403401600a004902080a4040011f907402c01520a60520264111f00c004001fc0f206802c010406e020f907b03d01b00c905c01c40d2029bf05b810407f7007802000fe071036014009e030afe0f804281e2bf83e01840a203c468214098006f907083041320940440063b816e0af047023405dfa0e1068033418808c0267c02d00fa07903881a00b003801a809002910048018409a0410180044011f20f607403601700810388106e00f004001c40d004f0178046e00e906482a41000710268047a01b00c9062023c10e048be05e82c015e0a604700bb77169c1840a202d010807402200f6683241840a9051025012408a042c401200710268080022008,0x184317d2178916e51681162b15c71564150014b41475141f137b133f12dc1286123d120e11aa112010a310320fcf0f790f300ecd0e6a0e140dbd0d260cd00c7a0c090b980b420af90a6f0a19099c093908d5088b08350784072106a40634060505940562052304f4049e045503ff0375031102ae024a01e60190013a00c700570000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0xd506682d4132088042d7f060027808141078033012008003881b00a004f02681100600110045c0298110078033012008003881b00a004f02681100600110060022aa04a412e08a043011806e02600700280117c0a603f019809204001f40d805002100f007402200f007001800a0030012bf83300997c0a603f019808003e81b00b605002680f0019fe0e106c035419a0c90500183fc1a00af053028012208804380bbf01f00dd04001f40f206c034015409204101c7f83001760b0053010005c011007ff838415e0a004f825803c00fa603300d8050022002e000fd07c835419a0bc03e67832415e0a604b022010ff20d705c02dc1400990440062000f907a03a01920c104c81e2000fd07a03b017e0bc04f027012408a03e4d41e009004001c40d00500180080022008ff07c83041700af0500103b01b80d5068033411804c022fc835416a0a004c8220031ec0de06d83601ae0d504b015bfc1e20cf0668304160070d706a82e0132094044021c031aa0cd05a82a4110085ff06082f01700b00500102000e106e03601400710300144093fe0f907383601700a904081c408310048014009e0300178044018008bf83200f206802b814009e0490047c83a01b00d505c02dc16a09904401e0068018b803c010007103601a009a0490186f835816c097049021802daa0bc05c02d410a07501a44013209002c81400600190088033841ba0d506082fc15e09e049022bd41740b605982881240329404001d00c10580280132088034012408003801a80a4023fa0e106c03541a00c10500183f41c20d806683241820a00305f01f807d03c815409a041b802000e206e0340134060011ff07e83841b00d706a82800c1fe0fd07083781b00d505001825007703400fc07003701800a4048008a403200d005802a81340920110047f82ec1600af053023805dfe0fd07083701ae0a004c8182f00f804001e40e807303400e006ff00c804001e40d0057028013c09203801b8022f20c803c81a00ae0500278124011fe0f907403841b00b705481e3f81f60df06b033813c05ea003e41b00d506002f01700b505202641100790388104060011f8078030010007903a01c40d0058028010407c03801878030010007d03881a009204101f00e0060011b803c01000710370134060011ff07e83ec1c20df04e02481150007e83e41c20d505881f2800c003e81c408203e01c00c3f41f20e807083601700b503c7e83e41e80e80708360170078,0x1c081bbf1b8d1adb1a0219751882185d17c5176216f2165b15eb1588153e14e71491142e13ca133f12b4125e11fb11a5114210ec108910400fea0f790f090e980e270d900d1f0cc90c730c020b920b3c0a7d0a1a09b7096008fc0899083607b8074706f1068e061d0586051504b2045c039002df024801e40181012a00c600630000) else (0x1e00c004001f40f207103401400820300100067f607f03ee00218108040fc04302100f9b80d4068032014409204302100996c08604200db701a80d0064022c10805502601275010c08402a7802400f2071026812408202f008801fe01e00bc05c02d414809404001f40f207103401600a003801850410804401a809003200c0040016200cf047821c0600200088030011100480140060020008802ee010107c03c01c208003c01a00a0030017f8030012008003881a00a004101c00c00320110045c02020f00708300100068028010006002ff004802000e20680268080022008afe0f006102880e1e00c004802000e206802681040700200088023f819c08003f81d80dc05e028013c08c0410178047c012008003881b009e030017808002200cf80490218108078e806c030c110048f80548264112078f004302100e10107c03c01c20c0040fc030010207d0388102bf0248114086005001be81dc0eb06e034019a0ca0265b82c015208b03f810407fc20df06b82e81380920456402400d00580268124060020008802000bcc0ce064031c18408904302100937807c02000fe07903a01a00ae049be03f01c20dd066822810c08403c81b00837807e03e01ac0cc04001e40d004c01c00d7c018008003e81e40e206802801040700300106002d413208804281c40a2040008fc02d413208804281e00e2051008ec02e01400990498063c018008003f81f40e206802080c005e020880384142099026812406001100457f07f01fbc81d40e906483081520a2990448120051c20d8066830c110048f20750350198084035011002800c004b5009c049022810804d006802abf15541255d02d00e803c01c0055640b403a00f00700153302d00e803c01c0057203501980c805a02100e804401e00e002ad010807402200f00700140060025501a80b403a01700ac04401e00e002b901a80cc064021008801400600245408402200500180094502100880140060024cc08402200500180095406a02100e805c02b011002800c004fb03f81ec0e4066032010807402200f00700151404a015003801800a8012640b203900e806c03301145012805401a0070030015,0x18c5182e180b17dc17ad173d170e169e166f15f2152714b6144513ee136312bf123411c4118510ee104a0fc00f840f480f0c0edd0e930e4a0dfe0d9b0d450cef0c650bf50b840af90a6e09d7096708f708ae082407b3078e0738070906c0064405de05b9056f052504db045203e3036602f702ad02630219019c010500ae00570000)) else (if page < 30 then (0x3e018008003f81e40e806802080f006e030e106a82e016a0a004c825811180084040011008203e01e00e006002400a0030010005bf03f810007f03d01e40bc03e01bfc03c010007f03c81c40d0058028013c070037f807802000fe07903881a00b005001c00dc05f7807c02000f206802b8154070037ff07e83981c80e106683081780a203e7f83f41c20dc068033c132060afe0fc06102880f90007883b81d80e104881c38419e0b0050024411c08c0444001e20e106c033c1740a004e0248114060e106682a414009104702230015c09003f81f40dc05002080bc04c02000880235810c084027812408f4806401a00ae0550248118010005c804302100911c07203501980c804e02100b804401e007802800da808403c81700b005502200d4018008002c401c20a104c81400600110060023e01cc0d606102e01520a604c825812408a04480db5810c08402b5f81e20e1061822810c08403c815c08202f008803e000fd07883841b00cd0500183001520a7042010006d5c08604200bb3019007d03401600aa04d02480440110007e83c41c20de06682800c15fc1fa0e105b025010a04101b00840230007603841b60d006682641180600265e01f008003c81d00d005802080d6000e106f03701a00990306402a414e08402400daa4132089011e7832416e0a604c8248114087007f0835c1700b70500264128018ce043021009de009004001c40d005002780bc0400110046ee2d3830814405a021010407e02f0115550600278124040ec070836c19e0cd0460133c012008003881a00a004f01800bc02200c0045c01f80f006702000f2071034012408202f008c001f00f007603841aa0c005a8207841aa0c90458133841b00c30440130091f008604201e30815c08604200bbf810c08403f7802400f2071028013c09a02f0100047841b40ba050826412408ae106482a41320910470230111b00b80500264126088ec06e034019a08b0264001fa0f0070832418009904081e40c0051008e703300e205102600462009002800c0040011006001f3010c0840267e03c010007d03a01c40d005c02800f0061e00c80308144023d80bc0580290117980920450210098004afc0920450210014004,0x193a18b0184d179c172b169415fd158c150f14ac146d141613b3132812d2122e11e51174114510a110170fa60f020ed30e2e0dca0d810d520cd50c710bf10b730b020aab0a620a3309c30960093108a7082707e8079206fb066305f205b6056d053e050204d304560400039d0354030b0273022a01c60197010d00d10095004c0000) else (if page < 31 then (0xb883f810007f03701780ae04101bff83e41d00d806b8304170078f1070828012208e0440042a41440990448043f01520a704201f006dfa0d505c02d41640a404a5c01e00ce06602b8100071034014006140060020008203c01c00dc05fe80e106c035417a0b605a82cc13c0940450150065e80d506482e016a0a904c825011008501a7e03e010007d03c81b00d005c02c00d4033e00c004001f40e20500278104070037017f803201800ae04001b00a004f02401040700370134001e20e106c035c19e0a00304001fe0e106e036016c0a004c825c124086030005a980cc03e81540a004d0248033c018009004001c40d006102801040700300088022e00f004001f40e206803080c00238d8c6a57f06d03081800ba051027008404001d008a2c1080060027c83541700b5050026412c088a483c018008003c81c40a004902080f80700308e03901c40de066032016808403a017008803c01c007802800dfa0d806a83341920b504c8153841b00b804c82581280410108046980cc03901b00cc064028013c09a04402100e804401e00e0030015d00e106a83341920990440122000ff07083541a00ba04f02701320920450182d383f81e00c205f02a81520a2049023810c08404001fc0fa07603881b00a004201f00c004401efe07802000fe07a03b01c40dc06c02800f80617c0aa054823810c08403f81c40df8009004001c409a04101e00dc0400110045041200710268080022008ce04f024011e0860278047f81ee0e606b034c16c07686042010efc0fe070837c1ae08604202000ec07101f5a7061028812408604201fc0fa07b021008803d8dc1b40c205d01fc0fa07b02170833418c0c004701c40de04e02000bffc1f20e106e036019e0cd0304001fe0e106c033413e09903052019006802b814009a0490040017280d405a027012c0840220050018009c20d0064031811c071037812005f840b0053024810c08402080fc06e011007d702400dc05002780f806002f0130044018008ae04801b80a003e01800bc04c0110070030011fa0f107703a01c20b00387882c014808b043021008203da6044019809003881bc0d8050027813408803001000440197906402400d00580280124040011004001e800d5064030016a0a904c82000f204801c00c00417c0a603841b00b805a82a414409904902281120790360150092041008c401c20c0050826409a04902000c00233605b01fc0f204101b809802dd80d006102881240860420150099f808603e001bf010e07c00264831c14c099047022010e05602760026412e04001b805f841b80d8068028010c08403f0182f80f1070833418608604001f40e807102a80f3d81b00c304b0218108056,0x1eb81e471de41d8e1d521d091cb31c351bd11b2d1aa31a19198f18eb188717e2177e16da166915c215931530149813cd136a12fa122111be11260ff00f590ee90e5f0e080db20d5c0d3a0caf0c150baf0b320acf0a6b09fa097d090d088307ec075506ff069c05dd055204ad03c7034902e502750246021701a7015e00ee00560000) else (0x3e01e008003e81e40e206802c01400700350187802c014008e04602200e0010c803401600a00490220090028011002fc03241600a004401e00980109a02d00f207402080f006a02400a7f02fc1740b6057027b5c1920b8050026411008700c554048022810805002200d406002000c8044014005f807802d010007903a01c40d005802800e006a03000a7f83e41e80d806b8304170078ff07d03e41ee0ee07203281840bd0516c02e0140099044015406a015b0050022c110010fd07c83041600a004c81f40f36808604200d2e00f003f81e40e206c03400bed41320288003841b80d806b83541880a004b82500c0054f806a032010c08402cfc032012008003c81d00d0058028012407003000880300100078003c81c20d5062030417e0b5052028813809904a024811405402080d0031e20ed07303601aa0c406103041700b50520288128054f1070835417e0b805b02b814009904a024011608003e81d00d8060028010407c0380088030011f00c8048022c10808003c81d00d005802681240700300088022000f1070835419a0a004c8183dc1cc0bf057029c1440860134001e20e9070835019a0c8058026410c08403e81740a2049008f8830416a0a904c822410c07802a57f06402781380850245e01f00d505c0280132094043021010007f03c81d00d00580248062f00f806102e014c096045021810808003c81d00d0058bc03e01700a304b022810c08404001e40e806802c7602fc1780bb05802901197907e032010007f03e81d00d005c02c01540a0049011007803800a0045c02a41320890140042000e106a834019a0a004c81835c1aa0b80500264128088043f883041780b805002040f2061f107782b80dffc08703f00132012006802c0134092030010004400bfe0e106783341820bc05c02c014009c04902280c1c20a004882381100510087c03c01c20d5064030416a0b0052026412008b03881a00a004902080600117c07083741aa08003e81d00d803cf907083541820b50548264033ac0b604b822f9816c0ae053822f841b00d706a83241820bf05e02bc14009e04a024811408502a7083041780b80580280102079038fe033815c07c03881bfc01980c804802000e206802400800220088803c019009004582000e206802c014009a0470088023f41b80d506482d413208502a5b0288138092045021006c004aa808a04302100157807c02000f206802b80dc03310048014009e0300088030010007ff07e83b01b80c105e02e01600a004e024811407cf006402000e206802c0134092011002f80240100071036014009e02f0088030011f20f007083701980c806082801320900300142aa0534114084022009002800c0050022000da06082f01700af050027012408a,0x1f421eab1e481dcb1d681cf71cae1c4b1ba41af31a901a1319b01974191118e2187e185c17c4177b16b015bd150c13d9130e12aa1247117b110b10bf0fe60f340e8f0e390d530d0a0ca60c430be00bb10b820b050a610a0b091908a80845081607da070f069f065605cc051a04b70454041503b10340029c021f019500fe007e0000)))) else (if page < 34 then (if page < 33 then (0xfe07802000fe07d03b01c40dc06c03301900a004201f00c004401e00e002b841820b8058028010c08404081c40c3fe0f907303841820b8053826410c0840204001c20d806a82fc1740a7050027012e09204502181080608003fc1c20d806a82e814009e04e0248114060f907803841aa0c806082f013209004302100f80600285f01f20ec07083601aa0ba051027812408c045021810808003e81b00c205401e7c83841b00d506082f01700b005002181080810388183841b00c305d027012c09204502181080568003c01c20d506403041700b004e0264124090043021010007f03881a00c005801a8080032011e106082e01600a0043021010207f038f083041700b0050021810807c0204001e00e106a83041700b004e0264124090043021010007103401800b204901a8064023f00b403e81e40d006102c00e006a02400a7c032016808003c81d00d0058028012407803801a8090010005c803401600a004d0248090028008002e402100d0050024811808802400a0030010005d706a82e013208804380d402a005f807803301900a2048021c10007803881a00b0049fd07a83b41cc0d5061028b5816c07f03c81df5419a0c104e8266000ff07e83b01aa0bc04f027012408a03e57e088024010e05002480c004171042013409202400a0030010005d806a82e01440a004c82401100870308164092010fe07d83c81d40da05f81ebfc1900b0055029811c04801757f06b030814409e04e015a6412e08604201fc0f2077e505102481140860427f03f01e40ee07603981c80c205d02a81440920430212f80fc07c83d41dc0ec07303901aa0ca06102a814408003f81f40d8035f805a02000f2074034015c07803801b80d40480149a83f01f00f004001fc0fa07903a01c40d003c01c00c2aa022810803500c8054015c20c105c02c014008604202040f2071afe093ba008be106e03601a00cf066831c1880a003001331014809d04c822010bf20e106082a414a0a00206782c015e0a605282380de02ef007082c01520a205002200e00510248043841a00a905002441100870270130021c20a905102801100860420130021c20d005802a4140092048822010c04c0084001fa0f806e03501780b405482940f80799a02d00fa05501b80d4048014c605f829813e099044021fe019c08a04302140f0049023ff03dc1be0da067027812e05e8003dc1c20dc06c035c1400970305c41080440120050022008002c001fa0e106c03341820bf050027012408a03e0183f81f60f5075036817407ab0055029811c08604201c40de04f0177702c01540a6047021810802e8003681820a9053828013c09c04c82481140898003c01c20de06c03381900a004801800a13405b02d010c08403a00f006a02400a5a024811408401a0013f01b00c805c02d01440a004c822010807c03401540a0024008df81fc08003f81c40bc04f02080dc066027,0x20f420021f851efb1e3c1da41cf31bf31b421ab8198419071897177d16f3162815ab151414a4140013aa136e133212a7124111d0112c10d61073101a0fc40f7b0eca0de40d400c8e0c350bb80ba00b880afe0ab50a5f09fc097208f5088507fb0770070c06b6065305f0057f051b0476042003a3034002a8021d019f0156008b0000) else (0x3f01f20f007083541820b8058026412008604202000d006002480d40440200088023f01f20f007083601aa0c806082fc17a0b8054824812008604202000d006102f01700b004901e00d404401e00e0044014008fc07c83c01c20d506403041680a904c82241000680308124040011fe07e03e41e00e106c03541900c105c02801380900450218108080034018409203c01a80880400110047d03c81dc0e607203281840bd0514001f20f606c035417007d03a80d69011006a833419009003401900b00540280130092042011008002200a0040012bf022810c08402b812408e00a0026350be03f01b40c205d02000fe07d03a01b00cc06402100f3c01c20c105c02c014008103c81c00c3f00f006c03541820b805a0288140099044021010007403801a009203cf807803601aa0c105c02d01440a004c822010808003a01c00d003c00c7c83c01c20d506403041700b004c824411008703801a00a002400c00300100058003c01c20d505002640e00510248046000e106c035419a0bf05d02d815c0a004e02481140608003f81e00ec07083601ac0d50500278118070030012408a0058003f81d80e106c03581aa0cd062028013c08c03f81800ae04cc804201a00ae0500248110048014006002000bf80f807803301900c205a02b8144092045021010007803881a00320149a03f01900b605a01e409002400a5c41f00cc064028812408704201e0048014008fe83841820b80580280102079038fe03e01c20d806a83041700b00500248114081038ff83841b00d506082f01700b0050027012408a0307e03e01e00c8051024010e08003c01c40d00500180082bf03c012008704001f40e20680280124060020bc04d01f00b404c82000fa07903400d40480199a02d012a07d03c80d4048019f805a02000fa079034015c07803801b80d4048014fc07c03c016808003f81f40f207103400dc06a0300120053f01dc0b0055029811c07c01770835419e0cd06202940990007e83b01b80bc03c81d406bca0d504c8230110085fc07c03c01980c805a026412409004302000e206800c80440194808803f01f00f006402d0132092048021810007103401400920190088033f01f00f006402d010c08404001c4032011b8833016c0b4051027012408702480d80320148003e41e80e106e03601ae0d506202e01400780300152fc0fe06b033816c0b404001fc0e204101a5201fc0d6066032012408703f01a00a0049008e6007083701b00b005782981440a004c825011008702080fc06e02200e0062e8028813c09c0115a604e0072bf0248120010e0617e08003f81c20d806a83041780b8050027012409004502000fa07503881800ae03e01b80d404e0108003841aa0a004c82400e20600288124021bc0dd06c035c1aa0c604b02540adc20d505e027413208cb804001fc0fc07803841aa0a004c82000e20680300140023f80ce03f81f00e206ffe06f83681ac0ce04f01ffe41b80d806a834818807502a5f81fc0d606702d816808003f81c40bc04101a4001c20d506402801320710300144098048008c001fe0e106c03541820bf050027012408a0305c01f80f006602000e20680280046e00fc078033010007103401400980309b03f81f20f707302d807c03801b809802d10066024812008702801240600200088022200cc049024011408402480c00400110040012000e106c035417e0ba05b02b814009e04e024811406091047821810804f007ff83e41c20d506082f01700b004c825c12a09204301e00c0016,0x27ee26e22554247c232f22bf224e214e20db201a1f9d1eb81dd31cd41c561ba41ad81a0c19751890181f17871717167315cf151e148413ec138812e4122611c3116d110910c00ff50f020e780de00d2e0ca30c0b0b160ad70ab20a80093008a5083507ec072d06e4068e062b059304fb046303f2037402e9025e01c6011400cb0000)) else (if page < 35 then (0x10007f83681820b004f02701320870206401a00c205802681240480140040017e016808003e81e40d005801c00d4048014fd07883041700a004c81f40335fc19009c04381200753c09c048021c020004afe0c804f027010e048fe07e03e01900b605a02000f20680240090029f00cc04a81f40f006102480d4022005fc066032010e07c03401600a004901a80900339006802c014009a04901a8090032008002e702781380870270013f01f00c805b02d010007f03e81e40d00480120053e01aa0c205c028814009904902281100780308164093f80f807b83d41c80b403e81e7f81f80f207883b01cc0e406102e815e0aa051024810c084e806c03541920c6044016408bfa0f106082f01700b005001f40e35501b00b804c8258128090045022010805002200d4060020008802800be00c10548264051fc0fc07c03c01c20d506482e01680a004c822010e08003e81e40e2068030013809804801a80c0048019f007483541a00c906082d01520a2050026410e08003c81d00e003c008fe83041700b005002040fa071f807083601aa0c105c02c014009c049022810207c03c01c40c17106c03541a00c906302201080480120050018008002e702b80fe071037df81fc0d605b02000fe079037017807d7e0bc03f81f80f807083541920c105c0288140099044021c10007c03c81b80d006001f00d4031e00d806a83041700b0050027012408a04081e40e00608003e41d00d806a83241820b8053828013208804381e00913809004380d40320150087f83e01600aa05302380f002eb005782a814c08e03f81c40dff00f005a02000fe07903b01d00e206802800dc06a03000a4d016803b01c00dc06a02400a7e83a41b00d506683241840bc054828813c09c04902280f807903a80d6e206c01d80d406002f0120033d01b80db06c03541960c402a6482d014c099047022010e05601a4d01fc0b605a021c0fc07401e00d40297807c02000fe07d03c81a006e035e1064830414408c0440218108010fe07e03c81d80e6072030817e0ba05782a814e0a20490218109d00d8067832418808802463506d030817407f03e81ec0cc0640215d2051027813802200f0072fc0df05f826412e08604202000fe079038813c07dfe0fd07d835413c09904a8248115f80f807203701b00d506182d00e8054c105b82a411608604200bb0416e0b0055029811c08604200ba000ff07c83841b00d506402fc17a0ba05c02a414009e04e021810807d03a8180092035fb06f82fc10c08403f7e03e01e00e106a83201820b4054828813208904001a0092011b4e110061028812409004302100fe07d03d8140084030011008402200c0045001800b404001d008403c01c00c002bf01f20f007083541900c10548264112080034018009203501080466c0b603b016808403e01c00dc06a02200f007002c00f0050012900ff07c83841b00d506403041700a9050021810807d03a81a00c0050024810006a008dc06c035418809302a5f82000fe07b83841b00d5066828010c08404001f40e206403000f804401e00e002bf81f80f907b83d01e00e607083541900c10548298132090043021010007203401900c0054024810006a02201080440117e08003f81f20f707083681b00d506682fc14009e04302101000710307f03f01f20f707a03c01cc0e106a83201820bf05d0270132090045021810808003901a00c806002a01240780350110084022008,0x26e5266725ea256024fd24b12468241c23852308227121e7219e20fa20491fe61f281ec51e551d6d1d311be41aff1a9c19d1191f18e318651731168015c1156b150814a513e71383129e123a11d7116710e9107810080f3d0ee70e670e0e0d690cf90c7c0c260bb60a9c0a53098808930816073e06720558050f04020281019b0000) else (if page < 36 then (0xda06c03541740b805002781320960450063681aa0ba04f026412a0920456082a413208804000a2000e106c034019a0bf05d02801380920450183841aa0b8050026412c088042f883841820bd05002200f80108003c41c20d806682e814009c04b82280c14806401a00b004f0248044010007be03c41c20cd062030417a08003e81e40d805502600d7f01a808003e81e40b0055026812406a014f8073030417e0a9053826412e08b04302000f207403400d6000e106a831417e0ba05c029c14009c04c825c1140880428182000f806082f01700b005002000fa079034016006a019008fc03c41c80e106a83201820b805a0288132096044021810007d03c81a00c0011f807883841aa0c806082e81680a9053827013209004382000fa079034018007803500c80500230007e03e01e20e106402e01680a9053828814009c04c822010e08003e01e40d006001e0046000fc07883841aa0c805c028013209604401f00f206803000d4022005f807883841aa0c105e02e01680b004c822010c08404001f40f206803001240480118003f41f00e106a83041780b805a02c0132088043021010007903a01a00c002400c00466a0f806e030414009904b821810808003c81d00d006001c00d7d8168084033011007803800a0030012000fc07c03841aa0cc06403041780b40548288132088043821010007d03c81a00c0024008ec03541700b4051028013208804381e40b204901a6c03541700a004c82200b20158003f01e20e106a83201700b0051028013208c044021c10808003e01a00c004101f00f007003501200470415209903080a3c41820b8050021810808103c8187bc1d80bf05e02c01480a2046022a2009003081240820110060022fa090028013c05e0110060023f01f00dc06c03541860b403a0153e01e20e807083041520a204c82241000790340184092035008fe03e01e20ec07083541900c206082e81700b20530270132092046022811208604202000f206803081400920350047883b01c80e106403081160860420154098049e106182f410c0840267c03c41820b805a028013208003e81e40d005c02c015407803500cf003041520990147f021810a07e0037c03081700a2050026412408a04401840b2049c806102e01440a004c824811408803c81840b2048ae04802000e206c034014009e03e0178044011fe0f107603a01820a9053828013208604201c00817807c03c41820a004c825c10c08404001d00d005802000d6a4132089005c001fe0c1050026410c08403c80e406bd80dc06783341880bd026458210092011004de01f00b6043021010007903a01a00b1f80d505c028013209404401fc0f807903bf702c01540a6047021810804f008803ff41b00d506182500a9fa0e806a830417009904302100f110048022c10805002480bc040011c1054822c10c08401b00ba000fd07c03b01c80dc06a02f016807c03a7883981c80d5064030414409e04e02280f8048bc03e010007f03c81d00b003701ac001e20ec07402c00c2051008c4416807401e00e006a02400a4001fe0f907883bc1d00e406c03541840bf05c028abf830815c0a204f02700b402e8003c41d80e805802b80fe06f017d7e058028012408e04602200219009e04e021c090004,0x25002476241323ca233222cf226c21e1217020be20341f761eaa1deb1cec1bb91a9219ac18a0178616ba163e15171473141012c21286121611a6114210de106e0fa30e2f0d980d4f0c770c3b0bff0b680ac40a2d098908ca089b081d07c7078b070d0683060605bd054d04dc048603fb036402f3028f022b0186012000af00490000) else (0x10007883b41d20e106c03541980b00550298140090047022c10c08404001e40d8060028013409203c01a80c002200cf806402000f206802a814009a04901c00d4011f00f107483841aa0c105e02d01520a204c825811408904001e40c00540248046000f806082f01700b005002000fa079034012406a019008ec030c12c08604201fc0f207702b7c03c41c20d506082f01700b0053026412c08a044821810808003e01e40d006002a012406a011,0x56d03f80361026201a301330000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2310 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7914+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7914 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7914 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7914 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7914 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7914 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7914 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7914 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7914 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7914 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7914 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7914 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7914 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7914 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7914 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7914 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7914 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7914 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7914 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7914 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7914 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7914 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7914 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7914 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7914 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7914 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7914 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7914 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7914 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7914 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7914 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7914 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7914 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7914 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7914 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7914 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7914 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 6, refAt (2304+i.val) < 7914 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2310) : refAt (i) < 7914 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
    · by_cases hp27_32 : i < 2048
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
          · by_cases hp30_31 : i < 1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7914, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2310) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7914, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2310
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbf07e88099404e2010d06328009c1296110907a7800541da603030765809b607560e428134c0b9405c6034302b3811bc08f20c53075a80e9411ae08e901e5812b4114a093107f1842fc1a7a080b006683f3c1d16017503e2826ec05ce02eb00d28066c1c620337076980c0c06120a27024383a74030a0e43042e8402c07520905048783c042402069d0291406161fc608d7074281fa40142026b005482504004e0e75000a84472003b08d701d28159c068602e3017283f8c137611a9017483aec05d604c7025e80d8c003a03210193806141ce20fdb0119809041cf2069b0745824cc188202690470846ec237a11f28134c159c0686042b04a6812a412660e7907f1808cc10f609bb079c80f1c07960e8507c080334101600ef05bf847e41d96025906f583a740752026d0134809ac04de02a703f8820fc208a0a67073a8316401fa04f504e28013c00aa0fb30886829a204830567069e83b3c019a0e8b00c6c05d424110185826380b8c05ca0fe3017480bac0ace0343046b80e941f9e0e8b00ba806140342120907648033420d10185817280b8c0686056707e783a2c02ea07c5000e80c9c0642035b025e8131c11ae03a507f1826ec235202e9075d80b9c05d6010900c2839e4045e08450090828fc031a08bb0470806b410da024107d380a9c04930ec108d5409061fba07070769406b606420327017180b941fc60e7901178048410f6099d04888144408aa0fa704d580a9c061a11a080c6c0b9405c6034302b383f3c1d1602e9025e800740642032701d28235c05d60fe30263805d405ce0ebb08d4826ec02120185073c808bc02420a3f0422821ec06c6035b01e38033410160259090580a9c133a0fa7048882e0a030b0e8b02b3824c411d20d3d023c8019c019a10bf0629804ae1da6025906cb83ad202130fcf0745805d40f8a0fe3079c8066c1da60f65018d80c641d6a0e7500628019c1cf2022f042280484147e0fdd023e83e9c054e029b014b80a8c04c2014900a5809040492012b008580424027e0e1100098009c15a6016d83f9825a20243090f02888272a00cf047908cd800ce147e0fdc800ec12f4098e08d701d28159c068602e3017283f8c137602e9017580074119e08cd0474839e4045e04f1073883f6c0902046d034d83a2c2376042b04cf83b0c237a02e30172823a41cf202eb01748235c074a056701a183f8c137604c7011781a6c1d1608cd0467810ac081a01ad0208846ec1da608e7047080d6c097a04b7079c846a41d760f9107e1809ac04ee02a708f78269c0fee083f041c8210c09ea09270033824440dca0e1f076a803140496101f05f680294006609fb040a82ae4155e0a7d03d4829fc15060aa3054d828840f4a0a8d054a82ab4030a08270558804840319006782b3810ac09ea0271079c82174110a10350855829fc1506088d00b683ad418220dcf026c81b9c1d3a02430893804841dbe0ae9003382ada111b0c770878832420d37084500d583684054302a10147412061fb60e71073c83f8c0ace0343034d83a2c085604810254806b42371069b88f683b24005e042b0240413c605c602e5000e823a41cf204c7017480bac0ace034307e783a2c09e2069980d083b2209e302e301728007411d20e7901a18159c1f9e0e8b0422805d40f8a046f07f1808bc11ce08e1045d8233c06b604bd025b8131c11ae03a504dd80ba405ce02eb0278821b40d3606990383811f41f4e0c390150830bc1eb1070782548314c09d20eb508068200c1af5069987e783a2c0d760a3f035181aa41cf2084500ba811bc1fc6022f076983d941d6a0e3f034c811f41f4e0c390150847c41eb1069b817280b8c0686056707e783a2c05d204bd000e8238411ce08e900ba813c40d760a3f035181aa41cf2084503e2811bc1fc6022f045d8233c096e04c7046b80e94137602e701758069403360337076983d941d6a0e3f034c811f41f4e0449015380a5c05460b2705c383a740216094107ac839d40026111d04018009a0d330ed30237839e409520a270274841040882045b08b18119a09e302e30172839e40686056707e783a2c108a046f07f1808bc097a04b702638235c074a09bb017480bac075a06e5037f83b9c0e0e0e3f023983f0404e202a704a583e9c09af0ed30255c390c095904738237806940336033707698390c214204ac81d6c11bc05c602e507f1839e4045e08d701d280d0c1376012301968034c018a00cd0718839d4186e099d01d8826ac223d032d817180b941cf20845023783f8c045e02e9017580964197e02a7008683e9c2212111f04ce4048e05ca02e300d28066c1c62106f04ce4007606c604bd02638235c074a056701a180b8c05ca0fe304dd83ce4235202e9075d80b9c05d603c701e580334101600ef0278839c41fb60233012c80ae404d2026b0137809c4054e0c590535803f41b42004f002a83a2c0856093307428120408da032d07698283421520953034c8048c115606e5046981f24003a0fd9023981f44075a0e150049c299c1d39001d8499810ac02fa016d000e83f2c09ea0eb501478135c09b207f1004981bca08e7027104a583ad419720fad025583a74035a0fbc8091c0b9405c60e71017480bac098e0da1074583ce423520ebb02b38235c08e6088f0446822140dda1035055e82adc150211f1009182a141d6a012f00be83f2c1b9e09a7079983a7208e702e5017183a2c1266042b0738803bc101602e902b38235c133a0e770781838ec08e604f503f882df41f66071707688024a0d33093302158159c078e03cb0077845741d8e04f5034c81a6c0a960b8d074e4254e1cf206f9823f8464a09030e31019b812a4090209528278c0d0c074a0567046b80f1c101602e3017283f8c019a03cb01b180d6c098e09bb017480b9c05d6046f07e783a2c02ea120909058481c240204f104418220410fa120508ff413c61d160845011781b94115605670848826cc1d3a08d3027883014095208a507d3826ac054e03a904a081be224170e8b00ba81f1410da086f074281ffc2415) (ReplayFast.packedGroup 2 0x4f002a8004c0fce11d6818dc3b4c12820261073a8091c069e097f023340c66074a0343023780694066e030307188066c05ca02e3046b8048c10ba10d101d482414121e0f01058c83a7204d302e5017180d0c0ace0fcf0745805d40f8a046f07f180ba405ce02eb046b80e94126208e9069e811e4079600cd0405842fc095a0c53075a809a404b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51f018dc112408d10185835d83ad411ae095907f1806141196092b049780dcc1496031a8193c202c108a017503e28099404d60273015383194004e00a1005183074052a) (ReplayFast.packedGroup 0 0x30b02eb01e380f2c019a080b018c80c9c04c20185074e827b40922))))
def a0 : List (Nat × Nat) := [(14,0x1f00f107483841820b4054826411208003c8180092011), (25,0x2000e407083701b00d706a83301900c2050025c128084030015009a049), (51,0x10007e83901c20d806b83541980c8050025c128084030015009a049), (73,0x2f80fe07e021810808003e81d00b6055), (132,0x8003e01e20e407083601aa0c805a028013209704a024010c08404001e40d006002c815009203c0110044014008), (144,0xfc07c03901b00c305a02500e8054), (145,0x3841b00ba05c02a41440a004e026412c08a04481e40b2049), (149,0x3e01ac0ce064021810808003c81d00d00580280124070008), (182,0x2680b403b81d007803801b80d4062027), (194,0x8003f01f00f107403841b00d706a83381980c806082f01700b405802a41440a004c825812a090044821810808003e81e40e806803001640ac050027813409204201e00d405002200a004401800a), (198,0x7c0320100079034015409a04901c00d4022008), (214,0x7e03e01c80e106a83101740b4054826412e08a04482000f206c03401600a803c), (288,0xfd07c03c41c20d806403041700b0050021810808003c81a00c005502480d4022008), (292,0x5e01f00f10608280132097043021010007903a01a00b0035), (308,0x3f41f00f107083541820b4054828813209604482000f20680300150092011), (310,0xe106f835c1820bf057827012408a), (336,0xa483f010007d03a01b00b803c), (396,0x7c03841aa0c105f82f01520a204c825811408903c81800b2049), (397,0xf606f03741b00d706a825812a056), (403,0x17907e033016809004001f40e804f026812408404101e00e006a02200a0044014008), (406,0xfc07c03901c20d505a02a4144099045022410007903401600a80500268124078038), (470,0x4001f80f807203841aa0c105d02d01520a204e026412c08a04482000f206802a014009a049), (569,0x2000e106a83181740b80500270132096049022810c08403c81800b2049), (597,0x4001c20dc06c035c1740a004e0248114060), (619,0x10007083701b00ba050027012408a04302100c0056), (844,0x1980c803e81e40d00550268124022008), (845,0xfc06402000fa07403401600aa04d02480f0022008), (892,0x8003f41f00ec07203841a80cd05e02d00f8074), (899,0x8003c41d20e106e03601900b00550298140090047021810807903401800ae0500248044018008), (1094,0x15f82900c80450218108079034015c0aa0500248044014008), (1193,0x10007c03b01c80e106a03341780b404302100f8074)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfcf0745805d40f8a046f046b83f7c003a095907f1826ec235202e9075d80b9c05d600c5043d80c840246099d0196839e4045e0845009b8233c118e037300198078c03be01d90674813dc038a0eb5023e83e9c053a0297015180d3c02920ecb088e8042c0696037704ff839d41eb20c37074e8092600760f108019c0d0c0ace0fcf074580cb41cf2084507f1808bc11ae03a504dd800cc1f4e02a7012480d0c0ace0fcf0745800cc08fa01750196839e4108a07c507f1808bc11ae03a504dd83e9c05460149008583d64052e046f00cd804241da608fb07b2847ac1d6a0c3700098202c004d003387f180cb41cf2022f02378048c0686056707e783a2c11ae03a504dd8061400660c3700668202c1fa100338745811bc0686039108f583e8c11f6003280c2c11bc095a019b008483b4c1fba045f048b8115a026f02e3017280ba40642087b07f1811bc0246099d01968007423520ebb017380bac030a01e300ef80764026e032680c2c235c10f602e3017283f8c08de0321009182674071602e9019680d0c0ace0fcf074580e94137611a9075d80b9c05d6010900c240e2e10de086b049780d46116608d28196c21bc110e086b044980d0c0ace0fcf0745811bc11ae09310474811e411a604ad0629822cc1d6a0067076983e8c03860b3102504048e11fe119b04e5808d4024100c581d2847ec1f760e27017280b8c22b211b708e680d0c0ace0fcf0745805d40f8a08d707ef8007412b20fe304dd83ce423520ebb017380bac018a01e300ef80764026e0123073c808bc108a032d0449822440d761033053f82a0c064e08cf0463833a409ee0373075a807141f4e02bb014b80d3c1d96111d026d8134c06ee0e75074e830dc224e0bfc80e2c235c0ace0ce9075a813dc06860fcf0745839e4108a017503e2811bc074a04ad01a8830dc038a09ed024f827fc09aa0ed303568047406c7001504b680d3a038b08d7074e807141c8a035b8071839d206a3091f0819829fc150606bb04488224c06ee035101d983e82064f034302b383f3c1d160e79042283f8c045e017503e28235c074a09bb01e38202c064e047d07d380a5c0546002700a48042c1eb20013066383ad41d96042504a440c9e068603a502b38235c078e03cb007783f8c019a0fcf0745839e4108a022f00ba81f1408de09bb079c812b418a60eb500e282cc413da03b5073a83f4c1da60309012580c9c04bd01c58819829fc150606bb04488224c1cf20f39074e8071421de1127015d80a5c1df2034f08ca40d461cf20f3902a583a74177201c508778449c17a1032d88fd80b9405c6115908db847340686056707e783a2c1fbe02e7071380e941f76001d046b82564018a01e300ef8076402460e79042283f8c045e013700ba81f1408de09bb017580a3c08f60fa7015380a7c052e032d04678231c19d204f7075a80d3c1d9604d3050783a74231e0e7481a7c200c1b85032d823780d0c137603c701e58033404be0a6b07188217421220e9d01218480a051f02e5017183a2c05d211c304ce8359c22120269848b828fa0247034302b383f3c08de08d701d283f8c13760f390498823a41a7a0479078f833a4079600cd085f812b40a960eb50077822941d3a01c505dc8048c11260891035d840cc1d0a1099053f81fa411660a830134845e4224e0337015580c24056600a08134c11e411d2093102378159c06860aff029c82c04124a04fd048d8247409a2053707fa8183c0d2e0a07075b4048e11d203cb02a583a7417720eb500e2824c41fc610bf0066826ec17ba012308bc838c4066e085d018180c24120a090b04d98138c11a603af03f4839d401420247815982c32024708a502a5823a415fe0539046f823dc124a04fd08ff804360c1e05368062c167c074a11fb07dd8389c05ca02e308ac846dc239a034302b383f3c1d160175046b83f7c003a095907f180ba405ce02eb0134839e4045e012300c28233c118e08e1047380434048e00c5012c832fc1fa202710085820341eb20ce90069c47c41d6900c581d28235c06e60fbb071380b9405c6115908db847340686056707e783a2c02ea07c5023783f7c1fc602e9017380bac01a600c500668469c066e0e75061b83a7406120a0f01a88447407661185012b800441eb2027383f38418204af080307904091e05ca02e3082180eb2021b08450117811bc1c6200d307b5832fc08fa010d08844061605c602e507f1839e4045e017502378235c074a034304dd80ba405ce02eb01e38479c019a080b071883f442086032c8091c47ec05ca02e308ac846dc239a034302b383f3c1d160e79042283f7c1fc6022f02378235c074a0e2707dd8007412b209bb01748069403360337076980c0c1eca0eb500c28233c118e08e101b98048c0d760a4b013983e9c089202a7023582c9c08ce0495074e8091c04ae02608139c47ec05d20e27017180e941fbe115908db847341f76001d046b80614118e0373017280d0c0ace046f00cd83b4c1eca0eb504ac80694066e030304708048c0d760a4b04678166406120fe3073c808bc1f9e0e8b00ba81f1413760595079c846a41d7602e7017581694095a0a27024a816dc1d3a05a7012b809cc1016032704a0839d4141e0351088e83914230a0f228139c39e41cfa05930436815cc11ae03730745829240aee0ed302d0815ec1fc6022f02d7816d40af2017502cd8165c0b4605ab02d9826ec0aea057102d4816e40afa058b02c3816040b1e0c370051809841282024702c4839d40b620467050780d440716111d01d98112c0886058308c2815fc0b0a058d02c8816740b5a056e8051c211402ea07c50132809ac04e602a700508028c183a028f014a81fcc102a01af06328009c0fb21110812bc3a7411ae037300628033404ae0e75061b8283c06a2111d0076846141006001505884061623f602e5017184564236e034302b38473408de0e2700cd83b4c1eca0eb501d280694066e030907ef83f8c1cf2022f07dd83f3c1d16017503e28235c003a095904dd83ce4235202e9075d80b9c0309) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d046b8159c068602e3017283f8c137602e90175811bc1f9e0e8b03e2805d40066023300628078c064e09310474834f408f20695078f80f2c095a0aff029c8152c11be0693047b80cb6124a10108193c3a2c1cf20f61014ec2114038b01ab050b4031603420e8b0764809041cf1003381d2847ec1f760e27017280b8c22b211b708e680d0c0ace) (ReplayFast.packedGroup 1 0x34b8738808cc1fb6056701a1834f4048200cd0236809641da6027106d083a2c128a042b023f805f41ce60e77081a8223200670fdf08ac846dc239a11fb071380e941f76))))
def a1 : List (Nat × Nat) := [(25,0x7c03541820a904c82000f2028), (81,0x2f20fc06602d014009004001f40e8060027813409204001e00e006a01800a0044014008), (98,0xf807883841b00cc06403041700b0050021810808003c81a00c005502480d4022008), (105,0x52019c0c804302100d00580248044010007), (134,0x1fc0fb07903a81b40c105d0264082019), (145,0xf806c03541860b404a01e40a8035), (155,0x1f00f107083541820bc05a02a414409904b82241000790300150092011), (194,0x4001f00f107083701aa0c805a028013209704a024010c08404001e40d006002c815009203c0110044014008), (226,0x14d07e02000fa074036015409a03c), (291,0x13507f02000fe0790370178082037), (292,0x13605b025c0fe07902080dc04c007), (299,0x2b812006e02800f805e0260088038018008), (308,0x7a83301900c5061021009a049), (313,0x19006802c014009a04901a8050010005), (327,0x3f01f00dc06c03541980b4054828813208a04481d00a8049), (334,0xa683f010007d03a015409a03c), (403,0x3f019808604202000e8055028012407800c), (406,0x3f81f60f5077836817407a), (421,0x3f41f00f107403841a80c806082e01600a204c821810808003c81a00c004901a8044014008), (423,0x8802400a004f0178044018008), (424,0x3b01ca0bc05802a815208c), (429,0x16c08604201fc08203f), (433,0x33812006e02f014009e0460178044018008), (453,0x1e20e505e02c015208b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x479085f8476a018b009102b380d0c11ae03a504678231c018a0edd0262810c413ba0a1303208180c03560c368062c23a41cf208e507f1808bc01a207e3047382384118e07fd01d2811bc06860091074a8028c0ace08d700f480c841f9e0e8b00628211411520901048881aa40dfe03750288813141482009701a5806841fd20b1e804bc08bc08de047d07d382f24054e009681a5c3f8c08de04ad022a8390c06120ed300cd82c7a018b00a300488239411d20e7907f180c84119a03430062826f41605032180f4803440fc6034301d2811bc0bfe01a3019880c2420c900c581d28231c11ae00910403823941fc607e300f480344001a046f01a18028c11d20e79009b801ec00d20375025e81314045e07fd074a8159c1f9e00c508f283a2c108a0175015180c2423a2033100918418c04b20043042e817141e320f588151c39e41fc6022f01a182f240142047d08ec404de045e00d100558099c1732009788e8809620123056701a18235c074a046f017580b9c05ca0371017483b7403d20137081b8098c119e08e90472833a409ee0e7907f183ad405a202bd03f180344186e0e9d06be80ed409aa03bb073a83b2c00be0801003d8025c01220015014cc1b341ef10263881b8472c0ace03c701e58359405920e79074e83c7c0a960da4809bc0ba405ca0edd00f480d9406e202e701758028c0ace0343046b80e9408de026301e380f2c0bd608050320818f40c7200d704a283a2c026e08ad048081bfc0d9a0a3f00ba80a8c1cf2081b014c81874171502a384868241c0c7a064102b38235c1262064b023c83c7c19d209650256818fc0a9604e2814cc3f8c0fc606cd03e281aa412220901023780d0c1c620e790422808bc0a2202a30238811ec1f4e0f81014c80a5c15be0ecb003d80c66010a00268151c3f8c0d9a06a9023780d0c1c6204ad06298116c08aa0eb504798295c06120f81005083b2c051f00a901a7404de074a046f01a18159c11ae026301e3817ac1c62063901e580d94051e099d04778243c026e0307030e829541fad013781d2811bc06860567046b8098c078e05eb071880a3c133a02e7017282c0c01ae0639031e80f2c05d20edd00f480d7401460fe3009b81f8c02460319090080c2422f5028f817280dc411ae056701a180e9404c603c70320825141d16046f02f5838c40c72063d01e580ba41dba036508d483aec05ce02eb00518224410fe06bb01c583a141e3a0a3f0498806bc060e061d07ea8351c17160903030b80e1204c702e9017283b7403d211a901b883aec05ce035d01758028c0ace08d701d28233c0ffa08cd04708239c11d208e5073c83f8c045e0263045682404120e0911035481b940dfe06cd028880a3c231a11be8147c3f8c01a207e3073c808bc1dba01e9079c8159c0686046f07e783b9c018a0e8b075a838fc02ea0a3f011f8115406420309023982c7a04c702e5047283f8c01a208e9073c808bc11ce08e103fe80ba41dba01e9079c846a406e20ebb017380bac0146056701a18235c074a046f0581847041f9e00c50745805d4108a01af014783e9c047e02a7075a826d41c620ee680d7c2c0c1f9e0e8b03e2839e4108a0edd00ba8201c1fc600d103f1808bc03d20f39023781a8c0d760fd100d28066c1da60f65075a808fc13da0e9d00f180cdc06120bc90050806bc0152029b085483194004e02a3014a4078e1dba032100c24028e0ace0343046b80e9408de04c30343800cc0d220647030483f3c145e09c904df838c4119e07fd04638238411ce0a130318833a409ee04310337810dc0d1a011100d580bac1d7602e508d483ce41fc60e8b075a83b741cf200d100f4808bc01460907048681aa40d9a1091074e8138c057a0c0f011f839d4095a0245033f8390c05520dc107694028e11ae03430323826fc074a06090237838c4145e08c7008880b941fc60e79011783b7403d200d1075a83a2c1e7211a9075d80bac0c6208e7047081ff40cf20687058181f1403c60e9d015e808fc095a034b00668390c14860ed302ec8066c048600a3013140d2e08de034303438235c0c8e09bf051781ff405d60ebb08d480e940c120e3104638044405ca0f3907f183a2c1d6a0edd073c8034403d2022f058183a74057a023f0256819fc0f8a0807042281f8c11ce067904498221c0d761099013480cdc0bb20bc90050806bc056600a9085480aac22260c648151c1f641e6902698237812b40642046507ee809a40a5d023f83e28201c108a07e3023e83e9c17920299014d80a5c05460adf003d8029418ca002700a4830740f72081303ec81f5402160e1480f1c0d0c08de0d7d06eb842441cea06ad00efc017c03b30015012b406ae194e037501c8822a400d2091f00a9c0ddc06ad0111842c8215410b602e305ef8041e10ca0ca68066c3a2c10ba0d6708848140c147d003381a1824c41fca002f823c8338a003b08d701d284564236e056701a183f7c23f602e3017283f8c13760f3908d480ba41d7602e7017583eec1c4e11cd000e8256400660e7107ed808cc022201e300ef80764128a0e8b03e2805d4020e03270498823a41a7a0f1f067480f2c019a080b075a806ac1db201530769800bc1eb2011f808f8004c1af201328017c0e941fbe02e3017283f8c1ce20fbb071383a2c02ea08d708ac846dc0ace034304dd834f4019a0107017483f6c046602e70498823a4079601ab05a5800bc08da0e3104ac82f74133a09050485823fc121e050f011f811d409060f8105bf80a1e1f6604e2811fc46dc08da115902b380e94068608d7047480f2c12620fdf017180b941fc60e71011980b9c239a04ad051380d2c0a82048701438412a02a7010700ba81f14023a01330138804e402a6025f0013828ec047e0013041d838420357048500d5840841d0a095905ee80d2a006b0035001780cda0697095908108464c11a608ff0530826ca02230e71011983f6c0ace034304dd80d2c1cf2069b074582514085609330406805f4107e04f901008085c044602790152804b4147a01110066847bc078d) (ReplayFast.packedGroup 2 0x1a1076e81314086203f701abc113c095101a181a1811bc174e0fe303f1807a40341034b82b38235c078e063d032080f2c1fce10d101ab81b34120e090d021b83dec163a0eeb01a58301206af08d707f3818f40c820567058182174086e0f7b058e83bac120a090b04e380d2e083e0379031f8138a03430343023782e9c1fc6056708ee839e41262))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4ff01d78096404ca01a1036a81db40ede071903e28002c069d01a1806d8003c197d00c581d2811bc06860091074a8028c0ace08d7006280f1c0bd6063d052c80cc40696) (ReplayFast.packedGroup 0 0x12cc23d411ee08f3024380dd4086e04e9021c8315c08ae031d04e9807ac17de))))
def a2 : List (Nat × Nat) := [(14,0x3e01820a904c82000f2028), (23,0x3f41f20ec070835418207c), (25,0xfd07c83c41c20d506082c0132079), (26,0x6c02e014009904b015406a015), (72,0x1e20e106a830415209904482180f2029), (75,0x3f01f00e106e83541700b4050026411008003e81e40d806801e00e006a024), (81,0xf907883841aa0c105482640f2029), (98,0x3c41c20d506082a413208604202000f2029), (102,0xf906e03601aa0cc064030814408a04302100a8049), (131,0x6a82e014e0a004c822010e018), (136,0x3a01aa0b805802a41480a004c824810e018), (143,0x6402400b005002781240880300088030010007), (155,0x4a41f00d806a82e01680a004c822010007d03c81a006a029), (169,0x77839817e0b6053828810c026), (208,0x7c032010007903a01a00b00500248110052019), (213,0x1de0e806a82fc1700b005482901400990440218052018), (215,0x4001f80f807883841aa0c805c02d01440a004e026412008b044821810808003c81800a803c0148088014008), (236,0x2b812006e028013c07c02f0130044018008), (239,0x5702400dc05002780f806e02f0148044018008), (241,0x2000f807883841b80d506402d014009904b824011208604202000f206803001640a803c0110044014008), (287,0x7e03841ba0d506602d012008003e81d00d0050027813409204201e00e006a0290110044014008), (300,0x7c03c41c20df06e036c1b00d506883381980c8061030417e0bd05c02c01520a6052028813c09704a024811008604001e40a804401c00a4032016), (305,0x1e20e807083601aa0c105e02e01600a00430210102079), (308,0x8003e41d00e106e035c1aa0cc06403081700a004c825c112084030015009a049), (323,0x3f81e20ef075039819c0ae), (327,0x9a82400a004f0178044018008), (332,0xa904c8240112010), (337,0x3f01f00e106a830416809904b821810808003c81b00d006001e00e0048014), (396,0x22009002800c005e02b0138044018008), (400,0x1f00e106a83041680a904c82200fa079030812406a029), (427,0x10007083601aa0d0062828012a060)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x887035480e541f460ff5028b8458200d70e9d07f181f8c19d204f7075a82ee412f20ecb07fa803b4002a034f01ca8095c01520337003582e020123056701a18235c074a046f00518024410ae0855006080b1c11ce08e900f58434c08920777016780b44057a0c37084881de2058f00c1004880b8c10aa085702b380d0c11ae03a5023783ed4078e03cb06b2817ac05920ca7052c80c2c21a2043903d1407ae03d200c1004880b8c10aa085700518159c068608d701d2811bc11c208e704748434c089201eb02ff8068c03aa02cf01638329c23ea0f0b03d180c2c100e000d02e88390413c609ab03c1810ac096501eb8472823a411ce08e1046681ff410aa085702b380d0c08de01eb08fa826f405a202bd061b842440dc501eb81a18215c10aa0567023783b9c1f9e025300f48003403d60737078581e0c0f1a11df00ba80c5406160317018981e541356089703a48066c023a094b025681234047b024b04b9407ae10aa085701a1811bc05a202bd011e830dc21220fb1039c81e140f86010b00ba807ac034a116a80f5c1ce41f62084d019882e7c06120ac9089840306012202e3042d8213410aa0857042c8028c0ace0343046b80e9408de01eb01e380f2c0bd60641031e8035c01de0ba7065382964066209ef05cf83f3c21a2030b018b8219c06120253020f82f6408d2072b03b881cfc0496046b032582e6423aa00c10236c01bc0171046b821c81dda08d304c50233c10c407f1041f804880b8c0686046f01d28159c11ae01eb01e3817ac174e0253019880c24194e030b042f818f41f9e0b9f042a8216410ae085b04f78296401ae084d0051807a4083e0f7b036d81b4422ea06d70661800240f8e044b808582b12083f034301d28159c11ae01eb01e3818d403d200910171811bc0bd60ba701298329c06160857042a829640c7a10d107e780f2c01de00d7042682164014605c904d98107c0872073704dd8473a0873063d042a8215c0ace0931023c8376c15fe04ad027e8192411be08f704bb814da083f034301d28235c078e063500f480b8c08de05eb05d38094c0c7a084d042c8192c23a9025384268215410ae07e503f18401203d7009101718216c10aa0857042c8028c0ace0343046b80e9408de08c704748239404a6041f02ff81a0c06620b9f0088811240612073f00f581cac0eee11b1006181f8c20c9041f812982334012202e302b380d0c083e06030224810e4137a06d4821cc094c11c2034300488215c10aa08e702b3811bc1dce041f0301811240ede0fcf03b6823a40eee08e5039580e940bd60c3702f48231c119e02e3046b817140016043903e2805a400de007f0650813dc0e32060100ec41126098a04310509410e6083e000b04038159c074a034302f5830dc01b60fcf01298239411d208e704708231c0ffa009101718215410ae00a3046b811bc0fc60137003d80d5406ea04c503b682114012e04ad07218229413a611810212c00b422f5041f81298239411d208e704708231c012202e3042a8215c0146056701a18235c074a046f065380cc4173e0111018580c24098a01eb083b81cac0eee077903f18459a04a708e5047382384119a009101718216c10aa0857042c8028c0ace0343046b80e9408de025302ff8329c13de0b9f042f80c2c13b609ab02088107c23ea032103674107e0cba01e90472823a4001a017b01bc803440642078d03ca836640e910411842a8215c075b04250131c32e40965025380f48239411d208e70470823340ffa009101718215410ae00a302b380d0c074a046f07e78094c23ea09bd036781b5c0fc600d104228025c095a0e43036d8066c22f6030908a180cc204a708e101a18024410ae085504738159c08de0ee707e7807a411ca08e90466822ec0ffa02e3042d8213410b200a3046b80e94001a0253026280d7c07660ca70198827bc173e03ad042f80c2c06120c37083b826ac01ae04a90274810e40706037903f18098c239e0b5503a44098e0fc601e908bd8098c0336071c81d9c07a4109a0855042b806940b8a03bb03f180ecc0f06017508b640eee001a080704268215410ae0c29035781cb41c3e0175055a81f9420c2004307d740ece034a00db00068201c03d207e3051a845ec04ca004300168421a075b000d047080d0c10ae085504738159c08de0ee707e7807a411ca08e9045d8216c109a0859065380cc413de0b9f042f80c2c061209ab0842812a409d2043901be80de40fc6026303c183c2c0f2a07c501c2c042c21b9037980f481c940e5e073100648366204c7000d0403807a40fc600d1009b845ec00f6019b002f81d0a04a7000d047080d0c01220857042a8239c0ace046f077383f3c03d208e504748231c0ffa08cf01718216c10b200a3046b80e9417be0111065080d5410ca060302f5817c40b8a033b0509813dc186e11e10184810e40c0205e908f181cb40e5e07110062c1f1403b1009180518159c068608d701d2811bc01220e9500628098c10a2084f0429822c4060a11f701988321c007e05ff02fd817ac078e0c3704668238411ce1091044e842f416d20b95064e83b9c1356089708f4812a4095a08f5047b823cc090e0375021b813a408720c57022b80c7413a601eb025b82fbc09fe03af01298464406e702bd03bc4094e01b6000f0096809c40272025d012981b8c0e46078503c780d2e0f8a034e8131c0314074a046f01a1802441d2a0567046b80d2c078e0d650131817ac05920e7901b3829641d3a0931023c83a141f15034b81a18159c074a00c508e583f3c1d1608d7081b811bc01220e9504678231c119a08e70474823941cf20fe3016880af40fc600d1061b83a741afa0d7701da82cfc21220e75075a83b2c1f42086d07f3805a410020015002f80dd413b607c50262807ac1dba11a3003d80966010200268062c0e9408de0343004883a5401460567046b8031410a2084f0429822c4060a11f701988321c007e05ff02fd817ac01b603c7061b8233411c208e7044e82da4172a0c9d0773826ac112e11e90254809640959) (ReplayFast.packedGroup 2 0x6bb043881aa401220e5101b88159c08de03a502938140c0a52006b08c48151c1fd5006b81a18159c1f9e02e5074580b9c0d4207c5035d81a8c110e08930354802441ca20371023780e940a4e0503027d829dc0a5202eb0472823a411c208bb03fe8233c11ae0e9d00358028c066e045104ab812b418a604ef0060c42640a2e10408051c1aec0d46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7c5035d81aa411ca0fe30474839e41e7207fd04678159c11ae064100658191419d204f705e583ad40c7e0979074e808fc1d9604ad007380d3c0c7600a3815880aa200d7) (ReplayFast.packedGroup 0 0x1eb82568146c213100e7874581a8402ea))))
def a3 : List (Nat × Nat) := [(53,0x3c41c20d506082fc17a0a904c822c1120860300140052018), (72,0x7883841aa0c105482640f2029), (81,0x8883f810007f03b01b80bc03e), (96,0x7f03f01f20f707903b81d80e406f836819c0c205d02a814409e049021810807f), (98,0x2b812006e028013c09a03e0178098022008), (115,0x7c83dc1e40f107403901c20d806a83301820bd054828012008b043021010007403401800920410148088014008), (245,0x2000fe07c83dc1c20dc06d036019c0b705002780fe060), (286,0x14906b01e40bc05802b811806e016), (297,0x5a021c052025), (300,0x9482400a00300088038018008), (305,0x4001c20dc06c034019e0ba050027012408a), (421,0x8802400a004f02680bc022008), (441,0x1fc0c804081f40f2048), (444,0xf806b03381900b605a02000f205002480d0052008), (450,0x6402100d0057028013409202400a0030010005), (470,0x4001e20e106e036019e0ba050027012408a), (473,0x1f80f806603201680a904c821c10007902480a4032011), (477,0xcc06402d013209004381a00b004901a00a4032011), (520,0x2000f107083701b00cf05d0280138087), (530,0x7c02d010007d03c81a00b003801a8090032005), (540,0xfe07e83c41c20d806a830417e0bc054828013c09c04381f0082029), (548,0x4001e20e106482f4152070), (549,0x179042013409202400a0030010005), (563,0x7883a01c20d80648318110048), (564,0x7883841b00c906302a4110048), (566,0x26c0b605481d80d203e01c00dc052016)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x475842b8231c0ace0343046b80e94098a0449030180442072f08c70467802440ace0343046b80e94089a046b026180b240c7a05ff034180e5c186d046b84668231c1d420b6903ba4113605ca02e9076e4039e0122056701a18235c074a046f007380f1c079605eb031e818d401de0e3107e780a2410b2085504268216c05c60b9f067c827bc174e0a59065380c2404a610d1042f80c5c088e07350362834740e8e078103c981e8401960e1f012782ad4184a07c7008582b0c0172006f086e805d41f5606de8223c215410b203a502f5838c405c6085b04f782e7c0c8208d70261814a40a4e0111049b819140a4203ab84658339a051303a5023780d0c0ace08d701e3817ac1c62063d01e58024405120ca70198822740bb6030507508130c07530529029380e5408a2035d880b80c720513034301d28159c11ae03c7031a818e40c7a064102f580f2c0122046f017580d7405ce02e501b880d941ca20fc908cc839e41fc60bc702948149c1036093703228140c0512047f045581bfc090208d1084f80d0c0ace0fcf074581b340f8a0175037f8241c1156093701e383f8c019607e30237838c4079600ef086883a74088e03ab01d4811d40de50447874e80d0c0ace0fcf0745805d40a060a3f0237838c408d60ee702268111c066e04ad044e809a4090708f3084c412061f9e0e8b0237833a409ee08d302a4826cc11320e9d04418220410fa04ad08ff809a42131047f82b380d0c074a08d701e380f2c06ba02e501b880d9401220e510237814a40a4e0937028180a240c8a063907e483f8c019607e308cc839e410360bc7031e83f3c1d1602e70175817ac1c6200ef032083de4133a017503e2823bc120a08f101558434413660e9d021b822fc08d603ab01d483b2c08eb0e7502908017c1eca0eb500fec07f403b1046b81a18159c1f9e0e8b03e2824dc08de0e310773811ac135604510239c2274066d046b875a83f8c0686046f0256811641c8608a50184814841e7a00a101478446a086f11c9027b40aae06060a548144c190411ae06a9043682244110e086f035d83a1417960bc3028c8246c1fea061108064039e01220343046b80e9408de08cf04638233411c208e904728039c10b20857042a8213410b602e3012980a240cba05ff067c80444194e0309003f8130c10be030b039a81b140f3e1165068e8276c13560e1f036f82ad4184a017b08b783fec22fa042b06ea40a2611ca00e701298216c109a0855042b8216411d208e704708231c0ffa009102b380d0c11ae03a5023783f3c1dce01bd039a81b140f3e0781068e81e2c108a0e1f00b282ad4184a07c700858076c0bd600cf001683054186e0f83056482b040bd2109100a480534014207a1023e80a24095204ad021b817f40dbe02ab04038107e02ae002680edc1b1410aa0857042c8216c1a3a0e1f061282134156a02e3067c8044413de03090262801fc21ba079280dec0b8c10b60855042b821640122056701a18235c074a046f0261814a40a4e03750088824840c0e0937028180d3410ca0603019d82f2c08a201da8073c231c119e009102b380d0c11ae03a502378039c0c7a05ff0341830dc037a0331018283a840986039780d5813da037b056701d280d0c0c7a0c37031681a0c11d207fd04678024411ae046f017280dc41ca20e7904a2813dc19d20529029383a2c0d020549075a81a1403520845074e82814037a02bb815d80aa201cf08e7047082334118e009102b380d0c11ae03a5023783f3c01ce0e95016481c2c1d4206c703b480dde0d8a0781068f80c1423ee0b6905ca83b9c1c3e0331064e81e2c20360bf90559817ac02ca0c37044e847a4135603750254801fc086e0131036f804e405a308070167c1f141f1902c984638233c0122056701a18235c074a046f0261814a40a4e03750490822a400d202c901678180c0bd604f704e480ddc1f9902cf823780d0c1d2a08e704708329c1a3203970182811441cea04ad04e28390c1b7502c981d28231c11ae04c301ba8159c08de00910293814a411c208cf01a18221c109e00ed0301817ac235a04f704e480ddc058f039307fa403b60686046f065383464072e0fa302288405a01cf02e7014c8039c01220e5101b88159c08de03a502938140c09f608e90172839e406860fcf07458211414ee02e9017380bac0ffa08cf046b81f1402ea032701638180c0bd60ce9027b803b41d6a06e503768033412f20fa708e283b2a058f034302b383f3c05ca0e8b00ba81f1401ce0091072880dc408de03a50293813ec0a5202e701ae80bac11ce08e104678235c1c620ee7075a803b40c820a13027b8246c0c7e02c70639827fc1cea0ecb00efc037c03bd02c7832280e9408de0343071882384058e04ad04d581144066e030d018781482058f0e9d032283ad411ce08e1045d8235c1c86063b076981484023a0e59088d807ae11460bea8076c0b9411c2034300738239c0ace046f077383ad41f9e0e8b00ba81f1401220e5101b880e940a4e04fb029480b9c05d608cf046b8272421220e9d00f5801bc03ce04f7048d82ee403c20ecb000a803b404ad01eb81728159c068608e702378272421220e9d047083b9c1d6a08e9073c83f3c1d160845017380bac119e08d7016382674120e090d00f540b1e0ace08e7084883a7411c20ee7075a8233c120a090b00f5c07841d96118500768138c235e04f680f0c239c21220e9d04708303c16fa0e7502388094403b704ad07218148201cf0091072880dc40ace046f01d28149c0a0604fb047480b941cf2034307e783a2c108a0a77029483ce405ce02eb047081ff4119e08d703548224c0d7610330350829fc0f8a017505418039c03b601e100f3833a409ee0bcb075a825e41d3a0ecb08e2843ba01cf034302b383f3c05ca0e8b017381a8402ea06bb04438224c0d520091072880dc408de03a502938140c09f60a770294823941fc608e9073c83ce423520ebb0175823840ffa08cf046b8039c1392006b03018033c19d204f705e583ad412f20e9d011f807ac1fe9) (ReplayFast.packedGroup 2 0x56707e780b941d1602e701cb80a240d420175003540e5e0122056701a18235c074a046f01cb80f1c0bd6063d0718811d410aa02e3052c8329c21a208670223811fe08d20774823ac159c068603a502378113406620305075083b740986052702188114414610397804880d0c11ae03a504638238411ce0397042b811d40eea04c300de817fc0221))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x397014480b2405ca04c302b3802440a4e0529049b8239c11c208cf00738235c186e006b084883b9c1d3a106b027b8246c177201e180f08138c121a090b04ce401ae0686) (ReplayFast.packedGroup 0 0x47587658017c19c90299817380a6200d703a5023780d0c1c62))))
def a4 : List (Nat × Nat) := [(53,0x7c83c41c20d506082a41320860300100052018), (115,0xf107083541820a904c8200092029), (118,0x2000f907b83d41c20d506082e014e09904582200c0018), (222,0xf907883841aa0c105d02a414809c04c821c0c0029), (237,0x3e01e20d806a82e01600a9052028013208703c0140092044014809003000c), (239,0x5702400dc050027810406e02f0148044018008), (240,0x2000fe07c83dc1e40ef07303841b00d5067030417e0bd05802a4140099049022811208604201b80c0040), (245,0x1be0d1047821809e011), (254,0x2b812007f028013c07c02f0130044018008), (324,0x1e20e106a83041780a904c8218092029), (332,0x548264112010), (341,0x3841aa0c304e82640a8018), (349,0xbe83f810007f03b01b80bc03e), (355,0x3f81ee0bf05d02b814e09e), (356,0x7c83c41c20d506082f415209904402180c0029), (359,0x110048014009e04d0180044010007), (360,0x110048014009e04d0148044010007), (430,0x10007b83841b80d805b028013c09704902180c0016), (443,0x8003e01e20e106c03541980c206082e81700b005482901440a004e026412408c045022010c08503c0180092029), (459,0x7883841aa0c10548264090029), (468,0x10007c83a01c20d806a82fc1700a004f025c12a09204301e00c0016), (469,0x8003dc1e20e807382c014a070), (527,0x220090037814009e04b0180044018008), (539,0x8003c41d80e805f82f01600a40510230114070), (547,0x2000fe07c83c41b00d506082a414009904381e0082029), (550,0xa904c822410c048), (565,0x7c035417a09904402180f0048), (569,0x6c02fc1700a004f8264128018), (570,0x4b815c08604201b809e03e01b80c0052011), (575,0xf807883841b00c605482200f0048), (577,0x3f81be0d6069833813c07f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b01a180e9408de00f10304817ac001e0c3702f4803dc05ca0371014c802541fc60e4f073c814a4100e02bf03f18033c03ce0607074e835f41bae0f7d073a83b2c1da6005f001c82e5c00f500f782b180e94068600f102f5830dc0be208e7047082334118e006b046b811bc1d2a00f70427847dc1886003f044e826ac12ae04ad0629817dc1c86043d018e81714181e030102dd80be201ef03a5023780d0c1d2a05630078817ac186e000f02f88239411d208e7047081ff400d608d707f18393c1cf207e300678079c101200f7015f83a741afa03b906eb8424422320e75076583f9c00be05c500be801ec010200ab08cb80596008600a0807bc23a41cf2006b0727820fc101201e70078823941fc600cf03f180e9408de0343074a8158c0bd60c3702f48003c0be208e703fe8235c01ee0873035383f9c0b8a017d05128419c21fe0219010e8088c056e0d5b00218014c009a01d307cb802841d1610f5011b8441a01ef08e9073c801ac1c9e083f04048079c01e208e507f18033c0fc603a5023780d0c1d2a056302f5830dc001e05f102fd8239c11c207fd046b842441d3a00f702e28289420ce106d010d8087400860db1003d80284097207dd0302843d4046e022d0880403de0ac603a501a1817ac186e046f074a8239c21220e9d00358393c101208e9073c817a411c208cd046b82c14060202ff021d822840b7604270514826ac05f20eb5015b812b4181e01f30721817f41cea0b6f0769403c611d208e702b1801ac068608d701d2811bc1c6200f1007a80b9406e20e4f073c80b54057e1037061b83a740a5205270848824dc0a26054902a38140c0d520871035d843da01eb046f01a1838c411d208e702b18329c066203050727839e405aa02bf081b830dc1d3a0d7d084883e8c1fda045104f6403c6074a046f01a1838c411ca08e90473822ec0ffa056300358235c012a0ca7019880c1406120f3907f18393c1cf207e300f382024107e00f501e28032c0bb600f700068172402fa0a25010d8087400f600a103ee843d421fe0645007880154009e10a900b281aa410da0887035d826e41e8e0e9c80b2c01ac1c9e0809047283f8c0fc601e700658003411d20e79041f828940436007b03ee80adc02fa05c902ed818d411ce08e103fe80d0c08de016502568314c13c6015a80b2c0a94044a021f010c839e41e720477023e826ac1d1609e9018681f141be2010b073a82b54004e07c108864056e1d3a0e4f080483ad40c76095e807bc393c101201e70474839e411ce08e104668235c1fce0b05018080bfc087602fb02de8226c14520eb5083b826ac044e0e9d0256807cc1c86063b07708056a01eb006b023780d0c074a0095019880c141c9e080900f3823a41cf20ca7007a838c411ce08e10466822ec0ac608d7061b8227401ee035f025c80594212209ab044b83a7412ae04ad0629805fc1c86048d075a828a41da6011d00f98089c02b601cf02738075403b70b05084180c0203ab0beb08ce4073e121a090b042e4059601ea009502b180e9406860c37007b812e40992035f06538227411d2046f019880c141cf2006b0727820fc101201e7047283f8c0fc60f39018482384117607fd046b8224c10da06a7035d840cc1fce11a3053f805f4144a0a83010d80874044602a5015b8074c1d3a016500e7843d4046e05c702ea80e541cea0ff50061844fc00f602ad00328449a03a708e9073c823941fc607fd01a180e9408de0d7d08858401a039f03a5046b8239408de0343019880c141fc608e9087f8329c0ac60c37044e839e41c9e083f03fe8059404720507087a808dc045a110480b2c11bc06620305074e83f8c06120cdf07d3839d4095a0c5306ef8426201ef046f01a180e94066203050653838c411ce08e104638158c11ae037502948149c01da1078804ac01ac05ca02e9004a8079c1c9d00f58472823a40ffa0563003580d0c074a046f0332807a4012a033102ec80c141fc60e4f073c81f8c01a20b990404820fc045e00e785e4808740cf60a2900bf8255a012b08e504748235c074a02eb017383aec05ca02990048c3f8c221e10fe8035c0d0c11ae03a502378159c012203970073801ac10b20857042a8216c05c60095032e818f40bfe01d300ea8073c078e09ef052c8329c118e08cd04708217c0616011104ed826ac00fe04c3036f810441a3a07930403800340f161051008e825d2012b006b01718216c109a0855042b82164072e00e700488159c068608d701d2811bc1f9e00950362834740f020e1f055a830940fca07c7008580594078e03cb02f58201401ee00f505cf833e414b20ca703a380c2421a2030b056381e84192a043903cf405960686056707e780244012a078101cb81b1400d6084d042a8215c10b2085b068e8387c156a010b03e381f94184a00e7046b80e9408de07fd04638238411ce08e9047283b9c0f3e073503c58211402ca01db0067800b41f060ac905c3806f6051a00a0804ac01ac10b6085900488159c068608d701d2811bc098605290293824dc0a06009501e38190417960446804ac01ac118e08e10473806f200d703970073802440ace0343046b80e9408de028904678231c11d2006b031e817fc0d060c37004a8394401e70d4f07504025609860529027b806ac0a9202e5074e80b041cf1006b81cb80a2411ce08e104668231c0122056701a18235c074a046f07e7801ac1ca2070b075081b1c0ed206f101bb401ae0686056707e780e5c051208e9047081ff4119e00e700488235c074a046f0261814a40a4e0a770164824dc0a0602eb017380b9405d20e8b073c821140532017503e280254186e006b02f48180c0bf606070674813dc1d6a060102a483a74050a00f300f081b940dda00cd04bc83a7c08fa034f0148c0a5c052101e181d280d0c186e0549048d80b9411ae046f00f0403ce0a920e9d03548221c0d760979074f83fd4069e051b015882fc41da5009584038130c0ace08d70320803dc01e602c30674813dc18ca0e9d075a818fc012a0c7304ff811d41ce9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46f022683a5411ae0edd02648394c06ea05290293822a4126e092101c98140c10ba107b089583e8201db03a5023780d0c012a044d074a8239411d208cd04638158c00d608d70198803d4060a030907f183b741c9e0e79026483d2c1ca603750745822a410ba112d0078814a401da05268078c202401a201e505cc808741ae900958472823a40ac6) (ReplayFast.packedGroup 1 0x7bc12b418a608f50479801fc097205f7072181dbc08ae0a29018e807cc054a0c0f0272840fa01eb056301d280d0c186e))))
def a5 : List (Nat × Nat) := [(53,0x3c41c20d506082a4132029), (72,0x3f01f20f007083541900c105c02d01600a904c824011208604202000d00600248088022008), (74,0x3e41c20d506082f41520990430180092029), (115,0x26a10007e03e41e00e106082d015209904001f40f207403881b00d006002480f007003501800a4048014), (118,0x3e41c20d506082f41520990430180052018), (120,0x3c016808003e81e40e204d01a80a4028011), (121,0x1f00d806a82e014009904402180f0018), (122,0x7e03e41d80e106a83041740aa054829013208604201e0090040), (123,0x10007f03f01f20f007603a41c80e106e036c1b00d506883201840c105d02c01540a9051028013c09c04c825c128092045021810007f03e81c40d806002a012008003501800a4032016), (173,0x17e08003f81e00e106c03381900c1054828012008604202000ec060028010407c029), (178,0x2680b404c81d007803801a8090042019), (222,0x2680b404081f40ba03c01c00d4048014), (231,0xeb049022810c084), (234,0x3b81a20b0055029813c086042013c02200f), (237,0xb00500230110086042013c02000f), (328,0x8883f00fa07a03a01b00b803c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x851053c81d9c0e1206c503cf8347c0f020775039a832d4107e0e1f01e8834dc0fc6081f006781ea417f20c1f03e481b7c02ee0e5f06ba8010c00a6004d010e80894054a0ad508548029c1be20813068240106052e055d02b581554074a046f01a1800a4089a0e9500768024400d608d7076e8393c01fa05eb01e4817a4008208af018383bf40bca09f70158401061d420e4f007e8036c1cf2083f00f2820241d3a046f01a183a541fc6009503f18207c045e0435004b840ec095e0b99052e8432c114a0041019d809e40572104507f083cdc1d9603af018e40a5e0052044d00768024400d60343046b80e9408de03c701e5817ac100a00ef065380cc4174e030507f183a841dba0e4f03f180b6c03ca00fd0325811e41b5e0dad02568314c08660e8b075a82c141aea11db015b8190c22461117029f403f608de0343019880c141d4201e5073c820fc052d002980768024400d60343046b80e94005202e5017480d941ca202990727807a4100e017d07ce803f40aaa055d074e839e40582032f006d806941cda10b68160c07a41c9e0a29013c80874107e046f016080c1c14b60337071e841141da609c1075b803241ce902c187f180344045e0b99013080c2402eb1045019b403f601da03a5046b8024400520e5101a1801ac05ca0e4f07ce80a6402fa080700f480d9405d202e70175811bc078e05eb031c838c4028a0e79041f828a4044a02a5007e80c1c0c3a0fa904fb83c5201fb00ed001480b9c05d20365003580b941c9e029900be8051401220e5101a180e9411ae03c7006b818e40bd60f9d0403807a41fc607e3007e40516074a046f01a18235c078e05eb071880f2c00d6064b023c836bc18a6043d082a8404c126a0e84807ec235c074a0343017283f8c13760e4f014c805f41ca202e90237839e4222a083f0514808bc12020911010e809e4054a00a105c783e9c0a2203090769812b408ae045f019b400a601da0091003580d0c11ae03a5023783a5401fa085104278214c1162030508fb80cc4190e05eb02f8834f4078e03c902b580ac405460733036181e640f360e5d03bf81f8c01a2022f00f480694108a0e1f08bd826d41ed60ab300218099404e2017503cc8069403d2000f00d0804bc172a014503dd821d4005206dc8151c0c14066205f10643822c41d2a01e7014480a8c172a07c9043a842ec0dc206cf036b805cc012902b182f282e2c071205e3046e80e341b6502a384048079c060a0c8703c0803dc0446021900b9817c41162028904db82e54183e07c9085c81b7a01fb00ed0048801ac068608d701d283a841c9e01e9040483e7401fa055d073c820fc052e00db00d280a8c115e030707368179402e6017d04fb84092054705f1073c83a8403d2006b072780e9408de0343074a8235c1fc610b7004a82c1402e6017f081140a5e1cf20ea101a1811bc194e033105d380c241fc607e3040f80344054500fd80358393c074a046f01a183a5411ae00fd00b9805f402fe10230851403f60686046f01d2803b411ae03c702f582e9c1fc607e3052c8329c0c6a00910750801ac1c9e0f9d0404807a41d2a0095073c811e41b5e0c53007e83f9c0b9211db021e8190c19a100fd81a1811bc1cf20479062983ad4095a03c701e5803bc1c9e0f9d08688404c1d3a0e8b089180adc197500ed8048801ac068608d701d2811bc118e08cd04748239401da044d023580a5c060a0c4305b4803f40662076d039581ddc0ee6056b00f2802540bee0177061d81b52052f00ed00488113408d603a5023780d0c1d2a08e504748239c11c208bb03fe801ac11ae0edd072783f8c1cf20809081b807940fc600d1041f80254045e0097021a812a4143204af01e183a7420760b9908e88302c1e8601f30436832e41d6900ed8472823a40ffa0091003580d0c11ae03a5007680bac05ca02e9072880a641c9e0fe3073c807a4100e017d081b81f8c01a2083f011783ffc145209c1088a842dc0336021b010e827e41da6007b05cc802cc06120eb7073a403b611ca08e904668231c0122006b01a18235c074a046f074a803b410a20305062182da4172a03310007803f40ad60289039981e640f36077f0067807a4034a022f065f805d602ea10288144c003c03ce0809011c80694050a017300be805fc1be60c3b085340a16025a0223007b842320473080900f38003c109e06c5039a8347c0f0207e300678387c02e600f705598086c0446007b00e9c1ef4026100fd823780d0c074a03050198817ac0bf60e9504668213c10a60851064e8231c16d210bd08fb8239411d208e70470801ac11ae0c37044e847a41356089701ba812b411e6007f022b8132c0c0a09030288403b611ca08e901a1811bc1d420e4f07f1839e403d21037004a805cc02fa0e8b060982c12012b08090068828a41ffe021d08e882e6201230343046b80e9408de0563004a80f1c079605eb0323838c40122044d065380cc4113a05db018283b74099203a88048c0d0c074a0563046b80254078e06470035811bc0c6a00ed017580b9c1d7602e501b880a641c9e0af706648079c20e200908076c0d0c074a0563046b80254078e06350237817ac1c6203cb00778191c100a006b05d382964194e0331044e8176c060a0309084083ce41fc60e4f074e81f8c137600cb00f3841c403a6021d011080adc01da00a1007e81aa41126086d0448821bc0d4e06bb07f38190c14ee00550027805f40b92052d01af842a420ea064501ca8440c1e6a0a4507fa80786227e0f4480e9c393c0ac60343007b83a2c1f72042d0217828a420e900f78420836f201db0fe300658235c0ac609bb03f18176c113a00ef032380874043e00a10321829dc0a5a04b901ca839d4063a108b02328017c095a0db50765402560ac6006b01a18235c074a046f0467822ec118e08cd04708239c11d208e5004a811341d2a00ed0304817ec0bd60c37007a82144109e08530182847dc217a0c4305b484244193a003f044e81db40e56077703b981de423d209ab044b82114101202bf01ba803dc12ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6af039581ce40e5a0e1f01e8834dc15660bf9060f81f240d9e0177072f835d40096021906288009c048a0011052f40b06107e046f01a180e94060a0331006d817ec190e11f704298213c10a20e9500358235c0fc6081f004a8025c0bee04af015c80f4408b2045502fc835120573076d00b3805dc0ede0985036a403f61012030506438214c109e) (ReplayFast.packedGroup 1 0x11804883a54052e056b02ae803b4140208510458847dc11ae05eb01e480ac401fa00db04048321c109e0555041f80b041852))))
def a6 : List (Nat × Nat) := [(8,0x7803841b00d506082e01520a004c825011008604281f40e20680300120052019), (20,0xe106a83041520990430180092029), (32,0xe106a830415209904302100c0029), (72,0xf907083541820a904c82180c0029), (74,0xf807803601aa0b805a028013208804001f40f2071034014006a029), (118,0xe106a830417a0a904c82180c0029), (123,0xb803c01000710340134092030), (126,0x1f80f807803541680a904e026412408804282000f00710340120052019), (162,0x2000fd07083541900c105e02a414809904801800a0029), (186,0x3601700a004c825010c08403f81e40ee018), (233,0x14806401a00a0049022009c010007), (240,0x7f03c01600af055029811c08003f81e80ec071036014007c030), (284,0x3e01e00cc06402d012408604282000f00710248110052019), (322,0xfc078033019008003881a00b00500248110060008), (324,0x1f80f807803301900b4058028012408804302141000710248110052019), (331,0x10007083541820a904c82180c0029), (337,0x1f80f807803601aa0b805a02c01520a004c822010c08504001c4092029), (344,0x1aa0bf05e02e016a0a9052028813209704a0248052019), (348,0xd006603201840b0051028012408a04401c40a2048)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bf010e8033c11ce08e1046681ff40ac603a5061b817c40bf60253042d8213410aa08570035811bc01ce0301042f80bb40676089704d582974095a060504798116c0bda03da8073c1f74054a021d0067821540ac60343042b811bc21220253042d82164214e06d303718450c1f0a0c9b0050811f4135607a9011b80a4c07620d6f0032842d20053034302f5828bc11ce08e104668233c0ac603a5061b8003c0be2080900f38000c10b60855042b8216400d6046f02e2805f4144a0219010d8088c00f603550014811dc133605f504528390c112e08f50207817b4135a012d08238012c20a1002980be81714068605eb0517823840ac603a5061b8003c0be2080900f38000c05c60855042b801ac21120f850025826ac025e05ef080e40046107e080900f38000c04a60563003580d0c074a046f067c80c240052081f000880344045e00e705cc400a60006034301d280b8c194e030b042f8219408de0cf901848296410b60859042b8215413de0b9f041f8202403ce02530426801ac11ae0c2903578387c156a0c25001481b3c18260fab018081cb4145200ed83e48413a005306af06148387c156a073102b180d0c11ae03a50237805f4144a07c3010c80adc157e010b008a81cb41f72042d04cd81084004e072f000a8070c0e2200290467822ec119a0b2b086f81ce2005308d7051784344212a07388008c000c068603a501718329c0616046f067c80c2414b2085b042c8215c10aa09ef05cf820fc101201e701298158c109a006b046b8207c00220a2f086880f2c0c7206350065800a4001a017d02e4828940436021d011180adc00f600a100538190c14ee10f501b3812e4097e06450290824241276014707dc811dc13360421022d818ec0c6600ec80a3c0d0c13660f85026783efc13550029800180d0c074a02e306538217c0ac60029007ac3eac2145002981a180044145e056301d28235c079600ef0065818d40c720003042b8215405c60a59023784344103e0ca7018b8217c19f20309042d8216413de0b9f041f8202403ce0253042681ecc00d60a29010e8087c044a02a5015b80284014e0643053b843d40fc204b9025f819140a42093b00148304c17760301021381f24117a0ad503e08204c01ea0a3f022d811f40526014904198208402160f9304a78382201eb074103be81e140ef600b9002f807041672071a8014c429c0da206db03698326c017210a503d440046103e000301a180e9405c60ca701858217c10ca046f067c80c2414b2085b042c8215c10aa09ef05cf8202403ce025302b18213400d608d704638233411c20d29044b826ac20ee04c9025f82534095a0c5300bf823cc091a0a29010d80874044602b70014830dc0c7200cb00508029c0c86045b031980f6c085a00110006801ec01db09ad03a181e1c200207968008c0044012306d1002bc038c0dc5002984048079c00d60563023780d0c0006085501d280b8c194e030b042b8296411c2089704a6805fc145202b701528088c043a09ab02568123411ea08f306298219411ae08c706948132420ee08cd045d8233c10be0cf901848216c10b209ef05cf820fc04a60ff501db80044001a002907c28015c081e03d90229826b40a5a074303c381e5c04a2095e802bc207c0cda040b022d8141c140a0cdf00a380146135a07428014c0034103e01e701298213410aa0857042c832a4215e113f01548175421ea0cdf07c981d041e5607428008c0c040db206d1036d81b8c049e095e8001c01ac068608d701d2811bc0006063d02ff834f40022044d019882e9c060a030907f18393c1cf207e3083e800a41d4201e5004a80344039a10648014c11bc000605ff01a180e940022044d019880c1411ae063d069e81a1c145e08cf045d8231c11c200f48008c0d0c11ae03a50001818f41a7a05ff003581974002202e501b280a641c9e0e7907438201c03ce107d041f828a404f202a5001483a840346004107f180c1c188e08e5052d83f141d390041806883ffa0053029901b881974068608d701d2818f41a7a006b023781a1c0ac60a2f029382bdc0ffa0a0500e5843ea002303a5023780d0c000605ff07188235c0c7a0d3d00358329c06620ba7052c80c1406120fe3073c8004406420ea08008c393c02f208d7031e834f41cf201e7040482f9c054a083f083e83f8c103e07e3032e81a1c0ac60a2f061b8233c119a062d044e80044001a05d1001483a2c08ee0051043883a4c081e0421022983ad40082052c8028c235c0c7a0d3d032e83f8c0fc60e4f00f38202420fa0a2f02b1830dc001a05d1001483a2c113a062d047082334119e0179073c82f9c054a021d041f8207c0cea1073044b81ed41d5a0eb50020843d41d120cdf00e5839d421f20eb304f9401061c9e080902ef81a1413720c4f074e400a61c9e0179073c82f9c0432083f040f806a40f8a0c65056a8074403920057002881f040fbe10fc8008c18f4145e08e104668233c0ac605df032e819d411ae0fe7058280c0420e6089704d58304c16ea02fb02e080be4120206ff07458303c147e01a9018e8281419e90003803580d0c11ae03a502378024401da0029022683a54052e056b02ae8010410a2084f0429822c4060a11f701988321c007e05fb02f580f24113a02b1000181dcc0e6606c303cc81e6c1cba077f01e8821141c3e0c1f05fc81b74100e02c10037801fc002203748160c08bc01a2081f03f1811bc068603a50198817ec11ae0137004b801ec08b204550034824e406ea04c102884000e074a0343001481134008211f700768235c08de03050198817ac0792089d02fd800fc1162084f042883a540122000300378079400fe077501ba80f440023039106a580fec1f3e0d3a8001c2024074a00ed023780d0c0052044d074a8010410a208b10182847dc066208d702f580f2405620c87050080a5c0aba056b02aa8024400d600fd006d800441e1a077703d181e0c000603d108cf82104183e06e100bb8397c00960c508008c11bc0052044d01a180e94008203050198801ac0021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17300b5805fc204e10a28073c000c04a6083f00088033c0052085502b180d0c0bd60a2f04738215c08de03a5061b8424411c208cd04678003c0be2080900f38216c10b2006b05148086c0446007b007383ee4085a047704cd817d4084210a70371822941c861099047a8411c081e05ed04d64039e068605eb05178231c11ae0003017180d541a52) (ReplayFast.packedGroup 1 0x1a9819d8051e06120abe8024c01ac0b8a017d001481f0c0092097a8073c0044107e000301298158c05c603430067800a401ce))))
def a7 : List (Nat × Nat) := [(1,0x3841aa0c1054826410c029), (8,0x3f01f20e106a83041680a904c82000fa0710300124052018), (20,0x7c83841aa0c1054826410007103601800920380148090032011), (32,0x7c03c010007d03c81c40d005802800d4060029), (36,0x7c83841aa0c1054826410007103601800920290120064022005), (40,0x2900d606402d80d0050024811006c008), (43,0x1fc09002080fc06e010), (72,0x1fc0b6048010407e010), (115,0x3f01f20e106a83041680a904c82000fa071030012406a029), (118,0x171046821009a0490120050010005), (122,0x8003841aa0a004c82381100710300144092010), (163,0x2e20d504c82541080440120030010005), (212,0x2e20d806a82e014009904b02201080440120030010005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7af040f820fc1012020f010d80874056e0c4903f68337c00f600a70116802b400be00650059802640e320af30595820c41066028d815681de2033b04c905e2405be0006034301d280b8c194e08670185811bc19f20309052c800a40ac6084d042a8215c00d6118102648305c07f60e830229803c40a4d011582b18235c11d20d3d023c814040c8e064b0610400a60686046f07d282e9a0023000301718216c109a0855042b8216400d60343046b80e9408de02530008804540e6606c303cd83974103e0e1f055a83094005205eb0067800b4033a0a2f036e840a4119a0c13018081dfc148a085f03e38042c06760ac907c182974051a01488014c01ac0d860003042a8215c10b60859072e8387c184a084d055a81ccc04a60563017180d0c11ae03a5023782e7c19f209ef0653829640e8a030903c88217c061600c301618231c119a08e1014b80444112e09ab003f8253418a6078900b7800a40f860ffc8161c235c145e10d100e6c0b0c0f39011580088000c04a6056301718213410aa0857003580d0c11ae03a502378079c101202e5039b83c2c0012011502f5800b4145e0c3704668239c212207a300ff807340dc20c13017f81e0c0bee084103e38042c05f501cd8001821540ac60343008a817ac145e08e7042b811bc074a0c37084882384119a0011017281cdc1e16002d02f880024101201e70129821340b8a017d03e180734133605f504528390c065e079502f684372039b0f0b03e1800b4109a078308b68042c159a0db6808ac000c002202e507858002403ce025301718216c109a0855042b82164068608d701d2811bc19f209ef065380c240f2a085f00e68004405ca0737000180b8c06860b9f03a48030c074a0ca701858216c10b2085702378215413de0795067c80c2414b20f0b00048079c04a6056304268235c02fa07c3017c81e0c1f72099b021484374022a033703d180cbc059603658466828ba066f0bb5086840cbe0f06079502b181e8c059610df0467828ba05f307c300048235c02160cef086e818d409920db08172c202403ce000301298158c05c6084d042a8215c00d60343046b80e9408de0a65016a820fc057e08cf04668238411ce0c370848838ac1f6207390004833ec05ca02f908538304c05fe0caf03c28109c0bee072303e38042c0f1e01f9017dc2afc042502f98001821540ac60343042b811bc2122073901728033c0be20a8f065a81ea419f60fb10004838ac1c3e083f00f38094c109a006b02e2805f40f8602f9023b8266c114a0e43044b81e5c11ea010f001440be60d96034307c281e1408fa02eb808580b9e1f0601488172c2a3c196a07a9000181ce419f60fb10004838ac03ce025302b180b8c10b6084d042a8215c10b20343046b80e9408de0b9f04f78329c0e960797042f80c2c0186089704d582534095a017f047a8043c005207c308c14043e021601150207830320023000301298158c05c6085b04268215410ae0859003580d0c11ae046f000881ccc0d86079b072e8387c156a0c250087817ac019e002d05178231c119a08e10473806740dba1029060980c040efe0861017681f1c02160d2904d5801fc095a00290164c390c0f21019d81a1817ac145e08e704708158c074a0c3702f8801ac0d860003042a8215c10b60859072e8387c184a084d055a811bc0b8a10e503e180b241f72099b0210822941c860789014b81e44023a0acb0099c0674026502c9836182ad40f86056301a1843940efe0a4507c28042c08fa0f8304f44043e00d606c300018215410ae085b042c839741c3e0c25042682ad404a602e301a18235c074a046f06538217c021e06dd081482eec0602043303e48232421ce007f00884043e00d60733000180b8c06860b9f03a28030c10b60859042b80e9408de085504f781e4419f203090361839741c3e0c25042682ad4103e025302b1843940f86010f0564800a4058300a10128c01fc178d010f803581b0c0006084d042a8215c10b60859072e8387c156a07c3040381ccc05c6034305cf81d14018603a5065380c5c0616085f0432811bc13de0791067c80c2414b2025302b18235c1946010f008581dfc1f72047704cd810840f1201c3014b828bc21a203cb007781e740942025101278225411ea08f303ff82cd421c6040f022d822f40a0e037d0050832b4056702b3015440a5e119e08cd0470841dc21c1025182b18266c0f22078900e1811dc0e6607450061842440f3a04a10127803ac112a08f3059a8438c08b60507005080acc15b602a90024c1fb416890029840f82b2421ba0b990050813240cc60ddc8008c000c04a602e30426801ac068608d701d28079c10120011039b83c2c0012004902f5800b4145e08cd001481b84182602ff065781e0c084e05f707b9807460f8e104e8014c00440006085502b180d0c074a08d7003580b8c009205eb05178239c10ae046f061b842440f4608cd046781cdc1e16002d0067817ec0c12000904dd8079c04a6084d00be800a40f86109d042080874157e07830050817b41f72047704cd818142166040f021082294226a10988024c3c2c001201e701298216c109a0855042b821640686046f05cf833e413de0ca7052c81d240612079504328217c009201cd83708304c1776030107d581e0c086607c901c2401260012056301a181cdc1376076b03868202403ce046f00be81f0c00920841041b820f40f060fb90216810840852078d080183aac0e4201cd05f18427403f603b5063684342039b00c3010d808740446007b066f8029c1296006500d4c141c01cf08490662401260f8607370061800240ed606c903868202403ce0a25010d80874056e0c49055f801ec19be00a703f68204c0216011300568017c00ca084903c181c8406fa0af3023b82cac12aa0831041981e8c17e6078c8008c202403ce0003012980b8c109a0855042b801ac068608d701d2811bc107e001102f58003c145e08cd0073830a40d5e0e1f055a801240d9e0c13017f80c04195e072d0213817dc10be0f7303e38042c0351) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99b01ec81084066e076f03bc807cc21320211047980874203e1097066f40b06103e0809056482afc14520077016040b0e000602e30014811bc074a0343042c8216c022a001100b78329c10ce085f0432833e406120b9f01298158c10ae006b046b806740e7e076d008b80a5c01e2007f00888149c118e04510517817241f090297806181eac0f5a) (ReplayFast.packedGroup 1 0xb0e10b601150008805bc0f86081f041f82024194e08670185833e406120a59042b8215413de0b9f01298158c109a006b046b80b04033a02c3039f83ee408ee))))
def a8 : List (Nat × Nat) := [(8,0x3f01f20e106a83041680a904c8180092029), (20,0x7c83841aa0c105a82a4132088), (36,0xb0057829811c07f037813c05c02b), (115,0x3d00f807803a81a80cc06402a0108066022), (135,0x1bb81d80dc06502e813c09c046012408a005), (138,0x7e83e41c20d806a83081820b80548288140029), (153,0x148064015c0a00490230110032008), (183,0x3e41c20d506082a413208003e81c40900350148060022004), (206,0xf906c03541920c60548220090045), (212,0x7c83540f807803a81a80cc06402a0108066022), (230,0x1fc0f004081f40e0041), (232,0xb8821009a0490120050010005), (296,0x4001f20d806a82e015207d03a81a406a029), (326,0x17e07f032010007a03b01b809003e), (331,0xf006402d01600a604702000fa07103401900a004801b80d405202400a0044010005), (345,0x9a83f810007f03b01b80bc03e), (352,0x10007c83c01b00d505c02d015208404001f40e205002200d405202400a0030010005), (353,0x3e41c20d806a83041700b40548288140099044021c10007d03881800a00350148060022008), (356,0xf0070837c17409c04902280e0056), (371,0xaa80cc04502100d805c028013408802400a0030014008), (373,0x155019808a04201b00b805002681240480140060028010005), (411,0xff070837c1b00d506082e01600a004e0248114060), (434,0x3e41c20c1054828011a040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1f055a80bec0d9e0c13017f810ec0e5a032f808580a1205f70735006d8202403ce05f1042a8215c02fa03b306288266c048602f9872181cc200530003046b800640bd6034304df8094c074a03c7046681ff4107e08570237834f40022085508698079c0be202e300358033c005202ed004a8025c1b8d02ed842d8213410aa0857042c81b141a3a06df070f8304c195e0ab500168436a00530003042a80d0c074a001902f58235c078e08e7042b811bc186e109104df8094c11c208cd0467820fc1a7a001108698202403ce000f02f880b8c10b6084d042c801ac0b8a017d0512802540d8a0d1d086781e841c3e0043002582ad421ae106107fd8266c0bda08a507218437c0f25001980088000c05c6085b042a8215c10b2006b01a18235c074a046f05cf827bc174e0a590014800640e6606c303cc81e6c1cba074503c88034403d2114702ae834f408f20daf070f80bec18a606370612836640f110019801480d0c000602e301d28296400220855042b8235c08de001908698435422a1001984048079c00520003017180d0c08de0ba7012980e94194e085f067c80c2410b60859042b8215413de0b9f000881ecc00d608d70176815540aba07a303cf83bb40e6e070d036481dac1e16074903ca8093c01a2000900cd8330c04f202670132803dc00f60783002f80194195206e100be81f0c144a113d077b8257420a20027041e808ac134207d9000c40bb600520343000180b8c074a0a59023782e9c10aa0857003580bec065e017d017c80bb40e6d032f817d8079c00520003017180d0c08de0ba7012980e94194e030b042f833e406120a59042d8216410ae085504f78004400d608d7007a80cbc06ce08e9069e811e41b5e03cb0868812b418a61013031d810f409420983047b82bfa06cf0f0b03ca81b840012019b0609841840f05032f83cf81b7c11d2047904c184344095a0c53057f81e8411ee1098817dc000c068603a501718329c06160a59042a8215c11ae046f031a80f1c118e08e100888225c07ea094c817cc05f4001a01e700148000c05c60343023782e9c04a603a5067c80c2414b2085b042c8215c10aa09ef05cf8004400d602ed03cf83c2c0e92079500688066c1b320cc3083081e3404f2078304cc8427205db08d70474834f408f20daf01e58172418a61013021e400a6000602e301a1811bc174e025301d2833e406120a59042d8216410ae085504f782e7c0022006b046b800a40e66079903a281e44103e01e90068808bc228e103c8014c000c05c60343023782e9c04a603a506538217c10ca0cf901848216c10b20857042a827bc173e00110426801ac11ae01e70404820fc0476002902aa8157405ca02ed039a81c940e6206cf00cd8092c01920fab062840bb6101201e7007683eac0dbe06e3086281b4205cb083f04048079c001a017d05128086c043a027900778207c012a0767038481b140f260d1d03a381e841c3e00c3066f8093c156a007b0053808dc045a0c4900568017c00ca009903f681c7c15e6113f041983d12047711530869400a6107e080900f38000c05c60343023782e9c04a603a506538217c19f20309042d8216410ae085504f782e7c0022084d00358235c005200f50107803b404f200ee8076c20fc101201e702378083c012a06c5068e81b7c1c3e0c13018082ad4184a00ed03c0400a6107e080900f38000c068603a501718329c0616046f05d38216c10b20857042a827bc173e001100358235c02fa0a25010d809e401de0095001481d1c0c6a00c301e3836c411c203f5008ac26ac095100ef839a81c940e6200c90661400a603ce0809041f828940446021d00be800340686046f05d38094c194e030b067c80c2414b2085b042c8215c10aa09ef05cf82134103e009503c981d1c21ae09ad066f8407c1f72047704cd80f6404760421019b8116c090607a08008c000c05c6085b042c80d0c074a046f02b1800a4022a0011007781ddc0586060902f5840b405f100ef800180b8c0052046f01d280d0c10b2085b008a800440ac6006b0077818240bd60a2f046380be40ee600030171800a408de03a501a18216410b601150008821540ac600ef02f5828bc11ce0857061b842440c1208c7017c81de40ebe0a9f035e81c040e5608e10466822ec119e05fb01298213400d608d7041f80afc05f602e5036a8304c05fe0301065781db4084e0861042f80bb40e32114d03b7834a406760c99044b826ac23020ce10583812e4097e03090710812b4000e02c10152823d411e605ed081f8116a05f7046f01a18000c0ac602e3001480e9410b2085b008a800440c1205eb05178231c05f20855042b8235c0bee0fb9015c40be605c608d701d281324228a03748172c03bc019e000b02e2820fc0006085502b180d0c0bd60a2f04738215c08de03a5061b8424411c208cd046780b8c00520859042d80454002202530426801ac0ef202e5025683e14114a0e4302fa846040ee210df001681f0c0bda02c08172c2024068605eb05178239c11c2056301d2830dc0c1200030171800a404a60855042b801ac08de047104d5833f4061603b1038c80cec0e7e01f5002f8114404220527010d805be00fe007a8077c000c05c60029023780e9406860859042d804540022006b016181dcc000602e30014811bc074a0343042c8216c022a001101618329c06160a5902b18215410ae08d7007782994057e08e1083b81de201df083f04048000c05c60029023780e9406860859042d8045400220857042a827bc0586077105cf81cfc194e085f052c8158c00d608d700b781b541776030107d58109c119a08c903b7828bc079610d10088803bc0ef2007f00f98093c0382095b0107405be000602e30014811bc074a0343042c8216c022a0011016181cac0ac6016f00bb8424a0587000301a180e9405c60ca70433811bc19f20563042b8235c099203fb00888114c118e05270323828ba02df00030171800a408de03a501a18216410b601150008805bc000a00030171800a408de03a501a1821640585) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17d0512802540432021b010e81b141a3a10cf003d8387c0086004b01aa82ad421ae00a107fd8356c0f8604770302817b40bde0027022a816ec064a09c28014c20fc074a08d700018215c08de0343000c817ac1a7a0011042a8434c101201e70007817c405c6084d042c801ac078e09bf061b8233411c208e70848800a4185206af039a81ce423a6) (ReplayFast.packedGroup 0 0x10e10aa10d304048079c001e05f102fd80b8c10b6084d042c801ac0b8a))))
def a9 : List (Nat × Nat) := [(8,0x7c83841aa0c105482640c0029), (12,0xe106a83041520990300124052018), (20,0x4001c20d506082a413207d0388180092029), (33,0xfc07c03841b00d506082e01680b0054828013209204381f40e206c02480f00700350148090032011), (118,0x1f00f007083541840b805a02c01440a004c824811c08a044021010007d03881400920350148090028010), (119,0x2f00f806b02d81680800340124068029), (138,0x4001c20d806a83401740a004f0248114060), (183,0x12807482a40700300148098048008), (285,0xf807083601aa0c105c02c014009204502040fa071), (353,0x1f20e106a83241820a904c8120052018), (370,0x7f03e01e00d806b03541840b805b02d01600a60510280132092047022811008404001f40e20490148090028011), (374,0x3f01f00f007083201680b0050026411808804382000f007103400d4032010), (380,0xe106f82e816809c04902280ac034), (407,0x1f80f0066032010007103401600a004d02480c0010005), (435,0xfc07083581900b0050022010e07c03c81a00a00490148090028010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3042b811bc068605eb069e8004410aa10d30404805fc04a6000f01718216c109a08590035808ec0d8a0735068e8033c1c3e0ab5001681f0c065e02fb0037801fc199e078b07c381c7c194208c701e483724188a05e903d081d1c03e60211010f82afc183605ed01b8c28dc0f25032f80bb805c405ff0781066581e2a05f706c504268215410ae0859042d834741c3e0ab503e181cd4005a081f006781c240ece000b02e2820fc10120253046b828a40432021b010e83124004e0023003d8029c014207ed0042816ec0fb2005301aa808dc0e3e0b2b01be80e040f42060102f480ebc0e8e00b30032841fa0477083f01d28235c00060857023780d0c028a05eb069e8004410aa10d30404805fc04a6000f0171801ac01b601e5011d8207c012a009702fb805dc02e20a1908ab408ee03ca0145006d8002c0b8a03a5046b8000c10ae046f01a1817ac1a7a0011042a8434c1012017f01298003c05c6084d0035830a40d5e0e1f055a81f0c03e20a29010c8086c04f2002706db801ec04b605bb01aa805cc226501f180bb805c40e5a0ccb0397405ce0486024b039c835f40e490145800780044000602e3042d8213410aa0857042c801ac068608d701d2811bc173e0cf904f78329c174e0a5901848219c04a6014503b981b0c0f320e5d05ec81d140f220c1708a38387c0496077f055a82fec0f8e016b011d81e6a02d70ba7039981e6401a203a5040f808bc173210e9013582b2400fe115f012f405160006034301d280b8c194e030b042f8296410b60859042b811bc10aa09ef00078235c02d601730176823a40aba0d3d023c836bc21a204ad0629818dc0c7604a1047b82bfc13b208cb04968260c09fa01f100a240bb60eee0bd50370405ce02d6000f00088000c05c60855042b801ac068608d701d2811bc047610d300b9408ee0006034301d280b8c194e030b052c8216c10b2085702378215413de006b046b823a40aba0d3d023c836bc079610d102568314c0b9206370809818ec0942043d047b82bfc13b208cb0496813f403e30e290088405ce10ae085501a182e7c10b608590237827bc174e0a5906538219c02e6080901298217c10ca0cf90184821340eee079f078581d24182e01e50068800140f86078306ba8086c04f202b7055f801ec07a6005f01fe81c84084601f103c681e8c03e6114901db8341c12cd0173840480d0c08de072b039b81cd40e4a0731060b823a40aba047900f28092c0e5a10d10629835d4056e017280b5c000c05c60343023782e9c04a603a506538217c19f2030900078004410b60855042b8216400d608d7011d80a2c02d6064b069e40a2e08de09ef0114809fc0eea0bd5036f409fe103e046f00f2808bc012a00d1005083eac1761027d85c781b6a0453072b05ea81b3a02d7046f01d28235c06860003042b821540022023b041f8202405c60ba701298329c10ce085f0432833e406120a59042d8216413de0b9f00078213400d6016b039581ca4185206f5035781cd40e4a0731060b8387c03ca00c9012581cb4156a0bfb06ba805dc0f8e021b015b82afc1382007b01e98045c0452005f003280ff40e2204230397807c40e7201c100f9829b40552028b013f809f412ce0ad5045d82bca03e310d100f4c22ec16550173839781cc40e4a073908588070403e60c37007580aa202d7046f01d28235c06860003042b821540022023b041f8202405c60ba70129833e40612085b042c827bc00d6081f00b580794045e0095006880284030600970135840ec14320b8f03cb405ae08de03a5046b80d0c00060857042a800440476083f040480b8c174e025306538219c10be0865067c80c24173e000f042d8213410b2006b036281dd41a3a0747060b8387c0f020ab505fd805dc0f8e0019003f82624199e03fb021981e2c07a6004387c182b34157e0df88014c055c0421001983e38030c0eea06c5038481d9c103e083f0404835d40436021d055f8312400f600a1005380f4c022e07ed002f80194045a081301fe80fec0e3e0af30211812ec1656037d0415820c409cd000f80088000c05c6084d042a8215c10b2006b01a18235c074a046f000c817ac1a7a017f000781ccc0f32079b040f807a4045e10eb08a38239c1ac9000f80018006402fe025301a18235c074a05eb069e817c4002202e300f3800a40f3e073700d28003c0dc20c1303c1805cc22d9000f800c805fc068608d701d2817ac1a7a0029039b8000c1e16002d000881e7c034a00db03b581b240e1a085702378215421a6080900f38094c001e05f102fd821340f66006b02e2805f4076607c307fd83fbc20aa047702f68044c0c0a022b022a8116c064a004302aa81e8c02d607f9041b807c40f2a0a71021f81e341d560ef700f981c841eee074905f1833f4043a039f0158c178c014d01f183e1805f40b8a01a5006d8202403ce000f02f88090c04b602790132809c417c60c2300138252c03e201f50026816ec1db5016b878581f0c02fa05c503cf8069401b6080900f38003c0be202e304268289418a20d5b010c809140bde002707bb816ec1385004381e3830dc133608e1045282eca005303a5046b8000c10ae046f01a1800640bd60d3d00088215421a6080900f3805fc001e05f101718213400d6083f00148010c0aaa0c29035781cd402d60e1f085380694156a0c130396805cc065d017f82f58000c05c60857042c80d0c11ae03a5045780c1c1dfa08e50158830d202d701e70404828940432017d02e28003c0be202e304268215410ae0c29035781cd40e720e1f006d8069418a20ab506ad809140f8605ef03928009c0b760b508021c0e9411ae0003042b811bc068605eb069e8215421a601e702f880b8c00d607e302f28207c019e00430176805cc02d6017f081381b7c0dae022f00d28415422860b1e8176c1f8c101201e700078216c109a0855042b8216408de0a29004a81b141a3a06df01768387c182607c9055a81e04005a104e8021c033c103e05e503f1820fc074a08d700018215c08de034302f5834f40085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c904b7837240e220863042f81ce41afe03fd019d80f4c028d023b841f80e9411ae0003042b811bc0686014502f5834f40022085508698202402fe0253000780b8c10b608590035808ec0e56077500678207c045e01e5004a8025c0bee0171050c812bc0572076f03bc8126420aa103b08c080bee005a0b98811dc0514001605c5041f80e9411ae) (ReplayFast.packedGroup 1 0xb0c08540dc6016105a681e3a028f01e504048094c10b6084d042a8215c10b203430237830a40d5e06cf070f833fc08660b75061e82ad417f2))))
def a10 : List (Nat × Nat) := [(7,0x7083541820a904c8180092029), (12,0x7c03c01c20d806a83181680b0054829811c08804202000fa07803881a009a04801b80d405202400a0044010005), (20,0x2e00f004001c40d8050027812c06000f), (33,0x554078033012008a04202000e206c028013c09a04401800900280110060028010005), (162,0x7083541820a904c8180052018), (163,0x7803841aa0c906082e01680b004c822010e07903881b009004001a00a4032010), (176,0x5c01fc0f006483081600a2050024811408804001f80e206c0340144060010), (181,0x7c03c01b00d506483181820a9051028013208804202000fa07603800a404801800a0030010005), (185,0xe106082d013207903b815c080034), (191,0x7083541820b50548264052019), (244,0x3fc17a0b0057829811c02e), (248,0x3601aa0c905a022010e0710288120068011), (276,0x3841b00c205c02d01600a2050026412408a02400d0030010), (285,0x1c20d506082a413207d0388180052011), (318,0x2f00f806b024010007903a01a0070010), (319,0x7c03c01c20d606a82e01680a004c823811008003e81e40e20350148090028010), (325,0x7c03c01c20d506102e01680b00510280132092047022811008003e81c40900290120060028010), (344,0x9a02d01660a904c80f00700350148090032014), (374,0x3f01c20d806102e01600a2050026412408a03e0120030010), (381,0x13405a01f40f203801a80a4032005), (383,0x1f00d806a832411008703c0138098048), (407,0x3e01b00d5064822010e0780388144090011), (440,0x1f00e806a832418808804381e00ac048)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca300e381dfa01db0343046b80e94000e063d069e801ac0012079b000180b8c08de05ff05d381ccc064207988047c01ac001206c300018213410aa0857042d821641cba0e1f055a81f0c000a0343017180e9408de000702ff827bc0f220b9f03a28235c0c7a0d3d03cd82e9c04a60ca70433833e406120773016181e6421da024b00b540026000602e301a1811bc000e05ff05d38094c074a0cf901848216c10b20857042a827bc11ae063d069e803b41e160795004780bb40dc2065d00f380024032e0c1308be81e0a011f0003017180d0c08de000702ff82e9c11ae03a5031e834f401da073705cf81d240186085b042c8215c10aa09ef03ca83c2c04a60ca7042f8219419f20309033a8213400d60181000281f0c02ce065d00f38065c21ba117d032681e0c08ee01c708698023a038f047701a180e9405c60ca701858296410b60855042b8216411ae046f05178233c118e08cd04708103c0222089700bcc101411f20c5b05fa4023e0f0601e7032e806040ba2080903cf8330c1b3202790133809940f1a0be3003d8009c17ca068100478430a02cf0003017180d0c08de000702ff82e9c11ae03a5031e834f401da073705cf81d240186085b042c8215c10aa09ef03ca82024194e0867003581ddc05860c17086981e7c0f0601e500a2c092c033208410628403b610120003017180d0c08de000702ff82e9c04a603a5065380c2c10be0cf901848296410b60859042b8215413de063d0426801ac11ae02d3041f8051402ce01c7032e8079c02f2020f00768088c145e08cf0466823840602089708ba81b6c209a000908be804bc0dae011d075681b62038f0145000380b4c000602e301a1811bc0bfe0ba7012980e94194e085f067c80c240c7a085b042a8215c10b2006b046b80a2c145e02c3046680c040da9016782ff830a40d5e06cf011481cc41c3e0c13032e8079c032e0ab50612845f40e590145841f8001c05a60809000180b8c0686046f02ff82e9c04a603a5065380c2c10be0865067c80c2414b2085b042c8215c10aa09ef05cf8235c0c7a0d3d0426801ac028a01e70006828940436016702b1828bc186e08cf03fe822ec118e08cd04708044413560897025c812fc0fa601ed00e38375c03920f930061801ec00be1187035583a02039302d30404820fc03ce0a25015280864001a018102e8819d40f860c23062480b040396064d0744828140526045b087a81a24106608f905a181524099901c7842b821541356062d016982024107e01e7051280adc0446021d010d80864001a065d00c08174404a606750426821641fea061301be81a0404760fb107c98030c19be007b0053808dc0fba00b301548071c03920a0908448399c18ca10f2811dc0b4c1012083f00f382894054a02190006806040ba2067503e18308c058201cb032683a24140a10f5022d81a141e7501ed816982024107e01e705128088c001a065d00c0830a40d5e0731070f8065c135a0ab506ad8193422fa011d0396805fe131a072e80b3c051403ce0007032e806040ba2083f01698000c05c603430237817fc174e025301d28329c0616085f0432833e406120a59042d8216410ae085504f782e7c0c7a084d00358235c05ca000f08d98155422fe048b01908416c1ab60471025981e4c0842011d03c540516000e0181041f80b4c10120003017180d0c08de05ff05d38094c074a0ca701858217c10ca0cf9018482964173e063d042b801ac11ae0145051780b0c0ffa08c7039581cfc2302011100618001400fe02970107808dc1429014580038060405a60003017180d0c08de05ff05d38216c10b2085701d28215413de0b9f00358003c00220775023780e940686006b000180b8c000e05ff05d380b4c03020b9f042d8216410ae085504f78003c002206c5068e8387c17f6084d055a81d1c04a60ca704338217c10ca0cf90184818f411ae0c1703c08006400fe0111061883522002301e5004a4003e107e02d3040481cd40e4a073100f2834fc01920d568003c000c05c6085b04268215410ae0859003580d0c11ae03a5023780044001e014502f5805fc1a7a0253000381dcc0e6606c303cc839740f3600cf070f82ad417f2002d05cc8059c0dba0cff021981f2412de0ac904318328c07f9016780a2801ac02fe000703998033c068608d701d2817ac1a7a079b000881e640d86000304268215410ae085b042c839741c3e0ab5001682e640152026b05fc808bc103e046f00a381e74057a000f03b98094c05c6080703e182b241946016700258273422aa03f680b3c1e64045e00cf015e81dcc146a025f003f8090c008b0a3703c84001e08de03a5046b80d0c00060857042a805140bd6014700bf8094c1a7a000f000880b8c10b6084d042c801ac101210d3002281ddc0f3e0737078580794000e002d03d1804dc0dc20c13067f810cc169a078303e4825bc0f1a084104318059c229e020e809bc1ddc05c6013700bb805c40f060ccb03c64051e0aaa0dc9061b8239c2121013783cf807940eee08090171804dc211e0be301e6833b421350137878581f0c0b8a000703cf8036c05c60219010d809e41b6e0027003d82fa40b760b610121826c40f29004581d28235c00060857023780d0c028a05eb069e8004410aa10d300bf8003c05c6085b042c801ac04760045039581dd40daa01e50609802540bee02b88022c08ec074a08d700018215c08de034300a2817ac1a7a0011042a8434c1012017f01298003c05c6085b04268216400d60045036281cd41a3a06df07fc8387c19fe043305a682dd4168e0c3d04b782ad417f207c903c580f1c00fe071f0431800b402ce114f0732401160476083f01d28235c00060857023780d0c028a05eb069e8004410aa10d30404805fc04a6000f01718216c0f66085900358036c03ca0147040f808bc026e0095004b817dc1432016105cc8432c21920af908e880114005a02a7019d8302c00f60fb1014a8217c10ce082d00f6809ec1f5603fd036981a7c07a603cf05728384202c3083f010e840ec02c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x981c081c42000703a5046b80d0c00d6000301718001c0c7a05ff06538296410be0009004781b7417ae030101b2803b2011f006b000481b0c0006084d042a8215c10b60859072e8387c156a0343017180e9408de000702ff827bc0f220ba70129833e406120675031e8235c000a07c300478197402f601970076828bc118e0111003f8437422fa) (ReplayFast.packedGroup 0 0x35c28a4103600c703e28088415aa00fb07b881fb401ca))))
def a11 : List (Nat × Nat) := [(1,0x1c20d506082a4132029), (3,0x3841aa0c105482640c0029), (4,0x5f02d01600aa053023806802e), (7,0x3e01e00d605b02d00fa0710308140068029), (8,0x7c03c01b00d505c02d014009904402000fa079038814006a029), (34,0x1e00e806a832418808804381c00ac048), (53,0x7803001680b0053023810007d03881b00d0050026810406e03401800a4048011), (155,0x1f80f807803601aa0a904c821c10007f03e01c40900350148090032011), (162,0xf807802000f207103401840ae05002680e006e030), (163,0x7f83841b00d506082e01600a004902280c0040), (176,0x9a83f81f80f807803241840b0051028012408a04402000fa07903a01c40d005101e00e0060010), (188,0xf907483701b60d806a83341960c406102a4144054), (191,0xec06e03341880b40460138098034)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb041f81f141f0e081f00678094c05c607b30305820240432021d011280a9415aa0023001382974014e0df10029801340b76022d04098385c1386037d059583d4c01f901c781a48235402d205c50005820fc0f8a0f87040f8033c04a602e303058202414520e5f010c80874044a02a5056a8014c009a00270053837c40b76081304e180df416560e130300803f610560bfe806cc003c001605c504048000c011e00d90226803f4038e0ea103ba81d641c660d37002c8206c01aa07c904ef4071e01fa00d902268000c011e000f00058171403ca01c7076e81d441bfe005907cc4071e03ca00db02f280c1c0006008f03058002c0b8a05ff041f8202408de01c7002c8206c1cbe0e37007c817dc053e0a1b07d3811dc0a1a0f6d07454071e060e08af0047839ec1c6a0d370514823340f92021906db839b201fb046f006c811341d2a000300478003c0c1601c701828321c07220735040f81dd400060759002c822c400160809023780f441a6e102f03e4803f400ee0c2b04e6803fc1445039180018023c001605c5006d8079402d607270396801641cb5016b80f2817fc02d501c782ff83a841fc601e500b5c1f8c038d00d980018023c001e060b02e2817fc1012046f0171805ac060e0efd07db8219c06260391060b811dc0ea20775050d8016401b201e502fb838da0723008f000580e440eb2074703c08016410360f4081c8c023c101200db00f280e441aea075303be81d0400b2081b05ad83e3a07230221013c80c84068f081b051140c860e7602bd87c781d5a001f083f04048000c08de0e31000780af4089a0ca7019882ef4060a030907f1839ec1dba07e3016a8032c09920f4b0745803c402ee07c50160828a4042201d700ee80c841cea0c73074e807d403e601f7076583ad411aa03470894831e408a608b9069280e5406fd0321823780c141cf602d5041f8084406420e53076e83ce41fc6030901bb83a740aa20d5304d780d0c08a60887018780e3e2252038d85b180fc206ef02d5041f80844103e00e304ae807d401f60103056c80284014e023b83f681f040fbe023a81a1c15440a5209b9028a800f6007a0ed28190c3b7407f60afd02298108c1aa60eb50180c07cc1d3902c1874581f141fc6081f073d8087404420225015282b54014200a7007d803e40f8207df028382f1c045a081303ed801541aa6052b02ac83a741be200e3070c839d4071e0e02815ec003c0006046f0171833e4194e0867015e80b54059a02bf03a881d74099203fb02298354a057b000f023780b8c177a025306538219c0616085f0432833e406120a59042d838c410aa085904f78294410120003000f81cac0ea2077108c081cfc103e00cb000280af400de01e5003f80b0406020e8700bb8060c02e2020303b681dbc08ee0f2f025781de4093600e3012782e72060302e3042d8215410b2083f010880b4c0ede030103b6810841e4e0719046a840ac1941030183a8811bc064208d5046c81c641e8201f5018040c860ea2046f05ef82324117202e5018083ba41e810301838081d7c00b600550027842a4157a0a81054282a1c15420a89054581e9c0f520cb50547815441aa604970228812b205cb01f5089f81c6205a70751041f83da41ece01fb046a80b0e14560ca08160c1d440e56021d01108028401f6050700718354c0ef102bd83958207c0e7e000303a8820fc1012029707ae828a41aea021500c1805c40eda0fb9079381dbc0aa20719027080aa611aa0cf2814bc032c052b021b010e808840527007b0145c029c04bf00ad007d4007e04a603090171821340f660855042c820fc10120003023780674182e04c901fd82bf4199e045300c1810cc0032081f000f801dc00f201e500eb807741aa6019700e58084404f607c3057081fb404bd027b87d8807cc22d1025f840f81ebc0f5a07ab03e182b8415920acd0013820c4014200a70045808ee045a01ed840982bca0397084d042a82164044200fb080a83ec401c60f9280cbc20240d6e075503ae8059c1a41001f840f820fc10120a29010e80884044a02a5050e837940086052702ac8059c019600fb007c8029c0fb6080f002a81f84032e001f0002837d2032f021b003d802b4202a0f9280b3c37f40ea60e1f03e282ad417f60abe8021c0344173100198404830a40d5e072d03978387c0f8a0ab505fd8010a001f000302378023c02ce018100078113406620d4d018283f8c00220ea08007c059c030205d100018023c08de0e31042c8215410b602e305288006413de0ca706a680dac11aa086700078065c0022077480b5c0b8c02ce025300b581cac0eea01e500e3405ae05c601670005817140006008f00b5801dc03ca007f039a81d641e96081f002c8288c03930f3f03c0405ae04a602e300b38002c0b8a000300478202408de016b00678071c065e0e6303ac4071e103e00cf03058000c011e083f023780254012e05f7050d405ae011e01f1039381cd400b20e7e80b3c000c011e046f0718805ac10b20855042d80b8c14a20cf9000c827bc194e0d4d018480dac11aa08d904338094c02ce019781718000c011e083f023783d2c199e0afd00c18065c00f201e503c081c7c0f1607c507c34065e011e080905148088402f6081f004a81d1c0eb2071f006183dc202f70725039381c44103600c7059d405ae0006008f02378113406620d4d018280c241fc60edd07508079401e2009507458060c02e20c17023b80f3420620eb4800cc11bc1c62000300478216410aa085b01718294419f209ef06538353406120865042f8219c04a6001900b3c1cac0e7e077103ba8207c018600ed80f28431a003302e300018023c08de0c17000c4023e05aa0e4a800cc094c10b6084d042a82164107e0809000c801e403ca007f04c481b141a3a032f03c08333c07f60433070f81f140f1603d3002182ad200330253042d8213410aa085900358207c003200d10078808bc0efa103d03a0400660d8a0d1d03a381e041c3e0ab505fd8006200d70253041f8202403e207250393801ac0e59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xebd05ac8306a01fb0751035e81c040ebe0809060c8008c00fe01d703e18354c1c22095d03bc4013605c60855042b80364001e000b02e2820240006046f02648333c1e96004d002c8206c01aa00f9007f8340400a7077b0360837cc02e20e1f06014013605c600d9026483d2c08de0ccf01298213410aa085700078002c0b8a083f000181c9c0d6e075503a9805a40f8a0f87038a8235406920ca1045c801340676085f01858219c16560dfd00ce8387c207201968026c000c0ea6016902e28002c107e07c507c381c54069208d5035b81bec0e9a0727042a8215c0bfe0809023780c0c0612004d01088180403e6037d01bf81d7405e203bf02a8841da009b032500e38077403ae0349046a805a40b8a) (ReplayFast.packedGroup 1 0x1c78302808dc045a00fd02fb805c4143204af03b781de414ea049903b8846040f860ac70734817b4206209c305a880d2406aa))))
def a12 : List (Nat × Nat) := [(7,0xf007083541700a905002640fa07102400a4030011), (12,0x1e00ce06602d0124090045021010007103601400880340148090028011), (15,0x1f20f007083541920c605c02d81680a904f0270132095049021c10007d0388120052011), (30,0x1ac097043021006e017), (33,0x4d016807d03c80d4052014), (38,0x7803841aa0c905c02d01520a004c821c10007d0388120052011), (41,0x88033819809204802280e204c0180080022008), (53,0xf006c03541980c906002d81680b0053023811008704001f40e206802400d0052011), (71,0xf806002040fa071), (108,0xf807803841aa0b8054828013207d0388120052011), (118,0x1f00b404001f40f207102b80f007003701a80a4048014), (126,0xb804401f20f407803601900c005c02a412008003c01c80e206402801200700290100044010006), (179,0x2e20cc060027812408a0420110080029012005002200a), (181,0x7c03c01c20d505c02d01520a004c82200fa07903880d4052019), (189,0x2800c005b02d015c08003e80d0060029), (203,0x3f81e00ce066030013c092045021010007103601400880400148090028011), (227,0x2e014109b04401f20f007083701b00cd06403001700a90500270132096048022010e08404001f40f0075038818009804802080e006a030014809004001900a0044010006), (228,0x14107c03301200780388080022008), (229,0x17107f030016c09c049021c10004402080f00700300120050022008), (246,0x2a80e406a033019008403301700ac04400a), (285,0xfa07503501980c804201a80cc05c02b), (303,0x2800c0040010407803801b80cc060027), (317,0x7f033813c09c04381c40de004), (325,0x28013406002d010004101e00e006e035018009c048014), (329,0x14009a04a01800b404001a008203c01c00dc06a0300148090028008), (330,0x5c41800b404001a008203c01c00dc06a0300148090028008), (331,0x2e20c005a02000d004101e00dc06a0300148090028008), (340,0x7f03b81800b605782a414c09e047010406e02e), (350,0x2f00f806b0300100079034010006e019), (352,0x5c41f20e807083601aa0cc06002e0168097043021010007d03c01b00a00380180090028011), (353,0x3b81d00b805802bc1520a6047022010e02e), (361,0x7803a01900c005c02a414c08e044021c10007d03881bc0a004f02400e006e026), (370,0xc805802a814c08e03f81c40de048), (384,0x1fc08604201c40de04f), (400,0x2f00f806b030016c08003c81a0080019), (417,0xff07c83a01c20d805c027812e09204302100f0037), (419,0xa0030010007d02080e0032011), (443,0x5c01e00c005a01fc0fa07103301900a004202080e006e035018009002800c), (454,0x73035819c0c7061022810c084), (455,0xe807303601ac0c9063831018408a0440218108048)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103d0285808cc081e085d04548244400da0e8b021480f34095e0b7703388111200db0e750125807941cf60fe3006581f8c1012084100bb835d4072e0c51010f801b403320f1106d283a72082700d90237811340662030507188395403ca000f073c811e400060e7b06a683f8c103200cb076e8329c101200b1075183a941d16085d060b810a4079a0907049f8109c166e0ed301c6840c40826005b0259803e40a9e026f058b83a72084f0e55023c839ec10320e7504e280c74132a046305bb812cc1dfe054f074e402c608de03310182838c41caa01e5023c8000c1cf60d4d07f182064019607e30184820241082017703e2835d40432021b010e8088415aa00a10053831a401f607ed03e081f7c0a16022b01198204c00b6005500278103c0162086d043583a5c049a02970013801ec1cea008500348348c1d96039d846a80e02049b0001000283d620163046f019880c141c620e55052c8329c08160b3700588348c1da60b85042e8380c11520907048883864073a07d301268149408230af5044b4103e11de08f1022d4102e1cea09c5007180c74080b0da7074e4036608de0e3100078000c10b20855042d80b8c14a20cf904f78329c1a9a0a5904328217c0616031704338036407b703db03bb81d440abe02cb016d81de40eea03f584b18336a07b7019702b28132407f6045302278149c0a5e0687016d80b14095a075b03ae8151419b50197872680f6c059602db016f81e840f3e0963083b811e4032d03db83ad81d6408f202d90162812b40eba09e304b18065e11c609d9057f8114c09fa092d071480fea01b302e3000780364032e077702ac811e40a020cdb06978335c1a5203cb846580f1e118e053880cbc094c061202e30426821540006046f02648305c033a0ccf01fd80fe408a6018302198065c078e03c980658031c0e4903c7842a8213404a60197040480f1c0e5a0783074181d0410320559066d800140f860ac704b182d4c01f503c7842a8213404a60197042c820241082001901e3801b4000a0079078583e4c1aea0559066d8087c0a4e0963078883ec2078f0819012982024072e01e502938354c0ab207a300e581e34078b01f306c54065e0eb6075302ac8336c1082096300cb4036604a6030901718216c10aa085904048000c08de00d9039581ddc0ea20775039f81dc4230200cb040c811e403ca024b081e808d40462022b000280e5c052e076d077280f0c1d0e018300b882864095e076f03bc8126c197200e30471803ec194a02b505a440f0e0ea20be3060c806560e02075f002d80154009e10a9055e82a04150a0a87055082a24151607a703d4831341812077906b581dba01b30253018480b8c10b6084d042a821640006046f060b80364032a00d705e64065610b2085504268216c04a600d9040480654000a0079078583a0c1f260d75023c80874044203b7040c8028401f6050b007183ec40773054f05b840ede185206af01dac387c17f50195842c82154109a085b01298036410120195040c80ea40f060781074181d040efa047900f281f0c207a02970118808ac076a018100c18286407fa078501e98038c1df503b583e18079410120be301d8803e418320ac702198172c07f903b183b081c0c00b600550027842a4157a0a81054282a1c15360a93054581e9c0f520c4d060481e140ef603af824b836920753081901298216c109a0855042c820241082017703e280e5c03ca007f04c481b141a3a0747066780fec08660e1f03c580f4c156a0f8706fd82b840e3e00fb03f682354074b00e501c040e5e0f8a0841040c820241aea021b011080a5c15aa007b007d81fb401060713046a80e5607020b2b0074c03a40e95019581298216c109a0855042c820240e6e0c29035781cd403e2072d039281cc408f20e1f00f28210404960ab506ba8314413821015015b806541abe03d308af80ff408b604bb02608108c162a0b2d02a780e2621620738806cc20240e4e06b703ad81d640e76075706fe81d4c08f201e500688092c1c3e084100bb835d418a209c105fd8086c056e016700ca808d400f603d308af8017c07fa045b01b5812ec09820715021182c540eaa0b2d02a781d7403e601c108a5803ac070209710011c22dc09cd000f84048000c001e05c50005803640046044d01c98016405aa081b006a803e407120395007f83b741a020dff03b640e4e08de044d074a8000c0ea20e7b018280e4c23ed039582268002c0b8a000301c483b740e56075101828321c019e081f002c81db41e7e0a2281c4c11bc089a0e9500058171410120003026483d2c0712033b01c980164103600d5007c803fc1a020e8b01e8834dc07ee07c904e640e4e089a046f02648394c0c1205fb0001839ec0d7206fd045880f4418c603f7089480fec17be05ef05e08248c07e203918294811840946045881c4c002c101203050192839ec1d160c2d002c808de10360f3f007c4008e01b2000f02fd811bc10aa02e30011822bc060e0f570282817941ac2030b018980e24032305e307b74008e05c6084d042a8215c001e00d903048002c0bfe08090001811bc04a60023030680b54057e072703a881adc0eba00cf040f8132418e60def06a9829dc0a52073b03a98181c0a2a017703e281d5c00720191019d80c2c10ce0dfd00ce8387c156a002d00e3c2b240141019180678094c05c605c502ff811bc14ba04530228802a4032203fb0256836dc07ca004d82fe8062a004702e300078002c0b8a05ff0001811bc009a072b03a88033c103e0059051180ad401fe0d0103b6811dc038e0fb7019d81dc410ca085f01858219c0626073f0011817dc143204af03bc817f401c60bbf030083c9c0e32022d846a82cf20047046f017180cec0616086502e28002c00060751002c834040eda04770404830640046007f03e18460414160a47046080dd2038f004d0007817140016000303a8801640e5600cf040f8288c01fe0d0103b6811dc0206010501108094c05c6084d03d9803640c1205ff0404811bc0606030901928071c14b9) (ReplayFast.packedGroup 3 0x4de01b20737009b837bc0f45041381718002c0b8a0003018a8219c06260c17006c811e4061e075903a381e0400b20f41040c80c461aa207348187c002c0b8a05ff04048000c08de00db00f28066400b20e5b060c81df40e8205f700cf828641a4e078480ccc1d4c0642027906ba403660016075b03cf81e0c00b200d500f28396a00db000f0001811bc1c6200d902268329c06620305073d83b741cf20199072a80b6c00d90199823c813240a02055902978149c13b2068702568314c0cfe08f7044f815142031006d806c8003c08de044d019880c141cf204790001839ec1a9a0fe3040c8032c0fc60edd01848329c1c620e5500f28104c11160887044f8226c061e0311018683b4c1cea))
def a13 : List (Nat × Nat) := [(7,0x7803841aa0b8054828013207d0388120052011), (17,0x7f03c01de0e606702bc15606e), (38,0xab037c1ac0a904c81d80b005702300a4032016), (54,0x7803841aa0b8054828013207102400a4030011), (88,0x3f41f00f007083541920b8054828013c099044021810007102680a4030011), (108,0x7e03e01e00cc060024010007c03880a4032011), (116,0x1fc0bf05b010407e036), (155,0x3f01f00f007083601aa0c906002d01520a004c824010e08003e01c40c00480148090032011), (200,0x7a03841b00d505e82d816a0b305482781320940450150052019), (202,0x5c01fa0f007083341900c2051028013c09c04001e40e407103781900a004802080c0042011), (203,0x1f00f007083601aa0c906303081800a9051028013c09c04a824811408804081f00e2048), (204,0x1f00f006b03301800b604001e40e206802000c0032011), (227,0x5a02100e804401e00e006a02400a0030010005), (278,0x3f81dc0c005b02bc1520a604f023807c02e), (283,0x60024010007d03881340820380180080022008), (294,0x8b04200a4022009), (391,0xf807803841b80d606a833016c0a9050026410007903880a4032011), (392,0x3f41f00d505482640f0034), (452,0x2fc0fe06b033816c0b404001c4082034), (456,0x3e41ec0e807083601ae0d5068831c1880b804b82500f0054), (457,0x7c83841aa0b805482801320860240100052019), (458,0x16c0b005782a814c08e02080fc06c02e), (459,0x3c01800b605a02a414c08e04001c40d004d02080e006a0290120050022008), (462,0x2f815e0aa054829811c02e), (466,0xb005782a814c08e02080fc06e02e), (468,0x7c03c01c20d806a83301920c606002d81680a9053024811c08804382000e204d02401040700350148050022008), (471,0x7f83f41c20d806a833c140060), (472,0xb803f41e00e106c03541980c2051028013c09c04001e40e407103781900a004c02080c0042011), (474,0x15f812408a0148044014009), (475,0x2d012408a01a00a4022009), (476,0x1fe0fd07a03841b809e04e024811407c), (481,0x17007e83c01c20cd06403081800a2050027813809004001e40e407103401900a004801c00c0022008), (482,0x17007802000fe0710278134060011), (483,0x4001fa0f4076037014a07c), (484,0xb605a0104072029), (485,0x2000fd07a037014a07c), (493,0x1e00e106c035418c0c206002e01520a20500278138095049022811008103e01c4090029), (506,0x4001fe0fd07c83841aa09e04e024811407c), (514,0x1fa0e106c035c1aa0a004302100fc060), (517,0x3f41c20d806a82d814009e04b8248114086042018008203f), (519,0x1e80dc06c0354186054), (520,0xff07e836817c0a304f027012408a), (521,0xf807803841aa0c9054828013209704382000f807102400a4032011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x735012982024060603090191842a4090201d700ee80bd410c6048901f081fb40f260b2b02b68121a091307c5040d820fc18960ad904fe837c41b0a00dd06824121e1ed2071f02568070c090a049d06cf841da090b0767039a81e8406ee01f307bf40bd6109a09c301fd80bd407a6048385668009a09030809014b835d208eb0f4b006d8202408de01e500c08063c14360a33057e809d6089e0bb680c7c079401b6081b041f8094c1012046f00c18063c14520309010e8088404f2033905918361410be006b011782704014a0b8f005781d0a03030181002d838da031f01e5042a8215c101201830219828a40432021d01108010c02f6072d01db801ac0f8a00ed817a8009a01b7083f040481d640ea6072700f2808bc01e201770020827040612018f0036c2c8c0ead000f8001811bc001e06030341838c4007e044d065380cc41a9a0305018483f8c1cf60edd006581314086203f70227812a41432055b02b0815a41d3a0e79072a8411403ca0b9a801fc11bc0c060e3100018216410aa085b01718294419f209ef06538353414b2030904328217c061608670129811a40ea2073f03b8801b405aa003e8036c1a0c11b6077704988156c08f204ad0629812a40cfa04f301ba8231c15fe0afb06c9400fe0ea2072b040c8030c0d0608db0404800e40eea04c302b080dd40a4e0a77045c81144014204a90081813bc16e60d84801cc030c0d2200ec8007c11bc001e006d02ff817140072044d006d81834007e0edd03bb80c1408f20c870629812a40bee043c801fc01b401b6060d0237800e4089a0e9502ff8003c0006003f023c812b407b603930165809d4081b0e550363811ac0f420bad05008362415fd0393800180e4c0eb103db816d80b141cf606b903ae822c407a20d3705d681274205e08cd0829400fe01b6003900368003c1012000303ad80b6c007d00db801c8113400da000b02e28003c0006046f006d83b740eee075101828016401aa0c8703b68396c03ca007f00cf81dd201b7046f001c811341d2a006d0007820240006004b001f811e401b6027582648067a01b7000b02e2817ec10120e55038581b1c0ed20759018283e5400b20d03039a81e041e7e0c68801fc113400160003023781d6c1e1a0e7903cf801641162030508fb80f441a6e0c630264800fc0f92112901ba80fdc07f609cd03c6801a40bde0c8e8025c1134001605c502fd817fc1012000302378182401b601e50025801641cbe0c1902fb805c407b6047904e7809d4182e03cd049a840c4081a0877075a409d61d4a046f022683a8c0bf60e8b038281dec060a03d1062f8122404e903db82e2839e4191200d88025c11bc1cf6075b018280f44190e0479022a81d4c0a16084100bb8397c00960a4c801cc01b40bfe000f04048000c08de0039030680f6c0c12047503bb81d4408f20cdb064f80b2c095a054503bc411d60c1202e30005817140006046f02648333c1e96019f057b829dc0eb60f0b03c681e0c04a60737002c80354192e081900168462a07b70039000180f6c08e30751016d81dd207b7006d001c8183405c6000b02e2817fc001e08090001811bc07b6079f03ac80cbc08f209e7002c80b2c095a0781068081e84093a00a904f68122c08c6046582f28354208c706c504268215410ae0859042d834741c3e0ab503f28035400b2079f02e281cd41032002d07f8802840bda060501878117e224209d881edc01b40072060d01718216c109a0855042b82164001605c502ff8003c1012000302378079405b602c5035b81d6c0eba047904f383a441b4a0d7104f68122c0ea6049d03aa837f41c3e0ab503f28111c005a041302f680c3c0606089701ed8116e12c608e301f18114e13b21059057f4111e1aa207268209c1f1410821015056782b34029a041f010940c3e10b6085702fd809d608aa0459049c805a60bf20444801cc01b4001605c502ff8003c101200030237800e40c12016903bb81d44196e019f002c803540bee007f060c405a60c1202e300058171410120003023781324199e0f4b00cf81d6c0f1a0783002c805a4192e0d35007f81c8418d208d501a482e840e6d019f8280836020073006d0005817140bfe000f04048000c08de003903bb81d440eea0479002c8035403ca0c19072d817dc02e2076d050c81dbc0ef20a7503b88274c0486025b0137804de1e2e0c690395400e605c6006d0005817140bfe000f04048000c08de041306aa804dc08f20435006d80794061e0039002c830640bee017100f8812bc14320cdd02498126404de078f050f81e1a0073046f0001801b40b8a02e300078104c1aaa043501878079401b60137023c8094c0bfe0809002681d5c0072019f01a680f0404b60279013a835d40ea60c17021480f341bde03df01f2812bc127e075d03aa817f40be60171021dc07cc02bd03c182f38181c0486039901e081d72009b02e3000180f84009a0c17021cc1f140ea50435842d8213410aa0857042c8002c101206c5068e81d64065e0735070f8016418d20ab501dec03fc130d030f8007801b405c6041306aa804dc08f2046f019d80c0c04a6084d042a8215c001605c502ff82024000600db00f280ef400b20e5b060c817dc02e201f102578206419ba00ff008182974085e0e8303bd8123c0f8603df073482d44061d042f823c80b8c10b60855042b8216408de03cd07a5824d422720427846681032077b01e500368036c001e02e3020983554026e0479023780cec0612025304268215410ae000b02ff82024000606b706fe8387c156a07c3002681d5c0072019f013b8096c04f20ac506ba817b40ea60ced0214837bc095e093f03ae823d42131027782f380d3408de02e3019d80c0c10aa085702ff8000c0c0e024301cc81d74077a054f083b4013603ca00db01718002c0b8a0809000180f84182e075300bb835d40432021b0013801ec0b76035504d8400e60006073b00f280b8c0bfe046f03ab80c3c0642019f001c8092c182e0429013b80f94009a04ae809bc094c0b8a05ff0001811bc026d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47b823d811bc065e0ccf03c583da40e3e0a79065a81ea40d8a0855042b821641ca60d1d070f82fec109a0ab507a581e040f8a070903b381cd410360253040480c24089e04810613828dc1a1201d700ee83d040f2600550027842a4091207ed0595807060f4201c102424128e0ba2005b07a0412360ece046f0729829e4196a07a903d382a2c15120a9d07a58036c065e0ccf03c583da40e3e06c5042a8215c10b20d1d070f82fec0f020709040d820fc10120a1b021983d0400aa048d024bc0ce4215a0867007d80fec07a60dfa8246c206c0d8a0855042b8216408de0e53068e8387c17f60f4b03c08286c08660f41002780154065e0ccf03c583da40e3e0a79065a81ea4109a0ab503e281c240ece) (ReplayFast.packedGroup 0 0x485845a80f4c0866038106fd803941b09))))
def a14 : List (Nat × Nat) := [(7,0x1c20d505c02a41400990388120052011), (28,0x1e20b405482000fa079038815c07803701a80a4048014), (31,0x3c41c20d505c02a414009904381c4090029), (37,0xf007083541920a9050026412408604001f00f207102400a4032011), (38,0xf0070835c1aa0c9054826410e08003c81c40900400148090032011), (54,0x1920c005002641280880438158080018), (109,0x3e01e00d506603241800b4050026411008704001f40e204001c00a4030011), (118,0x2200af048023c10e0500180044018008), (155,0x2800d5064030015209904001e409004101c00c0052020), (180,0x1e40da06b034c1840a904c8248052019), (192,0x78030010007d03c81c40d006102080e0060011), (199,0xf807803841aa0d106603241800b605a02c014c0a004c822010e08003e81e40e204801c00a4030011), (207,0x7e83e41d00e106c0354170078), (224,0xfe07c03c01800b404001f40f007103301900ae0500278104070037018009002800c), (314,0x1ba0d806a831c18a0a004c822010e018), (315,0xfd07083541700b7054828013c09904b021c0f207702b8100052019), (378,0x7403601aa0c906302bc14c096048022010e05002400c00480140088030010005), (391,0x6e03681b00d606a831015209904a021c052019), (457,0x7083541700a9050026410c0780240100052019), (478,0xa082400a00300100044010005), (480,0x1800b805b82a414c09f04c82580f207702b8100052019), (493,0x8003f41c20df06a83241800a904c824811008604081f00f2071), (518,0x8003f41f00e106f83541920a004c824811008603f01f00f0048), (521,0x78033012008403881a00a004f026811006002400a0044010005), (531,0x3b01b80d0066831017a04c), (535,0xfd07083541a00cd06482a413c09c04c821c0f807903a8130090035), (538,0x7c03601aa0c906002d012008804382000f007102400a4032011), (540,0xcc060010002200d), (541,0x14e06701fc0e205e028013c094046), (547,0x3f41aa0c00548264080034), (553,0x2000fd07d03981b80d506102f014407c), (557,0x8003fc1fa0dc06a832418e0c205d828813c09c049022810e07c), (559,0x8003fc1fa0f406e035413c09904a824811407c), (561,0x26810007f83e01b80da06c03581aa0b4054827813208703e01e00a004101800a4032011), (562,0x3f41aa0b50548264052019), (568,0x1f00c806002040e2048), (570,0xfc07c03c01d00e106a83241800b605a02c014c0a004c822010e08003e81e40e204801c00a4030011), (573,0x1f80f807803a01c20dd06a83241800b40580298132095044021c10007d03c01c409004101c00dc052011), (576,0x78030016808003881a009a04101e00dc06a0290120050022008), (577,0x4802100a004401800900280110070030010005), (578,0x3c01c20d506883301920c506002ec1600af053023810007d03881b00a004f026810407003701800b8022008), (579,0x10007c03c01c20dc06c03541800b4058029814009c049023811408003e81e00e206603201800ae0500278104070037018009002800c), (582,0x7e03e01e00e807083701aa0c906002e41680b0053028013208804382000fa078038818009003801b80a4030011), (587,0x66007803a01c20dc06c03541980c906002c015e0a60510280132094048022010e08003881b00a004f026812008203c01c00dc06002200e0060022008), (593,0xe106002a4100071030813408203c01b80a4022008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87905014083e0006006b03a88003c0746072b040c80e840e7e06bd01298215410ae007d040480c0c0612020f05fd8387c22ee00dd0590844ea041f03090181801ac08de00030007801f406b2036d01b480e8c04a603a1039f81d440e56081901d381dd403ca009903b6811dc10aa0857040480a5c0752093501fc8083c1d0e018300b8812bc1432076f024d832e40ef20a7504718415c01c60eff007d8142c056a0b49029d4083e00060809000780e8c00d6075103958206404a603a703ba807940742073f018480a5c08de007d01ac80db406d2009903b680dbc1ca604850107820f417c6046f023b80ea40612030303a881cac10320775042a8215c10b204a303b7829d4084207710257840f40932022b063080f0a09470d0d00f9807ec0e32049703bc40fe60ea2081903ba80604045e0a29077f8060c1432077881d4c1dd40ea2077700c0828a4036f0183050d402660ea208090420805dc0f8a0d75010c8088415aa00fb07b881fb401ca071901c08217c031e02f1019c80014060611808035c003c0746025304268215410ae085901b6811bc06de0e5301d380da406b2007d01d08202400060f4b0667801ac0132079f03a381cd40ece07090362834740eb20a7903c081e2c065e0479040c8387c196a084103e282ad417f607a9025181e9c15160a89054e806dc0672085f043380fec07f203a901e9810cc00620f8706fd81c7c096710ad007d406de0f8a0841023780c0c061201b706708362c0e3e01f300fd81e84092f047b06d2406de0eb2084d011082afc15aa00fb07b880f4c0fda00e5038f8045e1a120380804cc01ac001e036d023780dbc199e0f4b01d18094c109a0855042b821641ca603a701b480d6400fa03a104048000c03ca00db023c80264022e033905918217c062e086701fd80fe407a601830219806dc0e060761054881dec1d06072d03a081df4153a000503e18206404960c190755801540e3610ad007d8041404de0ac7005d8027c171d01b780f28094c1012084103e2835d404420225013c80524029a0de50412806dc0e4a0743040c831a4171e0ad5007d8016c00aa004f011982044091b0e1d00d9406de108207c50404807941aea022500a480534104a0de5050e8088404a607b3042a8215c036e000501db8206418d20ad5007d80154009e07df0244c03741c2901b7842081f14101201e506ba808940292014d0412837940442021b010c8094c18320d11003d801540fba005f00db82064072e0ad5007d8061c0fda0835006e8121e15da01b280dbc21040f8a080900f2835d4044a014900a68209404f2025304268215410ae0731000c83bcc1c0201b700d94045e03ca000f01b780db41e9603a301298213410aa0857042c80d6400fa03a104048000c08de030301848045c0e4a074107c9835d4000a101501cb80f4c1a110117800780c8c06120303023c8079406da046f01b78333c1e9603a301298213410aa085701d380da406c20359003e80e8410120003008b81dec1d06072d00b88001410320297068682f8c1ee601f300fd81e140a9e047b0256812160ba20f5e823dc215410ae049d023ac278c091603e581df8250a022f01e502378333c1e96025303d98215410ae0e5304048210402ee07c506ba8087404420225050e8045c000a03b7040c844ec15aa0cdf07b881fb40f8207df0704808c404660e0d041a82544029901178404807941aea021b0129801ec00be0117040c81202022f02b7013c808640f8a0177023c8213410aa0857042c830a40d5e0711070f8063c156a09b10599840540e6203d3008b82e3c0a1609d701c48153c16d901c3811082b5401f607ed01d24026608de0003000780e840746007d01ac80db406d2036f07a5801ac03ca00db023c8333c04a6084d042a8215c074e080903a681bec0d6e044703a981d540e76084100bb81f141aea021b0112809e401320339059180c2c10ce075706fe80fec169e0b8f07798387c07a60231011582ad417f6016705c38053400f600310412804fc0383006500dfc2bbc03650099840480794001e036f01b683d2c0006075306ba809e4043a03a1039d811bc0746007d01ac80da400d600db022381adc04a6084d042a8215c10b20e5301d380c0c0612113b00758387c156a0bfb080a8026407a60b4f009ec28dc0ead00eb837d829ec15760a7f0541837f41112088b03a682f6c15560f5a804cc003c0646030904048079406de036d07a58000c0ea60d75015b809e40436021903e2805dc108203a1039d811bc199e075501d1801f406b2036900358036c088e06b7037d81d3408f2025301d3801ec00be0065038a80264102e081d00c7826c41386075701f282e3c0462022b009e83a5c08660ded045e812bc0eba038100e1807cc01d6114a809ec35d4044e021903e2805dc1cbe002703ec80174222209a300df804f403de015e80c7c0bbc01d90099813c80894043a0ad5066f8029c0fda023101158026401660af3012d820ac1062083500a680f4c22be0d0901f1832ca01b70253040481d6c1e16073703c181d24000a07c3040c821041aea0481011082b54061200fb07b881fb4067200e504c581c8200d7000f01b6811bc06de0ccf07a58215410ae0859072980e9c06d20359003e80e8c074208090001820fc01b6081b023a81a2c08f205d7003581d1c0ece070903628347414f2078103c580cbc1c3e0cb507b482fec0f52071f07a081e9c00aa0a8b054482a74092e046f01978333c0f160f69038f81b1410aa0857042c8394c1a3a0e1f05fd82134156a0f4b03c081f140e6a0479040d8094c10120303018480c8c090202f500eb8077410c603e103c98121c0a9e01c08035c3d2c08de01e500c782bf414320867043180ce400d603090117803c41732078503a0809ac1281047580018003c0746007d01b680e9c06de0f4b006d8206c107e046f06678215410ae0859072980da406b203a10404811d40e8e06c5068e81e040f16032f070f83da417f6071f02518123408f60339042f80c2c10ce09ab01fd8121407f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f00fb8128e167a071880cac1dd40e7e0339018a81dc4049603170185807940ea2072b040c81d7c153e070101298216410120c19002a80654090a01010082809bc00f60261002f8027c0e3210ad005d412160ea20701042c803ec1ee210ad038c406560ea2005503ba807940e5608190129821641012103d014b808c4045603a905f1806540787) (ReplayFast.packedGroup 1 0x32b085f03ba807940ea2072b040c81cfc04a6080900ca83a1c030601710257828640ede049b03bc8038c01f60101015a801ec177e))))
def a15 : List (Nat × Nat) := [(53,0x1e00e106a83241520a004c821c10007102400a4030011), (76,0x3c01b00d506403001600a6050026411008704001c40d004d02400f00700370148090030011), (109,0x1f80f006c03541980c005b02d01600a6050026411008704001f00e206801c00a4030011), (117,0x15fc1840c0051027008003a), (139,0x7403601920c405f02c015e0aa053021c09002e), (158,0x1d00d506483101800880438158090040), (199,0x110057823c10e0500180044018008), (202,0x1f00f007083701b00cd06403081800b605a02c014c0a004f026412e094048022010e080038815c0900380148060022008), (219,0xfc07c03c01c20dc06c030014008003881800a2011), (223,0xdc03e01c80d406603201800ba05a02a010804401c), (224,0x3700f807203501900c005d02d0150084037014809c04401c), (225,0xb883001600af053023810006c02080f007003701800b804800c), (263,0x1e00e106a82a414009904a821c10007102400a4030011), (468,0x17007e03e01e00e106e03601900c005002000e206802400e0060011), (481,0x3f41c20cd050027412801c), (498,0x3fc1dc0da05d82c015e0a604f027012402e), (508,0x5c01f00f007083701b00c8060028010007d03881a009003801b80d4060011), (570,0x7f83b81c20df05802bc14c09e04e024811402e), (573,0x1fe0ee070837c1600af053027010e02e), (578,0xcc014007083701b00c806002c014c0a004c8250110087040012007803801b80c0038018), (579,0x1b80aa03e01a80c005d02d015007402e015808803800a), (580,0x16808404101f80dc04401e00e002800c004), (582,0x1b807c03001740b405401d007803800a), (587,0x1fe0fd07703841b00d505802bc14c0a004e021c0c002e), (593,0x7f03b81900c005b02c014c09e047012007c02e), (601,0x33005001c20dc06c03001600af053028814009904a022010e08002080f00700370180088038018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfb08bb8387a081b01f900f981c6408f607788205c1dd403ca000303a881cac1032073f034181ddc21b2022f08b3800e405360fa703bc8289c0ee1024f801d81a0c0c06000f01b780e9c06da007d01d180e84101200030237810c408d20f4b05d4828cc19560867019c80c24089e0a190257812a40cfa055b02768102c0e8e075903cf81e2c0f2607a105ab83614049e01f305ae4102e04a6080900f28013416ae037f040c803ec0442026f0081838e417320da901edc426c0f45037f839b80e24056a0d848026c1cec0e4e075b03ab800e6103e0038801dc003c074e036d00018013400760e4d0238801c600e206eb016d81bc200e3008f02378012c0eb2079f016f80b2c08f2040d02564012e08de02d9016d80b140eb6075d01ed836920077004d000780e9c06d2036d01ac801f4074603a104048000c08de004b001d83b740e7e072b03ba80c140fc6081900f28321c0eda084103e2835d4044202a5056a831a401f60f71051181fb400b600e5007181c640672077900e180dfc11360b41026f812440ede0da505f581ddc14360059823e830ca0077004b00268003c06de03a701b680e8c07420003023783d2c007605c500058016400e201e503a381cd40f0203d5840c83d0200e3005900058171406de036d003e820241cbe0c190745817dc1a65003b800780dbc06da0f4b00258013408de0e5301d380da400fa03a301d08202400060b0b001080ce400e20e5503a381c2c0d8e06c5068e81e0407a20ba5070f805dc0f8a112901fd82acc17f6078b001d8018c017f001300938333200e3046f000780db4000603a101d1801f406d203a701b78394c009a004b07a582c2c004203390219801c400020005025c8046c017e014b8745804661a360d36805fc206403ca08090420805dc0f8a0d7501108089404f202a5056a831a401f607c1002d80154009e0811008c802fa0237084f0126404660f82005b050e81f1415660e1f008c83b141ce9011983e082acc1c3e07df0706820440fda0f710071838241c560829041a83694093a014b00a68102c023603d5008c412e60d6203b68219c0794001e036d023782c2c06de0f4b002680e9c00fa03a304048000c086607f503f183f8c0d620c29035781cb407a20ba5070f805dc1aea112905598086408c70f8d0397410ce03ca046f000780db4000603a101d1801f406d203a701b78394c009a004b07a582c2c0042033901ac8202408660ea5074581b041be6074101e8834dc1a360e1f089480fec00c6077b003d8004c024e0df68219c079408de0e5307a582c2c0042033904048210402ee07c506ba80864043602210112801ec01720819063482b5401f6005b03e08204408c6002702198309c174a03d3073a8052401c6047d07824118e009e0055002d8202403ca0d750152809e4044a07c500bb811bc0f7200bf023c802d41cea0ec5035a83922016b07b90071802d41e4a11b502a783d8a017f081904208079410120f0d06d5837c4045e0041005ec386c13c900b98358830a40d5e0725004cc387c00c60ab28010c202408de03050184839541cea0fe30745803c403ca07e3040c835d41cf2048101108093418d200fb07b88217400b6002100728038c0e1e09f5024e836920097004d000780db408de036f072980e9c06d2036101ac80e8c1012000303a881bac1cf60759039383d2c060a03d1069b827ac03ca07e303a98307c205e112903e48210402ee0d7503aa8087404f2006b019c8432c0095006b810c81f8c0d6e06fd035c81bac1012006b05fd8387c1bfa00eb044e8226c226e0381038a401ae0d6e06b9037583e1c004e0715000b8004c07020ab3044e83aba009b000f01b6811bc06de0e5301d380e8c10120003042c8215c10aa084d012980134011e0e4d004c80b7c059602db03d081dd40f3e0735036283474065e0def06d28127408f20e1f03c08124409160ab505fd81f1400d600b9019c80c3c005a046301e982b220173000f01d380134013202db03ba811bc05be000307268023c0f3e04790254810cc059607a106f781e040f8a084103628215410ae085901b680dbc1ca60d1d070f82fec109a0ab506d28122c1ae2078b01d181cd41032049d019781c240ece03a103a38094c06d20359003e8202410be0317043380fec07a604b9021a8084c00de01d700ee80664006204bf006f80d3c017e00ff00a782b74017200bd04a381fac1096004f07a6412fe0e3e0b2b045e822d4097b0c67044b40666159a01990570410d603f601f9021a81c7a09730219056a80666069e07ed08a0401ae08f20e4d00478215410ae08590237801aa0133000f01d38000c009a0e4d004780e8c04a6084d042a8215c06da046f01b78394c06d20359040481d440d6e0759039381d6c1e960ccf00f280b64058a0e91023c81d4c0eaa04ad025481d740922048b0219812741bfa0e1f055a82fec013201990187800b407a6041280ccc1adc109a0855042b812741bfa0e1f055a81d4408660f4b03a981f141082046f066781d540672085f043380fec07a6041300188116c04260219011280664139a002700a480534102e07d9025bc20942221045b80fd807e40e2a04358595811ec1176020f845e8315203330219056a80d3c032f07ed00cac2cac0e290099823783934011e075b023c81d6405b204ad016281d74093a048b03a88215410ae08590035c0c0c032e045b044b40136001e036f01d380db400fa03a301d0820240006046f0035817fc0b8a000b0026801640132073f039581dd410320cd300f283d0404de0c1903b683e3c0bee0171023b81dc4095e048f03b74026600b2000b0404811bc086a0f4b06678079418320e5f0747401360746025301b780e9c06da03a104048000c0ea2075907a580794009a01988035c003c0746025301b6811bc06de0e5301d380da406b2007d01d0820240006006b03af81d44153e073f039581dd4103201e5004c81db408ee020f019c8217c06160ee500ca80014230207cf05058121411da022101d4406560672031503b880c2c0329) (ReplayFast.packedGroup 3 0x403036d0237800ec0c060b0b01b78394c074e0359003e80e8c0742080900018093c0ea2073f039581dd4103201e5010080ce4062a085f03b8810cc171e0eff013781de401f60f71031782ebc0e3104338341819dc0d1e022f03bb8156c08f204ad04ec8115c11ee093d033981112081b077503a882e3c1dfe026f056b81de41ee207ed082440806001e03a7012781dd403ca03a30129800ec0d0603a10184808040eda0fcf02a98156c22e10201800182024001e03a3003e80db408de003b030182c2c049e03a1039f80e9c0eea01e5018180c2408660253034180da406b2084106d48102c0402055b023c812b418a6040d03b7410ce0ea2072b040c81af404a60855010e80a5c2276))
def a16 : List (Nat × Nat) := [(16,0xf807803841aa0cc061030016c0b40580280132095049021810007102080e0052011), (28,0xf105a02a410007d03c81c40ae03701a80a4048014), (29,0x1e00e106a82a41400990388120052011), (37,0x4001c20d506483001520a004c824811008604081f00f2071), (38,0x1f80f106b030016c0b405482000f207102000a4048014), (44,0x2f80fc07083741aa08003e81e40d8035), (53,0x17107803081800b005502981380970480218100071036014009e04001a80a402200c), (56,0x2000f807083541920c0054828013208804302040e2048), (76,0x2bf024811408601b80a404e00a), (90,0x7e83841b80d806102d81600a6050026412e092043018008203f01b809c02200f), (92,0x2d816809204300d0052027), (94,0x2f00f806c02000f207403401800b405902a012007403800f007003000a), (95,0x63824010c05002780c004c0160088030010007), (140,0x6a83241520990440214098006), (141,0x4580a4022009), (165,0xd506603241520990440218098006), (202,0x7f83001600aa053023808002e), (203,0x7f83001600a6047010005c02b), (204,0x7f83e01600a60480238108078036014009e04401e00c00480140088030010005), (256,0x7083541720a9050026410e0800388120052011), (263,0x3841b80d505e02ac13a099), (447,0x1fc0fc06b03381800b605a02000e204101f00e0068030), (490,0x300120080038813408203701a8080022008), (493,0x1fc0fc06701f00e206f), (517,0x1f80f807883841aa0c805b02d01520a004c82000e206c02400a4048014), (518,0x1f00c806002c014c08e04001d00d806802b812007803801b80c004800c), (538,0x3fc1f00e106f83701aa0b0053026411c08703c01c40de04f), (557,0x3fc1c20df06e03541800b0053026411c08703881bc09e040), (561,0x44019c0b404801400680300088030010007), (603,0x2800c005d025810007402100f007003000a), (604,0x16809201a00a4022009), (606,0x1fa0da06a82e814009e04c824811808a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b04e980abc07420369019581cfc08aa005f007180f5c0e320b15059e83294082a0d2c8157c11dc08de0335018482b1c07b2098d08608230c17bd01c183ba81cac0fca02e30117800ec014a026101d0802cc0e7d018983ba82024067e033d08c081f940006075101a281cac18d201010065801ec06aa076d023b8040c04de02b501718216c10aa0857042c811bc06de036b0531800ec0eee0eef03bc8027c1386091901f38132c16520771047e8245414e6024305f2824fc119a025b017281004194a09a5015782e3c16ee018902224027e0eea026f008282134063e0315018b80c4c0ee2073f082b82e3c1de600e3011a802ec08aa009f0038c0f64158d003b83ba81cac045e004305c7841740ee1001f81718213410aa0857000780cfc067a034101a2820240006046f000f819dc0c0606830262810c408d20ba907a5828cc1956086701f18193c079e0b930129800ec03820c6901db830a40d5e072d00388131c1c3e07c5003e82ad407fb0335018482b3203830809007f8070400f204c680e0c213410aa085704048088401fe01510263800141d0611690420805dc0f8a013f878d836a200e3085b042a8215c10b2080901db8131c046e00ff04988156c08f20b150640803e2007702e3023782e4c04a6084d042a8215c067a034101a2820240006074d037d81adc1bfa075303aa81d5c0e4e0e1f0420805dc0f8a0ab505fd8300c1a72008101328053c159a047d03eb8053406120825009f80cd40742007d01d381cec0eb2024b00f28098400f6022f0118808ac0381001f81718003c067a034101a2820240006046f001d80e9c09920f4b0667801c4033e001f01fe801dc00f204c7007f831a401f2023703fe822bc12d504c784268215410ae0d010360837cc1d06077b070f8130e0f860cc0811bc1cdc046e072c825fc03fc01f103fd800f811bc0006000f01a280d04067a003b0171813241e960ccf003880e9c10b60855042b82164101203fd06348128c115e0af706b18129c11820afd043482f7a09470855042b80edc1cbe072c800fc11bc007603a702648000c001e034501a080cf405c60f4b0667801c4033e084d042a8215c067e0809035b837f40ea6075500dd81d6c1c3e084100bb81f141cae0079055a81c541dae08d501a48328404320ba1045c8362c0e4e01fb00f980df40eba0863042f831cc033a001f08ad401c6074e02e3040480794037600d701fe831a401f2007103fe822bc1b2103fd84268215410ae08090110803fc1aea06c106f983a0c0ef60e1f000280f4e02e20c0280ddc215410ae06b706fe81d4c1c3e0bfb072f400ee05c6085b04268215410ae0859000780d14101200030237800ec0d8a0d1d03ac80cbc1c3e0ab505fd81f0c1dae0219007f831a40e6a0d5103cf8206c14520077007c400ee05c6084d042a8215c001e034101a2820240006046f00f2800ec07a603fd00c383a0c094607e506a88179419ba0b9100dd4061e060e02e302378061a094700d700f28213410aa0857040483a0c0f0607e5000281f0c107e081b063d838dc15b202210080803fc02e207ed010a801ec0ef6008701aa8333c1cd2071b01b5810ce09c2037c81fec035c03ca080900bb835d41cbe0e3701108001418d20d51078540f4e060e02e3042a8215c001e033d01a080d140006046f035b837f41c3e0bfb072f81d4c030f0c17023b810a4079a086701f0824fc172605fb01878011e11f20458801dc079405c6000f019f80cf40682034504048000c08de0253001d8035c00e20cdd01108040404de00ff0081835d408660187002380e84069a0313019a8002c21960c1900b880f4c182e042f043182e3c1e1103d3842d8213410aa0857042c83a0c0ef6036d83e1839a418e9004780018003c068a03410171800ec030e080900f2811bc01ae0071066e8040401fe01030110835d408660819012980cfc067a04a300dd8305c1e96042f043380dbc01420b7b002380cd203770479007f809bc020a0101006b80b8c109a0855042b811bc0d820df3074180db40e8201bb070f800140f860317043382e3c04960b4f06608273407fa077b01e983bbc158e0785004f835020947080900f28003c068a003b0001811bc068202e3006b801c419ba022106ba803fc04de01010129808bc1c6e0b8f00b8806ec182e029f84348080610c60f0880ddc0b8c06da01a7818a81df2030f080900f2811bc01ae0071066e808841aea029f0081803fc04de0819012980804107e018101178432c17320fa706198301c16f60b8f00c381f5c034e01b580dd806d208670819006b8094c05c6084d042a8215c067e033d01a080d14063e0309002183fdc0402042f0360837cc1d06036d070f800140f86034d0660800ac1d72077a8217c10a4085d036d84268215410ae06c106f983a0c0e820e1f000281f0c1982007b03bd80d5400be0de1038d4080610b60855042b821640f060f0b077681b24182e000503e18387c07be0cc103c6401c610aa08570404807c4076e0c18801dc079405c60855042b8003c067e033d01a080d1410120003035b81c9c1bfa00d1070f82fec1cbe0753060b810a407c203df03ab81d5402e20c03010c8099414520b8f021781d6a001f000302378003c06da03a701b7800ec0c0606830100815a408e204310234801c4146602a7813a812a20403000f01b6811bc0076060305858174c0d0603a701b480d6400fa03a301d08202400060201021983b740ea2073f039581dd4060a07e300f28321c0672076d02f082104054e077702ad811e418a604a9025683d8c0ede04ef033e8227c0ef20f3d01228038c166a04a28153c1d440e56081903ba81cfc08de022f077f81de40aa60f6307d380a9c053e029b022bc0984089f0ba3007d410ce0402000f01b6811bc00760603058581a0c06de03a701d180e8410120003021883d2c07ee064f01e8839ec1caa0e7507f183a2c03ca08190420805dc0f8a024f023c811f41cf2014901178285a049f0e7b040c8286409520e9d02ad83bfc045e0e788100c0804001d) (ReplayFast.packedGroup 3 0x6a70353075e81c6419e2049b024782efc0ee1036b823b81f94079e0bdf04628230c055e036b04c640f3e0fca08cb086080abc06d705ed073540cae062a0317018981dc418de073e804fc1db408ee000303a880d141012072b063480404103200cb019f80cf4230207e50171811bc00f60355004f80e9c1e5e0cf700e081ddc0ab20cdb06c38378c118e0cd701ba407060ea2083f07178070404b708d5038c4070604420ad9010a806260fda02e4804fc2024067e033d08c081f940006075101a281cac18d201010065801ec06aa076d023b8040c04de081901718216c109a0855042b8216408de077500c4807040eee0935077781de4013e09c301f380fa40ee20b8f0121808cc046a))
def a17 : List (Nat × Nat) := [(7,0xe106a82a41400990388120052011), (15,0x3841aa0c9054826410e0800388120052011), (29,0x17809a03e01aa0c805c02d013208804382000fa06802400e0052005), (35,0x6e036c1b00d50658310128054), (56,0x2820d5066831410802400a0030010005), (79,0xf007083541a00cf06402d01520a104c823810e08003881a00c004c02400a4018008), (159,0x1700a6044019809004001c40d8068028013c09a044018008002200c), (195,0x3841aa0cd06482d41520990438130090029), (196,0xc8058029811c07f03881bc09002b), (211,0x19809904b821c0ac04c), (218,0xac83700c005d02d015009801c), (221,0xf0066030013c09004382000e206802000a4040011), (224,0x2820f006403001520a604702000fe07d03881a009003c018009004000c), (256,0x64831c14c099044021c0ac04e), (283,0x1f80cc06002d012008003881040700340180080022008), (295,0xf807883841b80d8068030014008604202000f206803000dc06a030), (301,0xc805882a409002e), (335,0x32418e099044021c0ac04e), (339,0x10007083601aa0d00638314140099044021c0c0018), (343,0xa083b01d00e106a833c19a0c205c02a414c0a204c825812408a044021009802400c0030010005), (405,0x26c0c804c825c10e07f0240104070026), (425,0x2fc0fe07803841a00cf066832018c0ae054829c11c08704202000fe0710370138090041), (437,0x5041d00e106a833c19a0c205c02a414c0a204c825812408a04402100980350148030010005), (438,0x88033c1920c205b8298144099049022810e0300100044010005), (489,0x155022009004501c409e0300100044014008), (510,0x2220d806a82e0132096044021008802400c0030010005), (535,0x7e83841aa0cd06482a413c09c04c821c0f807903a8130090035), (537,0x6782c015e0aa05302380de02e), (551,0x28013406002d010007703a010407803801b80d4060024), (555,0x1780a004d01f00c005a02000f2074034010407803801b80d4060024), (593,0x78033016809004382000e206801a00a4040011), (607,0x88830010004101e00e0060020), (609,0x1550220090045013c0600200088028010005), (611,0x2200ce066024010e0710180080022008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75d007cc134c08f50025800181adc10aa0857000780cf41bfa0e1f05fd80d140682075306808086402ee084100008007c1012046f0109807fc0eba0025003e8030c01a2073b03ac8132418e50025800181d4c02ee0841040481adc10aa0857000780cf41bfa0e1f05fd80d1406820d01010c8084c01020001000f82134156a07c303f280ba4067e046f003d80d54004a03a702648333c0eaa0d5900fd81c5411aa0ca1045c80df410c6085f00ce80bd41fe20cd48012c1d4c02ee0841010c8084c03fe075d02ab8053c015206b704268215410ae0dfd070f82ad40f8606fb042d81d64011e02d903ad811e412c609d90285813f4004a0ccf03aa8356403de01fb038a8235408f6054d01df8225c0fa600d503fe82bfc125a0a2d05b38320c1a1100d580a7802a415ba00a10052831640fda07b700188204c090e0148803ac232c00c308c7029e4009610aa085704b18276410b60859025d838a418fe04dd029e81ff411c60c5700508225c080e07b700a64007e0e4e044701d181d6c011e02d701668004e09920af68000c003c067e033d01a080d141012000302378007c089a0001076e81afc0d7a06ef03a880c141f8e0c87070f81db417f60d01007f831a40e560d5101d181ddc103600f907a08035401ae0077039f80cd40eea0e5f02b082f4a0003001f02268003c0682034504048000c0026002501d180c1c00020077003c8079400fe0f4b00308188c18d200ff068081e041d160505057b80f44094a0c3e8030c0c1c074608af06a88002c01f200ff068081e041d16050507b64002e0ffa081b06b181e7a00030025018380e8c0026001f02268003c068a08090001811bc0016062302f28189c18d2033505b58018404420001008d805441d46011900a582174182e0477021480f341222093f022c8188408c208f902224002e004a03a304578004c003e044d000780cf40682034504048000c08de0d5100938002c00020075008d82dac1e1a081b007c8088402a20ea3008c8052c170a085d023b80f341e960cbd05c5822a4115604c5046782334131a008a80a8c35d41a1608db02188394c174203f70454828e2024f002506a880e8c115e0013000f81134001e034101a2820240006046f00938372c1c4a047701e683d2c1cf204c502648397c1d420ea5006b838dc170a017105c583ad4119e11a48093c00941aa203a300098007c089a000f01a080d141012000302378049c0c0604c5021882dac07ee03d10745839e41a02081b007f83d0401f20e75006b836fc1ca9012786a880e8c115e044d04048397c1d16078301e8834dc119a0db906b181e0401ae0e37063d8060c02e2026f03bd82e3c161e077c8012c004c003e044d000780d04068a08090001811bc004a0077003c8079400fe0f4b0082831a401fe0d01074580f441a6e011901fb81f2403060e8c8082c0d04068a046f011b81cd4074e019e8012c004c003e044d000780d04068a08090001811bc020a04c5021883d2c07ee064f01e883ce41fc60e8b03f18206418d2084100bb81f14044200ff00a88379415b2014907468085c004a0ed700a681f7c1062000503358209402ae0f288082c004c003e044d000780cfc067a034101a2820240006046f003781f8c01960819063480884056a026f0081835d41d460ea500308002c00020005008c83ce41d160b85060b811dc085203cd07a5832f4127e036f01af8132416d60ea1042e822ac0f6a06a507058022c161e0401020a8105c1da60e99080682e3c0fa2022f0115808cc046a0f0d022a824d411c60309059283294014e0e9d04d28380c03ea0bfc8045c3ad402e20f3d06868403c17c5006184048004c0006000f01a2831a404420d750752811bc003e044d0751803fc04de0101006581f8c06820c19003d8060c02e20069004583a2c170a0eb5060b811dc079a0f4b065e82c3c17ca093f01b7813241da60401020a8105c1d420b8f0806808bc04660235002f801841e1a1109022a839d41a2a0e99018f80e7c119a08df06524022e1a6e07c9068d800ae0f72002a8037c1ba41fc606b101db80c141cbe0c8703964004e003e044d000780cf40682034504048000c08de06eb073d81ae40d6e0dfd018280f441a6e0e1f064381f2415660bfb03a98210402ee0d01010c8342c225203f701fd81d5408620e57079e8004c024e0e5f010881c5400de01e500fd8345c15a20759039d83c1c074e0037801b80cd2003f000f019f80cf4068a08090001811bc05c6001f03a8846040fca07c300458236c0c06009f0395835440746030705c882e4c0eee0dcd039f8219410be0317041f8206c0ee200c706ae82e8413a20ad90082801fc09d60775020681fb416e6024b05c4802ee0c3600ba804fc236c10ae033d019f845cc1c3e118103e1800140fca0751035e821540682034504048032c10320c690080803fc19820ed7001581dbc041a020902e1801ec15b20355004ec02140fda0b5f038c4022e001e033f019e8007c230207c300028000c0ea202e3042a8215c068203450404811bc013e08af01d180c1c0116007700378079400fe077506c182bdc1942050503bb81544094e0719041f8206c19ee0e5700fa83b8c079e076f00bb804140eda032b05c98179419260d628045c027c10ae000f019e80cfc003e1173070f846040f86000503f28000c0ea206bd017182154068203450404811bc1cbe076d004e820fc103603cf0110803fc15b202150660800ac0fda008b03b781c641cd203e3846a80f5e0692043281e7c1d4401f20d5d006a82e440e7d009d818380e8c115e02e3042b8216408de077707ba814241aa208eb049a827c40bca009d05c88264a06a70751041f8206c15b201c103f6802140ef207190101c23541655009f842b8003c067a033f000f845cc1c3e118103e18001400060751035e80b8c10b6084d042a82164068203450404811bc0e5600cb063480ad4020a00ff0680833041dae076d03b783a1c0306047707348027c00de01e5003f8080c0eea03a70797833dc0656036b043480d2406a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe4d016c80b140eb6075d0012c3d2411c60ef0800ac000c0d6e084d042a8215c001e033d06fe8387c156a07c303f282fec05d20001019f80d04068a046f03a98210402ee0d0100b18053c004a08db030181a0c098a0431023482ea40ca20569010280fdc10d2086703aa8193c02920acd023e80c241d7e0335033e80e9c16ca0759000a80b140e2a) (ReplayFast.packedGroup 1 0x2a307150650828b409920ea68093c216c10aa0857042c80ba4182e042907a582464098a04c9026081d64011e))))
def a18 : List (Nat × Nat) := [(0,0xe106a82a41320800388120052011), (5,0xfc06a82d414809903c010407a034), (9,0x10007c83841aa0c905c02d4152078), (10,0x1c20d506603241680a904c821c0e20680240100052011), (15,0x1c20d5064830015209904081c4080034), (18,0x2000ff07e83981c80e106a834019a0c2051027813809904902280f8060), (21,0x11004800c004e0200088030010007), (27,0xd805c026412c09404400dc02e007), (48,0x4001fa0fa076037014a07c), (55,0x3c01aa0b4054826412008804302000e206801a00a4040011), (58,0x2000fd07d037014a07c), (69,0x2e00f006702c01540a604f024010c08404001c40d0011), (78,0x1e20cf06402c014c08e02400ac04e00f), (79,0x1e20e106403001520a104c821c10007102400d4052011), (93,0x9b03c416c0b305481d80e203e01c00dc052016), (106,0x2220dc06602d00f807403601a80c005a028013407803801a80c005c0240110030014005), (124,0x1fe0f1070837c1600af053027010e02e), (130,0x1d00e106a83301800b4054828413208003c01c408203801a00c0022008), (147,0x1c20d506683241800a904f027013208704081c4090040), (168,0x2000f007703841aa0c906002e016a0a9053029011c088043820408002e), (257,0x3fc15e0aa054829811c02e), (425,0x2820f006403001520a604702000fa0710340120060027012008001e00c), (491,0xcf05802bc1540a9047021c0de02e), (497,0x6782bc1540a9047021c0de02e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5019e837f41c3e0bf7019f80d14003e0d95039d8030c103e0503053b8187c0fc6074f03a681734001a07530789802040152007b066f801940f6e0ae701044035605d2046f06b880cc4194e075502288219410be01f902568116c009708d5038a400c60002000503348000c0dd602e903ac8023c024a0031073d8012c1a6e0bad019e80352024b000303ac80b140eba008f03ad819a40cba046f032a810a4079a093504f383cb41a2a00d5819f8233400490031842681ecc00060005004781d6c08f20759016281d74003e00d100008187c0fc6066903a781adc0dfa06fb03a681ae40dd605cd032c819740be2066100be8003403ce080903a9821040f8a012501a280cf4067e0f1306fe8258c04320081009c8053c1c3e09d90109801ec17ee050b027e8197c06aa010b0566834e4029a0031032982094105e01b300dc8050c1d360155038a80354026a08d5023d831f40ffa019b001281d5c0a3a0c7e8092c1d4c109a07b3023c81d640d6e06b9037580ba402fa046f0528828641ae204ad04f681cec07e60755024e81d5c023a0dfd00cd8092c1c3e0bf700858104c026a030901388115401c3050b012e40016000205f101748198402fa01e704048000c08de000501d3813240cca019f03ad828a4043200a1073d80c14190e0331078981d4a014304c901d3817c405d2000302378028408ee0655021480f34197a03ff0434834a401bb08cb064240286109a0219035b81ae40dd6000d023781d4c1c5a0dd301988329c04a6030901858059c1bfa006b808583a02000b000303a7800040b9a05f101748198402fa000d00f38202408de07590002839ec1162030501e8834dc13d60c630643840bc0f9207530420803dc1cbe027901a282c6c06620339039d80e8c00fa035901b78330c0e4e006b003cc1d5c00e7075502118003e07ba03fe8002c000c0eb20001032e817c405d2066100be8079c08de000503a9811dc0852000f018580cf406660a5106f78286c139e007d039d81d740926049903ab81d5403360ef68007c000c000a075301e6810a408ee07b3035b81ae40dd6000102e6819740cc2046f06fe8387c17ee07c300078345410f20005000181d4c079a04290237800040cc2065d02e6811dc0d7207b3035b81bac1bfa0e1f05fb81f0c001e0d150464823340eb204470068819641ea2066703f2832f405d2017d00068079c1012007301a283b5c12f60dd90040809940ff2007b01aa801e407fe037501f080e8400ff0757066181cea00f307590223803440d7207b3035b81bac1bfa0e1f05fb81f940e9e06fd017480dbc22720b8f0050801de20ba07568039c00140006075301e6810a408de00010330819740b9a0477035c81ecc0d6e06eb06fe8387c17ee07c3000783454119a065907a88111c0cce093f03ac81d3c0dfa05f10174805f403ce0a5106f78273c0e76075d047a801cc07fe03e101ef8426200e7024501748202406de1139019880c242279000f80be8286c0eb60345041f825ea000b000303ac800040b9a05f101748198402fa000d00f38202408de07c5007b8397c0432027901a28009c14a205bf039d803241986075707f980d641361000180018003c067a033f0000800140d7e06ef03a8811c405aa02e1016581ddc07ea07788002c0004001e033f019e80d04068a08090001811bc05d20005003b801e403ca0073003f8082c040e01d700ee8394c1e960a11010480b5405c202cb006e80814074e01250687403760002000304048003c068a0341019e80cfc000a0077003c8079400e6007f01038075c03ba02e902378394c1e96020b050880824059602df017080b5410b20857042a81ecc199e04c7007f802a4029e014901d382bdc14ee0cf700cf831cc024e0783038681b241e16078d03a482064128e07c5066f8037401c200a503db800c40137009b07a640526029e00a9007f81e040e1206c5068e829e40f3e07a103e28387c196a047904b182fdc0f5209d902848142c024e081904a382b74014207b7001880524029a10a90412820d41d6200d48104c11bc0df606fd000f81d640ea610ab01d38159415ee0527029481f141a020a7f00cf829dc0a0600a9054181d6c154a02bf040f82a6c0eba0add0052828841b2a0b43040981e940e76082b004d82f840f5207a7054582a24153a0aa9055382254150a0a9505408033e0f9607cd08924001605d20001000780cfc067a046f00028033c05aa02e1016580b6c040a03a702648343c1ca6012580cf839e40f4603d106e281454225203fb01f881e54024a078c8102c3a840de206c7023581e7c0f420bad08294033e000a02e900008003c067e033d01a080d1410120003023781bac1cf606b9035b837f4003e08b1018280f441a6e0bad06318321c1c3e07e3046681d4c17f60d0100408009409920d29089480fec00d20923003d82de4019e00c3066c81cea004b06b9037581d64011e02dd016281d6c15fe001584b181d72000b0001000780cfc067a0859042b8215410b60015016a80b8405be02cb016d80094000a03a3000981e7c0f4201ff823c8060e0a120b708012c0ba4182e042907a582464099204c103cf800940f410151847183d22000b0015000780cf4067e0857042a8000405aa02e1016580b6c024e081900658094c05be085b042c80ba40682034504048000c08de015101d38132419ee0ccf00cf829dc18e60783078583bb40d92078d03a481f14000a0e1f0660805de010200ff0054801ec128e017180568029202a30857042a8049c103200cb01298216c109a0859040481e04065e07090362834740f3e07a1042081f141c3e047904b182ad417f609d906808142c010200ff00548053c15ba00a1003d8251c010607b700a480534104a0835006a4049e0e6e073901fa81cd2002b084d042a8215c05d20001000780cfc067a034101a2820240006046f035b837f41c3e0ab505fd81f94003e012703a980054108201770680822bc074605e50313818a40432008105c882e4c0426073b04328217c0c4a00c3003d8017c02a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa101098197c01aa0345019e80cfc1bfa0c8b070f82fdc024a105103e1811dc0caa042901e683cbc1c8e008100b182b74197a04b101ff83d240eaa0653003d8021c0cb601290434837a402b90125800181ae40f6606b70375800040be2065d0002819a4006203a70237819940992052700cf81d6c057e075d00be8079c107e08090330802840426) (ReplayFast.packedGroup 1 0x21e0a4e0503037e82d0c135e081f041f81f8c0d6e06b90375817340cba05f101748198402fa000d00f3820240f66))))
def a19 : List (Nat × Nat) := [(0,0x7083541520990388120052011), (2,0x1c20d506482a41320800388100052011), (7,0x7403601ae0d00678324188088), (10,0xfd07d830013c09c04902280fc040), (18,0x1f00ec06a830017809e04e02040e2040), (24,0x1f00e106a83241520990388100052011), (37,0xc005882a408002e), (53,0x2bf0248114084026812408a00a), (57,0x1d00e106c035c1920c4060022009c040), (59,0x3541800b804c822010e05602000d402a005), (60,0x1d00e106c03241880c0044015809c040), (63,0x5e01f00d606002d81000790340124080038), (67,0x8003fc1f20f707403841b00d506483081800b8054826410e07d03c01c409204001c00d4052011), (77,0x53019806c03301900a004f026811008403a01b80d406602200f007001800a), (103,0xba40a204f02700b6022), (110,0x1b80d0066831014a04c), (112,0x2f00fd07c03d41aa07903b01a00b0038), (147,0x8003841aa0b404f027012408a03f01f00f0034), (168,0x10007f83f41c20d506802f413c09c04c8248114060), (184,0x2680b403a00fc07803801b80d404e024), (187,0x4441800b403a01a008203c01c00dc06a0300148090040008), (193,0x4001fe0fd06e035416a09e04e024811407c), (255,0x4001fe0fd070835416a09e04e024811407c), (258,0x10007c035419209e04e026411008603f01f00f0048)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff0054827640a12050b039a8032c10320947003d802940c560355030c802b40e8e03a10031c0c4c073d0021842a81ecc000a001f016d81b1410ae085b042c834741c3e0bf703f280b540f3e0479016581e84109a00010334817340cb2065d0330805f4001a01e70404811bc095209e706b8827b41b4a03f303c081e2c0916010b020980c2408b20455032b8350a003f00050000817340be202e903308003403ce000302378007c004203a702648199400c6034504f08397c019600c70037822bc060e050506df826040e82098f073a4018e08de002101d3800040cca04c900cf80ba40be20b6b000f800140cc2017d00068079c1012000306e980cc4194e03050184839e41fc6083f051481f8c0196021b0160801ec08ee06550214832f400d20ea50537834a4114e085c8010c007c000a000102e680ba40cc2000d00f38000c0042034504f08397c01ae0ea1064481e020043001f0002800040cb2065d02f880ba40cc201e70001811bc16160021023b81954085203cd06f7832f41d4a0a1b0257829bc127e0935068a8196c11ea0653045e821dc1d420f0f074e8073c01ae08a90204829d4083604190769840340336024300fa82c22004302e90000817c402aa046f05858007c000a00030010839540f02073501828318c01960331058d80d640112008c8010c0ba4000205f100aa811bc1616001f0002819640cc2000d00f382024000600d700a7811e4016203a101ac80da4036607e3040c802240ec6014b074581d04004203d100318115400f6050b00558040404ce04568057c02bc01f500898002820640fc604790174800040be20155023782c2c003e05cd032e8198402fa000d00f3820240006084103e2803dc1ad20ad5010c8086c0c5607ed0013801ec0b7e008901cb80e04061207170389802d4067101b38174817c4161605cd0330805f4001a01e7040483f8c0d6200b90396830a40d5e072503d880c1413d607c5007b8387c06720219010f82fdc0bba0027073783c440b7e0163838880576165607388058c0ba4000205f100aa8007c000a066100068079c10120003023780cc4194e0305018483a2c1fc600f7005881f8c1032030d014b839d202ab03a306a64053e0cc2017d00f38423c043600d70174817c41616000d0404804940742035901b4802340296072d03a0805360fc601498031801ea011b066100be8079c211e02a50112808840436021902e68003410120c19002780154108207c5050e8009c0f7e05bf00a481f8c1032007b06b482b540fba07b90315802340fda0811078680e041bea07b107654052605d2080907f181cdc0e4a09eb040d8361402f60f71031580e02024b03310182839e4012a0fe2800fc0014000205cd032c8198402fa000d00f3820240006046f000f80e9c0992066500cf80494068a09e100658050c08ee09910614843340e6d0143842b805f4211e021908444049608de001f01d3800040cca04c900cf800140be202e90330805f4001a01e70001829441ba60331065380c2410ca085f04338030c085200d581e680ffa018703c90129820240106108f006181e0c0e82072d040d80a5a0187084101108086c1012007b01cb81cdc0e4a081b00bd8017c014308d500e14007e000a000102e6817c405d2066100068079c0006046f000f80d1413c200d700658031c179d001f80008007c08ee0429032a80f34127e0653065e8216c10aa000502e6819640cba05f101748198402fa000d00f3820240006046f0528837bc143604af033383d441a2a065b047a823340f9208bd0464821e40142035901b780ffc10c603e101ef8102409420929049382294194a0b5701c18142c0186078b075581c7a018701e704048035c1b1e019b03a181cc40f2e0819077f4028611ea085b042a8215c10b202e907f98329c0222030b025d8130409420b150201800c616520ca4800fc0014000205cd03308003403ce0003000f80d1413c20e5f006b81e02003f0083042d81ecc10aa0857042c80014000205cd02f880ba40cc2017d00068079c10120003023782944003e06c5068e81e040e8e0e1f0420803dc018e0bf7010c8086c04f207e50013801ec0b7e0355002f800c41362071f01d180da401de081900e14007e05d2000102f8811bc14a2008304268215410ae000502e68198402fa000d00f382024000600d7060c8007c01420e8303a081f94018603a301ac80da40e5a0819006a82f8c0cbe0125066181df4164609b10184816fc004e01358040803fc015202928094c08ac1b35012582e68003404ca026f0013803ec1ee205bf031580dec0e3500d5839682064109a0857042a83a0c0fca00d7013c80a5c19860309059181df20187084d042b821541d0607e5006b8216c10b208090237835cc1a9a0ff3052c8329c0612072d03be80c2c1032103d014b808c4045603b105f140286000a00d70174800040be2046f0528817340cc2017d00068079c101200030420803dc0432021b0110809e4004e05bf001880e8c06b203690129826c400f600ef040c803ec15aa062b004681fb40702071d066181c4a0063000103308202403ce00f7013c81734000a000d0001805f4183202e902f8811bc14a20d7306a683fcc194e03090129803bc10ca0396800fc001401ae02e90000817c408de0a510041821340cc2017d00068079c211e0279000f81e0c1e16074903f28042c1986101505d581e52003f027901108001401ae02e90000817c408de0a510330805f403ce08090001820fc10360d85000f80e8c06b2036900184020e109a0855042b81f0c0f8a0e828018c003404360253003d818ac04f2021902e680ba4004e05bf04d882b5401de008303f6808bc07020b8f038e4007e03ce046f06a683fcc012a00ee8002c00040be202e90001811bc0dd600050334800c4074e04c903328067c0a52075b015f81d741b2a0515039d8007c1cf60305019880cd4067a0087878380c72003f000300028007c006204c900008199408de03a700cf81d6c057e075d06ca81cec01860669029481d3c010d) (ReplayFast.packedGroup 2 0x2101d3813240026019f053b8094c0e6e0f0b03d18032c103207c306ca81d2400d2034500bb83b5a00d3017d0237835c41bde033103c681e0c0612010b02094008610b607b3042a8215c10b20005000f80b6c059602d50000819a402fa000d00f3820240006079f03d081b141a3a0479070f82fdc0fca07c3001080d14067a033f076b8258c0102))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbad022a81164119a04fd032b814f40a620533022283a6413d9002180028007c05b602cb016a800040cd205cd032e817c405d2066100be8003403ce08090001811bc109a) (ReplayFast.packedGroup 0 0x69818280f441a6e))))
def a20 : List (Nat × Nat) := [(2,0xe106a83241520990388100052011), (15,0xe106a832415209904001c4052011), (16,0xe106a832415209904381c4052011), (24,0x1fa0fa07503981aa0cd06102f014407c), (49,0x5f02e016e0b2053026410e036), (52,0x8003fc1fa0e106e03601aa0c906102a4132092045022010a07c0300150092029), (65,0x66021c02200d), (67,0x1ac0c005b02781320970490218080037), (80,0xb8830015e0a9053023810006c02080f007003701800b804800c), (87,0x2800c004001dc08203c01c00dc066030), (97,0x3f01e00cc06002d81680a9053023810e08003881a00a00410148050022008), (106,0x7403601aa0d0066832418c088), (146,0x1f80f807803601aa0b805a028013208804302000f20710340140052018), (148,0x17807c02000f207303400e006e035), (154,0x4441800b404001a008203c01c00dc06a0300148090028008), (161,0xfc078033012008704001c40d00490180080022008), (164,0x12803400e006e0300148090010007), (166,0x12803400e006e03501800a4010007), (170,0x70835416a0a90500264110018), (174,0xb405802bc1540a604701f806802e), (177,0x5a02c01540a604701f806802e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3c8059c0b8c02aa046f05288006c01ae02db0000805f403ce08090001802c401660339018a802d40e92074300cd80102016b046f0171802cc06720315019880da406b2000300008006c05b600d7052880554016202530002805f4001a01e7008983c2c0f2a07c3006d811dc01690113806b80b6c02fa000d00f382024107e022f0514836341382021b06d1402ce00060001000d80b6c01ae02e302378294402aa00b100be8079c10120309005981d2401ff0a290064c0874008500b3818480c0c00360003000080b6c01ae02e302378294402aa00b1040c8094c000a017d00068079c1012029704ea828a4211e07fb023b802cc06d20323005a8032c01a203590064403460ba20d308064c202403ce017d016d828a40f2a108f023b827540ff60be3006b8003408de0a1b0538810b40f1a0ea907cd8278403e601fb002781e8c019209ec8065c2064026900c982488215410ae002700c78379c18e20971044b8150c1ba100b5842d8215410ae085906cc8330c0f1a0265021083184238e0a1a8059c11dc003600d7016d80b8c10b60855042b82164000a000100be8003403ce000302378329c13de085f03ca83b941b3209e103c68016c08420a1a8058c094c0f660855042b805f4001a01e70404830a40d5e073703928387c107e081b05148363417ee0219010d8088401c600df03e1801ec02f60739056a80d5411aa008d80c7800b60fda0b2a800dc21340f660855042b800140002017d00068079c10120003023781adc0036008f016c80b74058a075b03ae811e4088e09ed06d28122c093a0c5303f1803440eae049f06fe81d540336094b070f8047402760271009c8064c17ee007b03e180d54011205c50016835ec004e10dd038a817b411aa030f06f4847f20113075703ad8111c05c60855042b829440e76024b00c5809741e0e0235022f80ce200370003035b80b8c109a07b3042a8215c000a000100be8003403ce080902378022408f2044703f1803440102001b030181a0c0ab60a5107e78314c095a073b03a981d5410820d9903ab80c54144e0493019c81d741bfa030900f98387c042e0bf700858059a010303a302f2835320037000300448111c01a207e3023c800140002017d00068079c1012001b02ff8069400fa00b1004680e8406520081039d402360006000100f38003402fa0089023c8111c0fc600d1000d80694016205fb035b80b8c0f660855042b800141012046f004680cec1f6e030b018981d5c06420dfd039d8092c04e20e1f0628804b417ee07f902f68017420c500b182ff821341012034901aa80d341d9a0715003d83bd40436026703ae8398413da03208046c006c064a0303000180004000a0089022381f8c01a201a5003e817fc10aa0857042c8003403ce08090237802040e7600b10303802340732039b03ab823740bc60e4304cb80e1a016301a502e28034405c6017d00068079c10120c5105f481fec04ca02710063804bc0bde0b508046c000c078202768040c11e405c6017d005981d5c14e20755077b836740eb9007d82e281adc05c6084d042a8215c02fa000d00f3820240ea600830420803dc1f120d5b010c8086c156a05ef0063801ec1c3e035506fe80c2c1385001b800180224088e00d103f1811e40d6e02e303d98215410ae00050000805f4001a01e70404811bc14a2073b004680d640162001b019c80c540616075706fe8066c1986024b070f809c418a20bf704d68294c0ff2106301ec80176046a0454800dc11bc000602e30044811e414a2073b04048000403ce000d00be80014088e00d1004680da406b200b1000d80dbc06c2007d018180c24064600b3002e81d5a0037085b042a8215c10b208090654831840ba2042d000d80bbc0eaa04af050c81c540b9e075d00fc82c4a00bb0935006881f8c08f206b7037d81d34109a07b3042a8215c02fa000d00f38202400ba0a2505f181fe40ff60837041e802d4018e00810132802a400f60129066f8017c00ca0e11038a82b3405e602f101ec81d5416ee01fb00f9810fc12860c6b03ae4031e004e018f04be402d610b6085904e180f9c07da07550755807ec03e6071501be81d74117608b7059740176126a00d103f181adc0df6074d042d821340f660855042b8216402fa000d00f3820240432021b010e8088c044e0279015b801ec22760129002f8019401d60715070f8414417ee07c3055f8009c031e011301ec81f64138603e701f781d54025e01a3005a81fe40fde081d0888801741346082b00f78050415d6082700af402d607da0715089d811e40df6074d042d8216419be00a7011a8095416ee00ad025a8110408ba091306d2820ac116e075d05788268c06fa113f002e82494055a07cb0140402ce10b60855042b8216402fa019b06cc8330c049607550132809c418a20c61009781fec004e03eb0675402c601a207e3035b8216c109a0855042b8216402fa000d00f3820240ea60083007b808640436021d0111809e400f60cc3002f81d5c0e2a031500c780ce413860303018480fbc227601310075801aa011b085b042a8215c10b2046f0653827bc10ca085f043381d5c03360d9906618092c0eaa027901388314401ee0be304d681ffc0ea60f3101ec826340e2a0be50461810ca01130003035b80b8c0f660855042b800140002017d00068079c08de075b003e8180c14a20155039d8094c0e4e00c9040f808bc009a0309019c80c540616075706fe8066c1c3e106305fb401360006075b0393808bc103e073b006481a0c107e004d066f82f2404d6047d08978289c0eb9007d81718000402fa000d00f38202400060a29010d8087404f2008901d080e8c00fa073b012981c9c00f6081f011780294016602608044c20241452027902378007c060e0efd06a683edc0043031301904007e012a07268002c000408de02e902f880014003e0669016a80b2c05b60021003480e9c09920b6b06878067c1cf207a3018280cc4066a033d02ee826e200d30659032e80ba408de079f03d081bc40d8e07690750811e400d1) (ReplayFast.packedGroup 2 0xd84805bc035c05b608090055809ac0206007b0130802dc1b0900b582e981a0c11b602e300aa8094c08de0a51042d8213410aa0857042c800140002017d00068079c10120003078581e540f86031504f780ce406b2030900658009c0b8609c301f380fbc0f1a034f0390802d40f06010b082f402d608de0477021583f3c144e04af02768124c16ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x76503cb8154c1aee0fcf03c38020c0efa023f07a08286400aa04ef006d8185401be11ae806dc0ce4062a0765042d82a6415120a9d042f820fc10b2071d085680df4191a) (ReplayFast.packedGroup 0 0xdb852780d64062a))))
def a21 : List (Nat × Nat) := [(2,0x7083541920a904c81c4052011), (13,0x7c03841aa0a9050026410e0790388100052011), (15,0x1f00f006c03541800b805a028013208804001f40f20710340140080029), (16,0xbc03e01ac0c004c825c10e08003c81a0080019), (22,0x3fc1600af053023805c02b), (38,0x1f80f807883841aa0b605a02a414009904001e40e206802000a4048014), (46,0xdc06c035418809403c81d40a8035), (52,0x10007c03841aa0c9054826410c07e03e01e0092029), (62,0xf006603201800a904c821c10007102c01240800380148090032011), (64,0xe106a82d41520a004c822006a029), (68,0xbc05582000ff07c03701b00d606a83001520a004f026410e07c03c81a00bc0580230100070018), (70,0x11007f82c015e0a6043814006002e0158044018008), (88,0x3f01e00c005b02d015208704001c409204101c00d0052011), (89,0x1f80f807803841aa0a9050026410e07903880a4030011), (90,0x3f01e20e106a82a414009904382000f807102b010407003701a80a4030011), (91,0x13507c03000fa07903a01c40d004101b80a4048008), (99,0x440180090047821c0a00400180044018008), (100,0x5c416807d03c80d4052014), (101,0x2220c005a02000d004101c00dc06a0300148090028008), (104,0x11007082a40c204902080a402200c), (109,0x7e03c41c20d806a83001720b405802a414009904b825012008804382000fc07d03a01c40d806803001580a004902080f007003701a80c00520240110060022008), (127,0x7802d010007d03c81c40d005001a80c0052014), (137,0xf807803000fa079038812408203701a80a4048011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x30902408009c0efa012f8661804b604ce026b013780a4a004f0001000d8000c101201e7000680b6c01ae02e300aa8094c08de033901848032c02fa0819014b827540ff600d103ff82f8c09020303019980da406b2001700898029408f2085b042a8215c10b2000500818015408420c6104e78009c05ee09c301f58107420620b5501ec83d5402610055806b80b6c02fa000d040480154016600fa8081c215410ae046f02a783cb401bf107704b1832c200ab01e704048040404de007b06618017c0f0e071d00f9807ec092e0796800bc006c103200a501718055404a600d7016d8216c10aa0857042c800140002017d00068079c10120003023780c5413de033901ac80d8406d2036f018180c240902029700658275417c607fb00688369c002e078500f9807d40ef6071b01f38013e031e09c2800bc369c1012017d00068206405b601e7012980a5c13aa07fb05f18035c019604790538802cc01f60101003d8017c002e0ca90177845340e4500178404805f4001a0819016d8079c04a6029704ea81fec01ae00cb04f08009c00aa004f000b842a2016700e500718037c16b2078f0055c063c00cb01fb04b84005e0f7e080900be80034103202db00f38094c052e09d5041e820dc0ff607ff05f181204022600d703d9821641eaa00fb0080809bc0206007b009483fdc227607dd0032835b418ba07a903d382a2c002e0e2304108208c02610017811a808cc0f7e085b042681ebc158e0e17057782bc4153603d903e9806c414420a97025a82ddc0f4a01f300ac8055c002e0441022182a34138609fb057182ab407da0283029a82ac2014b02e300aa8094c08de0a51000d8035c05b607b300028000402fa000d00f38000c0166067702e9802940e4a0749035981bdc0e7a08190117802140672031503a18066c1a2610630695802a61c1e00550702402160e4a07490117820fc103206f703598094c01ae02db04268215410ae0859040480c0c06120f93002181f0c043a00ab0081802a405360adb010b801ec19ba00fb00138301c0fda0085041880154009e00ad84088384a014b00b3034180b8c02aa046f05288006c01ae02db00028000402fa000d00f382024000600a5039b8206c015a00ef01bc809bc1aee011d807d8042e01c607388056c21540f6602e300aa81abc10ae0c29070f82fdc0f86081b041f81a0c11b6025302378294401ae02db042d8213410b2000100be8003410120003018a827bc067203590184802b40e5a010b005ac2b1c15c20acd00bd83dc401f607ed00c780e92015b02db0237811dc08560a710513812bc0e5e0739024a826a403e600a7815b82c32014b02e300aa8094c003600d7016d800140002017d00068079c10120003040c802d4198602670135809bc04e2007b007d826b4015a00a50053808bc01b707b70785402d60036081900598174c0d0608db01718055404a600d7016d8000402fa000d00f3820240006046f005a820fc045e0eff005b8010c15f2030901988036c0671) (ReplayFast.packedGroup 3 0xa1906298037c087a02fd06338258c20ee09d90471813f40a7a0c0103ff822fc1ad200e504b04037e126a00de8071c035c05b6017d00068079c1012010105f1801ec00be02650071404d6198607968080c088404f200fb0071c330c01c60796806fc040c0f9e03c28059c009c0616085f04328005c00060001000d80b8c02aa0253008982064014a046f05288035c05b60855042b805f4001a01e7040480c0c0612029700658275417c607ff03fd8034400f6054f006f401ee02fa000d04048017c01660b59027082d5200bf00d7016d8079c101200fb0080809bc00f60cc3002f81c740f2e08d50098c07dc16790027800b8006c103202e300aa8094c01ae02db00008003403ce08090001811bc0672))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84707034009e02fa00fb06b48088410820be30396807cc14e2072e800bc000c0002001b016d8035c001a00a501718055404a6046f05288001403ce0809040c8044c002e002700598219410be030b00728038a001b000d00f38174400b609e08071c035c05b6017d00f382024020200e303fd8275201cb0819023c8215410ae085900be811bc0a9e) (ReplayFast.packedGroup 0 0xb70ca50397807cc17fa))))
def a22 : List (Nat × Nat) := [(6,0x7803841800a904001c40c204902080e0052011), (11,0x3e01e00e106a82a414009904381e40e203701a80a4030011), (19,0xf007083701ae0d506002d014008003f81c40d0060024810407c03c01c00d0060011), (39,0x88031815e0a604b022010e0500180044018008), (42,0x4401fc0fd07c03841b00d606a83381800b0053028013808703c81c40de0600248104078037014809002200c), (45,0x17e07f03f41e80d506703341780b403f81f00f207503881980c804202080e806e034011007803800a), (47,0x7f03e01ac0c005b02a414c09e04701e40e206f024810407c03c01b80a4048008), (50,0x5f02bc14c08e03881bc09e02e), (61,0x2200fe07c03581800b6054829813c08e04381e40e206f0248104078037014809002200c), (66,0x1f80d506002d816809904a824010e07903881a00a004101b00a4022008), (82,0xfc07c03841aa0a9050026410e07903880a4030011), (83,0x17107f02000fe0790370178082037), (84,0x4a01500840410110084030015008802800c004), (85,0x2200be057829810e071037814009e0300170044018008), (86,0x15406a02d00fc05c02b011007803800a), (90,0xc005b02d01600a6043821010007d036014008804101e00e006e03401800a40480140088030010005), (109,0xfc04381f008a015), (111,0x3fc1fa0e106a833414009904a021c0f8060), (113,0x7f03e01e00d606002d81520a604f023810e079038812408203c01b80a4048011), (114,0x1fe0fd07803841aa0c806002d81680a004f026412808704001f00e2068030012408203801b80d4060011), (128,0x2e20fe07c035818008003c81a009204101e00e006e030), (129,0x7f83f41d80e106a833414009c04c821c0f8060), (133,0x1fc0b402080fc06e034), (142,0x5001fc0c005a020008203c01c00dc068030), (150,0x5e41800b404001a008203c01c00dc06a0300148090028008), (151,0x1f00c005a02000f206802b812408203c01c00dc06a0300148090028008), (152,0xfe06002d81600af053027811c07f03881bc07c02e), (154,0x5e01fc0f806b02000fc0790340124070037)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2310 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2310 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2310 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2310 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2310 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2310 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 24, outRef (384+i.val) < 2310 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 408) : outRef (i) < 2310 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 408 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 408 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 408 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 408 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 408 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 408 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 408 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 408 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 408 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 408 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 408 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 408 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 408 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 408 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 408 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 408 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 408 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 408 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 408 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 408 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 408 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 408 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 408 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 408 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 408 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 408 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 408 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 408 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 408 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 408 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 408 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 408 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 408 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 408 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 408 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 408 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 6, newAt (2304+i.val) < 408 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2310) : newAt (i) < 408 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
    · by_cases hp27_32 : i < 2048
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
          · by_cases hp30_31 : i < 1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7914
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7914 < 408 := by omega
    have rr := routeEq (i-7914) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7914+(i-7914) by omega]
    change Replay.Sat f (wantedMask (i-7914))
    rw [ne]
    exact good _
