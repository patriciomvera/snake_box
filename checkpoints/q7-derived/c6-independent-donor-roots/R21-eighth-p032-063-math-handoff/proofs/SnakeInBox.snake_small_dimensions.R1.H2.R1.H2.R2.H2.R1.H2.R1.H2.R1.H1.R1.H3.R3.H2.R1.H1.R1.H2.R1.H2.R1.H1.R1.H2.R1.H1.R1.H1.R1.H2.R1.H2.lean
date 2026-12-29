import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2045ec6f36271139a4484ec9e948f25612c615d0ad25542ae95346c2370a427472739398f9c5092841cd0fd050c2859cdaf3424a12d093cf1474534c18ccd501520a81a68d2a14a0a49a4412264504418f83661be0e80dd07ec3721b88ff82641301fc04ac254128 else 0x5b02d4168e3d059b8edc700b271b5f0ef6979f4152c090a083846723419da8cc469233519ed693f1b270fdcac5561345991cd65566ab31932c97560b451a26ac74bda7acf109e73af1dfcefc9d93ae1df53b17c25abde7159c3a01d08e907883b21d39040814965) else (if page < 3 then 0x3123940cae6567279970cb45e62e1bc04b84efe2ea9751f5eeed7761779ff2ff877b3bd5f52fa8bf8df1af443d12121089cf0f48bf85f42f8b7a11a90d9c6bcf477a15f8ef9f7c4bdade805422a21528ac455ae730bb05cc2e417173785c1cd616f734399dc820bb else 0xbe45eeaf4a8ad81222b91828bc45ba2c51da8e6474c3991c68ec89844b201512e3fc4024fe6000867c33a0010fe8021f2a128fb33edbeea118fb27dcc3f0f3d0e87899e75e210877839e92108f063ce3c38f4f0c9786c1f5e0b07cbf9de90d0867d3569ab1cfe6af)) else (if page < 6 then (if page < 5 then 0x67d33e58c6cbb86cb2a99750d8654c34d96f0d75ecaf6a12b097c09602b00d802bfedfd6fd17d3be4de9a4dab2e5a0acd608903e8ec41023e31d18f7ab815b8af080aab755df0145754042384aed808c769e4ca0a515282544af2278f3c75e40f1fc00dfd2fcf7d2 else 0xa1ed0f2876df66fcb81632adfc7044662340dfe705466a34325f708c6964cb81bc0c6056ff17ccbd4c499ab4d566a9b5adad8d7289935d2267204c0ce05f0297ffbfbdfaaf977a869db4d9a68d4088d346e2051eb940605b02780bbfb5fa6fc37ca86eb3959c0cdc) else (if page < 7 then 0x479d562a13508a85553ea9d506a86554aaa3507aac9c48e2672b38a1c7ce327c13e0522cf7952c3dd9efea526b835b9aecd7554135ad12288f53ea23198ccca6619fccfe28c64a12519324948614304981cc1e608306536a9b242aa7b5108852428a7953be9dc426 else (if page < 8 then 0xad059c6d22d7fac23606b0d62db31d8adb075886bf58c6b06d80b325616c59682b175989a04d05aaeb421a03561b01d571a0f560b01556ecc155fb2fb1f18f0c7263ad5229d6a8b552aa3152eaf4a7ed3eebe34faa3ba6892ed4554b851528a75e846223191e150f else 0xa9b5c72e3b719816c126a4151aa8cdb52a3b6f4a8bdb3ea3f702a8c5b46a376f37f63f6dfc5500a80d3f9efef8c7c2bd62dd16e6b72db928f8ec97673ce5e716bd7433a15d1345eb62ba128b945bb5d396a820e5fa07b97681b40cb55daaab26dc06eab719b85673)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x8d4c6ba3571ac8d856aae0d708b825642b17709ac6dceaaef122abcd5d6df111f89255eeaed6fb890d5e2e5b6f7b7d5bdadf372b878559a1df56cab2c3baad3563b6c55a2e5356bab25b6aad5736ab3dc9edad737862c30a17754bb955ca20d506b83854d2a73533 else 0xb9fca86547667b34dcf2cdb740bb959aee7d287b984a52e5f733b98d9164a724d93849d24dd27193bdc564e527993ac9ce4f571793b49e241b63bb1ed8e2c7d70fb1d5c2eedf63cb86ddf63c96098f1d8223cd60fb70db7adbb763b705b7eed95998bfc626307181) else (if page < 12 then 0x2e4171cb7c5b62da16a0b3c59b2cb15f8a9c54b2a2150ca8053e29a14cca084e026d108081769db50dd6ed4575cbc35a8eebb787b535e22f293a99d24e8674139eb49da5ad293649b0cd826e9306b435e02f1d66f973cb8a5bf2dd97859e6ef12a09514a92cd173d else 0x6bb35c1ad4cf767a32d16bcb5d5ae2d6d5d0ae756b2b55470a3351928bd43ea1b50ca85941a9fb4fca7e13ea9f04f6a78537c96f3dc1edcf6c7b53d91ec4f607a13cd1e60f2a78e3b79db0eae6b432f9964ca664f30017f8bfa5fc2fd97d8be45f02f09770ba25cb)) else (if page < 15 then (if page < 14 then 0x9784b423c11b08d023811606902d05ec182017c1d60e706ec2b612b05d818bfc5f62f857a2bc45d83115736b8f5b42985304c414871b6186ec36192c9823331978cb46523270d5869416601af4f795bca5e32f18784bbc1dcee8072ab949c16e0770337ddbe0de2 else 0x9fe4fce7dd3ed9f64fa67873d082dc9f64f6fc57e247c1d04e548df3d3a1fad3d3e93445a20d1552795f168a9c929aa71cab51f46a20e0da843814960ded254a571bf294924aa5852524b92440a33f8901880a7e7325c40da3e7fa1c201a86ea0670b2054429a133) else (if page < 16 then 0xb75dd2ad17572b3fd946d01516b24d456bff512aff58a2a294d1a74da3a9cd5e4a715782c915deb12538ec415ddb0dd86ac3340aaee501eb13545aa253d2b0357fa98d5c2a5f4a9b42d63eaf5571a704fda9bb4db9f95162895443a20d0fa86d434a19d0ca8133fe else (if page < 17 then 0x7f9520e2e68b60e899f97befef7c1be1d14affe0f2a22d11a4b19e2d2046d75cd49b56d95224af5da52029087079e5c8202cc74ea57229d922d52900355698917e15da1515422847d15956ca7722bc5de26dff6febc15d9aef76f0bb85d92b8d771bb75bb6e9d6ec else 0x6582964100b0b4958d38d9a1384ce332db64ea524c3b75074dbd7f23b60f204a527ae0d63007021534555a4098c4db1252a44d387c4d00da3ae286e54e5934ced7390caddbd65afa5e506532e9949acc60997283143c36e5b8b2c910e0aaa9869d7970441da56efa))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x9e8d728e44700aeab39d51b35f37e130ce2d33366ad28213a46e75e32887373409ae442664f3295e433f920a904480291067e3421a30d141c80ea0748398044028017008cfbe90a0060322370d0e624311dc4ae24c1c60db069833c1760b44504be94784dd71d41f else 0x2451bfe44924172b0d5d9ad41e0532e1147a356a5fd2dd5ff4a3760ba848d883320aa28c9835d2223aa118b8a9e991a0ca7ac3d36a8c93112c88243b8d72165421a1229f6838c87a53a27616288f6e21276bac72599035919475c8912cac16015c9adfab18e30a76) else (if page < 21 then 0x39cf6d9701964482245dd22689ef930035139c966b6dca5a2bf39306402182821623fc273e8d546b3f796546fa8141d2e5b4eb53784d743da8b51df31d09d36a72193d89ba32c85ceb1da2084302611c31d6047eae731e9d5e290263445dd8b29068f36fa6f26e1 else 0x4d58c4da7c84e54caa6a6829112de2309280a7c9a6165ddb8f760edda11f9b07a85cc3122f0d475863b81b9852b8101cb1b5c52a6d63b7e98493c6d6b4267af5979c046fc938486393acf4246ac96e5b7aa5cd36a08b95493cb416380a290e20c460d7b4b1d7c2c6)) else (if page < 24 then (if page < 23 then 0xa358bddd393f00d508b5a4a01e028cb525b32cca4c898e8c08af4430d664913687689c7038c081857b6a659d2cf59983ec2fe031104d2e509517caca3ae092448f95709f1da10b828f92580fc806849a2b0e3c45804c42c28632b39f788884402e5157cdf693e3b1 else 0xa4b358c43a9ae584888d99ede52b9ac6448d1748b492785747383a8caca58ab0889287b848917913d47022e0c6fa17a09522a53f496a57a47f5c0919cb70dd2b15543b70c42e85215ca0d9ee4a156f93c328e49de4dd1231642d6725faa156061bc0e588f1f2a269) else (if page < 25 then 0x33c50a00f81dd115c5d5ecb15f94e8e3e70749c1ca35221205282afb586262242a011598090f0f16e019847b5211870c3461630a17f8c11eda2d80c2a9cc69a2ec66402a062cf947c14aea6ad392391cad924f32478936adb7648396bb9195d2db59c812edb821f0 else (if page < 26 then 0x23434fdf782dd0580d2d144ff17bc127c142a4925811e47c2eff254a36896c8511a411d896a35155e45de2bb344749d8d0ce28409c632b4678b0587b81d9fc05232f10355c420583820810ab00fe8c8324d9076357eac51e8cf5b58a614751188122dd88a80e2f6a else 0x9f1af09820bd684f83787b0c0106001b495b57c99e1c0d63af6010d4c3262c155ac89be47bd2d190490fa6f8a9b04781e58581c08acbaf428f4b58d340888e01a47f38d55dd68a091cc8d1b66cae557d1b234407069e0c7c5ce4ae1910b905d0ea6a60060a5a0469)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x4ab87725b09e6215a7340a4b1b2f1a49051e1bf3840769a6314a22a08fc56a10711f131dec211478888e1b3e229b1fb050184af10280635eef31013782f252347e90088623fcd37136b48803e7cc3f131249c8e7b6ca541577155042acd142408bb0a2481c8e639d else 0x4443bbd12eef8385c8868c8d18346d6595c2f7503bb876ba94397a03cfd29494b8298fb47d068c1f557ed46a9cc500aa0280064d18c0c6a134fb44de0b68dee80929c84428f003306b06568da9565522e4d998bc09968044c7649536b1beec8204a1bbb04c4262c8) else (if page < 30 then 0x7bd0c5c21e1ac15c180850aa2d6cc04082483b630f987970cbef995a8d94528d108b298d7c83cc9bbcb2a7e23ab5d411302ad02137c3cb265842d22b534c52e31951dc14569f1d4000b3f653ecf2949b2764244cf65e43a83f687c38695809904b97b58da5f56dde else 0x5ec236d2fabae46ca35d0d2bbfa639bd5db6b9e4544d0a8580be25c2fc03623983768b5e2b4bb35ce307581eafc5b9300c5ab3dd14d85a96d64a043521ad9a6c860bc015c9124fe13f8135c533dc23fcaf014e188913d0c284d4667c219e476e24dad8035cdce139)) else (if page < 33 then (if page < 32 then 0x5d2aeb5d68ba9573368d570b755b2866046a1ab0c5ae4111244b4e58b4889a2875cd078a828f8f61a9b39a4c5575b9a229880b711470e344ea3fa0ac0a3441829c0ff2dd88aa98124d2de879c7c652e2f4d04e0a96072de09202a8171054d608bc90e1ad9ac14397 else 0xc6ce5fb3e7997c49a07d0026dbb132068f8646d5bea28485881b063afc655eb832bb882e570bbe06a1fed0cc70f082d8cca32c3c403adecc726d50cca76cd92bc660dc6298325166113644fc83ee2248618a224f15f9ba743281614311b314b4c231648b6c00c19c) else (if page < 34 then 0xd006643179969cb3e593167846c7ae7eb3919b7ccd67873a5855c5a693334f9d5c57e93f17d9d3d17e6b71199acce6639b40f83fc5661a7311991c21e1f71ed8fac48e4d732796ecede29b163a04c4063731119a8cc26673307951c61672b42991fcaf6577299933 else (if page < 35 then 0xc8e647b2cd9aac8ee793223a35c8564232319ddc85e6ff4359f7cdce7272379decaae36b331901c7ce24b233989c8162e73ed9c7cbb67f30e58e7c6ae3bf2ef96bd2c6347183974d1162cb3779d6d02e29733f8b0c51614b385973c3867070e3995ccce3371039a2 else 0x34b39ee))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x74035898ad3885321e08b8aa090ba2970de15863a661a653c1f14e1124787a9db0958b12b0cd0a6810878ce3ac480089260921a80ca7d05e708b687f00e21f2513f0522c25710030c190844102cd19c07813baa4cc51962 else (if page < 2 then 0x2845bc401880a8280ae01c18637c528ac06c254e805e0b619c4d0e109606e030a739a828a6b4668a5a4033310f09ccb29ba06059c4c03c33e2887486d1421485ca3603c4ec6484f3186bcdfa761b20ec4d8653b00b81611d else 0xdc240ac15d4361a00b0102142fc3aa40224109a12e8166188b60f43ec00c8e00e018234260559ab1981e8853985499f08f06861c4525f1da0287d15b10c1b0c89462a02dc7f1050721440017308a7510490b2aa4f023a42)) else (if page < 5 then (if page < 4 then 0x18c0483183302a304040091fa0607702d0ba4e8b424800a10c0a0710f82f8333264221044e00b034140ab14548c7381005f42c374e890e77c3e0690262a60ac111252361dc220bc39eec46b2606a21684c8482129f13509d else 0x18a1c083801110279349ec36699c472842f4d0cb21fe3643cc462610e6c9c3b0400e80943d55021a0c8d583f0b01187786017420cdb1544887f4a1a1d1806f88182a34a90c308c431e15c4991a1c007c2c83102e010b586b) else (if page < 6 then 0x1c8418c23551b6580af96315608d1f87d87a47d7205c06e2909a91132460c348ca15c800109775a24859b8c209c638780f2152c6c9901d170904f583806a3f03d8025001349f51920825cf2a834e82c4390a61c45d8bca72 else 0x579288281a8525228bd0fc768679f104e2ec758da)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x900b54258230fd1754b79cea69b7e48a085b0b909e841694401f8cc1b524c36bb346cadd8313eb0783538c32f681ae5f6ed023f83ab802aa07ca772259f0f909985df02555427889 else 0xa61ee8eba8c971e5f674a56b2795d15d93e19afca8928006ad2ba373a4880a7eaba1b1c6e1c1e77037b1a0b1f850c9487b1194914e22657e9ca53589c36c440c790ecd772c9cd28) else (if page < 3 then 0x5b3ab10ccc146ca3574763f1f8f57e3e8c0ec7d9c7874bbe3eb78f34510eb6e00958a67ac7ce980e5229b58a59a563ce58f84e3f1ebe4e4d54d2d1c264573b0924d418f8d63f1e7d else 0xc7a35ef52c7a571ed6c7e3c52ac975731f5d8ebd52f8fc0e3cab8fc7e3f1f7fc7d0cd9073b63db58fbde008f8fc7b271f8b17b571f8fc2880498fc7da09b8f18bfe7f0c3bd81f513)) else (if page < 6 then (if page < 5 then 0x85371e82273cb1f8fc7e3edb8f015671f8fc7e3f1f8fc7e3f1f8fc7871a18fc7e3ec41eb90a880a967c231f8fc7e3f1f8fc7aced98f10b62478f422dd86099edf9194b88e3f1e0c else 0xc7e3f1f8fc7cce838fb250b1e354463f1f8f3f63c2aad80e3cc4f12d01cbb31bc0031f7abce3978794a63f1ebdc7b85071869a7b1e8f170b0ca3ac7e3f158fc7a41c18f8a9ff1f8f) else (if page < 7 then 0x24c4b1f8fc79731f8fc7c671f8f9bcbf1f8f2563f1f8f90e3f1f8fc7e3e1f8fc7e3f1f8f2be3f1f8fc7e3f1f8fc7e3f1f8fc7dad238f85d7b1e4bc7e3f1e7c4d02f1f7db563f1f8f else (if page < 8 then 0xc7cc22d8fc7e3f1f8fc7aaf1f8fc7e3f098fc7e3f1f38aae3f1f8fc7e3e938fc7e3f1f8fc7e3f1f8f1461b1e43c787f1e86c7e3db27165b78ce9fc7e3f1f8fc7e3f1e3bc785b1f8f else 0xbae3f1f8fc7e3f1f8fc79431f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3e298f5de3f1f8fc7b6f1f8fc7e3dcf8fc7e3f1f8fc79990b8fc7e3f1e22c7e3f1f66)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xc7e3c30c2c7e3f1f8fc79231f472f5031f8fc7e3f1f8fc7b06738f9b0c31f8fc7e3e58c84c63f1f8fc7e3f1f8fc78971f8fc7e3f1b8fc7e3f1f8fc7e3f1ef0c7b7f131787202acb4 else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f1a63f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f34a463f1f4f) else (if page < 12 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1eb0c7e3f1f71c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3ec78fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0xc7a771f8fc7e3f1f8fb0e3f1f8fc7e3cc18fc7e3f1f8fc7e3f1f8f953a31f8fc7e3f1f8fc7e3f1f8fad63f1f8fc7e3f1f8f1ee3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f)) else (if page < 15 then (if page < 14 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3ef98fc7e3d8f8fc7e3f1f8fc7e3f1f8fc7990c78f992c71f8f else 0xc7b5f1f8fc7e3f1f8fc7e3f1f8fc7e3d958fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f) else (if page < 16 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else (if page < 17 then 0xc7e3ee639c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1e08c7e3f1f8fc7e3f1f8fc79a71f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f0328b1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3c6f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc78371f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3d478fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f) else (if page < 21 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3e998fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f24c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f)) else (if page < 24 then (if page < 23 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3c078fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f) else (if page < 25 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1e26c7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else (if page < 26 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc78471f8fc7e3f1f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f) else (if page < 30 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f)) else (if page < 33 then (if page < 32 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f) else (if page < 34 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else (if page < 35 then 0xc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f else 0x63f1f8f))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2f015809c01f2908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900115206901c80a79014809c04bc80dc052027ce037017809e9c052027003ee029013801e9c05e029013de029013801f701780a404f020610208086840c2041010e102080840238408202100ce1010806402304042019008e1020808403b8404201d008c101080740238404201d00ce1020808403f8404201f008c1010807c0238404201f00cc642231804c016004001900b00500111804c016007002000c80580111804c016007002000c80500113205901c80666407202100ccc80e4032017e403201700acb815c06e0179702b805c00f2e03700b801e5c0ae01900bd701b806402f5c032017003ee01900b801eb807c0320179502a805400b2a05500c8056a806402a005aa01d00c805620050018008002200e00600222009002800c002200e00600222009002800c0040011006002244042011006c8808402200f91008803c01b0804401e00d91047804401f1e02f007801e780bc01e0079e02f008803e3c02200f003cf008803c00f7804401e007,0xd5e0d310d1b0d050ca10c3d0bd90b750b460b190aec0abe0a8f0a620a330a0609d909aa097b094d091f08f108c3089508670839080b07dd07af07810753073d06d90675061105e205b305840557052804f904ca049b046d043f041203e403b503860358032a02c6026201fe01cf01a001710144011500e600b8008a005b002d0000) else (0x55026811400b8a04902280172812408a005c502a812408b54092045002e502a812408b8a04d02481166812408a005aa04d024811682129a0846682111a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101e00e0060020c102080e40438204101e80870408203d01cc101e80e40438204101f8086080fc0720218203f01e80870417e04101fcf817c07e01f80e806c02e00f5f81fc07e037fe03f01b807efc07e037017ff01f80dc05f7e07f01f80eefc07e03b01bdf81fc08203fbf02080fc05ffc08203f017df810407e037fe04101f80de080fc06e02fbf02080fc077fc08203f01dc101f80ec05f3805c01e008003901b00d00517207901c80a6e408203900cdc8104072029820390148066e407203700cf901c80dc033e4072037014f20370148066080e406e0198203901b80a66e129e603b01b80ce5e111fe06f01f80be5c06e01f00c005e02a013003a5c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003b780fc05e00fde02f013803f780fc05e027,0xda30d750d460d180ce90cbb0c8d0c5e0c300c020bec0bd60bc00b5c0af80a940a300a0109d209a309750946091808ea08bb0857082807fa07cb079d076e073f071006e106b306840656062805f905cb059d0539050a04db04ac047e044f042103f303c60398036a03540326031002e2027e021a01b6015200ee008a005c002e0000)) else (if page < 3 then (0xaa03500b805802a8148088014d503a815408bd40aa04500add02a811402bd40ba055022dd02c815402b740aa05300af10308144023c40a2049008e881840a2049c20510248047881840a2049e205102680470814409a011e206102881378814409a049c205102681278814409e011d1030814409fc40c2051027f1028813c093840a204f024f1028813c09b840a204f026d3c2934f094d3c2234e06701b80a004f025011801d9e06f027803f7817c09e00fde05f027811f7817c09e04ba685269a12fa684a69a111a601b00b8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccb02d813c0976c09e04d025d2428349097d242534908cd242234803401600a004902301100114806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b00500248110011920c7024811f1c09e047003d7027811c00f8e049023801f3812408e007c702b812408f5c092047003e3813c0920479e049023801f3813c092047ae04f024811f2418a049022e2815408a005,0xc880c240bf50bc70b990b6b0b3d0b0f0ae10ab30a840a560a2809fa09cc099e09700942091408e508b70889085b082d07ff07e907d307bd0759072a06fc06ce06a0068a0674065e064805e40580051c04ed04bf04a90493047d0467045103ed0389032502c1025d022e01ff01d101a201740145011700e800ba008c005e002f0000) else (0x5842536108cd842236004001840bc05c02c01400416007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c20810308087840c2059010f081840ba021e103081740b3840ba059010f081840be021e106f81840bf0207f030817f7c0fe05f027ef81fc0c205ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057fe06102f815f0817c0ae04ffe06102f816f0817c0b604fae03700f805d02d015009801cdd03e81740abf40ba055026fd030817403bf40c205d026fd03081740ab840ba055026fd02e816c09bf40c205d02df902c8124033b20790308167640c2059024e102c8124033e40c2059024ec81e40b2055f205902a8127081640aa019f206102c8157081640aa049b20570248067c81640ae049c205902b8067c81840b2057c205902b8127c81640ae055b205702a8127081640ae055ab8526ae111ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016ee057023805ef815c08e017ee05f02b811ec815c0a6017,0xd330d1d0d070cf10c8d0c290bc50b610afd0a990a350a0609d709a80979094b091c08ed08be088f08600832080307d507a70778074a071c06ee06c0065c062d05ff05d105a305750547051904eb04bd048e045f0431040303d403a60378034a031c02ee02c0029202640236020801da01ac01960180011c00b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xf903c81d4073e40ee07501cdd81ec07e03b81c80cc05601b7b81fc0ee037f703f81dc0affc0ee05701bfb81e40ee037f703c81dc0afe40ee05701bf903b819c0affc0f207701bff03c81dc0af7407a01e00ea07203201500697407a01f00ea0720320150069e40ea06502af903a81cc0ab710b0dc42af710aadc429f710a6dc4293710a0dc425f71094dc42230107882040e37004001c40dc06c03401400617007802000e206e03601a00617007802000e206c0340140061e20810388147c40e2069028f882040e2069f103881b40a3e208103881b7c40e206d034f881c40de06def037813c05fbc0ce04f017f781c40de02fef03881bc09fc40de04f017ff03881bc05ffc0e206f027f1037819c05fc40de067027ff03881bc0cfc40de06b017f103781ac09fe20e903881a7a40f2069024f90348124053d207103480a7881a4092029f207103480a7c81c40d2049f20690328127881a40ca049f20690338127881a40ce049b0853ec2149b08506c212f,0xb880b590b2b0ac70a980a690a3b0a0c09dd09af09810953092508c1085d082f080107eb07d507bf07a90793077d07670751073b072506f50691062d05c9059a056b053c050d04de04af04800451042303f403c503970369033b030d02df02b102830255022601f701c9019a016c013e011000e200b4008600580042002c00160000) else (0x19e091047821ebc12208f043cf824411e087810388184083020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f20618103f81840830207f0388106040fe071030c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa071bf85f6fe171bf8586fe149bf84a6fe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe06f02f80fff81dc0be03ffe07703780fff81dc0de05ffe07b03780fff81ec0de05ffe07b03b81befa179be85c6fa161be8536fa149be8506fa129be8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81d40ba03dfa07b03a8177f81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2157bc8526f2141bc84def2129bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038,0xbed0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f0870085a0844082e0818080207ec0788072406c0065c062e060005d205a405760548051a050404ee04d804c204ac04960480046a040603a2033e031002e202b402860258022a021401fe01e801d201bc01a60190012c00c800640000)) else (if page < 7 then (0x1c20a104c8087841820a104cf08284132091c10508264123820a104e82478414209d04ce0828413a099a104e8264123820a104f82478414209f04ce0828413e099a104f8264123c20d90508266e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400636414209900cdc8284132019d905082641134209904a80676414209904acc825c112019a104c825c0337209904b82575c12e08700bdb825c10e017d704c825c02f6e09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821f5c13e09904bcf826412e087d504a821402baa09904a80566412a08500aea826412a0859d04c825410ba00b0050024411c08c04458028012208e0460220021a00b004882381180880086802c01400910470230021a00b00500244118088008688284122011a104882240232208d04480468412208f008c8823c112011910478234023a209104782368412208f046e782bc11e00fcf057827c11f9e0af047821f3c12208f007d7824411e00fcf057824411f9e09f048823ebc13e091047c8823c10e00f,0xd6d0d3e0d0f0ce00cb10c820c530c240bf50bc60b970b680b390b0a0ab40a5e0a0809b2095c090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd0477042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0xc105f82f4143820bf05e82e6020ff06082fffc17e0af01fff82fc15e09fff05f82dc07ffe0bf05b827ffc17e0b7057ff82fc1760b7bf05d82dc15ffe0c105f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16ff20b904c80e7e41720a901cfc82e4152099f906082e4073820b904c80e7e41820b904cfc83041720a9c105c82a4133f20b905b80e7e41720b704cfc82e416e0a9b905b82a4133f20c105c82df041720b704ce082fc1720b7f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705f82dc12fdc0be05802bc1540a60475f02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc15408e0177782fc15e02fef05f82bc11fde0af053823fbc17e0af053df82bc14e08fe805c02c01520a60520223a01700b00548290110028b7057829c04f6e0af053821ea414e087013f382a414e087b7054829c10f6e0af054829f8014209e04e0260120020e0060028413c09c048008304142091010f08304142091,0xdbc0d8d0d5e0d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c6089708680839080a07db07ac077d074e071f06f0069a064405ee05980569051304bd0467041103bb038c035d032e02ff02d0027a022401f501c6019701680139010a00b4005e002f0000) else (0x3d41aa0d304afa83741aa0d3f306d835c1a7b60d706a834fc01c00d10670330190050f106882440a3e20e10688247c41a20c9048f08344192091f10708344193e20d10668247c41c20d1066e88334192091f10688334193e20d10678247c41c20d1067e8833c192091f1068833c193a20cf0668247c41a20cf066f703781a00cf065031809ddc0d0067832818c08e0277703781a00cf063023809dde0cf063823f7c19e0cb047e7832c18e08fec06803341940c40460133b01b80d0066832811804cec06e034019a0c404601336c19e0cb025f5836c19e0cbeb06d8334197d60cf066832f6c19e0cd065f403601a00c90630310111b00d006483181880880247403601a00c90620220091d20d10648127641a20c9024f483441920c7d7063821c08f9e0c7043811f5c19e0c7023eb833c18e087e706b833c18f920c7043811f5c1920c7043e7832418e087d7067832418f9a0c504281179419a0c5042ea833418a045d5066831410baa0c90628117541920c5042e6832418a085e5066832418baa0cd0648316000c105f02f01700b00506082f81780b805802800810006082f81780b80580102000c105f02f01600a00204001820bc05c02c014004080830417e0b9,0xe0e0ddf0db00d810d520cfc0ccd0c9e0c6f0c400c110be20bb30b840b550b260af70ac80a990a6a0a3b09e5098f0939090a08db08ac0856080007aa077b074c071d06ee06bf0669061305bd058e055f0530050104d204a304740445041603e703b80389035a032b02fc02cd029e026f0240021101e2018b013500de008700300000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x3841a20a1030f083641a2061e106e82840c3c20df0508187841be0d1030f0837c1ba0a1ff06f835c19ffe0df06d833f7c1b60d7067ff83841be09fe106f833c13ffe0e106f833f841be0d704fff83841be0d7fd06e833413bfa0dd06a8177f41ba0d504eee835419a09dfd06e835419bc20dd04e8177f41c20dd02efe83841ba09de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41ba0db066ee836c1aa0cde106e836c19bc20dd06d8357e41b209902cfc8364192099e106c82640b3f20e106c8267841b20c904cec8354132059f906c8354133b20d50648267e41b20d5064f083641aa099f907083641abf20d906b8267641ae0c904cfc83641ae0c9e106c835c133f20e106c835f641ae0d504cfc83641ae0d5d906b8354193f20f706c835fd81bc0d806b834818c056f606f03601ae0d204b015bd81bc0d806b831812c056df06b834c12ff20f506c8357841ba0d906aee03601aa0d206202500a9e80d806a834818809402a7a03701b00d506202500a9ea0d50628257d41ba0d504aee835418a095,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02c80272021c01ed01be018f013900e3008d005e002f0000) else (0x1fe0f7079835fe41ee0b703bfc83dc1ae077f907b835c16ff20f707382dfe41ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839fe41ee0f305bfc83dc1e60d7fc07a83c81c80d405a01d3f41ea0e506afc83d41aa075f907a83941abfa0f907a8357e41ea0f306ac001e20ee07603a01a00b08003c41dc0ec07402c00e10007883b01d00d005801c2020f105881c6020f106881c7c41d20b1038f883a41a20718083c41d20718083c41d20d1f107683440e30107883b40e3e20ed07481c7c41de0d1038c041e20ef038c041e20ef068f883bc1d2071f107783b40e3fe0ef05781bffc1de0e7057ff83bc1d60aff1077833c15ffe0f107782bffc1e20ef067f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb057f883bc1d60cfff07883bc1d7f20e906481a7e41d20c9054f883a4192069f10748324153f20f107481a7e41e20e9054fc83c41d20c9f90748394193e20e90728327e41e20e9072fc83a41ce0c9f1074839c193f20f1074839e000e106f03701b00d00507083781b80d806802800c10007083781b80d80500182000e106f03601a00a00304001c20dc06c0340140060,0xd2d0cfe0ccf0ca00c710c420c130be40bb50b860b570b280ad20aa30a740a450a1609e70990093908e208b208820853082407f407c4079507650736070706d706a706780649061a05eb05bc058d055e052f050004d104a204730444041503e603b703880359032a02fb02cc029d026e023f021001e101b2015b010500ae00570000)) else (if page < 12 then (0x1be0c9048817c092011dd06482440ba049008e6832412204d0248047c418e091038811c023e20c504881c408a011f106082440e2041008e483041220490208047c417e09103880fc023e20b904881c4072011f105982440e2033008fc82a41220790148047c415209103880a40239a0a90488134052011c90548244092029008e282a412204501480470415209102080a40235e0a904880bc052011f105382440e2027008f8826412207100c8047c412e091038805c023e209504881c402a011f1066823c0e204d007f882a411e071014803e020f10708306020f90788306020f90788386020fd0788306020fd0788386020fd07c83c6020ff0788306020ff0788386020ff07c83c6020ff07e8306020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff07b837c17ffe0f707782fffc1f60df05fc001fa0fa07a03b017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41f60dd03eff83ec1b607bff07d83ac177fe0fd07d83affc1fa0fb079c001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03a01b00b803c4001f20f40740360170078f907482e40f3f20f507482e7e41ee0f5074fb835c16e077ff07b82dc0effe0f706b81dffc1ee0d705bff83dc1ce0d7,0x10290fe00f970f4e0f050ebc0e730e2a0de10d980d4f0d060cbd0c740c2b0be20b990b500b070abe0a750a2c09e3099a096a093a090a08da08aa087a084a081a07ea07ba078a075a070306ac065505fe05a80579054a051b04c4046d041603e703b80389035a032b02d4027d022601cf01780149011a00eb00bc008d005e002f0000) else (0xf907882fc0f207101ff8838417e07103080ffc419a0bf038813407fe20e105c81c40c2039f106482e40e204901cfc83c416e07903880dfec1e20b303d81c4067f20f105981e40e2033f107082cc0e2061019f8830416607102080cfc41c20af038818405fe20df05781c40be02ff106482bc0e2049017f8830415e07102080bff41f20a903e81e4053fa0f105481f40e2029f907882a40f2071014fc83bc15207903780a7c41c20a90388184053e20d705481c40ae029f106a82a40e2055014f8833415207102680a7c41920a90388124053e20c505481c408a029fd06082a40fa041014fc830415207902080a7c41820a90388104053920c10548124082029f105f82a40e203f014f882dc15207101b80a7c415e0a903880bc053f20f105381e40e2027ff07882640fe07100cfc83c41320790388067dc1e209903b81c4033ea0f104c81d40e2019f107082640e206100cf8837c13207102f8067c41ba0990388174033e20c904c81c4092019f106382640e204700cf883141320710228067c41820990388104033e20bf04c81c407e019f905482640f202900cf882a41320710148067c414e099038809c033e20e104b81c40c2017f107082540e206100af8832412a071024805724182095024810402b820a904a8104052015ff07882440fe071008fd83c412207b0388047e41e209103c81c4023ee0f104881dc0e2011f507882440ea071008f883841220710308047c41be091038817c023e20dd04881c40ba011f106782440e204f008f883341220710268047c4196091038812c023e20c904881c4092011,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x9c01e007b803c00f1c0120079c012007b802400f1402a0059402a0058a00d002d401200587003c280178017811bbf771b6f621ac7f816807e01a7e02d00f8034f805a01e0069e00b403800d38016806001a6b02d00ac034d405a01500699c0b402700d33016804c01a6402d0090034c305a00d2d0086034c005a01000696c0b401b00d2d015c0340175a02a0068028b405180d2d0068023b404c00d00316809301a5a022c06968034005ff83e41e207f03c81c7f41e20e103e81c40c3f60f107081ec0e2061f907883840f2071030fb83c41c20770388187d41e20e103a81c40c3fe0f106b81fc0e2057f1070835c0e206102bf883841a6071030814fc41c20cf038818409fe20e106581c40c204bfd07883240fa071024fb83c41920770388127c41c20c90388184093e20df06481c40be049f106a83240e2055024f883341920710268127c41960c9038812c093e20e106381c40c2047f907883140f2071022f8838418a0710308117fc1e20c103f81c4083f60f106081ec0e2041f907883040f2071020f883841820710308107c41ae0c1038815c083e20c906081c4092041,0xd040ce40cc50ca40c840c650c440c240c030be40bcf0bba0baa0b920b7a0b620b330b040ad50aa60a770a480a1909ea09bb098c096a0948091908ea08bb088c086a0848081907f707d507b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xa504a82165411a085c504482169411208595044821634112085c20510248114086042438217d81cc0a7ec0ea073ee075039fd0368137881b409bf40e206dee067023f50328117940cbec0b604bf605d02dfd02080f6080f403bf407a03b8203d01dfb01f80eff01d80af880c4023c4082031e2031014e2029008c101880a710178047b40db7a03dda00dda03df401bb404b28037d012ed015d600df405758096ac057d80bc0574a025ca029012d2025002df01f807ef807c01ff807c01ff808403f7403a015db02ddd80ee7c03f1a00d9a00d002cd0088036200d002c7013801e3805c00f3805c00f1c01e007,0x7640742072006fe06dc06ba0698064f063a061905f805d705b60595057405530532051d04fc04db04ba0499047804570436041603f503d403b3039303720352033d03280314030002ed02d902c602b3029f028c0279026602510231021c01fb01db01ba01990179015901380123010e00f900e400c300a200830062004100210000)) else (if page < 16 then (0x1ba0db065ef83741b7fa0c105ee082f413b820bd05dfd82ec167f60bd05df882c4123e20c1058e082c4123e20b1054d882a4123820b1054f882c415f620af048f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5bd058d88297b41575608dbd055d58296c4157d60af055dd82bc157ca0a5042f282a414b520a5042ef82fc13fbe09f04bdf827c12f3e097047ef828413f7e0a104fee827412bba0a104ed0827412bb40ba04f027012408adb05ded827f6c13b7609dcd04e82373411a085cd04882367412208d9104682171c14e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087c505282171412a085,0x7f107cf07ad078b076907470725070306e106bf069d067b06590637061505f305aa05950580056b05560541052c0517050204ed04d804c304ae0499047704550433041103ef03cd03ab0389036703450323030102df02bd0274025f024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 17 then (0x5c41c008003081700b0057028013f081520a204c82481140898003841bc0d806682800c11107002000c205e02c014004129048014006002000880300116106b01d80bc05802b811802d6809904a82140a8034b0038010006102e015c0aa050027f6037019e0cd0620230099d80dc066832819208c0265801c008003e81840ae0550280083f81ec0e006c035c19c0c604f02580fe056027ca015006801800a404c00d0045801c008003e81840aa0500248082c00e004001fc0c20570280124041da0a00488238110010d006783081600a2050024812208c0450220109840a9051024812208a044d301920c504281b00b80550280134019fa0f907a83a81cc0c20517903c41cc0e406102f816c0af054028805c026f207883bc1c80c2057828bb817c0af053023805da00a00488238110010d605a01840b204901a6102881320920488228113920c2051026412408a044ec035c1700a004c824410e018d706102881320970490228109fe0f907b03c41bc0be03f01be6c0b603b011c07c03801b80a400f0006082f01700b00488184042019ff07e83ec13c09c049022ac00e004001840bc0550280082fc0fe04001fc0f406102b80f806f7107f02000fe076037017807d7c0b005782a814c07f03881bee20fe04001fc0f406e02f00fbf41c20dd05d027812408a8003841b60d806802800c14806401e40d0057028013c092008a003000fe07d02080f8060020ee06d02f81600af05302781380920174a015006801c00a404c008dc06803341940c40267d83cc167ea0f3059fa83cc1a7f60f5079fb83d41e7fa0ed066f883b419bfa0f1076f883b41cbe20ed075fd83ac197ee0ef073fa83a41cbe40ea07303901840a2f3073f5839fec1b60cbfb06f836f7c1b60cb,0x140f139e134812f1128d122911c5117c110b10b5105f0fee0f570ef30e820e110dc80d310cdb0c5d0c070b700b1a0ad10a880a3f09e90993093008cd086a07f90788073206ce065d05f90596053204dc0485041403b0033302dc02930271024f022d020b01e901c701a501830161013f011d00fb00d90090007b0066004400220000) else (0xbf03f810007f03d01b80bc037c105f82d006c03401752019006802c01540a00490088017e01e008003c81d00e206c03401600a003801853019806c02e014009a044012fe03300fa07903601540a004d02201040193a09502a00d00311804c01600ae0380100064022007e805c02a411a0880145e01f008003e81e40d005502480e3e41e20c105e0280132040e806b83541920c4044021c0919e0c2058028814009204882301140880087c83a019e0cd0648308144099049022809161060020008203c01c00c00410007f83041780af0500103b81bc0d7068033c19208e0277c83c41aa0cd06482200916007002000c205c0280124082019f1064828012208c0440042800c0040010407803800c8047581a27fc1c20dc06c0340140060f906c02dc140099044021c0314d06401a00a00490230110011f20f107083701b00a00488182f80fc04001fc0fa06f036015407e03ce805c02c015208804280a3a01700b705782a4148028d0058028012208c04380435419a0bc05002741297c07c83d41aa08003e81b00b803cf106e035419a0c90460133841aa0bc050027410bfc0fb07903a81b40ba03f80ee980cc02e014009a04a0227c83c41820bc05c0280081fe0fd07d03b81c20cf05b81fba01700a90530220051e20e806c035419a0c90440123601ae0c105c027c13208800c4001f20f6074032418209903c5f01f807d03c81b00b8055020d3019806c02e0134092044008ff83841be0ba04e02481158c0b7053026411c088043f403081700af054828812408a04400a3a01700b0054829010e0288003f41f40e106682f00f9fa0e106f03601a00a00306f03601ae0d206301e40ee037e006002000c205c02c014008203c01c00c004140060020008203e01c0083e41e20c105f02a4140040fd07c83041700b00500103fc1f20f407883a01700b703c6402400d006102a813409203001000440114806401a00ae0500248110011c20dd06a82e813c0920457e03901b80a7e41ec0f40788360170078be03f010007d03d01d00b97c07e02000fa07a03601540796007002000fa06102f01540a0049,0x181417b0176716f6165f15fb1571153514c4147b140a13b4135112c7123d11d91182111f10c9105810020f9e0f860f300ecd0e690e060d880d320cdc0c860c3d0bcc0b760b2d0aca0a730a1d09ba0971090e08ab084707e3077f072906d30656060005a9055304f00459040203ac035602f30269020501af0182012c00d500710000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x62029012808c0440217fc1e40f107783901840a2d706482e016e0a004c8220031b00c105b82801320880438063d01d80e80728310149f00c005c82d015e0a704380e3fc1600af055029811c02eff07e83d01d80dc05e01f35c1920a004c825011008700c76834014009104400436016e0a004c82501100188003f41d80d506282f012a07cbc03e010007f03c81a00c205701c7e83ec1cc0e4061028813c09c049022a000fd076035418a0bc03e0156641120480086b834019e0c90620264110048bf03f810007f03c81b80bc04101bd702a00dc06801f00e006002f014809804800e8003f41de0ec07303901b80c205e02880f90007e83e81d80d505e01f2000fd07a03b01c00d406602f013807c02e7f83f41e20d505e027813809204501f3fc1fa0f407882f013c09c04902280f9c20df05a015809c034c105c81e40737703901a80cc064021008aea07203501980c804201152c0e406a0330190084022be82e80f403e01e00ec06402a8881b007803001500900194903600f006002a0120032f206c01e00c00540240065c40d803c01800a804800c88821808c02600b0038010007a4821808c02600b0038010007a0821808c02600b003801000794821808c02600b003801000788821008802400a0030010005a4821008802400a0030010005bf821008802400a00300100058c821008802400a0030010005ba45a7051027804401eba05a7051008aaa022810800a0025540450218014006e060ea07303900d406603266231c82e80758e0c1e0b401a63630682d0069a28cc20c202168832f8308085b68d67ac8d17980c73978c6f838ba7830ba38009004001b40a004101c0080022008cf06482bc1400910440042000f907403841aa0b803c01d63009802c00e006e02000c804400f7a09d02000d35c19e0b70530238110087,0x14df1496144013dd137a133112ce1278122211bf1176112010bc104b0fce0f6a0f3b0ed80e670dd00d450cee0c630be60b690b200af10a9a0a4309ec0988093108da0883082c07c807640700069c063805d40570050c04c0048e044f041003b703850353032102ef02bd02a5028d0275025d0245022d01b0015a00f6008500560000) else (0x6802c012e091046022010e010d506082dc140099044021c031fa0f107403841920910387f83c41d80d00678304160070d505202641180880428116980cc03e818409e04d0220032f00f804001e40e806802b80e35c1920b705302381100879402a00d004501c00c0052005fe05a02b808203f01a7302d815c0a805382880534c06601b00b804f0268110019fe0da06082fc1380920456d030417e0af04e024811540060018408203e01d80e0061fe0ec075833c19a0aa04f027012408ae806a834019a0c904c8220091d00d706803241320880438123a01b00cd06483081600a204902441140880240043e018008003c81d00d005802080f00700300106702d015c08f01a003ec00e004001840b805802780834017a0a00488220021f20f207883a81d20c205178834019e0be057824411002e0087702f81600af047023405dfc0f606002e016e0ae053027812c03e01b77033c17c0af053024405d0007e83e41d80d505f82f013c09c04902280f9c00c004001840bc05c02801040780380180083541920a404c8230110085a703380dc05e027813408c00eb083f810007f03b01b80bc03eff07883b01d00d005801c2c00e004001840bc0580268083e01c008003f81e40d006102b813407002094830010004101f00e00412906601b00b80500268110019b60d806b835419e0c604b015b3c1920a604b0244110087c605b82bc12c091044021fb817c0b7057824410e02ec605b82a413208e044021ef00f804001e40d006102b80e006fae0d506982e813c09c049022ac00e004001e40c2057028013c041fe0de06c035c18c0b704b015ac00e004001e40c20550280134041fa0f106082e01600a00206783241840b005102801240910450220021fa0f407403941880a4d806a83081440a004f826412409104782280310007f83f41e80d505d027813809204501f3b817a0af05301fc08203fbf04001fc0f907a03a01b008003f81b80bc04101bff83f41f60e607203081450007883b01d00c904881c2000ff07c83a01b00b704c81e2800c0030810407c03c01c00c3fc1f20f707503901840a2f907903a81d20c9061028afc0fe04001fc0ec05e02780dc05fae0b8050026412808800c5f02dc1600af047023410e02e,0x198b192818c5186f180c17b6175216ee1698163415eb1595153114db1485142113a4134112de123a11a3115a10f610ad10570fe70f910f070eb10e190d820d2c0cc80c640c0e0baa0b200ac90a650a0209ac0956090008aa083907d6076507020691063b05b1056804d1044603f0034b02f5029e023a01d60180012a00b900630000)) else (if page < 21 then (0x1100480140092030010004400baa0c40548264122088042c001fe0ee06f02f80f207701bd540a4032011406802c014009e04d0248044014008b003800fa07903081600a004d0105801c008003e81840b00500268082900c8034015c0aa050027813409340094030015008003401040700300148080011880b104a022010bc20cd058028012208800855409402a011406801c00bc05200a0044001fe0f6077036c17c07eff07c83d01e20e806082dc0f1fe0f906082e01600a004f8102000c105f02e01600610108047201500980480224011b00c205c029c1440a004c825812408a00c554088024011405002780c00400110050022c20a804c01600700300148090040019004001e5e0c0054020008203e01c00c005202600455404500a403200a004d801c008003e81840ae055028013ffc1fa0f6077037817c07ec105f02dc1560990200086000f906082ac132040010f7037819e0cd063023809d7007801f40e20680308140061b00c505c028013208500c5c01e008003881b80d0050b004882381180880308084033fe0f907883a01b00d705c01e35419a0c906302641220880247c03801a80c805c028013209404401600310007e83d01d80db05e01f220090028008002200e0045801c007d03081780b00500104b817e0ae03700dc06002f014803bcc17c0b805b829812c0368003841bc0d80680084032011cc60c29c04c81c00900180087e03b01c00d4068033418809c0460170099fe0f106082f01700b70580103fc1f20f107403601700b703c64831416804d02280d3fc1f20be05c02dc14c09601b5f01f80bd04001f40e806c02e4e01c009003800c0043c419a0a00488220021f20d806a830816e0a2050026412408a0440063a01aa0cf06482881320920488228110048f907883a01c20a004882200e0010f207883b41cc0c20517c835c17c0b805b8298132036d506803341920c2052028813209204782301140880244a015006801e80e0052008f10708308144099049024411808a00878835419a0c904601f40c205df1074035c19e0c904c8220091b00d5069031012807d03c81d7fc1be0d704f027012408a01dff83f41820af0500102000ff07e83d81bc0af04f027012408f04501fbe01aa0c906002801320910440214070018,0x19e91985192f18cb182417b3174216d1163915fd15a7152714d0146d140a13a6135d12d3124611ae112310d7106610100fba0f630f0d0ea90e530dfc0d990d360cd30c490bf20b9b0b370ac60a700a0c09f409ab092108be085b081207af074b070206b906220598052804df047c03cb037402f70294023101ce016b0122008a0000) else (0xef07382e0152088014554045021805e029013802a000fd07d03b01b804101ed0018007d03c81040700300107f83b81760b0057823805ddc0be05e82bc11c02e8003f41f40f907303701840bc05101f2500a802c812407003001480980494c06601b00c20550268124023c00d506683001520a104f022010a0209702b80dc06d01f00c005e026ee05f02c015e0a9048821c05dfa0fa07a037016207ca0030010006102080f8078011d7068033c1920c406102881320920450123b01b80d5067833410a04c8802400c204902080c002200c0047d03b81d80eb0678334177ec0ee06f035c1aa0cf066821c0ac04ef907983701ae0d50620153d81bc0d706a831812c056f606f035c1aa0d204f82640ad0007083701b00cf0500182fc0fe04001fc0ec071030813c07df00f004001e40ec07103601a00b005001c00c3a01b00d706a83401920c2051026412408a0247e83c41820be0500103f41e20c105c02640c2021008d801c008003e81e40c205e02a81435c1aa0b805b828013209400c7f83c41820b70500264081fa0f106082e01600990308084023820bc05b82c015e0a004c8103a01ae0d006683241840a204c8248114048fd06e833417409e049022a5c0ae03f81c4076030017809bf41f20c10580280132040c6e0c204f816808403ad5066829013208c0440216000f907083701ae0d00678283fc1fa0ee070833c16e09e04e024811407ee0607d03c81d40d4066d006102bc1440a004902441140880086802c01400910440214021ae0c906102e016e0a2050026412408a00c5c02000f107703b01a00b004001b80d805001844012005002480c005e011006001efc0fe04001fc0ec07102f00f805f0006082f81700a00207c03c017208003c81d00e206c03401600a0041ff07e83e41ec0e806c03540f1fa0f907a03b01b80c103e520190068030815c0a0049004001e5c0ae038813c07c03001780a8023b00a004c825811004101c80a74015e0a00488230110087f906482dc140099044021c0316004001fc0c205c02b81540a0020f906c030413209604882200315fc168034aa814806402280d0058028013c09a0490050023f01f008003e81e40ec07403601a00b805801e7c83c41a00c90620264110048aa808a02480a4014009,0x19d01987192e18d71873181d17d4175616e51681160415a0153d14f41490140613b0133f12e9126c121611c0115d110610950ffe0f670f1e0ebb0e4a0de70d910d210cbe0c340bde0b7a0b240ad80a820a1e0994094808cb087507eb075306e2067106270590052d04d7046603f50392033c02d90268020501e0014600af004c0000))) else (if page < 24 then (if page < 23 then (0x1a00cd060828012208e04455409402a011406802080c005202400c802ba01c20d806683241100850246683241840a9051025012408a042d5409402a011406801c00dc06002900500222009003881340400110045f01f20f506a82000fa06c03081340794c0a403801980c804201840b8058028013c09a0490220090040014006002000b29042013409202400a002000b0007c83d01e20d506482e00f1fa0f907883a01b00d505c01e2000f907b03a01b00c105b81e3681820ba050824812208ac005401f40e204902080e00520240100023c81e20ef072033c10f6007001f40e206102e01600a0020b003800fa06102a814009204101053019807d03881540a004d0220032000f107603a019e0b00387e83e41d80dc06a83040f9d00d8066832418c0880247c835c16e09904a02200315c071028013c07c03001780980400110060022900c803401840aa050024804400bf20de06b835418c0b704b015be41c20c105e02a41220408003e41e80e806c02dc0f1fa0f907403601aa0c105c01e2820f004001c40d806802800c2220b704c825c10c057024809801c008003d54088024011404f018008002200c0050022a010806802200e006002900a0030010005c0054024010006802801040700300148080022008e106f833c17409c049022a800c003e81840820380180083f41f20e106a8340140060fd07c830417c0b80580283601aa0cd0648318122088024578280132091046021c0219e0c905002441100870084001f20f406c035c16e09903c4a015006801b80c00520240046c035419e0cd0648318110048f907983601ae0d506302580ad6007002000f206102b813c040011d006682c01400910438042900c8034016009a0490088016800c003f81840820370148082000e106c033c14007d02e8156c00e004001840b60580280083541700a004c82581100189c03c81c00c205901c00423009802a812407002000c8017e41bc0d806b831816e09602b7402e015e0a9052022010f0007e83e41ec0d505c02640f1880c2054828813209404902301140858802400c204d018008002200888024009e04d0180080022008aa80cc04802280d805c02a813409203001000440154806401a00aa05002481180110007f83d81ea0ee07303901bc0c2051027813809204501fbfc1f60f507303901840a204f027012408a8882b80dc03e01800bc04c00e,0x1b251acf1a4219df196f18e2188b180d170d16a9164515e2157e1528149e145513e41373130212ab125511ff11a9111210a1103e0fe80f910f2e0eca0e3f0db20d280c840c2e0bca0b740b1e0abb0a650a0f09ab094708e40881081007ba075606f2068e062a05d4057e051a04b7046103fd0380031c02b8021101ad00ee00640000) else (0x6f836817409c049023c115dc0b705802bc1540a603f810407f9809003e815409a0490180080022008e806102e01600a9052028812409104500a3e01e008003e81e40e206802c01540a00380185c022009004001c40dc06802800c00400110045e01f008003f81f40f205702a80e2f80fc03e81e40aa04d020dc010007103701a009a030008dc010007f03881b00d606802681240614806401a00b00550268124022008fd07883841b00cd0500183fc1e20e106f03601920a003070833c1840b0051028012409104502200212906401e40d0057028013c092008a0030010004101b80bc0400199402a00e204901c00c005202400cff83e41d00e105b82640f1fe0f907403601820b805b81e2800c003e81c408203e01c00c2e20fe04001fc0f4076037017ae20ae04801b80a003e01800bc02200e0046603200d806802e015c0aa0500268124022008ff07883841b00cf05001825006f03400fc07003001780a4048008e0607203881b40cdfe0fd070833c19a0a00307b02f81700b7057826410e036cf06482dc15e099044021e800c004001040780370180082500a8053828810e06801c00c0052024a403200d006102c0124088029008ea832413208c044021404b500a7051021c052027ff07e83c41d00af0387f83f41f60f107483241840a2ff07e83c41920b005781c3fc1f20f40740360170078e906c03501900c506102e014009902a81240317007801e40e206c03081240820308003b81820be05c02c015e0a004700bbf41c20c105c02c0140040cc04801b00b805002681100600200088022800c003e818408203e0180082900c803401840aa04d0248022320c004001040780380180083b01c20d5066824410a04cb803c00f207103081340537c07e02000fa0740360170083d20d4064031418408402a8127e41d00b005482981480990445e01f008003c81d00b004901b80a68012806002a010006802080e006e02f014e802bc12208c044021c0217007802000e206803081340617e0b702080ff341920b00500244110010ee05b82bc11c08d01750017e0b7057820008203c01c00c220061024810406001100700300111006802c014008c0440140060020008803001110048018409a0410180044011d80e106a83341880910265c41800a804001a008203801800a4040008,0x1a5b1a0519951918188e17f7175f16ee1697163315b5154414ee148b14011390132c12bb12651202119e113a10af10180fc20f440f050eaf0e4c0df60d920d140ca30c4d0c040bbb0b580b020aac0a1509a4092608d0084607e2077e071a06c4066d060905a6054304d2044703f1038d035e030802bf024e01dd014500e1008b0000)) else (if page < 25 then (0xab03580bc05b02c015c0aa04600b78833c19a0a0048822010ff00cc06402a00e205c02c0134092011002c401c20a104c814006001100600238019008003c81a00c205702781240400110044001fa0f1070836019a0a00304001d80e106d834019a09904601800990007083781b80d004c8183dc16e07903be002b810007f0388104070030017809804000e8003fc1fa0f607702f813c09c04902280fdc20da05d02841320920456002b810006e036810407c030017808001d7e07f03c41d80e806802c010007f03b018409e03eff07e83d01d80bc03081740abf00e006a032017009904a02200c205801080469c0ce03881780a004f02500bc023fe0fd07b03b81bc0b702f810407ffe0df030817f80120080030815409a0490208044011fe0df06b82e814209c042d7025c12008f045021805e011c804801a00b004d02480c00400110040016f00f804001fc0f2074034015c093550114086013803c0154c06601f40e20550280134018005880384142099026812406001100457e2aa824aba05a01d007803800aa9816807401e00e002a7e05a01d007803800a9c816807401e00e002b901a80cc06402d010807402200f0070015fc0fa07b033019008402200f0070015d80dc068033411208502655407702f815e08a044813c05c011007802aaa04a412e08a043011806e0260070028011fe0d0057828012e091044021c05d7c0a603f019808003e81b00b605002680f00195502500a804501a007003701800a402200afc07c037410007d03c81b00d005502481040712805401a009203801800a400b5502500a804501a009203801b80c005200aec06e033c19a0c40488133b01b60d0067833418808c0267c83d01e20ea07483601840b805b82880f10007e83e41aa0cd05e01f2000ff07d03e41dc0ea07203781840a203f7c835c1700b705002641100188003e41e80e80648304132078b803c010007103401400600258003f41e80ec05f82f013c09c04902280f90007c83d01d00b804c81840b2049f9078830414a0a004c8103fc1f20c105c02bc140040b0050024411c0880428043e41ec0f4078835c1aa0b803c7603701aa0d00668230098045e0607203881bc0c802ffd078830417c0b004c8102000ff07e83d81dc0e6072030817c0a203f78832414009d0488220021fe0c105e02e01600a00206402400d005802a814009a049018004401c008,0x1b341ac31a6d19e3197218db187717f917a2177316dc165115fb157114cc146913d2136112f112c2124511ef118c1102109110450fd40f630f3e0ef40eaa0e600e160d8d0d110cbb0c2e0ba10b310a990a0c097509110884082e07cb074106ea065f05fc0598053404a9043803e2038c033602d30270022401ce014300ed00970000) else (if page < 26 then (0x1f20e806683241840b005102641240910450220090010a603300b804f026811007b0007e83d01d80bc030817409b55012208f045013c01e00aa603300d805c0280134088005e0066032010007103401840b8058028013c09a04902200c00194107002000c205c02c013c0416007002000c205b02c01540a004ffd076034019e0cd05d02781380920460228099e20cf06102881400920488228110010e006601f40f20610268124040005a0030010004101c00dc05e02bf1070828012208e0440042000fd07a03801a80cc05e028013809104702200f806100853819c06e030815c0a004f024803b381980610288127c419e0af0488230110010b804c82581280910440184082021f106682c012208e04400438018008003e81840aa050024810407c0300105c40d803c01d80c005e0240066602c01440a004882200e20610288043341920b00488238110010a603300de06c028013c09a0470220032800c0040010407803801b80be000f107083601ae0cf0500183fc1e20e106e034019e0990307f83f41e80f107303901840bc05101f3e01e00e606c03401920c605402200f20710247f83f41e20e8068033c15f3605b01d807c03b01c00dc056016e006001f40f206102a81400820380180082000ff07d03d81dc09f03f5e01f008003c81d00d005801bf0033010006c03081700b0050026811004000ca483c018008003c81c40a004902080f8070030d8a0da03901a80cc06402d6002401000500248104078037010004400bfe0f1070833c19a0c6047013a000e106e03601a009902080840239c09e048023c10c04f008d54064024011406802a814009e049018008002200a004001f1b83681840ba03f81f40f6042a403200d00570280134092008002ec03081700a70510280132092045021c03180090040013409204101b80bc0320110044b815c07102780f807a03001780472010c06802a813c09202600b0044010007ff07883841b80d806b83400c17e07f02000fe07a03c817807c037bc03e0100079034015c0aa03801bc001e20ec074038419e0aff907903c41d20d0067833418c0c2051023810e04e8003c41c20da06c033c17409c04c8248114060f1070834019a09904882381110007903c41d80e807203401840af0514001e20e106c033c1740a004e0248114060e006602000e206102a8134092020008d801c007f03e81840ae05002480830010007f03e81c40d005002080c005e020a603300e205c02a8134092011a00440180090040014008203e01000440119009003401600aa05002480c0040011002c001fa0ec06e036c1a00cd05e02300f804c,0x1dc91d181cc11c5d1c041ba01ad51a711a00196918ec187c181817c217031692165616001590153a14a3143f13c2136c12ee128a122611c3114610af10590fe80f5e0f070ea30e0c0d740d1b0c910c2e0bbd0b670aa60a4009cf094508bb084a07c0075d06ec067b0624058004e804850407037c02ff028e020401a00115008b0000) else (0x62029013a0990440217b01b80d006202d011804c01a6b02d00fe07903b80d2900d606703301900b403401540a0034d405a027012a09204502100ab4d06402400d00550280124060011006002000fe00ce04001c40dc06802f014009e0460077c032016807103480d2980dd06601b00aa0500268017200d0058028012408802400a004400b600a004e824411c0880087f02fc1740b6057027bfc1fa0ec07303901b80c206082f014407cd706482e0140099044021c031e00e004001c40d006102f01600aa05002680c3f01c00d406803341880bd04e01840aa04ce004802000c205502801340920300100044011fa0f907303341820b0052027813808503e7e83e41d80e606683081820ba051027813809204501f38019008003401840aa04d024808000ffe0fd06082e01600af0507483241700a4050027413208804280629c0ce03f81c40c2050027811801dfe0f907a03601ae0c105c01e2000ff07d03d81ae0cf03f01bfa01700b4054828814009204502200680280084001fe0f907303901bc0c205f02bc14409e04e024811407eff077030417a0af04700bae014009904b02200aa015002d201900b403401600aa05001a004400b6808604200d2fa09002800c002200e0060022000f1070835419a0a004c8183c41ae0cf06483101320880245581ac07602f01600ae04900b001e000fd07d03d01d80d506082fc1780af04e0248115e20c105e02e014008103e8186c00e004001fc0fa06102d81600a1e20cc061028814009204502200c20510248042f20fc06402000fe07d03a01a00b805802a814009202200f0070014008ee06d835c1a00cf066823809dc00cc04001f40c205e02c013c09a044006700320100068030815c0aa04f0268126220e004001fc0c2058028013c041fe0f107603a01820af0387883a019e0cd05802bc0e1fe0f106082f015e0990205f82000fe06082f01700af04001fc0f206e02f00dee008003f81f40e206802800c005fe20cd060828012208e0447883041780b805002040f2061c804801a00b004d02480c0040011002df01c20dd06a82000fa07403600f2aa022810805502481140155502e20c804802280d00550280124060020008802b341600a00488238110010aa8171066032011407d03401600aa05002681240155502200900450140092047018008002200aaa80e0066024011408003601840b80580280134060020008802ba01b00cf06683241100870247f83f41f60c105f827012408aaa814d045021008802400a0030014008ff07c83a01b00d706082e00f1f20f106683241840b005102641240910450220090010,0x1dc31d7a1d171cce1c501bed1b551acb1a821a1e19a1194b190218781815177e16f4165d15d3152214a5144f13d2136112fe129a1203114410ee108b100d0fde0f7a0f160eb30e420d9d0d3a0cc90c320b4c0ae90a5f09e20971091b08c5086f07ca0759070306a0062305b2055904b2045c03b50328025a01f70194011400b10000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x2d816809204300d00520278802bc11e08702800c002200c0047e83e41d00e106c0354170078b605a0104072029e106c03081700b40580288140099049022809003400c0042f00f806b02d81680800340124068029b8821009a0490120050010005b803c01000710340134092030df068823c10c04f008da021c052025f806b03381900b605a02000f205002480d00520089482400a00300088038018008e806a82e01600a90520280132092043806220090028013c05e0110060022920fc04001f40e806c02e00f2000e106c034019a0bf05d02801380920450183c41c20b4050022010c03400866032016807d03401600aa0340088022900cd064031410a06802c012408c008a403200d00580278124022008003e6032016807d03401600aa04901a00440115f81e20e106102881320920460228021f80f107603801a80cf066831013808c02e01338019008003f81a00c205c02c014009e049004001fe01840b8051028013209204502200c2059024d7024010007103601a00a004f01f00bc0220088003fc1b40c105802841320920450103f01c009004001f40e806102e01600a003c01000440110007883b81d80e80678334161f20e806a83041700b404c81f00f00348e02d013807402e00f007001e00a0034001e20ec07402c015c07f03780bf200d006102c013409202400a002000b550220090045014005e0200088028011f40f207883ac1c80dc067833410e04cfd07883981c80d5060827813808703e70032010006803081600ae0500278124040008a403200d0058028012408c005d405a01f40f2075f107403601aa0cd06483181119c0ae03f81c40df9809003e81b00c205002681100600200088022c015e0aa05302380fe071037d841f20f506a82000fa06c02e00f38019007d030815c0a004f0248110040008c6a17c07e03681840ba04001fc0fa07403601980c804201e6402100d0057028012408802400a0030010005b4c09c00e5d0051027804401ec680b401a554088024011405001800bc040019008ff83e41bc0d806b825810e056023ff03041700b004382040e20610207e835414009d04c8246d01600a0048822010e04e02600d35419a0c104e8266bf04401200870280124060020ff07e83d01d80e607203081820a203e5202200c803401600a0049018008002200c003d801fe0e006f82000c20580280083801900c1050826410006803081700b0050024804400f0007f83e41ea0e907303901aa0c205f028813c09c04902280fc06ff007003301900b005002441180880280042f812e07e02b810007f03e8154078030017809804a00e,0x1dbe1d681cf71c941c581b9a1b1c1ab81a541a0b19dc193818d4184a17e6178216ea1687160a158c151b14911411137a12d6123f11a8112a107910150f980f1b0eaa0e2d0dad0d300cb30c1c0bb80b7c0b190add0a4609e3097208e808270790076b072c07070687061705a7055e04ee04b2044c03cf033702c60215013c00b20000) else (0x5801c0080030815409a0490105801c008003081780aa04d024d801c007d03881840bc04d01067032018e0a7043013c093b00b7054828013208700c7883b01d00cf05782440e1e20e1050024411c08c0445f01f808003e81ac0b803bff07c83dc13c097043005bc41c20c105f02f01700a0ce057025c11e08602780bfb019e0cd065032410a04c9402a00d0029013004400b4a06501a80b404e025810be41e20e506a8310149ae0c9053026411c087ea06d03381960c20257503681980cb061012b9815c0a8053821804dcc0b6054029c10c026a903480e405a02a014f3815c09e047821801d5c09e048023c10c00ed605b027812e08600b67027812008f043003be01800b905b02d0151c20c0054826410c071014db02d00f203901a00a6e007f03e81c40a004f02480a7fc1dc0da05802bc13c09c049023811402efd0708274132085d805c0280132088042808402b48067032016808503401540a004901a00a40155502900c804281a00aa050027812405200afc05a01e40ea0558003841b00d005001740aa04db8830010004101e00dc05e029aa808a043013c02200f0056c03501700b404f02701320960450220108018a003e41d00e106002d015c09904001f40f00410148082200ce06602d015c0920480140068029008ca00d004101b80a4048008003f402e016e0af0548290111710420110052014006002000b55019009004501a00aa04f02480c0040011005002000f5501f00c804502000f2076034015c0aa05002480e002200a00467833415e0a00488223a01680b0054826411008601a00a404fe20cf05f02c015e0aa05300baf80fc05a01e40aa04d02080d2f00f803f81e40ec0680308124071aa0b4054826411008602600d2000fd07a03b01cc0e406e030814409e04902280f96808701a0013601aa0a004c825811001800afc83a01520a004c825c1220870086c03541700b4054828013208a04300d0031b00d506102e01520a2050026411408600c4001e20ee074038419a0b090034014009e03801b80c005e029008802000b980870088036000e106a82d013c09c04902280fc07c03c00d3f01980c005a024010007102080e006803001000440116809201a00a4022009,0x193b18d71873180f17b91763170d16b71660160a15b4155e150814b1145a141113c8137f133612ed12a4125a121111c8117f113610ed1097104e0fea0f600f240ec10e290d9c0d600cfc0c980c3f0ba80af60a6b0a0709b1094d089907cb0782070506a2063e05cd056a04c50496043303c3033902af025801c1019200fa00490000)) else (if page < 30 then (0x3b01c20cf06682bc15609e04e024811404caa812805402280e204901c00dc0600290054441900a803401600a004901800a4048008003d540a705202000f107603381900b003801780b005002781340920460178028011c00c804001840b005702a813c09a0490047e83c41820b805002440e20119403b817c0b705802bc15006801800b80560290047483240d2029fd07c83341820b8054827813808804281f00814904801a00a003801800a4048020008802000f5f822009002800c004000c003dc025c0ae04001c40dc06802800c005e0260075a02a414009904301c4052014b405482801320860388140052014f807883801a80c105c02d01600a004c82000d806803081600ae05002000d3f41820b4058028013207903b815c069fe0fd06683041700b0055828013809204501f3f41e20c105c02a4140071014fc03200e2069014df81fc08003f81d80dc06102e80f8043480670320148099046022010a06802c01500a0049004001fc41de0cf05a00d005df20f107402e016809903f01e00ac034ce04001fc0e206c03401840a004f02300c001d0007f83f41ec0ee05f027011e08503f7f83f41f20f407402e016e078fd066828013a09904602170015c08003f81c408203c01c00c005e02600764831016809904882200fe06102f8120069920b4058028011008502600d002128034011c070030014809000f6007002000fa06102d81600ae050f906a82e01520a004c821810a018fd07203501900a405002741320880428126000fd07a03981c80cd061028813c09204501f3601a00b805a02c014009904900d0030010cf06682d01600a004400d0021fa0ec05d82c015e0a404678032010007103401840aa04d02480c00115501e00c804282000fe07103401540a004f02480a4015c20b40548264053e40da06b034c0a5e40ba05a02cc065f20e903801a6aa002800c004b905401e4073fc0f703c81dfe417204101cfc83d40fa075ff05f80fc06fe20ef037d7e04800435816c09704780df6413206102cd2019008e03401600a004e026812408402e011007801e008e0066030010007103081700b004d0220104070020d706a83081700a2050026412408a0440063b81bc0d0067832815c09e048013805e011c205782a414a0a004c824812208a00868033c1840b005102801240910440042000ff078836c19e0cd05f02300fc04ca603300d806102d813c09a00cb0038010006102d816009e04db803c00f20710360140092041,0x1c2e1ba41b171a7f197d18f3189017eb17bc1725168d1627158f152c14bc13ca134d12b612531217119910da109110140f7d0eff0e9c0e460daf0d250cb50c510be00b700ae60a4e09c40961090b088107cd07910755071906ea06b80689065a062b05fc05cd05ab0586054a051b045c03b8032e02a4022701aa012c00c800640000) else (0x5a02c012208804381c40c205101a7883341220880308104043f20b805b02d01600ae0440218068028f9074033c19a0c205a028813209204501200695f819e0c2054828812408a04402140c2041010d7e07803801aa0a904c822010a061028010404360070034019a0c405a023010007c03081600aa04f01a0083f41c20c905a0214098034ff07e83841ba0bf0578248115fe0f907b03cc1dc0e906f02f81700a40500278132092045022010a07e00c74035c19a0c906102881320920488228091a80b403a817408a034b003fc1c00df04001840aa0500107f83f41f20e606e03081780a203e67832415e0a904b022010f48074831c0d0058028013c092005afc0cf06682a411c0880086382d010e07903081640695502900c804501e40d0061028013c09a04900500228012e06002d015c06e02080e006e034018008001db00d406102e01680a2050027013209204502100aa018aa80c804802280d005802781340920300088038015fa0f107083541a00a004c8183f41e20e106802d014009903c81800b204901a5a029013208c044021409a04902280d3f41e20d505e02d013c09c04902280fc07c01a7a82d00f207501a50018008002080ec0700370185001e20e106c03541a00c005a0264100071030010407c03801a6702d00fe07103780d2bf15502901100640240114068027812c0920440180030015c20cf0578264122088042d201900b4052026411808804281a00a004902300d0011ec0e106c02dc168099024811c068007bc03841b20b404c82000f207101c00dc0695f81e20cf0610288140092045022002160070034019a0c405a023010006102b81540a00340105801c00d0066831016808c04001f00c205802a8140068020bc03e00fa07903401840aa038bc03e00fe07903881a00aa03801bd2019007103401600aa04d024801ebf044012005002780bc010005afc0f106782bc1100850085801c008003081540a004d00c8046500af053821c070030014809001150098034016009203801800a404001900a002000b4c06601840b60500278134089aa0c90548264122088042f883a019e0c905782441100700084001fe0f907983a81d00e406c03541840a203c7c02a010007903b01a00b004901c00c0052005aa812904502100aa044014806402200a0044001e20ec0740334122070cf06302dc14c09f044021fc419a0af0500244110087e106782bc1400910460223f41aa0d0066831011804cab03580f207302c015c0aa04600b7802b810007103601ac0a0030017809801d1804c016006e02000c8050011f20f207883b81d00e607083401840a905155409483601a00c9062025c114088043013c06e0260088028010007e806c03401920c205c0288140099049022809001888813c0920370178064022007,0x1fb71f471ef11e741ddd1d431ca91bea1b941b311a3f19b5196c18fb188b183517c4176b1715166e15c915181471140e137712fa1263122711c310f710ae0fed0f970ee50e680ddd0d5d0cab0bec0b880b170aa60a4009e709760905086107fd07a70737069f0608057b052404ce0478042203cc035b02d1026d01e3010800640000))) else (if page < 33 then (if page < 32 then (0x3a01a00c906302d011005402400d3c41d00d806a833c1920b40440120069f20f106483101320910440123e41e20cd06482d013206102f81200697007801fc0f2071034014005f0006f83681820b8058028012408a0204a01680a803c8124070034017da01e408203901a7e83e41820b405801c40de04001b00d2aa04a015006802480e006002900b80280112806082fc1680a803400e00680290088022aa04a01820bf05a02a011406801c00d80680290050022aa05c41500900340140092030014808002200a0044041f20f105a01000696007001f40f206102681240414c07883241680a004881f40c204901a0042d014209103c80e4068029b402480d0013e20b4058024411c08802600d00212806b833c1680a8047022010e06801a00c0052008df06b82d010207102080d2bf044019e08f04381c40a000c0047603701aa0d0066832810bd60dc068033c19a08c0266a02d013809504380d3f81ae0d506082dc1680a004c81fc0f207702b00d00317c07e02000fa07a030813407929078834419e0b404801a00b004901a00c005e011bc03e01e20c105f02d013207903b01a00c205801c00d2c00e003e81e40c20550280124041fe0f1070830416809901a4a02000f1070830417a0b905a026406e0349403fc1e20be05b82d01600aa05401a00700340148023601a80ce05a02b81440a004f027013208f044006001d4d05400e00600290130090011fe0f105f02d01600aa02780d002200fff07702dc16808e01a00a404e0079403fc1e20b4054023810c06801c00d0052008c005402400f2071034013408203801480800220088003fc1e20d506482e016809904401a00c004801a0023fc1e20d805c02d013208803401800680100047f838416809903c80e4069e20e105a028013e08801a004264068028e1068030815e0a204c824812208a0440042f80fc05a02000f407403600f00699c0cc030816c0a004f026811808800eb404f016807403400f0073c41680b0055029812208e030817c06802efe05a01840be04f01a5001800bd040010406e0300107883b01c20d505a023009204501a0017f01a80b403c81d406969c16809e03f81840be03a01a57e078833c19a0b0044021c0214106603200be05c02c014009e04d0248110011550220090045018409202f0100044015600a403c41c00d005a02a410a08003801840b00550278130092034010001ec20cc06001840b804f026811008203e01c00c3c41a00c605a02380c205f02b8138069a00c0058028011808803e81e40a0041018006402200c0045c82d015209901b00d3fc1f20f107703b01a00a9c005702000e206e034014008203e01c00bc04000e,0x1e5a1dea1d6d1d0a1c8d1c291bab1b471b0b1a8e1a01197618c2181b17d1176d16e2168c165d15ed154814f2147f142913d3138a12d9127511d0111e10ad10570fcc0f1a0e690e050d880d180c800bdc0b2a0a930a3d09da09b8092e08bd084007ea0760071706b3063605ed05870521048904090316027e0201014300fa00a40000) else (0x6c03581aa0b605a02c014008804300d0030010b405082640c2034010e602d00c205d02a80d3c01800b405702000e205002780e006e034014e603001680a804f025c10c080036018409e04601c00dc068030014809803c01c00b00380111005a02400a004f01a00c00414006002d816809e04001680680300148083e41e20e806482d0068018ff07c83c41d80e806802c015f4006002d013c08002d00e006e0340180083081680a202d010807403401100780395f81e20e806c03241840a2050024811408802400425c0ff07c83c41820b404c81f40e204f01e80d2c00e003f81f40c205c028013c041f20f107403241800b405001f40680180087e03e41e20e807003601800b403c01b00b805002780e0068030010554026812408a00a00378832416809103e81840ba034ff07c83c41d00d805b82640f1fc0cf06482d013208702080fc0697007e03e41d00cf064830416809904402140fa07803881a00c2030008fc830017209904802000d005002080c00520200088023f41f20e806c035418209903c76033c1940c905a0214098034aa812807803601680a8050026411408804302000e2068028011808202f0148038014008003dc02800f907403601800b805b82d015c08003c01c40d005001a00c004a020b003801a00c405a023010005702a81400920340107c836018209904a024411001894044015009003401840a004902080c0052011004001e000f1074038419e0cd057c441f20f107403841920c005b82d013c09903880d0040011f907403841920b605a0284132034a003000fe07102080dc052020ff07c83981b80b402080f4069b00b80510280132088043806002bb00d606a82d81680a004f022010c03400c55409403e41b00d605b02d01500a004f0264114088038815c0920370148060014008a003000fe07d038810406e0298003a01c20d8068032416c0b4050018009003400c4001c20dd06c03401680a002e8134069f20c905a01e406900070836c1b00d006783340c1f20c906002d00f2034a082d015009003400e0068020008c001e80e6072033416809e03e00d2000e106c03401820b8058028012408a0300102d013c05a02080f407403400f6f831c15c08f043003bc41d00e106482d013204801a0042aa046013005802a80e006e02000c8044014008f907883341920b405002640a004801a00a4040011b004001fa0f907603801780b404001840b004d01a0064023ba0b40308174069f20f106683241840a204c82481140850245540b882a012006802800e005201100500229c0fe06702d00e2061028013c068027003e482d01600a805002440e206d03401840700340106102e01680a2050026412408a04401580a803400c7f83e41820b805a02800800340174001f20f107783981b80bc05a01f0069680340088026aa011402e015007802aaa005c01e00a00255408882a013006802c00e00600290100064014008,0x212b2094204b20021f6b1e451de11d561d001c9d1c121b951aee1a5619e5195b1883183717d417711701161b156a150714a4137b128811e3118010ce10770fb80f480ee40e810e110d870c780c140b6f0af10ab50a510a0809970926088e082b07e2077206d806340575053904af0422039702f3024f01df0161013200e600a70000)) else (if page < 34 then (0xfd07a03b01b80bc05a01f80f8034e8061030416e0a90490228110028aa8047022805c02a00aa483fc1c00b403e01e40e206102c015409204101a0083c41b80d506402d010007c03c81c40b0050027813409204101a0082800fd05e82000820380180082900ff07883701aa0d006783341900c105c02dc16005802801300920400044440aa0490120064018008002d001fa0bd05a020007003400c8047841ba0b403881b406900078838419e0b404c82440d004001a4001820be05a028013204001b00d3c41d20b403480d0053e20d806a833c1920b40548220090034e106082d012204101a4a01680a8034012408203801a0017c019007903881a00b004d0248110082008fd07883841ba0b0057829013c092046022bc41be0da06b033817c0b0057829813c09c04900bad0132095026812408a034a483e41e00c105a02c015e0a805001b00d005002080d00110007083741aa0c105c02bc14009e04e02481155502500d5068032418c0a804502200f202f0148064015d00e106082d012204101a4001fa0f1074034016006fb803e41d00e1068033c1820b405802000e206e0340140068030aa817106402a00d0058028012407003001480280117007083601680a004001c40dc0680300140068030e106c035c1aa0b405002040e206002080d2900e106402d01600a004881a00b005002780d0021c20b4054826406955029012806402d01500990488228110068028012407003401800a40140080024a016c0b405401a008203401800225c0ae037011c07c030017803800fe20e807083041680a904881c0068028f907883041520a404400a2aa011c04e00a0025540a482a0114068028012408202900c8044014008b882d01500680280104068019008dc41680a8034014007003401800800232905a02100aa04d01a00a402800c00470835416e0a004c822010a018e806102e016e0a9051024812208a0145c41fe0f6070032016e0b404001a00b00500278124068020d506783241680a003c81800b204c02400d2500b405401a007003401800900114806402d00d00580280118068008fd07b03b81bc0be05a01f80695502e20a80340140070030014808002200a0047c83381920b405802a014009103881a00c204101c00d0060029008554054022810007103601a00a004f01c00c005e02900500225208003881b00d005002780c005f6c0b4048823c06e034014809ed012208f04380d005d4c0a003301800b404f02000d8061027810407003701a00c004b6809e030816808203a01a008403d55029812806602a012208d04501b00d005c0278134070030014802a000f905b82d015e0a002000d2000f906082dc15e0a00204001f20e8070834019c0c905b82d014009901a0046200f106883241680340180082200ce05a02400a00340180083c41d00e106c032418809904401c4033f20e806482d0068018,0x20b020401fd01f841ed21dfa1d961ca31c3f1bce1b851b071a961a4d19d019871916188c1802175e1708164915b114fd14a71450138412dd123811ae110910cd0fcb0f5a0ee90e6c0e160dd70d300cbf0c410bc30b600ae30a24099a092908b8085507bb06e3062205b1054e0505043903c902ee028a0233018e012a00c600490000) else (if page < 35 then (0x4401e20b405782a413207d03c01c00680118883f01e20b405782a413207801a0046c00f105a02bc15209903e81e00e00500278100068020c105f82d007e034017c441f80f105a02a413207803880d0023e20d105a01380980348883c41680a904c81e00e006102080d0023fa0f9078835415209903c4401f20f107003001680a904c82400c204101c00d0023f20f1070033c1800b405482641200610260104070034008fc83c41680990308144068011f9078833c1840b4051026412408a0260120069e20e105a026412206803080e0068011bc83841680990340184070034ec06c034019e0cd064823c1100850260122f01680a004c824410207103080d2f00f805a02000fe06802c00e006e034f107082d013207e02000d3c41c20d506482d013209103080d0023e20e9070832416809904882000e206102801200694107883a01920b4054026412207903881a00c205802801040680290105041e20c905a02a413209103c81c40d006102c01040680290100043c41920c005a02a013009103c81c40c204101a00a7c41920c005a02440f20710308104068029008d041680a8034014007003401800a40400119402d015006801c00d006000d00478832416809103c81c40d006102a80d0023d00c105b82d01100340147883501920b705a026412207903881a00c20340148046aa030015008a04001b40d005002080e00600290100044015e20e906a032416809103c81c40c2034f807883801ac0d406082e01680b0050026410007d03881a00c20580280100069e20d406482d00f20710308144068020fd07883a01a00b405801f80de0349402d015006801c00d0060029012001fc41980c905a028012208003881a00b805502800d00214e06701b80c205b029814009e00e8c03c41d00b404881c40b00340140080028011b404801e40e206101a00833016809003881700a004401a0083fc1fa0f1074034019e0b0c906282d0068011006d7e2aa038019009004502000d006102e01600a004901800800151007883701880b404801c40a003401076037019e0cd06202140994806402dc16809904b81a00c205002480d00117807c037818c0b705a0264100079034017c0ba0580238114070034bc03c41bc0c605b02d015209903c81c40d006102e812408a034d505a026412a08601a4a016c0b404902180d003801a00c00520240044001dc0c105f02e01600af053010005d4806402d00d00580280110068008a004a018008003401040700300148098040008b405402400d005001c00d0060020002df01f80ec06802d010a08003d01b00c203c01a5801e20e005a026410007d03c81840bc05001a0083c41dc0cf06082f817a0b705a02a013209004001fc0d806803301840a004001a00c005c020003df01f80f1076033c1680a404c823010a08003d01b00c203c01a5c01e20c105c02dc1680a804c82401000710340184080034017808000f7007883041700b4053026410e08003881a00a004902000d806803001700a6e00fe05a01f40e20500278124068029b804441fe0f106082e016e0b404c82000e20680280100068030017809c04800caa817105402400d005001800a40400110050023b819e0b7057823410e02e,0x247b23f0237222c0227721f921b0212520cf201d1f5f1efc1e651de81d841cfa1c8a1c0c1bb61b391a9519af18d61832179b1710169f161515bf150e144d13d012d1125411e4116610b510440fac0f560ee60e900e470d790cfb0ca50c0d0b340a680a1f0987090908980800078306eb0646051304470361026e01f000f000560000) else (0x4001e20ee07603a01c00d406402d016008003f81f40e20610280124068029008802000fe20d106682d009c034,0x16300490000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2242 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (6746+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6746 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6746 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6746 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6746 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6746 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6746 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6746 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6746 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6746 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6746 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6746 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6746 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6746 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6746 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6746 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6746 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6746 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6746 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6746 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6746 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6746 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6746 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6746 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6746 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6746 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6746 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6746 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6746 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6746 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6746 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6746 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6746 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 6746 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 6746 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 6746 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 2, refAt (2240+i.val) < 6746 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2242) : refAt (i) < 6746 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6746, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2242) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6746, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2242
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfdd069f8431c0da210c903b381c3401e2087986688047a0e8f0631084041a2e0d760a89062481ae40d6e0e3d068a844620cc70745035d82a24189206b707f881986035610ca81cdc0fe4045201d107d48085405f2074501d0801c40d1605c1035a80e6c0daa04b304c681b1c1bf210bf005c8093c01da098b0327c1cec049103f987d48085405f2074501d0801c40d760a89062481b340d7206c1035b81b840b820533016980e6c0daa04b301fc841f400b60059074c821341efa0a1d0368842fc0ece0129015582a1c035601e300cb81b5c0ae20a9b02cb81b7c0eb208c081fcc12cc0b820fa9010a80be40e8a03f901e08416c0ae6059907f881a1c0356056100f781b7c0c9b0203059d40fe609660fa903a280e841bf210bf00ff803b403de01ab00cb81b5c0ae20a43054d80f24073b0b3b036f40e6e0fca06bb0544831240d7206b700d0814bc0da208190837811ac1d32005b043c8297205a706e103a28071c03a601d500e581b5c0ae205b301fc80f9407e203f70363837e4217e00ed044b83d242121007183f283ea4151206cd035d81ae40d8210c3028c821f4079e06d901d0801c4073606c901ce80b4c0bd2065f031280be402161171083881b4c0daa06cf025f808540c4e01d100e583b4a0c4f06d90367806840da607e5035d82a24189206b9035b814bc0da20cdb07be80bf403de0d430102838fa0a5f01a1073e80ba6040a0a868169c0e74073606c900388171c102e0fa9028c80e84218606d901e781f940d9a06c105ad8156c1e2e055905dd8263c0da60e9b0297814a40da20475037081b3c10b202e9060b80b4c22e2059102f5c1b5409520ef7036b40b4e218606d9037080ba403a206cf035c81b340d8206bb043e83ea415120c49035b8189c04320a87010280b4c03de0e7d04ae841f40daa06c701cfc12cc1439039d87d480e6c0d92074500388171c102e10c3036c814640fca0a89074c845ac00b6039d05ad82eec0da606e1083a8074405d201fb08b9807bc205e01ab036740e76218606d901cd81b2415120e99002d845ac1f520745003881464074203cf035c81b340d8206bb043e831240d6e065f031280be422e21071036a81b3c18b201a1010a8320c1d4e0927071381ef40da60e2b06fc845b20737007102e38205c1f52051901d08430c0db203cf035c81b340d8206bb043e81f9415120c49035b81fec07360e9903a3845ac1582039d04cf8348c06e6036b037080e7c0cbe062501728198422e21071036a81b3c1abe01a1010a81b4419060eef049340e7e0d7207e500388205c0b8e06c1036683ea4218606bb043e81b64073603cf054483a641582039d06048267c06e609e508b581d1c0ff6051905ad8156c0da6052f0294841d410b201fb051e8198c22f5039d886181b6415120e9908b583ea40e8e051903258193416b61173084240e6e0ff605c7040b80f3c0a3207e501bc83b74166e089302ad83c5c0bc2064d0327814bc0a52039f08b88216407330d6b0672401c6079e06b9036681b040d76087d028c81f941f520a8901cd83a6400e205cf01bc83a2c072e0b1306a181e5c0652039d01cc822540816064b0184c1f740ab5007183f2814640d7206cd036081aec10fa10c3036c80e6c151203cf008581b4c097e0e99036f83ea407420c49035b81b240e8a02f10038841f41efa005300258016420c60e8b036881b3c16260e2b06a1824941d7e06c706fc81e5c1e9e0109036a80ca4034203090181804841f46012d07a483e82097f0a89074c81b340d7606b903608055402a206cf067f81b42074306bb0544831240d7206b705408295c20e206ce8085c3a641e560cdf03b981f5c1625007181d081b241512039b074c81b7c218606d901e781ae40d9a06c1035d821f40a320fa9062481adc0bd606d100de81da4097e00a70038837e420e20e2b036781ef40ee60927017e826ac0e1a00f100858233c13e904bf836f81b240eb210c3036c80bc41f520745028c82264097e106082f5c1b7c0d920759086181b6405e20fa903a282a2407360e9901e781ae40d9a06c1035d821f40a3207e5040c8287c19b6046b01b480bf420de0d43037081ef415da01d1071581b541bf201bb04e240e860dbe06c903ac8430c0db202f107d481d141512039b074c81ae40d9a06c1035d821f40a3207e5062481adc1fe2102f032f81b3c1fba021900d580e8401c20203009683f8c0da20cdb069281e6c05fa06d306a18249402aa0e3d03de83b5a074310c3036c840bc0d9e01ab07d4808641fba0627054480e6c1d3206df01e781ae40d9a06c1035d821f40a320c49035b841f41efa0ced074581b441a6606d3058982a1c1a860ebf015782fc40da9039b836f8430c0db20fa903a38460c073602f103ac80e841a160ff102f58038401d2116e8685c1b7c073603a108c18430c0db2116b07d481d1c200e03cf035c81b340d8206bb043e8146415120c49035b845f422fe05e908b78005c1bf20709071582eae0f7a092681d0c430c0db20fa903258193422e6117e81cdc1b7c230610c3036c845ac1f520747080380f3c0fca06bb0544831240d7206b703648173c073607d903ea81ef4230a0d230203822dc124e0e9b029a80e840dc20379038481b4c11fa02dd000b80744059e0d2108be40e6e0d9205cf036f8460c218606d908b583ea40e8e03cf035c81b340d8206bb043e814640fca039705d5846140a66039b029a81b84112a06d3016e80de420ea01d100fd8444422f90bab828c80f3c0d7206cd036081aec10fa0b1306a181b240dbe1183086181b6422d60fa903a38401c15120c49035b81d040fba07df040c8348c116e06d1037080de4037a0bab016e82c3413ee0d0b08be8068c0da91185886181b6422d60fa903a38401c0a32055b02ae817a40cbe117708bac41d4161a117488c1c430c0db2116b080380f3c0d7206cd036081aec10fa051903f283ea415120c49035b841f400b600570364841c40b9e0a6304758304c0d9e07dd03ea81b84072e0b13016e80e6c1a860925075f8460c0ab5) (ReplayFast.packedGroup 2 0xa8906c78257406f209ab0124808b4045206c501bd80fe213570749039d81d9401c206df005483fc416d5095d83f881aec0d9a06b903608213400f60fdd0544831240d6e08cf0368811ac0f360a1f038482e1a119f0129054382dbc035a0e12844ac055c1c2a007b03a482a240db2089501bf80dec1b1d0895836c8055c027601290127808540e92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21507ee81aec15120c49036681ae40d8206b7019e822541356107d002d83a64109a0f7d046781b42135702f900ab81d1c1bda0e1503b8812cc01da007b0127808540e92) (ReplayFast.packedGroup 0 0x26ae0e8e0ded070a81dc40966))))
def a0 : List (Nat × Nat) := [(56,0x3e41e20b405782a4132034), (133,0x57e07883a019e0c205c02bc1520a20490228110010), (361,0x8003e41dc0b405782a010007e03401840be04f02080d0052008), (372,0x2aa058419008a03401600a004f0268124014008), (388,0x4001e20ee07402f4160070), (460,0x4001fa0f407003501980bc058028012208e04401f00c2010), (461,0x7f83e41e20e807003201680af04c81c40c20500278124082034), (462,0x2800fc06002d00c204101c00d0060020), (463,0x3e41aa0c205b82881400990490228110018), (464,0x3e41e20e805a00d0052009), (508,0x7c83c41d00e006402d015e09903f01c40c20500278124082034), (607,0x3e41d00b40580264110061028813c068010), (663,0x15501c00c804502000d006102f01540a004f0268124014008), (757,0x3e41c00d906a032016809904001840b004f0268124068008), (787,0x1e20e006703201680af048822010006802f01540a004101a00a4020008), (806,0xb083000fa06102080e0060020), (807,0xb802000e206e034014007a030), (816,0xaa817106402a00f2068030814009203801800a4014008), (817,0x17106402d015007903401840a004902080d0052008), (837,0xa4032016806802c01540a004f02480d0052008), (931,0xf907883a01920b404c81c4092034), (1084,0x29814806603200de06c034014009e04d0248110018008), (1098,0x12908003c41b00d706a832016809904381c40c004f0248104068029), (1127,0x55409483601aa0c8050026412c08a04402100d0061028013c09a0490120028010005), (1198,0x12907883601aa0c805a028013209604882100d0061028013c0920340180090040005), (1237,0x12908003e41e20e806b835416809904381c40a004f0248104068029), (1493,0xaa80a90528228014004), (2234,0x8803c41a20b404801840a00340180080022008), (2242,0x10007e03e41e20ee07602d01600a904c80d0040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5100248078403ce01e900f581a6c1f52021507ee81b2c0d7e06b7059b808ac04aa02b5016b80b1c059210a3088c80a8c0ec60761061e4130e1fba06bb035c8279407c610d502618375c0da901df8306818dc1f521133036e81a8c0d9e0215031b81834226606dd035181b3c0b9a04b9080383ea41d5e0749035d82a24189206b9035b8440c03be06c903f783f0c06fa03c905d6823ac0dc20b37054f81b7c120607f7036280f8c1c8e07a9036981184167a05090261843540da203b185fd81b5203bf06370306844cc0dba06a30367817340972100707d483abc0e9206bb0544831240d7206b7017c81a14167e1055004d837e418b2112500ef82eec19a204f9027d81a340daa06ab070a80e4412020197036b815e4165e0a1501d88157c07da066f0755424060d9e10a307b080414162a06d68346c1b3c0342068a827dc18dc0c1a1133036e81a8c0d9e01df0668813ec1f5207490803812e40d0a02f9082a83abc167e0df905dd8151c0d6e06b9054481aec18920c590369824040daa01a105d382d44223206d1049381a34224d09018369818dc0c1a1133036e81a8c0d9e01df0668813e41f5207490803812e40d0a02f9082a83abc167e0df905dd8151c0a7e0551033581adc0d720a89035d8312418b206ab070a80e44061a087b05c68240410430f990406c22340dad06ab831b81834226606dd035181b3c03be0cd1027d83ea40e921007025c81a1405f21055075782cfc1bf20bbb02a3815440d6e06b9054481aec18920c590892817341a860925019782a5c06be06d703ba81dec0af20b2f0894835f41e7a0b11035580aa40ece10a3036f80794173d06a3828b8420203bf060d035b81aec15120c49080381ae40d8a0dbd0092803a4012a007b07d483abc0e920685017c82cfc1bf2009b089981b7420aa110302e6812e40d9a06c1034d8449403be04f901b680dd40d460925054b8000400c606d7003983ba40af20b2f0395841341d36022d011581254101a06ab00478142c0da606e10557820840ad2067d06c241a8e0c1a1133036e83ea40e921007034280be420aa0eaf059f8026c1bf206b7035d82a24189206b90362836f403be037501b6804940d3611250074801ec220605cd025c81b041c2a0b51073381b54177a06a304e5838c418bf0b6b036f4272e0da60e15038483ea41bda077101b6813e409fe06c5025c81834200e0637036681aec0d7206c1029f821ec1d1a035f030f824cc21b206d1021f810f413a20c69051a815b407de067d04e5421ee0f160785022941a8e0d8a06bb035c808b4000e024903b28319c017a0e0480efc401c024a069b08928052c0d8a068502e6812e40c6e0fa9035d82a24189206cd035c81b040d6e0a5f01ae80d840eee061f03b98249c1bda078b03c281c2416a20933036a81a3421b206d10234821ec0992050904138077c0d420c9703518317a192f0469036681b040da60cb3064b813ac13da056d04e5433461f52060d080383abc0e920685017c82cfc1bf21133036e8415409720637035d82a24189206cd035c81b040d6e066b05dd814fc0a8e0517036783164224a035d01b081ddc0c3e07730493837b41b1e0785038482d4412660b8d064ac3e640da90c5980948049417e30d8f082382492177706dd02e681b340d82107102c981b3c0af2057702b681b5c142e0197064c81b4c20ea010500928428a10f70fa9031b841c40d9e0215035781b040d7206bb036682a241356060d03a3812e4200e0eaf03a4831240d6e06c50535819e40b2606ad043d8440c1b7a02cf059b80be4217e0579082d82e0e0dae06e104f682a86039a0aa0859bc3ea40e9206c903f783f0c175a06e1036f80b941a3d087b836081ae40d7606cd0544826ac1f52074900f58016c03c206c9054f81fbc1f860bad033e8382c0dc206df074d820e41a3d0747836081ae40d7606cd0544826ac08d2081907d481d24189206b70127801ec025207470306818dc20e206cf010a821ec0da60c99036283e3c03d6005b036481fbc1c160e9b0866421ee0d9e06c1035c81aec0d9a0a8904d58401c10320fa9062481adc20ea005b00f481b242232068b06ec823ac0daa0ea703ed83e620e8f024f025c81b040d7206bb036682a2413560fa9069f831d410f606d5036f82cdc0da6013703a38406c0d9d0b37825c831d40dbe081907d481d240d9a06bb035c81b0417a20c99037081b1405b60d1f010a83de2026f0fa903a4801ec074206d902e682714097206bb0544831240d9a06b9036081adc026e06d1069f82fa410f606d5036f826ac0e8e06cf0840840541e32084b0841804060202092683a3c3ea4074201290127808540e8e0e47034581b8403260a33827281b5a13570e990466c2134143d013787d481d2400f603a1036c81734138a04b9009d81aec15120c49036681ae40d8206b703b3804dc1d320a0f042681fc4119a0473053681c3c0f2e10310493827a401e20175880f81b3a026f0fa903a4801ec074206d902e6827140972024f035d81ae4026e06c903f783f0c07920bad037081b7c1c8e06cf0840811b41466083107fa404de0e16076707d480e8402760129003d81d240d760a89062481ae40d6e0055083881b3c042a0a7904d581b541c7a00ef0857805d4026e09e9030283d0a13570055083881b3c1f520749003d80e840db205cd04e2812e40d760a89062481b340d7206c1035b82bb41356084d00098350c124a0a1d0197804240d8e0dff0589c30dc06c50aed836c817340e92007b01d0827141a7e06d103b3812cc0d760a89062481ae40d6e0e9905ba81c2c00aa004700278006420e206cf016f81b4c13560e34816fc1b641a7e06d10155804ec0d7606b905698118417a204cb0260813340a0606e1036f8325409d602df03ac81c4c18660fa084e2c1aec15120c49035c81adc06fe037b074c841d41b7a0b75036981b14208a06d084d5c1d1c1c2a0129003d808540e920fdd00ab826ac0dae088d0082803c401fa0db503688065c103206d905c1834fc06fe107484d5c055c1355) (ReplayFast.packedGroup 2 0x16900ef8016c0d920fc30370817440fde005100248079c03d2107d00f581a6c1f520215035d81ae4079208eb055b82a7c0e7e0903036f819f40eca02c90362823f413ca03e3026181c541f42029d015280ad405b20e47041d81b4c0dae0461055840b2602d201df002d81b2420fa07ef055b81b7c0eca05d101e482a7c0cfa08eb039f83f0c0dc2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5d107e181b84059206dd026181b1c07720a6305d68100c0cfa08fd036f81cfc166e022b03b280ad405ae10cb0163809f4054504c3836e83ea40142026b08b28386a0593) (ReplayFast.packedGroup 0 0x4fb))))
def a1 : List (Nat × Nat) := [(128,0x155018a08a042015408a00a), (155,0x9483e41e20e805a02640e2060028013c068021), (186,0x7883a01c20b404c8120068010), (239,0x1e20e105a02640e206102800d0040011), (318,0x15501e20e106403041680b0054028013208003881a00c205e02e01600a004902000d00600290108044014008), (367,0x12908003c41b00d506782d014009903601800a004101a007803800c), (472,0x6a033016809003e81340920340180080022008), (609,0x1f00e105a02640fe068030812406e034), (838,0x5201900b403401840aa05002780d0052008), (849,0x1f20f106482d0068018), (931,0x12908003e41e20e807083341680a004c81c40a0034), (1030,0x2900d606402d00d00500248110068008), (1040,0x5201e20ec07083581aa0c805a02300d005002480d0010005), (1085,0x3b81bc0d0067822410e04e), (1126,0x1e20cd06102881400990490244114010), (1237,0xafc0f106683081440a004c8248114010), (1250,0x11008003c41d00e105a028413207102800d0060008), (1305,0x1fe0e106f82d00ac034), (1360,0x2fc0fe04001fc0ec071030815c07c02f), (1398,0x2520f907883a01aa0b404c82400e20600280104068029), (1417,0x2aa04a41b00a004c8250114088043011806e02600c0038014008), (1435,0x2e00f107082e01680a004c81c40d0061028010006802f), (1473,0xbf03f81ac0b405702000ec071030810406802f), (1528,0xafc554094044015009004501a00c205002481040600290100044014008), (1580,0x57e2aa052415009004501a00c205002481040600290100044014008), (1583,0x1f20f107403601aa0b805a01f00f0034), (1610,0x1e20ec07082d01180540248114068005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd035c81b040d6e06d10385804bc08c205d105f783a6c045607f900118212c0d9e00ef00e082d74190e06df02e4c17241c7101c1809d835d4185a0ea68011c03340d92100707d483abc0e920b3f002a8013c008e06d100978174417de022b03628088c08c2070b03b3806a403be06bb0544831240d9606b9035f81adc004606eb0753820cc065a077f03be820ec0dbe075900e082274214a0829039181bfc187a08ab800c80aa40549089d83ac803b4055608cb05ec420ee0fca0461040b822741d6a0b3c8419c1b44200e06c907d483abc0e92035b04b583934217e05cd0351804ec1c720c8703674008e0d920055036881c2c200e0fa9075781aec15120c49036681ae40d8206b703b98249c1bda00ff085282d0402760023081d835bc12d60e4d02e6832c20ff306c503f281b540d9a06bb035c81b04109a05db078883d04060e07cd03cc81dcc1aee03a503b1c1e4c06c505d1880383ea41d5e06bb0544831240d9a06b9036081adc049e10130852829ac109a0721036283d04124d0149880381d240d760a89062481adc0d0a06070809404be200e01a9006681b2403be0fa9075781d240d760a89062481b340d7206c1035b81b4c0452068501278094c04b210b305c08404c214a0a6b085f828441052004700278004c109a07210362825ac01ca0ea7049381df4016607070739805240606012f07d0407a60dc201a9006681b2403be0fa9075781d240d760a89062481b340d7206c1035b83a64141e09ab042681fc408e60799036883a241f560ce706ef82aac0da60cf906f681e3413da0daf00a982a4c2192024f012982df41e8e0fbc80d4c03340d920fa9075781d240d760a89062481b340d7206c1035b812dc094604ad025d812e40d9e06d7036a81b741fba026907f883c6c05060ea70147804341e5e10a30368805bc135500cd87d483abc0d760a89062481ae40d6e05d101be803340cfa100700d4812dc094604ad025c81b3c0dae06d5036e805bc04d20e25075283fc4153d01a98066819f4200e037d00ef83ea41d5e0749035d81ae403520685036981a1c0d560e6d01e480ee40dba06c700f4842fa0d5705d103fb81fe4191d068782e881fbc080a090303fb8323a0d0b022900ae843220cfb037d02e881fbc151206cd035d81ae40d820e9905078438c0cdf07db0202406a61512024f02848438c1d32024f028480df40fde0fa9075781d240d760a89062481ae40d6e100700d481b74217e0ff1016c80ee414d6082900ae839b40d8a0393036981f2c1c3d050981be817440fde0405054f80ee41f8206c6816cc401c0d760a89062481adc21c60ff10809406a6200e024d01be8174403be0fa9075781d240d760a89062481ae40d6e03c9054f839b421c6062b03fb81fe40d460c8f036781b4c02de1075006f8404a019b037d02e881fbc03be0fa9075781d24151206cd035d81ae40d8200cd036e812e4079202d90475807940fb606cf06ea83f7402de01a908648093c1fd60509031bc11cc20490509812a8093c049a04b901be81aec11d6090302e881ae40fee0c8f036980f2403ca06cf07ee81b040d9a0a8903ed837541f520eaf062481adc1fce0039027c834fc0da20e2f038584234003206c7000182cb409f707210753413e60d9e0fa9036681aec0d7206c1035b81b541c7e0f56816cc03340dba04b901be8077c1f520eaf03a481aec15120c49035b8438c0c560e9903518401c0d9e016f00d484324047b101300f5c037c1fcd01a983678401c0ba206bb035c808a4045606d3036282b4c199a03d701f1820cc111606d7064781b7c0daa0193026983772019b037d02e88077c1f520eaf03a482a24019a10e307f881a1c1d32100707f58093c051202ab00f481b1c11fa03d5011582fbc0da20d3f036a807ac035204a306bd80a0a03d70469035d81ae421920c7506f081404047a06df026c822aa03d30289003d8093c151210e3074c8401c0d0e0ff101be8174403be0fa903a483cec1e6206d5069f81b4402ce0767038582fbc16ea022900238013c05be06d28066c0df40ba20fa9075781d240d760a89062481b340d7206c1035b807a4076e03cb03638033403d60e990426811cc21d60ce706ef82aac0da60cf9084b837b40d8a0daf04ad407ae076e06c701e580f2406fa05d100ef83ea41d5e0749035d81ae4200e0feb012780a241e760f31036a834fc0da20bef0114808ac0da606c5056980f5c07c6088a80f4c0df40ba207ef00ef83ea41d5e0749054481b340d7606b9036082eb4080606df03ed8240c0fee076506ea807940d9e016f00f4807ac0d8e08fd01ed80f841a3e0295016c8128c095a04b9036b836cc18a102d9880381aec0d720c8f041881b4c08e60dcc80f5c05bc06fa05d100ef83ea41d5e0749035d82a24189206b9035b802841862024f01448391c1e760c8f0369407a60e9206bb0544831240d7206b703d48279407ba06c503638347c0142024f06184079606fa05d103f7812dc03c3046d08124077e1f52063700f281b3c0d4606dd01798084c03d6017100ef841f400b601e9036481fbc0ba20fc3037080b240ff606df013e81d9403c20a9e813ec0f2c0772027c80f3c457c0d8d01e180f5805c403be005b0364818dc03ca06cf035181b7405e60fa90109841f403d207ef02e883f0c0dc202c903fd81b7c0fee0903039f80144009201e100f381b340d7206c1035d8212c096e067d01fe80d740f6e07a9038a83e84053a02a5015a80b64166e0c9d047e40b260d920405020180edc0796027d83638459422bd01eb831b807940d9e06a3036e80bcc0d9a06b9036081aec10960a89074c8283c203e07f101bd81e6c19aa115880f2c3ea40e9206bb0544831240d9a06b9036081adc1fba0215034d805a403d60e990507821340fe2037b023981f6c0e1e079b03cb82f941556116103688249c0da606c503b3803c4045a0249012a8095c223201e50099407ae02d2069b07d4808541fba0eaf03a481aec15120c49035b8077c03d6107d002d807a403ce01e1036481fbc04f9) (ReplayFast.packedGroup 2 0xa6b05ec8220c008e004f04268324c0d8a00b3014d81df606060fa080e0c03340d9201a900ef8008c17d206df03ac81d940daa100707d483abc0e9206bb0544831240d9606bf035b8174421920d1f074d8088c113a07f90852820a4167e0735039081c8c008e004f0753830f40dfe0d4104414008e0daa100700d483ea41d5e0749035d82a241892))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7728011c401c035200cd03648077c1f520eaf03a481aec15120c49036681ae40d8206b7036a8008c08d20be9036f81d940eb201c1036981a14049e0253015a82e042026) (ReplayFast.packedGroup 0 0x4be0d8206b70369804bc0d0a06d101278404c103210a505d1807061bda))))
def a2 : List (Nat × Nat) := [(17,0x1e20e106a02d014009904001fc0e206802800e0068011), (102,0x1e20e106082d013208003f81c40d0034), (151,0x55407883841b00d506703081680a8050026412408a04001fc0e2068030014007003401800a4022008), (164,0x1e20e106c033c1680a805002000fe07103401800a004f01c00d0052011), (212,0x3c41c20d905a028013208003f81c40d0034), (224,0x6102d01440920450210052025), (239,0x3c41c20b404c81c40c2034), (240,0x10007883841b00c906082e01600a004902280c0040), (242,0x1e20e1064830417009904902280c0040), (243,0x2f00f805b02d010007f0340160070034), (244,0x3f81e20e105a028013208003881a0068010), (245,0x15502e20c105402400d005002481040720300148044014008), (286,0xaa817106082a012006802801240820300148044014008), (318,0x7c03841820b905a026410007f03401840b0034), (356,0x4001f00e105e02d01600a004c82000fe0680308160080034), (364,0xb883841820b405401e40d005002080d0052011), (636,0x2900d806a03381900b805a02801380990340140068018), (637,0x5540148094014006), (644,0x12807883841820be05a0264080034), (740,0xfd07883841b00d005001740aa04d), (744,0x5c41c20cf05a02640d005001c00d0060011), (795,0x10007883841b00c105c02c014009204882280c0040), (823,0x4001820be058028011a040), (830,0x7883841820be05a0264068010), (834,0x2e00e106c02d014008003f81c40d006002780d0060011), (835,0x7883841b00cf06082f81400920450180080034), (853,0x1e20e106c033c1820bd0500248114060), (945,0x6c029c14009904a022010e018), (958,0xb4057824411e05a01d00d003c01c), (1020,0x1e20ee07083601a80cf05a028013209103880d005c011), (1109,0x1f809004001f40f406c02e01400780300088038018008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47037083f0c0d92019500ef83ea40d9a06bb035c81b040482021d0109808540dba06cf0425811b40d460a83080f8234c0c5a005502ed818cc203611308152c011c0dc2019507d480a94043a0213010a81b7420b61041036740a960da60fa903a481ae41512037b074c8401c0d760c49035b80dfc02ba0a5d003d80dd406da0047037083f0c0d9205c300c9806541d5e06cd036082cfc217e00a907f881b7420b60573029f814440a16088705818013e0b6e04a302dc4011e032606d307d483abc0e920a89002381b74042600cd036483fc4009e037f01bd83a64200e015d059f4013e0da60a89036681aec0d7206c10027809de02a6015d00edc26ac0da1004f802381b7403260fa90109803340d920ff10369808a4032a01df075781d240d760a89062481b340d7206c1035b843240046024f012b83a64141e09ab00f4811cc0da205c3046981d9c2062108e8023c1b4c0452019300ca8077c1f520eaf03a480b6c0ec2021500ab81c642192004f0023818fc216601e88027c1d841fba0fa907578064c05b60749010a8077c0da6015700ca808a40e3210c90127842fc078202550126813ac0b9a06bb0544831240d6e047302a8811a41d3206d1001181c2c1fe2001902c98000c0af20ea7065481b5a008f076107ee83ea41d5e0193016d81d24042a01df03698055c032a0229038c84324049e10bf01e08095409d605cd036681aec0d7206c102808011c109a096b050e81ebc09f1004780ef806541f520761010a81b4c02ae04eb038c8064c0e9202290864809541fba0eaf016d8093c217e03c102e68140409aa050300ed843b4106202d7035d82a24189206cd035c81b040d6e0e9907f38008c01aa00d900238026c009e07b902768139c0f760a5f01d780b1c04ee06d68027c1b7c056a06cb036681b040d7e0d9f048682474009e07a1026c832ac0549004f854483a640dbe025507d483abc0d7606b9027c81ea41a7e0713002741356167204d5027c41c660da6076100ab83ea4042a0fdd00c981c6405b605cd01148077c1d5e0749035d82a24189206b701bf80dec06da0375083a83a64167e0fe7082a801ec01d2009b06fc8391c17de0249036f81b440e820737039d843b408d200730071831c4018200bd036281f9407260a15086d831cc100607db044f41d8603260719016d817340da60fa903a481aec15120c49036681ae40d8206b703678212c08da06a3028b82a0c14ae101f08968015402ba05db000b803a4207e06c7084480db420850719816d83ea4019a062b010a81a8c0d9d02db80ef83ea40d7606b90364803340792021500f281b3a03270193016d80b9c05c206df036481b740b4707fb0121c0df411d50193811f8090c032a0fa9075781d240d760a89062481b340d7206c1035b81b841f8606c9017a81b74032606cf0425811b40d46051705418295c20b6101f0896842fc00aa05db043b4064e0dc20fc3036480bd40dba01930275c18c40d45019387ee81b841f8606c9017781b7c05ea023f01258090c032a06d300ef83ea40e9206bb035c813ac06fe037b01b680dd420ea0e05009281b540d1604cf00c9811a409a20507864f81b5a09d70fdd037083f0c0d9202ef036f80bd40dba023f01258090c032a01df07d483abc0e9206cd035d81ae40d820be90256842fc025204cf036a83d4c08e6055105764133e0da20fdd017a81b740da60fa9036681aec0d7206c1035b829cc1c7e0d79058381dcc067a0fd706cc412b617ba057302a8814fc0a22050b04698140c180e04d50251c0fbc114d0195825c81b74032a02f5017084572032b0fa9025d812b40daa04b7036781b4c09720d7100ab83f740d16012d0147804a40dba0367025183abc0e9206bb0544831240d7206b700d4837ac0dc20fc302e183eb40d9208ed0852829ac14220c2d007280a0c0dbe0ded03628249c17220c6f072183ed40a660ece80bec1d9403be0fa9075781d2408c2017d025b812b4097604b900d481b3c0daa06dd037083f741b660fc302988332c1f5a02810364830bc051205a3045a842fa02fb076500ef81b340d7606b9036082f440dc201e900668133c0d9206d500be81d6402ce016f036881b3c17d2084b02698153c0a2e0ccd058f81b740dae0269071d80654150904d383678342416f60d428267c077c03520bd100f481b340d7606b903608133c02ce016f036881b3c1a7e084b02a7822c2099f01df023083d4c1f520eaf0066806a417a201e9080380a6c0eca06c903a481aec15120c49036681ae40d8206b70011802a41fe200a7036e817340d460a1d0569833340a060d3f036782134099a06d7027581b44167a070b03898013c21920d1f074d81b140fca07c301f680e8c106e0311018680e4c14be001905a282492009f06d103858401c0eb206bb0544831240d6e0257015a8440c18660047002783e8202fb01df00d4803340d92002307f881b740b9a0ccd036b811840a060ad307d48029c0d4606cf06fc802a4200e0749035d82a24189206b9035b81b5403260ddd026982cf402fa10c9012a82c1c1a8a0267808683a9a02fb0819036a811840d9e100707d481d241d36022b03fc81b140fca07c301f680e8c0622030d0227830041a860a4900a4c1e740895012f87a98133c1a2e017d0152823040eda07610059c252404cd00238803806a4019a01df07d483abc0e9206bb0544831240d9a06b9036081adc0046012f0230805240ba20f53086481b7c1d36022b036280a6c016610a5041481cd40e42039307538249c0dfe0507007480064109a0f408283c1b140fca06c900ef811841ea606df03ac83ea40e9206bb035c83d1c17160bfd04ca8214c0f8608bd018780b06167a01b784458141a016700cd03648077c08c20f53036f81d64046e01a907d481d2401da0289015583d1c01c20719005980b04057a004f01528133c1962050702e68253c09d606dd014183e84033a01b7085381b3a053706c903a481b1c217e00ed081a404be0046100700d48077c1f520eaf03a481aec15120c49036681ae4025d) (ReplayFast.packedGroup 2 0xe0706fe4139e09b202a5002381b841f8606c902e18064c032a06d300ef83ea41d5e074901d08416c0d8e10bf0127801ec01da04e700ab84324026e107505e281fc408e607590280c433c0dbd04e787d480e84008e06e107e181b240da60749035d82a24189206cd035c81b040d6e06cf0425811b40d460a83080f844b400aa05db05a141366054a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5510281813940dae010500ab83f7409da08d30876814fc0aa604d900c983ea40e92024f003d804a404920b07008e808b40daa019f0362834fc143a088b081c82aac15ee) (ReplayFast.packedGroup 0 0x19f80ef80654054a))))
def a3 : List (Nat × Nat) := [(17,0xf107082d014009904001fc0e206802800e0068011), (35,0x78838419c0b404c81fc0e2034), (39,0x4001fe0fa07b03b81c20b704e024811407e), (89,0x3d00f007503901a80cc06402a0108068022), (151,0x17c07c83c41c20dd06a834014009904001f40f006c03501980c004502100f0068022), (164,0x3b01a00cd065031010a04c), (190,0x3c41c20cf05a028013208003e81c40d0034), (201,0x78838419c0b404c82040e2034), (202,0x7883841b20ce05a02640e2034), (207,0x12908003fc1f20f1074838419c0c806102d01440990490244114088038813c092034), (219,0x3841bc0d806a83401740a004f0248114060), (237,0x2bf03c41840b405102801320920450130068010), (289,0x3e41e20e106082f0132040), (307,0xaa8057024811c014004), (315,0x57e07883081680a2050026412408a038814409e034), (333,0x30016c0b405401fc0fa07103400d0052008), (338,0x78838419c0b405082640e2034), (352,0x7083601aa0d006782e814009e04e0248114060), (365,0x1f20f107082d013208003f81c4080034), (593,0x7f83841be0bf05b827012408a), (598,0x2000ff07e83e41e20e106c030816e0a2050026412408a03f01e00e2060), (615,0xa403fc1b00ce066032016809904081c40d00550280124082034), (617,0xe8070836019e0cd05a0220090034), (618,0x2900fd07c83841ba0d806803381900b805a02801320680300140068018), (620,0x78838419c0b404c81c40d2034), (627,0x1f20f1074038419c0b404c81e00e2034), (629,0x7c83c41920b404c81c4092034), (640,0x10007883a01a00b405801f00de034), (643,0x1fe0f107083701b00d005a01800ac034), (721,0x3f41f20f10708304132040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d70569843b401a606e1023083ea405b6017d00f481b7c200e0be9059c8135c0da206d500b38008c014e06a305e981b3a019b0137006981b84008e01df07d48084c05c200cd00be807a40d9206df07f882fa4004601670368404de01a606e107d4812dc097206dd076d80b84035100d380238118403be0fa9075781d241f860ccb05e881b2421da048d025b812ec097206d5036781b741db60fdd017a83eb402fa06df05e58135c0da200ef00b08046c0252013f047b84292008f01df07d483abc0d760a89062481b340d7206c1035b81b4c032a0193002381b841f8605c3036480a9409b200d3036e83eb402a6013702a88154c0a7e08d304188140c21da04e5027681b5c02ea019d00d3809dc025202850425820bc0d9d028587d483abc032a0047037083f0c0d9202a5026c8034c0dba0fad009b8154c0a7e01df02a88234c0b8608310281813b402ea019d035b81ae40d760a89062481b4c0326015308768069c04ee02890362813940e920285059f8015408da03f104b581ebc114e10db057b8120607220cae8236c1b5c0dba0fa90363839341bea0c9b036783ec40da90285826c8034c008e06e102e18077c032a02a5009b815440a0604e5036b8064c0dba0fad07d483abc1f8606c902a9814fc11a608310276805d4033a06b7035c81aec15120c4903698054c21da01a7013b80a2413e606c502ed80a141c9a035d02ec810de186a0e508142c1b140d7606b901f8825ac135a0d4303bf81e5c215a10dd07cb409de0d8a06d307d481d240d9a06bb035c81b04217e10a5041480fc41bda039307da832bc1056084d02ed81ebc12d501b3836283ea40d760a89062481b340d7206c1035b8093c202610b3085f820a4109a096b01f880e4c0f5e082a80d3c1d242135019d80ca8011c0dc20fc301528034c026e055102a98077c11a605c30281813b402ea10ed03698054c0dba0fad026c8064c1f520eaf03a482a240d9a06bb035c81b041d32084d06ef82aac1bda06c5084c8429202eb06d307d483abc0d760a89062481b340d7206c1035b82a041c020a57036783a64141e096106fb821440f320ddf05558393419f2079104b583ef402bb0481021c404de0da602a500a983ea40d760a89062481ae40d6e013705408380402e90153854481b340d7606b90360809da026f0fa907578011c0dc20fc3036481d2409b20137085f80a24049e00d3072681b74054a05c300c9806540da601df036681aec0d7206c1086483a6c045a06c503f28382c0da201530425811b417ce0faf08678157409ca070b036f81f7c1bea0f8708194054e008e06e102e18064c1f52074900ef80a94032a04d9075783f0c0d920137085f8093c21920e9b0369808b40d8a07e5070581b4401a606dd07d681b1c01da01530144804a41c9a06bb0544831240d9a06b9036081adc0d9e0a8706f58069c036604e5036a8140c0b660a7b0747822540a96057f02c080a141a860dff07a581de414920977042b4054e0d9205c3035d81ae41d3a00e505ec81b7c102e0be903688054c2192022d036283dbc0a0a05ab057d404de008e06e1006981b741f5a04d9015283f0c0d9205c300c9806540da601df07d483abc0d9a06bb035c81b04026e06cf0425811b417ce101f021b8234c09da015d0896843b4095a04e700ce8382c0aba03ef03688205c11160a27036f823d40da904e783a481aec15120c49035c81adc1d360533012481b14099b024f0535412b602ba0749035d82a24189206b703f881f94202606c5011684322033b046d02e18382c0aba06d103e78289c206209b507df404de01a606dd026c80a94008e06e102e18064c032a06d300ef83ea40e9206cd035d81ae40d820157009b8093c025210c9074d808b40d8a07e501f88382c0da203b5036b80674020a082f00918212c0c6210d904b540ed609ca019f82c1816ca026f06e107d68170c1f520eaf035d82a24189206cd035c81b040d6e10a50535820a4185a0ded036280e4c1d4e0fb503f2814cc07e203a7037f8382c0f9e07cd0368815741baa04730236837bc1eaa05b300ce804be0b0606d68069c1364008e06e107e181b240b86019507d483abc0e9200d3081583eb40d9e0fdd0097804dc217e03c102b98067c0b310137809781b4c008e06e107e18034c205606cf00ab83f741f5a04d9015281b240b8601df07d481d240d760a89062481ae40d6e007b0076804a40e8e0137057c81b4420ea06df0543811cc1ea1019f82b9819d40d760a89062481ae40d6e0a6b041481b140c8207e5029980fc4074e03b503e18208c0ce20eaa8097c1b4c008e06e107e18034c205606cf00ab83f741f5a063d026c80a940d9205c300c98065403be0fa9075781d240d760a89062481ae40d6e055102a9814fc0b1e08d3028183ae421da04e502768184c0dae1013041780924025201250116842fc214a06c5030481cd407e20c39000c4034e09b202a5002381b841f8606c902e18064c032a06d300ef83ea41d5e0749035d82a24189206cb035f81adc09ce0551028b8234c0a0606cf0876813941fba0157036b80414033e0e990256837e4217e1013059f803b4025202ab012482234160e021f011281b541ea60f47036f8034c025d04ad85448067c1d3204e7028b81b3c0da6004703708170c03be01950152815440a0604e5036b8041402ae0fdd02768234c21da050b0288813641f8606c900c983ea40e9206cd035d81ae40d8203c102b9812b4110e06df03ac83a7c038606d5069f8222c099a0d17036880fbc1b0a02b505f74070e160e01c306f14182607820a89074c81b3c1fba06d307d481aec189206cd035c81b040d6e0a1d046880d740daa0925065780d0c1f6e0ca080cfc1b4c09ce051703678055c1fba01df00ca8011c0dc202a502a88234c21da04d907e181b240b86019307d483abc0e9206cd035d81ae40d82084d00cf842fc07820573025683ebc110e06df02ed818240c1e075904b582874054607af0157813e2033f06bb036681ae40d82084d028b81b3c0da6004703708170c033d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2301bd83a64200e036d01be80dfc1f520749012080874042a09c503678410c2081002380238118403be0fa9036681aec0d7206c1006981b84026e00cd036e8173415a6017501738008c0482021d010a81b3c203e084b035182a0c11ca05db0319818b400aa113080bac1aec0d7206c900a9c1aac11d5002380ef804dc008e00cd036e81734199a) (ReplayFast.packedGroup 1 0x69c440c0b9a0367002381b340d8209c502c982f7401d2057702b68285c193206c504f6808ac0c9e00e28066c17341512))))
def a4 : List (Nat × Nat) := [(17,0x3c41c20b405002640e2034), (35,0x3c41c20ce05a02640e2034), (102,0x7c83c41c20b404c81c40d2034), (105,0x15501f20f107403841800b805b82d01500a104c824010007f03c01c40d005002080d00600290100044014008), (151,0x1fe0f705b82d00ac034), (169,0x7c83c41c20d8067830414009904902280c0040), (174,0xdd06c03541a00c90630254110048), (207,0x8003fc1dc0de06b82f816e07e), (211,0xaa80a804502000e206c034014009e03801780a4014008), (217,0x17107f83b81ba0da06c02d01600a80500278132068028010407003401800b8022008), (225,0x1f80dd06402000fa07403601a00aa0500248118078008), (474,0x8003fc1dc0e106b82f816e07e), (539,0x7f83581a00b6057828013c097048822005c016), (576,0xce05b82bc14e09e048023c09e011), (614,0xaa817105402280d003801780a4014008), (627,0x1fe0f107782d015008003881b00d005001c00d0052008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23036c8011c00b606c903f78015c20fa100707d481b74042602f303a481aec15120c49036681ae40d8206b704268118c0bd2001500c0807a40512019d08a5818040daa0a1b02a7806a4080a040301db81b1c135206d7057181054082607730493825bc0bae0b4080d4c21340faa07db04e18217a033b0fa9036e8084c004606d900238016c0d92018100f4841f402e202f300ce806a40da901e982f48401c0d760a89062481ae40d6e0feb0535820a40d8a05dd00efc14d4139101a9836e81b3c035606bb036681ae40d82084d03648401c15120c49035b804a405120ba705a8823b4050206d1049381b7c1e96081903cd834740b9607fb056583b2c060a0c1880cec1b74004606d90367806ac03020fa902f48181c08c60047002d81b2420fa017108038084c05e60749035d82a24189206cd035c81adc033a03b9036382ddc02520289085180a0c1bea09a908af817e40c22049f0370817140a6204f3024b8124c08ae05b302dc811e40696060301fe8204413ce08c3072e406760dba0023036c81b3c0356018107d4817a40c0e0463035d81b340d7206c104268011c00b606c903f78015c20fa017108038084c133e0e8f036f81b5c033a0e1506c9831f4037a0c7a80cec1b3c0d760a89062481ae40d6e0d43049281e5c152e032b009480c1c031f0a6b0362406060d7606cd035c81b04109a0023036c8011c00b606c9002b841f402e2100707d481b7404260a89062481adc129a00a1036382b0c030206e10367806ac033a0b1b0747827f40bb21125036b82494031e01cd0134834ea033b06dd001181b64008e005b0364825341f5200a10363806040d9e01ab03f7841f4133e06df023181aec0d9a06b9036082134200e0213036a8318403760ddd040c831f40c0a079b06a180656065a00d383c0828b2008f0023036c805c4200e0fa9036e8084c05e60749036681aec0d7206c10899821340fe2060702ed8011c0d9203790069825340142099f036381b7c158606e100c081b3c03560193036a83f141bba025f07118347c0d890193836781b640d9a06bb035c81b0416360e8f089281b5c0307020506454060606f205db035d81b340d7206c1042683ea404260023036c8451c026704b104fe8447c06b500d3801181b640dba113303038011c0d92037907d4817a40bb607f1035d81b340d7206c10426805c4200e0213017981d2415120c49035b8034c0d9e114b080781b541436054f02a3804cc1fd60b770874404ce0d9e04b101bc8118c0fe206bb036681ae40d82084d080381b740db2007b009d805f4033206d7020f82b8c1656112d020a8104c0da20b87009981dcc037a096f036f81f6c12d1017d8144807fc0dba06d900f680a04202e105d07a581b7c02ef07fb02d24034e004606d9036e844cc0c0e0047036480de41f5205e902ed81aec0d9a06b903608213402e21007010980bcc03560601006983fac03fe01290144807bc03da0bc1085180a040506060b080b805dc0bee05f907a58060c0c2206d5036b8127c1d1e0ad701a58121a01a70fa903a481b7404260023036c844cc0bd2017108588181c008e06c901bc8118c0d7606cd035c81b04109a1007017982a24189206b7056581b7c0eca0249074d8033414d60829036281774139100cd836f81b740db201ab03f8807fc051202ab07f1807b4050206d106c980a7c0542081908898350a008f0fa9001181b64226605e900b88401c042602f303a481aec15120c49035c81adc1fe205f505c084514229e1151012480384112e06cf039c828440ea6075700d5807fc00f60129058e807bc1b16001b038f80034010a0dc28011c3ea40e920a89036681aec0d7206c107578077c008e0461001180dfc06f6037d074c81b24200e00cd036e8084c05ea0ff1081482cfc1f660897057c805bc0da206df0367813441ee20ccb082c81dca019b0a89001180dec1d32100701be81b2406ea036d01bf8011c08c201df07d483abc0e9206bb035c8033401a602e7017781b840dbe0531066582abc09a210bf0368804de00f60b748069c04dc019a05cd05448008c06f60e99080380df40d92037501b680d9c06fe004707d483abc0e9206cd035d81ae40d821055059f83fc41bf200d30370814c409d2105b02b9814440a16016785828221a026f0a89001180dec1d320047036681aec0d7206c100b78059c22d100d38066817341512002301bd83a64200e037d036480dd406da037f00238118403be0fa9075781d240d760c49035c81adc167e0df9005381a8c0d9e00d302a9814fc0a8e0137063c8312c1b7a0a3b038781b440d8a0311063983bfc18d2017581f680e8a026f00d3029f8154c1f52002301be81b24019a037b075780dfc0e920a89074c8401c167e0df902e680dd406da036700238118403be017508768332c026d017580698142c0a220547029f8154c1f52002301be81b24019a037b075780dfc0e920a89074c8401c167e00a7035181b3c0d6e06bb06248440c0b9a037501b68011c03be06cd035c81b040492022b00ba81cfc0eb206df04b28169c113e0957026b81b44161206d480bac1b14024a00e9003d83ea406fa06c901bd83abc06fe0a89074c8401c167e00a7035181b3c1bf2105501b381aec189206cd036081adc01c600c1015e83bcc02ea06d103858250c0e420ded003783a9c0302058b02bc815b40dae09d1044681f1401de00f3086c80e8c0daa048701888130402f901818154804940d9e0887079e82c1c0daa056102b283e9202fb012503678162c0af2056d036b82234021a00ef007984364023a093b036a8122403020eac80bac1b140552007b02e682a2406f60e99080380dd406da0367023083ea41d5e06cd035d81ae40d82102d0634820ac0f86039301c8801cc1a86072503ce83ad40fc206df03f980a9c15ba0e9f0612404de01d2007b036481d240d760737039d81d9c00e600e3036880304017a09ed081680e4c105500d387d48008c06fa06c9006680dec1d5e037f03a482a241d321007059f837e420aa06b7035d8312401a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfa9036e8084c05e60a89062481adc080603cb01dc80f141fd606c7003d80a24135206d7020f806040dd6077101978104c1d4e0dff01b1834f41e0a043b019c806ac0a7e115f0370813cc1a46045300028394a0303041f02588117410960fa903a4831240ee60927019e825bc0e1209b3047980ccc1faa09e505a083984082a09eb0286810ea002b) (ReplayFast.packedGroup 0 0x5835c81b040d76084b000a8008c0db20047002d81b240fde0057083e805c4200e))))
def a5 : List (Nat × Nat) := [(2,0x10007c03c41b00d5068033c1920c205f82f01680990388150068011), (10,0xf8078833c16809904881c4068011), (17,0x1e20e105a02640e2034), (35,0xf8078833c16809903880d0040011), (102,0x4a41f80f807883801a00b4050024411008003601a00a004e02480e0068020), (105,0x7e03b01c00d4068033413809504602140b804c), (153,0x3541920c105c02dc1680a004c8220068018), (155,0x4a41200710268080022008), (179,0x4001fe0f907b03c41dc0e607203781b00c205c028813c09c04902280fc078), (186,0x7702ec16e0b005782a811c02e), (187,0x4001fa0f4076037018207c), (190,0x12908003e01e20ec07003241820b404882000d005802800e0068020), (193,0x14907001fc0fa06102b8140092020), (199,0x2aa04a01680ae05402280d003801a00a4014008), (201,0xe006a83201700b705a028013208803f81f40d005001a0080030008), (202,0x7e03b01c00d4068033413209504602140b804c), (212,0xd5068033c1920c205e82c01440a004c824812208a), (239,0x3c419e0be057829812202e), (244,0x9403c419e0c105a02440e206801c00d0052011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2808152c0a340406029f0544800141d3206bb035c81b040d9a084d067680de40d9206dd07d483f7c06d20023036c841f4042602f300cc827cc22aa115700f680a861e96054f02a38144c0a1a1017082e8385c0dbd029f8544800141d3206bb035c81b040d9a084d067680de40d9206dd07d483f7c06d20371001181b6420fa0213017981d24189206b7036783f740356028b088c8428c002a0d43049283cac0e0e0a9703808044c0d8a06d7063681b840a6204f3005f8080c01da028d00f6807bc105211230890402fe0dc206c9035d81ae416760897036f802fc107e029382de816d2051706c9036c80814025a0273858e807bc01c20897038f808760ea610228023c13cc13450015854483a640fe20e1507c98003e01e206d08002c3ea40dba0213001181b6405e60749035d82a24189206b9035b8401c02e20047083e8016c00920051036480054000a06cf00d58030c0daa000f010e80ee4078a06c705bb804a4051210a30141837d41352115f01398127c085606e102e2814c409e605b301f28124c0d8a033d07e483154124a0dd9022940876004606d9036e80bcc1f52021300b88011c20fa0057002d81b24002a0005002480144018606d50007808740fde100703a48267c0dbe0765012483a6c05160ac303708347c0d8a03db0528820dc0722038901c98350c10520129013b40a2e0d9e100707d481aec15120c49036681ae40d8206b7036380a2c0252028f05bb837d410fa0e8e8145c1b1c0d9207ef04cf81b7c0dba06d90367806ac200e0fa9035d82a24189206cd035c81b040d6e10a30145821f416ee02890141837d422be0273024f810ac0dc205c502798300c0b6603e901ec8226c120609a68145c1b1c0dba06d90367806ac200e0fa9035d82a24189206cd035c81b040d6e0b1b074781b5c1bea0e97054b80a4c05120925075383b041bda0793019b81c241f42007903aa80184127e06c50143c1ca40749021d83678401c1f5206bb0544831240d9a06b9036081adc04aa02950809821f4078a0b1b0747844941be9000f801181b640d9e01ab002d81b240fde005100248015c20fa0171080383ea4042602f303a481aec15120c49035c81adc129a00a104cf81b1c0dbe0ac303b281b84043a0409055f823f407c203dd068f808ac17aa025f0007800041a6a092507d0837b4050b0755066b408760d9207ef04a68267c0dbe076507d4802840d8e06cf001181b6402e21007010981d240d760a89062481b340d7206c1035b81cfc0f96021d01268093c04aa1125058d821f404ee07730493837b40f120709073380064127a007f03c281b1411fa03a8813bc1b3c0d760a89062481adc0dd6032f075382b1404830a97036b408760d9207f7048181cfc0fba0fa9005081b1c158606e103f782534133e06df03b281b3c04260023036c80bcc0e9206bb0544831240d7206b701248347c1d3606c5047e82bd4153e030d0187815541a86092503d480cbc0e2a0ac507d081b5c053a0a9701578444a018706dd001181b640d9e01ab036481fbc02e2100707d48084c05e60749035f81adc0186094d00508267c0d8e06df071d82b0c0eca01bb0370834c4050e021d039f80a8c056a02b3012480afc158d021d836381b3c0d920171080383ea4042602f303a481aec15120c49035b81024157e08fd01f08347c0456025505ea82d44028f000107534030e0dba0023036c81b3c035606c903f7805c4200e0fa9010980bcc0d7e06b700618267c0dbe0e3b03b283ccc037602b7069880a8c0dc2073f06014030e0dba0023036c81b3c035606c900b88401c1f520213017981d240d760a89062481ae40d6e03b901e281b1c16ee0129014482d4417d60f33014083cc4124e06d1036f83d2c0dc2079d03fd82b2c07d20ecb04a840016004606d900238016c0d9207ef002b841f402e2100707d481b74042602f303a481aec15120c49036681ae40d8206b7022e80014034600c300a380674077203c5036382ddc05120f33014083cc40dbe0f4b03708205c0b9607fb089782ee40b51019d801181b640dba01a300a381b340d7206c1035d8212c0d9207ef07d48084c05e6074904cf81b7c1c7607650799806ec1dc60289015b81b5c0546097b06b281ccc22390147836481fbc1f5206dd01098008c0db202f3036681aec0d7206c104a680284133e06c7036f82a9c228100c38002811740d9a06b9036081aec10960023036c8011c00b606c903f78014400920057083e83ea40dba0213017981d240d2e04b1032b83ff40a9e054700a382534153e00c302014051e0d92100707d481aec028e028907f58429410520a9f06f680ee41bfd0147836e8068c0d9a06bb035c81b041e660283036f81fec1dc20963057181b5a000b045d036681ae40d8206bb042580054004606d900238016c0d920057083e805c4200e0fa9036e8084c05e607490544831240d6e06d5025880014159606df03b280604028e032f020980d8c06b6096b01e581b1c20260b77012480a241d3609a9036b8107c1a7a043b00d582e640a9e0fc708af828240d3a06e10248816ca028f0fa9036681ae40d8206bb042581b5409620181001181b64008e107d002d81b24000a0acb036f81d9408ba0015002b805c4200e06dd010980bcc0e920a89062481adc0ee6092704fe810840e1206c7005082ddc2026007b01448092400320fd504d483a6c028e0453036b813cc12de06e10199809ac16820e1b020a82b8a030306530872400160daa04b1022e81b340d7206c1035d8212c004606d900238016c0d92005100248015c20fa0fa9036e8084c05e607490544831240d6e00c300028153c07f60401078181b8416360e8f01ad806ac0ca606d70197809a40ee60927019d839241e3500c3836681ae40d8206bb042581b241f5206dd010980bcc0e920a89062481adc0e7e07d503ed81fec120607f701fe8270c0dbe0b1b074781dcc124e076503db81b5c1bda033b019f81c240f5206c7038a802841352026f07d080a2c127e00c30661400160daa04b1022e81b340009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d701468194c0a3a0a0a8146c0a940dae00ed014f81b7415120005074c83ea40d7606b9036081b34109a0ced07ef8084c004606d903a480a34035601a3069e81b540826077306f680bfc17860e608146c0a340406029f0544800141d3206bb035c81b040d9a084d067680de40d9206dd07d483f7c06d20023036c841f4042602f308ab807b40542) (ReplayFast.packedGroup 1 0x54306e104f6802f4139d028d814f81aec0d9a06b9036082a24000a0e99042683ea4054a))))
def a6 : List (Nat × Nat) := [(2,0x7c03c419e0b404c81c4068011), (7,0x1980b40248114068005), (10,0xf106782d01100870248114068010), (35,0x7f83601ae0cf06302dc12c056), (95,0xa003c41dc0de06002d013c09c04001f80c203801a00c005e020), (97,0x1f00f106402d014009904801c40aa04001a0078038011), (163,0xaa802f008803c014004), (192,0x3c41b00d506783241680a904401c4068029), (206,0x3e01e20d406482e01680a004c81c40aa05002000d0030008), (270,0x2d013c05a02080f406801e), (288,0x5201ac0c805a01a00c205002480d0010007), (313,0x5802800e006002d013c08003081600a004101c00d0060020), (315,0x5201aa0c805c02dc1680a004c82140d006102800d0030008), (322,0xb881f40d803b01800bc04800c), (323,0x3b81600af053023805c02b), (325,0xa483801800b404f02000b005001c00d0060020), (326,0x14107c03c419e0b404c81c40a0034), (329,0x7f83f41f40f1077037817c07e), (335,0xf8078833c1900b404c81c40a0034), (336,0x7f03c41a00cf05f02d012208802080fc068010)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32381fb80c0c139a0328805ac1b240dc2012d036581b340d8206bf06cf83e84121a075307a482474131606c70488802d40e9e0587048c8250414d208d5039180afe196e06e2806ec008c0db200c1083e81fc4000a06d300ac83ea40dba0213017981d240d760a89062481b340d7206c1035b811c4057e09ab046c82aac15520851036881c3c0d8a0773067c80bec0ece022d01248094c04ae0e85006e81b241fe20053002583e84016209e2806ec095c04a20fa9036681ae40d7606c102388008c0db2107d03f882aa40ee60ded0544826ac0da20767042880bec155606c5046c81c3c13a60749018780b9c00a6004b006e8335c1f41030f8238821440d9a06b9035d81b040fe20aa903b981e440d6e0a8906248249c11b2070f03688153c0b9606df07f0831341ffd02e7836283ea40806040501dc828dc0d8d02bf82388008c0db200c1083e81fc4000a0fa9036e8084c0d9a06bb035c81b040bb6005b00098452c0c0202bf036a812c405ce06d103cd822fc166a08b1026e83474098a054f04cc8284c0f2207a903ea8395405df03d7020240b9e0dba02bf00608008c0db2005b07d4817a4200e0471083e81fc4000a06d300ac8084c05e606bb0544831240d7206b703b380b9c0dc20ac302e281b1c014201a7027381b1407ca08e103ee81f2c0fb60af502ae80e9c1522109702868396205cf0767001181b640dba0fa901098452c0daa04b1015f818040182001302f48176c200e0471083e800140da60159017981d240d9a06bb035c81b0404520ed105f7817e4049e0439020981dcc1bda09fd00a2c2cb40d8d00c183f88008c0db200050369805641f5206dd010980bcc0e9200c102f48051408e202bf01bc817d405ce0767038580bbc0dc2022900e882fbc04be10b1088883a9405eb099f036f40bbe200e0023036c800140da6015907d481b74042602f303a481aec15120c49035c81adc158605c5036380284034e0b770362801ec11c207db05c340b9e018206dd00a280afc0bea0379001181b641f52021308a581b540962060102388176c000a06d300ac80bcc0e9206cd035d81ae40d8206d103cd822fc166a04db02fc81b7c0eca0d1d00068266414260791076881f541caa0d23037040afe004606d907d4845440d91014587d4803040bd21007001181b64000a06d300ac81b74042602f303a481aec15120c49035c81adc0d9e01ab00a281b4408d6079b015f80da406f20fdf03648453c05160af903458046c0dbe06d502fb83c3a057f06b7035c81aec15120c4907d481d24004606d9036e80bcc04260005036980304200e06cf00d5805140da2079b0235820640fe20159019580034057e0d7d080b8275403f60205000d8376405b70709075340afe018207f1035b81ae40d760a89062483ea40e920023036c81b7405e60213000281b4c200e06cf00d5805140da2046b03cd80cac001a0c77036b817a40bb6015902fb82f0402520125000d81cd40e1210a5049383a940f02098280a2c05640ece070b054380954040a01250124807bc022f0145000d40306004606d9000281b4c02b20fa9036e8084c05e60749035d82a24189206cd035c81b040d6e0117036783f74035602bf036a80304135606d103b382a1c04aa02050124807b41fc6022d01148405c0dbe06c50370843dc023b0a05036440306022e02bf036a81b74004606d90367806ac1fba00050369805641f520213017981d240d760a89062481ae40d6e037101b480de41fbe028b008d82a1c023a06d100848206408d6079b020c824941afa00c1080b833ca057f06dd001181b640d9e01ab07ee800140da6015907d48084c05e60a89036681aec0d7206c1034680814134201ef07e281b4403a209ab037080de421f206c8808bc008c0db200050369805641f5206dd010980bcc151206cd035d81ae40d820117036a8450c057e09ab083d844e2057f0023036c81b740346047103f8800140da6015907d48084c05e6074901b480de41fbe06c9066081b7c029a02bf007081cec0ea6075701248097c163a01ef00e983e82057f0023036c800140da6015907d481b740426115508ab405360452113c808bc11c40fe20023036c800140da6015907d481b7404260749035d82a24189206b9035b812c4022e0fdd03188194c057e037101b480de41fbe06c9016d8350c124a079704e180424064e07d50392833e416ca10a5036f8254c029a0d53037040b6e1f520213001181b6405e6074906f68030401da10a4815fc1fc4004606d9000281b4c02b20fa9036e8084c05e606bb0544831240d9a06b9036081adc13560aab075c81b440d8a0ea5014fc1d9c034d01178258811c40fe20023036c800140da6015907d481b74042602f303a481aec15120c49036681ae40d8206b7008b80a7c13560aab04288274c0646106904b681b440d8a078d03c881c3c0a3a054f03b3808b408720249020a8093c04ae10d304fa80d8c12d206de814fc3ea4022e0ded02388008c0db200050369805640dba0213017981d240d82037101b480de41fbe00c101298080c01da09a5036b8108c13ba0a41028e81b4400ea076705de809241cc2022d084a403060d9207f1001181b641f520749035d81ae4167600e1044b81b7c0e7e09530370827b4207e00bd006080a36172a02fd04c081b1a022f04b1023881fc4004606d9000281b4c02b20fa9036e8084c0e9206bb0544831240d7206b706a1824941552079702098270c1e42037101b480de41fbe0327021c81f540e4a06c9067c8045c227600ed00a682cec1aa60f4d036f400160dba0023036c82a240d9a06bb035c81b04000a0e99042681fc419da107d0146805a402c60f7f036781b441a86113f040c8334c1cd2044d052040a3615120005074c81aec0d7206c103668213419da0379036481b741f520fdf01b480dc4004606d9083e8118c0fe202f303a480a7c051a0b3b00708225c0dbe073f015b844bc12a61142815bc2a241d3204630370827b4054b00bd00608273a05430a89074c8118c0fe2051d0323844bc0541) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe9b01168087c044a0229036281b841556055102aa80c8c016a03e501a580a0405060f4b03b580d9c0e4a0735039081c8c124e094903cb83d3c19ea09f500dc8099206cf06c5085282ba4067d034b87f8802b4153d033f819f83ea2016b028f0094841f40dba0fa9036483fc400a6004b014080a0c0ed600b5038781cd41666033f88528388400f1) (ReplayFast.packedGroup 1 0x5ac1b4c02b20fa9010980bcc0e9206bb0544831240d9606cd035c81b040d7e06b704d581b440ece0a87012a808140252028f009f809241d06))))
def a7 : List (Nat × Nat) := [(2,0x3e01e20cf05a02640e2034), (90,0x7c03c41c00ce06402d01600a004c824411007903881840b004901a0084020008), (96,0xf807882d013209104401c4068020), (110,0xf8078832416809904882200e2034), (139,0x22006f02f814009e0300100044018008), (142,0x3fc1fa0b40578280080034), (162,0x2500b605a02a00d003401800a4048008), (166,0x1fa0f107403401680b003881bc09e034), (326,0x6802f81680b0057824411008701b00d005c010), (335,0xaa80a804502000e2068028013c09a03801780a4014008), (336,0xfd078833c1920b405482200e204101f80d0052010), (338,0x1e20d006782bc12208803f810407e010), (347,0xfe078833c16808802080fc068010), (351,0x1ac41b407203501980c805a), (365,0x5540088034014006), (371,0x25c10006082f01680b0057028013206e02000d006000e), (375,0x8003041780bb05802bc140040), (378,0xf106082e01680b005001f0080034), (391,0x5302020f106603241820b405002441100710308140068010), (401,0x1fe0ee05802bc14009f048822005c010), (415,0x12807402d016009904402180d003801a00c0048008), (421,0x10006082f81680a003c80e4068029)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cf054f80ae40c5206b9035d82a2418920fa9035b8295c0c4a04b3001181b640fde0ab7036f80bb40eca08eb048181f6c0faa0749036780854035a00c3086581b4c04920e9b01ba801ec013201290155844642146062d031780994045606e104f3813c406ce0d430492827dc152e034f01e5c26cc0dad0265874d81b4c004606d9036481fbc000a0ab7036f80bb40eca08eb048181f6c0faa073f03ee80f240b9e0a9f035d81ae40d8a08fd08458304c13ca06e101328385406ce00f103fe821bc0da10375835d82a24189206b9035b80dd2057306c90002823ac0faa03c902e782a7c1f520749035d82a24189206b9035b81a8c0d9e0fdd010a802d40572024f01bac30ac1fd102b987d4800140d9203c902e782a7c0fde0ab7036f8008c0db202ed035181b3c11d607d5005a8030c0da6021507ee812cc0eca090303ed81cfc0fba0749035d82a24189206b9035b809241d3602b903708304c14ca09e70362813c414d6007b009480aac020e1119085180d9c1a860925019784434152e070501b0816840dae0e6f06a740d9e0da60fdd054483854085a06f1007883f54149a06d0815cc008c0db206c903f780014156e06df017683ea40e920765035181b3c042a0249074d80f240b9e0a9f047581f54016a00c3036983f740966090303ed81f2c0e7e07dd035d82a24189206cd035c81b040d6e0d1f0362823f4211603e704f282ddc0132012901558041c2146026501868329c0749026587d481aec15120c49035c81adc1a860925088680ae410850107825981b340d7606b9036080684032e06d70747811e401f60d4303bb81dec09160489080b8230201f7078b03c3826ca0187021507ee81d940d920749035d82a24189206b9035b8069c0d8a08fd060982ddc0dc2024f0723402d6096603c903f781aec0d72051906f38383a015b021503a48197c0cc10005801181b641f520749035d82a24189206cd035c81b040d6e06dd01798084c000a06d300ac802d41096084d043e81b3c1d32113307ee806ac00b6005700248014420fa06c9006181fbc0daa036706ec820bc1d4e06d70384802b4076e0f1b061681b14051203fd03708457c01bb0fcd0363402b60dba0023036c81b340d7206c1035d802d4109606cf00d583f74000a06d300ac83ea40426084d089982a241d32005b083e821f40d9207ef01b3844640d6e0c4906ec83a9c01f6082f036b8428c020e004900288030c0daa0057017981b2c0d7e00ad00508267c0d8e06df056181b84045201d1072383f34187a0bd6805ac008c0db200050369805641f5206dd010980bcc0e9206bb0544831240d9a06b9036081adc016a0e9908998016c00ae107d036481fbc01ba00ad00508267c0d8e06df056181d940dc2022900e88092404ba025f056381b5416360e8f04fe80d0c0dae092500cc8087e04d2019d808a8062201bb0023036c81b74016a1133054483a6400b606c9083e80144009200570803800140da60159017983ea40d9a06bb035c81b040796019d01ba8037401860255010f81b54078a0edd074781b7c04ca0dea8168c2b0c0dc1019d835b81ae40d760a89062483ea4004606d9036e80bcc04260005036980564016a0e99080380f2c07da1133002d81b2420fa0057036681b040d9e02d101e2814741dba06df03b280fec153e05550781812c4033a06d481fdc008c0db200050369805641f5206dd010980bcc0e9208fd032380f940dc2022900e8809ac107202488168c1adc0d7206bb0544831241f520023036c81b7405e60213000281b4c02b200b5074c8401c079603ed08998016c0d92107d03a48404c07f603fd0370808a40492073703b2842940dbe02d10565823f407ce026b056840ff60d9207ef054483a64200e0fa9035d831240d7206b7069182b0c07ca07cb036383ee41bd20b7681fdc1b3c0d6e06b9035d82a2418920fa9001181b640dba02f30109800140da60159005a83a64200e03cb01f6844cc00b606c9083e81d240d9a06c1038781cf40e16112d012481b441d360229040c811940dc2044706918281407ca101703ea8240c145a0a13057a40fb60c8603b681e5c008c0db206dd005a844cc15120e99002d81b240fde107d0803800140da6015907d48084c05e60749035d831240d7206b70362808b4076e03c5076e81b7c0eca024906e680934052a11790796837941c5e0f3302048249c0e1e06d503ea82aca076f000703a48069c14d60389839e837a201bb0a89005a83a64200e0023036c800140da6015907d481b74042602f3035d831240d7206b7006e8194c06ea06c507f98069c00f6037f839e8379206eb06b7035d82a2418920e99001181b64000a06d300ac8401c1f5206dd01098194c20261133002d81b2420fa066701ba81b1c11fa0ac3056580df60dc20e47036f40dd60cce0fa9032981b74004606d900d5844cc15120e99002d81b24200e0213017981d240d760c49035c81adc16ee028901418457c0d3a06e10691817140a6603e5048181fdc06db0a6902d982ffc15e900dd836e8008c0db201ab005a844cc15120e99002d81b2420fa005100248015c200e00050369805641f520213017981d240d760c49036681ae40d8206b70061820bc1bb206d5036b824941d4e09fd0747837b40e1206c701e2842941c120f1b003d81b1404d60dfd03708348c0183053306a4402d6004606d9000281b4c02b20fa9036e8084c05e606bb0544831240d9a06b9036081adc0fe200c1083e803740d9e0fdd00d5802d40bb605e9002d80d9c22320a790345820bc044a05f7036881b540dae06c5023581e6c1d1e0f0f02f781b7c0eca01a681b3c1b24004606d9000281b4c02b206dd07d480954043e00ad00508267c0d8e06df0132c2b0c220d0225836783f740d760a89062481ae40d6e0a7906ec81b441e260924810fc1b241fba0023036c800140da6015907d481b7404260749035d82a24189206b9035b804a4029e0c310616820a40d8e0ea7056184042016b06dd001181b6401ba06cf00d583f740182107d03f8800140169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c1035b812f4109606a3028b840bc09d60a5700d28307420d2063902ed8015c1b910099801181b640d9207ef000282adc0dbe02ed03b2823ac0e7e03c902e783ea40e9206bb0544831240d9a06b9036081adc096602b9031e8295c0132084b028b813ac16da08dd083483ff40da205db002b81b4c037a0b0b0132c0aa411810099800281b240792) (ReplayFast.packedGroup 1 0x34f867682e9c01de02490369804fc11720141029740ae6004606d9036f806ec05da000502e783ea40d760a89062481b340d72))))
def a8 : List (Nat × Nat) := [(2,0x1f00f105a02640e2034), (76,0x1e20d505a02801320710280100070034), (86,0xaa817107c83c419007903881840a004901c00a4014008), (90,0x3e41e20d506082d01520a40500264068018), (96,0x3fc1e20c105e82bc11c02e), (97,0x7c82fc1700b4054028010007d038814009e04902000e0068029), (110,0x1fc0d706a83041680a004c81fc0f207702b00d8068018), (125,0x6d83601ae0d5067822410e056), (131,0x2f80f906d835419e0b805a028013208003e81b00c205902480f0068018), (206,0x15606b01d80bc05802b813c02c007), (271,0x2ac0d603f81e40bc05802b813c02c007), (274,0x2900f106402d015e0a004882200d0058028013c068011), (306,0x11107c83d41aa08003e81b00b803c), (348,0x7e03c41920c105a028013207102a8140078034), (360,0xf106082dc1680a004c81f8080034), (423,0x5540b803c41c00cc06403081680a2050024812208a04402000e206c03401840b805502801340920340180040014008), (435,0x8803b81bc0b404381c40a004e024811c08a034), (438,0x10007f83d81dc0be05e82e815e09c04902280fc02e), (442,0x94030417e0b405401a009203801a00c0052008), (446,0x2e00fe07e02d00e20500278124068029), (447,0x8802400da05002780bc022008), (452,0x9482400da050018004401c008), (475,0x155015009004502000e2068028013c07002f0148044014008), (485,0xdb06c035419e0c605a02580ac034)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99017c81d2415120c49035b802e4085a03fd005b802f40d8e06e101e080d04183e057902e082a2c06e20369021d829ac01da00e1059d81cec0dbe04e70635410ee0a32065f0521410b6000a04a907d480854010a00d103f881aec0d9a06b9036082134004606d9004c80be40e92046d021681464079e065f03258290c112e06e10129808ac04920f8103b38174c1fb5042d87ee83ea40d760a89062481ae40d6e042d021d411b61f52021507ee8008c0db202f9000281aec15120c49035c81adc00e20665021dc26dc14d500b987d481b3c042a0fdd004281aec0d9a06b9036080344109a0023036c8026405f2000503a482a24189206b70362801c40172042d044b803b4025a10e10860410b61fba06bb036681ae40d82084d036c82a2407920379060f83a3c135610bf036a81b4403fe0e7e81d1c08541fba074905c08225c049200ed01cdc1cdc214900b9800281b1400e204a907d481b3c042a0085006881fc40d7606cd035c81b04109a0023036c8026405f203fd01cd802e40d8e03a301e080d04183e0579029a814cc142a036905e481b4c0dc20e790434402e61f52021503a481aec15120c49035c81adc01720c2b03708093c01da0249039d81d9401c206df01e480de41aad039b804c80ff4000a06c5003883ea40d9e0215004281aec0d9a06b9036080344109a0023036c80be40e920a89062481adc1d3603a3005c830ac0dc201ff0076815c4108a04f3062d81b4c03e2039b080b815440a160aab081e8108e06f200e081d1c1b1400e206cf07ee83ea40d8e03c101d1828540252041581c9820a207fb0b91005d81b1a074706c5036781aec0d9a06b90360821341f520a89035b826b416aa0d43079580cbc06230e3f036a4021601a207f1001181b64013202f9000283ea40e9206bb0544831240d7206b708038176c00b605f50309817a40d4606cf010a8453c213e1145007082cec112e0249039c81d4c0eae0a11036f817c41d3601ff003d804a40b8e001b0006802140e3606c501d181f14033606d7018882c84058a06c7041e80f040af20b11036a40c46000a05c7074d81b3c004606d9036681b040dc205710422816dc09e6059b0369827440735019b80cb82a5c163a0db706e140346004606d9004c80be4000a0fa903a482a240d9a06bb035c81b041d321007002d844cc01a201fb003d803a402720311025e8212c0d4605170275818940c5608d701fe8242c1676073f039981ce40daa06df003b823741ffa081702e382dac0ac206d1036980f0419f6101904f4837fc0336041501ecc23a40dad03118068803a400f6024d004c8008c0db20a89074c8016c200e02f9000283ea40e9206cf010a80c44167e090b00708225c00e20249039982f3c0d89031187d481b3c042a00d10092801ec15120e99080380264000a0023036c81d240d760c49035c81adc0792064b07f5843841dfa0829085f83a9c00d20a970073c28540dad00d1804c8008c0db20a89074c8016c200e02f9000283ea40e9206bb062481ae40d6e0b85000b836f420ea0a3b036881cd40e720709036281b4c06220819075381f9400e20535022c81bfc00ee00ed00948039c01c200d102e780f240c560baf01d1815740d46037301b581f0c21ce06cf054b81ea41a5e06d6804cc0014004606d907d481d24151206cd035d81ae40d8206c9004c841f406f20e99080380f64109604eb02118005c210e112d05414108e1f52000501ec81a8c0c4a0517036681ae40d8206bb042582a240d92009901bc83a64200e0023036c841f42266036b01e48173c0fde0749062481adc049a007b011c844541fd60a6b041483a9c124e0e1506048101c0d8a0623037f81b7c20ae07cb01d4c393c0751023981548025403f6000502e78145c183a04eb036681ae40d8206bb0425812f4004606d9011c808fc07fa06d50829823741ffa06df036881b4c037a0e7b00e88230420ce06e081fec1a8c0db20f29041e83fe40da103d9854481b2401320379074c8401c06d60373001181b6420fa000502e781fbc1f520749035d831240d7206b703678085407fa06df040b81fec181209c7036a8223c03420d1303688320c1d4e0927070a832b40f3a06d3022c833bc07ae03d501ec81b141bfe06e107c78000405ca022b0209c02541dd103fd87d481b3c042a0a8903648026406f20e9908038008c0db2107d08998001407920749035d831240d7206b703b280bb4057206d501fe8065c0dae04230368836b4161a00f1003d83a9c0856037506158104c1051042b8002845c422ed042387d480854151206c9004c80de41d321007001181b6420fa113301b580dcc000a03c902e781fbc0e92081902028093400f60249074d8108c1fd6117108c24108e15120e99080381b24079205cf03f783ea40d760c49035c81adc18121185088a830ac10520ea70209c1b1c08130069050a4101615120e99080381b240fde06bb062481ae40d6e0dbd083a828ec0d8a06d30188814d408b20d2f03d482794080307f7020340ff60d6e06b9054481aec18920fa903a48008c0db20099083e81b2406f206cf010a80bb4057206d5074c844ac202e01bd036880ff4024a0a7f08948105c124d03fd801181b640d6e06b9054481aec189202ed07d481b3c042a074903648026406f2107d0895806f40da20819080b80ae40daa0765074c8401c000a03c902e781fbc223210a3020c83434049a01fb003d8092403de0e9b00a181b4c08b2086f02ae81f6c0a320375020340ae6037601a1089540266000a06c901e48173c0fde0023036c83ea411d60ab7054f81f740e7e07db048181b7c0eca02ed004c81b54037602b9036783f74042a01a101a78377407da03fd0346844640da600f906e940ff6000a05cf03f783ea40e9202550094809241fd60e9b028c801c40c8e05e901fdc15740d8a0dcd08c040fb60d9e021507ee81d240caa0beb009480dd2069f0023036c81b3c03420fa9010a83f74037602ed03b281d240d760a89062481b340d7206c1035b83a641356084d03688343c069d) (ReplayFast.packedGroup 2 0x99017c800140e9206250315806b417020487044b8038416760629039d828440dbe024900ff812241d3601ef0370818d4091705710529412260c7e02b707a24121e0d9e0fdd035d82a24189206b70076804b421c20829085b8428a08db06c7085f810b601da0b20805cc001409520fa90367808541fba06bb036681ae40d8200d104268008c0db2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65900cb836dc090e06d3044b82cec19da02b7029880ff40dbe037101b4817040ae206a90635412261f5206cf010a83f74010a06bb036681ae40d8200d104268008c0db2) (ReplayFast.packedGroup 0 0x17307490244802e40d06))))
def a9 : List (Nat × Nat) := [(66,0x7882d013207102800e0068011), (76,0x7882d01320710280100070034), (92,0x1f20f1070035c1900c205a0288132092048822811008003881a00c205002481040700340148080020008), (104,0x7882d01320900388140070034), (115,0x1f20be05c02dc1680a604c815806c034), (205,0x5802900e00640238100068030815c0a004901d00b804001e00e003c014008), (284,0x11107883241820b404c81e00e206902800d0040011), (348,0x2bf15501c00c8048022810007d03401840aa05002480c004000a), (392,0xa4035019c0c805a02140d005002480d005200a), (423,0x3c41900b405002640fa07102a8140068010), (461,0x12805a02a00da06801c00d0060008), (465,0x1800b405402000e206e028012408203e01c00d0052020), (468,0x33817c0b005782a814c09e048021805c00e), (492,0x1d00d506483101680880438158090034), (502,0x1e20cd064030417e0b403881600aa04d01c00d0052011), (509,0x4001e20ee07603a019a0b405802b812008003881b00d005001f00d0022008), (510,0xbf05a010407e034), (512,0x4001820be05d82e0160040), (514,0x4402000f106b83341700b404f027012005002000d0060020), (516,0x1f20d705f02e016e09901b00a404e007), (521,0xb8044415c08003881b80d005001800bc04c00e), (522,0x12805b82bc1500a703400e0052008), (529,0x2800a104c824410004101e00e0060020), (533,0x2220f106a82d015209903c01c4068011), (534,0x9483000fe06102080dc052020), (541,0xff07c83c41b00d705c02a40e2029), (566,0xc005b02d015007f034018408203401800a4040008), (579,0x5041900b405401a00b005002080e0068029), (581,0x7f83f41f20ee06f035c17c07e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9004c80f4c004606d903a481aec15120c49036681ae40d8206b7001b8085409d600330426821f41d32027f013c8440c040202f906fc8029c18b2105b0260844940dc2055502a18171c0b9e06df03b281d64191202b90723809240d8a06d5036980bcc032e06d702bc8221c095a0277061d81eb408fa038503d981252095b0a89074c81d240d760c49036681ae40d8206b703b98249c1bda0d8f018681e240e12048584a180fee0e520daa8179c1b140da206d9035d82a24189206cd035c81b040d6e112b008d8405c08320c3b0437844040ee50201835b81aec15120c49036681ae40d82084d074c83ea4000a03a1001b808540e9200b9043e809e42206027f02758026407a60023036c81b240b9e0593017981b7c156e0b4901b980dac0daa01a1064180804124e02e503bc81b840ade0d5c8179c3ea4006e0215040c800140172009901e98008c0db2074903b280bb40402024900cb83a6c0dae055d0521811640dc20e470369409e61f520037010a809fc15120e99000280e84103200b9004c80f4c004606d9083e8016c009200510364823ac156e05cf053181cfc120606df02c9816440eca02ed074f80bcc0d8e0889013c8304c0b5a03fa813cc02e401320fa904448008c0db206df017681d94000a05cf010a820640e9206bb035c81b8404f202d7036280f8c13ca071507d080a74054e02b5025640b5e05da076501158347c056a02d7076c80a8a05e70023036c81b24000a0ab7036f80bb40172009901e98173c0b260fa903a48416c211603e102be815e40dc206c506e081b5c1a3e01cd041c409fe15120e990002802e4013203d3001181b641f520749035d81ae405e6113307f88028404fe107d0024801440d9208eb055b81b1c0b9e0a63039f8240c0fee06df056180f7411fa07a903b281b840e2a0d1f07d08120e056a0171814e80a9a006700050368800dc09d60fa9010a80e84103200b9004c80f4c004606d903a481aec15120c49036681ae40d8206b700b8841f4007209ab01ae8016c009200510364823ac156e05cf053181f540fb6090303fb81edc0f52071507d0800cc0142067f0363823f411a20ac308928422c0e4e09250370804ac1b8203ad80008022a00670023036c81b7c05da0005005c8026407a6035d03db8173c06b604eb07d480854074206d1040c81aec15120c49035c81adc0b26059101d681b1c09b206d700cb800cc1ca20fcf02428120c016a086f081b81b4c025201050851413660dbe035b01ae83ea4074206d1040c81b640d760a89062481b340d7206c1035b8290c1d1e033d037081b541aee092500d0806ec14920dd108c0828b202e300050368800dc09d60fa9010a80e84103200b9004c80f4c004606d903a481aec0d7204bb00b881b2405f20df900538416c0dc204c102aa8150c0b8e06df06448135c0dae0579060f82d54110e07ab026c81e6c09ca06d506bb806ec01a504e582428120c1af904d983d581b5c0db206bb0544831240d7206b7015c80e140daa07b3023fc11fc15a904d7836281b840d9206d9035d82a24189206b9035b8065c1b6e0c8b0369807ec0406020505d482a5c214603fd015b82494135a0d0c8260c12ec006e0005005c8026407a60023036c813040b250171825d800dc000a00b9004c80f4c004606d907d48173c0b260171017c837e40983020102bc8213a097700b9004c80014004606d907d482a240d9a06bb035c81b0422660fdf0309826aa02e3000502e7802e4013203d3001181b640d9a06bb035c81b040b260171017280bb40dc206df02b782adc0ff60f650202c131c1b950171801b800140b9e017107d480854103200b9004c80f4c004606d903a481b340d7606b903608080403420197036a81b5c16d60e8f06c88290c115e06df01bc81b840eca04050126812b604920e47074d8371c0da502018002802e4013203d302c88164c103a0fa9001b8085410320023036c81b340d820425036b8290c0af2057b02ba81b840d8e006d04448080403de01d10369811640aba0527042c8202c0dbe05630248c21940da9020183708206401720023036c83ea40e92025f010080b5415a206d3022c815741d360535012482bac0d8904258002813ac1f52021501d08206401720023036c81d240d9a06c106db81b4c08b2055d029a814b40a620527036281b8410b201cd036f807bc06af025f068f405c6000a04eb07d480854074200b9004c80f4c004606d903a481aec15120c49035c81adc0c7a003b004f8164c0d8e057902b981b5c0dc202e500e6807bc1b6e01fb010281b4c111a0a970492800540bb60d8e801bc00140172009901e98008c0db20fa9036681aec0d7206c10367840541ff2084b0351840bc08ca077305ab8029c00760039004f800dc157a0425036481b1c0dae05cf05ed822b41b2e063b0068c21d403dd00b980028008c0db20a89036681aec0d7206c100b8805a402c60e990367825840da207f1068040266000a0023036c83ea40e920a89036681aec0d7206c1004c80344109a07f10042802e4097a06a3028b840bc09d60ffb002c818ac13b61069031681b4406ae076700d281b541ffa0b6b036981b7c091b01bd08304069600b202f900d2806e41d2100b9804281aec0d9a06b9036080344109a0023036c8026405f2000507d481d240d9e0fdd010a802e420fa0f7d002c833b40da206d303b3812340dae04a901fc80924049e025505d381b54143a0e8f01e7842fa07f306bb036681ae40d82084d067681b4c0d9e0005001181b64045a0229036280fe40aa20aaa8246c1d9c1f5206cf010a83f74004606d9017c800140e9206bb0544831240d9a06b9036081adc032e0d2b054381b5404aa0129025982874049210bf01168122600e206c4805cc3ea40d9e021507ee802140d7606cd035c81b0401a2084d001181b64013202f903a482a24189206b7005c81b5c032e0db70369833b406f20369014584464152e00150492402e61f5206cf010a83f74010a06bb036681ae40d8200d104268008c0db20099017c802e40009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x749036783f7418b2110306de802f404560d1f003d803a4049206df039b81cec00e600e3003181fec1d4e02018611800de16a206d48019c00140172009901e98008c0db20fa9035d82a24189206b9035b80e84006607f103f78155c0fca0e99036481b1405f20ff106fc8016c1b7a0593082d80b3c0afa057905c1400ce1f52000501d081b441032) (ReplayFast.packedGroup 1 0xe162206053f02a980f4c0d9a06c1012482fd40e6e073b003d803a400e60393017980ff411fa00e28179c28d4074e07c504e8409fe0d6e06b9054481aec1892))))
def a10 : List (Nat × Nat) := [(25,0x7883a01b00b404c81c4098034), (27,0x5201a80c805a01a00c205002480d0022005), (76,0x3c41680990388140070034), (92,0x1e20b404c81c40a2034), (104,0x70035810007603081780b00570280118040016), (184,0x17c07e02000fe07d03a01b007803b), (210,0x3801980c003881840aa04d0220104070019), (256,0xa404001fa0f906683201780b403e01a00c205002480d0022005), (316,0x3c41d00d806682d016009904801c4068021), (319,0x4001f20cd06402d015009004001fc0e2068030814008203401780a4040011), (363,0x3f81f807f03e81d80e807103401840a003e01e00c005e021), (377,0x3e41e20ee074830817c0b805b82c015e0a6051025806c02e), (427,0x16104001fc0fa071034014006002f), (450,0x15501f20f107482dc1680af054026412c09004001c40dc068028010407203601a00c005c0290100044014008), (470,0x12e05701b807c03001780a8022007), (508,0x7883201680a004c82440e206f0280104068010), (509,0x5802bc14c08e03f81c40de02b), (514,0x8003fc1fa0dd06683041600a104c8248114040), (530,0x4001ea0f107403341680b004c82000e205802b8124068020), (575,0xf607a83781ae0d504f826412a056), (577,0x17107e02000fe07d03a01b007803b), (578,0x11105802bc14c08e03f81c40de06c01e00c004800c), (580,0x3e41e20b4054826406802e), (582,0x3f01f20f107403801b00c005a01f40f006c030814009e04d01c00d0060020), (584,0x5801c00d405a02000fa0610280124068020), (605,0x78833416809903c81c4068020), (619,0x7f03c41dc0e0064030016e0b404402000fa06802b814009203401800b8040008), (626,0xf507603541a00b404a8230098034)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfdd03a4802f4110e0b2f0813815cc08f900bd835d81b340d7206c1054483a64109a035f0368826ac06f206c901b480dc40f3606cf040c83ea40d6e04e5015381b541c6603fd005e838fc139e06c48071c0d7c0da20819036c81ae401c60863036b82cbc09ca06d507198068416be0781079a4038e0da20819036c81b340d7606b9036081b840ae60887027282c0c0daa0f6702dc4026e0d9e0fdd036c81b340d7606b9036080d04224a06d701028065c10c601ef03708316c0ae601668032c00cc0aa206d10002802e4013203d3001181b640d9a06bb035c81b0400ca084d02ed8026c0d920379082482a2c16fe0ef5047581e3412060d43019781e041ac206d4804dc01940bb606d103cd81aec0d9a06b90360821340976000500198145c0d9e0fdd0285814640a22053f02a783ea421ce0551040c802e4013203d3001181b640e920df902fa808dc0c2e009b01fe8038c224a035d03d880dc4054e0b2f026b40a9e06be06cf036881b641f5206cd035d81ae40d8206b7027281b541c660cd9071f81b7c19de085904b282b7201c70fdd036c83ea40d760a89062481ae40d6e02050094804b4024a086304168038c0dae06df039f81ccc0e720b55060f8308c00e60b8903d583f3c189d009b811b83ea40172009906fc8026c00ca05db036881e6c0d7606cd035c81b04109a04bb0002800cc0a2e06cf0285814640a22054f02a981544103203d3001181b64054e0205043181b5c0af2034105978285416aa0c1f01d98183c09ca05dd03d580da40bda0823071983f3c0ad20eab03bf83ad41cb502a78032808dc0c2e05f507d4802e401320df902ed81aec0d9a06b90360821340da204bb0002800cc0a2e06cf07ee8142c0a22053f02a78439c07a60023036c81d24224a035d01b480a9c0b160579026bc409c08fb06d706448135a054f06bb036681ae40d82084d0002802e4013203d302ed8008c0db20033028b81b3c1fba0fa90873837e4224a035d01b480dc406be009b036881e6c0a7e0551040c81adc110e03b30272817b4104606d5071983aac13a202bd071f408de00ca05f507d4802e401320df902ed81b440f3606bb036681ae40d82084d025d8001400660517036783f740a160511029f8153c21ce0551040c80f4c004606d90370815cc110e060f011b8301c0b6e06df030a8207c0eca07590153815a4055e04e5089280d7a046f06e102b983ea40e9203fd01f880fcc07de06c500f8804ac025a00e3023e81cb4152a06d280f8c1b8407de03f3036881e6c0d7606cd035c81b04109a06cf07ee83ea40d6e112501ae80d7c06e204e5058181ea40daa0e3302dc813c41c7d00658368812ec000a0033028b81b3c1fba050b028c814440a7e054f07d48439c0aa60551005c8026407a60023036c81d240d760a89062481ae40d6e01f103708019401360df9005383164095a112502b98221c046e0dbd01548136407fa03df01f880fcc07de00e3023e81cec09db0dcd0369413660dc2000507d4802e401320df902b98026c0a160511029f8153c07a606cd03608301c0b6e03b3036f81fd4104a0eab03b281d641d3e06730153408de0dc20573028b81b3c0a16051107d48439c103206d9035d82a24189206cd035c81b040d6e06c501f88301c05e60bc902db816cc14d203b3036f8297c1a8607f5041281ecc057207a904e881b540f5a081107e9401960dc2053f02a78154c0da20005005c8026407a606bb035c81b2400ca06c501f28348c1826111b03ed82bd406d60dcb03c783a1c195e06d28032c1b240dc206b7035d82a2418920005028b81b3c1fba0fa9087381d24017205190881814fc0a9e009901e98008c0db206b906de801ec012a0125011b80924045a06d3003281cac0e42006f07538442c00020a97036381b5c1112057102798023c07c703e502d9401960d9e0fdd07d482cb400e606c700328449407af03df0512408de00f606c900028145c0d9e0fdd028c83ea421ce00b9004c80f4c0e920737039e82cb400e611050363407c60d6e06bb054483124000a0033028b81b3c1fba0fa9087381d240172051908818153c0da20023036c81ae403e206c9011b836f404560d1f003d80494049206df039b81fec18460073036a8018c16a20ea6811bc07c40d9206b7035d82a241892000500198145c0d9e0fdd07d48439c0e9200b9028c8440c0aa60237012482fd40e6e0765003d81b7c165a08fd0604408de0d8a01f10364800140066051703678142c0a32053f02a783ea421ce055302a881b44103200b9004c80f4c004606d903a481aec15120c49035c81adc046e0229011181b4c04fe06c7004f801b4070a06e903768249c1cb2079d088d80f8c07ae04d9047580dcc13ca0cef021e81b7c089202b90274c13140da904d983ce8240c07fe09e505248309a070b092507538363c061b007b0733409fe0d8a06c9035d82a24189206b9035b80f6c080e110f057a80c34124901f18368812ec000a0033028b81b3c1fba0519029f8153c1f5210e702a981544103200b9004c80f4c004606d903a481aec15120c49036681ae40d8206b7004d837e4014e0c590892809fc0d8a0385011b808a40da601f1047e80bcc07220925054b81b5c0af20b2f01d9819b410460eab04e880af60fea0adc80f8c1adc0d720a89035d831241f5206d90873814640a2e06cf07ee812b418b21125036882064057a01fb00f882ea401c606df039f81ccc184606d500d082d44058b0efb0753407c60d8a0517036781b44103206d9036681b0407fa02c50179807bc107a01f101c88065c0daa101706a181b5c065e04c1861d82d52057b06b7035c82a240d760c49036783f74095a0c5903688363c002e0c8506868350c124a070f039c80af4023e0b070823810740daa02ab07878444a095b00ed007482fc208fb06d1036681aec0d7206c105d48038c0dbe0ebb039f82aec10b20af307e881e7c12c9038583628008c0db20005028b81b3c1fba0fa90873802e401320df9035b81ae4151206bb062481d240a320c5908928026c0709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d9054481b340d7606b90360801941d3209ab042681e6c06f2037101b481b241bf200a7004d8038c040a02b3005e81b840ae6088700f881362017b00230002802e4013203d30019815440a9e053f02888142c0a2e06cf0368812ec0d7606cd035c81b0415120065074c821340f3609ab01b880da406f206c907d4837e4014e10e7004d8038c040a) (ReplayFast.packedGroup 1 0x1960976000500198145c0d9e050b0288814fc0a9e0fa9087381544103200b9004c80f4c0046))))
def a11 : List (Nat × Nat) := [(50,0x1e20d806682d01320800388130068020), (319,0x4001e20ee06782e016e0b405802a013209004001fc0d806803301840a004001a00c005c020), (350,0x3b81d80eb06783341760b3), (354,0xaa811106402a00d005802801240600290120028010004), (390,0x4441500680148098022005), (450,0x15f8aa80a804802280d005002480c00520260100044014006), (491,0x7f83e41820b805b829812c036), (497,0x8003fc1ec0ee06f030415e07e), (598,0x57e2aa050415009004501a00c205002481040600290100044014008), (608,0x7c83b01b80d7068033416e09904a0214098018), (628,0x1ba0db06682d00a8034), (630,0x19c0b4057024010007103601a00a003e01a00bc022008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d9017c81d9c0d9a06c102d98301c0b6e0c5b036f8207c1cf6075900de83a7c1b5205688024c001401720099000983fc41f520df903708416c0a160511029f815cc0b820023036c80be4006606cd03608036c07be05b30603816dc18b606df0344839ec007702b307e54004e006607670002802e4013203d3001181b641f520749036681aec0d7206c1036481fbc0b9e0013001d81b84009208eb055b82a7c15860c13053281cfc120606df01f58279c0d8e02ed00de8027c014200bd009e81b3c0aa210e7029f814441fba0eb900838038c034201970036c213420190049801d81b840026000503648173c0fde0033005c8026407a60023036c83ea40e9206bb0544831240d9a06b9036081adc06f2036b06e580dcc1d32113303d38401c16ea007b0092801240d9e021505d381b54085600970363801b4070a0e67054b8249c0dae0c570521815c41aa2053f02888142c1609009782e78416c07be0573029f829a200930fa903518145c013e098d0363400ee002606c903f7800cc0ece00b9004c80014004606d907d481d24151202e5002480de41d321133080382dd4049a01fb004b81a8c0472003b004f8092403da0fef00de81b7a012f06c901bc82a241d32100705ba80aa400f601fb01268008c0db2113301b980dac05ca000502e781fbc0ece00b9004c80f4c1f520749035d831240d9a06b9036081adc0d9e021506af809240daa0e9b0114808ac0446042b036981b1404fe06c7003682cb4070a0733004b81b7c102e0c0903fd8271a012f037301b580b940b9e07ef03b3806f41cf608c106c380aec182e0fcb02a3814440a160c0903fd8014612ca0d388024c008c0db202e50009800140d9205cf03f7800cc0ece00b9004c80f4c1f520749035d82a24189206cd035c81b040d6e08eb055b82a7c0e7e06df00de80124017a06cf004b83f74042a06c5047e801c4013e010700d08065c0daa06d70747821341d32110305ba8391c055200508083c1b3c1fba06d9035d82a24189206cd035c81b040d6e112b00f68213420920205086c8046a017b0033001181b640d9207ef000282adc0dbe01bd047581cfc002605cf005c802641f5206bb0544831240d9a06b9036081adc109606a3028b840bc09d60c1d052b800ec0c72106902ed83722012f06d900de80b940ece0fa903a481b3c1fba0215068f8095404be02b505d3807b420ca06d500d680146020e06d28024c1b240fde0005055b81b7c11d607f70481802e4013203d302e782a7c004606d901728004c1f520749035d82a24189206cd035c81b040d6e07a904f281edc07ba06c503638027c0d46035d03678213410fa0fdd010a83a6422060d1e8009c00140d9205cf03f7800cc0ece00b9004c80f4c004606d907d481d24151206cd035d81ae40d82107d001c823ac156e0a9f03518240c0fee06df036780bb4037a0215005e8004c0dc2004903d4827940f6e06c501ae80d841a3e084d086c8095c046d0049800981b84017a0005005c80264007206a3036781b240fde0023036c841f4156e06df047581fdc0fb6073f01e98173c153e003307d482a240d9a06bb035c81b040f4a027900388422c07ce06c7002483a64069e0b33042681b541d1e10388024c1e940e2a021507ee81b7c037a02ed03b381d240d9606bf0024801440e160fa1014e83f2c056a02ab0158809241c8e0bed0596804d4044606d3039581c8c088a0e6504a28025c128d0279837083ea40d9e021507ee806f405da076703a482a240d9a06bb035c81b040d8a0d69068f8095404ae112501ae80d84109a10d9011bc22a41d310013805e83ea4000a00b9004c800e40d4606cf010a800cc004606d9036481fbc20fa0ab7036f806f405da08eb048181cfc07a605cf054f81aec0d720ac306098299407d609e703638028400da013d02a88004c1d7200490028808da027b0fa90367808541fba0033001181b640dbe01bd017681d9c000a00b9004c80f4c0d760a89062481ae40d6e059302c88290c0b5e05ad074f81b5c05460197015780aa4023610a3054382a5c06ce09248009c1c540d8a0fa90002802e401320039035181b3c042a0fdd001181b6420fa05cf03f7800cc0ece03d303a481b340d7606b90360815440a7e0511075c8012400a20fa103938038c109a001308248023c21b2013d04544038e0d8a06cd0360837340da604f107468110c01c500bd87d48001401720099001c81a8c0d9e021507ee8008c0db206c903f7841f4156e06df0176823ac120603d302e782a7c00660767054481b340d7606b90360819ec13560605013c815440a7e050b005e81b8418260a6504f381b141b9a06d300b3c13c4018b043d0746402f60d7e06c1036480014004606d9083e823ac120606b9035d81b34151209ab0028836841252090d048e818140e16004907d48195401720099001c81a8c0d9e021507ee81fbc156e06df017681fdc0e7e07dd01e98173c153e0a4f03b381d24017a071503d283e84053a0fcb015a80aac05520aa5068f800640d8a08fd02ea8422c00da0b2d06d5837b41cb100bd836f80bb40d9606cd035d81ae4195609e507e581b1400cb02b5068f400ce000a00b9004c80f4c004606d907d481d240d760a89062481b340d7206c1035b81b441032003302a88154c21ce054f029f8145c0a22051902858026c00ca107d001c826ac00b60049002881b2411d60ab7054f81f6c120607f7036f8059c046e00bd03d4827940f6e03dd036280d7406c206c7068f81ddc00da024f07338249a017b06df036781b440db20fa9038a81e94017a0fa1022480a74018a043d036980744045208350723408de0d920005055b81b7c11d60903005c8026407a60fa903a481aec0d720ac306098299413ce06c7036281c5400da0d1f00f8c3e8404a20ab880b3c1b440d9a06bb035c81b040dc209e7005e81124088208010071c2014184100bd836781b440db206cd080b81314145a0bb3036a4026e0d9a06bb035c81b0405f202e5017681b240dc206df055b81fec080a0d668032c01940da1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x501e98008c0db206bb03708416c0aa205530024841f400b60eb88024c00140172009901e98004c1fe20fa906fc81b840ae60887082d8142c0a22053f02e08029c0d4606cf010a83f74004606d9017c800cc0ece074900248025c07fa00a1036f82c440daa00db873f802f6040a0ba68050c1b640eb201bd05d483364055a08c1036a4025e0dc2) (ReplayFast.packedGroup 1 0x41e0d7206c1083e8016c01c70e99042680fe415260249004bc09542249004987d4802e4013200130053837e41fe2))))
def a12 : List (Nat × Nat) := [(9,0x3c41b00b404c81c4080034), (25,0x3c41b00b404c81c4098034), (29,0xb083f010007d03d018409a03c), (36,0x3c41b00b404c81f80e2034), (40,0x10007e83d01d80e607203541840c105f82f015e0a204f027012408a), (50,0x17d04001fc0fa071034014006002f), (54,0xc205c02d01440a004c824812208a02b0150068018), (75,0xb8832016e0b404c825c0d00610280124068008), (77,0x10007c83b01cc0e406682d016009904081c40c2034), (80,0x7c83d41c00c005a02000fa06c028013409204101f00d0060020), (94,0xb083200d006102a8134092008), (98,0x7703781b60d0067833415c09e048013805e011), (109,0x1c00c804001a00c20550268124040008), (113,0xafc0f106c03201840b705a0288140099049022810007103601a00c2050024810407203401800a4020008), (131,0x15f81e20d8064030816e0b404c824810007103601a00c2050024810407203401800a4042008), (179,0x7f83b81b60d0067833415c09e048013805e011), (248,0x17105a02b813c07f0388168068030017809803c01c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d7036783f74042a004900928006405f202e5017681b240dc206df03f781fec156e0d23083e80de40d8a003987c783a62003306b7035d82a2418920023036c802e400260e950002812f4096606d5025481b5c0d9e0fdd07d48085400920125004c80f4c0e920019039e81d9c0eca06d1036f800e401060e9900368005a010706eb035b81aec15120c49036c81b540d9e0fdd0024804a4040a06cd035c81b04109a07f1023581e6c054e107d06db8218c046e06d3037082e74225d00398002800640eca06df02e381d9c0da2073d035b81aec15120c49001181b6401720013074a812f4096606d5025481b5c0d9e0fdd07d48085400920125009680814013203d303a481b340d7206c107538020c109a07f1001c814fc044609ab083e83f7c06f20369043182c74084a1073076681b8204470fa903a48008c0db200b900028026407a60013025e81b3c0d6e06bb0544831241d2a04b3036a812a40dae0fdd010a80124024a073d03b281b7c010605c7039b804a40bd20b2d003981b1c00c606ff03628006c1712107d08464020e1fba0a89074c83bac00db0adf056481b22003306b7035d82a2418920023036c802e400260e950002812f4096606d5025481b5c0d9e0fdd07d4808540092013f01028026407a606cd035c81b0400da084d01aa83a6400320ea7049381dd40ef60223073e807340dc20d59013c82bba00330a89035d81b340d7206c10036821341d32087d07d481d24017200050009812f40d9e0215035b83124004606d9074a812cc0daa04a9036b83f74009202550124804940252009901e981ba40e420e67038482494165a0bbd056f800640d9200830884401b61f520749005c80014002604bd0367808540d6e06bb054483124004606d9074a812cc0daa04a9036b83f7400920255012483a6c027e0125009480814013206cd035c801b40dd206eb007b8249404fe08190153841f410d60db700f6839fc1b1e06df03698405c0fe2046b03cd8171c10de0b9d02ae40a9e0d6e06b9035d82a24189206e9049281b3c01ee0fa9039083f7407a606cd0360826ac1ada0d47019d81e4c0d8e0df9059681b240fd60519060a82e6a04ff06d100dc833da00db0fa903a4802e4000a0013025e81b3c042a06b7035d82a2418920023036c83a54096606d5025481b5c1fba0049012a809241d36013f0102802640d9a06b9036083a9c00da003906ac806e41a560e7d083e81b4c039a06e1013c822a41e710279801181b6420fa06b7035d82a24189200b9000983a54000a04bd025981b54095206d7036783f741f520215002480494013203d303a481b340d7206c104d581c2c0c0a005b05518402c0d910039835b81aec15120c49035c8249c1d4e06d9036a81b5c0d9e0fdd0024804940252020507d481b340d8206d1040c81e740072107d0435836dc10c601ed00f7808dc0dbe06d303708405c039e041b02e3811641fa20f8304c48294c0b7207b1041f80dc406e60e99082381b22007306b7035d82a24189206b9049381b440f3a0819036c81b540dae06cf07ee80124040a03d307d481b340d8209ab011181e040f06041b001c821ac1b6e086300f6807bc0dbe06d303708405c039e05c7075e8116408920fd1021e8262414a605b904f3820fc0d9203f306fc400e61c2a06b7035d82a2418920ea7036b80f4c0db20039002d80d940d92003103f78173c15820a9f036f81edc11020e5100e680b42044706c1035c81aec0d9a0a890368826ac0d6e0c49036c81b540d9e0fdd002480814046e005b036481fbc158208eb036f8240c0445006d835b81aec15120c49035c8249c1d4e0023036c802e400260e950002812f4096606d5025481b5c0d9e0fdd07d4808540092012903a481b340d8200ef007c81b440f3a006d0537825fc161e07c9039282cb400e602370031801a420fa06c501d3826ac11fa0239802d81b22046f06b7035d82a24189206d9036783f740092020506db846042095006d835b81aec15120c49035c8249c000a0013025981b54097a06cf007781b440f3a00f9070a83a9c004606d9005c83a54095206d707ee83ea4042a00490092804a4040a0749036681b0406a203310196826ac1dca006d082381b2411d607fb036f8088e1ac20a5508c0401b60d8206b9035d81b34151206d104d5820640daa06d903f8811ac1e6e0d7d002d8405c0d920ab705164012602360a970019c03dc1d4d00138002802e4013203d3001181b641f520749054481b340d7606b90360800cc0ece0013017c837e4014e06a3036783f74042a0049003683a64109a011f012480954224a035f009e82e9c0da9013d87ee83ea40d760a89062481b340d7206c1035b80cbc066607730493837b41be5011f854483a641d360229011581b4c0d8a0cdf0083c0c1c1719006d80368041c00920fa90002802e401320013005381a8c0d9e021507ee837e4004606d9017c800cc0ece03d303a481b340d7606b903608047c04aa020500948049404920e7f043182dd4045206d5036b821340bd2031b036980d0406be0fd9088f4047e00da0107002483ea4000a00b9004c8004c014e06a30367808541fba0df907f88008c0db202f9001981d9c07a60749035d82a24189206cd035c81b040d6e0ba7089281b5401c60b750426817a40636035f086c80cbc0666011f03b98249c0bf20ded045282dbc0bba00728071c1b6403f602a9043181b5c0af2088702b081b7c0eb20b728036c041c00920fa90002802e401320013005381a8c0d9e021507ee837e4004606d9017c800cc07a60749035d82a24189206cd035c81b040d6e00e30385801b4174e1125036a82a4c06c2027704268436406660773049382e141bda09328036c3f740db206cd035d81ae40d8202050092839fc10c6006d05ba4038e1f520005005c80264002600a7035181b3c042a0fdd06fc8008c0db202f9001981d9c0e920a89036681aec0d7206c100714041e1f520005005c80264002600a7035181b3c042a0fdd06fc8008c0db202f9001981d9c0e920a89036681aec020d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xea700218299c080e06c701e682412003306df040b81b240ff607ef037081af415120e99002b806b41fba06bb062481b340d7206c1035b8223c190606d107538389c0da604590897814c40a22050b06648359c1322058d02c58138c197e001381c38224a000b06bb0544831240d7206b707d48008c0db20005005c8004c1d2a04b30254812f40daa) (ReplayFast.packedGroup 0 0x11c2d64147a06d102cd8167409be0d1905868274413ce))))
def a13 : List (Nat × Nat) := [(2,0xf105a02640e2034), (9,0x7e83e41c00c105c02c013c09c04c0240080020), (12,0x2000f907883801900b404c02400fc07c03401840aa0500248100068030), (17,0x2aa04001fe0fd07d83e41e80f107603541980c806103041780b4058028813009204802280f807803401840b004902000d006002000c8044014008), (25,0xaa80550248114014006), (28,0xafc554088024011406102480bc04000a), (36,0x2aa052019006803081600ae0550280124014008), (113,0x4441f20f107003601aa0b805b82d010007f03c01b00a004d0248104068020), (131,0x3b819e0b7057824411a02e), (143,0xf105b82d011007f03881bc068010), (158,0xb8835416809904a8134092034), (284,0x1800b403080d0042011), (319,0x2980cc05a01b00c20550280110068005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f037a81b54024204ab00828164c0b2206d302b68158c16c50187837081b741fba06bd035d82a24189206cb035f81adc007e08f1001283a9c003e06f5036a84464024204ab06fd8083404120187036f8052e187a02cc800ec1d341fba06bd035d82a24189206b701b2800fc007a08f1001583a9c0d8e06f301df82f7c0d850003800281af415120e9903a68015c049601fb01a881b840032001d000181a9c10c5001d800281af415120e99002b844cc00320543029e80d440dc2074d012580d5403f606dd00d681b340d82059302c8815ec0af2080f040e81b1c003a06c5029a814a410aa06d3042c8158c03a206df036a8031e037601f8800ec00140d7a0a89074c8015c035a0fdd03a68092c00860f0901678093406a206e1029e83a6c00320099089981b740d9606cd036081afc0d6e00c7016583194058e06d300eb807240a4e0859040581b7c0ebe0563068f80a5c0532029d036a80824003a0c3e8001c00140d7a0a89074c8015c2266001902a1814f40e9a024b01aa803a4012a007b074d81b741fba06bb062481ae40d6e0365000181b54029606c501a480aac0d860215053540d26000a06bd054483a6400ae01ad07ee81d3404960043089981b7406ca003d001f8049401d2053d02a18008c003206bb062481b340d7206c1035b80004000e0925075381b4c08520349037a814b40a4e0b29088c8202c042a0563036180d7c078e02ac80a5c000c0daa0005035e82a241d32005700d683f740e9a024b0021844cc0dba0365001e800fc00320543029e80d540296012500fd8008c0d760c49035b814d40da601d100f780d840242100506a940d86000a06bd00d683f7415120e99002b81d3404960043089981b7406ca003f0310814d40da6003d0092803a40a7a05430011800640d760c49036681b040d6e0691008482ca41d4e0855037a8158c2232035f010a80ab4078e06c28001c00140d7a01ad07ee82a241d32005703a68092c00861133036e80d94007e014b000c81aec189206b701b082c5c0a6a0ea703698000c0e0a0d5281b2c3a84079a06c881b0c1b140e9a0fdd035e81aec15120c49035b800fc162e101d075381b1c0002070301dd831b40d91035f836f803a4008606dd000281af400ae06bb0544831240d6e00ab05a5819e40d8e10ef080e81694099606d481aac07ec0dba005700d681b340d8204a1024c80b4403de06df00e881b4c0a5a0527042c802ac0b29024b854483a640d760c49035c8092a015706df002b807ec01d201ed080b82a640b4a06c90055843ba06a3053d074d8150c00460005035e82a241d320057000c80264226606dd03a6806b41fba06bb062481b340d7206c1035b841bc0a620525029581b140da60f8f00038025401d2012500a58338c0dae034f02b881b7c10b2059702ca81274055606d50361808540d15034f835b81ae40d760a89062483a64000a06bd002b81b141f1e00e9004a807ec049a0019089981b740e9a07650124808540d8602ab052180b46093a04a1024840aee0dba0a29052180ac60d8e002b036b40ab6167606c88155c0efc07a203c70363809e61eb206c88011c00140d7a0a89074c8015c00320099089981b74035a06cd036081a6c0a2e0023036f80aac10ca01ed013c81b54202e01bd0370812bc0da205c1040c81194081a08bf02ae81f5c0a4a0e63078e825f205570005035e82a241d320057089981b740a2e0019004c81d34035a0fdd035d831240d9a06b9036081adc03f601fd0843841d41b360d8f0586828ec0da606c506a1824940da206fd029a82064007e004102ae818740b9e0b79036480a9e014e06c2813cc008c0dbe0005035e82a241d320057089981b740a2e069b000c806b40d9a06bb035c81b0410c6086500f7807b40dae06d5034c80744202e01bd024e81b4c0da2045d020f82834081a0db103eb81e7415b20e6303b9808fe16c6087a8011c00140d7a0a89074c8015c226606dd028b81a6c0032009903a6806b4102e069f02e38008c0dc2023f02ae81174210e0d290369408fe15120e99002b81aec189206b9011f8092e20ea0d9b076a81b4a047f06dd02e38145c00ae01ad036681b0403f600e90431807bc03da06d700e88405c094a06d302968149c2012085903fd843bc0b2200ab03644026615120e9903a683f74000a06bd03f5808fa00470005035e82a241d320057089981b740b8e069f040b8145c0d36001903a6806b41fba06cd03608026408ca0023011b807ec03da101707b2814ac0aba0f83011fc1fbc0d8606c9010a808ee014e0b3e811bc2a241d3206bb062481ae420ea0d9b0369833140d890023836e81a7c0d2a0223036a811940b8e0817028b82a241d32074d07ee800140d7a06bb062481b340d7206c1035b81cfc0fa607fb0011815740d9207730493814940a560cb506c78007c10b206c70021800f4078608908111c171c184604db005cc1f6c117d0099800281af415120e99002b844cc0dba05c7040b8145c0d36074d00d683f740da20c8d058681b5403f600e902578158420320bb5033b843ba00330005035e82a241d320057089981b740e9a01ad07ee81aec189206b7017c80b940496023f017681b240dc206df03fd800640a2e0099036a812bc0ac20c2305da81b44079a03c70586840040d850099800281af415120e99002b844cc0dba074d017c80b940496023f0176800640a2e06df040b81b240fde06e1011d83f740d760c49036681ae40d8206b70041811940046055d03b98249c0a4a052b06c781c2410b20d8d08788103c0e4a099a8041c2a241d3206bb062481ae40d6e06d10036c06e416110023840b81b340d2a0465020881e740aba112f06be8112c0a4a04c703498397a003306df036481fec0fde06e1036e81af415120e99002b806b41fba06bb062481b340d7206c1035b8008c0daa088f0641800640da20ea7044f811a41c4e059b02ce81b4c13a2112e8011c1b7c102e06c903fd81fbc0dba06bd054483a6400ae01ad07ee81aec189206cd035c81b040d6e056106118008c12ad) (ReplayFast.packedGroup 2 0x56303b2806d4037e02c7016683244049209ed03a880854188200ae80c3c00140d7a01ad054483a6400ae1133036e81d3404960043003d81b5c003a001900fd81b84039a01f9043180634024a02cf074d8150c00460fdd038b8061c006a01c900868048403120179035681b5403af04ab02c9407260dba0fdd035d82a24189206b9035b824941d4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4301a881b1c030e00410012800f4226606dd003d80074003201fb03708073403f208630167809340a7a0e9b02a181b340d8206b70255837ec0b260591036f815f40ada) (ReplayFast.packedGroup 0 0x4b))))
def a14 : List (Nat × Nat) := [(1,0x7883bc1d00d706802d01200710308140092034), (12,0xf105a02401020710308140092034), (14,0x12808c03e41720b404c01c40b005702480d0040011), (17,0xf106482d01200710308140092034), (18,0x4441e20ef07403581aa0d005a026012007103081600ae05002480d80680300100064022008), (54,0x554066024011406c030815409a049018008002200a), (65,0x1980b404801b00c205502480d0060020), (76,0x1e20b405882401000710280124068020), (85,0x8884001f20f407603801720b404001f00c205802800d0032011), (92,0x3c41b80d5066832417a04c), (99,0x16004001f40c205e02c01540a0020), (165,0x5f81fc08003f81f40ec06e03301900bc042011007803800a), (195,0x1fc0f107783a01ac0b705a02400e20610280124068015), (235,0x8003e41ec0e80708354170078), (273,0x7e83e41e20d506683240f804c), (283,0x11007f83f41e20e806802d012005001a00c0040019), (285,0xc0054024010006802801040600290100064022008), (287,0xf207883901bc0d0067822410e04e), (293,0x2200f107782d012005001a00c0040019), (316,0xa004b81800b405701b807003701a00c004000e), (339,0x1680a802080e4068019), (341,0xa004b81f20b905a02b815206e01a00c004000e), (342,0x14006002d00fa06101c00d0060020), (344,0x1ac0b605a00d0032017), (349,0x1fe0f107403601700b403c00d0032017), (360,0xb003e41b20d705a02000fa0610280124068020), (423,0x3fc1e20e806b82d015c09003e81c40dc061028012406800e), (424,0x7f83c41de0e806802d01200710308140092034), (431,0x4442000f407883b01d00d805c82d010007c03c01c40c205802800d0022008), (434,0xf905c82d0072034)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c10362823f405e5020d82bc8303a002f06c3054483a641fba06bb062481ae40d6e001706c7834341476073504928428c0dfe01d38094801ca013b06b7035d82a2418920005035e83a6400ae0fdd089981b740006051b028c81b0c0e9a110302a3814fc0a9e0551001180064013201ad036681b040b1a055f02b08159413a206df03b282a94012a06d1004e8405c03a60d8f0894807e6082e0d4280e9c1b440d860fdd000281af40d760a89062481ae40d6e012508008046c013e00a7020c81b1c0d920d7d041381f6c0f3e0441021f828ac080e09e506d781b82028706b7035d82a24189206c3074c81d342206073f039981ce40eb200170364801ec080e0b2d0363823f407be0d1f0370402760d6e06bb0544831241fba0005035e806b41d32074d002b8006400461133036e8000c0a3605190361815840aca06df03b2802540da2055f009c807b403f202a302648027202730a89074c83f740d760c49035c81adc055e02a906868428a013b06b7035d82a2418920fdd000281af4035a0e9903a68015c00320023089981b740006051b028c81b0c0dbe0765004a81b440aa2110302a78151c0a7e0099055281b340d8209d1028881ae40e660739000b8049405520efb085182214124a01430358836ec0da5009585868314c037a02a9075380a8c0e660efa8001c0064000a06bd054483a6400ae1133036e81d34035a0fdd0001815540a9600a500fd804e405520095036881d9c15de06d5004e81b1403a60561036f806f4118201ed00fc81cfc0eb20c99027f81b240da608e107ce4074e03a606c7004a83f7415120e9903a6800140d7a0057000180294027206d103b382bbc0daa00e900fd8152c0aaa0019089981b74035a020d027e807b4202e01bd00e281b7c0b4a0f9b03644083603a606c7004a81b440ece0fdd054483a640e9a0005035e8015c000600a500218152c0aaa0019089981b74035a06bb062481adc0b22036501af8241420be0dac80e9c02740d8a009507ee82a241d32074d000281af400ae00030052804e40da20767057781b540552007b0021807ec0aaa0019089981b74035a01d30370809341696020d014b409360ac206df00de8230403da0759027f84232013b009507ee82a241d32074d000281af400ae00030052804e40da20767057781b5400f6004300fd809340aaa0019089981b74035a009d03638074c0dc2022b05f7808540d8603bf014b8123c0ac20593036f815e4037a06d700e6807e2052f06dd02ca816440af204fd013ac218c0dad01d3836e82a241d320fdd0002815cc03a6059505a580836003a0209824e81b5a03a706dd00e481b2415120e9903a68123c0ac20a2901b28380a039303bb05ed8123c14cd009d804a83f7415120e9903a6800140d7a0057000180294027206d103b382bbc0daa01fb02a580064226606dd00d681aec189206b7004e8071403da11310230803c40da60f01075340716202e01bd05ac81b7a031b04f706c44027615120e9907ee832940d91009587ee82a241d32074d000281af400ae00030052803a403f6055502a280064226606dd00d6811a408b201ef00f682c740da601d100e5807540dc206d702b8816cc031a06c7004e80254037201bd036a81b7c093a0a9a804ec0f9407ee06c9004e841b2012b0005035e806b400320a89074c8015c1fba074d00018029403f6046900f68010c08b206d300f7807440dc2055502a280754226606dd00e581b5c0ae205b300c681b1c1e120717074e8074c202e0b1d004a81aec189206b70362808b4000e0a95078080d3c0e56072f039383a9c21e201bf862380712031b00e9004a81d3407ea03df01f881b240d8a0ca305724029615121175074c4000e00460005035e82a241d320057089981b740e9a01ad07ee81aec189206b9035b802940d8e000300fd807f4040a0d9b06c783434147606c506a182494214606fd010a800fc0d86036500c4c1ef4118d0003805281b1c00060005035e82a241d320057000c80264226606dd03a6806b40312054902e68171c0b8201ef00f681b7c0dc2101700de806ec191601d100ec81b440daa06d70369815e415b60d4303ce8062e082e0d7c80c4c1b7415120e9907ee81b340d82055d03a08205c103206df036882fec161a01bd036a80aa403da04ab05a58157c11820a1703ac815dc16d206c88052c000c000a06bd054483a6400ae0019004c844cc0dba074d00d683f740d760c49036681b040d6e018b005281b840b82055d03a08205c10320815040981b7c0da20bfb04c482c34037a0dad036a8010c03da00f1025583a9c0b260365048240296000a0a89074c81d340d7a0057089981b740032009900018062c1fba01ad00c48008c0d760c49036681ae40d8206b700e88073403b206d3036b806340aba074103ec81f7c102e0819036f81b4417f602d1038582c34037a0dad036a8010c027201ed0079803c41e120135030f83a9c124e06a104bf8241408ae0a6100528109c1e0e01b582af81642031b0019000281af415120e99002b844cc0dba01ad035d831240d7206b702a4817340b8e05cf00f681b7c0d92101700de806ec0eb20cb5036881b5415c2092680c5c1af415120e99002b806b41fba06bb062481ae40d6e01fb00fe8363c161a09250368824141032009d07f28157203130a89074c8015c02e6055d02e68171c0b9e01ef036f81b240406009d0156405ce15120e99040b820640dbe06d10065c2c34005701bd0012c07ec03f10003800c800140d7a0a89074c8015c0e9a01ad07ee81adc1d36035103708092c03f60043016780634000606d700e68218c03f200250784800ac04ea08ff038b80b1c0316075103ad8032c0d4a017303b78061e188a0e568012c00140d7a01ad054483a6400ae1133036e81d3404960043003d8000c0dae001d009280d4400460019004c83f740d760c49035c81adc0d8e01870020800a4124a0ea70384800940daa00490878808540e4a00af845081b0a004b0003036b800140d7a0fdd00d682a241d32074d002b800940495) (ReplayFast.packedGroup 2 0x57089981b7400060519036181adc0d760c4907ee81d34035a051b00118005c200200a703648027c0d8e036500928428c0236004305308440c0a160511029f8153c0aa20019004c81ae40d82009d010681b5c152e01050087824941d4e0385036981bd41a320bbd002081b441e2a002d00c280934204e01ef068f8132421e606e08126c1b1c0d9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9987ee804942146011b002181b0c0d7a06bb0544831240d7206b7047d803bc01f20ea7049381b441df6070503ce81c940082002d8010825fa00330005035e82a241d32) (ReplayFast.packedGroup 0 0xcc2984002e009900fd800640da9))))
def a15 : List (Nat × Nat) := [(1,0xf107402d01200710308140092034), (11,0x8803201680a804801a00b005002480d0060020), (12,0xf106402d015009804801c40d006102c01400920340180080022008), (18,0x8882000c205e02e01600a0020), (21,0x11104001f40c205e02c014009a020), (22,0x6202901180880428154032015), (74,0x55407e032015009004001f40e806c03401840b005002681240600290100044014008), (76,0x4441900b4054026011006802c01540a004901a00c0040011), (82,0x4401e20d105a02400c205001a00c0040008), (87,0x7402e01680b0052021c068028), (101,0x4802000fa06102f01600a004d0180080022008), (156,0x5f41900b404801a00b005002480d0060020), (161,0x4001700b405802a012008003e81c40d005001e80d0040008), (185,0xf107682d012008003081780b005001a00c0040008), (195,0xd203901680a805301d007803800a), (196,0x3a01700b705782a410a028), (197,0x1d80dc06a834019a0b40460214098034), (198,0x16007f837c1a208003081600a0020), (218,0x8003e41e60e806c0354170078), (223,0x1b807c02e81680a804c01d007803800a), (226,0xf907603541820b4030817409a034), (228,0x7f83e41e20e806a830416e078), (233,0xa482a00d00300148098048008), (252,0x1aa0cd06282d010c034), (260,0x1f20d906a82d00ac034), (262,0x7c83d01e20d706a82e016e078), (294,0xf907883b81d20c105c02d01600a604b00d806802e), (314,0x5801c00d605a02000fe0610280124068020), (331,0xb004001e80e806882e016e0b404001fc0f00610280124068020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36f01bb8356a006b06c9000181fc4145603df03fd82a7c0dbe03810008c0bb410c9000b828c81b0c0e92050b02888145c0a8e053f02a78146c0aa2000303f8800140d7a01ad07ee81aec15120c49035c81adc00220113018f80954040a01270094800d40dd206fd00118249c007e073703cb80d94013e00a7036381b2403f60043000580c9406de037703d4801fc0dc200fd82b980f7c14d1007f8172808ac15490035800281af4035a000303f8815440a36054f02a38145c0a3206c303a4800440226031f00948081404aa050b0288814fc1fba06bb0544831240d7206c1035b824941d4e0ded0180830b400e60b2d05be80d94177a06c70364807ec006a007f03ed81c3c0f360a2b045b81b441b2e038103b3807141975007f836481b1c0d7606b9046280c9c06de037703c380a7407be03ff03708365c1a3e09c7036f400d60d920301012a803f40de200f1003f81b4407be079b0787800d2063f06c307ee81af40d760a89062481ae40d6e011b085181c04124a0ea7007880b340da20365004f8029c0f360b25036381b24021e031d81b780ddc013901138008814640d860749028b8146c000a06bd00d683f740d760a89062481adc00de011b08518044c059a0ea7038281c1c0633003f0167c01f4105102cd837a83c9202270517000281af4035a051b07ee8428c02360519036181d240a8e054f02a88000c0fe206bb0544831240d7206b701b28027c014e06c703648010c059a08fd01ed80f7c07c203dd037080b94059e08b701bb81ea402260ea700788043c05e7079b03684044e1fba01128167c08ac0d760a89062481ae40d6e07db03fd80ffc0dbe08c5068f8249404a210bc8166c1b2400860fdd035d82a24189206b9035b8101c153e07db048180dbc0f52010f07538044e152e0113008481b5c0da6049d02bc80b1e08f204ef024b4043e01fa00f106be813140da1006f828c81b0c0e92050b02888151c0a7e054f028d81544000607f1000281af4035a0fdd035d82a24189206b9036081adc04aa02050094804ac00de09250753837b4185a0073059682df406ca010f05de81b1c0d9201fb00458101c053a07db03c3827fa011706c901ef80f840dc20d9701158022c0e620aa4814ec1b240d8e040701d781fec0ae600348037c04a4024e0519036181d240a7e054f028d81fc4000a06bd0011801bc049b003f0049c1c0c1051006f8395804ac040a0519036181d240a160511029f8153c0fe20005035e80d94013e00a7003781b1c0d9201fb00878023c011a117907f78024c153e06df037080e0414720573062d82112021f07f102a7814fc0a22050b010280d940a3206c3000281af4013e00a700fd81b240d8e025503a48146c0d9a06bb035c81b040cd6108d01ed80dbc06ee040703fd81b7c05da0a39068f819a4021d01fb836481b1c0d9a06bb035c81b040d8a08fd08468101c0702036f01bb81fec15ea06df0183828e40da601d100ea8043e1a9606e08011c1b0c0d760a89062481ae40d6e113b003982cb416fa03650031801a40d9206c5047e8446a00230519036181d240a2e0547029f8153c0a3605510001800140d7a01ad07ee81aec15120c49035b818340032031d00088008c024a001b038480a741d4d0023800180064063a031f018c818340d86074903f8800140d7a01ad07ee81aec15120c49035c81adc023610a302fb817e400460ea7014e8362c1bb20a97080081b4c0dae05ef00538114c0d9204ef07fa4008e1fba070905918006c0da20d7d00fd83c3c004500118001815440a36054f029f8151c0a2e0519000c80c74063e06c303a481fc4000a06bd00d683f740d760a89062481ae40d6e0001008d8428c0bee0011038084004124a0ea702f78027c014e078903c382c8c0d9206d106be80934098a000707fa821ec0da50011800183f74000a06bd00d68146c0a2e055102a7814fc0a8e0519000c80004023605f7085180044063a031f036181d240fe206bb0544831240d7206b706c5824941d4e078903c382c8c0dea06d106be83c94098a05ef004f8029c0d92024d07fa8001c06cd0001800180c7c0a3206c302a78146c000a06bd00d683f740d760a89062481ae40d6e0127085a8043c1d4e06fd0000800fc0d8a009f084681b1a021f06b7035c81aec15120c4907ee800140d7a051b028c81b0c216a06c900948095400060011018f80c640e92053f02a781fc40d8206e903908399c185a0925059682ef40bde07870363801fc1126024d01ef800d60dbe06e106cb8347a00330003030681b0c0e9207f1000281af4035a0fdd035d82a24189206b9036081adc003200350163824941d4e0ded03848006c001a010f088c80814024e0129085a800fc1cce0b2d0364817bc177a06c7003f823f407be000703708365c0da608630165c3f640dad007f83648101c0e7e07cb03fd80eac0dbe06c503b2801fc128102c7801a800640006060d036181d240fe20005035e806b41fba06bb0544831240d7206b703748249c0f2e029d000d8362c001a00010093842d40d8a003f0364817bc013e08fd0154c2bd4080d029d835b81aec15120c49035c81ba4124e06c303a481cd40e1606d1020b83c3c088e06df080b80bb403da01ff0102801cc0e0e10a2801ac00640d860749000281af4035a0fdd001a81c140dfa070308518006c053301290433400d6003206c303a48000c000a06bd00d683f740d760a89062481ae40d6e09250753837b40e12001b00068043c22320d6d0094800d42149010f836181d240fe20fdd000281af40d7606b902fb81bd401e20f250368817bc013e00a703cd8111c0d8e06c901958131409ba036f004ec1ea4008707f701ea8101a00330003030681b0c000a06bd00d683f740d760a89062481ae40d6e01fb002180494023610a302fb8006400820705075382c8c0da2079b07878111c004706df080b82d8200330125008d817dc0e9205d7037a83a9c124e0efb03cb81c9412fd0003800281af4035a0fdd054483a640e9a0057089981b7400460003028d814640031) (ReplayFast.packedGroup 2 0x29d804f82dda00df01290093814640d860749028d800140d7a01ad07ee81aec15120c49035c81adc16fa00a7085a81c84007e100300374044e0d8e0205012a8002c0daa0519036181d240a16051102a3814fc0a9e051b02a88000c0fe20005035e806b40d9a06bb035c81b040d9203bb00fd8010c006a06e101728347c00fe06df03b38267c0da2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55103f88093c03fe01fb001a81b8405ca007f0876807b20227009f001f801f41855006f828c81b0c0e92051b07ee800140d7a06bb0544831240d7206b70094801bc0226) (ReplayFast.packedGroup 0 0x18fc151c01f2068b0369821bc202e050b0288814fc0a9e))))
def a16 : List (Nat × Nat) := [(0,0x2920f907883a416808903881840a004901a008002200f), (1,0x7882d01200710308140092034), (5,0x3e41e20e906a82d00e20610280124068020), (8,0x16007001f40e206102a8140092020), (12,0x2000f107703b01aa0d006402d015008803881a00c205002480d0040011), (17,0x25010007c83b81680b005401a00680300120064010007), (26,0x5802000ff07882e016e0b403881840aa0500248100068020), (33,0x4001820bb05c02dc160040), (55,0x5241f20f107482d00e20610280124068020), (63,0x2e010007883b81d80d005801fc0e206c030814006002f), (69,0x2e012e08003c41dc0ec06802fc1700b705a02c015c08703881840a004001a00c005e00e), (73,0x9402a00d0038014805c010007), (78,0x4001b40c105c02dc16009e04e0248114040), (126,0x8003fc1f20ee06d830416e07e), (135,0x1d80db06a834016808c0248114068005), (137,0x155015009804501a00b004901b80c005202000c8058014008), (253,0x2c010007c83b81cc0e405c02d016009103081600a004001b00d005c020), (294,0x94046015009803401600700290100064010007), (332,0xa482a00d0030014809801a008), (334,0x15502500a804501a006e0300148064014008), (340,0x2000ee06082f81700b0057823808002e), (355,0x7b036c1b00d706a833c18c056), (357,0x12806782d015008e044021c0d005601a00c0052008), (358,0xa804c01a00b004902280e00600290100064010005), (359,0x46415006801c00a404c008), (377,0xb40488234098034), (396,0x2a013006802c00e0052026010006402c008), (398,0x4001b40c105c02dc1600a10490244114040), (399,0xa404a41f20f107483341900b805b82d012208c03881a00c205802a8140098049022810006c03401800a4040008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21b02ad81b0c12b2085d057f402ee0dbe07fb040b8172c12ae06b7035c81aec15120c4903748249408d606d100788118c0da60471023a811cc0fe206cd036080774040a00bb03618217402f101dd82e581fec08ea047303f881aec0d7201f500f6807741a3602f7037080ddc030b0d070203405e60d9a06bb035c81b04229208b3045180e540d8e038d036281efc132206e100e880b8c04d601f5016a8261202c30fa9035e806b40d7606c1036681ae40d86085d035b82a24189206e904928118c0da6046b0368811c408ea047303f881b742172051903ec81f5c0f7e08b3000380714071a078f06a68291406de037700b0836e40dbd0161836e81b440e1a00f107ee81da41b4e0161065d403260da200f100d683f740d760a89062481ae40d6e0721000f81b540192076900de833ac1b4e0cbb036e805860dae02dd024e803de1a0606e08064c1aec0d7206df03fd8254c0dc201d1005d8081403de01f50171807140db900bb87ee81aec15120c49035c81adc150e0121010c804140dba020905a44007e01e206eb00d68007c03720d05049882dc2000f06dd02e781b0c0fce06bb036081b340d72085d01e3823bc114610fd07bd822cc0f1e0fa9035e82914072a07d503ec80e3c1c2a06c5036383f740e86070900b58032416b6055902ad81b4c0642023500038100c0816001b005d82c020193016b035d81b040d8606cd035c821740dba07e701e38228c21fa0f7b070a81c240d8a074302e7823bc1166078f07d481af4148a01ad01ca81efc0e4a07d503ec80e3c0f2a0771036383f740bea08b7020380c840192055d05a9808c40da60b6302988365c02c206d5000f803dc125a113480b0c1b8402d606dd02af816440b2a049d030881b5c10c60f8904df4055e093a0b288093c1b0c217606da808dc17fc0bfa04f500fa81b620233057902c1816240dba06e1017080a0a01d70fdd035d82a24189206cd035c81b040d6e015700b7805840da60e99036881e6c1ebe02ff06a1824940e0a002105bc8033e1bb6097e8010c0084066a06d48040c3f740d760a89062481adc023610fb0851400a605f2074b0001800140d7a01ad07ee81aec15120c49036681ae40d8206b7018f8029c0052025501028049c0252012d001f800f41fda065b02f48191410ba064b01458236c163a00e1044b81c440e2e073b039981d4c07fa0249003c8310c0102011f0067400a6000a06bd000180c7c014e02f900d683f740d760a89062481adc01d601bb0014807fc00fa06d5001f800f4162e0ea703828428c0246069b00bc8236a01d70005035e8000c063e00a7017c81d2c035a0fdd03298192c023610a30328804640e0a0707001f801f401d61116808cc1aec0d8206cd035c821740fe206bd00d683f7415120c49035b824941d4e038b007b81bd401e20397036a800f40da207d70075811ac1e1e02ad036f400a6000a06bd000180c7c014e02f900d683f740d760a89062481ae40d6e01bb00ff801f4007e003d0014824941d4e0347037a844640246069b03408046403de115300c281a640dba0b4f036b400a6000a06bd00d683f74014e02f900dd801f4007e00ed03a58000c0e0a0029085181b5c0d02049b08a980ab418be06dc80ddc00140d7a00a703a583f740d760a89062481adc185a0829050883a9c0e0e07030851800fc0d020ba48020c1b1c0016000303f8800140d7a01ad035d81ae40d9205cf01dd8010c006a06e1017280c7c042a0297036a801040dbe081703fd8267c1fde038101b780ddc0f5201bb012f809240ece06d10192c11ac060f079b055d8320203770817035d81ae403de0e7f00e881b440da6046b03cd833ba00830297036a8000c001606c7036480eec063e0215001a81b8405ca05cf03b280104037600f5012f82a340dae057901688164a052f000303f881b240b9e06c701dd8010c060e0765014b40c1e0d9205cf03f881aec0d7206df040b815840ff6099f051e82d9a052f0003000581b1c0d9203bb018f80854006a06e101728173c000a06bd00d68010401ea0307012a8097c102e06b302b0807b4052e0110818fc1b340d7606b90360842ac0d850307802081b1c006a06e1017281b24077605cf00058000c0fe20005035e806b401ea0255012f803e403f601bd008880bb608d606d080fdc0ad404be01ed01c08241c144604028088c3f74202e105d00de8046c0da2079b0606403e60d9207dd040c822dc0da20381053a403d60d9207f101248347c1d3600f88020c1b1c006a06e1017281b24077605cf000181fc404220041007a809241a3e00f9811481b1411fa06d3018380aa201eb102f010881abc05ca0003000281af4035a0fdd012a8097c023601ed051c83f8c0d1e101700e881b440da6006f840c830a20083102f010881abc00060005035e806b41fba0e9b029e8151404920255012f8046c03da0fe303478405c0da2079b06be400d6000607f103648173c077600430005800140d7a01ad035d81ae40ae60a2b01ef81fec12060a9f036f80e0406de0765017681ea4006a06d500e480844205e06b5053483a6c0a620249085481b4a006b06c901dd8000c0fe20a2b03fd81b7c05da0765039f8173c0016003500dd80acc05460e9f071d822420017000303f8800140d7a01ad07ee81aec15120c49036681ae40d8206b702a88146c0a9e053f02a38145c0a220519028581b0c0e92000b036a801bc023610a3002482e9c0d1600f7007c803d40dae06d1036983a9c0f36086f038081c140e0e0111022581ffc087e09d102b58044c0d8e031901b28029c0d92031f0011801040dc203df00bdc13cc0b650041839981cdc0fe206c703648010c000a06bd06ce81b2c0d9a02e500fd8097c03fa02b30552801041fde017b06d281b7a03f702e5039981cdc202e07f100fd807b400fe04d1033580944056a0d81036f40c7e0a3206c3000281af41fba01ad028d8145c00de10a3035b81aec15120c49000581b54023600f7075381c140e0e0319005380d940d720749008981b1c174e06d1000181e6c063d) (ReplayFast.packedGroup 3 0xfac1fc41fba06bb0544831240d9a06b9036081adc1806040303708153403a201f7010282a1c043206c3042e8353202f301ad03f881b7c0ff605cb0420802ee03ea04630369811ac0da20471023a811cc0fe20fdd035d82a24189206cd035c81b040d6e017904ea80814150e0219010d81b0c0176085d04648249a02f301f5036f8172c0ff60817023181b4c08d606d10238811d408e607f107ee81aec15120c49035c81adc09c201c5067d8159c1e960179054380814051e09bb0140832f403a20ff10363828ac0dc101f5836f81fec0d7606b9068d80b8c06de037707a6405e60dbe081703f881b340d7606b90360808440432))
def a17 : List (Nat × Nat) := [(3,0x7883a01c00c105a02440f006102480d0050011), (5,0x1f20f107482d00e20610280124068020), (15,0xaa80e0066032011406102a814009e04d02480900400190060028010005), (16,0x16809504280d0032015), (20,0xf107402e016e0b403881a00c20500248104068020), (26,0xff07c83c416e0b403881840a004902000d0060020), (32,0x7c83c4168071030814009204001b00d0060020), (55,0x3c41b80cf066831012204c), (64,0x2900c805a01a00b005002480d002e015), (93,0x1e20d506883041700b404881f00f206102c0124068020), (100,0xf107603a01c00cc06403041700b404f02700c205002781240680290100064018005), (103,0x1480668320148094046022010a06802c012408c008), (117,0x2900b4054829011007103401600a204901a006402e015), (122,0x17008003c41700b404882000fe07d03881b00d005002000d8068030), (123,0x1f20e806c035c1820b805a01f80f0034), (124,0x5801f20f107682e016809104001f40c20580280100068020), (136,0x5201e20ec06a834016809103e81a00c205d02c0140092034), (140,0x2f00f706b82dc1680710340160070034), (141,0x16006f83741920b405082440b005002480d0040011), (147,0x7403841820b404881c0068028), (171,0x3e41e60d706a831812c056), (176,0xf106a83441820b805a02440f006102480d0050005), (188,0xf106a83441820b805a02440f80790308124068019), (189,0x8003fc1ec0ee06b833c17c07e), (194,0x8003fc1fa0fb06082f01700b004e0248114040), (221,0x5202500f105a02a010007103401600a004902080d0052020), (238,0x5801fa0fb07883441820b805a02440f206102e0160068020), (250,0x1e20e006883201820bc05c02d014009104001e40c205c02c014009e04d0248100068010), (253,0xb884001f80f907403541820b8058024410007d03c01b00c205c02c0140080020), (374,0x1e20d105a0244098034), (387,0x2000fd076036c1a00cd05e02e813c09204882280f804c), (399,0x3a01700b705a0244068028), (402,0x2000fd07883b01b60cd05e02e813c09204882280f804c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf074a812c4094e0acf036a81b5c1dc20e1c80fec1aec0d9a06b9054483a640d8206bd04268001402dd015b835d81b340d720a89074c81b040d7a084d07d4802440db60a1f067681b4c02b606dd010c81b3c02df0c0505174056e0da2070d035e83ea4012206db087384204079203a10367803c404320141019e81b5c032e01cb077b834b41b8a06d480a0c1b3c0d7a035d058d83a540bd50091835e83ea4042a0213010b81b3c210206dc8018c2a2400b60e9903f68037c00b206bd07d481d140d7606cd035c81b04109a005d03cb82aa411ce06d300ad800c402de06cf023881b6c01ae009108408148c21390091802e801640d7a0fa9035d81b340d720a89002d83a640d82084d03f682aa40f2e08e703698056c0062016f0367811c40db600d7076281d9c0d6e0c49037583a9c01be0745002f81b74174202130127844ec0e4a09c3036a8068c01220ace806bc1dc4078a0e4107724024600be06c1035c81b340d760a89002d83a6400ba07ed002c81af4109a0797047383ea40e8a06b70194831240da60cf90554805bc0d9e0471036d8084c02b60ec503b381bac1d4e01fd037d83b440dc206f905d080ad404be025701288119c21c600d7039281cac0e6a09c3036a806e41c3a01f70438804d410b605bf00ea81b5c02820d7f02c2802440d8a03030501407f61512005b074c81fb40d7606cd035c81b0400b206bd04268017402de06cf076282aa408e20fa9036d82e8404be024f0109800c40f2e08e703698056c0ee210e303a28017c029e035d01ad83904065e0ee7036a842fc03720341043881b5a02df005d002d82a241d3206bb036681ae40d820059035e821340fda0aa903cb8239c0da6015b035b831240dd60ea7006f83ea40e8a005f07ee8042402de0471032483b14086a06db0840808541be206dd0127809540356113b009181c941e9d016f85448016c1d320059035e80174041603c900b7807f2041706c1035c81b340d760a89002d83a6400ba07ed002c81af4109a0797047381b4c0d6e0c49037583a9c02120fdd001882aa402b610e3006f83ea400be06dd00d58086421460129014780a040506014f01ad8082c10e5014f87d481d14078a03b9085f400c600ba005b054483a640d7606cd035c81b0400b206bd042681fb415520797047381b4c02b606b7062481bac1d4e10e3006f83ea40e8a005f074a801a40d9e0fdd0084800c4079203c501dc81b740d8e021905bb804a421450069874a82a241d3206bb036681ae40d82084d055481e5c11ce06d300ad83ea408e204bd0762812c4094e06db036e81b540dae0ba100dc821fa00630059035e83a540d6e06b905448016c1d3206bb036681b04109a005d03f681e5c06520c49047381b4c19f20aa900ad81bac1d4e077108718037c1f52005f07ee80424086601fd036e808642146020501478053c05020283010581b5416360e8f03da81b5c1bea0e5500e58259c19c60ee1001880f6c03ee06e1036f824e40a7601bd0031801a4074e06d103e482aca041706dd07a581af41f520219054483a640d7606cd035c81b04109a07ed055481e5c11ce06d300ad83ccc1c7607fb077081b5c1d1e098303bf80cb4040e06d106c1806e4102e05cb04aa4081e0ff6079703f681aec15120c49035c81adc08d6081b036d83ac40fc20edf0370407f60d8206b9036681aec1512005b074c801740fda0059035e821340f2e08e7036981adc189206eb0753804241fba0aa900ad8438c1f520745002f806b40daa01fd025481b5c1dee06d1023581b6c042a10a30758809540dc20a4b052381b7c045a0d570362407f600b206bd05448016c1d3206bb036681ae40d82084d00d681b5400ba07ed03cb8239c0da606b7062481bac1d4e010907ee80ca419f20aa900ad81dc421c600df07d481d1400be035d072081ed41caa01fd0368811ac0db6021507738428c025210d7039b844ea03fb010907ee83ea40d7600ef077b804840dae034101a2837fc127101ad8197805e60966104880b7c1aec0d9a06b9036081af4109a0dcf00d0806bc10e610488095c1bac0ee20797075380ca4014f0009072a4028e0da60a89074c81fb40d7606cd035c81b040d7a084d04fe82c6c01030d4307358304200fb012503a283a6400b60a7f077683a9a007f074507ee805a40c9606810002842940d7a007d009480164007b003d0040800fa00ab0a89074c81d141fba06bb062481adc02de064b0340800140d7a00a7002a84004002d0087836c807b41cfe01c5036a4009e037a0769035b81aec15120c49035c8249c0f7a06c30753804241c2a07d503ec81fc41fba0219010a81b74004e05cf04c78048401de06d5004380de409660d37045b8164403da075906d44021e0dba05cf00de81adc0d760a89062481ae4124e07bd036181f041d4e072503ea81f641fba06bd00438101c014e02f103a28296c03d90087835e804241fba0121007781b540dba05cf02ad83a6c16b601bd035d82a24189206cd036081adc010e06e100e88419403fa0207077c8270411fa06fd004fc027c007d008784be816b40abe05948013c1f540fb207f1035d8081413aa1065069b80bc40dc2037905158349c0d7a06c706ff81b14004e0009049c401ae21a20b4c802bc0e0c00b208b68026c06b408c606d3023581b4408e20475023981fc41fba06bb0544831240d7206b700bc8011419d60fe3049380814150e0219010781ef40d8500458175811ac0da201bd03b4806b408c606d30238811d408e607f107ee81aec15120c49036581b340d7206c1035f81adc0706005700228013400b2099f00fa81cfc0faa07db048183684041606e102e282a7c07be03e501f58279c07d206c7036281c541f42092b005181c9c121e091f04898246c122a0917037281b9c041e0a870094804ac055e0ff30151839c410ba0aad0522808cc00d609d700434083e0d9a06bb035c81b040432021b05fc81b0a041702eb00de8074403ee0205015982a1c1f96020b0107830f203eb04630369811ac0da20471023a811cc03e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84d05c781b440dba005f0871800c40ee606b706248249c02b60fa906f68037c0e8a06db05c98093c052a020b04bc81b1c135206d7042480f1400ea0bbd084b839820417005f002e8016400b60a89074c8438c0d9a06b9035d81b0400620773035b83124124e015b03f681af4109a0b8f036883ea40e8a06db05c980ad40ece099d0369805440dba) (ReplayFast.packedGroup 1 0x7585c781b440e1a00750238807f410a20fdd0078819240f1a0b4106168186c05120cdd04b780ee41be9007585448016c1d3207ed002e81aec0d9a06b90360801640d7a))))
def a18 : List (Nat × Nat) := [(19,0x3c41d00e006082e01680a504881f40d206102c014009e04d02480d0040004), (24,0x3041680850308104068021), (30,0x29011806402d013006802c014009203801a0080032008), (31,0xf106082d00e2068030816009204101c00d0052024), (34,0xf106883041700b404881f40f206102480d0042019), (38,0x7883541a20c105c02d01220790308124068019), (42,0x3c41820b404801c40d00580248104068029), (43,0xf907883041780b80488184042019), (52,0x7003641920b405802801320850400184068010), (53,0xf907403841820bc05a02a4122034), (58,0x3e01920c105a02c0140099048822010e08404001a00c204101c00d00600290108060020005), (62,0xafc5540a482400d006102801240820380148090014008), (64,0xce05a02c015c0a004b824411008602780d005e010), (67,0x16007c83b01c00c105a02000b00500268124068020), (72,0xb403881a4068018), (79,0x11804c016006e029010006402c008), (81,0x6a83381820b805b82d015c0a001a00bc030010), (83,0x6702b813c08f043013c05e007), (107,0x6c03041680a905002641100850388140052021), (149,0x55406702c015c0a004f024411008502780bc02000a), (160,0x3e41c00c805c02d014009604402000c204f02680d0030008), (167,0x12806082e41680990340104068008), (173,0x7003041680a004382000d206101a0060020005), (183,0x1e20c905002641220880380120030010), (188,0x7c835418209904a0244110018), (214,0x7c8354182099048822010a018), (250,0xf106883041780b805a028012208003c81840b80580248100068010), (254,0x7883241680a002400d0030010), (259,0xfd06883341900c105c02d01480a004e024410a08003e01a00aa0500278124068029), (263,0xb805a02c014809103c81a4092034)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10a50377827bc056a025b012c81e6c08ce0b8f04288274c12da07d1017d80c040f220a1307de8331c0daa07a303d081ebc100e080900d182fdc1c3a01b90140805fc1e961137008a404c60d7a06db004881b4c02b206c501168291c04be0295008681b740d7606cd035c82a241d3206c1042681b440f36046705c78214413a6096d03e880bec06020791050983ef4198e06d503d181e840f5e080704048068c17ee086d014081b7c1cbe013107a58045612e20fa10573822ec0dc1010d836e81aec0d9a06b9054483a640d82084d074a812dc096204a7014080a0c0daa06d707a5838ec04d208710370806e40da20467040d8274c18c500df835b81aec15120c49035c80224124e06cd036081dcc0db60159002c802440d7a0fa903a28016c1d32005f002e82ccc0f3606d105c981d9c04ae00df025881b5401ff00ff013f4037e00be0059036d802440d7a0fa903a282a2400b60e99036681ae40d7606c1004481dcc00ba0b3303cd81b4417260295017e801d40dba0ff100188037c0d8e09a9036b8212412ea0e60806fc017c00b206db004881af41f52074505448016c1d3206cd035c81aec0d82008903b9801741666079b036882e4c052a0257012781d9c0fb607df017e8056400ea06dd07f882134189206b701c880cec1cee09f1045280d74211e06d707ae82a74202e01bd04b383d2c21fe06de8044c1b6c02b20075036e83fc400b20091001881af41f520745035d81b340d720a89002d83a640d82084d00258014c00be005d03cb828040daa01a305fb81b7c011207e30555803641d8a032902378071c03aa01cb00e882e4c0ece0303003481b5c0dc20253047c82b3c1f42058507a581c4c1e92075303638039412d60341062e81dfc0f02032d0249812540a6e053903d4810c408f6099b0405402260d6e06bb0544831240dd60ea703b881b6c02b206cd035c83a640d82084d07d481b1420f200630004808b40d8e0a47012780944011a072b089d81fa41c960ee501de801a41c810075802c81b6c012206bd07d481d140d7606cd035c82a2400b60e9903608213400be005d062481adc097a00df06a182494011206d3003a8056407820c1f050e81b5c0daa019100e58045401b206c50004808b41ae500d9836d82a241d3206cd035d81ae40d8207e3055583b1408de0d628044c1adc0d7206bb05448312401be092506a18016421020521035e812f40db6009103668016c1d3206c1042683ea400be005d022f8242410a2096d036280c2c00c6024901e08307c06ba0a49036b80d0c02c60089021c83f74021a00d5849a8413a011306bb036681ae41512005b074c81b0400b206bd042681b6c097a00df06a18117c00ba085104b68092407820a4900b181b2c060a06bf00258014c133a07d10840835541b42092b04878247c1226091b048a8245c0dca06e701ae80d0c0f2e09c3036a81adc1892092507d4824240d8a0063018581f1c0a2a050f02908024400620745002f828c408a210210226841441726076700dc8093c04a20257015a83c2c052e0089089d81cac0e6607230047802341d9203fd0058827b4044e092107378248c0b3e05b08044c1d9c00b206bd01a181adc0d7206bb054483124124a0fa903628018c00b60e99036681b04109a005d04b68350c0e8a004b00298017c146200d5006c80224011e022b039781c9c0dc2013507d0824841cde075d01f78294c22250297836581b341226091b048a8245c0dca06e7035e812f40782035d01a18350c21020d55035b81ae40d760a890624824941f5206c50031814540a1e0521004881d14146206c1014b844ec01aa00890047808ac0e4e06e10490839bc13c203ef07b68261a052f06c503a281aec0d72072b03918023c011a09ed0113827841245016380b48058c087206d10135c11341cd10249835b81ae40d760a8906248037c124a0059035e83ea40d9a005b074c81b04109a005d048481b1400c6045f042880c2c12da0d43084081484097a06db0048800c400be021701248058c22c606d08124c37e40d8e06db03a2808cc22760b97011ac1cdc168d02338127803b4048a021b839d8333a02b706c50363802dc1bf2074500ad842fa042f06c50363802dc1bf20745035d82a24189206b9035b83f741dfa015b852c803b419d2008e806fc1aec0d9a06b905448016c1d3206c1002c81af4109a005d054782cc400eb0059035e83ea41bf206c70840814840db60091001881d141512005b074c8017c00ba06d3084e805640fc610788018c01640d7a0fa903a281aec0d9a06b905448016c1d3206c104268017c00ba0c49035b8037c0fda10e3001881dcc124e015b003a8082c0d46099d084081b6c0a42109c8105c1af4079206cd035c81aec0d820773035b82a241892092700ad83ea41bda0e99042681b3c1fba020b050f833b40da20ce1036981c3401e20141019e81b5c032e0ef706d181b54042b04b3081d4082e0d9e0fdd035e80f240d6e06bb0544831240d720927036681b040ee60e99042683ea40db60169010581c3401e20df10759838a404aa06d5081d812d42231020b836781b6c02d20fdd035e80f2415120e9903f681aec0d9a06b9036082134189206b703688364c0f360d11059981e340d8a0a8b058d808b41d2a04a9036a8291c0dae02550024401d600ba0059002f8016c15120e99087181b340d7206bb0360800c40ee606b706248249c02b607ed035e821341f5206dd003a81b3c1fba01ab010581b6c02d2021103688364c0f360d11059981e340d8a022d05238093c04aa014f03458084e163606d48108c03c421bd020b836e801d40d9e01ab07ee8017400b2005f002d82a241d3210e3036681ae40d7606c1001881dcc0d6e0c4904938056c0d7a0fa906f681fb401be074504268287c19da06d1067081b4c0e1a0a870078836fc0252028f009f830b4029e028304fa818640dbe0983077081b5a00eb005d002c8017c00b60a89074c8438c0d9a06b9035d81b0400620773035b83124124e015b03f68037c0d7a0fa903a28213400e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc2d04f7804c40ece01150791809fc11e60da1049482434123a00b1055a83e8201630753005880392022b005d002c8017c00b60053002581af41f520745003a81b741fe206cd035c81aec0d8206d3004481dcc01be0a89074c821340db601590018841e40d8e00910362808b4148e025f014a8043412d60e77035b83124124e024f0616804c41bda) (ReplayFast.packedGroup 0 0x456148e024f01298095c04be02950086825ac1cee))))
def a19 : List (Nat × Nat) := [(24,0x1820b40308104068021), (58,0x7c83c01920b40308104068021), (68,0xf006482d010a0610278104068021), (88,0xa0030010004101d80e006002f), (106,0x2aa03c01b00b4054028013208a0440218100071034014008c04101780a404c0160070028010007), (108,0xf006482d015e0a0044021410006803081780b005502800d0060010), (111,0xf006482d015e0610278104068021), (127,0x2980cc05a01b00c20550280134068005), (134,0xbc05801f00d906482d014009904001a00c205002780e0068010), (138,0x3e01e00ce06483081800b705a02b81440a004c822010e08003881b80d0061028013c08404101c00d006002f014808804201e00e0060020005), (173,0xc005b02d015c0a804001a0082034014809801c008), (177,0x1d80d8068033c1920c405a023c11008503881840a2034), (261,0xf907003201820b4050021010006101a00c0030010), (264,0x3c019007903881a00b004d0248104010005), (265,0xb805a02801320960440150068018), (266,0x1f20d505c0288140099044021c030015), (267,0xc005b02d015c0a804001c409204101a00a404c00e), (269,0xa0030010006d02080e006e02f), (281,0x9483c018008003881a00a004101c00dc06002f), (282,0xa083c01000710340140060025), (309,0x76033c19a0c9063823c10a04c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfdd062482a1c051e028107a5811cc040a0e8303f18259c03960d2b0370807dc0daa053300de80c8c0dbe0fa106ca816f40e260996803ac1aec0d9a06b905448016c1d3206c1002c81af4109a005d000481b141556006307d481d1400be00a906fc83fc40dba0c1f036b801cc143e0ced023981b44027606d28039c1b040d7206bb036681af415120e99042680e7c0daa0191036782aac02da07e307ee831240d6e06db004883acc009206d1012a81e6c1c460d1105258291c166606d3036f808a4045e0d43037083b2c0ae605bb01f883b3a00130063036783f7400b206bd07d481d140d7606cd035c82a2400b60e9903608213400be005d062481adc00ea06dd000481b6c01220169004080d941bf20c1f01cf81b5c0daa0191002483acc04aa0129036880914148e0737011681b4c1d6e045b03f48214400e60141817f82bf2010300630367800240db60169002c8024400ea06dd07ee800c40d7a0fa903a281aec0d9a06b905448016c1d3206c104268017c00ba0c49035b801840d8e03c1060f80e7c0dae06d500c8801241d660255009481b44148e0a6b03cd808b40fd208e70369401860e8a02330030801e40e6e0733071b8091200130075036e8018c0d7606cd035c82a2400b60e990360801640d7a084d07d48017c00ba0a1f0002833b40da206d300408439c1432013b06fc80022027706cf07ee81af40d9a06bb035c81b0407820c1f01cf81b5c0daa00b780c883bda00130a89002d83a6400b206bd000281aec0d9a06b903608213400ea06dd002e83ea4010210e7050c833b40da6006303678287c19c206d107ee800c40e8a004b00298017c0d8e0061005b800240daa01a10077806e41dee0f8b036b807dc095201d107c881b84199e0a430399833f4079e0fba8004c1aec0d9a06b9054483a640d8206bd0426812cc001203cf01ae838441c190009835e83ea40d8e0061054483a640d7606b9036081b34109a0ced036981b3c143e0ce1036881fc41fba00df01b1800240dae107f00cb804141c2a0ded0078801dc026b01290090400261f52006107ee81aec15120c49035c81adc067a033901a28249402120009061b841dc02630737003b4037e1fba0fa9035d82a24189206cd035c81b040d6e032f019981dcc124e0ded05b7801da01030a89002d83a6400ba06bb035c81b040d9a0059035e8213419da06d3050f81b4400ea06dd003181b3c00620fa903a28012c00a6005f062481adc010201a100d78065c03c606d5036b828741d1e06c706fc80f3c185600ed009d83d24199e073b039c833f41d0a10d907d080226067203628040c2a2400b60e99002e81aec0d7206c10366801640d7a084d067681b4c00c606cf050f833840da207f1003a81b741fba0fa9002f831240d6e0a8701028020406ca0df9060f81b5c073e06d500dc821c408e604b9075c4020600c606cf05448016c1d32005d035d81ae40d8206cd002c81af4109a0ced050f833840d6e06d3036883f7418920a870096804a4040a07f1003a81b7400620fa903a28012c00a6005f0535802c4218603cf003883a0c02820fa1019b8020200eb0063036781aec0d9a06b905448016c1d3206c1002c81af4109a0fa9002e83fc4043201ab004483fcc025200df050f81fc419da0075067080456218a06d2806fc3fc400c606cf004483fcc0512012900768093c03560059035e83ea404320fdd001881d140d7606cd035c82a2400b60e9903608213400be005d062481adc0db60df105d8805a404660a4b052383fdc0da20741039d844640d8e06df0116808c40dc2079b007281b4c07fa0eb7022d81f4410a202ff01828350c124a041d06bf82a5c0896083f036b8113c023205b08044c018c0d9e01ab002c81af41f52021907f883f74006206bb036681ae41512005b074c81b04109a005f002e831240d6e10c3003a81b6c02d2008f0369808b401120a4705558095408ee068b054381e6c0daa0b33070c4023e0db60a89002d83a640fd200630367806ac00b206bd07d4808641fba06bb036681ae40d82084d002e831240d6e0eb707bb81b44042209268044c1b3c0db6016907ee81af41f521079011681b1c148e03bd012a81a2c224a0212803ac018c0d9e01ab002c81af41f52021907f883f7400620745035d81b340d720a89002d83a640d82084d00258014c00be005d062481b2c0d7e06b7050f833b40da20ce1036982a1c040a012d0741802c420d50063802c81af41f520745035d81b340d720a89002d83a640d82084d002e831240d6e006303f8811c411b201fd035182aa41556085103eb83f740dba0773049381b140f1e0ff1010c837b400ea0c2d003c81474072e006107c2401d600b60a89074c81aec0d9a06b90360801640d7a084d002e8018c143e06d100fe81adc189207f1023882aa4124e00f1042881dcc05f606a3036e83fc4155606c50676833840da6003107d481d1400960053002f803b4027600b1079183e8200c70031002c81af41f520745035d81b340d720a89002d83a640d82084d00258014c00be005d062481b2c0d7e06b7036d8024400ea06dd07f88022408be099d0484821440fa207e9036280c2c05fe030506a182494140206d500d18018c172606d10208835fc1b42092b04878247c1226091b048a8245c0dca06e7004680a240522113b07f9829ac0e6e072304af81bdc0df60247036b83c341815008d836e8068c0db6028101418098c04c20c0b05238091c02d20bcd04af809b40dad0063836e8068c0d8a0059035e83ea400c60ff10048800c40e8a004b00298017c0d760a89062481b2c0d7206bf035b8093c04a20253012e80a5422760a6b05cb802c41e660281014181cac0e660723037b81bec0d8e0fa1036f8098418de008f004683b2407fa09ed0113808c404420a5304a5813cc18b60c7f013d4022600ea06dd07f8801640db60091001881af41f520745035d81b340d720a89002d83a640d82084d00258014c00be005d062481b2c0d7e06b70369805640112077304938037c0d8a10790116804540d8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc49035b8287c19da0473036881b4c027606dd010c806ac150e01290147804b4027e02af0141831bc010206d700ac81b541c3a00ef00dc8189c19fa01d500e8803940dc20533062e40566093e0e8f04b580ef4065e00a986168249a010306dd036783ea4043201ab035d81b340d720a89074c81b04109a06c50555805b40d6e0ced03698287c0da2) (ReplayFast.packedGroup 0 0x40c014c00be))))
def a20 : List (Nat × Nat) := [(4,0x16806102080d005e021), (48,0x780300100071034014008203801b80bc052008), (49,0x1920b40308104068021), (57,0x1f20f006402dc1680af05002000c205701a00c0030010), (58,0x16806102080e4068021), (64,0xafc0f106883201840c005b82d015e0a2050026412409104502200c2050024810407003401800b805202100f0060020008), (68,0x6c035c14009f04c8250110018), (70,0x38185e02e00f8078034019e0c906202d013208804001a00c205501c00d006002f), (71,0xf006782d01520790308104068021), (84,0x15502500a804502100d004901c00c005200a), (91,0x1c00c804001840ae0550278134092008), (111,0x3541680a804c825409a04901c00d0060026), (138,0x14807083381900b4058028012206802c0140068010), (152,0x9402a00da03801800a404c008), (154,0x9483200b00500248118088008), (157,0xf9070032016e0b405002201000610278134068018), (160,0x554067824411e08a01780a404e00a), (172,0x15502500d706a830816e0a2050026412408a04401a009203801800a403000a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa89062481b340d7206c1035b8014c0d9e1087002c81c2c02ca001b0006801741342005b036a806c4033206d705668147c0a3a0829085281bfc00bf0ded0492401761fe2000508b38456c1de206d504fd8387200b70a7704dd81b7c176e06e100e880764039a06d3036b814d411bd0059801780494210e012d010280bdc1fe20005035d81b340d7206c1042681fc41556037901bd80dc406d200e1059d82c640ea60757036f826ec1b420bb707ca81b8200a7028f036e80bdc1fe206bb036681ae40d82084d03a2808640356015f014180a041e96004b02398459c1f4d004b80968081405ee0ff10017807b413760a77080b81b7c21ea0817067d825c40b9606e10018c0b0c112d002f854481b340d7606b903608017400b2005f002d8014c009606bd074c83ea4109a074500188018c0d9e0fdd000481b140fc60aab00b6801d4010206c7001780954040a01290147804b41e92010503688048419da047303698019c0dba021900d583a0c22be0fa10370814cc06450067802c8017c0d7a0fa903a28018c0d9e002f012a8017400b60fdd054483a64001206c503f181aec0d9a06b90360821341556016d003a802040252010503688048400ce06d7062481adc09520071003b835ac0652070f03cb81dcc124e0ded019e803c412620363019983f3a00ef0a89002d83a6400ba06bb035c81b040d9a0059035e8213400be0fa903a28018c0d9e002f012a83f74001206c503f182aac02da00750040804a4020a06d10090833b40da6013f009681b1c00620303084b801dc0e6e10928090c1b6c01220df08082c1b1c0d7606cd035c82a241d3206c1035e821341f52046b068881b6c212e0091003cc306c00f1002f803381b5c010206c7003a8018c0d9e06bb036681ae41512005b074c81b0400b206bd042680174001206c50555805b40fc60fdd07d481d14189206b7001781b4408d6079b0711834440db60b330369833e4212e009106a1824940d1a0109036a83cfc21460e19024f80cbc0e4a0b130578400be00ce06d700408018c0d9e06bb036681ae41512005b074c81b0400b206bd042680174001206c50555805b41fba0fa903a28017c005e06db004882e4c1d66024f036a842fc093e013d086180d8c1eea08468017c018c0d9e06bb036681ae41512005b074c81b0400b206bd042680174001206c50555805b41fba0fa9062481adc19da06d3001781b7401bf021907ad400be1512005b074c801740d7606b9036081b3400b206bd0426833b40da60005050f8019c0dae00810363801d4001206c5055581f8c00c606cf07ee83ea40e8a005f062481adc095200710017835ac0652070f03e681e5c0ee6092706f680cf401e2036307e780ccc01be0d05049782d04177a09f5075483e7c12e603a5036f81b841d36054102b08264a005f0059035e800240d8a0071003381b5c09520a89002d83a6400ba06bb035c81b040d9a084d067681b4c143e00810363801d400c606cf0555805b41fba003107d481d1400960053002f831240d6e02fd067c80c0c062a1097049280424011e0fa3009083e8403420f49036a824dc01be002f01b14023e1a860fdd035e83ea40d760a89062481ae40d6e10d907a780d8c0e4a01ae8033c02040d8e0075003181b3c0d7606cd035c82a2400b60e990360801640d7a084d002e800240d8a0aab00b681f8c1fba0fa903a28017c189206b700cb8023c0dba0169004883aa40db60a19050f833b400e206d1036983bdc020a06d5025980644024210d9007880d8c1d4e0927070a8019c0f2e0f4f019481c9419f201af861b801da0323008f036e801640d7a0063036782a2400b60e9900b4802440db606bb036681ae40d82084d002e83aa414320ced03698017c1fba0197050f81b441dee06d502598072c010206c7003a800240d8a0aab00b681f8c00620fa903a28012c00a60205009683a0c03ee0f4907d0806f4133206df043080ca40b8e056103ed833ea02d3008f036e802040d8e0075003181b3c0d7606cd035c82a2400b60e990360801640d7a084d002e800240d8a0aab00b681f8c1fba0fa903a28017c01ca02550094842fc00e206db06f8809140da2073706888425c00f100e583678065c1fba06bb0544831240d7206b7088c8428c152e010500724023e00c606cf00cb802040d8e0075035d81b340d720a89002d83a640d820059035e8213400ba0009036282aac02da07e307ee800c41f52005f062481adc0432026f004784464152e082f0072c24941d4e00f106c94023e1f520219036381b140fc60fdd03a281aec15120c49035c81adc04aa01290147842fc05060071036d832e41d020a4701fe81cdc0cba0ae907168249201030063036781aec0d9a06b905448016c1d3206c1002c81af4109a005d000481b141556016d07ee83ea40e8a005f004081b6c012200e5036b8065c00e606dd00b48430c077a008f0369811dc105e079b012a82ccc1be20d43070c83b9402ff0331051f405a600ba0059002f8016c0d7a0fa903a28018c001206c50040803940dae0073036e81b6c01220075036781aec0d9a06b9054483a640d82084d0555805b41fba066306f882ec40da2073707118429417c606d28072c1aec0d9a06b905448016c1d3206c1002c81af4109a005d007281b7401df03c1060f4039600b206bd01a0802040db60091003a8018c0d9e06bb036681ae41512005b074c81b04109a005d000481b141556016d07ee83ea40e8a0c49035b806ac01ca06d5024f8056412d6012901978428c0ee6042f04d74039600c606cf00d580164010206db0048801d40d7606cd035c82a2400b60e99036081af4109a005d000481b141556016d03f183f7400620fa903a28012c00a6005f062481adc1d6606d103cd8388c14da0d11059981b4c06060d43034683ac404aa02050147832e40dc20a4b0523833c4023203fd029d81b7c1f420a5307658281a01030075003181b3c0d7606cd035c82a2400b60e990360801640d7a084d002e800240d8a0aab00b683f7400620fa903a28012c0101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe105c58053c075d0053836781b441032079b0235800140d7606cd035c81b04109a07f1045f81034202e04db04ea807cc0dbe06d3076380ab413f206e0800dc1b3c0f36046b035d81b340d7206c10426806c4033201a3036b81b54159a0a41028f814741eba10a505df8350a001b02af0092804a4040a06dd017b83fc4000a07f103a2800bc0d76) (ReplayFast.packedGroup 0 0x59836383dac0682051d0414828440726))))
def a21 : List (Nat × Nat) := [(6,0x14907c03c41680af04c82440c204d02080d0052008), (13,0x2500f106682d013209103c81840b204801c00d0060008), (23,0xb40308104068021), (24,0x14006002000fe07702f8104070020), (37,0x2920f4078838016807903b81840b00500268104068030), (41,0x1600a003c41c00d505a0264122080030816009804801c00d0060020), (44,0x28012807b03c41ae0cd06483081680af051026412409104502000d004802080e006c03401800a4040008), (45,0x2c00f107003401920b405802bc11c08003c81c00c20580280134068020), (47,0x155016808a0148094014006), (60,0xb804a01e008003881a00a003801800a404c008), (71,0x1b00b40540280118088043013409204602280e006e034018009803000e), (111,0x5540a40320114079030814009e04d02480a4014008), (114,0xa403201680b00500244110068030815c0a0034), (119,0x3e41ae0b70500264110018), (144,0x17007802d010004d02480d0060018), (191,0x7c03801a80c805c02801320880428160030015)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x12300798429414220725044c8276413860f688079c040c0d6e06bb0544831240dd60ea703cb81dc4000a06cd035c81b04109a07f1001781474161e0a7d019f843640daa0733047183e3201e306bb036681ae40d82084d055580dec0dba0219000281fc415120c49035b81dcc124e0ded017e82e541e4e0c2d066d81f7c1cc2051d036881b5c137a09b90370401ee1e3e0f2b028e802a200eb0a89036681aec0d7206c1088c801d40da60f2b000a81dca00eb10a303f881aec15120c49035c81adc150e010903688249405fa0cda801bc1aec15120c49035c81adc08e2046b023181b44150e06d2800dc1b7403560219000681aec0d9a06b903608213402d6003702388118c0642001a801bc1b7404320ff108b3805ac0356000d017b800140fe20745001781aec15120c49035c81adc006e079b03cb80c5c0da2092705918179400b6005380ff830b2006f06dd010c83fc422ce016b00d58003405ee06bb036681ae40d82084d03f881d14005e0037036881c2c00a60075003d82e1c06f200e981b48020200eb06bb036681ae40d82084d03a282a24189206b7002c8428c22320b23086c803cc1d4e092704bf81c941d8500538385805ac0e8a002f035d82a24189206cb035c81afc0d6e020300748453c03de0b8705c48177c0bca031b038e829e41d250037836e808641fe2116700b5806ac001a02f7035d81b340d7206c1042681d14005e08190029801d406d200770851844640102003701018453c03da05e702f180386202e0446801bc05ac0e8a002f035d82a24189206b7007082cec0e660a11036f83b0c0bce05e3075383c3c006d0081817b83fc4005e01ff0076809ca00ef016b00d58086405ee0ff103a2800bc0bca114f002c80384112e01ff03a981d5c163a01ef038f83e8200eb016b03a2800bc0d760a89062481ae40d6e0a9107118350c124a06d306ec817940bf6041108a78111c00b205fd0033c07fc13a90053835d81b340d7206c1042680de40be60e23000dc08940da5000d836e80bdc1fe206bb036681ae40d82084d03f881d14005e01290092800340da2046b03cd8006c043201ab0029805ac22ce005d01bc81784229a0b86802ec0494025a06bb036681ae40d82084d007080a2c0e72036905c34014e151206cd035d81ae40d820dd50029401660e8a05f302f2829c200a706bb036681ae40d82084d05558337c06f203690369805540515001b800681b440f36046b0096804a4040a06dd017b83fc40d7606cd035c81b04109a0745001782a240d9e001b002c82aac1baa0b95066f80de400a60d43036982cec0daa041107b9401660d9e000d03688206408d6028f010281b7405ee0ff1000281aec0d9a06b90360821340fe2002f002c83bc413be0f6b073a826f40daa06d7036981b84164e0bf304fd81b7a00b30745036e83fc40252000d03688006c0d9e012d01478081405ee000503f8800bc0d9a06bb035c81b040506028108b38014c0daa0e3b05db81b841d46026908af801640dad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cd035c81b04109a07f103a2800bc1556037b01b8828841632035301ac8006c172a0cdf06a181b4c02a206d1040c8104413b60b790223825fc0a3e101703928275403fe10a4800dc1aec0d9a06b9036082134001a06cf023882aac0dba0ff1000280dc41442034d01b480de405ee07f103a2800bc0f360797018981b440ee6015106f681b4c0a6a0f1f04d883d8c178e042102298147c1e4e06c7023681154100200ed05f0839140dc1000d835d81b340d7206c104268006c001a015500af81b4c0da2007b83cd8337a001b001b036e806ac0432000d017b83fc4000a06bb036681ae40d82084d03a2800bc15120c49035b800dc1556037901bd80da401020075003d81b4c01e206eb03cb83a9c0212) (ReplayFast.packedGroup 2 0x3c60d9e00050368834940a3a051f029a820640dba0ff103a281aec15120c49035c81adc08220e69069e821bc087a06d7080b81ea40f8600ed0535805d4217d00ed836e8066405ee0ff10017807fc01da028900f98225c1676028304b38073c07fa06df0138842820037000d0367811c40dba02f707f8800140d76))))
def a22 : List (Nat × Nat) := [(6,0x7c03c41680af04c82440c204902080d0052008), (13,0xf807882d015e09904881840a204101a00a4020008), (27,0x5201e20d105a02440d00580280124068008), (41,0xb082a00d004901c00c0052005), (44,0x140094032412208003401240820380148080022008), (46,0x5241c00d006002d0160099048823010005802801040700340180080022008), (51,0x94838010006102e016009e020), (58,0x2900f106402d015e09104401a00b005002480d0020008), (59,0x1c00c906002d013c09103c818409204101a00a4022008), (61,0x3c419e0cd0578244110010), (64,0x9483801800b404f01e40c20580280104068030), (112,0x1d80d0066831016808c0308174098034), (116,0x2520e006002d014209904881e40c20580280104068030), (118,0x12907c03b81c00c005a01a00c205c02b8104068030), (120,0x1f00f1070033c1800b405802bc13c09c04c8238118088042818409804802080d0052008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2243 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2243 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2243 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2243 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2243 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2243 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 15, outRef (384+i.val) < 2243 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 399) : outRef (i) < 2243 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 399 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 399 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 399 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 399 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 399 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 399 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 399 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 399 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 399 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 399 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 399 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 399 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 399 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 399 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 399 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 399 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 399 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 399 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 399 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 399 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 399 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 399 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 399 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 399 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 399 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 399 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 399 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 399 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 399 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 399 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 399 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 399 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 399 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 399 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 399 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 3, newAt (2240+i.val) < 399 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2243) : newAt (i) < 399 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 6746
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6746 < 399 := by omega
    have rr := routeEq (i-6746) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6746+(i-6746) by omega]
    change Replay.Sat f (wantedMask (i-6746))
    rw [ne]
    exact good _
