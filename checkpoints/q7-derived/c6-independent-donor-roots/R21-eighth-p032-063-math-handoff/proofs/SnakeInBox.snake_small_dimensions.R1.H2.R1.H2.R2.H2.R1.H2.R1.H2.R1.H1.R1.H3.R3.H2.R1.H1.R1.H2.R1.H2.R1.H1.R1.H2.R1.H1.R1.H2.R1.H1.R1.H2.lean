import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2065e6d3d89e813889cd224276168a7a45a02cf1668b312b895b16724792be9580ae85712b49550aba54d1b05212739398a12508286142cf1a7493c51d28e8a64632199042a014f0a48244c940890d9949c7fa3f61b910487fc41320204c82603f81f98fc8254128 else 0x73b85cc2e417173785c1cd616f733b8e81760b905b02d4166e3805938dafbb7cebe1de7d05482d5812141070cf0466b3b19387f0566325d582d13563a7acebe9e73af27693b275c4ec19a0cd69694b42d66f8179c1d00e852683c41d91050822410205102481aa4b) else (if page < 3 then 0x77f1754ba8faf2dc3bb5dd85de2eebfe0b7eef677a9749f52fa87755fe6fe37e5be35e89ff43e41ed908c84441c20d9069cf041f20f3d20832e74210dfc2fc97d0be2de846a43531b38d79e857e3bebdf12f402a11510a945622ad71fb8f9ce4e71736b8cdc62176 else 0x510a81d4497fcbfa5f9ef917a5456c09115c8bc45ba2c51db0e5805400600c7f8804800219f0ce80043fe0090cb7df4250fb67d67dd1f62118fb27dc1e7a1d07ab7899e75e2079b7839e92108f067871e9e192f0d83ebc160f90c873f421a104e4d81c9798b865c2)) else (if page < 6 then (if page < 5 then 0xc0be0530077ffbfbdfaaf96d3669a346e205280c0b604effd7f6bf4df2a1bace5671b3659c0cdc8764a69954ca965bc35f02580ac015ff6feb7e8be9df26f4cb415982cf166b1d081e474a39eade57840555baaef80a2baa384aed8f4a82d414a2a504a89540ca22 else 0xa23d4f688c665330cfe67f1463250928c94861530a5438c1c60da6e1844c2060fa7898329e642921453ca9df4ee21350f687943b7003835bece108d1b7e5c0b1956fe3822330e0e8d037f9c1519a707c6864bee118d2c9965d7818c025faef98d566a9b5c9ae9819) else (if page < 7 then 0xb17340aabad01ab0d571a01560aadd57ecbf53a63c31caa8d64e545aa95518a97a7ed3ee9f9477521a90947ea4152028fabe0971a2b25da8aa970a29d1491df509a84541aa0f562a371c48e2671438f9c64f847c13e0555cf7952c3dfd4fea5352835d5504d6b448 else 0xa8e545ea3f51ea8c546dfb6fe67f1406203d503a8053fea034fe7c63e16d60f55b723b25d94ecb76a3b39e72f35b56dab2d7b6bc742ba268bce847445171d0f45b72fdacdcb2e5da06b9728196aa6e03719b84e1970dd9cdafed7db16d609b07631ac1b602b0b62c))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x8f0c78ec1160fb70db7adbb763b705b7eed95998bfc60e30313cac55c1ae11143ac85c26b1b73aba6c436aef6f889255ee2416fb890d5e2e5b6f7b7b559a1df56cab2d5a6ac7568ab5d592ad5567862c2eed916c783cc282a676b5b8cc0b6093048a90546aa3351d else 0xbc35a82d4775db52dd7ef0f6a6bb05e52743692b4b4d7af0178e973cb865b72df96ecbc25e9746ba4ddea549668950d99e55166dba05dcacd7288b97dcceed578a929c92e4a124db8addd6e29776bc0c7e641520fb1cc82ec7163eb87ddbec7977dbbbc732391609) else (if page < 11 then 0x3ac9810bf05f12ec9734b945c92e4171cb805be2da96ccb5459e2ca1578aba54e2a51520a885432a11500a7c53c29a14c8a0e5052811404a004fd27d93e89f24ef27713ac9be4de26e13649b04022004ed67733bbb4ecef2d3d3bfb50dd6ed3f3c0b515d72d4975e else 0x4952d2c700a5752924954b092e491028c80c405325c40da3e3840350dd46e60670b2054426612f08f046823005d02d01642f60c100bb0ad84ac176062ff17d8be15e8af11760c455cdae3d6d0a61620a43986ec36192b3cd418a043d99e80ede76b3b39d90ec4761)) else (if page < 14 then (if page < 13 then 0xa68d3a6d1d4e6af2538abc164aa72d922bbd624a71d882bbb61bb0d586680f589a7c5516a894f4a98d2a6b1f56ea6ed36e7e5458a26510e87d3fe9fe4f0e7a0b6093ebf15f891f052b3a09e98d3d3e9344149cd154e494d538e9b98fa351169a3836a10e0525837b else 0x77d45b91323d57c1a26114aa27021a23496325b1b5d73673436dadb2a4495e39f8aa2ed290070739f326a95cb1f453d3122fc2bb47ec915542284b29dc8af136ffb7f5e0aef777eafbd7ead97770afc5b26ed76b6bb15bb2d1767fb41d942d0164fa8b5456a25514) else (if page < 15 then 0x5c7398611726652cb8a869cccb2dd36c8930edd1522a496713ca252c960ae24f5917c51a30070292a4554eeb24269c1d04680343714372a6c6ed73909339bd65af207d0663f44a874dd2b456136d8c120c50f141725337163952d5155530d3af24f970441e608d2b else 0x6e21276640ca391291eeb7eac648c9c6288872474d4f46b94a655341c88e003c0aaaca25f6d5d5546a9de16c70637e3200986716999b3569403bd75e2c04738ed31e54c9c7873298fbaf2068834519a03901d40e907303b41dc029014009005602c0060321646f92)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x9f33b15b7c6e12179bfe4ab2244df8cea4829521abb35a46c0a65c20ee947a3561aed2dd02f4a375091b082a8a3260c8a2ba4c5c38dd089064c9043d493a7ac84d1e9b1ad0f724c44b21b911d0ac441429d0ea837923c8e246e488a10d0914fb41c643ba8113a88f else 0x6d63b7e984dada13927090c7276e5cda93cb416380a898e201d662306bdd662c69ed89a27be25f26006a244d46113a46924942c4098bf796546fa8142a39d6a87d45ad27617443256b90d0672b9d9cb90c0e18eb675811f98f523da0d10d886229074b3ff6492a6a) else (if page < 19 then 0x2979c704c463c2cc0205d4e29f018ac5109517caca0cee01c49295751a84f8ed0859bdbca3e07e40322b28d283f4183694e3c4589a9c2c28632b39f7cdf509c09004150de58ea9983fb339010a9c8570d8469f3e0636a9f26985979114031a8eb0c7703732486dae else 0x48a2454a7e95e91fc8cd0ad2dc41a8a295109c46e1cf610a42b97b928568e48712241231642c6c514226897e910542aa55528717581be183787200e5be544cc267134d1ac5ee56174e4fc0354206384c0d0945498989cc480a32d9a3022186b673f92412de6d0ed1)) else (if page < 22 then (if page < 21 then 0x18206154e82ec66402a062cf820fbb69a55a84599236ec1872b5861b6d64806fe41f220e7203f16e0d07488d3958a896f507a3cd584c58e46ade5140891a2e91697621278e705769594e116101fc6db45e4aea5228b421e62e1152637aad285e7fe4a12094566289 else 0x847a09a8363652d716e6476523154aa1860a3b44230381266afe641c8a4a3c6740f6214c6a14280e52a04b605532f4038926af317980f5871e3961ca2c5d66c32e04f17a5620d618988e4165073b455a10436caac20e9ffc36e55ca5da10d02a2dc033548460e2ff) else (if page < 23 then 0x3712b6af8821381bd7dee75911ef4b46aa8079616407c7eebcf6ce45648e051a8ac50aa468db345f51b234447823baa5895c2f003eb4fc5baa7904fa279f2e31b7f8bde10ae49f05092c2c9702325b21459424b559c8d69c4e33d9a23a4d0e431e42015e195a33c else 0x1bbb04c5909574f313dd4e49c252f2e1c8569cd71a0149636924147915047e10794299798ce51b7889ee813931c13789b8d8e0bc31d518a5233c47e4c7f9d9a7b4136807c52b14d3e6453826b5055dc3f3268aa5f31e84808e4b965e150b808942d9e32f5a13e0c0))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x4050da5bbc88844b9c2e44346434681dc195256a1cd5b529494e4a5b8bd6a83edafdd0053d445150094f680082e18c0c6a1351535e3d5f98646f7023154456f478019a6ee8dabe67fb51cd9c22fc5c9ae84c5448566606b9780c1210a83e00227633432fe892a6c5 else 0x665001c1702ed913a3e4529426a333e1066e0fa90ad16682a4633738bac9f03170501d303f303590c919145ae8e30f2fbd5f703623ac0dd72b2de09d4ddc756afa5d4113233b038996115a9a72bb14bad3d45c8de000b3f699721265e579e1d470d42c1320972859) else (if page < 27 then 0x4c09f190db2235bc2adc920c07661af243861cc55da1a17bcbdd5ec160d77f4c7747bb6d0ba88499fabe26aa7fd5f2ada8970c275f82e7c78315a5d996357384525d02edab30c0f57e155180a05f5ddcf74226c1614d84d02d46e0669ce9c4feeb9203a9ba7b827d else 0x224821039ebf32c08028aceaf728a9c390c444f3662035d7689340a30a90c8c23164aff9382c085d6b0d185eb8875a2f15286ae66d1aae16eabee29c22253962d2605ce9625abb122682ac50ebd4248b0d661ed265c531015be5821c6962d79abac5fdb0856ec455)) else (if page < 30 then (if page < 29 then 0xc5362c7201880c6e6613177985cc1e4bf153a06c6be323395917c82e6eb141896c50e4cf2fd997c9c68af33d92e4112f8c65080140d1f0c07eb85450afc570606b5df1c3c2b2256403b0243e8264233adecc72d3957c9b24d96bc660db001b234941f788485f03ee else 0xc72e3e713f8fcc3969631a38b2c61e2c31459c2cb9e8ef2c98ccd18e71b3f59c8c8367373358abd1962ab3e98a4c4de17b2619d2c2ae93334f84aceae32b1a1a25cfce2333598e0c71681f1138acc75635b0ed9cbc3ee3db1fb8fac8961a31e1935c3164f73c59b4) else (if page < 31 then 0xd60ee2b4fdb92dc2eadb723b0dd75eb8b77dab0dc6ebbb675af0d36ea2f54fb44d50ef075e3b90dc9ec2b617af7dc76c7376db8bd5f6b0f643afdd306af7671abcdd76a5f51db25d65e44746b909c8c642f37f9edcfbe3cb37389dc8664373f191bcf4e38f3bf9ec else 0x37d3ab9d4c6aef703b98dc16a83539a9bda76e036bbab2dcfeca36b9ab5d8d6bcf6bdaecd3a6e8352dae6d31eb9f63db5ad616bd7647b48d77e97f7a3b87d366adf77fbd8dceecef5b9baad356c0f521a73dca6b17751b39d97eda3555b33)))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0xca04064831122224660cb0ec304ed08b1a8144090335400fffb9b513a36400a9208810c958276521b04c89a2400595d96b0a613015b2a5da11c4516537270c8b8a30a82e89129010e254528bc18c08c259af090014a206b else 0x2bc4dcf91c053e16c710de0340c09dc939bc034000ea0cc19c510862ce5bc389f01b62c48a0be006050e087a2247744983b12808017013268db05682136e340ef8c23ae570698c3468260b6bb7398182b18a436d6a40700f) else (if page < 3 then 0x24e3f81906273a5445420408c2d45048713e2ccd58251c60b2651818d4108aa06905e140d00400ae0dc7bff81181fcda18f094178640e4045fe4a082d06c3807096e054af40d8a920017ca60da09e358b8845164df847896 else (if page < 4 then 0xc0103d8c52aa074f980b04818c2c0091424a0560281da6703e83a39603003bd20b83287ea7d0d00f813081f020a41c81519e1342a8610ba060050740da5401e3eb8247c4554160325f83507333c1642b0bb30713857942 else 0xf90406a7580898d004149568b807ab28cc2b8258124378ae02e4e42d0643fe53c0e0380dc4b44f0f81de6b95913c1686a9d804118e3c46c0d72946144d84e0684f86f9a9010078a68ab)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1738a56d12e3b1bb1c5124e6707182f478765396528ae0ca3dbcf01238560f70325ca85a9ac09f51d469dd96d691879b8622c0c6623e20104e4ea7c355e90374bfc04fe31cbc5271 else 0x4f4d9db367e9826d369b0de6cd4644d8d33692c6da6220032550e3371bc7f207b2f1b04645269aee73d4858cf551b15b20f0dcb864a643c21b41a02a6e4c030b2dd0827132aa20a4) else (if page < 3 then 0x9b1926c086203a6d2c9b4d96d135920ccd3660c90aaf18033518b99b4d81244081b5e6b559c64573684880424a9b200145b2ecd8773640cda6c9f1a0547536059b26d369b4d9c136 else 0x9b2f9cb369b4da6d1850cda6d369b4da1d368bcd9df369b1c26d369b4da6c98579e52292829e26d3633a20550d8621a6c3326cda6c526dcda6c391c3987a998781df936261406d36)) else (if page < 6 then (if page < 5 then 0x9b41a6d143acda45363f4da6c579b4da6d369b4da352712cda6cf25fcda6d369b0366c1f9b4da6d369b4da6d3608cda6c659b17e6d369b4da6d369b4da6d369b4da6d349b4da6c8b else 0x9b32a6d369b4da6d369b4da6d369b4d90b363524093360e4da6d3635cd829369b4da6d369b1fe6c4e9b4da6d369b4d9f6a99b4d974d28f4da02899b42e6d369b4da6c019b3012b36) else (if page < 7 then 0x9b4da6d369b4d827362990c589d9b4da6d360245a6d3658c4a09369b4da6d369b4da6ca59b31e6cee9b4da6d299b4da6d369b4da6d364e4da61369b4da6d369b4da153661cd95936 else 0x8fcda6d369b4da6d369b4da6d367c9f59c689b4da6d369b4da6d369b4da6d369b4da6d3628cd8bd369b0d66d3627cca6d369b4da6d369b4da6c4775cda6d369b4da6d36094d8c27c))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x9b4da6d369b4da6d369b4da6c4b9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6cb89b4da6d36 else 0x9b4d9c9369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36) else (if page < 11 then 0x9b4d91d360ecda6d289b4da6d369b4566d369b4da5b369b4da6d369b4da6d369b4da6c2f3dcda6d369b4da6d369b4da6d369b0a26c0c9b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4d82f369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4aa6d369b4da6d369b4da6d36)) else (if page < 14 then (if page < 13 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b06047369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b20a6d369b4da6d369b4da6d369b4da6d369b4da6c569b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36) else (if page < 15 then 0x9b4da6d369b4da6d36244da6d369b4da6d119b4da6d369b4da6d369b4da6d369b4da6d369b4d977369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36684da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b3a26d369b4da6d369b4da6d369b4da6d369b4da6d36)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b3326d369b33e6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b2ae6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b30a6d369b4da6d369b4da6d369b4da6d36) else (if page < 19 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d363a4da6d369b4da6d369b4da6d365a4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b1ce6d369b4da6d369b4da6d369b4da6d369b4da6d369b2b66d369b4da6d369b4da6d36)) else (if page < 22 then (if page < 21 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d3622cda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36) else (if page < 23 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4d885369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36) else (if page < 27 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36)) else (if page < 30 then (if page < 29 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36 else 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36) else (if page < 31 then 0x9b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4d9bf36 else 0x9b4d92ca016cda6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36)))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1f80bc05600f948446e4152039014f903480e40532803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a00600290130090011520690148026a40d2039014d480e4052009d20390148026a4052025004f20290128026a4072029013e901c80a404fc80a404e009e4052027012d4829c052027e406e029013d380a404e007ce029013801e9c06e029013d380bc052027bc052027003ee02f014809e040c2041010e1020808402384042019008c101080640238404201d008c101080740238404201f008c1010807c0237209901c8067081640420199902c80e40333205901080666407202100ccc81640320159901c806402b3202100c80565c06e017003d701b805c00fb806402e0079502a805400b2a05500e805654032015002c400a0030010004401c00c00448814404201191028804401f22021008803e4402200f006ef02780bc01f2208f008803e3c09e02f007cf017807c01f1e02f007801e780bc01e0079e02f008803e7807c02200fbc03e011007cf008803c00f7804401e007,0xc890c5c0c460c170be90b850b210abd0a590a2a09fb09cc099e096f0942091308e508b8088b085c082f080007d207a307740747071a06eb06bd068f06610633060505d705a9057a054c051d04ee04bf049004610432040303d503a80379034a031b02b702880259022a01fb01cd019e016f0141011200e400b60088005b002d0000) else (0xc702b813c08f5c09e047003e3812408e007ce049023801f1c0ae049023d7024811c00f8e04f024811e7812408e007ae04f024811ec8154092045c502a811400b8a04d0228016a813408a005c5024811400b54092045002e281340920459a0490228016a8134092045a084de8212fa084a682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101e00e0060020c104081040730407e039010c101f80f40737e07f01f80dff810407e01ffe04101f80bff810407e0378203f01b80bff810407e03b8203f01d80bee40f2039014f901c80a40337204101c80a6080e4052019b901c80dc053e4072037014f20370148066080e406e0299b02d807c03801b80c804c0169b02d80ec03e01c00dc04c016b701f80dc04fdc07e037013db82cc06e0339784a65e1119701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf03780bc01f5e03f017803f780fc05e00fde02f013803ff017809c01fbc05e02b007d780fc05e02b,0xd880d590d2b0cfc0cce0c9f0c710c420c140be60bb80b890b5a0b2c0afd0acf0aa00a720a440a2e0a180a0209ec0988092408c0085c07f807c9079b076d073e071006e206b406860658062a05fb05cd059e05700541051304e604b8045403f003c103930364034e033802d40270020c01a80144011500e600b8008a005d002f0000)) else (if page < 3 then (0x3881840a2049e205102680470814409a011e2061028813688134092011e205102681270814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781368813c09a049a785369e149a785069e129a78447881bc0a204fa703380dc05e028013c09400ea703380dc05e028013c08c00ecf02f813c01fbc0be04f007e7813c08e00fde04f023803ef813c08e00fde05f027811f7813c09600fbe04f025803f7817c09e04b9e04b023803ef813c096047de051027803e9a149a685069a12fa684a69a111a601b00b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cb604f026812e92141a484d692129a484469006802c01400920460220022900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a00490220023240b2049022e902c812408b92069024811f240b2049023e48144092047c9024811c08b64092047022e3813c08e007,0xc8a0c5c0c2e0c000bd20ba40b760b480b1a0aec0abe0a900a620a340a0609d809aa097c09660950093a0924090e08e0087c081807e907bb078c075e0730070206d406a60678064a061c05ee05d805c205ac05960580051c04b8045403f003c203ac03960380036a030602a2023e01da01760147011900ea00bb008c005d002f0000) else (0x710348194053a40ce049014f9034819c053610a6d84293610a0d8425361088d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107082040c2021c205f02e81677c0fe05f027ff02f815c09fbe05f02d813ff81840be01fdf030817c09ffc0c205f027ef81840be057fe06102f815f0817c0ae04fdf030817c0b7840be05b027e102f816c0afba07d02e8137740fa05d02afd030817403b840ba04d00efd030817409b840ba05500efd03081740ab840ba055026e102e816c09be40b204900cec81e40c2059f206102c8067640c2059024e102c8124033e40c2059024d902a8124033e40b2055024e102c8154033e40c205902ae102c8154093e40b2057024e102c815c033e40c205902be102c815c093e40b205702ad902b8154093840b205702ae102f81640afdc0b2057023f903a81640ab840ba05902af502c815408ba20710308147881840a2011e2051024804708144092011,0xc570c290bfb0bcd0bb70ba10b8b0b750b5f0afb0a970a3309cf096b090708d808aa087b084d081e07f007c1079307640736070806d906ab067d064e061f05f105c3059505670539050b04dd04af04800452042303f503c70399036b033d030f02e102b302850257022901fb01cd019f01710143011500e700b9008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x5f42e37d0b0df429f7d0a6df42937d0a0df42537c07e02000fa07a03601700797c07e02000fa0740360170079fc0fa07b01dff03e81ec0b7fc0fa07b039de42e3790b0de429b790a4de428379094de01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7903a81a40b30207f03c81dff81dc0ae037f207702b80dff81e40ee037fe07903b815ee2161b8855ee214fb88536e2149b88506e212fb884a6e2111b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a00308103881b40d3c40de069028c081c40de069e206f03681a7f81bc09e02fef03881bc05fde071037813f881bc09e02ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bff81c40de06be90348124053e40d2049014f481c40d2029e206902480a7c81c40d2029d206502480a7c81a40ca029,0xbff0be90bd30bbd0ba70b910b7b0b650b010a9d0a6f0a410a1309fd09e709d109bb09a5098f092b08c7086307ff079b0737070906da06ac067e06500622060c05f605e005ca05b4059e05880572055c04f80494043003cc039d036f0340031202e402b502860258022a01fc01ce01a001720144011500e700b8008a005c002e0000) else (0x5b826412e087b704f826412f3e09904b821f5413209500acc825410a015d504c825410b3a09904a8217401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208c044004344162091008e88284122011d10588284123a209104680468412208d008e8828412208dd1048823c0236209104780468412208f008e8828412208f910478234023a20cf048823f3c12208f007d7824411e00fcf057824411f9e09f048823ebc13e091047c8823c10e00fcf048823c10f5e091047821e7c12208f043c04102061020c04102071020c081c40c20418082040f20418082040f20618103c8184083020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079020c081f40f20618103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe171bf853efe141bf84a6fc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81dc0de03ffe07b03780fefa179,0xc4b0c1c0bed0bbe0b8f0b600b310b020aac0a560a0009aa097b094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf059f056f0540051004e004b104820453042403f503c6039703680339030a02db02ac027d024e021f01f001c10192017c01660150013a00d60072004400160000)) else (if page < 7 then (0x30417e0bb057fc82e4132039f905c82a4133820b904c80e7e41820b904ce082e4152099b905b8264073f20b905b8266e416e0a904ce082e416e099c105f82e416fec0be05c02dc1640a604b7b02f81700b7059025806dec0b805b82c814c09601b7b82dc14e097f305d82dc1677c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805dde0bf057823fbc15e0a7047f782bc15608fe805c02c01520a60520223a41720a9014f482c4152029e90548294053d20a905380a6e41520a7014d4829c14a029bf05b82bc14f5e0a7043809f9c15e0a7043db82bc14e027b7057829c10f520a7043809edc1520a7043d782a414e087a104c8244043c20a104c824704142099048d08274132091a104f8264123f20d905c8267601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c028013209404400636417209900cec8284132019b90508264033b20b905082668413209500cec8284132095a104c825c033b20a104c825ee413209704ad0826412e095b704c825c02fae0b704c825e6412e08700beb826412e087,0xde20db30d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0b870b310adb0aac0a7d0a2709d1097b092508f608c708980842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c50496044003ea0394033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xe10688334123a20cd0648247c41a20cf048f0834419e091d10678324123a20cf0668247b81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04edf067823c09fde0df067813fbc1be0cf047f7833c18e08fdf067831c11fbe0cf065823f3c1960c7047f603701a00cd0650230099d80dc068033418808c0266e83341960c5cf066832c097b60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e90688324093d20c90628127a41a20c9062ec83441920c5e9068832418fb20d1064831f3c18e087023eb833c18e047d7067831c10f920c7043811f5c1920c7023eb832418e087cf064831c08f9e0c9063821f5419a0c5022f2835419a0c5c9062821408baa0c90628117541920c5042e6832418a045cd064831410baa0cd06483170417c0bc05c02c014004080030417c0bc05802800810006082f01700b00500102020c105c8106020c105f8106020c105f82e7fc17e0af01fdf82dc15e03fff05f82dc15f7e0b7057827ffc1820bf01fff830417e0afc105f82bc13f820bf05b80ff0417e0b704fe082fc16e0af,0xdc00d910d620d330d040cd50ca60c500bfa0ba40b750b460b170ae80ab90a8a0a5b0a0509af09800951092208cc0876082007ca07740745071606e706b80689065a062b05fc05cd059e056f0540051104e204b304840455042603f703c80399036a031402bd02660236020601d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3c41d20a9034f883a4192069f10748324153f20f107482a7e41e20e9064fc83a41ca0c9f10748394193f20f10748397e41d20e7064f883a41ce0c9f907883a41cf0007083781b80d80680283841bc0dc06c03401400608003841bc0d806802800c10007083701b00d005001837c1ae0cf02fef835c19e09fff06f835c19ffe0df06d833ffc1c20df02fff83841be09fff070837c19fc20df06b827ffc1c20df06bff83841be0dbfc06e83681a80cc04e0173f41ba0cd04efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02efe83841ba0cde106e83540bbc20dd06a8277f41c20dd06af083741aa0cddd06d835419bf20d90648267841b209902cfc83841b2099e106c8324133f20d906a8267641aa0c904cf083641aa099f906c835c133b20d70648267841b20d704cec835c1aa099f606f03601ae0d2063015bd81bc0d806b831812c056f706f835c18fbe0d7069831fd01b80d806a8348188054d506282540abba0d50628257d41ba0d5062ed835c1aa0d3f0070034419c0cc0640143c41a2091028f08344122051f10708344123e20d10648247841a20c9048f8834419a091,0xd220cf30cc40c950c660c370c080bd90baa0b7b0b4c0b1d0ac60a700a1909c2099309640935090608d708a80879084a081b07ec079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c033602e002b10282022c01fd01ce019f0170011a00eb00bc008d005e002f0000) else (0x2020fd07c83c6020ff0708306020ff0788306020ff0788386020ff07c8306020ff07c8386020ff07c83c6020ff07e8306020ff07e8386020ff07e83e6000ff07d03b81bc0be03f7f83bc1be0bfff07b83bc17ffa0fa07a03b01b80bc03e7f83f41f60ebff07e83ec1e70007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a4172079f907483640f3f20f50748366020f907b8366020f907b83a7fc1ee0d703bff83dc1ae0b7f907b82dc0eff20f706b82dffc1f20f703bff83e41ee0b7ff07c83dc1affe0f907b839fe41ee0f305bfe03e01ea0e406a02d00e9f20f50728357f41f20f506afe83e41ea0e5fd07c83d41e70007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b01d00d005801c2020f10748346020f107683a7c41de0e9068c041e20ef074c041e20ef076ff03bc1d40e606702b80ddde0cf05781bffc1de0cf037ff83bc19e0afef07382bc0dfe20ef06782bffc1e20ef057ff83c41de0cfff07883bc1cfe20ef07582bffc1e20ef075c041f20f1074fc03c01d20e607202a00d1f00e907303901900a80347c83a41920a9,0xe220df20dc20d920d620d320d020cd20ca20c720c420beb0bbc0b8d0b370b080ad90a820a2b09d5097e092708f808c9089a086a083a080b07dc07ad077e074f072006f106c20693063d060e05df05b00581052a04d4047d042603f603c603970367033702e102b202830254022501f601c701980169013a010b00db0085002f0000)) else (if page < 11 then (0x2cc15209901980a4033f60f704881ec0ee011f907082440f2061008fc837412207902e80478419a0910308134023010648244102049008f7832412206f0248047841920910308124023be0c9048817c092011dd06482440ba049008e7832412204f0248047341920910268124023c20c7048818408e011e106282440c2045008fc83041220790208047241820910248104023920b90488124072011c9057824409202f008e082bc1220410178047e415209103c80a4023de0a904881bc052011df05482440be029008e682a412204d01480472415209102480a40238e0a9048811c052011c5054824408a029008e082a41220410148046fc15209101f80a40235e0a904880bc052011c10538244082027008c041320910408064023f209904881e4032011e104c82440c2019008ef826412205f00c80477413209102e8064023920990488124032011c704c824408e019008e2826412204500c80470413209102080640235e09904880bc032011a904c8244052019008d3826412202700c80478412e091030805c02392097048812402e011a904b8244052017008f0825412206100a80472412a0910248054023c2099047818403200fa904c823c052019007c041fc0fc07c03c01800808083841820818083c41c20818083c41c20c18083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41c20c18083f41e20818083f41e20c18083f41e20e18083f41f20c18083f41f20e1,0x10f210a9106010170fce0f850f3b0ef20ea90e600e170dce0d850d3c0cf30caa0c610c180bcf0b860b3d0af40aab0a620a1909d00987093e08f508ac0863081907d00787073e06f506ac0663061a05d10588053f04f604ad0464041b03d20389034002f702a002700240021001e001b001800150012000f000c00090006000300000) else (0x1e8097680c71006ed015fa02bac04b5602ba5012e5014809690128016f807c01ff807c01f7403a015db02ddd80ee3401b3401a0059a011006f402200d8803400b1c04e0078e017003c7007801e7007801e3802400f7004801fc0120078a009002d4012005d00480161c00f0a005e005fe05a01f8069f80b403e00d3e016807801a7802d00e0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30c168034b402180d30016804001a5b02d006c034b405700d005d680a301a5a00d00476809301a5a022c06968034005f0832417206102480e7bc1920a90378124053be0c9054817c092029f907082640f206100cf083241320610248067e415209903c80a4033de0a904c81bc052019c9054826409202900ce282a413204501480670415209902080a40337e0a904c80fc052019,0x9ed09da09c609b3099f098c09790964094f092e090e08ed08cd08ac08970882086d084c082b080c07ed07cc07ab078a076a0749072a070c06eb06cc06ae0699068406740645061605e705b80589055a052b04fc04cd049e047c045a042b03fc03cd03ab038903670345032302da0291024801ff01b6016d012400db009200490000))) else (if page < 14 then (if page < 13 then (0xec05e02c01540a4046768237b417b7a08ded052d28236f414bda0b1b1046de82c6c414bda0abab046de82aeac14b620abeb05782aeec15e0aba905282177c17e09fdf04f823f7c13e097bf04f825e7c12e08fdd04e82576817409e04e0248115b609f9f04ee6824411b3a091046c8823410b8e0a7043e3825c10f8e08f043cb823c10f8a095042d2825410b840a2049022810c08487042f703980cfd81d40e7f40da04de206d026fd03881b7d81ac057dc0ce047ba05b025fd02080f6080f403b0407a03bec06602bf603f01df101880a710148046080c4053880bc053da06dbd01ed880c768037680f7d006ed012ca00d,0x788073f072a0715070006eb06d606c106ac06970682066d06580643062e0619060405e205c0059e057c055a0538051604f404d204890474045f043d041b03f903d703b503930371034f032d02e402cf02ae028d026c024b022a020901e801c701a60185016401440123010200e200c100a1008c00770062004e003a002700130000) else (0x5801c008003e81840bc0550280126000ff070836019e0cd0500182e20e003081700ae055028013c0414e06701b80c2057028013c08c00eec06e033c19a0c40460132c00e003081700ae055028013c0416007002000fa06102b81540a0020d8068032418c08803881a40531002800c0040011007002000b6007002000fe06102b8140092020ed050024411c0880084001e20ee07403400e14c064831410a06c02e01540a004d0067e83e41ea0ea07303081450007f83e81ec0cf05f01fa980e506483140d805c0280134019e40f107783901840af0517702f815e0a604700bb4014009104702200212e05701b806002f013009401d0007f83841b00cf05002440c1ac0b40308164092034c205102641240910450227601ae0b8050026412208700c5801c008003081540a004d0100067041780b805802bc14007f01f80dffc1fa0fb04f027012408ab803c0100071037014009a030b0038010006102f01540a0020fd070837417409e049022a000e106d83601a00a0030520190079034015c0a004f02480226607203501980c80420114001e20e80708334160070ee06d02f81600af05302781380920174a015006801c00a404c008f507982cfd41e60d3f707a83cff41da0cdf10768337f41e20edf107683afec1de0ebe7063829fdc1ce0a7f7073831fdc1de0e7e9073829fa41ce0c7ef074839fa41ca0c5ed07483977c1b60cbfd06082f70417a0bbfb05f82eefc1760b3fb05e82eef41760b3f1058824704162091b10548246c415e091,0x115f10ee108a10190fa80f520ee10e700e0d0da90d380cef0ca50c270bd10b7a0b090ab30a6a0a2109bd0959091008ba085707e60776072006bc0658060205ab053a04e3048c040f03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 15 then (0x2f413a04001a53819c06e02e816c0a004f0235f01f808003f81f40e805b02ae082f01700b005002040fa071c105f82d006c03401753019807d02d814009e04d0227e03300fa07903601540a004d02201040197807c02000fa0790340154092038a603300d805c02a8134092011f907883041780a004c81033c1840b005102801240910460228110010f9074033c19a0c906102881320920450122520c803401400920460220023b81da0af053023805d7007802000fa07103401400618e0c2051024811e08a0427883241400910460220021fe0f907883a01a00cf0385c01e008003881b00d00490180046800c0040010407803800c8047c41dc0ec0680324152070fc07c03c01c20dc06c03401800a00400183fc1c20dc06c0340140060f906c02dc140099044021c0310007883a01a00bd0387c83c41c20dc06c0280122060a0030010004101f00f00600198003e41e20cd06482c00e17c07c83d41aa08003e81b00b803cb0038010007d03081540a002000cca40d803c01800a804800ca681b007803001500900194c06601700a004d0250113e41e20c105e02e0140040fd07d03d01d80e105e01f3c41d00d806a83341920880246c035c1820b804f8264110018c9055828012208e0085f01f807d03c81b00b8055020d3019806c02e0134092044008ff833c17c0af05300b801f8c0b7053026411c088043ff03c01de0ea068831c0dda00cf057824411808800874036019e0cd064822010a048ff07d83cc13c09c049022a520c803401600a00490230022000fd07d03d01b807cfd07083781b00d005001838018008003081700b005002080f007003001050018008002080f8070020c6053025811c088043f883841400910460220021fa0f906082e01600a00207803ac1d20c805401a2000ff07c839c1b00c905c01e2900c8034015c0a00490220023841ba0d505d027812408afc072037014c041f20f107703b01a00b00387c83d81e80f106c02e00f17c07e02000fa07a03a0173f41f609e04e024811407bbe03f010007d03d01b00aa03c,0x177a174b16e71683162015d7157314e91478141413be133412aa124611fd1199114310ed109710260fc20f6c0ee20e8c0e290ddf0d7c0d180cc10c500bdf0b880b310ada0a840a2e09cb0968091f08bb0857080107ab075506ff069c064605e20598054204ab0454040b03b5035f031602b2024e01f801cb0167011100ba00640000) else (0xfd07883041700b005001033c1920c2058028814009204882281100108003fc1fa0f406a82e813c09c04902280f97e08003f81f20f4074036010007f03701780820378003c41d80e806482440e10007883a01a00b005002441100700087c83c81d40e906483081457e07f02000fe07602f013c06e02ff505a02a014a0a204200935c1700a004c8250110018de05f028013e099048821f5c1920c105b828013208800c7403601aa0c9063022010a048c40520250118088042ff83c81e20ef0720308145fc0ee06002d81600af053027811c03e0175f81fc0c105782a812e09104382000fe07602f013c05dae0c905c02dc1400990440063601820b7050026411008700c7f02b810007f03c81b80bc03701780a401d0007f83041780b70580280133f00f50738350168074f506a033018a0c2042015409be80ec07403941880a4ff05802bc1540a604700baf816e0b005782a811c0870177f83601ae0d206302580adae0c905c028013209104380635c1920a004c825011008700c7c038010007903a01840b805802b814009e03801bf6834014009104400436016e0a004c82501100188003f41d80d506282f012a07cbc03e010007f03c81a00c205701c7e83ec1cc0e4061028813c09c049022bf815c08003f81e40dc05e01b80c005e0290076b834019e0c9062026411004894830010004101f00f0070030ae05401b80d003e01c00dc06002f014809001dd00d5068032418c08802450025c0c005702000dc04101f00e006002f0077f83f41e20d505e027813809204501f30015c080037010407c03c01c00c005e02a0077f83f41e80f105e027813809204501f3f81de0e506702b80ddc20df05a015809c034a781b007803001500900197103600f006002a0120032e209c02e00f004001d00a003222086023009802c00e004001e92086023009802c00e004001e82086023009802c00e004001e52086023009802c00e004001ec2086023009802c00e004001ee2086023009802c00e004001e9a084022009002800c004001692084022009002800c004001652084022009002800c0040016c2084022009002800c0040016e2084022009002800c0040016aa022810800a0025540450218014006f007001fc0e206c03081700b005002780c3941b80d5068033411804c,0x1a2419ce194418b9181417bd173f16e91678162215cc1576151314b014671411138712d51272120f1185112110d81075102c0fd60f730f1d0eba0e570db30d6a0d140cb00c3f0bc20b2b0ac80a6409cd097708df086207cb074e070506bc0665060e05aa054604e2047e041a03b6035202ee028a022601c2015e011f00e000560000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x3b41aa0c904c822010be20e806b833c1920990440123fc1fa0c10578280081f00d50648300140099048822010a03800c7c03c419809c04881c009003800c0043541820b7050026411008700c7f83c41d00d006783040e1fa0f107403841920910387302b81500a704300bc053c00cc04001f40c205e02781340880200067f83c41d80d00678304160070b605a00d005e029013d3019807d030813c09a0440065e01f008003c81d00d005701c7f83c41d80e106802c015e0709402a00d004501c00c0052005fe05a02b808203f01a4b815c04101b80c005e02a014803b9816c0ae054029c144029a603300d805c027813408800ca083300d805c028013408800cda06082fc15e09c049022bf81de0c004001fc0ec05e02080e005e020ff07603ac19e0cd055027813809204574035c1a00c904c822010e048e806c03341920c205802881240910450220090010ce05a02b811e034007d801c008003081700b004f0106802f41400910440043fc1fa0f106782440e1f20f207883a81d20c20517f03d81800b805b82b814c09e04b00f806dae0d505c02dc13209404400635c19e0a604b0244110087e006002000c205e02e014008203c01c00c00417e07f02000fe06e02f015c07c037e006603000f206102a814009a04402080e0041fa0f907883a01a00b00386a8324148099046022010b4006002000da04101c00c00414e06701b80bc04f026811801de20ef06483141840be05c02dc15e0a6051025810a036a605001980c004001700a004d0220104070020ff07883b01d00d005801c2c00e004001840bc0580268083f818008003f81e40dc05e02080e006e020b003800c205702a813c09a020f606f035c192099043815be01c008003f81e40d006102b8134070020fe07c03981bc0d806b831816c09603b015b8018008003081780b805802080f807002094830010004101e00e0060020ff07e83c41a00cf05801c3fc1fa0f106802c015e0708003fc1e20ec06802c015e070d006782bc12208804280433c1920a604b0244110087c605b82bc12c091044021fb817c0b7057824410e02ec605b82a413208e044021ef00f804001e40d006102b80e006fd00d806783241220880438122c00e004001e40c2057028013c0416007002000f206102a814009a020,0x1a0a19c1195e1915188b180e17ab175516ff16a9161f15bc1573150f14ab144813e4139b132a12d41270120c11b6112c10af104c0fa80f5f0efb0eb20e690e130d890d260cd00c390bc80b310adb0a850a2109bd090c0874081e07ba073006cc067605ec056204d80474041e03c80364030e02b80262020c01b6014500e200710000) else (0x1820bc05b82c015e0a004c8103a01ae0d006683241840a204c8248114048fd06e833417409e049022bf41f20c10580280132040cf06682c0140091044021f401840af05102801240910450220021a00b005002441100850086b83241840b805b828814009904902280310006082f81700a00207e83e41e80ec06e03040f9b00a004c825811004101c80a74015e0a00488230110087f906482dc140099044021c031b00d0064831011007103480a7e41b00c104c825812208800c4400c2050027810406002f00880300115fc168034aa814806402280d0058028013c09a0490050023a01c20c90620264122088024554045012405200a004ea8310152099048822010b40094030015008003401040700300148080011880b104a022010b6c0a803b00f807003701800a404c02400b00238419a0b00500244110010aa812805402280d003801780a40140088003e41e20ec06482440e1c20c9058028012208e0460222820a801c00c00520260120022000fd07d03b01c00cc05d81f00c30007883b01ce0d005801c2aa0228052019005002740160091046022005e00f003f7037819e0cd063023809d7007801f40e20680308140061b00c505c028013208500c5c01e008003881b80d0050bb05b82c015e0a604700bb5419a0c9063026412208802470033018007903081540a004d0248104070020b003800fa06102f01600a0020e806102e01600a90530290144099049022b741b60d806b831812c0569c04c81c00900180087f03801820bc05c02c014008003f81d80c205c02c013c09a02fc004e01c00900180087003301920c505a02000fa06102f013c09a03401000332418a0b40268114069fe0f607703781b60cb05f01fa700e004801c0060021f20d806a830816e0a2050026412408a0440063a01aa0cd064826412208802474035419e0c905102641240910450220091f20f1074038414009104401c0021f20d705f02e016e0a604c80dbfc1f20f1074034015e070d7063029813208e044021f601a00c205c02c01440a004c824812208a00c0043e013807002400e00300109402a00d003d01c00a4011b00d006483101840a2049023c1140880420123d81ae0c904c821c0c205f02b013ff41e20e80708340160070f107703a01a00af05302380e002e,0x1a0519a2191818c2186c18161799174316b9166f161915b6156014fd149a143713b9139412fa1297124b11f5115d1121108a10340fb40f5d0efa0e960e250dce0d820d1f0cc90c650c0f0bb80b620aff0a680a04097a092408db081007c7071606cd066a0621058a0527049d042d03ca0374031e027a022401cd013600c600700000)) else (if page < 19 then (0x140097030015c080037018408203e01800bc04c011f906b82dc1320940440062900c803401840a00490220064011b00d505c026412c08800c0056220f006002000e2068030814008203e008d2019006803081540a00490088017a01c20d806783241100870247c032010007903a01a00b00500248110070008a804201a008803801800a402800c0040016e00f003c81c409a04902080c2800c003e81840820380180083f41f20e106a8340140060fd07c830417c0b805802838019808003f81f40c204f026811004000cfe070037c1b40ce04f018409f5e0a004c82441180870084001f20f406c035c16e09903c7683401600a004882381112805401a006e0300148090011b00d506783341920c60440123fc1f20d806b833c18c09602b75833c19a0c904602140996007002000f206102b813c040011a403200d00580268124022005a003000fe06102080dc052020b0038010006102d81600a0020e106682c014009104702238018007d03081600aa05002080e0060020e006002000c205c02b814008203c01c00c0041fa0f906082801320910206a82e014009904b02200313807903801840b20380087e83e81e80d506682f00f9f20de06c035c18c0b704b015ba01700af05482901100878003f41f20f606a82e0132078c406102a414409904a024811808a042c001fe0f607a83b81cc0e406f030814409e04e024811407ea003000fa07902080e0060020d805c026412c08802a805400b4806401e40d00550280124022005cf064830816e0a6051026412408e045021ffc1f20e807083601700b703c7f83b81760b0057823805d7807c02000fe07903a01a00ae055bc03e010007d03c81d80ae05501c50018008003f810406e0290107703b417c0af04700bbd81bc0d806b835418a09604a815a980f006601f40c20500268110019f80cc03e81e40d805502801340920410066a83241620940440217d817c0b805b82a413208701b7702f81600af054824410e02efd07d03d01b80b103e500180080030810407c03c008ff83c41d80e105782440e17007802000fe071034018409f7e07f02000fe076038818409e03ef807802000f207603881b00d005802800e0061d00d806b83541a00c906102881320920450123f41e20c105f02800810007883b81d80c905801c3fc1e20c105b8280132040,0x1a8519e0198a191918b6182b17ba175716c0163615d2156e151814c2143813d5137f131b12c5126111fe119b114510d41070100c0fa80f520ec80e310ddb0d850d2f0cd90c760c200bbc0b3f0a800a1c09b9094808be085b08050794072306bf067606060595050b04c2045f03fc03b3034f02f902950224018d00f600ad00560000) else (0x94031816e0a8051026411c08804381a00700300148092500a8053828810e06801c00c0052024a403200d006102c0124088029008d4029c144087014809ffc1fa0f107402bc0e1fe0fd07883241600af03878038010007103401840b005502680c0041fe0f907a03a01b00b803c5001fa0f905e02e01600a004001040780380180083e01e00a804001e40e807103401600a003801800a40110007f83b81820b805802bc14008e0175c01e007903881b00c205001800a7f41c20c105c02c0140040d506482a413208c0440216800c003e818408203e0180082900c803401840aa04d0248023b01c20d5066824410a04cb803c00f20710308134053f20e805802a414c0a404c8223e018008003f81e40d005802080dc041dc0c905f02bc14009104700b8021a00af04882301100870085c01e008003881a00c204d0187b02f81700b7047821c06df20f607a03601920b803881a40536007002000c205702a814009e020cd06482c01400910440043c015007103601a00a004f01c00c005e0290130093b816e0af047023405ddc0b705802bc15408e0177702dc1600af055029c11c02ef907082dc14009904a02200314005f82dc15e08002080f0070030fd070834019a0c404601322006102481040600110070030011c20c906082e01320960440062200d0058028011808802800c00400110060023b01c20d5066831012204cf006002a00e2068030814008203801800a4040008f006002a0100071034014008203801800a4040008b8830015008003401040700300148080011a00cd060828012208e04455409402a011406802080c005202400c802ae00f004001c40d004f0178047a01c20d806683241100850246683241840a9051025012408a042d5409402a011406801c00dc0600290050022200d0058028011008502800940400110046c02e014009904a021c031920b0048823811808803881840a3a00a504882381180880086d02e814209c04c824812208a8003f41f20ec07303701960bc04381f2000fd07c83b01d40e607202f017608703e4a410804d0248090028008002fe83e41e20e806c0354170078f207883bc1c80cf043d801c007d03081540a00490208082220cc03601700a004d0220032c00e004001840ae05002780800330007883b01d00cf05801c3b41a00b00488238110010fd07c83b01b80d506081f3a01b00cd0648318110048,0x1b341a821a041993194a190118ab182117cb1726167515f71586153014da1476141213bc136513021285121511bf115b1105109510240fce0f2a0ee10e8b0e280dc50d540cfe0c8d0c2a0b920b3c0a9809f4096909130886082207bf074f06c2063705e10571051b04b8043a03af034b02e8029f022e01ca0159010200ac00560000))) else (if page < 22 then (if page < 21 then (0x7f03e81ec0cc064021008803c01c005554094825c11408602300dc04c00e0050023fc1a00af053028012208804380baaa04a015008a03400e006e0300148044015f80f806e82000fa07903601a00aa04902080e2500a803401240700300148016aa04a015008a034012407003701800a4015d80db068033c19a0c404601325c12805702a00d003e01800bc0520260070023fc1f20c105c02bc1320910207f83f41f20d505c02dc132078b083c018008003881a00a004101c00c00410007e83d01d80bf05e027813809204501f3fc1f20c105c02bc140040aa04701a809c03a01700ac04401e007802800dfe0f9074035c1920c104c81e3d81bc0db06c035c1aa09602b7e83c41820be0580264081fe0f106783341820b00386b835417009904a022010e018e006002000fa06102c014009a04101c00c0041f00e004001fc0f206803081600ae05001c0082000ff07e83d81dc0e6072030817c0a203f678334160091046022002000fff06082f01700b005001035c1920b7054826411c088043ff82c015e0a905002441100870170042000ff07d03d81bc0bb05b81fbe41e20e106e0264122060a603300fa05502681240234004001b408203e01c00c00414e06701fc0ee06e028013c08c03f0077c03c010007d03c81c40d005802a8140070030fd07083601aa0d006082800c1fe0f107403841a00b005781c2f80fc03e81e40aa04d020ca00d003d01c00c005202600452019006802c015409a0490088023f41e20e106c0334140060ff07883841bc0d806482800c1d00e106b833c19209904401238419e0c205802881400920488228110010a0030010004101b80bc040019b803c01000710370134060011ff07c83a01c20b704c81e2000ff07d03d81dc0e1057827012408a03f50018007d038810407c0380184a015006801f80c005e029012003c011fe0e106082dc132040ff07883841b00cf0500182e00f004001c40d004d01800476017009904a0220082021008c001fe0e106c033c1920a00305c418008002080f8070020ff07e838419e0cd0500182000e106e036019a0a00488183d817c0b805b82bc13208701b5c01e008003f81c40d806801800bf3c1920b70578264110087f006002b8100071037014008203e0178098041e00ae04001c40dc05001f00f405e026a0030010004101e00dc060020b883200d0058028012408c0089402a014a06801b80c0052008,0x1b6b1aef1a6219f2196518ce186a17dd177a16e2167f161c1591150614b0141913b6135312fd12a7124411ad1116108b10280fd20f6f0ef20e8e0e380de10d7d0cff0c680c050ba20b4b0ae70a760a2009bd095a08d0086c080807b2072706c3064505fc05a6054204df047b042403ce036a03070296024001a9012c00c800640000) else (0x1fe0fd07a033417806102e8156c20f006002000e2068028010406e0300106b833c14c099047022010f4c07403601920c604401b00c2055028013409000ca083300d805c0268124088011a603300d805b02a8134092011ff078838419a0af0384001c20dc06c03401320410108046900c802b81540a004f0248110011fe0ee06d02f81600af052027813809204700bbf81f40f6055024811c08a02200f00700152e05701fc0e203e01800bc04c00ef806002000fa07903401600aa04101c00c004190086034015409e049013005802200e004001fc015c08003881b80d806801f00c005e02a0137c030010007f03c81d00d004101e00dc0617807c02000f206802b81540700378003c41dc0ec07082440e1c00cc04001f40c20550268124040011ab03580fe07602c015c09e04600b5241e008003881a009202000880380114006002000da04101f00c0041f80cc064831410a07d03c81b00aa0500268104019e20cf0668280122088043c401e20e104c822010a050018008002200c0046d02dc1600af0550298138092047022805d4c06601f40b804d02481100234006002000c204101f00ac0230007883b81d80b003081440239008603401600ae049022009802c00e004001e5c0f107782b80fe04101800bc054026e906b03381900c70610127981ac0ce064031c184049a7037c19c06e02b814009e0460076002b810007f0388104070030017809804000ef006002b810007f03881a0082030017808001d800ae04001b80da04101f00c005e0200075c01e007d03881a00a00410185c01e007d03c81c40d005001844018c0b7057826411008702800c004001100670033018007903081540a004d02080e0040005cc06401840a2011fc07802000fa07403881a00b805001e00c3fc1fa0f6077037816e05f02080fffc1be06102fd841800ae040010407c030017809804000ef807802000fa07903b01c40d005802a8140061f00c004001f40f206802a810406002000cd801c00df04001840b00570280083e01e00c004001e40e807103401600a004101c00c00416102800c00400110070030011f00c004001fc0f207402c015c08203c01c00c005f9e0b70548264110087023803fc01800ae04001fc0e205002080bc04c020b881400600200088038018008fe06702000fe07603701780a004f023010405e011e106f835c17409c049022bc018008003e81e40e2068028010407003001078030010007f03881a00a004101c00bc041550114086013803c0154c06601f40e20550280134018005afc55504943c0b403a00f0070015c80d4066032016808403a011007803800a,0x1dd91d761ceb1c951bf01b8c1b281adf1a6e19fd196618dd186c17d5173e16a7161d15ac155514d8146713e9138512e1128b11f31169110510a1103d0fa60f280ed20e7c0e0b0d740cdd0c530bef0b8b0af30a5c0a200996092608f7086c07d5074b06da062905c5052104be043403d0032c02d6023f01b5016900f800d300890000)) else (if page < 23 then (0xc803401600aa0500248090028011002d8028013a0910470220021fc0bf05d02d815c09ef0070033016808003881a00c205802a80d0060020d706482e0140099044021c031f80ec070035019e0cd062027012208c0308154099fa0ec06803341880bc05802bc14809e0428133fc1fa0c105c02c015e0a0a703380fe071030814009e0460077f83e41e80d806b8304170078ff07c83041780b705802801334806402d00d005802a8140068011002da0218108034f807002000fe07d03c81a00c205702a8143441920b404880d005e011007e8832416809102700d3f01f00f007003041780b805802801000408003c41c20d50668280132060f106603081440a004902281100610288124021c00cc03e81840aa04d02481040400118003841aa0d00668280132060d706a82e014009904a022010fe20e806783341600af0387f83c41820bc0578264081f00e003f81f40f2068030815c0aa020f106683041400910470223c41820bc05c0280102079030f0828012208e0440144021c00b0050024411c0880388144021fe0cf05f02c015e0aa04700bb341600a00488238110010aa80f0064022810007103401600a004d024811002200af006402000e206802c0134092011002d3019805c027813408803daa8091047822809e00f0055d82dc1600af047021c05dc00cc04001b00c20550280134092020002f8038010007f03881a00c2058028013c041fa0e1066831012204caa80f9078036019e0cc064824411408804382000e206102e01340900300055801c0080030816c0b0055028013ff41d80d0067833417409e04e024811808a02678038010007903881b80c205502680c0041e20cf06102881400920488228110010e006601f40f20610268124040005f1070828012208e0440043e81ec0f407983481654907002000c205e02e01600a1e20cd058024411c08800870030010007d03081540a004902080f8060020bf03f810007f03701840ae04101be6832416009104702200217007803381980ae04001c40d005001853019806c02e816c0a004d0220033c41b00d406803301920c6061022010804802270033010006c030816c0a004f0268080019fe0fd07a03c41cc0e406102f014407cf807803981b00d0064831815008803c81c4091f00e003e81e40d006102a814009203701055406a82a4132091045022009a049022802b8018007d03c81840aa05002080e0060020b803c010007d03881a00c2030008de01f008003c81d00d005801bf0033010006c03081700b0050026811004000c,0x1ce81c6b1c151bcc1b281ac51a21198a193418c3186017fd177f175016c61663161a1590152c1495141813b4135112fb12a5122811d2116f111910a910460ff00f3c0ebf0e680e0f0db90d2f0ca50c5c0b670af60a5f09d5095808e80892084907e5078f06f80687063105b3054204ab042103a4030d028301f6016c00fb00970000) else (0xcc043804401b00070835416809e04e024811407e03e01e00696809201a00a4022009b605a024810c034014809ed816804101c80a6800c004001f408203800c8047b81d00b805802bc1520a6047022010e02ea0030016c0b405702000fa03401800a6f81680b0055029811c03401770830416809903c81dc0ae04001a7083601840b805a02c01440a004c824811404801a00600217807c035816c0b404001a0092034014fc83601aa0c906302a4110048022dc410804d0248090028008002dc01e008003881a009a0490185a021c052025f806b03381900b605a02000f205002480d0052008f107082d014008804300d0021980c805a01f40d005802a80d0022008a403200d00580278124022008003fc03d41d60e406a02d00e9b00d505c028013208802c8056f81700b705302580f207701b70033010007d03081600a004d0220080023f00c205c0288140099049022811006102c8127e41e20c105e028013207900cf0033016807d03c81840920340100017f41e20e607203541840c1051027813809204501f38019008003401840b0057028013c09202000470032010006803081780b00500248118040008d506082d0140099044021c06c03400c52019006802c0140092046002eb8354170099044021c030015f106482c01400910470230111a80b403e81e40eba80b405102781380950438213901a80cc062828813c09c043821009b600af055029811c07f03881bfa01b00cf0648310110048fd07083041700b005002640c2019e006401f40c2057028013c09204401000232010806802b81400920440120050018008002f8032010007d03881a00b00500248110060008ff07e83841b00d505d02801380920450182d302700390007f83841b00d506082fc14009c04902280c171043013c09202600b004400ffa0d50500274132091b405802801220880438138098034ff07703781ae0d5067833410e07702b013bfc1fa0f407603981c80c206082880f9dc0b405802a814c08e01a00bb601aa0c104c825811001800ad202200c803401600a0049018008002200c003f803801980c8058028012208804281400217c08003f01c20d806482d01400790360154082034ec06e03401880b404601300698c0bf053027c132088043dc41080440120050022008002ec03501700b40538280138099044021f601a80b805a028013809904b02201094806b03381980c805a01a00aa05001a6a02d01380950490228108055a6037419806c02a814009a005,0x1c601c311b991b501afa1abe1a5a19d0195218ef187f17c1174316d3166f160b15dc153814d5145813e71391132e12cb124111aa114710ca10260f8f0ef80e7b0e170db40d510d150cb20c350bd20b7c0b0c0a8209eb095408ca08a5080d07a9076006f0066605e905860523048b0401035c02f902a3023f01c2014500c700640000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x3c01c007d03881840aa0490148082980cc03601840b604f0268032e00f003c81c40d80500248106c00e004001840aa04d0248082c00e003e81c40c205e02680836016e0a9050026410e018f107603a019e0af04881c3c41c20a00488238118088ff07c83dc13c097043005a500a803400a404c011002c3811c02e00f004001e006fd07883a01a00c10386b832414c099047021ff01800bd05d02d0139cc0ae054029c10c026e605b02b81500a70137302d81500a7043009b901a80cc06282100893205901c8074034019e702b813c08f043003be01800b905b02d0151aa0c9055826410bb00b4054828013208804381e4072029e106483041680920440214068010b801fc0fa071028013c092029a604d01b00d406602e01680a004c82200fa0550248104052011fd0708274132085f006002000e2068026812408203c01c00c004148067032016808503401540a004901a00a40155502900c804281a00aa050027812405200afc05a01e40ea055ff07e83841b00cf05002440c1920c705a015809c034fe06f83681ac0ce04f73035819c0c706102d010c034d806a02e016809e04e026412c08a0440210031410420110052014008802000bb00b805482801320940488220052011a401a00ae055028013c09a0490047402e016e0af0548290111710420110052014006002000b40060020008203c01b80bc0539e0cd0578280122088b404c825c10e05601a5c01e008003f81c40d0050027fc83c41520a605202641117807c035016808003e81e40d005801c5f01f808003f81f40e406603201680aa04201e00e804401e00e002af80fc05a01e40aa04d02080d338168057024811c0690007e83d01d80d405a025410807c00a78838413209104402140217807c01fc0f20760340184092038aa812906402280d0058028013c09a0490050023541680a904c822010c04c01a7f02d816807903b80d3c41c20c004c82140fa0790268124082038018008002200888821808c037014806401c008003da021c068004a403200f2068028012408802900cff83e41d00e106c02e013c09704902180f0016fd07083601ae0d505a02800fc06001a7c83a01520a004c825c1220870086c02a414e0a004c821c052018,0x195e18ee188a182617c2175e170816b2165c160615af1558150f14c6147d143413eb13a21359130f12c6127d124111c4115410f010240fe80f510eb90e2c0df00d8d0d440cfb0c980c010b9d0b200aaf0a5909f50991094808ff089b084507c706ee068a064105c3056d04fc046203ff03b602f80287025801e7015000d300630000) else (0x12907c02000fa0790340154092038aa80270078028009d00d8067832411004d0228016aa04a015008a03400e006e029008802a000f107603a019a0910386501fc0fa07b033019009c04b021008bc019007103701b00d0050024811808803000478833415e0a0048822010fc20cf057828012208c0447e83541a00cd0620230099c00cc05702000dc06102e01600a004d02200f806002f01300800197105b826412e086023009801c008003c001f20f107403601a00c205c02c01440780387f83e41ce0c9057821f841920af0500244118088043f403841920c2051028013209204882281100840240043a01b00d006483081700a2050026412408a0240062aa04a01c209904501a007003701800a402200aa003000fa07902080640235502500a804501c409203801b80c005200ae006602000d806102e01600a004d024808000ba00b0048823011006101080665c12805701b80d003701800bc05200e00458028012208c04401c40c20518003f41e20e906e03401840bc05802880f8070e80708324140099048822010e0480087483240d2029f007403801b00d506482a41320850280122d01520a004c82180e20500148053f41820b4058028013207903b815c0697007e03c016807103401840a00340186482a41440a004882200e2061028e482c01440a004882200e20610288043801900a905002200e2061028df01f80b403c81b00b805502080d3f41f20f60740360170078f0067032016808504001c40d005502800d0052020008801e000ff07e83d81dc0be04e023c10a07ec005702000fe07102080f0070030017809801de00c105e82d010007903881a00c205502800d0061920c405a026412208803f81840be04801a6482d01600a004402140980340087c0300102071030f003201600a004401c40c20518003f41e80e607203341840a204f024811407ccf06682d01600a004400d0021fa0ec05d82c015e0a40464001fa0f907b03a81cc0d806102e0144078f006402000e2068030815409a0490180023c81740b405980cbc01d2069014d08244082021aa800a0030012e415007901cf782fc15608af107781bf5816c09704780dfbc16c0ae054029f6413206102ceb83541840b805102801320920450220031e00e004001fc0e206c030816009e0300106102bc1520a5050026412409104500434019e0c205802881400920488220021e00e003f81c40d806102e013c060020,0x1b991b281ae91a861a0619af1932189b184517ef179916c1164315ab156214ff144e13aa131012b9122c1195113210a710440fac0f2f0f000e760e060d890d0b0c9b0c1e0bbb0b4a0af40a3609b80921087d07f30783074706e4064c05e905930508047e0442041303e403b203830354033202f602ba028b0201017700fa007d0000)) else (if page < 27 then (0x264068028b404f016807403400f00738018008003f81840b005002781040700370107883b81d00cd05802440e169c16809e03f81840be03a01a7883801a00c906002d0152091044021c10007603801840b005702a813808203e01c00d005f5f81e20cf06682c011008700878833c16809103f01f00e0034c0050826412208003081780b005002080f8071e20d006302d011c06102f815c09c034d006002c014008c04401f40f205002080c00320110060022820d0058028011808802800c004001100600233816807103780d005f60070035816808003c81840a004f01a0082000ec07303901840bc05a028813c09c04902280f805401a4001fa0ec07303901840bc05a028813c09c04902280f805401a5a02c012208804381c40c205101a7e038016807903881840aa04101a0047f41c20c905a0214098034ff07e83841ba0bf0578248115e00e807003541920a904c82140a0048e806b83341920c205102641240910450123c01800b4054829c10e080030813c08203701a0083c018007d03881a00c205002080f8041fe0fd07c83b01cc0e406a83081780a203e7f03c016808003b01b00c204f01f00d0061fa0fa07c835419a0bc03e78030015c080038818409e04101f00bc04c020cf05a029813208e044021c0ac034bc03e016808003401840ae03801b80d2bf033c19a0a904702200217e0b705a02bc0fc034c705a021c0f206102c80d2d014c099047022010e056027812408e0349702d81680ae03700d006002f015003bf41e20e106a83401400990307e83c41c20d005a02801320790300164092034a403f41e20e106803201680a004c81e40d006002780d0023680a404c8230110085026812408a034e106802d01600990440214068010d605a013c09204701a7082e01680a004c822010e07902c8124069fe0fd07083701b00d00678283d416807903a80d2800c0040010407603801b80c3c019c0c905b02d01600aa053026411c08704001c409a04101a00b8023fc0ce05a01c40de034aa817106c03201700a2050026411408804381a009a0490120044014005fd07c83841b00cf05a02800c004c01a70833c15e099048822010be00c804001fc0e206802a814009e049004001fe41d00e706c03501700b405381e00694806402d0148099046022010a068028012408c03400457e07083081600ae0510278132092045022010c085017804000fec0e106c02dc168099024811c068007afc0f106482a4132070030814409a04801c0062f00f803e81e40d006102a80e2000ff07d03e41dc0e106b81fa500af053821c0700300148090011f20e8070832418c0910440122c014c07003300c205c02c014009e04d022008001f0007f83f41f20e606a83241840b0057829814408e03e00bb541920a904c8244110085f805402000fa079034015409203801800a4048008,0x204a20281fd21f3b1ee51e7f1d591cf31c901bf91b7c1abe1a2619dd1952189317c7175716da1684162115a4151a147613f9136f12e5128f11f81188110a10b1106810120f880f0a0ea70e100d510cd40c640c1b0b910b2e0af20a8e09a90960087807fb07a5070e069105df0511049403fa0396033202c1025e01b900fa00a40000) else (0x7883a01c20c905a02640900340086c02801320960440154030015002c401e20cd06483081440a004902280a00300100044018008dd05a01840ba034f006002d01500800340184070034008d540a703f819c0b403881840a004f01a009c0140049403e41b00d505a02a014009904882200f206801c00d00600119403541920b605a02a013209104301a00700340187803001680a804001a00c203801a0080023f20d706a83081820a2050026412408a0440063241680b0054028012207103681a00c203801a0083241840b40580288140092048822811004e01a0043081700b4051028013209204502200ac05401a0063fc1f20f006a83241800b405802a411c08704001f00c204f01b80d005c020f9074035419a0c904882200916007002000f2071030815409a020f007403801b00c906382d012208704001e40d8061028012006802f0107883bc19e0b403f00d3a01c00d006703301920b4057027811e08804001e40d806102400d00410007c83c41de0e606e02f016807c01a5a00d0022009e8068030416808103c81840697007802d00f206c0308140068030014fc83c41d00d005a02c00f807001a7883a01b00d5067832416808802400d3541920c505a0218069da0d506482d013208804300d3041700b705a02c01020790308100069f20f106483101320910440123c41da0b402600d3f81e00b405702000ec06102b814007c034018009ae00f003f81e40e206802800be000df06d03041700b005002481140409402d015007902480e006802fb403c8104072034fe05a01840be05701a7803001680a803c81840920340148046c00e003e81e40c204d0248082d014209103c80e4068029b402480d0013fe0f9074033c1920b403800d2000ff07e83d81d60de06781fbd81ae0d506302580fe06102fda02c011c088028813c092034f105a02c012208e0440130068010a4032016806802c014008c034002ca01ae0cf05a02a011c08804381a006803001480237c1ae0b4058027813809104381c40de04f01a6802a412208e046021c021a80b404e025410e034fd07883981c80d506082dc13809904381f2f80fc04001f40f406102680f3c41820be05a02c013207c02000d3fc1e20e106082d01320348003c41d80e104881bc09e02fff07883841820b404c8244080034008ec035019c0b4057028814009e04e026411e08800c003a000f907882d016005102780d0023920c705a021c09c034d806803181880b404401200690007f83c41b20b805a026411006001a4001fe0e106682f016809e04e01f0069fe0e105a02640f203901a7883841680a004f8220068010,0x1dcf1d5f1cef1c301bf41b771ad01a04195f18d5183e179a16f61652156014fd148c13a7135e127911fb11cc116910eb107b0ffe0fb50f520ed50e720e360d920d2e0cb00c4c0c100bc70b4a0ae60a900a6109fe099a093708d4086407f3074e06b706610618058e052a04ba04640400038302d20261021801b5013700b900630000))) else (if page < 30 then (if page < 29 then (0x2500b405401a007003401800900114806402d00d00580280118068008b803c01680a905001c40d006102080e0068029008d540b882a00d005001c00c00520200088028011f20ce06482d01600a805002440e2068030810407003401800a40216c0b4048823c06e034014809eaa03c015008a04001c40d806803080e006e0300148044015ae0c904c823810e037014809e98140066030016809e04001b00c204f02080e006e0340180096500e106c03041700b405402800e206801c00dc0680300148062e012807802000e206e03400e00600290130022020f9070832416c0b40500264069680ae048823c06800f8803e41c20c905b82d014009902800d00320110064001f20b705a02bc14004001a5c01f20f007403841a00c905a028013208003881b80a0034008fc83a01c20d006783241680a004c81fc09a04801b80d0023f20e806482d014009904001fc0c204101b80d324132080038818409204101480640112808803401600a8050022010a05001c00c00520260100044011e00c904c82000e206102481040520190047c83a01920b401a0062d014209903080d0043e00c005a02b8100071028013c07003701a00a7e41ae0c906102dc1440a004c8248114018e006e835019809f02e5a02c41220340177c83a01920b401a00800314008003f41f40ec06a830010006102080e006e0300105f01fe0f9074036016e0b404c82000f007103081540691005a0140068030010004401c00ca0030016c0b404f02000b403401800a40414006002d013c08002d00e006e0340180083081680a202d01080740340110078039aa0a804c825410806802200e0060029006002000bf20c105c02d014007e03881bc09e04001a5801c007f03e81840b80500278083c41920b404881f40c205d01a7f033c1920b404c821c08203f01a7f03a01b00cf064830016808803e81c00c204902200d0060010002f6033c1940c905a0214098034f906c03041320940488220031680ae01a00a404e007b882d01600a0048822010e04e02480d005201400450018007f038810406e0290107f83a01c20c905a02bc0e0034c005b02d015c0a804000d0060029013008001c008a004a01800b605a02a010004101a00c00520260100022bf03a01c20c905002641100870240043fc1f20e606e02d008203d01a6c02e01440a004c822010e01800adf01f80f907a82000fa06c02e00f2e00f007082d013208804282000fe07d02480d00610007403841b00d006482d81680a00300120068018e806f83601ae0d006482d014004801a0062000e106e83601a00b4050017409a034f906482d00f2034b803c01b40c105f82d013807903601a00690007083601a00c105c02c01400920450180081fa0ec07083741600af052027812408c0456f831c15c08f0075c02200f004001c409e02f01000440115502500a804501a007002f0148064015be0c7057023c10c00e,0x20fa208920181f731ed91e011d9e1cdd1c7a1bae1ae21a4a19d9199018eb188717bb16fd166615e9151d1493144a1401136a12e01297125b1205115310a110300fa50f1a0e9d0df90d6f0cfe0c9b0c2b0b530af00a8d0a44099f093b08d8083407820702069f062f05be0519047403ea036c033002a5020d0183014700c900490000) else (0x3a01b00c906102d01600a204902441140880260120068010a082d015006802800e00680300148080023e20d5064830016c0b4054026412208003c81a00c204101a00c005202000c0023801a00cc05a02c014009104402000f206c03081540a004d01a00c00400119402d015006801c00d0060029012001ffc1fa0f1074034019e0b0c906282d0068011006d201900b705a026412e068030814009203400455405a029013208c045022009a04902280d00154806402d00d00580280110068008a004a018008003401040700300148098040008be03f01d80d005a021410007a0360184078034b003c41c00b404c82000fa07903081780a00340107e83d01d80e106e03040f94007e82f410004101c00c004171070033010006c03081600a004f026811c0880200067e83c41c20dc06803081780b005101f00e100070833c16809904881a009004001a70837416807103680d2000f1070833c16809904881a00800348003c41de0d006782d01500a004c82440fe079034012408003801a0046000fe070833c1680ae04c82440e006802080d3c41d20b403480d005329080038419e0b404881c00d004101a00a401100078838419e0af05002441100709404001f00e106782d012207003401040680290046782d014c096048822010e05601a4a016c0b403400e006803001780a40480088003e41d40e106602d012207d03801a008203901a00a4022008ae04301b808c03e01800bc052016007002000ff20d805a028013208804380d8068018e106082d012204101a4a01680a8034012408203801a0017f41e20e106e82c015e0a404f024811808af106f83681ac0ce05f02c015e0a604f027012402ea804201a00aa04d01c00c00520190040016d0132095026812408a034fd07483841920b404201c00aa04d01c00d00600190065302000e106c03541a00cc05001f409e04d0220032000fc07083401980a004f823c0fa060026e602d00e206d01a5540b8832015006802c014009203801800a4014008b803841b00b405002000e206e03401800a00340184a01c20cf05a02a014009103c81a009203801a00c00217107083201680a805002440f207102c00e00680300087082d015209901a5540a404a01900b4054026412208a04401a00a004901c00d00600290050022500b605a02a00d004101a00c0011d00e106082d012208803800d0021680ae03780fc06800fd605a013c08e034003df01f80d405a01e409a04101a5540a482a0114068028012408202900c8044014008b882d01500680280104068019008d3029011007083441980c805a02440d806802801340680300100046e20b405401a00a003801a00c0040011e106082d013209103401040680118803841a20b404880d0060020008803000ff20e106a03341820b404c82440c003400c0058023c20d505b82801320880428062d015c0a803701a007c03801a00c005200e004001fc01c00b404001fc0e2068027812406802000cc0019a0c105a02800f206002c813c092034b803c010007d03881a009e030,0x229221d42149204a1f581eda1e841e3b1da31d091c981c001b681ac31a6d1a09195718cd184f1806178816a2160a15c1152914b8141313a31318124c11b5113810ef107e0ff40f500ec60e700dbf0d1a0c8f0c530bac0b070a5509a30967087208010791074806ff069b05f4058304aa042c03bc0331028d022a018600ef00640000)) else (if page < 31 then (0x9402d015006d03400e00680300045f82d008203f01a5802900e00640238100068030815c0a004901d00b804001e00e003c014008e806a83241880b4044021c0ac04801a7c82f81700b705a029813205601b00d2500c105f82d015006802480e00680300148022200ee06f02d010e071028013809204702280d2900f106402d015e0a004882200d0058028013c068011ff07702c015e0a004f824411002e0084b82000c105e02d01600ae05002640dc04001a00c001d0006082f01760b005782800812805b02d015006801a00c00520240047883041700b405802800f804001a7f03c419e0b4044010407e0340085241c00c005a027810005802800e006803001078833c168088043812408a0340086602d009204501a0016aa04a01680ae05402280d003801a00a4014008e006a83201700b705a028013208803f81f40d005001a00800300089484001f00f107603801920c105a024410006802c01400700340105c41fe0ee06e83681b00b405802a014009e04c81a00a004101c00d006002e0088023741b00d5068032418c0950440122bf03c41840b405102801320920450130068010a403fc1b00ce066032016809904081c40d00550280124082034e8070836019e0cd05a0220090034b8838419e0b404c81a00a003801a00c00237007083601680a004001fc0e2068030013c068030008f883841820be05a02640680109403c41c20c105f02d013204001a5201b00d406703201700b4050027013206802800d0031e20e1064830417009904902280c00408003e01c20bc05a02c014009904001fc0d006102c01000694806402d00d006102a814009e0340148022900d606402d00d00500248110068008f9078832416803400c57e07883341840a2050026412408a00855409483601aa0c8050026412c08a04402100d0061028013c09a0490120028010005a4032016806802c01540a004f02480d0052008a003f01800b403081040700340180082000f907702d015e0a804001f80d006102f813c0820340148023e41e20b405782a4132034f107003381900b4057824411008003401780aa05002080d0052010004554070032011408003401840bc055028013c09a0490050023e41aa0c205b82881400990490228110018f907883a01680340148026220f105a02a41320780380184082034008fe83e41e20d505482640f11007883001680a904c81f00f006102080e0068011f907882d013206102880d0023e20e105a026412206803080e0068011bc83841680990340184070034fd07083701b00d005a02800fc04e01a5e02d014009904882040e206101a7c83c41c20b404c82440e006802000d0030011bc03e016808003f81a00b003801b80d3841680b0054028012e091044021c0d004901c00d006002900a0023c41c20b404c82440c205001c80d0023e20e105a026412207903080e4068011f107082d013208103c8184069e20e106a83241680990488184068011f107083541920b40488130069e20e9070832416809904882000e006102c012006803000874035c1a00c905a026412206102e8120069a80b4030817409a034,0x236c22fb22bf21cc214f20d2203a1fa21ef01e731dc11d5d1cdf1c6f1bff1b671af71aae1a14193c1863175616e6164c15801510148513d3137012ff124d11d01111108610080fbf0f3f0e300d980d1a0c4e0bf80b130a5209c8097208e7089107ec0789070c06a8062b05bb052404a603ce035102d4027101f4019100d300490000) else (0x14008083fc1f00f107703981c80df06002d010007e02080e006e0340180083e01e20e006783001680b005782781380990470230110085030813009004101a00a4011f00f105a02bc13209103081440820340148040011f00f105a02bc13209103081240820340148022520e006002d014209904881e40c20580280104068030ec06803341880b404601840ba04c01a4a41c00c005a02780f206102c01400820340187003241800b404f02440f206102481040680290088022920e006803001680b004c824411808002c014008203801a00c00400110045002500c904882000d004902080e00520200088022c00f107003401920b405802bc11c08003c81c00c20580280134068020a483d01e20e005a01e40ee06102c014009a04101a00c2d00c204101a0086e012807802000e206802800e00600290130022900c805a02c014009104401a00c205702800d3e41ae0b70500264110018b4030810406802f010f80300100071034014008203801b80bc052008f9070032016e0b405002201000610278134068018a4038419c0c805a02c014009103401600a00340086482d00c204101a0087c01920b4057828011008504001a00c205e02c01540a00340180042aa03c01b00b4054028013208a0440218100071034014008c04101780a404c0160070028010007ec06c034019e0c906202d011e08804281c40c205101a6002d81680ae05402000d004101a00a404c00e0047c83801900c105a028010808003080d00600180087803200f2071034016009a049020802000be20c905a028009003400c0042d00e206901a0063601820b4054828013208804281c40a0029010ca01820b905a02640d004101a0023801b20c905a02c014009904282000c20340087c8354182099048822010a018b003e41d80e006082d010005802801340920340107883441820bc05c02d014009104001e40c205c02c0124080034008554070033019008a03081540a004f026812404802000c8030014008002fc83cc1ae0d506302580ad7807b835c16e0b403881a00b003801a76036c1aa0d005a023009204501a0016500cf05a02a011c08804381a00ac03401800a40110006082ec1700b70580103e41e80f106b83541700b703c7c83b01aa0c105a01840ba04d01a5001800b403e818407003401800828012e06002d015c06e01c00dc068030010003bc416809903880d2980cc05a01b00c20550280110068005c005a0184068021008d540a403200d006102c015c0aa05002480280115500aa049022802800d7106a82d013209502681240697106402dc16809904b81a00c205002480d00110007c83b01cc0e406682d016009904081c40c2034fc07c83c41d00e006c030016807d03c01b00c205002781340700340180083801980c003881840aa04d0220104070019a083201680a803401600a004101c00d0053800b605a02a00fe06803081040680300148080011800b405402000e206e028012408203e01c00d0052020,0x21c920d61fbd1f191e821dd01d531cbb1c0a1b171a72198c18da189e1806176e171816cf1638159414ef14a613ce129811e71143109f10150fb20f760edf0e6e0dd70d740ccf0bf70b0f0ab90a3b09be091908c2085f07ef077e06e606aa062c05e3054904fd04990401035c026a01e0015500b10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2042 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7146+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7146 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7146 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7146 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7146 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7146 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7146 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7146 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7146 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7146 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7146 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7146 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7146 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7146 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7146 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7146 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7146 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7146 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7146 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7146 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7146 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7146 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7146 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7146 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7146 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7146 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7146 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7146 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7146 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7146 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7146 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7146 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 58, refAt (1984+i.val) < 7146 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2042) : refAt (i) < 7146 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7146, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2042) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7146, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2042
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8830238835fc1da604310752816ac1b6208df05428165c148e09690232828cc088a05b100ef8056c0c6a0b830474819e40e76099503dd82a3c05f60b85074b80c8a02b705c106228325c02b6065580788176e0006014e82a0c101c0662096902d88291c088a0431027f811940d0e0f9904418166c0b52059902cf81b4c09aa0541018e80c7c1706065503218156e0c6e0ebc81aec166c0b52059902cf81b4c0b5605b50198815141d4a040706d8835fc0c260f9903438237c150a059702dc836ec0416035d02dd81ab4102a0d370282834e40b7a0f85076782b740b62029f02d7832441e6a011d01308056c14ea0889035c8094c192e00cf02eb817441481054580bb805ac09f705ad01cbc30ac0b5d035d82dc80aa40b560d7f0105836ec06620ea506d88184c0b3605a902cc8167c0da608df05428165c06ba05b100d3834040ee20bdb02f68098418560c4703c340d760b560d7f02dc8082c1b7603310752836c40c26059b02d4816640b3e06d3046f82a140b2e042901ae8191c0c8605ad031a81e1c17c20a75006f8047413260c09070d80be40401035d81ae816e41b76033107528101c1b620d7f03098166c0b52059902cf81b4c0d0e08e905b380e5c13be05ac81cbc0bd4085205dd0607835ac14320e89062b40d76085205b906dd80cc41d4a040706d8835fc0c26059b02d4816640b3e06d30343819f40d5e08e902d682d9c0bba0c0f017a835ac1432020183e08315a01d30f9902cd816a40b32059f0369835fc0d0e040504fa816ec01d2047702dc808041b620fed02da80cc415e60863047a816b40c1e067d00bb8177412360ce306e5816c204030f990343827d40b7600e9023b816e405520dbb0310810141afe061302cd816a40b32059f03698237c150a05970100823d4193203310196816d4113a0941071a82304158e071c8100c03a408ee05b90236811ec08fa0f990343827d40b76040502cd816a40b32059f0369808040b6a0331021782bcc10c60a1d0518816b40c1e067d02d7811440bba0ce300b282d9c1876087f01ea82b4c0b61020186eb816e41b760d7f030983f6c12d60ac7077e403a61f32068704fa816ec080a049106bf8184c0b3605a902cc8167c0da608910712820a40dd205b902da819f40d5e02bf06dd83f6c12d605ad00fa809d41b6a0c1f02d8810ac10fe08970483818d40b5e05b304a98275201830ac707f6816ac080a05b9015a836ec1f32059b02d4816640b3e06d303438184c1fb608f50060816f413ea05bb0310838d401d20f1d010083e74128e0b07038e83bf40b6605b100d980d5608f609068100c1244080a068702a58156c09f60389048181ba40cd2067b033e811b406ba07d704748151418bd00e982488184c19960e25041481ba409f6024e8060c166c0b52059902cf81b4c1fda05ab0202823d4073205af0563816e4056a0dbb07cc8184c1fb601d500748332c01820f090760821c40b6205bb00d183e74037601ef80fa807ba01d3039902d7807540b3605a902cc8167c0da60fed02d58101411ea0ac702dc80ad41b760687030983f6c1e3a00d3047482d9c01d20ff302dd81ab4040209b700f8801f401aa0ff50065811ec1111020187ed818140bba0ef3041d807ee1fd205ac8074c1a1c0b3605a902cc8167c0da6040501788004c1b760f1d015a8184c1fb6054b0299803a4003e09a102ee83bcc1cfe05ad00f981abc1fd201e88074c0ad41fb605a902cd816640b3e01f1003e81b1c12a60fb706f34034e1fda05ab0202816e4056a0dbb02cd816a40b32059f03698184c1fb608df05428165c0bc20647032180b540b5a063503c38207c0b660425063380c04076a03d5019a80cec01d20f8304b782c4c0a660b968060c0e640b5e01d502cd816a40b32059f036983fb40b560405047a82b1c0b7202b506dd83e640d0e061307ed8332c03f6020107fa807c403e601f5013e803040cfa05e103338190c05aa04a90470818d417c20d0b01af80e5c1efa071a8060c166c0b52059902cf81b4c11ea0f99034383f6c0b4e059d02cb823a4136e0b670304818140bba05db00658034c0b5a0c69006081abc0b760a7f077440b661fda05ab066580e640b5e0ac70202816e4056a0dbb07cc8166c0b52059902cf81b4c0d0e061307ed80cbc0662032d01958093c095a08290648816f403aa082502d183fdc06aa0357016c80b0c113a0b67018780c64062e082d01e643fde03aa02b506dd8166c0b52059902cf81b4c0c260fdb046f82a140b2e02ed07fa807c403e601f5006581c6c0bfe0605030e8187c018200bf000f835f4000605e503c2819341a1608b487fac16ac12a601e90781c3c0c0b650ff387ce838d41fe301f5071b4093e056a0dbb07ed8183c0d5a06af02dd816b41f3a0a570310806fc04ea024f013740e66158e0fed02d5816e41b760f9902cd816a40b32059f036981a1c0c260fdb016680e6419960c73044b819f40d5a05b105de816ec0346032f019882522073302cd024982b1c1fda05ab0202816e4056a0dbb07cc8166c0b52059902cf81b4c0d0e061307ed80e641df602ed05de83c74065e0fef05b383fc41dfa08d487f8c36ec1f320fdb04f281d5c0b6206ad0583816ea1fdf02cd02498101417c20d0b073f8151c0eca0756877dc10140b52059b02cc8167c0cfa064303ab818d416a70be1073f40e66059a0493056383fb40b56040502dc80ad41b760f9902cd816a40b32059f036981a1c0c260fdb00f982d4c11ea02f1061583c740cfa064302d6812ac0eae063507ef820041416019b00d8816c40b660efb01cc8322216a700d702d581014056a0dbb07cc8166c0b52059902cf81b4c0d0e0fdb019780cc40656071b04b583f9c0b76019b00d1820540b6605b10719837340f6d0ac787f6816ac080a05b9015a836ec1f32059b02d4816640b3e06d303438184c1fb60fef00bd805bc0b5a05af032381abc16a60c2b024980b3408fa047b0236811cc065e0331019680cac158e0ff1031a82f84141603b1073f8168c1f0603ef006b83fcc0b79) (ReplayFast.packedGroup 2 0x7d704668026c023a012f076883bb4022a076f039f816bc170a01a902fc804ec1faa0d3a83ebc16ac1bae0d7f02cd8237c150a059902cb802bc17ee08eb03a883f54060e078502d980004009e00f503cd81c3a0e3b0f0f078e4122e0b5205bb02cf83e640d0e06ad027f8101c11860add024581b940662059b02cc81b4c1d9e05af0487816f41922))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x78c809dc1c74148e04310286816ac0b42033107528101c1bae0d7f030983e640b3605a902cc8167c0da608df05428165c0d5a096905198111c15ba05b102d68324401ba) (ReplayFast.packedGroup 0 0x1dbe1bfa))))
def a0 : List (Nat × Nat) := [(96,0x7c03c41680af050026412206102080d0052008), (105,0x7c03c41c00b4057826412208d03f81a00c204101a00a4022008), (116,0x1fe0f106483001680af04c8244082034), (157,0x1fa0f907883841900b405702641220680280104068011), (173,0xaa80ce06402140dc06802f01540a004f02480a402200a), (247,0xa082000c205e02e01600a0020), (253,0xec068031016808c0308174098034), (256,0x3e01b00c005c82d01500a004c8250110018), (295,0x7883b41c00c005a01e40d20610280104068030), (364,0x1f00f105a02bc14209904882300d206102080d0052008), (426,0xf106c035c1aa0d006483081520a204c8248114048), (430,0x7c03c41900c005a02bc1320910300104068011), (459,0x6682d015e0a0048822009c034), (460,0x7c03c419e0b4057826412206102080d0052008), (581,0x1f20f107083201680af04c82440f80600280104068011), (637,0x5a02bc1400910440138098034), (672,0x7e83e41e20e105a02bc13209103c8180068011), (674,0xb405782801220880288124068011), (685,0x7e83c41c20dd05802bc13c0950490230114085), (749,0x14e06701b80bc0500278118022007), (810,0x14e06701b80bc0500278124022007), (910,0x1e20e105a02641220680308140068011), (951,0x2520d8050026412c088042015408802400c0030010005), (1379,0x7c03c41680af04c82440c205102080d0052008), (1449,0x2500b4054021c0d003801a00c0052008), (1917,0x2500f1077032416809104681c00d003801a00c0052008), (1921,0x3a01a00c905a026412206102e8158090034), (2039,0x9403c419e0c905a02bc12208703801a007003401800a4022008), (2040,0x14107001fc0fa06102e014009e020), (2041,0x3c41c00c906002d012207f03e81840a004f01c00d0060020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd702cd816a40b32059f0369835fc11be0a8502cb806a41b76054507ae4046e0b56013502bc80474047603310752835fc0c2a0dd702cd816a40b32059f03698237c150a0597021881d34023605b700c1820b411c20e97018f80c741e520751017e80c1c0b620b6703c28170405e60277055a816ec0e2602a3068d8286c1a3e05ae8389c14040b2e059902cd8237c150a078502d58375c0b52059f02de81b2c18820c070260816bc0e2604dd000182b940dca004f034d8243e144a05a08470c16dc066205a5050f81a140e2a05bd02dd82276052a07628416c35fc0c2a0ea5008e804d40af2074d021880cc41bae059b02d4816640b3e06d3046f82a140b2e05a30750833740152005902d280c7c18da0685038a8325c0f0e05bb001583ecc1d1606fd82d88047e148a05ac808dc35fc0c2a0ea502d580474026a057903a6810c406620dd703438101c0a1a04650361820941d4205ab009a815e408620f99028680cc41afe06150752804740e9a06870203811940d860825037e8291c0b3605a902cc8167c0da6011b005780c740c9e0f2902d88047c170506fd81988166c0b52059902cf81b4c02ee016b02a2816b40b5e06fd076a420960b36059906df81692023f0431019881434080e046502cd816a40b32059f03698190c18e20657036183e641afe06150752816ac023a013502bc81d34023e0f1507ea83ca4027605b1068e8122c189a0af3061e4046e0a1a068706bf818541d4a011d03a6810c40236033106eb8166c0b52059902cf81b4c11be0a8502cb823341cfe0a73035c829d40b42060102d181e1c0a8a0d1d073180cf40c860acf074b8286418e2031f07ea8193c0ca20ebb01c7830f20e9b0d7f02cd8237c150a059902cb80df406e20a7302d1415e60662059b02d4816640b3e06d306bf8237c150a059701038082c041a05b702dc81a1c080e050d0523810c4095206bd0307819dc0cfa05ad070883bbc0e6101e382dc810c402420d7f030a816a40b3e053f00f183eec041a05b703438101c0a1a0f0f041a8339c0b76037707ca83e7203c7053f02188047406620ea506bf818541bae059b02d4816640b3e06d3046f82a140b2e01e302df817b40f0a054184ad83b0a03c7023b06bf818540e3a05b7045d816ec0a02011d019883a941bae059b046f82a140b2e0c9706058078c00e2004f05fc817440b420e6307ed80aec15ad01e382cb8166c11be0a8502cc81e1c192e071d02db8046c0476033106bf818541bae05a902cf81b4c0c06060103ad83c5c03c6066d0746826820703011b008e818541bae059b046f82a140b3205970466839fc14e606b9053a816840c0205a3064b8398c0ba209ba813bc165c0b3608df0542816640f0e011d011d83a941afe061506eb80e041cfe0277030183c741ba5038186058165c0b3608df0542816640f0e011d011d816ac06620d7f030a8375c0b52059f0369802ac016a00b306dd8360c0b460e8902d2816f40b62068500d38279c0b760bdb014980ffc135a0e17000983d1c0a2e038301c083b6418b10277808e808ec0b5603310752835fc0c2a0dd702cd816a40b32059f03698237c150a05970466829cc0b4205a30340809dc035205a5047f8287c1eea069302de83d1c0b760293070b409de0b2e05ab06bf81854023a059902cd8237c150a0ea505398168c1bae0e7f0301823340b42033102d48167c0da6043106f9816c404ee05a502898398a04ef0431013b808ec0b56033103eb816dc0e9a048b02a0815e40e6507d787cc831ea035305ab075283b041bae0d7f03098166c11be0a8502cc8165c0b720dbb00d4808ec023a011b0466839fc0d720a7502d08180c0c020c9702e8826ec06ba0c7b02db406a60b720dbb02d580cc41d4a0ec106eb835fc0c26059b046f82a140b2e076f006b80ae4035201b5029f8302419b60535073e816ec0f360c9704a881e96166605ac83cdc16ac1bae0bd9007a816bc0f4a03f9038f40c2e1bae02b902d580cc40b3605a902cc8167c0da608df05428165c01da00e3051a80fe40f0e05ad0321826f2057305ab02cd8237c150a059702198108c08520eed073e816cc0b6200f507c8406a61afe061306eb83a940b720dbb03b7808d40b56033107608166c0b52059902cf81b4c11be0a8502cb80804061602b900d4818d40f0e0be102ec824bc0b6202f903c68264c01ca05ad04da8183c0d5e075b02db406a604ba05b902d580cc41bae059b02d4816640b3e06d3032180bd40c7205b100768069c0ee203f9051a806a20edf05ab02cd816a40b32059f0369835fc11be0a8502cb83a8a0617059b02d4816640b3e06d3076083a940662020102dc836ec0b560dd706bf8237c150a0597012e80c2c063e0c5703b7817040c8602f5031b8325c0b620d1700768069c01ea0d13076883ea40b65076f806b836ec0b56033107608375c1afe061302cd8237c150a05a902cc8167c0b2e063503c382f840bb2092f02d880be41326078d02d6803940c8e03ff021c833b416ae0af1079940c2e04ba059b02d4816640b3e06d3076083a940662020102dc836ec0b560dd706bf8184c11be0a8502cb80c2c0ede063503c3834b40da20e1b017f824bc12a20f1105f4816c40b5a02e9015a82d5a04030201018e41dbe0c86023502d580cc41bae0d7f030980bd4061606390179816c41e8a01a701fc83b44146a0f990559806a60b5a019584de816ea0277071d02d58168406620ea506eb835fc0c26059b02d4816640b3e06d3046f82a140b2e050d02188291c027605bb00ca823341d4200af0475827040ea20fd5018382d9c0f0a05b30321818dc0002004f007a81e6c1a2d0195838e816ac06620dd706bf8184c1f32059b02d4816640b3e06d3046f82a140b2e007d008e804bc1da205af0004803b40b620b5d021f816b40c5a05dd046e81cc4003e0103006f83adc008a0c97060581f040646004f053e8168a01db05af008e816ac1bae0d7f02cd8237c150a05a902cc8167c0b2e0f3506238065401da01a9031a81e1c0b660be10180817640edd) (ReplayFast.packedGroup 2 0x82d84f3816ea023701350130804740b5603310752835fc0c2a0dd702cd816a40b32059f03698237c150a059702bc8046c0b72054502d281a14105a027702df817b414ea078504ad802d401660d8302d18279c0fb605bd043a816ec0846029302d882eec1237092702d9420b60b4a018300b5816dc0b5e0713828b83b620a8b05b902d580cc41d4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e386bf816ac04160db10055802d40b460ef1018f4046e0b5603310752835fc0c2a023b008e8046c030201e30105815ec0e3a027702a2816dc1b6e0a75045d81a14016a) (ReplayFast.packedGroup 0 0x13bc3b6c1dc9))))
def a1 : List (Nat × Nat) := [(118,0x12906c03381900b4050026411006802a8140068011), (141,0xa483841900b404c8244068011), (143,0xa6033016807d02a8124068011), (157,0xf907883841900b405702641220680280104068011), (202,0xe106803341880b404601f0098034), (212,0x3e01c20c805a02641220680280104068011), (241,0x14806c03201680a004c82200f206102800e4068018), (256,0x1f00d806002d01500a004c8250110018), (315,0x1fa0f407603841820b403e01c40da034), (348,0x2900e106c83201680990340140068008), (389,0xa404a41fa0e1064031016809904881a00b00550280114068011), (448,0x14908003e41680a805001a00c204901c00d0052011), (672,0x9403e41b00b4054028013208804381a00680300148090030008), (674,0x4a01f00e106402d01320910340104068011), (700,0x2980e105a02641220690300124068011), (894,0xa603501980b403e8124068011), (905,0x1e20e1067830416809904881a0080034), (934,0x2500f905c82d01500990340124068030), (951,0x14809403201680a804c82440d005001c00d0060008), (973,0x5201fa0e106c03201680a004881a00c005802380d0022007), (978,0x3f41c20c405a0244098034), (1003,0x2e00b404c81e40e206c0280124082034), (1042,0x10006f83681700b40580280080034), (1046,0xe106082e01680b005001f0080034), (1102,0xb803c00fe07d03881a00a0030), (1136,0x2e00f907803841700b705a02641220680280100068030), (1159,0x10007f83e81ec0ee07082d013809204501f806802e), (1165,0x5e01f00d605a02000fe07903a01a00aa034)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x685078b816840b4a0bf703a883f5416ce078502d9822e40002052502b3803d41b11052586bf8165c0b32059b046f82a140f0a004f07e3816da00970251021880cc40b3605a902cc8167c0da603e301be80c740a4a0dd702bd816dc1f760d7f030b80c7c1d4a05c702b8815dc0b5a05dd0025818cc18160be10473818fc0b4603d504ad822840f19004b82bb816b40bba057b02db818ac0b8e0251072a811bc0ae2059b02d4816640b3e06d3021880cc407c6037d018f814ac1bae0fbb06bf8185c11be0a8502cb82d9c0f0a0643045c8232407aa001302b381c5c1faa0c3b067781684009e079d03c98095c0456004b047041c5e0b2e059902cd8237c150a078506bf816dc0c2e0bf705fc8169411f207930661415de0b8e0251072a811bc0ae2059b02d4816640b3e06d3021880cc407c6037d018f814ac1bae057b02db83eec1afe0617046f82a140b2e057704a58004c0c760b6703c28356c074605bb01ea822ec0ace0793002782fe40b420fd5068e830ea0b8f0dd702bd816dc1f76059b02d4816640b3e06d30128810c4066203e301be80c7c1afe059702d58046c1de20fd705fb816cc0b4a0c89018081cdc0a26039b02d882d9c0cf6067903bf81a4413c208b906238193414e205ac82bdc094407c6037d021880cc40b52059b02cc8167c0d0e0407044683c7c1e1d03e38128810c40662059b02d4816640b3e06d306bf8237c07c605b703438101c0a1a0f3b02d5836c40aca05c7030a81c740af6020d06738220c0d7a04a901bb816ec0b5a067d02d280abc0c4205dd07ed8194e1ad200ca82e3c167c0b32059b02d48237c0da6033101f1816dc04a20f3b02d5815941b620407021883a941afe0a8502cb82ca417ba071706c082c9418320f39044a823d40b5e084b060582f840c76064502d683b4c0b420d8f079b823320acb0181079c82d6a07c70251021880cc40b3605a902cc8167c0da603e300bf806140812016d05a4805e40b5607c302d7816b4058a046985b380e8c1f8903e387dd8094407c602350234816940576025107dd80f8c046a046902d283f6c04720d7f030b83e6406620ea502cd816a40b32059f03698237c150a059706fb8032c136205ff046c83bdc00e605ab03c28100c11ce06db073a8168a08d30fbb06bf8185c0862033107528166c0b52059902cf81b4c11be0a8502cb81a141d82037702898238c11de0e6d032981ddc0b4608cd073181d4417f60b67068a81e1207c70d7f030b83e6404a20431019883a940b3605a902cc8167c0da608bb02dd81404054209d30115822dc0b5a060f076d8191c07fe046901ef80f8c1bee0e8f04a240f8e0b52059b02cc8167c11ea06db02d080f8c1acd02a1878b80aec0d2605a4813bc100c04a205bb028083e6406620ea502cd816a40b32059f0369816b41ab60647022081ac40c6a03df04cb819b40d26084707c5837da04b702a104864095e136e02ea8128c0cc41d4a059b02d4816640b3e06d306bf8237c150a059702dc809dc0806025702db8185c0562020502b2823d40db607c304238168404a205af0425805b4043608b7011a808dc0472026702e3816f403aa07b902d181b6404b607bd02d981fa40e7705b702d283f6c151506d980598380a0b8f05a102dc835fc0b6e0205030b810bc1d4a059b046f82a140b32059706c1836f4119a08c1016581e14192e063305f0818f40c7605c7003980f54161a031f0191801340b4606d901b683e741f9605a4836cc16e40b7604ef03df8306c1a5207d48165c1684009e06d9077b409460b3605a902cc8167c0da60277020180cc40aca08f502d08211c0f8606db02dc835fc04ae05b7010280ac40c2e042f046f82a140b2e0a2d016280b440596066f033581a1416ce078502d2820cc009e0fdb06dd816c415760f1b00d18343c0b7a025102dd834ac1a520595822281b2c0e75056582dc835fc04ae05b7010280ac40c2e027702178100c0662059b02d4816640b3e06d300c281594132a08bb04f4816b40b760edb03238356c0c6a0ce302d0826a41b820f1882b2c095c0b6e0185029f8375c0b720d7f010280ac40c2e0ea502cd8237c150a059902cb808d4047e0267012d829e41cfe0df707a681ae40b4605ed0747816bc143e0df4812dc16e41afe025702db8081405620277021780cc40b3605a902cc8167c0da600ab005a836ec0b4607dd018e816940fb605b303428279c16ce019b05f6816ec05ea0bbb012d4095e04ee042f02dc80cc40b3605a902cc8167c0da60d7f034383e641e16059502b883c341e120f1d02d88332c034608db0438815941de605bb0621838d40ec205ad03af805ec0c5a05af009281dcc145e026302d2816cc17da025683b0c100c079e09a703b08252a0ebf027707cc835fc0b2a05b9078683c741996087102dd838d41e1205b106218166c0b52059902cf81b4c0ae208db0779815940a7e0403021780cc419be01a30785816b410ce062d0131809e41976025702d28364406da0c1082cac16e41e160f990343809dc0806033102cd816a40b32059f0369835fc11be075f047a81b6c16520bdd06c0830641e7205e1032281684058e0c0b031d816b40c22059506ff83ef403620f0482cac35fc0b3605a902cc8167c0da60277020180cc411ea05a1030881b6c085e05b90752836c40416058d006f822341b1e032302ca838ea04ef033102cd816a40b32059f0369816ac04ee09b500bf8059c0b6e09bd8594816ba136b027702dc816ac03560d7f010580cc41d4a059b02d4816640b3e06d304978233c124e05ad011d823541d820995020383c2c0a2e0d95042383d040b79099584ee816da11ab0121008e8082c1b6205a5030983f6c1b7602b5046a424be0b72020b06d881a1c0d02068502db816840b4a0cab07e98182c1b7609b08493c16a40b36059902cf828b41f99027782dc816ac03560d7f0105836c406620ea502cd816a40b32059f03698237c150a0597030a806040a7e011b00d481c74057205a502db80ac403c609ed0756834a4117609e902dd8183c04ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61701be816a40b36059902cf83f5419120bf702d88169411f20c9f0155816ea0097057b02db83eec04a203e301be80cc40b3605a902cc8167c0da60d7f06eb8012c080603f901748046c0b5e0fd7079f8379a0097059b02d4816640b3e06d30128810c4066203e301be80c7c0a560dd702bd816dc1f760ea506bf8237c150a05970025819b40d02) (ReplayFast.packedGroup 1 0x159e0662059b02d4816640b3e06d301f180df4063a088d046782fac080605ad031583adc05d205b30387808ec1176022b0295c0a840b7502e982db83eec1afe))))
def a2 : List (Nat × Nat) := [(37,0xe105a026412206102800d0030011), (296,0x3e01c20b404c82440c2034), (299,0x8803401600a004882301100500180080018008), (301,0x5c01e007f03881a00c204f), (315,0x1cc0e4070832416809904881f00e20680308130070034), (336,0xfd05a028013209104081c40c2034), (357,0x12e09402d015c0a803701a007003401800a401c007), (372,0x7c83c01ae0c805a02c0140099044018409a04901c80d0030008), (497,0x7082d013209103080e0068018), (564,0x1d80d8068033c19a0c905a023c11008603881840a2034), (658,0x1e00d805a02a014009904402181000680280118082034017805801c008), (661,0xb4050026412208103e01c40c2034), (690,0x2bf03c41840a2050026412408a04401840a2049), (691,0xf907803841b00b4058026412207103401840a00340180060020008), (701,0x7883841680990488184068018), (714,0x3fc1fa0f407603841ba0bc04f024811407c), (809,0x6803001600a0046022010005002080f00700300100044018008), (876,0xaa812805402280f206801780a403200a), (907,0xf907802d81680b0050026410c068030814008c03901a005801c008), (925,0x3c01800b404001fc0d006102800e006802f), (944,0x1d00e106c03341920c205802881400920488228110048), (1130,0x14906002d01500790308124068029), (1171,0x14807083201680b0050024411006802c0140068010), (1175,0x1f00b405882a01220610280124068029), (1226,0xb803c01680790308134068029), (1246,0x7883081680a2050024812208a0440138068010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16302d7400ce0b4a068506bf8185c1f32004b01988166c11be0a8502cc8165c006605ab0201810bc04a2037701bc80db40b7205a3014a83374046a0ab302dd8142c0d26027701ce40a560b4604030342835fc0c2e0f99019883a940b3605a902cc8167c0da608cf05168314411ea06db02d6816bc0c6a05a1073a818ac17c209c88128c00cc0b56042f0201816940d0a033106bf8166c11be0a8502d4816640b3e0597012882fec1182088c8128c16940d0a033104f3816ec1afe061707cc816640b36004b0019816ac0806042f07058146c0ec602350289816e41d4a05a902cf81b4c11be0a8502cb809040b4601b5005981b641cfe05a102f8817b411ea08ff03c3839e40cf200350419828fc0b61024180558268a036b042f018e816e40b4a0d7f030b83e640b52059b02cc8167c0fb608f105b3816cc05ea0bed02d88065c1545003382d281a141afe061707cc80cc41b6201b504f3816ec04820033021880ae40b72023b0559400ce048205a5034280cc4036a09e702dd800cc1afe061707cc8012c0b360599014a81d8c04a2051b02d780fe41c15029581988166c0b52059902cf81b4c063a031f06d8816940d0a004b0752835fc046a023b03b780a540b4600ab04ad816e417c2051301f18382c07f20b6703bf83ecc1e89029586d88166c0b52059902cf81b4c11be0a8502cb81f6c060a0b6703c2816cc0c860637007a8345a048305a5034280cc4036a09e702dd800cc1b620d7f030b83e640096059b02d4816640b3e06d30201810bc1372088d018e814a40a46029501338382c0aea0513027e816e40b7a024102d7838a41e9a0b67005580bd40b4605b105dd823c412350241812081694061605b300cf803bc17da0ad88185c35fc0b3608df0542816640b2e07dd05bb81e1417f20ba2814ac100c0b4a068504f3816ec0c2e07630128815d4052a05af023280a6e08aa05bc80dac16940d0a0d7f030b83e640096033107528166c11be0a8502cc8165c06ee037901b6816e40b460a73011a82acc0b76050b034980e74036a04030217809da036b0f9906bf8185c046a0ab302dd804741b620685002580cc40b3605a902cc8167c0da602b9013b80fe407fe01b502d7816b4124e06c105f18069c0b66029b0602816c204ef050b023181b0c1db604450706406d61f320d7f030b808d4156605bb02858012c0662059b02d4816640b3e06d301fc80ffc01da05ad02d88286c17420ba5001dc0a6c0b79003386d8816940d0a0d7f030b83e640096033107528166c0b52059902cf81b4c11be0a8502cb800cc06ee003b018d80db40b7205a300da829cc046a011d009782acc0b7602770493830241cfa079b029a80c2c192e05b104a8828f407fe05ac813bc142c0d0a004b01988166c0b52059902cf81b4c11be0a8502cb8100c0a720c5104e5828f408c6078702d6816c41db60b808019c36c40b4a068506bf8185c1f32033102cd816a40b32059f03698237c150a059704f3816ec006604030217814e418a209cb03fe8211c11ea06db031a81e1c0b5a0779058b82f840c760be5001080c9a006705a5034280cc413ce05bb0314836c41afe061707cc8012c04ee011b015c800cc0456025102a180a540b5e06d702de400ce023602b902d281a14009603310752835fc0b3605990119808d4047a076f0059800cc015205b902d18144c07c60fa3047781dfc0706064d036180ffc0a7f0e9302d6409de0b4a068501988279c0b760db106bf8185c1f320ea502cd816a40b32059f0369828b40b5e0251011a808ec124e003703b7409460c5205a5030b82acc189e022f071c816e20097033107528166c0b52059902cf81b4c1afe004b029f809dc0b5601ad02b3809441f3206170103805fc0af605a5034282ec4124e05bb011d822ea0af7061702cc8166c11be0a8502cb823041d820fdb0057826ca04a305670025809dc0b5601ad029f816640b3608df0542835fc0b2e08c10128810c406620ea502d48167c0da605b7044a81a1c080e0bdd0592815941da609270423823d40c76011d01f1816840aef08eb04664159e0096027702d5806b40a7e059902cd8237c150a0d7f02cb8230404a203310752816a40b3e06d301bb80df40b4a06130234816dc112a068705ee815941da60927060581486023a0a748234c16941fb60d7f030983e64040e017f04d9409de0096053f02cc8166c11be0a8506bf8165c11820251019883a940b52059f03698100c108e08f5036d81f0c0b420521030880f9c1e2e027701bb80dc40b4a05a307ed839d41c4503e782db814341195027786bf8012c0662025102cd816a40b32059f0369814fc0806084701f1802bc1fb60ec1047a816840c2206db02908163c11be0a8502cb8230408620ea507cc83c5c07ce0785002782aec1c4605bd027a824ac0e220ccb023a826c4119a0179006b83e7404ed03e782cd816a40b32059f03698012c0a7e033102018211c1e2e0f9906bf802bc1fb60ec1047a816840c2206db02c68237c150a0597046083a941c3e02c50665816bc02da09b081f1c16940d0a051301cd4012e04a2043101988166c0b52059902cf81b4c07c6037d018f815ec0b6e004b00bf806140812016d05a4805e40b5607c302d7818ec08d205ac8025c15ec0b6e0251021880cc40b3605a902cc8167c0da603e301be80c74063e0d7f046f82a140b2e004b02b38236400be05ab05f58100c1caa0e0f0237811d40cda0681034281b6c1e2e05a102d2818ec0ca20fdb05fb82d9c0f0a0a950183822e405e605cb02de80f5418b204f506378380407ce0571849a813720acf004b02bd816dc1f760251021880cc40b3605a902cc8167c0da603e301be80c74063e0ea506bf8237c150a059702b3819b40d020685078b816840b4a0fdb05fb8226c0ea20fd5017e80c1c0b620b6703c2816cc117202f3002782a540b7a04f502b88100c0db6000d062c81494076600f501ea415c605fa0d7f02db8185c0b560c9f0778816b4047608bb06c24159e0096057b02db83eec1afe06170128810c40acd) (ReplayFast.packedGroup 2 0x2f08019c012c06620d7f02cd816640b4a068500198081c040a05ab02dc8100c085e030b81bb80a560a260e0a8019c16940d0a0f99019883a940b3605a902cc8167c0da600330204809dc0306017d00b8816ac0b5a0b9f02d7810bc1296076105b383b740746051301ea81a7407c20485034b838ba04ef05a902cd816640b3e08cf0516809460b5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59f02cc8166c0b5206d30198816ac085e076102d68100c00960a2d050b8397c0b79038382d6816e40b5204d7026c81044083606a302d881f4c0c660643061d80c6e07ca) (ReplayFast.packedGroup 0 0xffe0b420be10685829ea07c3))))
def a3 : List (Nat × Nat) := [(25,0x38416809904881c4080034), (29,0x1fc0b404081e40e2034), (37,0x1c20b404c82440c2034), (218,0xf807083241700b705a028013208804001f40e20680280100068018), (288,0x15502500a804501e40d003701800a4014008), (296,0x19c0cc05a01c40a2034), (315,0x1c20b405802801220880388144068010), (330,0x7c83841b00d006082e01600a004902280c0040), (333,0x1c20df06782d00fc034), (389,0x7c83841b00d006082c014009904902280c0040), (397,0xdf068033c18e0b00500244118088), (449,0x100074037c1ba0d8068033018e0c505c02d01600a004882200f0034), (496,0x8003e41d00e106782d0160099048812006e034), (497,0xf907082f01700b40500244080034), (499,0x7c83b01c20c905a02440e0034), (511,0x2500ff06802d0140091044021c07003401800b8052008), (564,0x1800b405402640e206102480e0068008), (656,0xa482a00d004901c00c0052005), (671,0xa605202200e106883301900b404881b00d005001a00c0040011), (696,0x2000ff07c83d81dc0e607203781b00c205c028813c09c04902280fc078), (699,0x15502500d8054028013209604502200d004101780a4014008), (701,0xf007082d015009103881a00c205002080d0052019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ff0475839fa038b0ea5001a8003400660171074a835fc0c2e0dd7011a83a840022042f020180cc40b3605a902cc8167c0da608df05428165c16ce078503218000c05e201c50340838aa0023003506eb810bc0806000d001983b041afe061707cc8012c06620ea502cd816a40b32059f03698237c150a0597016d8004c05aa00110671833bc0592078502d7805c4012e05bd01518085c1e960235011f83a541d4201c502eb8053c03ba01df02d9811940e3e0e4f028e40716046a059702cc8166c11be0a8503c2835fc0b52059f035c802c411d608f10183816cc01fa0792804bc35fc1d4a0f9905b38165c0b32059b046f82a140f0a05af004b805c40c2e0753076d80714043a021701c1808ac156a02bd0159816ec0d8605b906ac81114196a06bb025e8130400af0057062f40e0e0ea6059702cc8166c11be0a8503c282d9c1bae0ea506bf808d404fe0e95075081f041d12038f0179816c4018e04510227816cc0d760f57007e80cf419d208ea80e2c1d4c1db605af00b88375c1afe061707cc83a94045e0235011f809fc1d2a0ea10744816c4018e0459022883a6c029d00c783a9811940e3e04f502dd816e4038a0732804bc05c41bae061702cd8237c150a059902cb8013c0436038302de81d4c1db6022f0119808d4046e08cd0038817d4134200c7004b40e0e043606170151802fc13520235011b801c401eb05f5004b40046006a001302178100c001a00330760835fc0c2e0f99002580cc40b3605a902cc8167c0da605a10008816f410be02a3010c82ae402fa004506dd803d4070605b88008c1684006a001306eb810bc0806000d001983b041afe061707cc8012c06620ea502cd816a40b32059f03698237c150a059703a9810241db608cd011a8035c04de05af050b83104057a04f502dd81d6c17ea00108137c086c02e2022e801ac10bc0806000d001983b041afe061707cc8012c06620ea502cd816a40b32059f03698237c150a0597047a81b6c0b420e67001a809bc1b6200f5020482334046a03e5031d80b14064605af0112805a4156a05ba81f2c3a940b3605a902cc8167c0da604030198823d40b42000d06bf8237c150a0597001a809bc1b62004b001981b6c1cce0ec10217803d4081208cd01398035c0c2e0b6703c28190c11e6004f0335820cc0b6203e502d183f0c017602bd07438285c1acd03e58204810bc0ea60edb02d0835fc0c2e059f03e0808940b76062101568288c038a0c2d07be832ec07ca05b88204c10bc1afe08eb06c182fdc05fe02fd02dc8316407ff04f5050b403d61b6205a106bf8185c1f32059b046f82a140b52059902cf8165c0b7a085f01518086402fa00b1047582fdc11e202ff0183816cc0f0a00f50762400d60b3605a902cc8167c0da604030198823d40db60e6702d0810bc001a00330760835fc0c2e0f99002583a9411be0a8502cb82304015e08cd006b800d4144605bb00a9816f40546022880a9c1c7c0cae059902cd8237c150a059704608399c0ea60c410220810ec18b205ad02d8818cc1d720c0a801ac3a940b3605a902cc8167c0da604030198823d40b42000d06bf8237c150a05970019802bc118208cd012e8035c046a06db0733810bc1d82061707cc8012c1efa085f005d81d4c0b460edb01f2816e40566023101158054c04ee05af0337819ac188202c502dd82d9c12660833001a8308a07cb042f027a80dc409820465050b8195c13a20c588137c166c0b52059902cf81b4c08060331047a81b6c1cce05a102178003400660ec10025809bc0706085f005d813d4142e05a3023281d4407c30657062c40e0e0b42042f06bf8185c1d4a038302de813d4142e046502d78195c04360c5905f08239c0b460bf703d940e0e0b42042f06bf8185c1f32059b046f82a140b32059701518086402fa037d047582fdc063a02ff017e82d9c0f0a0c59031c8013c07aa008f01f2808dc08ce0edb0118409be0b3605a902cc8167c0da604030198823d40db60e6702d0810bc001a00330760835fc0c2e0f99002583a940b72020106dd80acc0022022502de8217c0453021900be408960e3e065703a9811540c9e043b06c7405f602c6023102fc8181c0f550163811b808e40f5d00118019816e405660dbb02cd816a40b32059f036983a9406620ec10217808040806000d07cc8012c0b76075503108193c00220635031e83d541b39001182dd818a40b720d7f030b83e640b3605a902cc8167c0da60879031c816c4177603d500e2809bc04fe0281074082194187d000d801983b041afe0617002580cc40b3605a902cc8167c0da608df05428165c040e0205010483eec0b5605b90684802bc0806042f000881a040b420163036d833340f0a004f00068380408ca071f028a813d40b7605bd0310832ca02c700110340816841afe020702d5810bc0806003307dd802bc0b3605a902cc8167c0da60209046d808140b720ec1030b8012c06620535077980114025a016302a180894055a022901518118c0b7605bd0220814ec18820a2702d6816bc0b4601250004804c402660f9a80b1c01140b420d7f0057816e402c6071b05158217c144e05a280b1c10bc0b32059b046f82a141afe0597046083e64047200d50702839841cca05af010c839a4142e05bc8096c05f402e205ad07a7816ba00230d7f0103816ac085e0403001983eec015e059b02d4816640b3e06d301048236c040a05b907608185c0662076102d6800440a2a05010734813d40b76062100968035402c6017d07798399202c705ab020180cc40b3605a902cc8167c0da60d310670404b60b52059b02cc8167c0e960759047a8217a0023059f02cc8166c0b5206d30198835fc040e05ab0104810bc0ec205ad0201808140b720d09046d83eec00660ec100258119408c60e1101c180dc40b4603e102d7804b411ea06db06668168400220e008096c16b402c608a10315835fc015e059902cd8237c150a059704608185c0b52059f036983bcc008a01250097804cc025a0e2704db8007c0b7a0643000480ffc0c69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61702cd8237c150a059902cb8233400e20dbb0301816e407fe05bd015182832038b0011001a8375c085e04030006800cc1afe0617002580cc41d4a059b02d4816640b3e06d3046f82a140b2e0235011b809fc05b60b6703c2807140c8605af0178833bc0cd605a104198013c000205b100388180c0bea0095042f81154018d02db8750835fc17c2) (ReplayFast.packedGroup 1 0x63c167c0da608df05428165c16ce078503218347405e205a103358013c0002083302d880c1c0136027301c181d4c08aa0edb006340e0e0b4205bd042f82ba2060f))))
def a4 : List (Nat × Nat) := [(6,0x38416809904881c40d2034), (8,0x708324168099048823c0e2034), (26,0x70832416809904881c4068010), (43,0x39816c0a80538218052007), (75,0xff07083601a00ce05a02c015e0a004f026411e08804301c40d006002080d002200e), (99,0x2e00f007083601a00cf06483081680a80500264124091047022810c071034018008203401800a4022008), (122,0x9701b807c030017809804a00e), (150,0x1d00e106c02d01100710288120068011), (169,0x1fe0fd07083601a00b405702a014009104781a00c003801a00c0052019), (177,0x5c41800ae04001b808203e01c00c005e00e), (190,0xf006002b810007103701a008203e01c00c005e00e), (226,0xb883841920b404c82440e2034), (274,0x7f83f41c20d806802d015c0a2050026412a08f044018003000e), (276,0xf006002b810007f03881a008203e01c00c005e00e), (311,0x17007801c40d806802780c005e011), (365,0x12806c02d01500a004c822010e06802080d0060008), (449,0x25c0fe05a02b80e204101a00c004c00e), (496,0x1be0ce057023c10c00e), (511,0x7f83e41c20d80678324140060)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f00ab809740566055d017e8033c1efa00bd005c8168c0196001901fc83244050a080b012982d9c034e087902d840fe60b3605a902cc8167c0da6000d02db814e41e760ea5019883b04085e0201075b817740ad2056b06bf8184c0d0e010306d88101c0096001f001e8010407f2056d05788119c0a0a056f02dd8053c0eea00ef06be8114c0b6503f986d8821640e7e062d0091816ec1afa0d39038f8114c0b620c3302d940bf60b6e05a902cf818340c420b3d02dd8111c1dbd02b3806b8026c0b7a05a1042f80024056502dd8760835fc0c2600110217836c4001a05b7020381a1c0096033107528166c0b52059902cf81b4c145a08f5036d81f0c119e0bdd02d08399c0b5a063b016d823ac013600d700ab80ab40b7a085f0159c08840f5d02ad827c828c41b2604590228834bc105d001182cd816a40b32059f036980cc4001a05b703438040c1b620407002583a941afe08df05428165c002204f906ca81694030608f50467834c417ba05a102d681e1c01be028302188361c057205b9005880a8e023a0dbc8141c35fc0c260db107528119405b60451008e83cf20307000d02db836540b4a04f906d88101c0d0e004b01988166c0b52059902cf81b4c0352011b0218804ec08ca0af30431811440b5a0677033e816cc11d2070f069982d9a0023059b02d4816640b3e06d30198800340b6e06870081836c4080e004b0752835fc0b7a001102d28145c1db2016b030a8046c05720e0b02328118c06ee037901b68077c0b72076f02d182f7c051600ed01238114c0b6207f10386816840d220f6a80b5c00340b6e05a5028b83b64080e0687019883a940b3605a902cc8167c0da608f503e18211c1d3e05a106c9812ac1186076d03d38120a0023059b02d4816640b3e06d30198800340b6e06870081836c4080e0ea506bf8237c150a059703098004402d608f505ee8168402eb02db0466810c41b7605b880b5c05ac1afe0613075283a84001a05b702038012c0662059b02d4816640b3e06d300d48046c0862050d03b7811940d8600af047583f5405fa0c3c80b5c00340b6e033102cd816a40b32059f036982ca40352050d0767804ea0023059b02d4816640b3e06d30198800340b6e06870081836c41afe0011059483b440a1a01a88008c36c40b3605a902cc8167c0da603310006816dc0d0e0103008e80ae404e600d70760835fc0c2605bd02038012c00220c9101108168411ea01a900768122c0a1a0a4702d88188415ba096905ab810fc0c1e06ab013883b1c02bf028300674040e02be016b0467816b20023011d006b8026c1d820d7f0309816f41b62000d02db8101c0d0e033102cd816a40b32059f036980ae4009e0103042f800440bee074b0067802c41b76088d009d816e202070db1008e80ae402ae012f0006816dc080e004b01988166c0b52059902cf81b4c11be0a8502cb823d4035200ed07b881434148e05b1023282d5c087e01df02d681cc4020600df004bc053c01230003064b4013e01360d7f0309800340b6e0407002580cc40b3605a902cc8167c0da605f90008823d4035200ed0245814340b62062d05ab816b2002305a1042f80244109600090592400360662059b02d4816640b3e06d306bf83e640c2e00330006800440b56009702de80a8c009e0235004d805d40b5e016980b48309a02eb05bd015182f8c0b5a064706778168410be02190118822dc0bf20183004880b441691004f80198025c0b7a02a30008816ac1b62000d06bf8185c1f32033107528166c0b52059902cf81b4c11be0a8502cb83a8402ea00af06dd816e40862089b03a8816c416ce07850321808bc0b5e0cef02d08217c0432004f00388180c0bea0ae28117c05a41a35017580198025c0b7a02a30008816ac1b62000d06bf8185c1f320ea502cd816a40b32059f03698237c150a0597073f8233414ea060302d081e1c1a3a05af00b4808ac0476076e804bc00440b560db10006800cc1afe061707cc83a94012e04310211816e40b660dbb0159805d4045e05af00b481b040456011d07bf408be001a001102d5800cc012e043102dc80acc1afe061707cc805d417c605ad06dd810a40b620db1002580cc41d4a059b02d4816640b3e06d3046f82a140b2e0c2b0509816840b760cff0466405d60066043102dc836ec086600110006835fc0c2e03310752808d40a8a0ea6804bc00440b56000d0019835fc0c2e0f99002580cc41d4a009702d780fe41882045503a9816ec08ca0edb0156813d40b720dbb053b816c4087205ad00ba825b40352023507544025e002205ab06d88003400660d7f030b80cc41d4a059b02d4816640b3e06d3046f82a140b2e0169004b808d404760ea1016d81dbc16ce00af062283a240b6100978008816ac02d20db10006800cc1afe061707cc8012c06620ea502cd816a40b32059f036982ad40b760c4102778031c0456022f03eb8025c0546021b010e816e40b420681046783dbc05ba0bfd0365805c40b620d0d026082e14023a0ea0816ec0cc41896064500e2c25840c690171827781b2c144900c7831583b6c142205ac804bc0044023603310025835fc0c2e0033000683e640b560169055a816ec1882059b02d4816640b3e06d30137808ac045e05a1010e81a04018e0013016e80b0c059200968063c16840d020331002583104002205ab0006800cc0b3605a902cc8167c0da6094b049483d440b620ba105d440046001a003306bf8185c1f32004b01988166c0b3204030217800d4002201c50063805c4156a05bb038f80af40b7a0753022b83b6c0d8a026f011781684043a04098340824a2057b02a307a54031e038a0011001a8375c085e04030006800cc1afe061707cc8012c06620ea502cd816a40b32059f0369816bc018e02db01d88026c057a05bd071980a8c143605ad061581684043202310755817e407cb001b004840af60b5e0753050b811541db602bd01f780c1e093202308063c07140022003506eb810bc0806000d0019835fc0c2e0f99002580cc41d4a059b02d481664018d) (ReplayFast.packedGroup 2 0x10306d88237c150a059702b483adc050a02db0466839fc0d72088905b381e140b42060302eb8190c10f20c7102d880b24034e01190090804d41fc200cf057a80fe6007a0041005c835f2050b059b02d4816640b3e06d30008800340b6e02dd029c83cec1d4a03310760810bc04020eb702b4816f40b720dbb06bf8184c080e0687003e8035c023a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcf03bd81c04192e0055005c809a604d20c208142c16f40022000d02db80b740a720f3b02dc836ec0b3605a902cc8167c0da60ea5019883b04085e020106bf8184c0d0e) (ReplayFast.packedGroup 0 0x2ac180c0bda05ef001e801040d72))))
def a5 : List (Nat × Nat) := [(6,0x1c20b404c82440e2034), (8,0x1c20c805a0264122080034013c092034), (39,0x9483f81c20d8067032016809904881b80da068028013c082034), (42,0x5540be05002500fc06002a010007f03e81d00d0055021010407803801800a404a0220108044014008), (72,0xaa804f008803c014004), (75,0x155029c0ce03701780a004f0230044014004), (99,0x2000e106c02d014009103881b40c0034), (129,0x1c20b40580280122088028813c092034), (175,0x2800c004001fc0f606f02080f0070030), (180,0xb803c010007f03881a009e049), (181,0x3f81c20c805a02641220680278100068010), (184,0x3fc1fa0f6077038415e09e04e024811407e), (186,0xaa812807082d01500a004c8228110087034010406803001780a4014008), (193,0x3fc1c20c805a02641220680280124068011), (226,0x30815e0a205002641240910460228108010), (279,0x3c019008003f81c40d00550278124010007), (308,0x17c07e02000fe07d03d81980c805a02a810807803a011007803800a), (321,0x2000ff07083601a00c805a028013208804381a00c00500248110082034), (322,0x7f038416809904882000d004f0268124082034), (337,0xa482d015007902480e006802f), (342,0x29c0ff07883b01c20d806703241680a0048818009e04d02480d005e00e), (345,0x9483f81800b4057020009e04101c00d0060011), (350,0x2e00e106c02d014007f03881a00c004f02080d0060011), (366,0x38416809904882000d004f0248104068010), (382,0x14c07083401980b405801c009e04d022010407a034), (387,0x2e00ff07803bc19e08003881b00d0030), (498,0x25c0ae04881b80a203e01800bc054011), (508,0xb404f01fc0b404101f80d0042011), (516,0x3fc1dc0bb057824411c02e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x253012c81684031a05b10783828f416ae043d02ee816ec10aa0eb301ce822840cf60679034880f5411860ce3001ec2a3c1875001d86bf818541bae001102d5810bc001a05b7002580cc41d4a05a5002a816e41b760041000e805940b5a0f070519816c40b7602a9049982a8401ae0275001e839fc0c060b908020c16940022005502dc836ec1afe06150006816dc1d4a0099028c814140b760621001e801141dfa0758801ec1694001a05b70282816ec0c4204f902de814640022005502dc836ec1afe061506eb816ac085e0407034380cc41d4a059b02d4816640b3e06d3046f82a140b2e02010040831c4021e05b105dd82b840b46011b05b380bcc0c7208db025281284024608cd073f81ae40b420603019e80b24007a0275060f832ec0b5a044305c7400f60b4205a50310836ec0b3609330067826fc007a0041005c81aec0bca0d7c8091c16940b76062102de836ec01ae02730159824cc019e077b016480fe20237000d02db813e40a3205a50008801540b720dbb06bf818541bae05ab021780cc41d4a059b02d4816640b3e06d3016180acc05b5010f82cd816a40b32059f036983a94066205ab0217808040b4a05b906dd835fc0c2a0dd70006816dc080e08df05428165c1e0e0879017c817740c6a078704b7818f4114203d48040c1694001a05b70282816ec0c4204f9028c8004400aa05b906dd835fc0c2a0dd702d5810bc080e0687019883a940b3605a902cc8167c0da608df05428165c0bc2066703238190c0c8a02d502d6818d40f0e062d05f08367405b60743017c8035c0566096f00678020411420f7d01ea8190406bd009982d28004400aa05b906dd835fc0c2a0dd702d5810bc001a05b7020381a1c0096033107528166c0b52059902cf81b4c08ca0463004c808040c9e010f033e8190c09560635064880fac1b3a02db069c8104c01ae015702dd80f54126603b501dc80064157a05b28087c0cc40096001102d5810bc001a05b702038118c0b3605a902cc8167c0da605a5002a83a9401320201032781b0c0b720dbb06388043c0d5a06af02dd816b4038e044d043c8104c110d010f8025800440b56042f0006816dc080e033103618166c0b32046302d48167c0da605a5002a83a940132020103278119418e20657032680fb4002605b90343812ac095204730087816b41e0e0a3302d882e0c1b1e0c43031c818dc01d206df01a9812e407aa0c3d033f810640836068b034482c8a021f000d02db81a1c080e04ab06488012c002205ab021780cc40d86059b02cc8118c0b52059f03698169400aa0ea5004c808040c9e046506388195c0c9a05e301f68004c0b720dbb06bf818541bae05dd0087800f400820d7d00ed8048c02a20157013d80b6c1cfe0b67062c817c410f20ebd074c4043e001a05b701988166c0b52059902cf81b4c18e2001302d2836ec1afe061506eb8101c0d0e004b075283bf41266025702dd801f41a720e7f06c7817c41945009981988012c002205ab0217800340b6e04070231811940b4a005502dc836ec1afe061506eb81a1c1d4a059b02d4816640b3e06d3046f82a140b2e0045077e824cc0b7608710356828cc1a7204ab02d6816c4192205dd075a817040c860acf064b831c400fa0099077b8000c0cae02cb02f88382200ab0d7f030a8375c0b56000d02db8101c0d0e004b01988166c0b52059902cf81b4c0a1a0a4706c683cec1196074906e3801140a76060f033e816b40a6a0ef30027c262c04ad00118006816dc0d0e004b01988166c0b52059902cf81b4c020600110027801540b4a010f00d48060c027605bd014c8122a021f05a50006816dc0a32040703438012c06620ea502cd816a40b32059f0369810bc0a72056b02328118c1e76020102dc8193c0552029f02dd816f41a7209f5022b816c4170605a10321800241b1e0c70802ac35fc009e06150006816dc0022051906d88101c0096033107528166c11be0a8502cc8165c1d820d9502de80154085e053907a18119408c60f3b01bc80db40b7205a3014980934048205bb012e81ab4120a0693069b8111404aa065906948299a00ab000d02db836540b7a0ec10027800440a32059b02d4816640b3e06d3019881a1c02060db102038012c023602b9070580ddc0b720d350149816ea009f000d02db80154009e05a506ca805aa009f0d7f02cd816a40b32059f0369800340b6e04070198823d40b42061105ee836c41d4a08df05428165c02ea00550006816dc0d0e059b02d4816640b3e06d301988233c0b5a0597046f82a14080e0d3103c38037c05d605e1047a816840022051903e18364c17ba0a2d0081836c40096011d009780ae408c6028307088013c10b1005586bf8166c0b52059902cf81b4c001a05b7020380cc411ea05a1030881a1c119e05ad0008814640f860d9302cb8237c150a06db059d82f74145a0db1002583a94085e03e702dc801540b4a02db014f8055c055a05bc802ac35fc0b3605a902cc8167c0da6000d02db8101c066208f502d081844108e0db103438012c1d4a0ec107a183d241eda0379004d83dd20023000d02db8101c0096033102cd816a40b32059f0369835fc11be0a8502cb80044085e005502d28145c1b2a0f430232816f406ee036d00ef816e40b46010f047a81b6c0f8605a1059d8364c0fb1010f802a816940b32059b0006816dc0022004b07a180ddc0b720d9502de80db40b46024701bc80cc4085e0407028b8118c1b620ea506bf8237c150a0597030a815b40482012f012e8094c021e0e83069b816b4159605ba802ac0044085e059b02d4816640b3e06d30198800340b6e06870081836c400960ea5076080b740a72056b079d808040b720dbb002a813e4146200e902b7811440b4205b30004836f4033e00ef008e8055c0232014f075b837141b2500558008800340b6e02dd029c83cec0b720dbb0760835fc0c26042f06d88012c06620ea502cd8237c150a05a702ce8165c0b7a028502d683c1c146605b102dd8310c034e062103b88340415ce025d012f80a0400a9) (ReplayFast.packedGroup 2 0x558356824141a7206930222811b408e604ab032c8299c10aa0c91024e834a417ad004182cb816640b3608df0542835fc1d4a0615000e800340b6e0ec10008816ac00960f4301bb816e41bae036d02d1809040516025d0097836540b7a0247020380cc4085e051702328077c06f20463036183b640d0e05a902cf81b4c0fe2))
def a6 : List (Nat × Nat) := [(8,0x7082d0132091034013c092034), (14,0xe106002d0132091034013c068011), (30,0xe6070837c19c0c706102e816809c049022810c034), (32,0xe105a0264122080034013c068011), (39,0x6803301600a0048823011006c02e014009a0440180080018008), (42,0x2000fe07e83e01e20e9070837c1ba0da06803381920c105a02c014009904902280f80790380180080034)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed304b7405460b560db1060581a1c002205b502cd816a40b32059f0369835fc0b4a032f0178833c40cf205ad03b6823fc16a200df02dc8168c0b7a020b00d5804ee0156029d0098c3bb404c20f12802ac35fc0b3605a902cc8167c0da60687006782f841f320597046f82a141676001102da8011408fa047b023b816e400aa011b06eb8185400360017000c800240b42012302d280cbc05e20679047f82d440b4605bd012080754053a024700f980a2c050e0ee700618365a02470d7f030a8375c0b720be10008816d40b3605a902cc8167c0da600c106dd80cbc06560e7f0074801f41fce05bd069f82ac41f05011b8008816d40b3605a902cc8167c0da60d7f046f82a140b2e06db058c80cbc065a032b06d9816b40b4a08a904a0805840c260fe704d540156008a047702dc811ec08fa059b02d4816640b3e06d303438033c18160597046f82a141676001102da835fc02ce01ab002a81b6c065e032b06d9816940c260fe7075f40156002205b50022811dc0b7201ab00b3836c408f6047d02cd816a40b32059f036981a1c019e0f9902cb8237c150a0b3b06bf8185400320009029c816841fda05a5019781f6c05e20cf102d1819e40b5a024105a8807cc0b7a029d07ef401160b3605a902cc8167c0da6068700678302c1f320597046f82a141676001102da835fc008a0db1002a800640012053902d0839240b720fed02d280cbc18d20cf10087c2f2c0b7500558008816d402ce0db107cc81a1c0b3605a902cc8167c0da60d7f036d82c6405da0e530197816b40cfa05e102d28037c09520829015f816f403aa086d02dd820d40b720fed00d5836ec00a900cf82cb816640b3608df054282cec16ce078503218023e000602ec8022c3e640d0e059702cc8166c11be0a85059d800440b6a05a902cf81b4c1afe084f02d98073c008a05a1000481b6c109a02ed019780cb40b5a067d02d2822a402c204a90414802bc033a02bf002ac217c1add00458008816d40b3605a902cc8167c0da6084f02d98073c079e064107cc81a1c0b2e08df054282cec1afe0045047a8213413aa032f0196816b40cfa066702d2822a402c204a9005780674057e0d6f07be8022c06bd00458008816d40b3605a902cc8167c0da6084f02d98073c079e064101e683e640b2e08df054282cec00360017000c800241102049102de801140b4a032f0634833c40b7602970020401161bae059b02d4816640b3e06d30427816cc079e063f06bf82f841816063301e683e640d0e001102da80a94008a05bb041a816e401820dbb069f8200c048a02e1013280b6404a500458008816d4054a0d7f030a8375c039e059b02d4816640b3e06d3071a838dc0c4201f1002081ce41bf603a502d880cbc0f1609470058824c2008305b50451816b20023059b02d4816640b3e06d306bf8237c150a05970198800340b6e06870203800441da6088302dd801040b4a06130310801140a32050d027c816e40b7a020b003c816ac11b60dff021781d841de603cf02d6818b41142008f02d7805940ee605b104838033c074e05b3002a818d4048a01dd059d800240032064105de816840196066701af80a341efa02868067c00340b6e06870203835fc00220ed30441816ec0b3e059902cd816a40da603310022814340b72020b02d5810bc0ec208db02d6822841bfe0ef30020816940c5a008f02d7805940ee605b1027c816f4192202210256816840cfa087f0671818d2011f001106bf800340b6e00450286816e4041605ab0217801e409f205bd028c81a1c080e0ed30441816ec008205a503108184c0b3605a902cc8167c0da6087d04b98225c0b660b6702d882eec032e0d1d054c8168200ab05ab02d6822840b76062d0779816f40c420d7f0309816a40b36059902cf816bc02ca077302d88241c074e05b3031a8091403ba00ff05f0818f40c82014f054881e8c051e05a102f980a1c00970f7d01af401161afe004102d28184c001a05b703438101c00220ed30441816ec0096033102cd816a40b32059f03698237c150a059703fa81af4095206e906eb816b40cfa0c9102ee831c400260eb1002a83b3c147608e902d7816f40f0a01650047811940d8601df061e80264029e015500ae8007c0af200450709816aa013300f1008080f3c0b55008f802a800340b6e06870203835fc00220ed301988166c0b52059902cf81b4c0fea004102d28012c0862042f01ae40156001a05b703438101c1afe0011076980cc40b3605a902cc8167c0da607f50254819f418e200130374832440d7a05ad00208220c0b76004b002a805dc0416057902dc804c40266015d021881194011e03e9022c811440b5e0d2f00a74023e0b4205a503108184c0b7a085f014c8023c010300610067401560b56042f02328381c079d00418006816dc0d0e040706bf800441da6088302dd8012c0662059b02d4816640b3e06d307608145c1b2a0e9f025481ba40e9e05bd030a819f41922076d01ce80e6c18e205b901b580d5c0026020b01498168c0b4205ab03dc810bc1c2a053d023240046001a05b70008816bc00820ec1038940106001a05b701988166c0b52059902cf81b4c002205af05948375c00960d7f02d2801041da20ecf076683b5408620a1c8020c16941afe000d02db80cc40b3605a902cc8167c0da6001102d782ca40c2a0dd7002583a940a32050d0282813e40b7205bb06dd81884003a0d1d06778124c0c6a035d02d2816dc1afe0efb071981ed2003b05a502cd8237c150a059902cb8168410be07b5046640046001a05b7020381a1c0096033107528166c0b52059902cf81b4c1afe08df05428165c002205ab02178007411ea06db03e18233c05d60d3105ee836041f7a0e1f02d080f9c0b5a05e1032281e1c0c7a08c10239818440b7203d5005981b6411420bb7006b804bc12de0d390016816ec1d660517049981692003b001102d5810bc001a05b7020381a1c0096033102cd81664003a0ec1028b836541e860ed9023281b0c08c605bd01bb816e40082029302dd8015410e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5af00b3805441fda0f2f030a8302c1f32068702cd816a40b32059f036980bc419e2067d02d68037c02aa015707698121c05b604ab008e803b40922011102d8816f4035a089b07c14055e0b5a05b50254820a4106a02bf02de825940b75015586bf818541816063307cc81a1c0b3605a902cc8167c0da6053302b180ddc0a1e0751070d8339c17ee) (ReplayFast.packedGroup 0 0xaac0dc40b62080d0079804540f1e0e9704bc403b60b56001102da835fc1b62))))
def a7 : List (Nat × Nat) := [(8,0xe105a0264122034), (14,0xfe06002d015c0a804001a007803801a00c0052008), (32,0x7003301920c505a02000fa05e02780d004000c), (34,0x3c41d00d80680324168099048813c06800f), (37,0x1680b005782a814c08e02080fc06802e), (42,0x3c41b00d006482d0132091037013c06800f), (64,0x2800c004001a408203e01e00c0052027), (71,0xd0058024411c08c044013c01e007), (76,0xe806c0340168088027811c068007), (103,0xd005a02c0122088043013c06800f), (118,0x7883601a00ce06402d015e0a004c824411c08701a008002200c), (135,0x1f80e006602d00f206102480d0040005), (141,0x6803241680b0054026412208e03c81c00d004f02400d0048010), (145,0x7c03c41920b405782a013209104381a00a004101a008002200c), (152,0xf806402d010007f03401600a004401c00dc068008), (157,0x1f00c805a01fc0f206803081600a004401b80d0052008), (168,0x7883401900b4057826412208e0438140080034), (170,0xaa80f906c032016e0b405782a0132096048822811008704201a00a8050027812408804101a00a40480110060028010005), (171,0x7c83c41d80e807003401980b405801c009e04402080d004000c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f01958169405760a950504822dc0b7a00bb011f8090c0b4600ff000781324110900cf82cd8237c150a059902cb81e14019e000b07254003e060a05b70008816d40b4a02bb00b68165c0b32059b046f82a14167605a902cf81b4c1afe01e90363816c4038201b701da8319c149a080d04fc816841a92000f00e1c02dc1af901b782cd816a40b32059f036982d9c019e02f5048c4063e076e010901ea403fe0b5e001102da8166c0b52059902cf81b4c0396094d00f481b1c036e077d02d8816b4076e010904594001e0b5e05b700ed800440b6a05a5015d805b4116e01c70121808fc04720d7f030b8166c0b52059902cf81b4c039e080300f48079c0d8e05b900cc816c41caa046f023a8077401620bf700538001c019a05e900c7807041afa01b703be816b401fe08b280e0c070c038205bb02d6807c60c8e01df81d0833b2031f0f7d02cd816a40b32059f0369802e4016e05bd02d0813040d020a0f00674001e002205b506fc816dc057605af00b6835fc0c2e059702cc8166c11be0a85059d816a40b3e06d303068181c0c42061d030f803141c3a05bb06a6812d40f76018f0489813940efa067d06be8001c05d901dd82d2816a40b36059902cf83e740e3600cb02dd817a40c1a061d030f81eec1afa0d4b00db816b2038f02430008816d40b4a02bb00b6835fc0c2e059702cc8166c11be0a85059d816a40b3e06d304608396c015e01c704d780d34090203490067816e418ce0d6480edc16dc002205b502d280aec02da0d7f030b8166c0b52059902cf81b4c040e0205010483eec0b7200af00e3808b40c0e062b0065816b403ea0de3047e816c4139a05b280e3c35fc0b4a00af0008816d404720243038d8032c0bd2061d030f835f40396094d00f4806741e05019f8076816bc002205b5002a816dc02da0d7f030b8165c0b32059b046f82a14167605a902cf81b4c0db60dd7000b8000c0032000903c28325c0b420be10474819e40cea0647078b816b40c560a290588808d40472024300c68067c04120fbb0427806a6131205b280cfc1a041afe0be106eb8166c0b52059902cf81b4c033e01a704ad80b6c0b4608ff02d24069e002205b502cd816a40b32059f0369835fc0a5e093b0368812040b66080302dc4067e1afe0be106eb8065c0a5e0c7501ba83902032f0d7f073f8256c06e605a280c6c08d40c6606170103815440a720be5053a8157c1c3500ed82d7800440b6a005502db805b40b2e059902cd8237c150a0b3b02d48167c0da60d7f02d58081c01da06db00018006400120785064b8168417c208e9033c8191c1e2e05ad045b82cfc1a4200bd00d580ddc0b7100ed802a816dc1afe05ab0103836c40b5e001102da805b40c2e059702cc8166c11be0a85059d816a40b3e06d3072980cbc065a05a5015d822dc046a023b011f8090c1e7e05b1005e8191c01da060d02ff818840c3a061f02dd806340b420009000780bb41afa0683049781794129a0071075081d3412b60d4b03268066400a2068f07bb406360b560db102cb816640b3608df0542816bc1676001102da816a40b3e06d306bf81a04019e02ed0003800241ef60d7d02d981794039603010326807a41672077d05fb83a840a9e0183868581c6201db0d7f030b816ac1b6202070008816d40b4a02bb011a808e40c8e00ed011d8166c0b52059902cf81b4c11be0a8502cb8032c019a00af005882fdc1efa0ef1019080be405ea0f8f031a81e1c17c20c2f0072833b40b76062903d0817cc00fe05a1034081f3201db05a502cd816a40b32059f0369835fc0c020605000b8033405da06810341828840b4100bd82da805b41afe05ab0103836c404760f3f02d8808f4047205a5015d8185c0b3608df0542816640b2e05ad03158043411ba0f8f02dc80664035a05b304be8168c1c820a05004ec181418f9005582cb816640b3608df0542816bc1676001102da816a40b3e06d306bf81a1c1f3200cf0605801540b560db100b3802740db602ed058f8394c065e032d0195819f40cf205e102d68169401be0613005e803b410520ed30086816e409e60471025581f8c02ae02af0433821b4026a0145008a4055e0b36059902dd812c40f51010d82d2816d40b56016706d88166c11be0a8502cc8165c035602b506dd83d8c11b900ed8197816940656032d0008816d41ca605ab00b383e640d0e0d7f02de8217c03aa02a50076816e403560dbb06b7403b60b6a01d502d680a9410da05bb02d58059c1b62059b046f82a140b52059902cf8165c02ae04ff0769811ac08e20f2b06b0402f60b5a001102da816bc0b56016706d883e640d0e059b02d4816640b3e06d306bf83fb402ba015702de83b4c08d60471024380754054a0f2d04368358a013b001102da816bc00aa05ab00b3836c41afe059b02d4816640b3e06d303438033c17c20c0b031983e640b2e08df054282cec002e0007000c800240b42015107f683cbc01da032f019680cac05c2015507698082c03fa02030448820d40b7a05bb00ea80434175e05b30180802f406760371026282ce409b60c6503f78027411020ce706498127c0cfd009d819d8283c06d2009d00bbc1adc193900bd8310816d40b7a02a5030a8169c0b3a059702d182fdc124600bd041d80a34186e028902f3829fa021b05b50152816841816059b02cc8043401be01e702d6807d40d5e094f00ba8168c02d70b390326405560b4205ab0008816d41afe0db100b3805441fda0f2f030a82f841816063307cc81a1c0b3605a902cc8167c0da6015502d681abc02ba05bd07c180bfc067608b501b8820340c9a00f300b5805d61f4e00e38071816c202d705ab06d8835fc0b3608df0542816640b2e011503c783a5c02cb0979061c4057609e6081280aac16ac002205b506bf836c41fda0f2f060583e640d0e00df00aa816f409e605b502de820540b7602af0248812ac0d5e0f310436405560b560c0b006f835fc0c2a001102da8059c1b620be103198166c0b52059902cf81b4c11be0a8502cb80754054a0f83079580bfc02a9) (ReplayFast.packedGroup 2 0x5a5000380aec001e00ff04068390204430be106eb800240b42033501a0801c203b70d7f02db8185c002205b5045d822dc0b7602bb00db80a82038f059b02d4816640b3e06d306bf801cc18da0bf7036d806de065e05a48007c166c0b52059902cf81b4c0b5e00cf02cb8237c150a0b3b0633800440b6a05b700b6835fc0b420009002881b6c1ca6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a902cc8167c0da605af0067800440b6a005502db805b41afe061702cb8237c150a0b3b01da8319c060206f100ed808d40472023f0121808840db60e53019780cb40656) (ReplayFast.packedGroup 0 0x7872980cbc065a032b00034003e0b36))))
def a8 : List (Nat × Nat) := [(3,0xf006803381920b4050826412206e030815c06800f), (7,0x3601ae0d0067032416809904881b806800f), (42,0x1e20d8068033816809904881b806800f), (78,0xa603300d806102d813c09a03d), (94,0x17107003301900c005a0278132088038813c068020), (103,0x6802d0122088043013c06800f), (113,0x1a80b40248114068005), (118,0x3601a00ce06402d013c09904881b806800f), (127,0x2c014e06b83381920b404c824410006e02d8140068020), (134,0x7003201800b404f01e40d004f02680d0060020), (170,0x7883601a00c806002d013c09c04c824411c08c04381a009e034017008002200c), (171,0x1fe0f907983c41780b404f02700f8034), (174,0x7f83e41e20ec06802c015e070), (178,0x6c02e016809e04e026412c08a0440210030015), (181,0x36816e0b00578278138092047022810e02e), (186,0xec06d834016808c0248114068005), (187,0xf505d02d0166032), (193,0x94031815e096047022010e03801800a4048008), (198,0x17106c03241440a004c824411008703881340920290120044010005), (199,0x6c035c1a00c906202200b2047), (203,0x2500b905a02a013206801a00c0048008), (207,0x3601a00ce05a028013c09904881b806800f), (211,0x2c00d806482e01680af0548290140099048821c10005002780d0040011), (212,0x5801c00d605a02000c205002780d0040019), (219,0x1680a104c8244080034), (224,0xd50680324168091030817406801d), (225,0xb404f016808203f01a00bc03c01c), (227,0x2500d005b02d015009904882380d00340180098048005), (237,0x17007802d013209103701a00a0034), (238,0x14007c83981c80d506002d013c09c04001840ba03801a00c004000f), (239,0x3f41aa0d0066832411804c), (248,0x3f41aa0d0066832412204c), (272,0x4a01680a704381a009e03401800a402200f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf0450811f408f6046d023982c4c00aa0e35031682f44024a019b009783e9200ab05a507cc816a40b36059902cf816ec120a0d9b028382f2409560387064682e3200a305b906bf818541bae05ad0197800440b6a059b02d4816640b3e06d3046f82a140b2e0551029c8082c03560b2703ed816ec0b4605070120802ac1eb10005800780b440b3605a902cc8167c0da60055034380544000a05a5019781db40cf202f08002c003c00aa015106bf805340b42061102d5809ec18160f99034380b44002205b502cd816a40b32059f03698237c1fb60005036d8159415a202f102d6819f40cea00df01508024c1da602a90028831e40b61009382d683f6c106a075d0254816ec10be050f00df818b415ee09e28028c16ac1816059b02d4816640b3e06d30568816b401be0d7f05f0818cc1b62001102da80144023a099304a880a3c05f201ad0716401461afe059f00a48309405b500058008816d41fb6000f002a805441afe014d02d0818440b56027b060583e640d0e0db101688166c0b52059902cf81b4c065e032d019580a6400360017017080024000a009300288037c051e02930154804740cee0149015082bec0b6601990376807940b7a01bf0422816ea00a305ab0049816d41fb60d7f02d08184417c20c0b031983e641b62059b02cc8167c0b5a06af00fe80a8404060df9037b80f7c01ca03d703268178c055202ad02d982bec060203bb00a48014412ae009b042f825fa055b05ab06d8816d403320bad04a68179c1af902a982d5836c41afe059f00f9807dc0292070f06a34080e1afe05a103088302c0b560db102da8167c055201f300fb8052415f605b300cc8080c077e0bc08154c16d41fb60d7f02d0818441b62059f00f2807a4033205b3057d80c040776046100a48014412ae08bd004d816f410be0ac9056140a86057e02a506ee812aa040705b507ed835fc0c220be10396835b40b460bf700f58013403e6007680fec16b40d5e05b507ed8302c0b560db106bf8167c03ea00d700908052415f605b303878066401ca0bc101ee80efc1bf20d6d00f54024e0b6a0fdb06bf816840c220c0b07cc8169c0b3a0ed300fe8080c106a075d02dd816f410be02af03108278c163a01f5006c804cc04ea05b10376816cc15f6030101dd801441f56009302fc804ac0b5a06af02568263c096e078101d681f441bf2034500f483234053f04c506d5404ae01be01bf06cc81cc4025603d9067a40a660656032d0197800440b6a0fdb06bf816840c220f990343816ac0b3605a902cc8167c0da60b1f07b080bb40b5a067d02f0819d402e602930769820d4105205bb042f806fc0c5a085704f140a4e1afe0be10605818cc0b560db102cd8237c150a059902cf8165c051e011d03c780524184a019704d583a8405fe01648147c16ac02e60fdb06bf82f841816063306d88167c13c20115008881c3c0b6203bf00d6816cc15f6030100a48255c01ae099302de80be4129e097d02d1405461afe014d02d0818440b56027b05f08302c0d0e0db10168800440b6a059b02d4816640b3e06d302dc8082c0356015107ed80ad41b760285019780cac051e0b1f07b0816b402e60f63008840a3e0656032f06dd800440b6a02b507ed816ac03560d7f01058184417c20c0b06d880b440b3605a902cc8167c0da6001b017083f8c1fce0bc103b7801dc077e0809043440a160b720dbb0008816d4056a05ab00d5835fc04160c0b06d88166c0b52059902cf81b4c11be06db02b282b440b5a00df04a8825c405070261069483f7404a501518008816d40b5601ab06bf8082c1f32068706d88166c0b52059902cf81b4c0b4a032f04d681b6c0b5a001904a882c9c023a05bb03ff831a4069e019680a6c16ac04f60db10168800440b6a059b02d4816640b3e06d306bf8237c029a0fed02d28054404f3032f02b24053609260d7f02d5809ec17c20c0b02e183e640d0e02d10008816d40b3605a902cc8167c0da6059d02cb8096404e605bb0307819a40cfa06af017680bc40b5a0aad030a8005c0032032f006f806fc0e62015100fc804cc04f202af0310807a413c60d9903a0817ac029a008b030c8189c14c5027b87cc81a1c1b6202d10008816d40b3605a902cc8167c0da60d7f046f82a140b2e0b6703c28190c117e02ed017881684065e049302d280e6404b205bb0157809cc0c42060f033b81abc124205ad07be834cc037e073100998244204e704930343812ac090e0c72812cc1ab409fe04aa8126c16ac1b620d7f011a808ec00e205f1068b401560b560db1000780b44002205b502cd816a40b32059f0369835fc11be0a8502cb816dc0c2e020700bf8076c046a023b002a8088416ce078503218174c0ba20d1702f88196c00e102218121808ec0472023502d5800440b6a017f06bf8081c0c2e0db102cd816a40b32059f03698302c01ee06db04ba816c4033e0fd705cf816cc12a20f8f0180806b40645019f82cd816a40b32059f036981a0c0d0a02db02d2403de181605ab0008816d402fe0d7f01038185c1b62059b02d4816640b3e06d3072980cbc065605a5015d8052415f605b300cc83694129a00f703968390202930be1007680cdc06720bf7003b403b613f20070802ac16ac1b6202d10008816d40b3605a902cc8167c0da60d7f046f8033c02920c0b008a839f401be019902d6816cc15f60da301108350a001f001102da8166c0b52059902cf81b4c1afe08df05428165c0b5e0b3b002a816dc0c2e016d00678302c001e05ab0076836c4040e032b017d8076c0db60235011d80024044205a1038c823a401e6064707af80452001f059b02d4816640b3e06d302d78033c00aa05b702cb8237c150a0b3b0008816d4001e05b3000381b6c033e00090325819240b42024d0340823a40c82067903338191c1e2e0acd01af816b4070e0d2502d2409360b3605a902cc8167c0da605af006780154001e05b300038067c05f60597046f82a14167606db0008816d40b6e016d06bf8185c0de201db011a808840e31000780088001c0b69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68707cc819f405420fdb06bf8152c0a660561043583cec0fb603cf02de816e407320bf7023e811b410b6081f002ac319c0b65005187cc81a1c05a2001102da8166c0b52059902cf81b4c1afe08df05428165c0b4a032f04d681b6c177a05ad06eb8185400360017000c819f40cf206430322821ac0eda063503c3816f40b7203b1014e8014407aa) (ReplayFast.packedGroup 1 0x80e0c260f99023e811ec08ee02db02dc8035c1b760f9d038d816ec102e0e328072c166c0b52059902cf81b4c0db60dd70321818d40762064702d6800440b6a))))
def a9 : List (Nat × Nat) := [(2,0xd8068032016809904881b806800f), (3,0x78034019c0c905a0284132091037015c06800f), (7,0xd8068033816809904881b806800f), (40,0x3c41b00d00678324168099048810006800f), (42,0x6482d014c099047021c0ac034), (73,0x1f20f107603a01a00cf06602d01600ae038018409204402080d0060011), (114,0x1e20d8068033c1920c105a02801320910470234082034), (118,0x2500a8053828810e06801800a4048008), (123,0x2c01480a004a019e0c805a0284132091047021c0e2034), (149,0x17c0a603f019e08003f81f40d806603201840a004e026812408403c0110044018005), (164,0x2500b4053828810e06802080c0052008), (166,0x1e20d006783201680af04c824406800f), (168,0x1f00f1068033c1900b404c824406800f), (207,0x9403601680b1050026412208703400d0060008), (254,0x5041e20e0068033c1900b404c823811808804381a00a004e0260104068030), (257,0x7883a41b00d006783241800b4058028013208804382000c204101a00a4040008), (272,0x17106c034019e0c805a026412208e04381c409c034), (294,0x2e20c805a02a013208c04402140d005002300d0060026), (300,0x3f41f20f10770340160070), (313,0x7c83c41d80d006782bc122070), (316,0x57e07883081820a204c824812208a04401840a2049), (317,0x1e20d006782d0132091043012406800f), (321,0x14907c03c41c00b404001e40ea06803081600a004d02080e0068030), (322,0x1f00f1068033c1900b4050026412208e0438104068030), (327,0x2900f906c033c1900c005a026411c08804381a00c204d0220104068030), (329,0x1f20f106c033c1900c005a029013c09c04c8238110087034018409a04402080d006000c), (335,0xf906b835418c0b704b01fc0c205f), (336,0x3c41d80d006782d01600810380184082034)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe702dc8314c100d000f86bf82f84181606330121808ec06ea032f0341800440b6a059b02d4816640b3e06d306eb800640a5e0e1b018f81b441716063f02d9815341fae03f702a8816bc07a208030240816e2000b001102da8166c0b52059902cf81b4c1afe08df05428165c001e02d10002801440b6e06170011816940d0a032f04d681b6c05e205ad06eb80614003206790321818ac1e2e063503c3808b417c203b100c681bc4079e03d5034c8228417160c5d017c801740a5e0375070d40176046a0dd707488065c005e031c8011c35fc001e00050028816dc0c2e02d10008816d40b3605a902cc8167c0da602bb001181a14065e09ad036d80bc40b5a0dd702a5814cc0c860a2907dd818d4046a02da8011c003c000a005102db800440b6a02bb07ed835fc0c2e02d102cd816a40b32059f03698008c00ba0339031a80ec40de201c901a681a0c1b3e080906af8199c0b4601db011c81c6c1efa00bb071982d140b41034d86bf82f840b6e001102da80aec0c2e059b02d4816640b3e06d30039827e40682092d0633816840b4605b3034081ca41abe066700ed81f3c05220b1b02de40726046a01c881a0c35fc0b52059b02cc8167c13f2004d04968168a067b0db1023440ce600ba002300078001400a205b70008816d405760fdb01688166c0b52059902cf81b4c1afe08df05428165c0b820643005b8325c05da05b102e5817440d060469019c8081404120fbb0472816e40ed202d581d580b5206730617035c826bc039300d70418808c200bb059b02d4816640b3e06d3000780b44004606db019580cb4000a005102db800440b6a0d7f005782fdc014e037306dd816e41caa046f02408017402fe017902d68191c14a207290338819840cd605a100e480bac16ce086f01d1802e40fca0309019882554108204bb03f940cc60982085102768328205d7063301d880bfc12b20c3880e4c16840b5a0d7f0057836ec0b720e5502db83eec17ee032b0196800440b6a02bb030b80b440b3608df0542816a40b32059f02cb83df4018a085f005f801fc0982085103f981c940dc604ed02dd818a404620235005c818d40f0e0be10179817140f4100b982d68191c002205b502cd816a40b32059f0369820cc07460b7502d8401761b7605b90002835fc015e0e55023a811bc001e005102db83eec004602d102cd816a40b32059f03698076c04720243002e816f401720e33042f806f610220b66805cc166c0b52059902cf81b4c0db6032b0196816dc002205b5015d83f6c1afe061706a8803340b76060d030e8187c0f760ba706bb807a40d8e0df902d8812d4122609850272401760486023906dd816e41afe00af072a811bc00a205b707dd82fdc06e6059b02d4816640b3e06d3016881b6c0656032d0008816d405760fdb030b8130400ba0d510066816ec0c3a061f070e813b4174e0df9026e807a40dca0aa706bb836b200bb0243011a836ec0b72005102db835fc015e0fbb05fb80dcc0c2e02d102cd816a40b32059f03698237c150a05970062801740b620a6b02dd818a4016e063503c38282c05e605c502d0801fc17c207a0805bc190c13360832802ec17a41b7605b906bf802bc1caa04810237801440b6e0fbb05fb80dcc0b3605a902cc8167c0da602d1036d80cac065a001102da80aec0c2e08df05428165c00ba00b7017982a2400e100b786bf8166c11be0a8502cc8165c11b205cb03c2818cc076202ff061c80f54082a0320802ec00440b6a0fdb036383df41b7605b906bf82fdc06e600a702cd816a40b32059f03698237c150a059702f682f8400ba0787032181ca40b420c63005b8224c0b6601c900c9835f4037a01e48011c003c000a005102db800440b6a02bb07ed835fc0c2e02d102cd816a40b32059f03698237c150a059706eb80614002e02eb005782fdc1b760fbb02dc8076c1caa0235011c8090c090202f305b381e14019e064302e88000400e205a102f8817fc0d020833048880bc40b620f7d019680cac0d8e002302de81304154e049705768227c07e1002387ed8074401720d7702d982e9c12fa01bd001181e7a064705a1044981cbc1b7205b28179c35fc0b52059b02cc8167c0292092c8175c00440b6a000f0002801440b6e018506eb80aec1fb60d7f030b8166c11be0a8502cc8165c05d601db06fb808d40472071b006583df40bfe0077002d802140ba205a103c281cbc1c6502eb8156800440b6a059b02d4816640b3e06d306bf8081404120fbb0472816e4112e053503b480b760b6202d587c3816b2055b0dd70008816d41afe055102344014605a2001102da8166c0b52059902cf81b4c1afe0687002880394177a02ed019780cac1bae001b01548080c055a053907f280a62055b059b02d4816640b3e06d3040280ab416ce02b38393816b2055b059b02d4816640b3e06d305d98228405590203823e811ec040502ad8008816d41fb60d7f030983e640d0e059b02d4816640b3e06d3043e820141b9e05b305b3816c40e4e0193041b825241ba205b88154c02bc1b660299879d816e204070dd70008816d41fb60d7f030983e640d0e0efd07ce816ec0d5a0817015081c6c10be027301cc40396002205b507ed835fc0c260f9903438166c0b52059902cf81b4c11be0a8502cb819f40cf20647032181914054205ad031a82f84076200e5019780cac05c20203045480f54079e08c100578228408fa047b073f82c4c01ae0f9d038d816ec0f5a0f648101c039405c2032b0197816a40b32059b02cf8190c0c6a03b106bf82f840b2e08df054281e1c0c8e05ad03228184c1f3206870008816d40da60db1006f805cc053205b907f6836ec1282020b0101816841fce0809076440a6608ee083503ae838c40b7502038309816d41b760941010583f9c14e900e582d4816640b36059f0321818d407620597046f82a140f0e064702d6800440b6a068707cc819f4054205e106bf8184c0da606db06eb80394040603cf067d831cc0aa205390049808040b72052306dd8082c12dd020387ed8080c1afd) (ReplayFast.packedGroup 2 0xa4f01cf81604049605ab006f825ea049705bd06bf8185c0d06001102da8166c0b52059902cf81b4c07ee05af04858092c0b460809019b80f0c06a1024b86bf82f840152024b003b816cc00b60c668011c35fc17c20c0b03198099c06ea032f0008816d40b3605a902cc8167c0da607db070d8267c063e06d102d1830bc17ca0d9d031f816cc0b56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x67902f0819d40b5a062b01258230400d605c903ed8267c0da2012502d1836740b660f9f06a24092e18160291011d808d406ea032f0008816d4030e068306bf8008c0b06) (ReplayFast.packedGroup 0 0x4970597060580b1c001e02ef05be81bac1686))))
def a10 : List (Nat × Nat) := [(2,0x6c034016809904881b806800f), (7,0x5c41b00d106082d0152099048821c10006802800d002200f), (17,0xb883601820b4054827013209104382000d004d01a0060018008), (40,0x1e20d8068033c1920b404c824406800f), (46,0xb883601680a805002641280880340140068030012008002a011), (91,0xd50680324132091047022010a010), (92,0x7e03b019e0c905a02901380990488214098034), (114,0x7883601a00cf06482d01320910470234082034), (222,0xd006782d015e0910440218068010), (228,0x4a41e00c004001c40dc06802080e0060020), (257,0x1e20e9068033c1920c005a026412205002080e0068011), (293,0x5540bc05c42980d806883041700b405802a4140099048822811008704001c40d006102800d005200f), (332,0x1e20c905a01e0068018), (340,0xf106482d014209102080e4068029), (342,0x1920c005a026412207102480e0068011), (345,0x1d00d806783241680880428130090034), (362,0x1c00cc06483141800b404281c40c205502080e0068019), (366,0x7003501980c005a01c40c204402080e0068019), (373,0x36019e0cd06482e016e0b404f027013208a044021c090018), (377,0x128067832416e0b404c823810e06802080d0060008), (401,0x1f20cf05f02e016e0b405302640c205f01b00d005c00f), (408,0x1fe0fd07c83b01cc0d806783341840b805b82a814409e04e0248114078), (414,0xc005a02a01320710308124070034), (416,0x19e0c905a02a013208e04380d005e027), (422,0x128078034019e0c905a02a0132091047021c0dc06802080e0068010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bd02dc80dc40b46028d0769812bc13ee048d02448168410b606e50005802ec009a04df03c2812fc09860be1055f8234405c70303038c40a360b560db102cd8237c150a059902cb830540e9900d186bf802c40b6e06ad0008816d41fb606130202816ac07f605af0205816a40b3e01ab00d0806640b7205b102d980dc409fe04b502d180a34055e02a502de812fc09be0ed30251811ac08e2074d06a78294c01ae060d07be80342051b05b9025a816dc09fe06ad0008816d41fb60d7f0309816a40b3e028d038d8253c1c8e00bb02de8138409c605a10421827da051b05b906bf8184c0b560db10008816d401ae028d009081dbc1da604df025f816f404fb01d503fc40736002205b507ed835fc0c26040502d5836c4080205ad01fd816bc081605bb01578073401620f9d052b8035c024201ab03b7816e41da6028280e6c00440b6a040102d6816ec037e062d031080abc1fb60d7f0309810140b560db102cb816640b3608df054280fec0b5e0b3b020581a1c0b52059f03698051405be01cd006e83adc01be00e102d88325c0f0e07e502e88002c0cc605a107f680b8c14ae0849005782fdc1b7601f5013e80c8413c6074707be81c1c06c6035e8171c16d4033202e302d9407360b6a05ad02dd806fc055e0fdb02d5836c41afe059b046f82a140b320597004282ebc0b6601cd05b381e140ba605d1008b806840b6202f501714045e022e01f7042440b8e0b76062102da80abc1fb60d7f0309836c4035a01ab041f8168c17ee0a0501418035c1da606b880e6c16d40b5a01bf0316836c41afe0633060582f840bbe0b37066b8219c0b6201ad05df81e42028b001102da816b4037e062d015783f6c1b62059702cc8166c11be0a85059d816a40b3e06d306bf8073405de0017000182d640f0a0c9702d8818cc17c200df066b8051410cd01cd8008816d40b5a01bf0316836c40b3605a902cc8167c0da60d7f046f82a140b2e05e10321818d40f0e0be1006f82cdc19ae086702d88051617aa07908010c0014002205b502cd816a40b32059f0369835fc004205b701fd81004080a040b02d7816b40b56006f06058037c028a0679033a80b8c0c8a02df00e68184c1fb6008501bd811e4184a0c03060082e2411d6058302c582644050501cd8202816ac080205ad0341800440b6a059b02d4816640b3e06d302d281db406ea07ff02dc82f3c0b760b4b00df83eba028b05ab02d6801bc181600df06d88165c0b32059b046f82a14167606830008816d40b52059f0369835fc028a05a5019780dd40ffe02ef02dd800640a5e0baf0368816ca028b05ab02d6801bc181600df02ef835fc17c2063306d88165c0b32059b046f82a14167606830008816d40b52059f03698184c1fb60085079780dec08f205a1000480bbc065e032d0195805140416006d00e680a0c1e4605b105dc83eb415de0c29019040a0e0b6a05bb031683e22028b0d7f02d6816ac181600df0042811e406f605b507ed8184c0bbe0db10086807341e7e011502d880514132205bb0157821b2039b037b02d68302c0bbe0d7f05f0818cc0b6a01f7009a81e3c10ce05bb0791816c4126208230614402160c2605ab06d8816d40b7202b50105836ec0356097101418044200df0db102cb816640b3608df054282cec0d06001102da816a40b3e06d306bf82d9c0f0a064300018002c05de05a1019783cbc1fda05a48010c0014002205b502cd816a40b32059f0369835fc11be0a8502cb83e640c2e01870010816941fb602bb00378076c046a0239011d8021416ce078503218196c0b9605d302e883bac015e0dbb02dc8069c09020e5480d3c345c0b5500bf85d38166c0b3205eb06bb835f40b7a05e500e6813b4098206cb052481932013f0cc70045c0bdc0f81008587cc800440b6a000500c3801bc03b602670121808ec0472023500108169405760fdb06bf8185c0d06059b02d4816640b3e06d305f080b1c063e00bf038d8032c01160f7d03038375c05ce0149003b831d4010a05a302d08389c013e035f036e816f40cc6049702d78069c06f605b90403824240b660d3f04474069e0d06001102da8166c0b52059902cf81b4c0da201a7019cc3f5c0b6500bf87cc800440b6a018700ed80a44047205a5015d83f6c1afe061703418166c0b52059902cf81b4c17ee00a701b9836ec05fe0809063a816e40642032d019583674017e0d510066816ec0c1a061d030f829ac174e05bd06bb80a24050e070302638352c197205ad01e183e3c0b5500bf819b83df4122e04c102de8217c017e035f036e8197c0e55008b8163835fc17c2001102da816941fb6059b02d4816640b3e06d3046f82a140b2e071b006583df40bd20607030e8187c05a2008b0042802ec10be007702d18236406de080902d58245c07860ddf0260816e205a302c702e181a0c0b3605a902cc8167c0da6059702d0831ac066a02d0818fc0b1c1afe0be102e1800440b6a05a507ed81a0c0b3605a902cc8167c0da608df05428165c1182052f00578052400ee071b0065802141efa05e9030e8187c0b420c6b0168c0d7c15060667032e8179405de020981968266200df001102da800840b4a02bb07ed80014030e0d7f030b83e640b52059b02cc8167c0b2e02070102808241f76006d02d5816e40a5e051f01fb80ff406f605af02d6818ac045a0239012183e740e3600cb0367816ec0bd20605030e8187c0b620b110664812d41506063504f88170c0b7a00bf063540086002205b500028061c1afe061707cc81a0c0b3605a902cc8167c0da6032f01ba80b440c660c0b016380aac063e02070102808241f76006f02d5816e40a5e03fd060180bbc16fa05ad019382e1c0bc20675031580084115a022d06178190417cd031f819780aac002205b500028061c05a20f9901258076a0557001102da80aac0a5502d181ba80cbc0d06059b02d4816640b3e06d306bf82d9c198e0643017b80c740a5e051f01774092e04ce023d01ba80cbc002205b500c381a0c0b3605a902cc8167c0da60d7f046f82a140495) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b502d48167c0da60d7f006880c0c063e05b901a7c082c11aa08dc818fc35fc016205b70356816d41fb6061302d5836c40b3608df0542816640b2e0371027f80a340b460ed306bd812bc0b7a049102d08002c0176004d03c281c6c17c208c68181c35fc016205b703568184c0b560db102d78166c11be0a8502d4816640b3e0597015f80a94056a) (ReplayFast.packedGroup 1 0xc0e0b560db102cd8237c150a059902cb80d3a01a300050010816dc039a040502d5836c40b2e059902cd8237c150a03fb02d782cec080205ad020581a1c0022))))
def a11 : List (Nat × Nat) := [(16,0x6c02d015209904881b806800f), (55,0x1e20b40548264122086027812406800f), (66,0x3e01e20e006402d00a004d0220104068029), (69,0x6c02dc1400990440214030015), (79,0xd805b82d01520a004c822010c0850388140052018), (95,0x7e83e416e0b404f02700c205f01d00d003800f), (104,0x3601800b905a0264122070037010406800f), (139,0xe006402000c205c02c014009e0490230110040008), (162,0x3601980b805a02c014009904881f40a004f024810406800f), (211,0x14806402d0148099046022010a0680280118068008), (230,0x7e03c41b00d106002d0150099048810406800f), (260,0x3681740a104c824812208a), (293,0x2e20d806883041680a904c824410e08003881a006800f), (318,0x2fc10007f03e41e80e806c02000fe06e030813c082037), (321,0x7e03e41e20e807003601800b403c014009e04d01c00d0060020), (326,0xf906402e41680a804c81a00b00500278134068030), (341,0x2d014009904882040e2034), (360,0xbe05a02a413209104380e806802e00f007002000f), (369,0x31814c099047022010e017), (385,0x6403001680a803c81840b00500278134068029), (412,0xa403581900b4058028012208803401840a0034)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a081b5c16d405760fdb06bf8185c1f32059b046f82a140b32059f02cb80db416ce078502e8801c40be2083303f2816c40612036a81b6c05240e59036b82da827cc032606c702d98075c1279028981b8800440b6a05a5015d8061c1afe061707cc8166c0b52059902cf81b4c0b560db1010380cf403b600af0053808ec1de2032100c5816bc07ea05ad064f83e3c0b61018b82da835fc0b56020706d8808ec1de20239011a80dc40b4a0fdb030b816a40b36059902cf802f41e7e05b1017a818d40292072d00798044c022a019901d7816cc098a089301b283df40d1a09e30326816ec086e040f025a8105a0017003902d2800440b6a000500308061c1f32002102cd816a40b32059f0369835fc001605ab06d88081c067a01db05fb83e3411d5000b800580184002205b5001c8169405760fdb00028061c1afe061707cc8166c0b52059902cf81b4c07ee03fd02d7816b40c56022d011c804fc06e2018b005783eec113607dd02d8816cc0323019304f94062e1afe013f01b8816b41c1e05b502d283f6c12d6071b0065816ec0bd20605030e8187c09da0a6b058881c440b620d7d070e806e41c9900a18707816941fb600a70502825ac0e3605ff02dd8028419720ccb0039404fe0b5a05b502d283f6c0b4e05a902cf816740b460bf705028349c0e360605030f817a416220e3c8005c0184002205b5001c8169405760fdb00028061c1f32002106bf816f4001600b101b880cf40b4605ab04a78397404720ccb045b4002e000a00210030800e40b7a019102d7800440b6a05a5015d83f6c030e059b02d4816640b3e06d306bf8237c150a0597009f8062c0b5a068101fe8168410be05ab000583e040f0a00af03a882fda0323001102da8169405760fdb06bf8185c1f32059b02d4816640b3e06d301fb80fd40b5605ad06d88081c067a0c9f07c1802bc113605b080c5c0184002205b5001c8169405760fdb00028061c1afe061707cc800840b3605a902cc8167c0da608df05428165c1676013f02d680ff4168605ab06eb8000c040e0f8303c283a140ea1013f82da8169405760fdb06bf8185c1f32059b046f82a140b52059902cf8165c0c56022d06408321c0472018b00df8389c0b6205bb02d1812d41e5208c10057806b4033a09b102d5816cc098a09ce801cc00440b6a000500308061c1afe061707cc800840b3605a902cc8167c0da608df05428165c0d0a032f01bb80aac027e05ab01fb80ff41c1e05af02d682cec0c56022d011a808f4032208f902dd806fc028a05bd064081e0c00320039017783eec0bc206430433818d40f0e0be10473817241ed1014582cb816640b3608df054282cec0d0a014480c8c0cbc05560f9906bf8185c0c56022d013f8090c047203770342800440b6a0fdb01b480a240c4201bf063b838dc032205bd02d980dac1c320b6c8144c00440b6a0fdb019780aac1f320d7f030b808b405220243011c80ddc0d0a059b02d4816640b3e06d302dd8140c12ce0f7d01b5816f41a9a01d5064080a240d8e0df902d88260c096a09390375815f40e41036b81bb8259c1efa069306bf8185c1f320b7105b5816840b460bf700268281c13dd0369831580ddc1afe061707cc816d403ca01e70643806fc037201cf02de816ec0b6205b30278812fc1271013f803080cbc0556001102da80014030e0d7f030b83e640042059b02d4816640b3e06d3046f82a140b2e0db101038034403b60235011d804fc05b6078502e98044c1cae03cb072a404fe0b3605a902cc8167c0da6001102da80cbc01a20d7f0103836c40556068500c38185c1f3208df05428165c11f205bb009f816bc07ee03f505d58044c0b5a0363806f80d7e0ba60c96809fc0cbc0d0a08f902dd80ddc0b3605a902cc8167c0da608df05428165c1676013f02de80516149e0a65033c81684001202ee809fc165c0b32059b046f82a141676062902d48167c0da6001102da80cbc01a20d7f010380aac0d0a061707cc82cd40f06001900df82d0c0b590061801080014002205b502cd816a40b32059f03698237c150a059702db81a1c07f6040102028102c0b5e05ad02d582cec00c205a5019780344027e076d047c80ddc0cf205bb0177818b4037e0019000180024192e05a1066b82994052e05bc809fc166c0b52059902cf81b4c002205b502d581694065e00d106d88165c11be0a85059d816b40d0e0d7f02dc8082c11ba01f7008e80984026a014501ab816ec0c5a01bf06da80a9c03da0019009f80bbc06bb05e1009340d5e0b420d7f02dc8082c0b4a0a5d03ff821ec0eee037902de80d4e048e0c1680a2c35fc0b3608df0542816640b2e0611000581b640482078503ed8168a00c3000502db810140b560db10200816b407f605af020580084002205b506bf8166c11be0a8502cb80184028a0fed00428168401be000b064b405160b3605a902cc8167c0da6001102da816ac065e00d106bf8184c0b2e08df054282cec0b6e068701bb805140b76069301a98158c056a0bcd01778190c1f81035381bb816ec12ce069302db81ab40a1e05ad02da835fc0b52059f01a783b4c09b204af04c88135c0d4204e702d881acc096606e506ec816f4037206df035483934054a05a104628229c098e0b7a8068c16a40b36059902cf806b4035601a100cc816e40b620ded02d940186002205b507ed835fc0c26000502db810140b560db101fd816bc08160401034380084039a00d10030806ac0342019902dc816c40b6604ff04c8824e4098a04bf076980d461f0605bc8030c16dc0d5a05b507ed835fc0c2605ab02d68166c11be0a8502d48167c0b2e030302dc813fc069e0ed3026c812bc132204d702d881acc096600dd00dc81b7c0fc605a102de8217c001602a500ea8325c103605df0030833aa069f05b902da83f6c1afe061302d5836c40b5a059b046f82a140b320597046e807dc023a0135075080c7c054a05bd0535816c401ba01b9068340c7e0b2e05ab06d88166c11be0a8502cc8237403ee05b902da82f1c18f205b302d8812d41f41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x239002f81c6c019605e90302818740c3e0b1106be4017e002205b5000280184030e003902d280aec1f320d7f030b80084001602d7019680cac051203fd02d6818ac045a0243011a80fdc0b5e02df07ed8166c0b52059902cf81b4c11be0a8502cb802bc1f760e5501e180f1c06d605cb002f801940f0a0c97017f820340bbe05a10504801fc018a) (ReplayFast.packedGroup 1 0xbf02d70030800440b6a003902d280aec1fb6018706bf8185c1f320021014480fdc07fa05af02d6818ac045a))))
def a12 : List (Nat × Nat) := [(5,0xf906c02d014009904881b806800f), (28,0xf906c030416809904881b806800f), (47,0xf906c034416e0b4050827813809904881b806800f), (48,0x6c02d013209103801b806800f), (80,0x14009403e41ec0d806483001700b705a02a010006101b80d0060029), (104,0xc105a02801320880308164092034), (159,0x2800e0066030016c0b404001b00a004f01a00c005200f), (162,0x7f83e41820b805a0280122088027810006800f), (197,0x5c41f20e006c03201800b705a027813809904a8238110071028013c06c034), (200,0x3c01c008003881a00c205702a8134060020), (399,0x7e83c41c00c805c02dc16808003c01a00b00500278134068020), (423,0xfd07883801980c805c02d015009903c01a00b0050027810406800f), (424,0xfe06002d81680a8034018408203401800a4040008), (425,0x17807c01fc0f20680308124070037), (427,0x17807e83e01e20b40580280132061024810006802e), (430,0xa6033011a06c02e014009a04a), (431,0x554023803c014004), (433,0x155009a049023811401e00a), (436,0x5801f20e006082d013208003c01c40b00500278134068020), (438,0x2500c605b82d0144099047022010e06802080c0052008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb10058816dc040e017f07568076a016302c702d5836c403aa001102da8166c0b52059902cf81b4c1afe0f9901dd816c4075a05ad006e80f0c0416020d02dc8109c065205b30049c024c016205a481e1c16ac1b6202df01dfc047413c103ad834380eb20777059f02cc8166c0b5208df0369816ac002205b50163815940d0e0d7f0216810840b7205b3010583f5c059f011d016f40b1e0b56001102da8322c03aa059b02d4816640b3e06d306bf80cbc065605a5019e816dc0d0e02c702d8810b40b72020b016f83f9c08160da900a8816ba058f001102da816ac065e033d02db81a1c0b4a032b07298322c03aa059b02d4816640b3e06d306bf801e40b5a0b1f02008006c129205bb0163816e404160fe7016f40b1e0d5e02ce803cc16dc0d0e032f02d2800440b6a0e5302d5836c419160d7f00b9803741292008502dd8109c0d5a05b301da816bc07f6014d042280a8410be05bd0034c07441add000b8002800440b6a0d7f0005801e400d205b902168109c086a032902d8816cc0b5602070106816dc0d0e00c9072980cbc0b4a0bf7005380afc0b5a017301da816bc07f6014d03ae820d410be05bd02dd80a94163902bf82d2816dc0d0e043502d5810b40b62032900ea800440b6a059b02d4816640b3e06d3035782c7c08020cf7000d820a4106a02bf0267816ec163a0f7d042f80534141e00cf02d7403260b6e068700ea8166c0b52059902cf81b4c019205a5004980eb40b5900938008816d41fb6059f02cc8166c0b5208df0369816ac0b6e056503438075401ba02c701da816bc07f60c83013d8053411ee009281dac06e401ba06f501d7c07dc15dd02c78008816d41fb6059b02d4816640b3e06d3035681abc0dd60b5902dd403260b6e068702d580754002205b502cd816a40b32059f0369835fc0a1e0b4d02d680374016200af05fb803241f9e05af01fd82574130d00b182db8143c0b3e059902cd816a411be06d302d5800440b6a056503438075411f2073d02dd819ec0cf209870177816bc00320bae8005c001403aa001102da8166c0b52059902cf81b4c1afe00b1021a810ac084a05b902d8816cc192a0dbb06d9802ac001605a502d1808d40d0a0dc900c0816dc116e018505a3406060b4a068502dc80754002205b502cd816a40b32059f0369810140ffe0901036d816ec0b7a001905a7402c6000a01d50008816d40b3605a902cc8167c0da60d7f02d580b1c0d0e00b1072980cbc06560db3018a81694074a017300c08369a074b05b90213816cc085a05b107cc81a1c0b560db10008816d41916059b046f82a140b52059902cf8165c1f2601f704c680e940b7606af020080b3e09fe04a90461811c409a20ca68163c16ac1b62001102da800141916059b046f82a140b2e05b700bf8076c046a023b000580444022605b902e9810b401c700e3064b402c60b560db10008816d4000a0c8b00ea8166c0b52059902cf81b4c1afe08df05428165c0d0e05650163816c4059e05a506dd802c40b72042702d983e4c03ee03a501d6c191c080202f081d2c00440b6a0fdb02d5826340b7606ad07cc81a1c0b5a034f063c816bc07f602a08167c0b1c0b62059f02cc8166c0b5208df0369816ac002205b502b281a1c1b62000506458075406f20b4d02d682784002601f7008e816ec001606ad03ff816e41fb600c907d840b1e0b3e059902cd816a411be06d302d5800440b6a0565034380014085a042102dc816cc0016011d07eb4004e002205b502cd816a40b32059f036982d340b5a01bf03168237c0b56056506d88278401ba0013009a8078e0bc2012480eac0b3c1ccd00138343816ac1b620b4d05ed80bba0017001102da800141916059b02d4816640b3e06d306bf8237c192a0dbb06d9802ac016605a502d181a141b92000b02db81ffc120205bb02de800840b560db102b2801840032001307ad82d3400ff0bdb02d8401860b3e059902cd816a411be06d30008816d40b56056506d882a140b2e0b29079c816bc0b5a01d500df82c8411b900218008816d40b3605a902cc8167c0da608df021a823c4085605b302d882d940aca001b07de4002e0b4a001102da81a141b92000502cd816a40b32059f036983e64001608b700c2832fc1951000b87cc81694002205b50342837241916059b02d4816640b3e06d3046f82a140b2e023b000581e14192e02c706af821d405fe05b10192832c41b3a08ff032282df40b4202f105b182da20017023b0119800440b6a059b02d4816640b3e06d306bf8237c150a059702df8172c0ba605d103c3801c40c8605f106688069c1f6a0019000182d84134100058008816d40b3605a902cc8167c0da60d7f046f82a140b2e00050010801841f32061700c38002c0b7202b101028076c046a023b0133801fc0b4a0685019780154015600b302d18078c0fb603f705b381e140b5e0387832180dce0006036f859d80bba00ab032f02dc800440b6a059b02d4816640b3e06d306bf8237c150a0597006280fdc0b5e0b3b01b5823040b96078505f081f6c00e605a304fc8201c00a9036b82cd8237c150a0597073f81ae40bda0cfc816fc166c11be0a8502cb836c405af0a750144c33f40d71007f803083e64002205b500028061c1afe000b02dc8081403b6023b011a8185c00420dbb003f803160b560db103b7401fe00420061000583e64002205b500028061c1afe05b901028076c046a0267001c836ec1fb6024301588185c0b3605a902cc8167c0da608df05428165c07ee03fd02d7816b4167608030595816cc0b62006501da8017a00cb059b02d4816640b3e06d306bf8237c150a059705b381e140c86083302f883bda00bf0be104ff400e60b720dbb06bf80814002205b501588185c0b3605a902cc8167c0da608df05428165c0b460ea1066c8201c0b9605ab02d981e14076a030105f080b1c13fa07188005c00440b6a000500308061c1afe061707cc80084007205a5015d8002c17ee033d02d580fdc07fa05af02d6818ac045a0239009f4002e0016032b01968017c0009) (ReplayFast.packedGroup 3 0x34d819580c640b4a0fe7016f80dac17f608a88163c3e640d0e01d50008816d40b3605a902cc8167c0da6001b058f80bb40db605ad032280c6402e608768106c00140162043502dc8002c03aa001102da8166c0b52059902cf81b4c1afe08df05428165c0b6e02b1010280834116e023100c2805b4030e060302d781b6c1ca6032f02d280724069a0ef703c240836000a00b1021a816e41afe05b70102800440b6a02b10212816cc085605b10005807540b3605a902cc8167c0da608df05428165c046a026701b582b7c17f605cb02d181e1400be03c101d88001c0db500b18005800440b6a00050645835fc0b3608df05428165c0b56))
def a13 : List (Nat × Nat) := [(2,0x36016809904881b806800f), (5,0xb4054026412206e01c80d006000f), (9,0xf106403041680a004c824411c07d03401600aa034), (16,0xf106c83241700b705a028013209104001fc0fa07903400d003000f), (28,0xbc04a01f00b605a02a0132091038810406800f), (42,0x2f014809403e01b00d106082d015009904882000d005001c00d006000f), (47,0x2500c605b82d01500a204c823811008703400e0060029), (48,0xf106402d014009904882000fe07d0340160068010), (50,0x9403541920b4054026412208603400e0068030), (52,0xc0050826412208003f81840b0057028010407c038), (60,0xd906402d014209904881c00aa04d01c00d006000f), (63,0x1a80cc06402d00fa06802c00d0022008), (73,0xf907403201700b4050026412207002b815409a04401a00c001e008), (88,0xc805a02a013209103700d006000f), (98,0xa404a01900b4054026412206802800e0068030), (100,0x7c83a01900b805a0280132091038015c0aa03901a00c001e008), (113,0x2aa035016804902280d0014006), (192,0x3e01e20c905c02dc1680a004c82440d005702a810006800f), (234,0xb4048823c06800f), (241,0xa6033011a06c02e014009a044), (262,0xf005a02a013209103700d006000f), (324,0xaa812805401a00700290078028010004), (351,0x3e41d00d9066830016e0b404c82440e003601a00c004000f), (355,0x3e01e20d906802d013209102880e006800f), (359,0x2920b405401a009203801a00c005200f), (363,0x15502500a80340124070030014803c014008), (367,0x2500b405401a009203801a00c005200f), (422,0xe006c83001680a8050827013209204881e40e006803081600a003801a00c005200f), (437,0x2500b405401a007003401800a401e008), (439,0x15501600a00488230114088027804001e00a), (441,0x15501600a00488230114088027803c014007), (451,0x15501600a00488228110085027803c014007), (466,0x7883641900b805a02a013c09904881e00d005002080d004000f), (470,0x1e20cd050024411c088), (471,0x161064015c0aa0500278124088008), (474,0x38019006102b81540a004f0268124040008), (479,0x9483200d006102a8134092008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59b02d4816640b3e06d306bf8237c0b560db100d5815940416000b005a802ac01660dbb02d1816941b92090103ff80d340b7a05bb02d88032400c1000b82dc835fc0b56020b02cf816640b3605a9046f81b4c002205b502b2806ac1b6201d501d6816b4150a059700058037401c200df02d88325c0f0e05d302e88235c00c701130010c04740d71000b82dc835fc0b56020b02cf816640b3605a9046f81b4c002205b502b2806ac1b6201d501d6816b4000e0687004283bb40b4a011d009a80b7c06ea03c08003c00141922068700ea800440b6a059b02d4816640b3e06d306bf8237c150a059702fd817f40c2a0611030982c7c0b4205a502d680cbc0db60b29017781014081605af033c8190c138e05ab00a081db416a2078702d1803440b7205bd006f802ac0416029d07898098c0251000580ea800440b6a059b02d4816640b3e06d306bf8237c150a059700028322c000e060b030b818540c22061302db82c7c0b4205a502d680cbc0db602ef02028102c0cf2064302d581db411fe0b5103c3836c40b7205a302de8037c0416013a8003c00440b6a000506458166c0b52059902cf81b4c1afe08df05428165c0016001b02db8001c0042042d0213810d40b6205b302d5832f41b620207003140086000e002100028002c003605b70341800440b6a0c8b02cd816a40b32059f0369835fc11be0a8502cb816e4040a007b02d5832f41b6201db011d83f5c1dda0e7d02d98174c084200e2803dc16dc1afe05b9010280aac0d06001102da8322c0b3605a902cc8167c0da6042b0212833040b6205b300ed828fc047202430133816ec10ca025303de834a4198a05bd02d283f6c13e6006d87718079415fe05ac8003c0084000a000b000d816dc0d06001102da8322c03aa059b02d4816640b3e06d306bf8394c065e032b018a80c640622030d02d283eec057601c900358016c0b56042b0212816c40b6609f302d680ff4134a0b190003818d41bae014904074016e0b7205b702d2800440b6a02bb00e4835fc1b62017f00ed829a40472026704a681c6c1dd602530720838fc1efa005b05e9401ae0b6a05a5015d8322c0b3608df05428165c085a0427021a816c40b6605ab06d8805fc1ec60f928010c00140016001b02db800440b6a0c8b06bf8166c11be0a8502cb801b400d6002106d9816e4085a0427021a816c40b6605ab00bf8018a0043000b06bf801ac00da0005000d816dc002205b506458166c0b52059902cf81b4c11be0a8502cb80084085a0427021a816c40b6605ab065e8018e1f26023b00ed40086000a000b000d816dc05560d7f0031801b400f606830008816d40b3605a902cc8167c0da605b906dd802ac0b4a05a30010810ac084a0cc102d8816cc19620b5f047f801be073e0a4f066280e141b85002186bf802ac0b4600b30005801ac00da007b00028006c0b6e001102da8322c0b3605a902cc8167c0da608df05428165c0b560cbd00ed808ec1de20eed073e8250c0ba600e2800dc1a0c002205b50645807540b3605a902cc8167c0da60d7f046f8006c00f6006d0035801bc012605b906dd802ac016605a503ff8168c0b760dc90480816f4004205ab0009801840aca05b10064c00641eb500938037835fc0036006b003d83e6408f2042d0213810d40b6200c902d9401be1afe001b0035801b41f32001102da8322c1ca6032f06d9816940b720bf7005380aa408f2042d021380afc0b5605b102d9816b4037209e100b9807dc076a01e504c6816bc054a0d70800dc3e640d0601d502cd816a40b32059f0369801bc0816001b016382c7c0db6007902d6401be1f3201d502cd816a40b32059f0369835fc00de03ad02d68083406f6047902168109c086a0f2702d8816cc0b5600dd0049408360b3605a902cc8167c0da601d5003780eb40b5a06830008816d419160d7f046f82a140b2e05b9016c816ac0416020d01ba80d340b62042102d983f5c026a0b0901e0c16ac0b3605a902cc8167c0da603ad02d6800440b6a0d7f004281ffc0b76062d00df81cc4024a03bb82f080bba069b05b906bf816ac0416059b02d4816640b3e06d301d6816b4002200dd0009802141ecd02d98037800440b6a0c8b02158109408f605b101a6816ca041b001102da816941fb605b902d68166c0b52059902cf81b4c1afe08df05428165c116205b1021582c240109006f87cc800441afe032f02d28083407f604010202816bc0b5a05ab0037801e418160245806f80212041b0319019580cb4065e001102da8394c1f32068300ea8166c0b52059902cf81b4c1afe08df05428165c041a0b1f0176822940b5a064306d881e1c01be007902dc8082c048900798216810d400f205b08122c16b40b4a05b5064580ad4155e0f6302d8810ac1dd9020d819781694002205b5072981a0c19160d7f06eb80b84048a0559015a808341fc602d902d8810ac084205ab00a8839f4183a05b2816cc0cbc0b4a0dd70341800440b6a0c8b072980b84048a02b507f1808341afe055907cc825240b7606ad016c8109408f605b30414829540b7902d986bf816ac02a20f3502d7409160b4a0f9902da8322c0b720f25021683c84129205b08106c11fc05c20dd70197816941f3206830008816d419160d7f02ac80ad40416024f016c816ac1052085f0212816f41ade00b180e8816ca0017001102da8001419160d7f0005802c4086a042b0212816e40b6205b3010681a1c1f3204050163807ac04160ed301a68394c065e032d018c81694049e08a9015a820a4095a0dd70170816f405b2024500e88214c0b41034d820283e640d0e01d50008816d40b3605a902cc8167c0da608df05428165c177a06db01d6819f40c86001902d681fdc0f0e01b9015b8039c17a20ef902dd8181c18d2094702d2407ae086a0405016383e640d0e042502d9810ac0b6205b90008816d4191601d502cd816a40b32059f0369835fc069a0bbd036d80eb40c860dd7000c816b40c6a036b00dc807cc03d606f506c5835b2069b001102da8322c1afe059b019780cb40699) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5102d780024012605a100d1806c4033600c101ac816c40b6605a501ca83222016b000b07cc800141922068702028166c0b52059902cf81b4c03aa0bbd033e812b408fa075702dc8001c1afe042b0212807ac0b6205b3005a802ac1b76018102d14024e17c20dd702da8167c0012014b02d08209c06b601f300764002e0b72068700ea800440b6a) (ReplayFast.packedGroup 1 0x26000e0005064883e640d0e001102da835fc0b72000b020282ef40db6067d03338190c1bae00190255812b40eae0635015b811f4016a))))
def a14 : List (Nat × Nat) := [(2,0x16809904881b806800f), (3,0x3c416809904880d006200f), (4,0x3e01e20c205a0288140099049024411c08a044013406800f), (13,0xf106c82d015209904880d006000f), (16,0x52415006801c00a404c008), (45,0x1f00f006002e01680a904f026412c09103701a00b004901c00d0060020), (49,0x32015006802c014009204601c00a404c008), (53,0xf907003641800b404f02640e206801c00d0060020), (54,0x2c014007f83f41e80e005a02000c205802a814009804101c00d0060020), (55,0x7e83c01820bc05c02dc1680b0057028013208003c81840ae05002000d0060026), (60,0x7c83641680a104c82440e004d01c00d006000f), (61,0xf807803641920b4054828013209103700e0068030), (88,0x1ac0b403f81840be034), (245,0x7883641920b4054026412206801c00d006000f), (290,0x7c03c41c00c805a014009a04902080d0052005), (477,0x2c0140091047022002000d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd030091c17c400e1011586d8835fc002205b502dc8001c0b5a0995011e816dc0c5600e3000480cbc0d0a000502cd816a40b32059f03698237c150a059702e98051c020a0785064b816bc17c20f9701fb8320c0b62042b00c64038e0012032f03428001c0b6e0d7f02dc80814002205b502cd816a40b32059f03698237c150a059702d5832a41b6201ab0071816b4132a023b077680d8c1cf900e38008816d40b7205ab00d5836c4001206850003816dc065e059b02d4816640b3e06d30654835fc040a02b1000280754135a0b4301fa800640b5e003980a58051c178900098003816dc1afe05b90102800440b6a02b1030b8001403aa059b02d4816640b3e06d3046f816941fb60dbb0004816ac1b62017f00d580cf414d20a8d00f28079c0d0605bb06fc8052c0b5e003902d68191c07ea0d43035882e3c1fc6054d0776400e60b5601ab02db805fc1b62020502cd8237c150a059704ca83efc04760c9702e9839f2001305b902d2836ec002205b507ed8001c0b6e0d7f010280ac40c2e000500048061c07ee03fd0534816bc0b5a021d000a826541bc200e302d0808d40472026702d8800e40e36006501c88202a001305b902d2836ec002205b507ed8001c0b6e0d7f010280ac40c2e000500ea8166c0b52059902cf81b4c0012016d000a8052c019e0a6902d08079c100601b300d5834fc0b660c67019a8020e067e0b0c8004c16e40b4a0dbb0008816d41fb6000702db835fc040a02b1030b8001403aa059b02d4816640b3e06d3046f82a140b2e05af000481a0c00a20a690546816ec01060dd702ab8038c0b5a0647035880bc4065a032b0596804340002008907e881e140e3605a3006b80bca021b05a1032e8328c068a035a8071c1a0c0b4a0dbb0008816d41fb6000702db80ac4000a059b02d4816640b3e06d306bf826541bc2023902d881c6c1a060f7d0044818d4122a05a08041c1a0c0b4a0dbb0008816d41fb6000702db80ac41afe06170002807540b3605a902cc8167c0da608df06a180bb40b5a064304ca818d40472071b006583df4011205e9030e8187c05a10051846f8061402f2001b86a1816b2001305af02dc816941b76001102da83f6c000e05b706bf808140562061700028166c0b52059902cf81b4c11be0a8502cb837dc0012017902d68191c0e5205a10043802240e3600d7003980dac0bda000b82e58325a0013059b02d4816640b3e06d300ea800440b6a000702db816e4056205a506dd835fc040a0df7036d80cf40b5e0fdb030b8237c150a05970534826c40b96078501d880024100a0b0d034d81a7c07de0afb02d98066c153d000986bf82f84065605a506dd800440b6a059b02d4816640b3e06d3064580c341fce09fd04074001e000a001102da835fc0d0e0f9906488001c00120e53019780cac0b4a000b02dc836cc008a008302d78054400a2001b00f580b1c1da6024f02564020e000e001102da800241ca6032f01958002c0b72004506bf836cc0b4a0005064883e640d0e01d502cd816a40b32059f0369804dc002a00cf02d082f8400f205ab0074816f41fe605bb0356812b40eae0ed3008d8005c024500798008816d41afe0db107f64011600220d7f01fd81004080a05af02d6816ac0416010c8005c0024065e05a50195800440b6a0e530003835fc00160ed3023b811e4008a03fb02008102c0b5e05ad0086801e4065203a4803cc0014008a03fb02d7800540b4200110200816b40012032f06bf8002c1da6032b02da8394c000e047700868102c0b560db10243811e40b4a032d064881a1c03aa059b02cc8073400f201a100cc816c40b6604b504af82fdc1f060ea102de8035c12520f9d03fd401e60b5a028d01a7401160016047702d58121c1afe0ed3000480cbc0b4a032b0196800440b6a0e530002832441f32068700ea8166c0b52059902cf81b4c04b204ab02dd819f40d5e02af0176816b415b6001702d8810b4008a05af000a80554019d00458002832440d0e0f99012c816ec00160487025581abc0b5a001102da811dc0b56059b02d4816640b3e06d300ea819f405da0009072980cbc0b4a02af056d816c4085a0017033b835fc1da6032b01968001c04f60c0b006f80a4a0017000b021a8101400a2004502d74002e1f3200050648800bc0b5a0009019781694000e06870008816d41afe05ab00b98002c0b5e03fb013d8053404b204ad060582f840b4205bb03078177c01be008300df818840e8201248017c1a1c1af1000b8002800540b42014b0008816d40b560167000480cbc0b4a0e530003832441f32068700ea835fc00160259025681ba4110205bb049081444068601bf031082fdc1075000b8002800540b420f2f00a3800440b6a05ab00b3835fc1e4e00090197816941ca60c9107cc81a1c001604af0288813fc0b7600e300e64002e0b420f2f000480cbc0b4a00070002832441f3201d506bf81ab41242076500e680d0c17ee00788004c001419220f99034380754002205b502cd816a40b32059f03698237c075a05ad00048002c0b560565006480fec0b5e014100a5800bc022a04af030781ab40dd605bb000b80064037e012700fc807a4115e02af006881692022b000900028166c0b52059902cf81b4c03aa0f9906488032407f605af000a816841e5e0147046f800440b6a000b02d5815941b6203ad02d68143c0a2204ff02d2816ec039a0fdb0071c06fc1916042d008b803740b61002f8004800140b3605a902cc8167c0da601d507cc83244019203fb02d7800540b420f2f00a38237c002205b50005816ac0aca0db101d6816b4000e068706bf82a140b2e0ed302538038c05de0017000c8000c0f0a0c97031982f8401be0115008e81e3c070200ed04ad8065c005e06dd02d18386c071a0e63026980e9201c705a102d5836c40b3608df0542816a40b32059f02cb8190c138e063503c38168c17c200df03b38256a019306870178802d60cfa00938384812aa00170687023b81014177a067d0256400260b3605a902cc8167c0da601d501d6800240b59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b706bf816e4040a001102da80ac40c2e01d5017780bc4001e00550120802cc1785011580ea8166c11be0a8502cc8165c0b7e0787032180bbc05e2000305b0403761afe001102da816e4000e05ad04ca808ec046a00e302db808140c2e059b02d4816640b3e06d3046f82a140b2e0db100d580454023200dd006f816c4192e078702e88190c1066) (ReplayFast.packedGroup 1 0x15605b60197000a81ddc073d000f8071810ac04ce023b011a8165c0b32059b046f82a140b52059f0369800240d0a032f008a81e14000e))))
def a15 : List (Nat × Nat) := [(3,0x1e20b404c824406800f), (4,0x3e01800b404c824406800f), (5,0x5540078028012004), (7,0x5c41f00d505a026412208c02800d001e008), (13,0x57e06782d015208e0440130068010), (23,0x1e20ee0740334122070), (28,0xe006402000de06803081600a004f024808001e008), (34,0x3c41a20c005a027813209103c80d0060020), (40,0xcf05a02a411c08803881840a2034), (42,0x9403601820bc05a02c01500a004c822010e06f034013c06c034018009001e008), (60,0xf807882d015e0990488124082034), (65,0x1f00f006c03401920c605782a014e08804381e40e2048), (73,0x3e41e20ee0760340160070), (90,0x3e41e20ee06802c011a070), (100,0xf907883b81a00a00488238110070), (110,0xf806602d0132091028012406800f), (113,0x3e01900b404c824406800f), (134,0x7e83b81d80bb05a02c015208e04600d005c029), (138,0xc905a02c014009104400d001e007), (145,0x9402a014a06801800a404c008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d301738005c0b5a09d3005e80066044205ae800bc35fc000a0557000180b8405ce0be100088001c0b6e0207030b80cac0b6a0e5301978002400d6017f06d881a0c0b4a02bb0196807540b36059902a98005c0b5e02210115822ec0c1e060702dd8032c165a00d700868021c00ed001786bf814bc000a0557000180b8405ce000702db800440b6a032f02d280aec040e06170729805fc14d2032b0004801ac06f606830196807540b3605a902cc8167c0da6001500a58085c0b4206c700f3807a40b7a033502d8806641bf2076502d982e3c14b2030106d0812fc123d00038003816dc000a01d50008816d40b3605a902cc8167c0da60d7f046f82a140b2e02ab006e801540b560207008c80064002e05ad0323800940d060557017880fd40b5e0015010b8000c0b4205bd03c2824540712039301c78169417ee0a15073d400960b3605a902cc8167c0da6001102da80754000e05b7006e801540b560db1000480094026e037701be811a2004b01190003816dc1afe059b02d4816640b3e06d30008816d403aa00dd002a816ac040e003902d88068402820c0b05f08009416fd0141800b816b4023200190003816dc1afe059b02d4816640b3e06d30008816d403aa00dd002a816ac040e02ab046f82a140b2e0b6703c280004196e0c2b02d0400e6002e0119000c8001c0b6e0d7f02cd816a40b32059f0369800440b6a01d5006e801540b56020706d880aac00120005021680bd40c6a014103428034400720b9e80a0c36c41afe05a50234823ac05fe0bf6809bc005c0b5a0119000c8001c0b6e0d7f02cd816a40b32059f0369800440b6a01d5006e801540b56020706d880aac00120617009b808ac1176060f02dd805040b62042d025a81124063a08ed02d2802bc08d101418003816dc1afe059b02d4816640b3e06d30008816d403aa00dd002a816ac040e061701558002402320019009b808ac0c060db1046f82a140b2e01a100a0816cc084e0327018280c040b46078504ad8051e0ba6072280a0c00440b6a059b02d4816640b3e06d300ea8001c0b6e00dd002a816ac0342001702d68046400320d7f0103836c40556061700028237c150a059705e383e4c0b5e011d0615804ee00e2008702d0404de0b560db102cd8237c150a0597011d83a4401ce0c8b009ac10b4084e013382d883e4c0b6500e782d5836c41afe0327018e83bc4006f00a902d14005e02320019000b8001c0b6e0d7f02cd816a40b32059f0369800440b6a01d5006e801540b56020706d880aac00120617046f82a140b2e0c9f04e98039c0b620233011a808ec1fae042d07c7816cc026602df03a680ba4006e0b5505ca81e120267037b061a40466000e05b706bf8166c0b52059902cf81b4c002205b500ea8037400aa05ab0103836c405560617000281b6c01c605ad02068327c13a605b1011a808ec1f1e00e705c983f5c0c6a05b3057d82d54068e0da28073c166c0b52059902cf81b4c002205b500ea8001c0b6e00dd002a816ac1afe020701558185c13a60db1064f816c41f1e00090216808d40d060685019e81d340b4a00af018e4038e03aa06db05a180fd40d0205af000a8168201bb018500c381b6a00ab0009021a8001c0b6e02ab06bf8185c000a01d502cd816a40b32059f03698237c150a0597002a8191c07fa0023036d80bc40b4a0dd7000c81a040d0605a1010d800040b5e078501d881bc4136200af047382fda00ab0009021a8001c0b6e02ab06bf8185c000a01d50008816d40b3605a902cc8167c0da608df05428165c0b5a0055034081684043605af01fb81b6c1bae000103c280ec40de209d3011a8067a00ab005502d2816b4001204350003816dc05560d7f030b800440b6a059b02d4816640b3e06d3046f82a140b2e011503c28325c17c200dd02d780fdc190603b106eb81bc413a6023500c680b6c09020804806ec16b40b2e059b046f82a140b52059902cf81b4c022a0c9702ef81e14002205b5002a816941fb6000702db818ac05560d7f030b80014002a014100a58085c0b4205bd006e80e3c027e023900fa804cc13a606c700f3804a4040e0c9b07dd816c4033a08a107bc40376000a001502d08001c0b6e021d06bf8165c0b32059b046f82a140b52059f0369804540f0a0be1002a816940b5a062b01558185c03aa0011048a81b7413ae080b04fc8375c17ee08c7009f401560012000702db8001403aa068501bb8015407ee05af010e800540167021702d0816f409ee09ea802ac16b40b2e059b046f82a140b52059902cf81b4c0d0a0115064b8177c0f0a000702db818ac001204350155835fc0c2e01d50008816d40db602f1000c819f4001e005504e98081c193608e507dd8213c114205b3002ec067416010055800c8375c1afe059702cc8166c11be0a8503c282f84192e05ad0004810d4000e05b701558185c000a001102da816a40b3e06d301218063403d20b3100594003e1f3e0f008004c001c0b6e01d50008816d40b3605a902cc8167c0da608df05428165c0012068501978038c022a078500118357c001d002381fe826b2001f059702cd8237c150a05a902cc8167c0da60009034280cbc01c60115064b816e4000e05b70002800440b6a0d7f02d6818ac132a023d02ef8003c0b92012905fd805041bd1000f82d68165c0b3608df0542816a40b32059f0369800240d0a032f007180454192e05df06bf800440b6a05b9000382654047a05b7031581e1417c20633010280ac40c2e0005000783e5c185e0129048e816c405f2014102dd810ac0b5e0ba101fb8320c0032005d02978008a001f00dd06bf800440b6a05b90003816b4132a024302cb8166c11be0a8502d4816640b3e06d3000481a14065e00e3008a8325c0f0a05b701588001403aa08a10073816c40856000f033c801540db603d5000c834fc076208270059c052c0b5d0055811a835fc0b2e059902cd8237c150a05a902cf81b4c0012068501978038c022a078505f08001c0b6e05b90102800440b6a02b1030b8001407ee024b02d78090400a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x500ea8166c0b52059902cf81b4c002e002502d780874002a014b010b816840d8e01e702de816c40332092902d98193406020da1001cc12fc14bd00258605816dc1afe020702d280aec0c2e08df06a1816b413a600df011d80a3a002f00110003816dc1afe0207030b8000c065605b5072980cbc0012006b02d280aec03aa059b02d4816640b3e) (ReplayFast.packedGroup 1 0x178003816dc002205b5000180cbc0b4a02bb06bf8081c0c2e0e5300bf829a406560009003581a0c065a))))
def a16 : List (Nat × Nat) := [(1,0x1680a004c824406800f), (4,0x1f00b404c824406800f), (7,0x7c83b01820b4030817409a034), (11,0x1900b4054826412208702480e006800f), (12,0xb883601a00c805a026412208e04381c409c034), (17,0x3341920c1050024411c088), (27,0x16c0b401c80d0052019), (28,0xff07c83781b60d806b835412c056), (46,0xe006602000d806102e015c0a004d022008003200c), (89,0xf907703041700b4058028011c071037813c06802e), (110,0x28012208e04401c40c2051), (113,0xcd05a028012208803780d002000f), (115,0x2900d806402e01680a004c82501100680308140072034), (153,0xaa814806b03501900b403401840b005002480d0014008), (154,0x15502900f906c832016809903401840b005002480d0014008), (157,0x9402d015c0a803781a0068030014809001e008), (163,0x12906401a00b0050024803c010007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8df054281e140b9605d302e88032c1c1e043502db8169405760e530002807541afe0321005780464019a05a1010d808640112000102d7816f40e3603f7006b809d4016e06b902d88326c1c89011986bf81694015e05b50331831540fca05b101d180b52019b008d034080754029a05af010e8270c0231001582cd816a40b32059f0369800440b6a000700048000c065e0017004382d9c0c860597046f82a140f0a05cb02e981744019605b702d280aec1ca6000500ea80c24061e030507dd816cc027e00cd02d780874002a00cf010b8168405ca05bd00a8c0e3c06b100cd82cd816a40b32059f036980044000e05b500018394c0b6e032f02d280aec010e0b67032180024002e0597046f82a140f0a05cb02e98174401960309018783eec060a05b3009f835fc0c2e000500ea80fdc029a05a10000822fc016e00cd0469405360d02008d024d82712027f0d7f02db8185c0b6a0663062a81f94019b05b101d18064c16f100a782cd816a40b32059f0369800440b6a000700048000c065e0017004382d9c0c860597046f82a140f0a05cb02e981744019605b702d280aec0656032d07298001403aa0d7f019e8396c06fa0bf7005383924079603c90067816bc019a0309046981f94117e02ed0331816840ae609c48066c392408ea046f01e5816dc1afe0207021a82d9c0c2e05b502d48166c0b32059f019080bd40b6201a1063f827cc0b7605ad04aa81b940d620ca703f982cb4099a036101b280d9c06860c628065c16dc0b4a02bb06bf8185c0b56020700bf80cf4049a037d005782fdc04560603003880474034e01130778818dc017f01af01904021e002e000702db800440b6a000301978169405760e530004800140b3605a902cc8167c0da60d7f0065816ac040e017f019e804fc06fa0bf7005380bfc010e05a1019d82034019a039101c7802fc0b7a01f5010b81bb41d9605ae8066c0cec10160893024d81254157d008786bf8000c065e05a50008816d4000e05b7000b8032c0b56033d005382fdc0012037d0103804fc1b620be1030b80014010e008900388035c017d00cb83198005c000e05b70008816d40006032f02d280aec0656032d072980024000a059b02d4816640b3e06d306bf810d41c1e00cb06d88081c02fe033d072d80df417ee0e49017f80534187202190044816f41aa20a6b02dd4032e0012043506bf82f84181600170003816dc002205b5000180cbc0b4a02bb019580cb41ca606170002807540b3605a902cc8167c0da600cb0665811bc027e014d010d80864010e008902d7816f407ee0151070e80334047200d704e9801cc038e05ad01be80baa02a3059b02d4816640b3e06d30004810d4000a000702db8032c029a021b02d780fdc076203d500ea8087c07e6001102da8000c065e05a5015d835fc0c2e08df05428165c1bf203db0598816b2029b0c0b000180cbc0b4a000702db80014002205b502cd816a40b32059f0369835fc0b42068106af8053417ee0a0b02d780874042e0d41040540536001204750237835fc199600170003816dc002205b5000180cbc0b4a02bb019580cb41ca6061700ea8166c0b52059902cf81b4c13620df702e482c640b5a062b04e9808e4047a082b07cb807740b61013f86bf82f84002e000702db800440b6a000301978169405760e53030b800140b3605a902cc8167c0da608df05428165c118200af04d5826c401ae0d5f038d81a041d3900cb8004810d41afe0be1000b8001c0b6e001102da8000c065e05a5015d8394c0c2e000502cd816a40b32059f03698237c150a0597072a82014118200af02d7805b4043a001500a58085c136205a102de8088c01960641019d8342c130200d7009f4032e0b420d7f000180cbc0b4a00af0003816dc002205b5015d8075418ce06dd02d980e4c033a0d6e800bc0024000a01d502cd816a40b32059f0369835fc0d06037b000b816ac086a0481072a81624019606350402816bc002a05a100a0c0cd417e500cb8003816dc002205b500048005c0b560481021a816640b36059f02d481b4c0d060d7f072a814bc109a05ad00bc8000c065e05a5005780c4c0c860cc9049b816c411420f86800bc002406f6000702db800440b6a000301978169405760e5306bf8185c000a059b02d4816640b3e06d3046f82a140b2e0db10103805fc017a001705fb8029c0196034b01a48050416ce078503218174c1a2e023b00fb8048413a6022b06098181c0b6200cd036383df40112014b0191816ba02830d7f006580d240006032f02d2800440b6a000700048394c017a0017005382fdc06f605b70002807540b3605a902cc8167c0da6080900a0816bc15820015010b8224c1a8205a080a0c35fc0006032f02d2800440b6a000700048394c017a001705fb80bfc019603490053802bc0b6e017f0103836c406f602bb030b800140b3605a902cc8167c0da60a97041e816cc03320113011d807dc024208bb03768079c017e05bb02de8074c09320137826082aa201970d7f000180cbc0b4a001102da8001c00120e53005e8005c014e0bf70057816dc02fe020706d880dec0d06000500ea8166c0b52059902cf81b4c019602ff019b8276c0cc6010d005f80484023205af054b820f40daa0112808cc0874002a0b98805fc000c065e000702db800440b6a017f0729816941afe020706a8816ec05fe02bb019580cb40012061700ea8166c0b52059902cf81b4c019a0607030e8187c045600bf011a808ec048601e7007b806bc0b5e018b0190404361efa008905f74032e1afe0003019781694002205b50003800241ca600bd000b82fdc0b6e017f0103836c406f602bb030b800140b3605a902cc8167c0da608df05428165c16ce078503218196c0ba60d170618808ec024205a101158022415a900bd86d8816dc05760d7f072b8015609020e48800bc001c0b6e001102da805fc1afe020706d88000c065e05a5015d8394c0c2e059b02d4816640b3e06d3046f82a140b2e001705b381e140c86065b02e9817441a2e0025808e804841dd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa8503c28172c0ba605d100658394c002a03130724811bc05ea05b102db83eec0c6e063901b88029c1c1e043502d280aec0656032d06bf8185c000a01d5010d80864000205af02de80fdc0f6e02ed02d9819c40cc2019304f9816b4066200b8800ac00540012037102cd816a40b32059f0369800440b6a0007000180cbc002e008705b38190c0b2e) (ReplayFast.packedGroup 0 0x57c001c0012000301978005c010e0b6703218165c11be))))
def a17 : List (Nat × Nat) := [(10,0x2dc16809904a024406800f), (11,0x1680a904c824406800f), (18,0x52418008003401040700300148098040008), (42,0x3e41920b405480d0040018), (67,0x168099048821c06800f), (83,0x168099048812406800f), (87,0x1c00c205b82d0144099049024411408803080d005e00f), (94,0x3e41e00c905a02a41320610248104068020), (95,0xb804c82581280880308164092018), (101,0x3e41e00c806002d0150099046022010a06102300d004c008), (102,0xb705a02bc15409103881bc06800f), (134,0x1680b0055029811c06f02080fc06800f), (140,0xe006483001680ab04c825011808804281c4068019), (155,0xff07e83e41dc0de05b817c08203f), (160,0x1dc0e805c02c015e0a9047022010e02e), (168,0x7f83b816e0b005782a811c02e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59902cf81b4c13a6022b02d6837ac1cf60b42800bc35fc0b46000900248169417ee0f990008816d40576059b02d4816640b3e06d306af839440436021d07ed82f841816061700008237c150a0597010383eec0b5608c1000b83df40e3600d7006a8342c027e06ef039a4005e0b32059b046f82a141afe05970460800440b6a05a507ed8302c000209d7048a81b740bb2052d000b8007a00930f9902cd816a40b32059f0369835fc0d0a032f00248081c1936020502d5816e406ee04350402816bc043a021b005940126065e02ab02cd816a40b32059f0369800440b6a068506af8302c1afe061707cc80124009a005302d0804fc0cce0005008c816bc173e03f704e9808ec0299011982d080874042e06dd01c4816f20093032f01558166c0b52059902cf81b4c002205b503428357c1afe0be106058185c1f320001008c801c41bae05d90636808d400fa0b0504e98007c0b760b9f00248086c042e016782d08055610f605bc8038c0cbc0556068506bf8185c1f32001102da8166c0b52059902cf81b4c05de06eb05a1817840b5a062b04e9808d4047a0071003981724015601250007816e20233032f01558166c0b52059902cf81b4c002205b503428357c18160d7f030b83e64023206db05a1816b413a6023b00a680fdc0b5e021d007d405360b560db100688052e01be0eec808cc0cbc0556059b02d4816640b3e06d30008816d40d0a0d5f06bf82f841816061707cc8237c150a059706eb817640aae054b007d816bc173e08f704e9808d4047a00770055816e411f205bb00df82474150e00df02d8816ac085a0b30807dc1a140436021702d0816f4011b0389048a400260002001102da8166c0b52059902cf81b4c1afe08df05428165c16ce078505fc8190c00120683004680cbc06ea0005006e8331c05de02f706eb814bc0fda0325049b80c741f7605b3029381534191603c50562816aa011b0b6700048196c0c860d7f02cd82fe40b2e0599046f82a140f0a061707cc8168c0002001102da816a40b3e06d302d283f6c05760bf7000a8375c030a0557029783eec15fa0fd10044816b4011a0c1302d5816c415ae06c7065b8069c188a055501fa8029e01f603ee8046c00440b6a000107cc835fc0c2e05a507ed80aec1bae052f07dd802240b5a05a1032d81a0c0c86059b02d4816640b3e06d304f280ab40b6203fd04d280e8c05e2031101e680cac0902034902dc80d6c0eca0d5d033282dca0113018502ee82a4c13a5001582d281a0c16ce064307cc800440b6a059b02d4816640b3e06d306bf80bbc05da0187000a8081c19360fbb02d58355c06260b1902d8824dc0b5a005582c283e1a002b001102da82d9c0c86068302cd816a40b32059f036980bb4030e02ef01958169405760fdb06bf8185c1f3208df02cb82bf4002a05ab06d8801540b5a0c1306a1816c4188e01a107b1401560576061704e983124046a0a36800ac1a0c0c86001102da8166c0b52059902cf81b4c13ca0b1902d8816b4100206cf002a816e200130b670321835fc0b360bf9030b83e640b46001102da816a40b32059f0369800240d02001502d280aec17ee033d02d5802241bee02ef017682c64065603f702d6816bc0c5609d3011a808e4047a0e6f00394022616ce0643000481a040b3605a902cc8167c0da6001102da800541afe05a505fb80cf40b56099d015d83f6c17f2061707cc8000411be0a8502cb8326c040a0fbb02dc82304086a001700438007c05de02ed018980c5c07ee011902d78086c0295008783008181410320074800bc169400fa00d50710400560012068105b38190c002205b502cd816a40b32059f0369835fc065e0005006e80bbc002a0207010283eec0b5605b9029980fdc06ee0a650691400561bae032f01558165c0b32059b046f82a140f0a0d7f030b83e64002205b502d48167c0da60015011a8047413a605ad01fe80fd40b5605af006882f62002b0dd7019780aac0d020d7f02cd82fe416ce061707cc8168c0002001102da816a40b32059f03698237c150a05a702ce8165c1d4206b900388090406f200a90301817fc0c0205ef02dc81c5404560fb30532816ec0466027f02d8816f403760271000f8084c041e0aab0136818bc04d6003f002182a0200130b670321835fc0b360bf9030b83e640002001102da816a40b32059f03698237c150a059702d08086c0b5e0007034280cbc000a0cd1015580bbc07ee03f506eb816ac0b5a0207006882d0413a60d33011a8048a000f05a102cd82fe40b2e0599046f82a140f0a061702d1816941fb602bb05fb802ec0006071b04608035c01b20fbb077b817d410b90005834280cbc05e10003830b8169405760e228000c00440b6a059b02d4816640b3e06d306bf8237c150a059700ea80014000e05b7030b8002400060e5301978169405760017004382d9c0f0a064302e58174c0ba200cb021a8029c002a0bf7004681684043600890000816bc0e3603f700fa8035c016e0ea102d88326c1f760227036780aca011b0d7f000180cbc0b4a001505fb8029c0012059b02d4816640b3e06d30008816d4000e0017004382d9c0c860597046f82a140f0a05cb02e98174401960e0f021a816dc05760e53030b8001403aa068100468267413620c9b07dd80c4c062e011900a5c04fc18be0d19035381f9a027f07cf05da816f2015f06a5062f400560b3605a902cc8167c0da6001102da8001c0012000301978005c010e0b6703218165c11be0a8503c28172c0ba605d10065816dc0b4a02bb0729835fc0c2e000500ea80054062602f507dd816c4015e05a1034082674027e05af00a58033c0d8e03fd01218274c0b59013f80028001c0b6e00af02d0803340cca066903408021c16ce0015017a816c40006031307dd818dc0c7200a702cd816a40b32059f0369800440b6a000901978005c0c860597046f82a140f0a05cb02e981744019605a5015d80cac065a0e5306bf8185c07ee07b702d98064c13e605ad05b9802e2015f059b02d4816640b3e06d30008802bc0b69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a902cc8167c0da600090008816d41abe0d7f02d1801240b4a0bf7015d8302c0c2e0f99000080874043602170728816f4002e011902d5836c4067a09150525815240bb2097704dd404660b3605a902cc8167c0da6001102da8357c0b4a02bb07ed83e6401660239038d83df413ae091506fb402ce002205b5015d83f6c1afe061707cc8166c0b52) (ReplayFast.packedGroup 1 0x2330d5f00248169405760fdb06bf8185c1f3209d3011a808e404760e27038d816f41efa00bb024c816840232091500624005e0b36))))
def a18 : List (Nat × Nat) := [(0,0xb404c824406800f), (1,0xc005b02d015c0a80388184068029013008001c008), (2,0x3401820990488238118088), (3,0x30016c0b405702a010c07103080d005200e), (4,0xb605a026412208e04301c40de034), (10,0xc005a02a413209104702180e203801b80d004c010), (11,0x2d81680b0050026412208e03881bc09e034), (36,0x1820b404c824411c08703881bc06e034), (42,0x1c00cc062830015209903881840aa04d02080e0052019), (56,0x3041680a804c824411c071034014006e0340130090020005), (67,0x30015008002080e0060029013008001a008), (68,0x3c0100071034018409a030010004401c008), (70,0xff07703041600af054824410e02e), (83,0xee06f034019e08e027012408e007), (87,0x1ee0b6054029c10c026), (89,0x2e00c905a02c014009904882380e20680280104070034), (125,0x1dc0c105a02a412208703881bc09e034), (140,0xcf05a02c0140099048823811008703881bc0d006102680e006e034), (159,0x1680b005782a814c08e03881bc06802e), (165,0x5201900b403401600a004d02480d0010005), (170,0x7e83041680af05001f8080034), (179,0x7e83041680a003f010006802e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d3034280cbc19a2076b06eb800a401520027066a814bc181a0797072c400a60012006702d780b340b4206850008816d400920b6703218166c0b52059902cf81b4c065e0cd103b5806841bae00a5010c816f40b2e08df054281e140b460d7f073a8062c0c2e0f99000083eec035a01b30055816e411f2071702dd800a4005608bb02d98238c084a024c8052c002400ce05af01668168404220215002482d9c0c86059702cc8166c11be0a8503c28168c1afe0e7500c58185c1f3200010008816d40b52059f03698173c014a06850197833440ed601a100d5802a40156070b07dd806b40b7208f902dd822ec046a02370537406ae0012006702d780b340b42001102da80004031605a306bf839d4009202150108802940d0a0b6703218166c0b52059902cf81b4c065e0cd103b5806840b2e08df054281e140b9e021902de80b4c1f3201b3066a814bc0a6e01ab01038326c040a05ab01e7810d40b7101b382d082d9c1afe061707cc8168c0b3608df0542816640b2e0fbb00d6823341ce6009b02fc818a4012a05bb01c5806c60d2601af827880e72035b0375066380bdc0fda0c8f0192406ae19a206170466839cc00fa01a983048095a0343018b06bf8185c1f3205a30008816d40b3608df0542816640b2e0fdb02a5814cc17ee00bb07dd839cc1dfa0a428052c165c0b32059b046f82a140f0a05cf02ea816841afe061702d18169c0b3a05a5000383f6c17ee00bb038d8035c01b600d900528028c10ba061b0318817d400ee01ff07dd81afc0afe0c5a8033c165c0b32059b046f82a140012004903c282d9c1f32001102da816a40b3e06d306bf8086c042e05a102de8035400ce0207064d808141f7605ab02dc810d4034200990080803f407fa03d102d9816b4075603a70530816c41f0e05a480d0c165c0b32059b046f82a140012004903c28168c00ce0fbb0013835fc1182020502dc8081c0b560f99064d8086c0b42021702de80354059206810008816d402da0b670321839d4031606170000816a40b3e06d303cc81e5c0f2a019902d880694165e019f019780ddc14c20b710532816cc0b760fdb03794067e0b4a0fdb07204066613ca08330089c17c400e90067810d81684042e05bd006a800440b6a016d00048012416ce064302cb816640b3608df054281e140b460d7f073a8062c1f3205a902cf81b4c00ce05ab06d8803c403260d1700898196c0c6e0c8b00d5806b4067a0e2d02dc4064e0c2e023b008e83f620317001102da80aec036e02aa8033c086c0b42021702de803540d020009002482d9c0c860d7f030b83e64002205b502cd816a40b32059f03698019c06660fcb02d2821ec0b760e81011a8099c029a037701ba816e41a1e006502d8405360b4a087b02dd8293c14ca067302dc8343c0287083302d8403560b460d7f05fb802ac015a05a50536816e200cf0009010d816840592021702de80874002205b500b68012416ce064306bf8185c1f32059b02cc8035400ce023500f983a0413a6022b02dd816b40c1e03a301fe833b4171e05b10225823ec024206c7036580dfc09e2013d80eb813aa00cf000900248086c0b4202c9006a81a04002205b500b682d9c0c86059702cc8166c11be0a8503c28168c1afe0e75030b83e64000205a902cf81b4c029a060302f88180404560833011e8090c0b6206c700908073c0286013d0197816cc00ce0a7906568272c024f01b900934019e00ce0375066381e4c05ee002703f64053600120049010d81684059200d50340800440b6a016d05b38190c0b2e059902cd8237c150a078502d1835fc1cea061707cc816a40b3e06d3003b83bdc17f608c104f2816c40242032f01ba8331c1f6a02f7018e404860b6a016d030b8169414d20e41008cc072c0d8d00d58340800440b6a016d05b38190c0b2e059902cd8237c150a078506bf8185c1f320239006b83a0413a6022b02dd816b40c1e060301d180ff41dee0b8f032d801ae194608fa8024c0b0c058a001786b38168200130d7f030b8168c0002001102da8166c11be0a8502cc8165c00120c0b05f0801240b4a0fdb015d82fdc002e0681034181684067a021b0026802ec0b5605af071181c6c07ee08c1006b83eec038d001786bf8168c0012004902d282fdc002205b5015d83f6c17c2061707cc8166c0b52059902cf81b4c11be0a8502cb8357c002e032d0195801ac043a021b010b839440b7a09290326817941c82023900fa8035c01aa0121008c8081c1f7605ab04608342c18ce01a8808cc085c0b7a059b02d4816640b3e06d30008816d41abe004902d280aec1fb60d7f030b83e6400020e8104e9808ac0b7605ad030481b2c02320e43058c404660b76004907cc800440b6a05a5015d8166c0b52059902cf81b4c1abe0d7f07288086c1fb6061702d5803141b620d53079f804fc0b62066506a5824fc0b720d2900d582a7200d70017019580cb40b3605a902cc8167c0da600090008816d41abe0d7f02d1801240b4a0bf7015d83f6c18160f9902d78046400d605ab06d880cf41fa205a1024d82454066a0f7d057d804fc0e3607e102d98197401aa012100cc81c3c0c9a0da5022d83dca00d705a30004801240b4a0d7f030b800440b6a0fdb02cd816a40b32059f03698357c1f3202bb000b816bc02320afd01958302c07ee03b100c0805cc00d600bd02c9816e407de01ab02c88079a00d705a302d2835fc0c2e05b507ed83e6405760afd05fb80f3c109e0c8b0035816cc129a05b900a68201a03030d7f02d282fdc002205b5015d83f6c0c2e0f9902cd816a40b32059f0369837bc13620b1902e4817140b5a062b04e9808e4047a0e41058a820aa02e70d7f02d282fdc0b6a0fdb02d181204069205b90633816cc0336080704a68053604be0e40808cc3e640b3605a902cc8167c0da60d7f01038326c1f7605ab018c82012002f0d7f02d180024009205a505fb83e640b3605a902cc8167c0da6001702d782e7c02320207064d808140b5605b9021a820120233059b02d4816640b3e06d30008804640b69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2902d28001c1fb60bf7005d81a0c0e360239006b8036c01b2085d02fc817d403420fbb04e9808ac00ee05ad00bf833440b9a05ab0051826940746031103db81c9c0b6604810124816e20343078504608009c0f31002980528002400ce05af01698012416ce064302cb816640b3608df054281e140b460d7f073a8185c0002001102da816a40b3e) (ReplayFast.packedGroup 1 0x4c185c1f3205a30000800440b6a059b02d4816640b3e06d3046f82a140b2e0009073a8012416ce078503218019c0b5e02d3016681684014a))))
def a19 : List (Nat × Nat) := [(4,0xb605a026412208003881bc068029), (11,0x19c0b405701c40de034), (36,0x2d012208f04381c40de034), (53,0x3f41d80dd06682c015e0a404f024811808a), (106,0x7f82d81680af04c8244072034), (137,0x9402a014a03801800a404c008), (140,0x16007002000c205b02a814009e020), (144,0xa003c01c00c005b02d013c08003881a00aa04f01c00d0052020), (147,0x14c06601b00c2055028013409400c), (158,0x10007f83e81dc0be03f01840be04f), (161,0xc905a029013208c04402140a8034), (166,0x17807f83241700b405802bc140099046022010a0680308100070034), (185,0x16007483801920c005b02d015209e04c823810e0800340140068030), (192,0x3241800b605a02c015009e04c824411c0710340140068005), (197,0x16809904882040e2034), (201,0x2920f004001c40d005001c00a404c008), (204,0x940354192099046022010a03801800a404c008), (207,0x5001800b605a027810006102d00d0060029), (208,0x155028208a043011806e029013006401c00a), (212,0x8803401600a0048823011006d02800c0040008), (214,0x30416c0b4054828013208f044021810a07102800dc052018), (215,0x7f83f41820be05e02c0140040), (216,0x3fc1fa0c105f02c0140040)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2707dd822dc047a023f00158236417f605ab03fe8272c0b5e01b702d682dbc029e05b30315816f403ae0129060581f24104205df02e480ddc06f204cb0092816e403c209088094c16640b3608df05428165c1afe002b046c816ac17f6000907cc8062c01b20159001383eec116e0235019781a140c2e05a302d48167c0da60b6702e08190c05de00470094816c41f660df10055816e20253059b02d4816640b3e06d3006c80cbc02b2002705b3817040d0a0d7f001582fec0c8602ef00238165c11be0a8503c2800241f32018b07dd822dc047e00010008816d411b205ab03fe816bc16de05bd04e5816b404ce0243011b808d40c2e05a3009480ddc06f205b901658068c1bc20b0307e5821ec1885012982cd816a40b32059f036980364065e0159001382d9c0b82068506bf800ac17f6064301778011c11be0a8502cb823640b56001102da8000400120f9900c583eec116e023f03fe806dc0b66042502d782dbc0b7a09cb02d6809fc04ce0617039b8316401aa0b7100a6816ec14720e7702dc400ae00120f9900c58036402b2002707dd822dc047e032f034280004002205b502cd816a40b32059f0369835fc030e002b01ba804a402fe01b702d9810940da207ed05b38071e05ee0cc68015c166c0b52059902cf81b4c002205b500c58002401b2032f00ac8061c1f32002707dd822dc046a068506bf8185c0b460001046f82a140b2e09a304ad809040bda0be102dc8325c0e2e043500158238a0253012906bf800040b46061700048009c1f760f9900c58036402b208b7011a808dc0366059b02d4816640b3e06d30008816d4065e01870148808fc0a8e01c705b38331c0c8601ad07dc80bdc000a03c5049b4071e06ea032f034280004002205b502cd816a40b32059f036981f240586033502d9806dc07ee0005053d819e40b7a06cd00dfc0744107101b7837c816ba03670cd302d04011e0b460d7f02cd8237c150a059902cb8011a0253059b02d4816640b3e06d30008816d403160009006c80cbc02b2018707cc8009c1f7608b7011a808cc1afe061702d18000411be0a8502cb80224003e05ad0300817640046095b0023c1e1c181601ac8013c036402b2032f03428002403160d7f030b83e640b46001102da8166c0b52059902cf81b4c11be0a8502cb823040152012900c38009c0a5e004700d5837ac1ce501ab8008816d4008e053902cc8166c11be0a8506bf8165c11820159019781a140316061707cc800040b52059f03698326c040a05b9047c816ec0c52022d01198090c003e074502ee816c4033f089902d64009e0b3605a902cc8167c0da6001102da8062c001200d901978056411be0a8506bf8165c1182018702d1804a40d0a061707cc8000402fe05af04e5816b40c56022d011f82dbc029e05bd00e7816cc004e0c9b0102829840b710027811a835fc0b4600a902cc8166c11be0a8502cb82304065e06850000816a40b3e06d304d180dd4149e06790177839d400ee05ed05f08325c004e079280c3c3e641afe05ab010380344030b0a03045b405fe1afe061707cc8166c0b52059902cf81b4c11be0a8502cb81dac0ffa0ca50321816ac0b5a07870103818ac02f300df067940566065e06850008816d40b3605a902cc8167c0da6018500ac404a6065e06850008816d40b3605a902cc8167c0da6053300948056602da01870641816ba02530d7f02c1802a40b32059b046f82a140b2e08c101978062c0c2e0f990008816d40b52059f0369804a40b560207006883ab4116d012986bf8160c0a6600a902cc8166c11be0a8502cb82304065e068500c58185c1f3200010008816d40b52059f036981ff4139605af02d6818ac045a0235011f8268c16de014f064d808140b7a01cf02dc829840b6500d9800483e640b4600010008816d40b3605a902cc8167c0da60d7f02d282fdc01b20207064d808141f7605ab02dc810d40252015900bc839d4009a0bf900298319c0b42080502d981a040b5e01cf06af8053a02f300d7011c816640b3608df0542835fc0b2e08c102d58062c0c2e0f990000800440b6a05a902cf81b4c03420be10402801d40b5e06830297805b4109a0eaf0116404a61afe00d90103816ac040a05b9021a816640b3608df05428165c1f7608c107cc8326c0b4a0bf70008816d41fb6000900c58185c0b46000102d48167c0da60e270515825ac140a05bd02d08181c0d0200db009081e14004e079301168061402f20efe8090c16940316001102da83f6c0b460a2b06bf8185c17ee096b05028389c0b7a00db02d081a040c0e05ab021a816640b3608df05428165c1182000907cc816a40b3e06d304028339405860d5f02d783874045a0df9011a8090c10920e2100d2837940b6100db82dd813b40b4206810303816ac086a001102da83f6c0012018b06bf8185c1f3205a302cd816a40b32059f0369839d417f200530402833941abe0c670682816bc1c3a022d02d9816c41bf206fa806cc35fc0b4a0bf70008816d41fb6000900c58185c1f3205a300008166c0b52059902cf81b4c002a0e75002682fe400a605a103408357c03b60239011f8389c0e3605bd07be81b74092e05af00a78072c03ae019f0052c0cac0fd50015800483e641afe061700c5800440b6a05a507ed82fdc039205a300008166c0b52059902cf81b4c11be0a8502cb8028c11b20bfb000a816ac18160be102e48171400e6068306af8076c046e0239011e83e6c1c4e0a05038d80b0c0b7a0607005d82c64149605ad0094820ac0656062300cf4028e0c2e01c907358019e04720eea800ac2d9c0c86059702cc8166c11be0a8503c2800241f320d7f030b8062c002205b502d283f6c17ee01c902d1816a40b3e06d3046c82fec0b5600670502817fc1dee09e502d8800540b4a05a306bf82fdc0316001102da83f6c0e3600bb02d083e64059a02c90090816ba00cf018b06bf8185c1f3200010008816d40b3605a902cc8167c0da60239006c822dc0462016d00c3817e40b5e07290014c21740b41000980c5800241afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86702dd40366065e000102cd816a40b32059f0369835fc11be0a8502cb80dd409020e550460814bc03660c85049d401de1afe0be101978166c11be0a8502cc8165c084a002b0039801dc06ea08c10368400ae0b460d7f073a839c2004f000900c5835fc0c2e0f990000800440b6a059b02d4816640b3e06d3046f82a140b2e00d9034280cbc02b2) (ReplayFast.packedGroup 1 0xef059f03698237c150a0597003b816cc1a8a00d904d1829e410c205c503fe8272c1cee05af02d6823e40253))))
def a20 : List (Nat × Nat) := [(4,0x2d816809904881c40de034), (10,0xc005b02d013209103881a0068026), (19,0x2d816809904881c408c034), (20,0x25c0b4057010406e03401800a805200e), (21,0xd706482d8168099048821c068027), (35,0xc105b02d01520a004c823c11007102800d0030004), (51,0xb884a018008003401040700300148098040008), (59,0x5e029812e09403241840c105b02d01600a004c824812208a04382000e206e034018407003701a00c0052005), (81,0x78030010007103701a00820380148098040008), (82,0x1bc0be04f8264122087), (108,0x4b82500f906483041680a904c824410e06e03400dc068030), (109,0x3fc1f20e805b02d013209103e01c409004101e80d005c027), (144,0x14007c83a01800b605a02641220870388120068019), (148,0x2980fc06602d00c204f026811006800c), (172,0x30416809904881c40a2034), (188,0xf006401c40dc06c034014009a04902300c0010005), (194,0x3c019008003881b80d0058028012408c008), (195,0x1900c105a028013208804001c40dc0610280118068008), (207,0x1d00d506482d01320910440130090034), (213,0x64830416809904881c40dc06902000d0032011), (217,0x9704a01680ae03701a006e03401800a401c008), (219,0x29c0ce05a01b80c2057028011806800e), (223,0x17e07f02000fe06e030815c07c037), (227,0x1680a9050026412a08604281c40a0029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9006980cb40632088a8069c00440b6a05a5015a83f6c1afe06130004816dc0b56040503438168c0002059b02d4816640b3e06d3046f82ca411ea06db03e183ce40b4202c106ed812b401760c91055b401d61afe05a302dc802ac001205b70202800440b6a08df02d48166c0b32059f0197831a41baa05bb0621838d40f8a016100b783d4a00a705b902d1816ac00e6042502d980924002205b500e7835fc17c20c0b0055800240b6e059b046f82a140b3205970769811cc08f6046d0029401ce1afe0be106058168c0b7200ab0004816dc0b5604050008816d40b3605a902cc8167c0da608df05428165c07aa03cf034c83b4c08f6046d003a8073c04920053803981694065e005300568097418da06b9046083ef2015b05b901248066c0b52059f06a280954054e029d0694816ec0b7a007b834982c3a00a7032f06bf8168c0156000902db810140d0e001102da8166c0b52059902cf81b4c11be0a8502cb839d4009a0053036d82ef40b420a7b038c8185414f2066702de80a2c053a07de8039c35fc0b4605b90055800240b6e05ab020281a1c002205b5030983f6c056a080701328097412a60073073a8046a00eb000902db811ec1afe0ed305f08168c0b7200ab0008816d40b66002b003a816940c260fdb015a801cc01ae094f038d816f4017600e902d0401d60b66002b0004816dc08f60d7f076981a6417c20c0b02d1816e40156001102da80cbc00ea007b02d08184400e6012f012e8343c0b6203a101d4816b4015305df0433401ee181604050008816d40b3605a902cc8167c0da60d7f047a833c417fe0c6d02d6804bc00ef08a10433401d6065e05b30180800ac001205b70236811ec1afe0ed302dc810140d0e05a30008816d40b3605a902cc8167c0da605bb03568141c0d2609030667822ac00e205bd01238207407d609630160819640db60bbd038c829741bae00d30630401c60d5a0b9b03e5800fe0d6a07e28016c165c0b32059b046f82a140b56002706bf8168c0b6e001502dc802ac0b6a05a902cf82d9c0f0a0bf902e7803f40b66042501ea80f3c0d3203ab01d180e9c1da6047b0236816b40b6206b900b0806e4034601f30097809740e7e0d0f009c816ec03da06ad028480a74056a090302de8169414ba04e903f182e6c09ce06b5020f4009e0772010103c2400560b56059b046f82a140b320597021a811dc079e009901dc81e120013001102da8166c0b52059902cf81b4c1afe0f99030b8062c0012002700168169417ee001501038326c040a0fbb02d5816e4086a005902d7805b4007e05b301db8355407a205ad031582284045a0f87011c816c402420dcc802cc0fdc076606f0801fc00541f76001102da806741afe020502dc83e64193602070016816941fb6002700c58166c11be0a8502cc8165c02da00fd00e781e1403ce01f50090400561afe002d02d282fdc002205b507ed8009c0012018b030b83e640b46059b02d4816640b3e06d3046f82a140b2e0015073a8175c009a0bf900298325c0b42068106af822dc15fa023901338389c12d60a05038d816f41efa06dd024b816bc006205ab001580ee40b66071906a280bec01b6017300c0400c601de0d3c8016c009c0012018b06bf8185c1f3205a30000800440b6a059b02d4816640b3e06d3046f82a140b2e0685019780564005a05ab06d88081c01a208b7011a808dc047601b307eb804440b66003102d68327c01be00e102d881e1c11ae06430500834ca006305ab06d88166c0b52059902cf81b4c1afe08df05428165c0c8e0c2b02d7803c401e60f3503c2816c417c202c304b080c040842095b038c814bc1801002d80ac80cbc004e000900c5835fc0c2e0f9902d1800040b3605a902cc8167c0da608df05428165c00620b6703c282fe40b8205cf002c822dc046a023700d9800b4007e05ad001180ff407460c2b0023816bc048200f10080816e4086a03d4801fc00241f32018b00ac8168c004e003105b38165c0b32059b046f82a140f0a0d7f05fc80164116e023502e780cbc0c2e00010008816d40b52059f0369801c40112003f035c83ee4086a007a801fc00440b6a0071000083e641afe061702d180024004e003105b38165c0b32059b046f82a140f0a0bf9002c8062c0b9e00890021800fc1f960159045b808d4005a023700d980a4404fe032f0342816a40b3e06d302d381674015600ad0385803540b7205bd021a823e41f7208b902dd8256c0bfe05ef06cc829fc01f20625065780a1a00e305a30018835fc0b360bf900138165c0b3208df054281e140b9e000905b3801641f32018b00ac822dc046a002d00008185c046e01b3011e8190c0b82032f0342800440b6a05a902cf81b4c0ffa09cb07da80bbc0b5e00470078803f413460ea104ad809040b6600ad006a817fc0c0205b90644822e40b7a08f902d8832bc0b7601b907e48247403120aaa8016c2d9c0c860159019781a1403160d7f030b83e64002205b502cd816a40b32059f0369802a4033206b902d88331c0a5e01a50016827cc1959005982e780564065e068500c5835fc0c2e0f9902cd816a40b32059f036983eec0152007103fe832b40b5e01010364835fc040a05b9021a83e64193602070321805640c2e001102da8166c0b52059902cf81b4c046a023d0121806640b620059003a8180c0c020af88038c3eec0a6601aa802cc35fc040a05b9021a83eec02b2032f03428062c002205b502cd816a40b32059f036983ee40a5e06cf0656400c602b2002700048062c1afe061707cc800440b6a059b02d4816640b3e06d3046f82a140b2e0633060582f840772005901038326c040a0fbb02dc82304086a080501e8826040b5e05ad03158177c1142022d03c4800b400620ee0802cc35fc17c20c0b00ac800240316061707cc8168c0b3605a902cc8167c0da608b7011a808dc00ee00a9002c802ac0b720435006c8238c18da063b0038401de00120f9900c580564116e0267011e808dc046a0c0b019781a141afe061702d1800440b6a059b02d48166400ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1102da8322c080a000102d28034c0c260fdb015a8375c073205a10026802ec1aea0e22800ac00240b6e05ab020281a1c0002001102da8166c0b52059902cf81b4c1afe08df05428165c002a05b90013800b4181600730645810ac084a05b102d98014c00ea05a5030983f6c056a00d306eb805bc0bb200d9854d8254a01a70d7f02d1816e40156) (ReplayFast.packedGroup 0 0xb60b7200ab02cd816a40b32059f0369816bc001205b7043e816cc0492))))
def a21 : List (Nat × Nat) := [(4,0x16c0b404c82440e2034), (10,0x5b02d0132091027812008e034), (19,0x15501920c7045013c08e00a), (22,0x7c03a01b20c906002d8168099048821c0aa04e02400dc068029), (24,0x1680a604c8238110087027812408e034), (31,0x7f83d41e20ef072034c1840a2), (41,0x3e01d20c605b02d0132091043813c090034), (44,0xd8067832412208803881a408e029), (56,0x3fc1fa0f107783981c80d806b83181840c105102580f8056), (57,0x3e01b00c605b02d0132091043813c090034), (58,0xf807403241820b605a026412205802b815409e034), (59,0x5301980c906282d00fa061027813406800c), (61,0x1fe0fd07a03c41cc0e4061030414407c), (84,0xa603300fa0610278134088005), (86,0x17807c03c41cc0e406082d00d006102b80e006e034), (108,0xe004001e40c2057028013c0600200088038018008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4cb01de811740842041d01f780c04059a0b6702d08190c0c220bf10197821ac14b60b29033b816b41a6609fa804dc00240b6e03fb000a836c40d0e05a30008816d40b3605a902cc8167c0da60d7f046f82a140b2e01070084804140216007d023b811ec0b7200ab004d80cbc16520615053c804bc04ba00ad02de821ac108a0a5b0307816ec0b5a0e350398402b60b72029d07894026e1afe05a30004816dc08ee05b90055811ec07f6001102da8166c0b52059902cf81b4c0b4a0203030983a841fd60b28803ec36c4001205b70008816d41afe007d02d28184c1fb6004d079d836bc0b0e03508026c00440b6a05a507ed835fc0c26000902db80fec0d0e05a30000816e400f202b504ec816840b7a004d005d820a41dea0aa50357816ec012b0db502d6401f6001205b701fd836c40b46001102da8166c0b52059902cf81b4c1afe08df05428165c065e0c69043982ca40b7605bd030a815440a720297079d800b60b7200ab0120809741e2500158004816dc0d0e05a30008816d40b3605a902cc8167c0da60d7f046f82a140b2e05ab0202800540b5e03b3001582d9c0f0a0bf902e78007c079e07b101e9821f4086a05b101d580e8c0b6605b902d680924015601b9001680cbc18d20dd50479816ec1de6017b0492818b404c606e68016c35fc0b4605ab021a816e4015605ad0004816dc080a06870000800440b6a059b02d4816640b3e06d3046f816940c260fdb015a80e64106e0e2300bd83444063208f2800fc16ac001205b70000800440b6a0d7f023b811ec0b72001f02d28184c1fb602b501cc8388a003f0d7f0004816dc1da605ab023d8168c08ee05b9005581ae404ba012f004d801f408da04730321810140d0e00010008816d40b3605a902cc8167c0da6032f0002802b411e602cd02d9818540b4207b701d580e8c074e0ef302d6816c402f601b906878007c024a05bb07e5817e4108a0a5d004a8030c0b79002b82d7800240b6e05ab020281a1c0b46059b02d4816640b3e06d306bf818cc181602c5001683b4c08ee0473023d811b40b7200ab0069816cc084a002b03db82bec18c2049301f980fbc0d2a045f006d81694065e09ad000282ca4173e0bff0333819141bae06150450825bc176e0855017c80d640a6207c6806dc10140d0e001102da8166c0b52059902cf81b4c1afe00e501cc82fec05d900d386bf8168c0b7200ab02d780b14001205b70343800440b6a059b02d4816640b3e06d3046f82a140b2e019b06b68034c0b4a061307ed80ad4100e0265012e8209c14f20d7302d64034e1afe05a302dc802ac001205b70008816d40b3605a902cc8167c0da608df05428165c065e00ad05948097419f1002d82d780b14181606330004816dc0b56040503438168c002205b502cd816a40b32059f0369835fc079e07b101e9821f4086a05b10075816cc0b7202490055800b4065e0c6906ea826b416520b9f02dd8317417fe01b90316805ec124a02630370400b61afe05a302d5810d40059) (ReplayFast.packedGroup 3 0x68702cd816a40b32059f03698237c150a059d02cb80cbc16520565030a829e408f2037502a5814bc015a07ff013280984050205bb0021c27ec1fae05b30644816c4177606ff0585806ec0e0a01d9002182baa01870d7f02d1802ac001205b70769816bc07f600150343800440b6a059b02d4816640b3e06d300f98035c01760479024381354018605bd006980cbc1652056303b683b5c01bf067b02554034e0b4a0fdb04a74030e0b6e03fb0343800440b6a08450247816ec0956067b0357816b41b6a033307ed80e6c0b4900bb812e8047401ae0d7f02d1802ac0b5e009b0004816dc07f600150343800440b6a059b02d4816640b3e06d30056816f4108a048f02dd80a9c1a1e025306a282fa40b62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb9d0609402ae001205b706bf83b4c002a0db102d1800440b6a029d0055816940c260fdb0750811e413b100ab8008816d4053a0d7f02d1802ac001205b707698026c002a) (ReplayFast.packedGroup 0 0x6bc2fa417760db50129811740b5a))))
def a22 : List (Nat × Nat) := [(10,0x2d8168099048812008e034), (15,0x3a419e0b605a026412208502400d004c008), (21,0xc605b02d01320910438138090034), (22,0x15501f00b4054022810007f034016006e03401800a4014008), (33,0x5f02c014807e03e01c00c806102e01680b00510280132092048822811008003f81f40f206803081600a004902380dc068029011006002200a), (38,0x7c03a019e0c005b02d01320910340160092034), (62,0x3a019e0c905b02d01320910340160092034), (74,0x2c00e006602d00fa0790308124068020), (77,0x67832416c0b404c824408e034), (85,0x9403a419e0b605a026412207f03c816008e034), (86,0x2f00f805a01fc0d006102c00e006e034), (93,0x9483e016c0b404c82440f206802c013808e034), (97,0x4a41d20b605a026412207902c013808e034), (105,0xa0030016807f03080dc068029), (107,0x2f016007f83e01dc0e006782d81680a904c822010007d03c81d40d006102c015809c04901c00d0052020), (109,0x7c03c41b00cf06482d015e0990488238082034), (111,0x4001e20ee06802f4160070)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2044 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2044 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2044 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2044 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 54, outRef (256+i.val) < 2044 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 310) : outRef (i) < 2044 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 310 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 310 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 310 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 310 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 310 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 310 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 310 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 310 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 310 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 310 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 310 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 310 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 310 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 310 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 310 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 310 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 310 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 310 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 310 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 310 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 310 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 310 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 310 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 310 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 310 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 310 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 310 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 310 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 310 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 310 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 310 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 60, newAt (1984+i.val) < 310 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2044) : newAt (i) < 310 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7146
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7146 < 310 := by omega
    have rr := routeEq (i-7146) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7146+(i-7146) by omega]
    change Replay.Sat f (wantedMask (i-7146))
    rw [ne]
    exact good _
