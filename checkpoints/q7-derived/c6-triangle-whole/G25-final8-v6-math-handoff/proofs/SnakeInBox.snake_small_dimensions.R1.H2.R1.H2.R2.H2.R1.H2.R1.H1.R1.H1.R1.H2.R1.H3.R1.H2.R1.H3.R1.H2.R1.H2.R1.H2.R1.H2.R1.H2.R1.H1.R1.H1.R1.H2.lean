import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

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



namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x37504171a0841f0eb03c01b703af1ce03b91b44dfa37ccdeb3780dd31a40df237a8dd21c0c70805fc70705f47051c10de937446931a3c68e039468d0cac4860dc049b0c3033d11e4de43774dd0373c54a05d04ef05c04ee13b0dce109c0e010ac42806d01b20568158051014605140cf else (if page < 2 then 0x21f8e1a385ce06378899d2728823209082b20b4934266ce163814dff37e0def376074f1d246f01bbc6f33850e093810df737b8de73784dd718c055d23e493d132c4d313288dd24c0e0d380cdfd37d85bc1e345b81e4c5b9171478b3808dfc37d4ded13806f913944f23804dfb37d0dec else 0x24d492424308ff22cc88d20f47cf1ebc7501c386f41a6064c176855f13e44d810dc4110f601bb061014e03b00bc36b4d423704cf63310d803714cac36f8c3330c8bf92ed4b1025d497625e897726d4e1f3878e1c3864e153840e0c3820df1378cddb3874e1b3860e0721cc87c21d087b)) else (if page < 4 then 0x1f7440d19e07da1f647d819dc650102c3e203840df391c8c4230c8c1230083f20f87eb1d7c7201c687101afc6be1af46b11aa869b1a6858513fc469118c4561150448111c2c70b182c50b002ad0aac2a00a7829027ec9f527b89e027789cb26f09a4268c99e2670991260894b251c93e else (if page < 5 then 0x388000d27d8cbe186089d1850dcb32e0cb735dcdc63244d5f3240dbf3700db736d4da735d0bcb3674d5c3678d91363cbae2ee0bb733fccfd33ecbb32b44a8f27189bf23a48e822ec8ba26684f713d44f610d84341548746154085e154474313206ea12fc80c13146e519ec40f19e8679 else 0x2614e3c1f40d0911d0bcf034c00c2cc05f82210b2638e83de238890422d088c222c7d41f4c7021c0465f198067519d894e20247781cd06c9269885925cc47309ec98a24748f0268002423509d627709f327b4e3938e0e3738d0e3338c8e3138c0e2f38b8e2c38a0e273898e253890e21))) else (if page < 9 then (if page < 7 then 0x17dc3fa03508370944900197466b069c12d04b0834083421e093024b1eec25e062c3ff2ca4bbf31a8d833324c892c34b323490948302cdaa3530bd13058ae23208cf036141ad31a0cea339cd232d8cd543558b492804ac93254cbd2818a0b1d38e4119c02d020e49fc138c6f232b44e2 else (if page < 8 then 0xf183ed0e94e401e5403c04f098300f83ee2708e422444939228c7581d64735202877921688d523c47361b2c972250885b000077a23589131a906a50604910245088706706ce048419e19708321bf84231bf473b349c6b806a8c112b08c8a2b10cb33408d2d3030d2c2f04a403634d3c else 0x19a08621a64b5926184b01bd81bf17ec65e1b343ba0c0c16519886611ee410221f482121c43f903886d504d09e626b42a60ad0298114850b11089ab196c25009cc5f60cd46660de486908a40ef082c12e05b09b226101a904f8e3d19683ef26603f822241321a501390b7c97104ec5af)) else (if page < 11 then (if page < 10 then 0x276c9aa1d5c58c257802e0e807ce1f346840adc63b19206402af03e03554ac5094c557101067d10303a90e4464718f89b307e03f5351c21314f403f076c0aa0b80475243c59314a864e193c5610e789c406a027622b06e104143ae133432c1a0c41920d41a2036870f09347d61f44860 else 0x36c80a93914d4a1bdc32a19fc0f221e07c60b3c75110c882a12b428b093cbc30478e3b1c24b0400e428a09bc2211ec8075020c8f708682121f4879209a8894074c1e307343b418202482184c931e2815c0840794130418e13004d605b466d199033604201ac23e03181d1c6d41d30822) else (if page < 12 then 0x19d001b2b5063f191064b19047d523247ba2588d6a209814f19b0c9701009ba00f4526224c41b10888b10418a27270c66706984cc26d053e03b470a19609681818cb932482041efc4f832f062e07a86fb19cce2a38a44de2f1cb5209902dd18e4d6430c40092874cfa32209be3688d8a else 0x26005a520786e60eb4372086c6d60e980c8031c271010408f12c402c124c2650c68aba276001604244250dd4ca6139054f17b82560970ce005e0d0f0b98333171800b2724ced059c87215784bd00dcb31017cd3000d89b1342853f11c40bf0618aca32507b618709c1274022d05c8045)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x237814c2fb8c23361cba22e40cdb3198b6e2fd0dcd3728cd13448c4f36c4d313730c52306cbea3120b8330f8a902e50caa32acd2f3568db623d0a922d04db83308b96330cc5d316c2c40a3c2b60a9c3010d78b9200889b6078422200e078f18e8638155893a0d7c9fa199466e27e49f8 else (if page < 15 then 0x2ad498b2414932251028723e81b906e894f0f38d7305340a02f74b7e0a085d31750dc931b8c7e2a98d7235c4c6f3538c2b2e74cf431c0cf534acdc82d6c0b80284d7b236c8f52a28d902ee4d67365827935f4d922d7cb5e2d80d892e8cd5d09f48da1eb0ccc3420ce23618d5e36acc5f else 0x245ccd8181cab22accd2130a04e62a1cc1c364ccda2a046ae10fca562964a242a60d8b2a385e42460964124873a2408b8a3194b722dfcba035409a921fcdb32888ca70d60d8c34882a431547c835f8d6c0c44a252ebc7821e04d662ce8c502d348b735d48e4060c0eb02e80bb3650db9)) else (if page < 18 then (if page < 17 then 0x9b06d218bcb8033a021f1e304c233acbb02b8cbdf173cba53190c632adc9930f54b8b2420dbb366861d249c9920300ab6366410434ecd261290d610cc8d9b36f0c271e945d0327c5ef234004a12d45b5297c4062d5862b2e5c44310e050c114c8cf05902ee0df41922464047090491a else 0x24949a824acd5202542322d406a81ac0d442ec426b2988ae41e441173178b4b33b8cf212d890917a03fd022889729cc3400a30da833cc0c1012cc9829d00b936e8a840260d452aa4b8932bcd1b3708c6924587a81ea409224b09280e048bf2904cd91b4c22a17949ae3588c7a2d9820c) else (if page < 19 then 0x2df4cdc1490a352858b482860b9829e044e2dc4a6b32b8d3534148ae33b0c6704f40492dbcb8528e4a601788d1629a828e3054ce134f859425acab02634cc63018d9f29dca7d337c98f1f000be01ac0a310545ce14f091b279c95d2840ab91d0490608a06161b7caab02583b50ed8cde else 0xf4895525b096d15302592df0d07136c0442f386212ab49952738d4f2ddc079192412517ac5cd14bc6a701b00972788a1a2de4c1307dc9200f509231bacb690f449210808b5128e850501185ae27949e427ac966300492636b8c192ad09f207c0c8026b01422130bd324b8d46255cb0e))) else (if page < 23 then (if page < 21 then 0xb9043c294ca121df086321901e734fcc1429748c6231c8cc23388be0bf03d32b1cd1411e8c2a311453329ecd3308c0ca9241cd1127c0245096062727bc5a4182cc5300c8653021483832800891ef474216a4545275c6d81edc09922487a7175cb9531287b1027409c2784a7e02f4283 else (if page < 22 then 0x203c22f07a485f00a84c92764a440e58397008008801880930df034d0da8a57125077f27dca63286c3601524029189008718784b812e833917803c71b40c3b09a460525ec1f30f6860401cc4b70170cf1023859e0e105f912ac325130c7c31f9808204fcc1f021805e18b4c3c08e0369 else 0x30086e31cf82bd0afc2951e7cc790b383b70d547ad2d3854e06e0bf60a108962d9445c112433e3170a7c1dd4c5a0d50be80894c620b0853b2dd06a02dcc59c0c7453a28204a50e7022c1e5c64316d8a1c0da049a19284d900743481cf4bc001f87be00c00652e081fd09e8a861ed002b)) else (if page < 25 then (if page < 24 then 0x11f49b0169c5f22254b88177ca301238a0e0e149d52e6c3611f2878016dc7a41e8c59725a43bf2d1074b13100843150a3411b8a942694cbf28e0787118845b2054a851e683c52290b781e885c31184a3e228045f290ca0f334ca5c149451b2f98be411805cc2f7806816f49ec088c6d9 else 0x179c7a00be833817b038b31645be0be0788017433f1dec2c30094bcc2f5cb6a26e0a3b18d87bc25e45d92f806a92fb46a219186331dd8a4d326c07a0e341e026ecaa5129c6e21f946dd14189b70c643300854600073c37a0c786da26e47c2135c365128820e07b036714e461f14c0542) else (if page < 26 then 0x237063d17042372d9c78418f07b31b80a8b1f0459b1664635166062509c841a1df478312a4b9e17a449616680cc01e0231122c13611740540148051015802609dc32035449740e6c44c096822707f035b07401ee18882b50ae00500cc47a11e3839a1cf01ed0f100610998c260d90270 else 0xe480ce82da01ecd1d1f1478926bc08c36d00531644324076031f0108a670c4c30e0bb05c414b03151274a682a549781cdc6372e7c74028cc5e3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x30dcc3730dc8030d482fb168cc37129064430dc56e08b43d618305460708ad8239c8c02b6c4440148a5b08b823010748f510d03f010c8ad330dca2107cc22f0f6800120c080c0a1c1c100c069a0aa44272bc05d92b106a62b189cc013467a1a602ca0ac46a410cc9f321688070000bce else (if page < 2 then 0x30dc03f30dcc3730dcc3730dcc370830c3730dcc3730dcc3730dcc3719f888730dcc3730dcc37149490130dc68430dc07c30dcc3730dcc372044c37071cc3730dcc3730dcc3730dcc3730dcc3730dc67f30dcc3730dcc3730dcc3730dcc3730dcc3730dcc372c28c3730dcc370be4c37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc372220c3730dc20830dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37)) else (if page < 4 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else (if page < 5 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37))) else (if page < 9 then (if page < 7 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else (if page < 8 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37)) else (if page < 11 then (if page < 10 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37) else (if page < 12 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else (if page < 15 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37)) else (if page < 18 then (if page < 17 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37) else (if page < 19 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37))) else (if page < 23 then (if page < 21 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else (if page < 22 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37)) else (if page < 25 then (if page < 24 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37) else (if page < 26 then 0x30dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37 else 0xc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc3730dcc37)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x26e1119b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016c405a029008f101880bc023c406202f014e202f0148047880c405e02dc405e02d008e202f01680a65e12d9784a65e11f9784665e111fc05e02b013cb42532d08fcb4223880bc05a02bd603b01780afb01780ac017ac07602d015f602d015802f580bc05a02bec05e02d015ca423f29088e701b80bc04f9c06e029013e701780a404f780a404e007dc05e029013e101080640238404201d00ce1010807c0238404201f00cc201f00c8046100f80740230807c03a0198f84763e1198f84463a111c205d0108076d80ec03600bb603b00f806fb00f806c0176c07601d00df601f00e806e321118403e01900bd701b805c00f5c06e01900bee01f00c805e680b402200db403a011006da01d006802ed008803401708064022009920190088026900c804401348064012007,0xa8a0a740a1009ac0948091b08ed08bf089208640837080a07f407de07c807b2079c076f07590743072d070006d206a50677064a061c05ef05d905c3059505670539050c04df04b104830455042703fa03cd03a0038a0374035e0348031a02ec02be029102630236022001f301c50197016a013c010f00e200b50088005a002d0000) else (if page < 2 then (0x1fc0fa07b01dde42e3790b0de425f7908cc081e40ee0698103f81e40efdc0ce05701bf903b815c06fe40ee06701bff03c81dc06ffc0f207702bff03c81dc0cf710b0dc425f71096dc42537108fdc4223f40e206d016ed035813405be40d2049014f10348124053e40e2069014d8429f6109bd8425f61094d8423f6108ed8423361088e102e8164043f40c205d00efd030817409b020790308167c8164092019f206102c806708164092019f206102c8127c81840b2057a784ee9e12fa784b69e129fe03f017807ff80fc06e02ffc06e02f00fff01f80ec05ff80ec05e01ffc07603700ffe03b01b80be7612f9d84b6761299d847e740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006bd80fc07601b9b84be6e12d9b84a66e11f,0x9510923090d08f708e108cb089c086d083f081107e307b5078707590743072d0717070106eb06d506a70679064b061d05ef05d905c305ad05970581056b0555053f051104e304b504860458042a03fc03ce03a0038a0374035e0348031a02ec02bf029102640237020a01f401de01c801b2014e00ea008600580042002c00160000) else (0x1ae057d502ae881473409b7e03fbd01edc80e6c40635e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e5402b220118d006c5802e240130e00785002ff83ec1ee0dfff07d83ac177fe0f907b839fc41da0e9058f883b419a0adf107683ac19bfa0f107683afc41d20c9054fc83c41d20e7fd06e836c13bc20dd06d8277e41b20c904cd082741360959d0488234117020790388186040fa071030c081f40f20618103f81c40c30207f03c81c6fe17dbf85e6fe171bf8586fe14fbf84eefe137bf84befe11fbf8466fe111be85e6fa171be8586fa12ff606b02d80eff81ec0d603bfa07b02d80efe81ec0d603b,0x7a1078c07770762074d07380723070e06f906e406cf06ba06a50690067b06660651063c0627061205fd05e805d305be05a90594057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201ec01d601c001aa0194017e01680152013c0126011000fa00e400ce00b8008a005c002e0000))) else (if page < 4 then (0xea033cc02b98097d019f2033ec06e033b40520259c047d00c8056e0138e017003ce017003f6a3abff033019007e0260123f01980c803e0130091f00cc06401e0098048cc06401cc098048e006402e80c004801d66032017404c02400eb301900b6026012006d980c8057013009002ecc05d02b009803a0165d02d815803a01b00b2d815c0ac01b00b8059f80c805401f0090028f806402a00f004801470032015006002400a2e816c0a801d00d80516c0ae05400d805c028b605602a006c02c0145702b015002e01600a33019009e026012003d6c09e04e00d803c01cfe06402600fc04800c5d02d813003a01b0062e815809801d00b0031740a804c00e8050018ba04f026007401e00c5b027813003600f00633015c09002600b8021900ae048012005c010ba057024007402e0085702b012002e01600433013c09002600780215c09e04800b803c010ba04e024007401c00856027012002c00e0042b8130090017006002101040ff81fff40fbf607bf903cfb81dfc40e3da06deb035f481a79c0cfca065e1030ee81776c0b7b2059,0xc7c0c680c550c420c2f0c1c0bfc0bdc0bc90baa0b980b770b570b3f0af60aad0a640a2809df0996094d090408bb0872082907e00797074e070506bc0673062a05e10598054f050604bd0474042b03e203990350030702be0275022c01e3019a0151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 5 then (0xbe85a755010c0840030012758400101f80ed07383301596004001840bc05c0280082fc07f03d01d80dc05e01f5800f207103081780b00500107e83e41ebf60eb055f683ac157da0eb065fd83b41d7ee0e7053fb839c18fd20e7053fb83a41cfd60e7eb072f38397ec1ba0dbdd06d832f641ae097f706c835f641ae0c7db06bed83575c1abe80bc05c02c8148094b904ad98256f4167720b3bb05b82ce741320958b043c38217e81e40ebdc0e7ec0d604bda06b025f7033811f4819c08fdc0d2067f605b00ddb025806ee816c037dc0ae017b205700bfd01e8077e80f405be80b403bf407a03bf407601df407602df203900cf901c80a790148067c80e406fc80dc033c80dc053d404be8057d012f2025,0x8800869082a080507c90772071b06b7069506730651062f060d05eb05c905a705850570055b05460524050204e004be049c04870472045d041403ff03ea03d503c0039e037c036703520331031d02fc02db02ba0299027802570236021501f401d301b20191017101500130011000ef00ce00ae008d006d004d0039002600130000) else (0x74037681a80cc064e046b19b02d80ae04701f00e006e032ff077039c1bc0da05f02e816f6981300188003e01c20dc06a03401900a004c4b807c03701800bc05400e003d540050018009b80bc050027413408c8003c81d80e806102f01700b00380105f010007d03a01b00b803cbc04e82681320910466ec357f203501980c805a02b01500440128643f306803280a004a8643f50680143f41e5831808de60e8c17803cf287420bc01e74437705c02c8070032e806ea0b805900e0065bb0d3415402add06960aa01569c323053029004c024d3014c0a401300934c1918290049a502900492608b60de02f6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a80144c224c83b80dd978c6a0ba01d70237683800c16a0afe09800c5a408e00772c38183900c9b68d620d402a6b03438330099d58e5a0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3b583f80fddac1f807cd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57f9d44c38b4433fc8797bb0d3f741a6e442fb,0xc7f0c400c280bc40b610b3c0acb0a670a3509ec096f091808cf08b7084807fc07ca07990768073706ec06a10670063f05f405b605850561052f04fd04cb049904670435040303d1039f037b0349031702e502b302740242020301de01b90194017c0164014c0134011c010400ec00d400bc00a4008c0074005c0045002e00170000)))) else (if page < 9 then (if page < 7 then (0x2000f207603a01840bc05802800e004118030815c06e02000c8052300370100064028011003de010007903b01d00b00389701b807c030017809801d6004001840bc05c02c01425006801c00c00520260124b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240045e010007903a01a00b00388f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b80dc03001780a804c00eb802000e206e03601400612e03700f806002f015003a20050018008002200e0064700b803c0100074034014dc05e02741340940467b03781b00d7063025a000e106f03701a00a08003841bc0dc06c0343f81e00ef075039815dec0ee074039c18c0a6ca055026811c08c045f602c015a0aa0520232000f907b03d01b00b8be02000fa07a0360173e81bc0dc06d83281350007f83e81ec0ee06f4001fa0fa07a03b0179f00d906b0350190098fc06e83681a80cc04e6802c012208e0460223b817c0b005782a814d0007883b81d80e80584001e20ee07603a01a12c03600c005a02a0064001c20de06c03401410007883b81d80d00584001e20ee07403401610007c83d01d00d805c70028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fb7817c0a004f825811d900a804c0240112084c6053025811c088043fc03a41cc0e406402a3f01da0ea0720330159980ac04e0234114084cc056027012008d04275638181f40da066016f40381c001f40e806b01d80c005a024b604800d80217804001f40f207603400e32015009804482181093a05d01e807c03b015006bab1c0c1c807903501a40530007883b81d80d0054ce817403e01d80e405401a,0x139a131d12c6126f121811c1116a111310bc1065100e0fb70f600f090eb20e5b0e040dad0d560cff0ca80c5f0c160bcc0b820b390af00aa70a5e0a1409ca0981093708ed08a4085b081207c9077f073506eb06a10657060d05c3057a053004e6049d0454040b03c20379033002e7029b0283022001f1019a015100fa00a100570000) else (if page < 8 then (0x17004001f40e206e02680c00235500272c03601340780300168090023cf8ddb7e04001fc0fa06e02f00ec05fd58e0655409701b80c803e01800bc05200e0025540248044014009ed46af03501980c9d58e0655409701b80c803e01800bc05a00e002702357804f811abc0e7da8e07ac40b405602a70235781e40c205a02cdf810007f039817807d7e416c0ae01b00bb1b02d815c0360175d305600b2fd82d806d7ec15c02ec6e0ba01d65f06401234483300997e015802cbf00a80146db07001836d83680b597017403ac680b601b63405700bb430320091ac41ac0d402b0152e882b015002c0145fa05602a00580289d01ac0b603e01e00ec017c08d5e05a02b0153811abc1ae05a02a5f010007d03d01e40b803c8e00f004001d00d00640192c02680f005e02d01500a63005801b808003e0190044700b803c00f807403200c94012407003001480980497804001e40ec07402480e27607a03701b00d604a0154bc0ec05e02c015c08c0168f81e80dc06c03581280557003f81f40e205001780b7f41f20f607883a0171980c805b02a006c0289600ec05e02d0148033f01f60ea05d026ed815c0a8053821b9816c0ae054029f9816c0a8053821ba81740ae05602afe01ee0e606b02dbf81f60ea06d02eb6817409e04e026ff01f60ea06d02eb5816c09e04c025f5013809804a8213f01f00f50720352000ff07e83d01b80bb,0x10010f9d0f850f210f090ea50e0b0dcc0d8d0cf30cce0ca90c910c5f0c130bc90b8a0b4b0b260b010adc0ab70a920a6d0a480a2309fe09d909b4098f096a0945090608c70888083107f207b3075c070506ae0657060005a9055204fb04a4044d03f603ad0364031a02de02a20266022a01ee01b20176013a00fe00c20086004a0000) else (0x128037819c0700300148093a01c08d5e17e04001fc0dc06402f015007c03bc680b605702a004fee0e705f02c015e08eeac70307303900cc064e046af0b002000c205e02801340400198003f81c40ce05e01b80c005e02afa05002680c004001d00a004401d0007d03a01840bc05b02800ec0410007903b01d00d00300148098049b80d803e01e00dc05e02d01500a6000fa07a03a01c40dc0500168046aa01f40e204d01800740320119600f005e02d01200440172803400dc06002f01480925004901b80c005e0290125c00fa07103701a00a003088014005a02000880380117c04001fc0fa07403600eef008003e81e40b005701bdf010007d03a01840b603b8c01600ae03701000640291802b8124040019003ca00d003701780b40532801b80bc05a02900473f07f03f00fc07ce7e0fe07801f80e174813809000e0042e9027812001e0085d204c0240030010ba409e04c007803174813c09c00f0072e9027013001c00c73f07e03c00f8070e060238003881b80d805001f00c005e0260074001fc0e206702f014007c030017803a000f207403401840bc05802800e00412c08e00c005a02a01000740340118003e81e40ce03701800a40496004001fc0c2058024807c0237e04001fc0ec06e03580f80771e02f00f807602000f807401d10028008003a011007002c0111e02f00ec04001f00b003a5007902480c005202400447007602d010007403200bd620f00386b103501980c9b80d803e01800bc05a02a0130032aa00a403200a004f57358eb1011eb1009f5638181f40e206d0334001840bc05702800dc04001900a5f00fa07a03a01b00c203cbf45d109402b015003701800980118d8ba20ae05400dc04f55004e00d0050026bf0240021ac41c0060aa8029008802801336033815c07c03801b80c804c01f,0x14bd146613cc138d134412f8127812081199112910b9104a0fda0f740f1d0ec60e6f0e180dc10d6a0d130cbc0c650c1b0bd10b870b480b090aca0a8b0a4c0a0d09ce098f0950093808bb083e07c1075006ed0689062505c1055d050604af04580433040103920353033b0323030b02bf024f01f80185013900fa00d500b000710000))) else (if page < 11 then (if page < 10 then (0x73f07f03e00fc078e7e0f807801e00e1aa0b605700d805dd041f009e03c007b5783800e60609701c80dc06401f00dc06002f016804801c0049401e409203001480900238d015c0a804800c6fc02b0150090018db01fc0f206e03081780760370135d204f02601200610108042e80278120061010dd004f0260120021ba009c04c01840435a091046821abf1554025fe0fa07c83b81bc0bef705b02a014e0869701b807c02f01500a401d6004001840bc0580280076000c205e02d814007602000e8052fd17441580a8012dd204f027013001e00acb80dc03e01780a804c011b001f40c205e02c0124040011ba409e04e0260120021ba409e04e02600c2021e060f00384400a004d01800b4040011007460092037010007c0320148003f41e80eb06e02f23c05e01b80bc04001f00c803be81e40e206102480e004001deac7032aa04b80dc06401f00dc06002f00700122006102480c00320110074b007802f01680a8022005ba00900085d004c0063b5169c0b405602a5d004f007ae80270039740b4e022ba45a90115d22d3827804401eba009c04c0084023ac40e700071037014009a03c01800b404800ccb812e05d02b815806e01f00c001d8d016c0ae03f80fee008003c81c40dc05001800a6f00f807002000f806402c0140070023e81e40c204901680a40236004001840bc05c0280066e9027813802100c80466c0b603b00f807603801b809a6c0b603b00f806e02600b5e010007d03c81a00b00388e017004001d00d00323005801c0080032014003e5c05d02b815802b9700f807603001780b404c00e9d02e80de06b01f00f00760329b02d80de06701f00e006e0328003f81f40e806e02f013407c03b,0x1373133412f512b9127a124811b01159111a10db106b10120fd30f940f550f260f010eb80e7c0e250dce0d5e0d1f0cd30c7c0c180bcc0b800b5b0af70aa00a5609f2099008f6089f0848082307fe07bf079a07750750072b06ec06ad0695061805a5056605020486043103da038e032a02d3027c023201db019c013800d400700000) else (0x7503981c92801b80c00520260088017b41cfff41f40f407603841797e8ba212c05602a009a03c01800ab5884600b404901b80800320118003c81d80e203d01800a404d74013809802800e002c0110070030011c0c0fa07b03301900778d8ba20ae05401c40639781740b604800cc0219781740b605700cc05d74013c09801b805f5885e01f008003a01c40d406401bd800c205e02e014009202000cdd204e02601200150085b01d80dc03e01c00dc064030017809801dac0b6053826012f74023009c04c00e004001600476a3a09abfb518d417406601780afa81c20de06a03401980cb064028013008aaa811e02f00ec06e02000f80380096a0aaa0900090043b51abc10007f03881900bc05001d80c005e00ec680ba05601b807c03b01900c005e01a00763405b02a00fe07903881b80bc05001f00c2aa04440dc05e01f00c005e02000f8064009c08d5e55408f01840a8037017808003e004eac7030be039010007d03301900b604ddc06102f00dc06002f014807c03200edc05e01b80c005e029010007c03200ebc04d816c08003e81e40ce03e01b80cbf81f40f206e03401780b003b01c00bfab1c0c25c07103200ec06e030017803ba01abc2fc07f03e81b80c806102a00fb7014007c03701780a4040019008803b7014007c03b01780b404001d008803b40140060029012007c03201100755408f81b807c03c01780b4054011d6216004001f40c205e0280124041a007c03b01c00bc05a029013003bf81f40f206e02f013407c03bee07683ac17c0b605802bc1513605b01fc0ce03801b80c805f4007603000e806402200e005de02e00f807601f00e806401dfc0fa07903701780b803b017fd03c81840bc05002680b4033b807c03b01780b405200e0065e010007d03c8124052019bc02000f207603a01840331e02f00ec05e01f00c802e5807d03580c005e02d0124a00f206701800bc0520248e01f40c202d00e8068023d80dc05e02d01480380112c03e813406002d0148032f808003e81ac0b604d8c015c09201f00c8046f807d03c818409a02d94012406e02f01680a75783f00e206d03300b6f007d03c81840ae037,0x18831861180a17f217a9173616d0166d15ed15a11555150914bd147e140b13a7135b12d11295122f120a11be113410c110820fe80f5b0ece0e410db40d340cb80c3c0bbe0b420ac20a4209c6094a08db086807f50786072406c1065d05fb0599053704d50473041c03c5036e031702c00269021501be0174012a00e00096004a0000)) else (if page < 12 then (0x12c03d81ac0780300168092bf00dc03e0170050012dc14009904a024410fac4ba455504e02600c2021ba009e04e018404374013c09c04c0086e80278130061010ce817406d03580f807803b0195550660320098048b801e40e206e0360140061d041f00e003c0182000ff07c83a01ae0c9ed617807f03e010007402c00defc02a0130090004f5639684b01fa0f107680f006002f0168093c41dc0e706803301600ac054eb12e804b813c06e03200dc06002f0070013b583f01f0081038f6a357955025c06e03200f806002f0168038009ac4ba455504e00739f9abc2fc0fe07e03e00f006e03201840a803ec6c5d109b02d815003e01c00c805e016cb813605d02d815c0a801c005b2e02e816c09e01fde02c015c07c02000f806401c008d806402dc1500a004c8250120084eac6af039ca00f206701b80c0052024cb80ba05702b013c09c01f00c004000cd6216004001fc0c205602a014009a019ed473f07801c2c006102f01600a004d0100076e8155400f74415c0ac03580ec057550047d041fc0e003f0182c00fc07c033019008003081780a00480104001fe0fc07c03c41c80de06b033017c0b605802b2000f807883b81d60e406402c015a0a8bc05c01d80bc04001f00e805001d8d8ba212805b02b81580a803400c2e8027813805b00dc001fe0fc07c03b81da0e406f036c1980acc680b605702b015009e04e026012002080030817809a03000e804401d9702740ba04f027007c03c01900aa5806f03580f006002d0126b12e81557b51abcba0555ba00ba04e024007c03b01800bc05a02000d4001fe0ee06f035017c09b04bef03741b20d405f028013e08eb6037019c0ae03e01c00dc064030017803b589748aaa0900085d204f0270120061010c001f80e106f03681a80d00660327841ba0d604eeaf03901a80cc064011002800c004f107202f815e0a90470212e816c0b3eac72d07b03b81d40e8072031814dd5c0e5f20e106d0367681ac0d4,0x1665160e15c21579152014e114a2146313ff13c01369132a12e0127a123b11ae114b10be107f0fe50fa60f0c0e8c0e260de70d780d080ce30c8c0c0c0b8c0b5a0af60ad10a850a6d0a2e09a308fe08800811079e075f06d4065405f1057e0527050204d0044303df037c02f202b3026701f601c7015400fe00dc0069005100220000) else (0x1dac1fc0f80408186e8027013008003e81e40c205e01f808003f8d015c09e01f80ded810007d03c819c07c03b01b80a7ab1c0c10007d03c819007603701680a4023a007c03801800bc05202300f8046f00f807603001780b404c02000f806801dd58e060e404001f40f206901d80bc05a0298003e81d00c204d01800b4048011aa804d016803400d55003a011006801ba01bb42fc08003f81c40c805e02800f806002f00776a357955010007f03701900bc05401d80c005e00e00255403f81f40f207203701900bc05401780b405201f0026b132e85801980c804001fc0c20540280080033c80dc06803200f806e02f01680a402400e0025801980c804001840bc05402800740336c079037019c07c03701900c005e00eaa816102c014009202f01680800320118003fc1f20e806c02d813c099044021bb583c41dc0e406f035017c07e03c55409400dc0600290120044014004c205002680f006001d00a00440119701740b604001fc0f206e02f005aaa04400c204901800b403e0118003f41e20ee07203401600a99d02e807803b01b80bc05a01abe01f40f207103080f005a01df207103701840bc0490180082b80d003b01b80bc05a0290077f03c81c407c03701780a401df20f107703901c20cd0584b006002f016809003a00b8003fc1e20e406f02ec16f1803c812404001900a0046c00800308178092019008cd816c07902b80ec06e01fb405602a00cc0140060024201fc0fa07b03c81dff41f20f107703401612c01d80b4052011005df00fa079030816c0777c03e81e80f206100eca00e204901680a403355023c05e01f00ac04e02000f80380090007e83c419a0a004e8232aa04780bc03b01b808003e0110024001fe0f907703901bc0be05deb12e804781a809e03f815007c02000e8038009d04d5e0f00384001fe0fc07703a81c80be05d02dec008003e81840b00500100077589748aaa09800c5d02aa8016e81554017f00e90720320150096047022010ff00e9072032018e0a8c6c5d109402d815c0ac0540124061ac42c00f804001f40c205e0280082e815540e7dac1c20de06802800f8078c680b604c017807c03801900bc05202000f803a5803c01800b404801b005f5638198d0aa812e05b02b80dc06401f00c001c004,0x19d9199a190d18ce185e17d1176216d9164c15dc159d155e14b71403134f12b5121f11a1112410a410260fb30f400ed10e5e0df80d940d300ccc0c6a0c070ba50b4f0af80aa10a4a09f3099c094708fe08b5086b082107d7078d070d06b6064305df0545051304a2043e03ff03da03b5034502fc0289021601f1019800fe00a70000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x6902c8126c8124013c20a104cf0828413be20e1068f08344123c20a1048c0017c0bc05c02c2000be05e02e014142099048dc8266020ff07ec041fe0f1ff05f82bffc17e0b7ff05f827e020ff070ff82fc1770107f83e7fc1be09fa104f82768413e099bf05b827e8413e091e1050827e2410b620a9048f882c4153720a9bd05df4832418fd20e5e2051026c68217b419a08ded072f882c415b620ad048de82b6000bc05c02c01417c0bc05c02c01417e016202c0085fa04c00b00420180085f801600840217e813c02c01080780218409203801800b403a019008f102680ec06002f016808003e011ec05e02b41540a4048d7e2aa04d816c03e01b80c805201f00500139f83f81f008103e81c6aa04400a0030014808003a0110075d01b80d605b01f00ec06002f00d003b811abcaa806e030815006e03001780a404001f00700135885f810007f03701900bc05401b80bee80270120061010dd004c02400c2021be02000fa074038813403bac41f006102d0166e802e813809001d80bc05a02000f8047b583f81f80f8040c7c16c06701f00ec06e0300148092e80fa06b01f00ec06403001680935883f81f80e0040eb107e03e01c0081,0xdbb0d9a0d790d570d350d130cf10ccf0c920c550c330c1e0bfb0bd80bb60b940b720b4f0b2d0b0a0ae80ac60aa40a820a600a3e0a290a0709e509d009bb099909840963094e092c091708f508d308be08810845081307c70795074906e70678062f05a2055604e3046603b2033202f302b4025d021e019e015f00ee007e003f0000) else (if page < 15 then (0xe5042e9032df028ff02f815ff817c0b77c01fb40ba04d9a04b006dd0268037f81840bf840a2011d1065e90248026400b4209d04cd082741237807c01f840be01ffe05f00fc041fa0f1b905882879414b4a085ed066832fac19a0cbbd0588287f417b7a09df10588246fc1720b1bf0588286fc17a0b1f905cc041f20f1ee06f03401940c604749002e80175419b540935409bc80d40660320109b20d5d504aea8327d41ab4e03701780a004a023003bb41ba0cddd06ae5823f1c11fa208fef068f88344123ce0d7063de011007f10288127f81bc05fe20b1057dc82de000fd07883b819a0b0df068ef831ffc1c20df8002f81600a0,0x7a4078f077b076707460725071106f006cf06ae068d066c065706360625060305e105c105a0057f055c053a0525051004ee04cc04aa04950480045e043c041a03f803e303c0037703630352033d0329031502d902c402af029a0285022e020c01f701e201cd01b801a30181015f013f011e00fd00db00c6007c0067005200300000) else (0xe046af030817c0a9fe0f105e02dc161c08d5e16006a02000fa06102f0140092020c9042e68216000f90740354171f20e105f02ec13b3a03d00f807803b01b806a000f10740350160084be05c02c013e09dff07883841abfe0fd05b82c3901bc0d0065031815e084cc06402b815002e01466032013809800e00635017c0a004f8274109a80be04f82741093e08f042788384122085e106f8353c41c80d406882135883500fa079030815009a02d0106b1030817c0a9f80e006603200f8060fa079030812403a019fe07d03880ec05e02d9303cd06801780a17c0bb0548280123e20be05e02e01417c0ad04c8246f815209d048c0017c0bc05c0247fc1f20e406a02fba084040fc0720385d80efc41de0e4910478213c41d80e706802c01536003f81f40c201d008ff837c1a90007c83941b00b8cc064027012001c00840015a0a90505f02f0170081018f28337941936c07602f00f806e02900f80640235e08f0427a02ec16e0a404a5c0100071036018406002fb802000e206803080c005f9a0c9ec05682a4119be0d404fef02dc13e0990474b023f5836c197ac09a04bd604b005c9023801ea801728017941abea0e5,0xd800d410d050c780c630c4e0c110bd50b7e0b340af80ac90a9a0a4409fb09b20969092d090b08dc08ba087e080b07d907900748070006c106850649061a05eb05ae05720533051e04fc04da04910447042503e8039f036f0333031e030902990277023b01e4018d01780149012700eb00d700b5009400730052003e002a00150000))) else (if page < 18 then (if page < 17 then (0x18d016c0ac054012407c03b01800bc01db809a03b01b80bc05a0298002f017003f010c0015209d048ff83f41e20e806802c23c06101f008003e01a0074e80fa06b01d80dc05ff40f206102f013405a019ff07883b01a00b0f405902b4152094d004882381180888002c013a099e046af02f815003ffe0f10760247fc1fa0b70504001fe0bc05b82832f82172f81975819740a20118002f01520a0048eb032e81840a397c1cb97c1abc08cba16004001f40c205e02800835819740abac0cba065d6065d002eb032e82175819741ab1002680c005a0110070023fc1fa0f406e02efe41ec0e507082e2e802400dc05001f00dc05e02901000675819741980c88003081780920300178064023ab81abab81cb0007082f817009dd6206f034819005fac40be05400fc0017c0ad054dfc10007103701840bc04901800832f813009155005e00f002702357858010007d03081400400198003f81d80e204d01780b403fa80be05b828013e084b082000fa074030813404001d00a4001fe0e406f02bc15208eb002000e206102e016c0410007c83c415a091ba00a100e0062e9028403c01c00c5d0050807803974014201e00c6b032e81300911002800c005a020008802e3c05e01f008003e016008d54088014005a0290100046c00c005202000c805002200cd5e0e003f817c0a955002200f002702357844410006e030815009a02000770235781fc0be054,0x10410fc10f6c0f2f0eff0eb60e5f0e150dc00d840d480d0c0cdc0c9d0c6e0c3f0c020bea0bd20ba00b630b310b190b010a8e0a690a440a1f09fa09d5097e094209060886085407f107d907c107840745071306e30672064d061b05a8054504fc048b043403dd03a0036e032f02fd02cb0299024201eb0192013000f100bf003f0000) else (0x32e83940abbb420207c03c01c80e1c08cba05a02b4001fe0fa077035017d55025c072037019007c03701800bc05a004d6211e02a00ec06e02000f803bfc1a80a004f826811d7e8ba20b101600a31b03c416202e0144001fa0fa06a82f3941780b80590253e81b80d603b01b80c005e00eee06a034017c0a004f8213c415e0910460222fc08003f81e40bc037017d5404001f40f207103701340520110047e83841700b00507082f813e09604765f07e83c41c20b0cbe10007c83c416197c2c008003f81840a002000ce5f0308147e81c40c205e02680c005e020bc046010007903a012404001900a6b12aa047810805401f00dc04001f0026b10bf03901a808003f81e40c805401f4001e20e406a02a41097809a03e01d80c003e01d008dd205c02c014209f00a8043fc1fa0f4076036f2f84001fa0f105865f002eb12e8027810800f0024001f80f1077039c1a20b005602a7c417c0af0550212680175819741cbe20ec07403901a80b004276a357955025c07203200f80760300178012000fd07283701796c0b005702a410b00070836013e091f90788354153fe0f907a036016ffa0f907b03a3fc1c20d806802835783f80c205f02a76a35781bc0c802feac703037819005fd58e06554097019007c02f01680a400997c0b4056cbe055d6065d2aa04400600290100047c01ca0700260123901a809d04d026412c0848003fc1780b70586b032e81b807603701780b4053ac423c05602a00f804001f00e803be81e40c205e02680b4041ac420207e03865f0660322b01500a5d5056028013a090d5e11e07003500a803e010007c02c00e,0x128a1265121911e7119d111010aa106110220fe30fa60f6a0f080eb20e760e1f0d9f0d630d270ce80ca90c430c1e0bbc0b4b0acb0a4b0a01099f0946090a08cb08b3086707f607ba07a60781072b069e0661062505e805b9057d054e051204d30494045503d503b00398033202f602a0026301fd018a0135010300de00bc00800000)) else (if page < 19 then (0x7203501600a004e8247f41e20be05c02c2e803781a80be04f823810801cd405e02b413a0990488213781a80be04f826411c084de04f826812c08eff06a027c13a08e0424001fa0f10568246000ff07883501600ad0425d006a02f810801e00c660320152099048fe83901c20d40500213e41e20d4054c001fe0e406a02eff81f20f407403981c20b6bc05c024410203f8003fc1e20ec06802c3fc1c20dc06a034014155002e00a004d5400f803c009d00a90520264123a80d0054827c123a80b704f8244109a80b7050027c109ac40fa07903081500920290104001fe0e406a02dfe41e20e407083781a80a00425d2050824003c0180084001fa0e507003501980bc04e4001fa0f10720334161fe0fd06f02eee803fc1fa0ee072035003d9741aa09f0305e02e81600ae05682172e82140cbfa0f4078837015bf40be05e02ec16409a8003e41ca0d7ff07202bc15a084e405b82c015e0848003f41e20d406482c32e8330190065cba170066032010007903881b8061ac01980c8002dd009701c80dc06401f00dc06002f016804800910018008002200e002db00ec070037013008003e01d00b6af07f017c0a801ffe07d030814007602f01000775881fc0be054ed610103f01f3c01c00cc06401c00c1e20e406a027412208e0425802741220880436b00b8033019008003c81c40dc030016f80330190061028eaf08f03800a803e01d808003e01d0076af0b003f810006102c0140041abc2e00f804001c40dc04d01800a7c416c0ae054821758955025c06e03200f806e03001780125c06e01b80c005e02a008cb80dc03e01800bc054011ff07c82f81780b0,0x12cb1282124611e0118a113410f810af1072101b0fcf0f930f4a0f1b0ede0e880e4c0e020db90d870d550d190cdd0ca10c650bff0bc20b5f0b130aaf0a650a3609dd09ab0962093d090108b80888084c081007c60794072106ef0655060b059b055c04fa04c80496044d03f703bb033b02ff027f021901a6016a00ea0093003c0000) else (0xd600cc0640144023e00cc06401fc0e005faaa0e006603200c19741e20d10304001c40dc04d01800b404801dd6255409701b807c02f01680a401d600ad0500274123be0d405f02f01760b805bc780bc03e017808003e01aeac7032fd155025c0ac054019007c0300178038009ca0bc05c02c8138098b003f41f208003081780a0020e805c02c0152085cba0cc06401a80cdcfc2020fe03f01f00f1fe0fd07203841a80beff07e8384132091aa811e042018407c03b00f80640095a091010e3405b02b815006e01f00e006002400f802357974023c0e006a027813005401f00dc05e020d5e0e002f815003fabc23c0e002a00ec05e02000f8076fd03c416202c01474037698d025c0ae037019007c03b0180048009d00dda55409701b80c803e01d80c005e004ed60ff06a02ec16e07e03e6f03501760a004f8238109aa0ba04f0274123ba0d604df56381955025c110037019007c02f016808002200ee006603200c0055cba0e002880472e8330190055f80660320130039014e802b415009d04c0247c01980c80288047f01980c803e0156c015c07c038010007c0320140075d006a02ec13e09d0476f035016e09f0488212e8035017c08400f00731a155025c0ae05602a00fe03e0070012000fe07601800bc04c01fe7e10107881f80f9dac1e80dc05d81f80f9dac1fe0ee07203781a80be03e7f03801980c803f0182000f90728384133ac01ca055fd07c83941c3fe0fd07283801a809cd5042d5507f033019007ed004901c00c0052024010004401dca0b805802a414d7c0b0057829810807e0385380dc05e025012401c009bb05902b413e08604200ea000f907283801a80c804c6b103e81840ba0568003f41e80e606e02f3f81c00cc06402780bffa0f1066827411808b,0x143813f913b01371133f12dc1269122d11d7118010d91090102c0ff00fb10f650f1c0ee00e6d0e4b0dbe0d240ce50c720c330b990b0c0ab30a5d0a2109ff0958091c08ea08b8086f082607ea07ae073f06f306aa065e05de0588054904fd0497044e041103ec03bd0374035f032002b10275021f01c80172011b00dc009200490000)))) else (if page < 23 then (if page < 21 then (0x8003c81c40dc04901c00c004001900a0046e8023c10801c00c4001fa0f907883a01c80990426a031c16c0a004f827413008e04265d2aa04b81ca03e01d80c005fcfcd5e17e07f03c0100070032015007c03bed46af0bf02000fe06402a00f8077974aa8110066032006002000e804401d0007f83f41ca0bb8003f41ca0e005d8272000ff07e83e41e20e406a027410997410a04c0246b004281300919741aa04c0245550728130091ca0e00300130091550220050018008003a019008e5d06a8144023d58e5a10007f83f41f20f107203801ae0d406402b810d0007f83b81c80de06a02dee807603700f8074033fa0e106f035017809d8003fc1c80d405d02d81600af04ff0235819742c00fe070020004001f00ec001e20d40568213fc1e20e406f0350177c08cba5540b083801a806e02a014007c02f010007c01d0007c83c41600a9cba0cc06401840a30007f83f41dc0de05f02df2e84001f20f406a82dc0fda00ce03e01c00c005e029012003b5884b81f206401f00bc05a02900765d2e805801f00e004f02601000610280083b583e41e20e406a027c0fd974ba011e04e021407c02000feb032e85801000790308178098020ff07c83b81c80e104ff02357955023c05401f008003e01900700125c03e01800bc0478d0aa813609704a023c0b605702a007c038018008003e004ed617807883b819a0ad05482000fa05801c7282e016c0b005702a7589974aa80cc064021010007903081780a803e01b808003e004eac70332e85c01980c804001f40e20640186af0b803f81980c804001f80e2030016eb132e85801980c804001e40c205e02a008003fac42c00fc07002000a002000ee5d07883541700a903f01e2f812c04001f40e804d01800b40537004001f40e206e02680c3ab1c0caa812e03200f807603001780135785f81c80e004001fc0fa064030015007dabc1fc06f03200bf2e83f80be01f8003f41e20a9048ff83f41e20b704fe362e884b815c0ac05400f807603701875638197e8aa812e05602a00c803e01800bc009ac4bf412e05602a013c06401f00c005e004ed60f1072035013e07e03e7f83901760b005782132e8330190005cc064024003e00f,0x19001876183717d3176316fd167015fd157d154014f614851453142113ef13bd1381131b12e9123511de1195114c10db105b101e0fd50f210ee40ea50e4e0df50d860d130c860c2d0bc70b540b0b0a7e0a41098008f308aa07dc074f06cf063505cf0576050504ae042e03a10362033002f302b70237019d011000b7006e003c0000) else (if page < 22 then (0xcbe11f05d02d810007d03c80f8076037d605b01f00ec05a02000f803a2004901800a403a01100770307202000fe07d03c81900bc04d01f00efab1c0c0e406803200dc05e02d014807c02400e00276a32e85f02f008003e81e40c804d01d8067b583c41c80d405f01f80f10007f83f01f00f107203841a80d006402e8130084bf055408802b015005001000475897e02200ac0540140040011afc55405b01d80bc03e01b809804001f00500135895502f011e03e81e40c205e02a00f806e02000f8012aa014007603701800b405202000880132e95501980c803e81e40dc03e01780b4052004d625f805602a012006802800e005202601000475885801f0080030817004001d008eb108f0150076037010007c023e20e406f035015a0a904f8274109ac0cba07d03c81840bc01d00ceb132f97e8aa80d405602a010007f03e80f806002fd620f807203801a80be040f883901a80be050027c109dc0e406f03501a00c805f02e016e0b205702a011c084eac7033581974aa803e01780b404001f008eb12e8026010007d03c818404001deac7032aa01900c205001d80c005e02000f804401c004d6216007c02000fa061028008358997caa80f804202000f206102a014007c037010007c009ac4cbe16004001f40c205e028008358997c2f817808c02000fa07a03c8184040019cbe08003e81e40c205e02800c005a029012006758997caa80d402f00f806002000f8074023ac4cbe0d403e81e40c202d01480832f974013809804001f40f2030008e5f09781f40f203001780b405397c1e20e405f028013f97c16c07d03c80f807603701800bc01d97c1fc0fc070020007c020cba5d0066032013809803e81e40c3f409a02d014808002200ecba5d004e017807c03801780b405202000f806402597c1fc0f807203801a808001f00832e9740aa809c037017807c03c01780a404001f00e8064009ac0cba16007e038010006102f008003397caa811001800a404001f00880135819742000fd07883b8161abc2c208003f81b80c803e01800bc05a02900f80135899741fc0d4066032010007903080bc04001fd6065d2aa044005e02d01000475882000fa07403081580a805001d80835882000fa07903b01840a00380100067811abcaa808003f818409a0300100064023abc25e0e004001fc0f203701780672e85c01f00e504001c4061978c6c5f9072827413203a01b55409604a023c05e01f00f007003001680a404802000f8012aa04780bc03e010007c01c00d004c001fa0e104f8276aa04780bc03b01b808003e004afc11e02f00f8076037010007c022004e046b032e858010007903080835819741e20ee05f028013fc08cba5540bf81b80bc05001f008003e00ecba57e08f018407c03b01b808003e011,0x1f741ef41e921e3b1dae1d071c7a1c211b7c1b161ab01a16196218e2184817ae173b16d5166515ff155814ff14a913f8136b12f8124411de111d10aa10100f760ee90e760e030d9d0d510cd10c780c050bb00b090a9609d5095508e2088907e2074806e2066205e2055504e204890423036202ef02b2024c01cc0166010d00800000) else (0xfe07c8384133dac2e00fe07c01c40dc05001800a75805c01f80f80660320100071037014006002dbf00d40500264050010bf00b10140042c014009804280600219781740b603f80fc05faa0bb05b8293f817409e04800fc05e010cb8554097035014009f03700f806e03001780b4023970aa80ba05b01b80c805001f00c005e02d00e8047c01ca06f017ea02ec13e09904765c2aa02e816c0a803700f806002f0168076aa032815409a047021005a01d006ff8384176099aa80d504f00bc01fac42fc0fe07c03500e206402a00fb941600ad04e0243f81a80a004f826007e03b0178062000ff072027813003a00f0062aa01c40dc05001f00ec06002f00f8074023fe0bc05c02c0141c80de06802f816c0b00578212fc835416e0b004200bbfc1c20b70580282aa02e80dc05001f00ec06e02f0148074023aa0b60500278133dac1fc0fc04001b807602f010007c03a00eff07082f016e0a0bf00d4057027c13209101600435815501c00d4056828013c09904881b805e0290100077fc15a099048dfa070835014009904880b0051c20ad04c82475897ecaa810007f80c005e02000fe342aa02b80e203e01d80b4040019008eaf04c81c40c205e028013405a0290100077f01f20e006a02f01500a004e826412008c0424001c40dc06102f014009203001480800337401a80be04f8210042011e046af04001fc0dc05401800bc04c02000f803b2f85f810007f01d80bee902b413c09c03080872e955025c0e501d80c005e01fee07203781a00c905b82c015a0a9047021358997cba00d404e00f806002000f80472f955023c05e01f008003e019ba40ad04f02701300218e01b40b604d010007403555025006801800bc05201700500135897401f80e0040014006002d0100074023ac4ba011004c02400c205001800b7fc1f20de06b832412dac4ba011e06a027810805e02a00f804001d00275638199742e00e504001f40e206401865d2e815500bc05c02c00f807002d010007c03a01900a003800997caa811001800b40400110027f83e41c209d048e5f2aa04bc10806e02f00c00400110076b10be05e029c0d404001fc0fa07903701780ae054028012401dfe0f907883901a80b00426340b082d815c0a803700f806197c25812805b02040f2072037019007c03701800bc05a02a014804801c004,0x1a8c1a5d19ea1950190418d21889183d180e17b81711166a163b15ff157214ff14d01491141e13e21372130e1281124511e21196115a10cd109110040fc80f620eae0e7f0e190dea0d770cf70c6a0bd30b490af00a560a0a09be095808ce084e07e8079c074506d2064505d2058904ef046f03a1033b02ff027f01b1015b00f50000))) else (if page < 25 then (if page < 24 then (0x65e2fc82e816c01f00e8066aa83c01ca070e046af0b001f40f2061028008003fc08cba08003e81e40c205402800ec06e020e8070235785f81a807f03c81900c205401f7f83901a80d004f8247b59ac0cba0ff05f01840bc02d0148082f815009f04c8240109fc0f206e030814007c03700e80679016c0b004f026412208e0426b02aa044015005001800b4040011ed60e507001f00f1fe0f9072835017c0b0048d5407803940fa07903801840bc05001800b404001f008df807f83901a80af04200c6aa04041fe0f0057027810806001800beaa04041fe0f0057024410806001800bc03f5502020f005702100e2060017d5408083f01e00ae04201c40c002faa80fe072838019806e03000c005e02d010007eaa04041e00e105702100c1970aa80ba05b02b81580a801800bc023fc0fc07803841a80ae054828012208ebe02000fa079038817005bf40f20710370124060019d5e55408f03800fe06002a00bc04001f0027f82b41520a0fe07803841a80ae05682801300910425540300062c0132091042f6b3581974bf210107882e816c06ee505d02c015c0ade406a03401600990488212fc02b0120031017d702b015009804800c4031580a804c024006202f00c70335819742020f107201c8076037f907883a41c80d40580213c41c80e006a02e813c06001f80bf2e15501740b605702b015003e01800472e85f82020f107002100fe06e03000fb5819741e2099048ff03800de060017f6b0bf04041e208403700bc03f5501c20600180063c41c80e106a0244109ac4cba17e03f81f40f206e02f00fbf817409e04c00fc05e018ff07e03e01e20e407083641a80ba0560260109c80d4058027412208e0427f83e41c80d4057c001c80e106a0274109ac01fa0e104c80732e035015c0a004e826410803f00e7f838413a099fd07c83681a809d04cd5407802f815c0990388180060018cb80d4057027813a09901f807f5415809d04cf6b2bf15501f80f80500264128080038814006002f0148044009978bf20ff06a027413203f017807fb583fc1c80d405f01f3b599701fc0fc07c0238108080038814007c02f016807001ddac1f80f8068028012208e03880c005a029,0x18fb18a2187017fd177016e3169a161a15d1156214ff148c144d13f7134312ea126a11dd11771104106a10110f910f140ebd0e680ddb0dac0d2f0d0a0cdb0c680c2c0bd60b970b410aeb0a780a2209b2093208b20873083707d10792074906d6068005e905930557050d04ce045b042c03e30370030a02db020d019a014e008d0000) else (0xbf0554070037813e09c048021010007f03881b80c003e01800bc041970c68100070027813809804800fc05f7402200e0030014006002f0100074032011c6811007f038011c08003881b80c205e01f00c005e02000f00740238d01fc0e006a027c13809004202000e206e03080fc05e020d625d0070027013008003081780a00300100046ec16e0b005065c31a040014003f017807ee8037813e08e04081840a003001780b404001d00c80471a17e02000be04800c405f55023c06e030814007c03001780b404001f0088012aa05840bc03b017807c03a011f00175f808003fc1ca0ae05000b0021ac4ba009e04201780b803e01e007403200c00265c05d02d813c09c04c7f83e41ca0e004c7f83941c009d04c82475883f81c0081038ea02ec13e0910425d206a02ec1380980420184043abcba00f007002640c0030e7e0fe07e02040e2061cb80ba05b027013001fe505902741337e01ca02c0147f83e01c00d404f8266fd17441fe0a001600a35797401fe0e006a0240108021ba00ff06a0240108061010eb007f838415c02eff06a027c132084e505c02c015a0a9aa811e04201fc0c203b00f80640097e0aa816105482000fa0710370140060020008eb12aa038010006102f0140060029010007402200ebf055507803301900a804f0260120071e105d027813a085d6265d072838010007f03881400600290100067ab1c0ccba17007283801000710370140060029cb80d404e8264074036ed60fe07c01c40bc05001f00dc060029ba00fc070021403c01cdda0fe07c0380102071eac7032aa021010007d03881b80600290100064023ac4aa80fe04202000e20610148064023ac4cba0cc06402000fe06e030814007c02000f806401dac4cba08504001fc0fa06e03081780a003e01075638182000fa07103700a403e019008803b5885801fe0e504001f40c205000f804758955010007903880b4040019008fd03c81c40b002d014f6b07f03941c2081038eb132e85c01ca0e104001c4061ac42f008404001fc0fa07b03c80675895501a80ba05b02700bc03e01d00d806002000f80472e02e816c09c00f8066aa017807c03b01800b405202000f807403200ed62554072838013c08003881b80a802d010007802200e9d04c82000c205e02800f806002000f80475885801f80e0040014003e01dd6065d0b004041fc07e03081780a0020d6255407002000c205001f00ec04001f00eeb10b0038010006102f014004001d,0x1c0c1b311ab11a241949188817ee17bf176616b2165915b2154c153714d1143713eb13af1366132712eb1285122c11e011941165113310ea109e10380fdf0fa00f640f280eb50e1b0d740cf40cb80c1e0b840b380ab80a6c0a20097908f9084507ab071e069e062b05e30597053104be040a03be0324027001e60180010000730000)) else (if page < 26 then (0xbc02000f206702c015c0937401aa0ba04f02440c2021c6a0fe05d00fc05e01fcba5d007c038013c09c04c02000c205e02800f804001f00765c08003fc1b80ba05b02b4128091cb812e05d02d81580a801800bf541740b604f02440c2021c6857e09b04b82500b605702a010806e01f00c35785c01f00cc06402000e206e0348140060029ff07e83b01c80cc0640212fd17441a00ac054028012208e03e81e40e2030ba05550b881b80bc030017808003fda8c6a55407002e80dc05e02800c005e02000fdd007703901bc0d404f0244108061010eaf2e8155410007f03881900bc05402800c005e02000ff3f32e85801fc08003f01840a0020d6208003f81c40c805e02800f806002f0076362e884d816c0a801f00c805e02900b65c2aa04b81980c805d02b0100071035018407c030017e5d2fd17442e00ac05402000e206101800bf5797e0b4c0fe06603201760b70548244100071030815006002f0100066000bb05b82471a155016c0a804f0244100071030817806002f01065d07003501760b705802a413c08403f81c40c205e01800bc04001e00cdd82dc10007f037017806002f010007e5006801800bc052008003f40376955010806e0320184076030017807c032004cb816104001fc0dc05e01f00e806c02000f803a000c205e02680b403a019cb80ba05b02b81580a801f00c0052008ba00d404201fc07e02f00c65c2aa03d014809e04a01b80bc05001800bc03201100255403f81b80bc05001800bc03e01900880135795501fc0cc06402000e206e03081780a0030017807c0320110026af2aa03f81c00cc06402000dc06102f014006002f010007c03a0110026342aa03fc1c80de06d03581a00c805f02e811c08402800ec06002000e806402200e0026b132f17e425c0f005d02d80c80300076342aa02a413009004202000e206e02800f80760300178080032011ff07e83901a80bee7e0fc07c03c0102070030dd204e02600c2021008dfa0be03fc1f00f007002dc14009e04e824010808003e81e40e201e00c4001e40e205001f00dc06002f014803b58838010006102800f807602000f807401dac0cba5540a7044010806e02f0140060020008803aaa01780a003b01b80c005e029010007c0235502c2084030814007c03b018007c03201100765c2aa05841a80ae054027813a09002f014006002000f804401dac4cbe16007c82000c205e0280083fc1780b004f02400c20280108042e903fc1780b004f02400c202100855403701780a003e01800bc03e0190088013ab1c0cc6c5d105b02a00ec06401f00dc06002f00c80472e02e813c03f017e5e05d027807e037017ff027813007e03080840230007f03881ac0bc03e01d80c005b7e81fc0e006602a013c09804201fc0e206100f004401d74013c09d04c824010006102f014007c030008e5c2aa04001a809e04e826412006e03081780a002f00f80440098d8ba20b605401d80dc03e01b80c806002f0074001fa0f907b835016e09daa811003701780a003e01800bc04001f008f5638182000fe07103701900bc05001f00c005e00e,0x231022b922602214215320e0207a20241f8a1ef01e9a1e001d8d1cf31c731bbf1b4c1abf1a3f198b18fe181617e6173f165715da158314dc144213ec136c1313125f11d210f7100f0ef30e730d980d5c0d030cb70bcf0b520ac50a1e099108f7082907b6074606d3064605920553050704b10441038d02f30225018b013400a70000) else (0x6342aa036416c06102f01700a0030017808003e01100255407801f40f207003080c004001f00e8046aa03fc1e009e03800432e15502000f0068028013c09c04881780b80300168064009fe0f907282deaa03fc1e009e03800c6fc03fc13a09101880beaa03f01e00e0058027813809103870232e155023c0f007002c0138091030815004001f002780392aa01fc0dc05001800bc03e0190088012aa833019009e00f65c05d02d815a08404001c40dc02f0100064023740aaa09c02800c005a02000c804401d7e8ba255405601b80a003e01b80c005e02000c8047a01bb4aa812e03f81b80c803b01800bc01c004e106a02dc13e084aa806e02f014006e030017807c032011dc03701800bc05201f00c8046e8155013803801800bc05a01f00c8058023dac2fc0fe07e03e010806e017807ff80ec06002f016808003e01dcbc0ba05b02b013809001b00bc03e019008e5e05d02d815809c016007c033fe0ee07083501a009f0427f838013c09d04882177683f81c00a404f825012208103881872e03501580a804f823810007102480c005e02dba00e004f02140c20218003fc1760b8048e5c2aa03c01c00a8050027812208403881800bc030016f703781a00cd05d02a013c09d04c0244109ac41c00c805d02b013c09c04c02000c205001b80bc058020,0xf1f0e6b0dde0d920cd10ca20c560c0a0b970ae30ace0a4e0a0f097508f5084e07b4077806f8069606090596053404a7044103eb03a203220288023c01ff014b00c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1697 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3656 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000004000000000000000000002500100000001800180020010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3657 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3657 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3657 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3657 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3657 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3657 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3657 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3657 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3657 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3657 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3657 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3657 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3657 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3657 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3657 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3657 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3657 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3657 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3657 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3657 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3657 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3657 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3657 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3657 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3657 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3657 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 33, refAt (1664+i.val)<3657 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1697) : refAt i<3657 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3657, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1697) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3657, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1697
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ff005fc1f4c017f0419005fc16dc017f0749005fc219c017f0329005fc0674017f0855005fc0a64017f0295005fc0a44017f0b69005fc0624017f0761005fc3174017f0c5f005fc0a9c017f012f005fc24ac017f00e3005fc0394017f00bf0324c110c0c9300b50324c125c0c9302730324c06140c9306a70324c0fbc0c9301770324c1f0c0c9302c10324c30640c9302a30324c246c116100bf8147802fe052600bf814b802fe18ce00bf8697802fe16d200bf8097802fe0f4e00bf83d2802fe125600bf8086802fe01ca00bf8071802fe116e00bf817e802fe07d200bf847f802fe0fa600bf83c1802fe0f6200bf842a802fe053200bf814a802fe144600bf8593802fe006a00bf815e802fe0d5600bf836e802fe128600bf83e4802fe054600bf8160802fe17a200bf805f830620b6f086702dbc0ca40b6f0d2f02dbc20dc0b6f02e702dbc319c0b6f0b6902dbc1e0c0b6f07a702dbc1e940b6f099902dbc19240b6f04b102dbc12dc0b6f04af02dbc1f040b6f0b1302dbc16dc16530bc70594c0aec165307d10594c0c44165303e90594c17ac165305dd0594c08dc16530bcf0594c298416530a1b0594c04340d1d05b78257816de096e05b78258816de0bee05b68589c0a5c162702930589c319c16270d2f0589c2da4162707a70589c1e941627016f0589c1cfc16270d390589c317c162706db0589c1bb41627096b0589c31c416270d070589c2d9418c905b783ae816de1a5e05b783d2816de0f4e05b78488816de0f8205b7814b816de052605b7841b816de05ce05b781fc816de0af605b78633816de16d205b783cd816de054605b784da816de055205b781f4816de025e05b78323816de05fa05b780f1816de0b6e0b13849482c4e018e0b13807282c4e1a620b13848582dda0f370d2f03cdc1e940f3707a703cdc24440f370c6703cdc2da40f37083703cdc04b40f3700bd03cdc09dc0f3700e503cdc1e6c1627079d0589c33bc162700d9062641f061a5e07c183d381f060f4a07c180c481f06116e07c1817e81f06083207c1820281f0607d207c1848881f06054607c1809681f06144e07c180728301a0c930d2f0324c1e0c0c9309990324c219c0c9303290324c21540c9302990324c0a540c9302910324c1e9c0c9307a50324c06240c93028f0324c0a4c0c9302970324c22dc0c9302fd0324c10640c9304050324c0fa40c9309110324c0a8c0c93012d0324c289c0c9300e50324c04340c93064903e0c1f04162704470589c301c0f5906498697819260f4e064983d28192605260649814b81926116e0649817e819260652064980c48192608320649843381926025a0649851381926021a064980728192601c60649848881926062206498633819261406064984148192610aa0649814c81926052a0649814881926057a0649865b81926043206498593819261a72064982208192609f206498565819260c9206a683e0c1b140f8306dd03e0c2c4c0f83073f03e0c1b6c0f810b13809682c4e05fa0b1381f482c4e05220b13815382c4e15960b1380b282c4e16520b1383e482c4e05860b13816082c4e17a20b13805f8306210cf03290433c34bc10cf08550433c0a6410cf02950433c319c10cf01710433c01d410cf00730433c01bc10cf0c4d0433c15b410cf04b10433c12dc10cf0b130433c12bc10cf086705a6c061c169b06df05a6c1bcc169b0bc705a6c1c04169b0b4d05a9c1b7417fd0b1383a482c4e0ec20b1384f982c4e16a60b13836380ef210cf0d2f0433c319c10cf00730433c01bc10cf0c4d0433c0a4c10cf02970433c22dc10cf08ff0433c101410cf07d30433c1e9410cf07a70433c244410cf00750433c15b410cf04b70433c12c410cf02fd0433c0fa410cf0a030433c05c410cf08550433c0a6410cf077f0433c1e0c10cf08370433c266410cf04af0433c17dc10cf02a30433c04b410cf0c070433c031c10cf09d30433c2c4c10cf02bd0433c05dc10cf00a10433c2f9c10cf02c70433c0a9c10cf0c730433c1bb4159d056d8633815b600de056d80b8815b61a5e056d842a815b60532056d814a815b602de056d82b68219e058608678363830fa06530c670194c34bc06530b690194c1d54065307810194c1dfc065307830194c1e9c065308370194c1e94065304c90194c1084065308b70194c2674065309290194c0a5c065302930194c0a3c065304b10194c219c06530d370194c34f4065309b70194c0ca417cb018705f2c1b7c17cb0ba705f2c057417cb0cc105f2c326417cb024705f2c0e1417cb0177041a40ca61a5e032983d280ca60f4e0329869e80ca6136e032980ab80ca61a6e0329826480ca6106e0329821080ca6133a0329845b80ca6052e0329814980ca6051e0329825880ca610ce0329849480ca60c3a0329817380ca607f2032982e180ca6033a0329863380ca616d2032983bf80ca60f06032980c480ca612320329862380ca606520be5865082f9609fa0be585f2834fe087a0d3f848d834fe14de0d3f8644834fe07920d3f8665812d219430d2f0650c1084194308b70650c0a5c194302930650c0a3c194304b10650c34dc19430d3d0650c0ca4194307a50650c1e9c194309190650c26dc194301570650c1324194308370650c2674194308670650c24a419430c670650c2da4194307830650c317c194306db064442f961a5e0be583d282f960f4e0be584db82f9602ae0be5826482f96106e0be5821082f96133a0be5845b82f96052e0be5814982f96051e0be5825882f9610ce0be5863382f9612520be5841482f960f060be580b782f9617ca0ca185fd83286189a0ca180b483282065301570194c34bc065304210194c22dc065302970194c0a4c0653028f0194c1dfc065308370194c1e0c06530c470194c1e94065307a70194c2464065309b70194c13240653099d0194c219c065309290194c0b9c065303f90194c1e04065306c10194c319c065309990194c12bc0653043d0194c02f406530d3f0194c13f40653073f0194c34e4065306db0194c35040651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7c9809781f26125607c9815e81f2601c60b268324c34bc0c9308550324c0a640c9302950324c0a440c9300bf0324c111c0c9307a50324c1e9c0c93028f0324c0a4c0c9302970324c22dc0c9304050324c24440c9304190324c0bf40c9305b70324c219c0c9303290324c06240c93012d0324c289c0c9300e30324c03940c93064903e4c317c0f9304eb05654192605260649814b819261a5e0649863381926164e064983d3819260f4a0649850181926116e0649842a819260532064985b4819260f06064980c481926170e0649848382a4a017f0d2f005fc1e94017f07a7005fc0a3c017f0293005fc0a5c017f08b7005fc1014017f0911005fc0bf4017f03e9005fc319c017f0a03005fc20a4017f) (ReplayFast.packedGroup 2 0xbf8433802fe065200bf80ce802fe1a5e00bf842a802fe053200bf814a802fe052200bf8633802fe16d200bf83d3802fe0f4a00bf8147802fe052600bf814b802fe116e00bf817e802fe080a00bf81f4802fe017e06498223819260c9207c9815181f26123607c985f481f2614de))))
def a0 : List (Nat × Nat) := [(95,0x1744aa80ff078038013c010), (404,0x55407f83c013c070), (694,0x2e883c00e2031), (731,0x15501fe0f00700278138010), (973,0xbf00f807801f40e206102f00c004001d), (992,0x32e83f01e00e003880c003e01d), (1075,0x55407f83c013c031)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1338660804ce1932013382f5804ce1a3e01338149804ce048a013380bb804ce192a01338638804ce078e013384a1804ce0266027784e5809de0bba0277849b809de184e0277811b809de0332027782348313203c301e300f0c1d2403c300bf00f0c055c03c30d2f00f0c1dfc03c3083700f0c1e0c03c300fd00f0c311c03c304b100f0c1e9403c307a700f0c26dc03c30c6700f0c1c4c03c3086700f0c0ca403c307b100f0c2da403c3078100f0c096c03c3075d00f0c16dc03c3029300f0c14bc03c3054900f0c057403c3041300f0c317c03c306e900f0c250c03c3098500f0c0f2403c30c9500f0c061403c30ca300f0c326403c3027700f0c158c03c308b900f0c04bc03c1054983a48152602c20549869781526096a0549840c815260a920565837581596189e056580cf815960dde05658430815960dba05888209c34bc0827015d0209c317c082505498258815260eba054980b0815261a5e054983d2815260f4e054984db8152602ae054983bf815260f06054986338152602de0549825a815261032054985ca8322a0a5f075d0297c34bc0a5f07a50297c1e9c0a5f09b70297c319c0a5f0b690297c22dc0a5f08ff0297c0bf40a5f03e90297c14bc0a930be902a4c04bc0a93092b02a4c03941445052f845b814be0832052f817e814be0f4e052f83d2814be0312052f8096814be144e052f80728307203c700bf00f1c055c03c70d2f00f1c1dfc03c7083700f1c1e0c03c700fd00f1c311c03c704b100f1c1e9403c707a700f1c26dc03c7086700f1c0ca403c70c6700f1c2da403c7016f00f1c266403c7052f00f1c12bc03c7029700f1c078c0a93040502a4c2f840a930bc702a4c31540a930c7b02a4c27040a93092902a4c31f40a9309d502a44078e1a5e01e383d28078e0f4e01e384db8078e106e01e381738078e07f201e382bd8078e18ce01e385b48078e0eba01e382b28078e054601e384da8078e07d201e3817e8078e125201e380f18192605520649869c81926078e06498050819260a8e064980148320a03c70c6700f1c1c4c03c70d2f00f1c2da403c707a700f1c1e9403c7012f00f1c191c03c705a700f1415960eba05658149815961a5e056583d2815960f4e056584db8159618ce056585b48159602de05658096815960f360565805e815961a720565813b81596078e0565861d8159601420b02807ec319c01fb00bf007ec1c4c01fb0867007ec0ca401fb0d2f007ec1e0c01fb07b1007ec2da401fb06b9007ec1e0401fb07a7007ec1e9401fb0855007ec062401fb025b007ec0a3c01fb0293007ec0a5c01fb08b7007ec23fc01fb02fd007ec101401fb02b3007ec0fa401fb052f007ec1d2401fb00fd02b2c066c0acb06e902b2c250c0acb08c502b2c26140acb0be902b2c0af40acb03cb02b2c06140acb012f02b2c24ac0acb00e302b2c03940acb0cb702b2c29dc0acb081d02b2c1c2c10f500fd8147803f6052600fd814b803f60a5e00fd83a4803f61a5e00fd845b803f605fa00fd81f4803f6080a00fd820c803f618ce00fd805f803f60e2600fd8433803f6065200fd83d3803f60f4a00fd842a803f6031200fd8151803f6025a00fd8513803f601c600fd807e815960e7e0565869c8159618be0565836d81596196e056583b1815960dba06ee807ec34bc01fb07a7007ec1e9401fb028f007ec0a4c01fb0297007ec22dc01fb02fd007ec0ca401fb0189007ec101401fb03e9007ec0a8c01fb012d007ec219c01fb0419007ec289c01fb010d007ec03f40acb00e502b2c038c0acb05bb02b2c21540acb029902b2c0a540acb029102b2c02fc0acb05b702b2c12a40acb028d02b2c14bc0acb08ff02b2c1f4c0acb0a0302b2c26dc0acb015702b2c319c0acb0b6902b2c1dfc0acb02a702b2c182c0acb023702b2c05940acb003b02b2c0bdc0acb0cad02b2c08f40acb02c702b2c2e240acb05650324c24140c93004d0624416de1a5e05b7814b816de116e05b7817e816de07d205b7820c816de0f4e05b783d2816de140605b784db816de18ce05b78389816de0f0605b783d8816de10aa05b780c4816de006e05b78566816de057a05b784a1816de054605b78096816de144e05b78072830720a5f0d2f0297c22dc0a5f02fd0297c0fa40a5f04050297c23fc0a5f07d30297c10640a5f07a50297c1e9c0a5f00bf0297c26dc0a5f01570297c219c0a5f03290297c21540a5f02990297c0a540a5f02910297c1e0c0a5f01890297c319c0a5f09990297c164c0a5f02a30297c04b40a5f08d30297c289c0a5f03d30297c03940a5f052f0155402fe10ce00bf8194802fe1a5e00bf83bf802fe0f4e00bf841b802fe0f4a00bf8633802fe02de00bf82db802fe017e0649825881926096e064983b08192618ba0649862f819260c92079d814b81e760526079d83ce81f2617be07c984e081f2610f207c9863281f2613aa0d0483cec0a4c0f3b04b503cec1d840f3b0c6703cec12c40f3b075f03cec219c0f3b032903cec34bc0f3b0b6903cec1d740f3b05f303cec104c0f3b06e903cec218c0f3b087903cec0f1c0f3b054301e74104e1a5e041383d28104e0f4e041384888104e106e041381738104e07f2041382bd8104e18ce041385b48104e0826079d815181e760552079d81f481e76025e079d805a81e760c8e079d817e81e7604e6079d80f181e7601ca079d848581e7616f60c4c8209c34bc082707a50209c1e9c082709110209c319c08270b690209c04b4082708d30209c1f24082703e90209c0a9c082702130209c02d4082706470209c08dc082702730209c0dfc082701df0209c10d4082700e50209c08ac082705850209c104c0f3907c9863381f2611a607c9809681f261a5e07c983d281f260f4e07c9848881f2616d207c9841b81f2605fa07c9841381f26056207c9807281f26078607c985bd81f2616620c4c8324c319c0c930d2f0324c2da40c9307a70324c1e940c9308b70324c0bf40c9304050324c0fa40c9309110324c17cc0c9302a70324c04bc0c93092b0324c03941479) (ReplayFast.packedGroup 3 0x1338127804ce0676013383a5804ce10c60133842c804ce058e013382a080b0201fb0d2f007ec0a4c01fb0297007ec23fc01fb08b7007ec20c401fb0855007ec0a6401fb0189007ec319c01fb073f007ec34e401fb0d07007ec0b1c01fb0cb7007ec0194098100bf8433802fe065200bf8697802fe0f0600bf83d8802fe033a00bf841b802fe05ce00bf8633802fe16d200bf83aa802fe0f0200bf83bf802fe0f4e00bf83d2802fe02de00bf805f803f602ae00fd84db803f601fa01338258804ce188e013380f1804ce0e92013380f0804ce080a013385f0804ce178e0133815d804ce18aa013384e0804ce09ee0133845b804ce125201338188804ce07d20133862f804ce13aa013382c2804ce052e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfd836f803f60f0600fd83d8803f610aa00fd814c803f6052a00fd8633803f616d200fd83d3803f60f4a00fd8379803f60dea00fd8197803f612ba00fd807e804ce067a) (ReplayFast.packedGroup 0 0xfd8697803f6051e00fd8149803f6052e00fd847f803f6116e00fd8418803f602ba))))
def a1 : List (Nat × Nat) := [(95,0x55407f83c01c009e), (126,0x17441fe0f00708270122030010007c03200e), (521,0x17e01fe0fc07803800e206102f00c0040019), (663,0xcba0ff07803800e2061018008003e011), (676,0xcb85d007f83c013c09d03080c0030011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2990122c0a3c048b00bf0122c0ca4048b08670122c319c048b07a70122c1e94048b02930122c0a5c048b0a030122c20a4048b00170122c1b7c048b01e30122c0074048b07490122c1be4048b0b450122c0b1c048b09b70122c22dc048b04190122c0bf4048b01870122c2e9c048b02950122c2da4048b01890122c091404ef073f013bc210404ef0835013bc065404ef0177013bc325c04ef07ab0692409161a5e024581478091605260245814b80916116e0245817e8091607d2024581948091610ce0245805f8091618ce024583d3809160f4a024585018091610520245800b809160dbe024580f180916003a024583a4809160f06024583d88091614aa02458151809160df202458188809160832024580c380916174e0245842a8091605320245814a8091616d2024583bf8091609f2024582ee8091618360245861383122003b0783000ec0a4c003b0297000ec23fc003b08b7000ec0acc003b0187000ec2e9c003b015d000ec1b7c003b07b1000ec2154003b0299000ec0a54003b0291000ec1ae4003b0781000ec1e9c003b07a5000ec096c003b0495000ec1104003b04d3000ec29c4003b0027000ec0064003b00db000ec3054003b0245000ec1d2c003b0943000ec2314003b0985000ec0af4003b03cb000ec0614003b0217000ec007406b10245814980916052e0245845b8091605fa024581f480916030e024585d3809160dbe0245842a809160532024583d3809160f4a02458151809160bba02458233809160e7e0245869c809160f5e024582c180916038202458163809160306057480f1c34bc03c707a500f1c1e9c03c709b700f1c0a4c03c7029700f1c280c03c708ff00f1c22dc03c7018700f1c2e9c03c7015d00f1c215403c7029900f1c319c03c70b6900f1c20c403c70c9900f1c347c03c7017700f1c027403c702c700f1c0af403c7070b00f1c1b1403c7023f00f1c20d413d5001786978005e051e001781498005e052e0017845b8005e05fa001781f48005e06220017805f8005e030e001784338005e174e001780ae8005e0dbe001781948005e0f06001783d88005e10aa0017814c8005e052a001781488005e0efe0017800b8078e0e9201e3837c8078e14aa01e385a28078e054601e381638078e03c201e382238078e0f6e01e3837a8078e10f201e385858078e137201e38675813e203c3018700f0c2e9c03c3020b00f0c1be403c3074900f0c2d1403c30d2f00f0c1e0c03c307b100f0c295403c308b700f0c0bf403c303e900f0c319c03c307a700f0c1e9403c30a0300f0c20a403c3041900f0c1b7c03c30b6900f0c215403c3018900f0c028403c3001100f0c12f403c300e300f0c021c03c30c1500f0c177403c3073f00f0c2c2c03c3084100f0c20d403c3019500f0c1b7403c3056b003c4005e18ce001786978005e0f4e001783d28005e051e001781498005e052e001785018005e10520017847f8005e116e0017805f8005e030e001784338005e174e001780ae8005e0dbe0017842a8005e05320017814a8005e0522001783c18005e03120017800b80786088201e18223807860de601e1837a80786114a01e184ae80786011601e180c180786049e01e181f380786067a01e1839f807861a7201e18420807861a0e01e1816380786032a01e1815e80786196e01e1864980786041601e180098078603ea01e18043801e201170c670045c34bc011707a70045c1e94011702930045c0a5c01170a030045c20a4011707830045c23fc011708b70045c0acc011700bf0045c1b7c011708670045c1ec4011708550045c0a64011706b90045c1e04011701890045c0cec011703cb0045c1d2c0117033f0045c250c011708630045c0664011702bd0045c32dc011702c70045c085c011701f50045c0074011700970045c324c011500dd80c0803761a5e00dd814980376052e00dd847f80376116e00dd80ae8037610aa00dd814c803760f0600dd83d280376031200dd80c180376049e00dd81f380376067a00dd839f803761a7200dd868380376058e00dd865b8037600c60454800bc34bc002f028f000bc0a4c002f0297000bc22dc002f02fd000bc0fa4002f0c67000bc1e9c002f07a5000bc280c002f0829000bc1294002f00bf000bc061c002f0867000bc2e9c002f015d000bc1b7c002f0329000bc0ff4002f0783000bc1ec4002f0855000bc0a64002f0295000bc0a44002f0b69000bc0624002f00dd000bc0594002f04cd000bc005c03c30b1f00f0c1bd403c302c300f0c229403c3095d00f0c078403c7033b00f1c160c03c7074b00f1c250c03c7086300f1c0a9c03c7085900f1c0af403c702c700f1c0b0403c7009d00f1c03440cc101e180c0807861a5e01e1814980786052e01e1847f80786116e01e184188078602ba01e1836f8078610aa01e1814c807860f0601e183d280786031201e1863380786030601e181278078607ce01e1819e807860e7e01e1869c80786108201e1868380786058e01e180ca80786057a01e1865b80786014201e1810580786074a01e180fa80786010e02fa806ec34bc01bb028f006ec0a4c01bb0297006ec23fc01bb08b7006ec20c401bb0783006ec061c01bb0ba7006ec057401bb077f006ec0e1401bb02fd006ec0fa401bb0c67006ec1e9c01bb07a5006ec280c01bb0829006ec1b7c01bb07b1006ec215401bb0299006ec0a5401bb0291006ec1e0401bb025b006ec03f401bb07ad006ec158401bb00dd00f0c305403c3013300f0c177403c3074b00f0c250c03c3098500f0c0af403c3018500f0c02740a4501338697804ce05260133814b804ce11fe0133845b804ce10aa0133814c804ce0f0601338633804ce0e7e0133869c804ce126a013383d7804ce058e013381e0804ce030201338050804ce041609b2806ec34bc01bb0293006ec0a5c01bb08ff006ec22dc01bb0831006ec319c01bb07a7006ec1e9401bb0a03006ec20a401bb0855006ec0a6401bb0755006ec1e0401bb00dd0099c038c026704c10099c2c9c026702c70099c1e7c0579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f90003c2d14000f02c70003c082c000f02450003c001c0027073f0009c2104002709350009c20d40027087b0009c0654002703c10009c1b74002704bd0009c004c00f302bd003cc021c00f301f5003c4001e002e0007805f8001e030e000784338001e174e000781228001e000e02778697809de051e02778149809de052e0277845b809de05fa027781f4809de065202778633809de0f4e027783d2809de140602778414809de0dbe027780f1809de003a027783a4809de0f06027783d8809de14aa02778151809de0df202778188809de10aa0277814c809de052a027785b4809de09f2027782ee809de179e0277860a809de03820277806d809de11c20277842283122048b0d2f0122c2154048b) (ReplayFast.packedGroup 2 0xf00bf0003c061c000f08670003c2e9c000f06df0003c0ca4000f0d2f0003c2154000f02990003c319c000f0b690003c1e0c000f07a70003c1e94000f01890003c0a3c000f02930003c0a5c000f08b70003c23fc000f0a030003c0bf4000f04190003c20a4000f00170003c078c000f001d0003c1d24000f))))
def a2 : List (Nat × Nat) := [(3,0x5d12aa03fc1e009e), (69,0xbf255407f83c01ba0da050027813801d), (110,0x2fc84001fe0f006d8364122030010006402800e), (153,0xbf210007f83e41e002000f806402800e), (240,0x1974aa80ff078038413a07101b80c003e010), (241,0x2fc95502000f007080c003e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798018801e605fa007981f4801e611fe00798418801e60ada00798633801e60ebe007983c1801e60f62007983c0801e604b6007980f7801e6026600798153801e600f2008b81518022e0e96008b84a18022e130a008b815e8022e030a008b804e8148a00f301ef003cc34bc00f307a5003cc1e9c00f309b7003cc2ff400f30c67003cc2da400f30471003cc2f3c0bdd001386978004e051e001381498004e052e0013845b8004e05fa001381f48004e17fa001382b68004e0f06001383d88004e10aa0013814c8004e052a001383bf8004e0f6e00138009801e60e92007983b0801e600f2008b836f8022e0dea008b85c98022e14aa008b85858022e10f2008b81518022e054e008b84dc833aa00f30013003cc34bc00f3028f003cc0a4c00f30297003cc22dc00f302fd003cc0fa400f308ff003cc20c400f30bfd003cc15b400f30855003cc0a6400f30295003cc0a4400f30c67003cc2da400f307a7003cc1e9400f309fb003cc317400f30911003cc317c00f30617003cc0a9c00f30035003cc04bc00f300b5003cc09cc00f300e504954004e1a5e001383bf8004e0f6e001381478004e05260013814b8004e116e0013817e8004e07d2001385fe8004e0ada0013842a8004e05320013814a8004e0522001383d38004e0f4a001382ec8004e000e0013836f8004e0de60013837a8004e00260079830b801e61676007984cf801e613be007984b5801e6054e0079867580a8a00270c670009c1d7c0027002f007e4001e051e000781498001e052e000782b68001e1a5e000783c18001e133207c08000c34bc000307830000c1ec400030c670000c2da4000307a70000c1e940003016f0000c0ca4000308670000c02fc000301870000c1b7c00030ba70000c001c000304b10000c1d7c000300010009c26dc002701e30009c00cc00270013003cc1d2400f306f9003cc295400f30b45003cc01e4011702970045c31c4011703c70045c14dc01170c4d0045c0f3c01170b370045c1b1c011703c90045c1b741069007980f1801e61a5e007983d2801e60f4e007984db801e618ce007983af801e6030e007985d3801e616d20079842a801e6116e0079847f801e614060079817e801e6083200798418801e607d20079868f801e6193200798151801e6078e007980bb801e6013a0079815e801e6106a007983f9801e60d8e007982ee801e6183e03ce8009c219c002700bf0009c1b7c002700070009c12c4002700010009c078c002701870009c2e9c0027015d0009c0ca400270c670009c34bc00270b690009c1d54002707810009c1dfc002707830009c12bc002703850009c004c00f30297003cc005c00f3079f003cc0f1c00f3020b003cc347400f30567003cc346c1899001786978005e0f4a001783d38005e136e001786338005e16d2001781e48005e192a0b548009c219c002700bf0009c061c00270ba70009c001c002704b10009c0004002700330009c34bc002707a50009c1e9c002709b70009c12bc00270a5f0009c0184002700190009c319c0027075f0009c1b7c002703290009c2da4002707830009c0624002708b70009c23fc00270a030009c0bf4002705df0009c0fa400270013000bc34e4002f099b000bc24d4002f02a3000bc0f04002f0467000bc142403b1001386978004e116e0013817e8004e07d2001383c18004e11fe001381598004e0652001384338004e017e001380c38004e174e001380038004e0962001380008004e0066001383d28004e0f4e001384db8004e095e0013852f8004e01b60013860a8004e00c2001386338004e164e0013800c8004e004e001380f78004e0f62001385b48004e0d72001383c08004e0bba001381538004e1286001384628004e0c76001382f68004e03b6001381e58004e0b5a0b1c8000c001c000304b10000c02fc000301870000c219c00030ba70000c0574000306df0000c0ca400030d2f0000c1e0c000307b10000c319c00030b690000c1dfc000307a70000c1e940003025b0000c05bc000304b70000c1edc000306f30000c1bd4000308a50000c2574000300130000c1d2400030a550000c21e400030b0b0000c163c00030b450000c0e54000302510000c0954000300170000c3194000303cf0000c26ec00030b810000c07cc000303e90000c0bf4000308b70000c24a4000302970000c31c4000309d90000c054400030001003cc0c7404f9001786978005e10aa0017814c8005e0526001781638005e03c202968009c02fc002700070009c12dc002706f30009c34bc002707830009c1bd40027095d0009c2294002704b10009c061c002708670009c2e9c0027015d0009c1b7c002707b10009c1e9c002707a50009c319c0027016f0009c004c002f0c65000bc005c00f3001d003cc0cec00f3024f003cc0cf400f3073f003cc34e400f30d070630400761286001d843183142002f0007000bc12bc002f021b000bc05b4002f00bf000bc061c002f0867000bc2e9c002f01ef000bc0574002f05f5000bc1bcc002f0d2f000bc1e0c002f06f5000bc2574002f0185000bc2294002f077f000bc1edc002f0c67000bc12c4002f075f000bc1b7c002f07a7000bc1e94002f0855000bc0974002f016f000bc22dc002f08ff000bc280c002f0831000bc16c4002f0017000ec1cfc003b0d39000ec24d4003b0583000ec341c003b09c5000ec095c003b02bd000ec0e44003b03c7000ec2d8c003b067b06314005e095e001780f78005e18ce001783af8005e030a001786978005e11fe0017845b8005e1062001782d88005e05fa001781f48005e0f4e001783d28005e1406001780c08005e02ba001783c18005e0f620017842a8005e054e0017819e8005e0426001781278005e161e0017819d8005e0142001784a18005e10c60017815e80f1a002700bf0009c061c002708670009c2e9c002700070009c12bc002701ef0009c0574002705f50009c1bcc00270d2f0009c1e0c002706f50009c2574002708a50009c319c002704b10009c1d7c002706df0009c03740115) (ReplayFast.packedGroup 3 0x7982a8801e617fa007982b6801e60f4e007983d2801e60a5e09fa8003c34bc000f07a50003c1e9c000f08550003c0a64000f02950003c0a44000f028f0003c0a4c000f02970003c22dc000f04170003c12ac000f04150003c004c000f05510003c26dc000f08ff0003c20c4000f0bfd0003c15b4000f0c670003c1d7c000f0b690003c1764000f00310003c001c00f300790045c185c01170b610045c1bec011702bd0045c0274011708c90045c10ac011705350045c17bc011700290045c2bec189100798697801e617fa00798147801e605260079814b801e6116e0079842a801e605320079814a801e60522007982ec801e6000e0079836f801e6082e00798255801e6082a00798009801e60aa2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a70045c1e9401170a030045c2ff40117056d0045c319c0117075f0045c2da4011701890045c00cc011700790045c1be401170b450045c0b1c01170d1d0045c0284011704c10045c312401170065027a401e61a5e0079842a801e605320079814a801e6052200798147801e605260079814b801e6116e0079820b801e609560079820a801e60026) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8550045c0a64011702950045c0a440117028f0045c0a4c011702970045c22dc011704170045c12ac011704150045c004c011705510045c23fc011708310045c12940117) (ReplayFast.packedGroup 0 0x45c001c011707490045c34bc0117))))))
def a3 : List (Nat × Nat) := [(0,0x2aa03fc1e009e), (3,0xba255507f83c013801f), (9,0xba255507f83c012201f), (11,0xcb855407802e813c071018007c03a011), (14,0x32e03fc1fa0de050027013001f), (60,0x1744aaa0ff078038004001f), (69,0xba255507f83c003e019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f82e28017e0662005f82518017e17d2005f80748017e00be0572803cc34bc00f30855003cc0a6400f3028f003cc000400f30293003cc0a5c00f308b7003cc0bf400f303e9003cc0a9400f30c67003cc1e9c00f307a5003cc280c00f30829003cc108400f3056d003cc23fc00f3091d003cc007400f30063003cc028c00f302c7003cc1e0400f30755003cc027c00f302bd003cc1e7c00f300a5003cc05dc00f30295003cc0a4400f3077f003cc1e0c00f3016f003cc110400f30385003cc057400f300790045c2e3c011704470045c061c011705930045c04a401170a710045c0304180100798697801e60f06007983bf801e610aa0079814c801e6051e00798000801e605260079814b801e6116e0079817e801e607d200798152801e618ce007983d3801e60f4a00798501801e6105200798210801e60ada0079847f801e6123a0079800e801e600c600798051801e6058e007983c0801e60eaa0079804f801e6057a007983cf801e6070a0079814a801e6052200798052801e6088200798362801e60e16007980bb801e616d2007980b7801e619aa007984b0801e617ba007984b5801e60f8a00798160801e609aa0079866c801e60586007984fb801e601be00798070801e601ca007980e0801e60c7e0079826c801e601a600798178801e60dfa0ccc8031c0bf400c703e90031c0a9400c704210031c34bc00c701890031c319c00c700070031c305c19bd001d83d3800760f4a001d8388800760d7e001d81e980aaa000f02fd0003c0fa4000f02a50003c1084000f0d2f0003c1e9c000f07a50003c0624000f0c670003c316c000f04050003c244419bd00018633800061a5e000185b4800060f4e000183d28000602de000180008001e17fa000786958001e0ebe00078003800760b42001d845b80076052e001d8149800760026001d800e8018e02ae0063803c8018e0e92006380458018e0dbe006385c98018e0df2006385a28018e096a0063861b8018e09ce006386388018e0f56006381e38018e0d8e006381e88018e106a0063836e8018e0792006382c48018e0942006383518018e11d600638031802fe0bde00bf80ac81312011700790045c0074011701570045c34bc011700010045c2ff4011707a50045c1e9c01170d2b0045c001c011705a10045c22dc011702970045c0a4c011700130045c2674011708370045c167c01170c670045c2da40117077f0045c1e0c011709fb0045c275401170c470045c1524011704130045c33a40117015d0045c066c01170c370045c2fa4011701690045c04bc011709130626401e61a5e007983d2801e60f4e0079800e801e6136e007980ab801e60002007985fe801e61a5600798003801e60b420079845b801e6052e00798149801e600260079841b801e60b3e0079830a801e60c2600798633801e602de00798257801e600620079803c8022e096a008b8045802fe0dbe00bf85b0802fe133e00bf837d802fe079200bf864a802fe054e00bf8345802fe189a00bf81e8802fe02d200bf8068802fe042200bf8359802fe0cea00bf85a2802fe095a00bf81e3802fe08f600bf8146802fe0bfa09228045c34bc01170bfd0045c001c011705a10045c22dc011702970045c0a4c011700130045c2674011708370045c167c01170c670045c2da4011707830045c1e9c011707a50045c27ec011709d50045c266401170ce90045c0a8c0117045f0045c04b4011708d30045c0d7c011705ef0045c0364011700d30626401e61a5e007983d2801e60f4e00798000801e61a560079800e801e6000e00798257801e60062007984db801e602ae007985fe801e60b420079845b801e6052e00798149801e6002600798633801e60ebe007980ae801e61a4e0079861b801e602d20c4c800ec34bc003b0001000ec1e94003b07a7000ec34ac003b0007000ec1684003b08b7000ec0a5c003b0293000ec20dc003b059f000ec2ff4003b04b7000ec007400f30761003cc022c00f30c5d003cc01e40969008b83b08022e0e92008b86978022e0efe008b83db8022e0026008b83c18022e0f62008b86338022e02de008b836f8022e0dea008b852a8022e1616008b843c8022e18ca008b85c080f3a00f3015d003cc34bc00f30bfd003cc001c00f305a1003cc22dc00f30297003cc0a4c00f30013003cc267400f30837003cc167c00f30c67003cc2da400f307a7003cc1e9400f3016f003cc27ec00f309d5003cc317c00f30035003cc104c00f30ce9003cc0a9c00f306e9003cc04bc00f309130632400761a5e001d83bf800760002001d83d2800760f4e001d869580076000e001d825b800760f6e001d85fe800760b42001d845b80076052e001d8149800760026001d841b800760b3e001d83c180076003a0079825a801e60dda0079859f801e616f2007981e8801e600f2008b836f8022e0dea008b84cf8022e13be0b80803cc000400f30d2f003cc1e9400f307a7003cc34ac00f30007003cc12bc00f30bfd003cc168400f308b7003cc0a5c00f30293003cc004c00f3099d003cc20dc00f3059f003cc319c00f30b69003cc1e0c00f309fb003cc275400f30999003cc244400f305f7003cc33a400f30b35003cc0a8c00f3045f003cc034c0bdd001d869780076000e001d82d080076116e001d83c1800760f62001d83d3800760f4a001d80ae8007600f2001d836f800760de6001d837a80076003a008b84528022e12ba008b819d8022e049e008b819e8022e0e7e008b869c8022e1a0e0c0e803cc001c00f304af003cc00bc00f30d2f003cc2ff400f305a1003cc22dc00f30297003cc0a4c00f30013003cc267400f30783003cc1e9c00f30837003cc1e9400f309fb003cc275400f3099902094004e1a5e001386338004e00e60013803783132000f0d2f0003c2154000f02990003c0a54000f02910003c1e9c000f07a50003c0a3c000f02930003c0a5c000f08b70003c1054000f04170003c12ac000f00130003c1544000f0007003cc022c00f30617003cc2e4c00f309fb003cc00dc00f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f7002fc0af400bf02c7002fc2da400bf077f002fc1e0c00bf0c5b002fc101400bf005f0045c32340117003b0045c309401170cd10045c302c11e1005f86978017e051e005f81498017e052e005f845b8017e080a005f82108017e0002005f862d8017e10aa005f86338017e05fa005f81f48017e054a005f804f8017e057a005f814c8017e0146005f81638017e014a005f80bb8017e003a005f847f8017e123a005f82b68017e0832005f814a8017e0522005f85b48017e0f4e005f83d28017e088e005f83e18017e0ec2005f81608017e18e6005f86188017e1866005f835a8017e01be005f80708017e01ca005f83538017e09aa005f83148017e092e005f80e08017e0ede005f83b98017e0176) (ReplayFast.packedGroup 2 0x2fc16ec00bf0d2f002fc215400bf0299002fc0a5400bf0291002fc000400bf028f002fc0a4c00bf0297002fc22dc00bf02fd002fc0fa400bf02a5002fc319c00bf07a7002fc1e9400bf0a03002fc20a400bf0421002fc15b400bf08ff002fc247400bf001d002fc018c00bf00a5002fc12a400bf00a3002fc01e400bf009f002fc2a4c00bf))))
def a4 : List (Nat × Nat) := [(0,0x3fc1e009e), (3,0x35883f81e00e002f00f806000e), (9,0x2fc03c00e2031), (14,0x32e83940e2051), (47,0x5d12aa03c01c009e), (49,0x35883f81e005e02800f806000e), (60,0x5d12aa03c013c09c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3841b8034e031200d381528034e01be00d383768034e16f200d385a08034e07a200d382ed8034e166a00d380f98034e00ca00d380338034e00d200d380f28034e110200d3831f8034e01a60b1a806fc34bc01bf0837006fc156401bf03e9006fc0a5c01bf0293006fc319c01bf075f006fc0b9c01bf0b69006fc1d5401bf0781006fc1dfc01bf0783006fc062401bf04b5006fc0e1401bf0ccb006fc28cc01bf03c9006fc019401bf079f006fc176c01bf03c7006fc150c189900dd80008037600be00dd825880376011600dd803c803761a5e00dd83d2803760f4e00dd84c180376095e00dd806880376052e00dd814980376096e00dd841b8037605ce00dd81fc8037618ce00dd85b4803760f0600dd80bb80376192a00dd805280376014200dd836280376054a00dd84d080376078e00dd81f480376122200dd82fb803760e1600dd811f8037619aa00dd84b08037613d600dd83768037616f200dd83e28037607a200dd851280376166a00dd80728037603ca00dd8323803760ff609e28068c319c01a3075f0068c34bc01a307830068c1e9c01a308b70068c1f0401a302fd0068c001c01a3019b0068c1d2c01a309470068c0fa401a300a5048d401e601160079802f801e6096200798000801e61a5e0079841b801e605ce007981fc801e618ce007985b4801e60f4e007983d2801e6084200798225801e612520079803c80346030e00d185d38034601a200dd825b80376136e0d2c8068c01e401a301870068c022c01a30ba70068c057401a30d2f0068c1dfc01a30c670068c05bc01a30bd70068c1e0c01a307d90068c108401a308b70068c0a5c01a302930068c1e9c01a307a50068c20dc01a302e70068c0fe401a300010068c112c01a309fd0068c24a401a3099d0068c132401a303eb0068c017c01a304b10068c2da401a301890068c1bcc01a306f50068c2f2401a303530068c0cbc01a303d10068c061401a30d3b0068c1d2401a30a550068c21e401a301370068c10f401a303cf0068c160c01a30665027e401e600be00798258801e618ce00798697801e6106e00798173801e607f200798000801e6089600798052801e60f4e007983d2801e613fa00798210801e61252007984ce801e60c3a007982e1801e6099200798045801e60ebe007985b4801e612320079805f801e6022a0079808b801e606ba007981bb801e60c4e0079801b801e600be00798697801e60f4a007983d3801e6123200798045801e618ce00798258801e60ebe0079841b801e605ce007981fc801e6000200798225801e6014a007985b4801e60992007982e1801e60c3a00798210801e6133a0079805f801e6022e007981ae801e613fa00798494801e6022a007981bb801e60c4e007982f9801e602d60079845b801e6052e007983aa801e60d72007980b7801e6096e0079803c803460e9200d183508034612d609aa805fc319c017f0d2f005fc2da4017f0783005fc20dc017f0189005fc2fdc017f053905f4401e600be0079825b801e61a5e007983d2801e60f4e0079848c801e608420079845b801e6052e00798149801e6096200798633801e6106e00798173801e607f200798000801e6089600798052801e61252007984ce801e60992007981f5801e60c3a00798045801e60ebe007985b4801e60f06007980c4801e602de00798257801e60bee0079803c802fe0d6a00bf8365802fe16ee00bf8356802fe135600bf834b802fe1a2e00bf808b802fe078e00bf81e4802fe17ee00bf829c802fe11fa0cd48045c017c011700010045c34bc011708550045c0a64011702950045c1dfc011707830045c319c0117016f0045c05c40117008b005fc01d4017f0073005fc01bc017f0013005fc12dc017f0293005fc1edc017f0297005fc02fc01a306f30068c2cf401a30bc90068c0ef401a306c70068c237c17a500bf8258802fe18ce00bf8000802fe1a5e00bf845b802fe05fa00bf81f4802fe054a00bf8052802fe003a00bf8509802fe0f4e00bf83d2802fe140600bf847f802fe0ebe00bf842a802fe053200bf814a802fe16d200bf83c1802fe18b600bf8202802fe017e00d183b08034613e600d181de8034612d600d1825a803460be60c22805fc1014017f04af005fc17dc017f061f005fc031c1801008b80b88022e00be008b80008022e1a5e008b83bf8022e0f06008b86338022e02de008b82108022e116e008b814b8022e0526008b805d8022e096e008b8045802fe0f6e00bf80c3802fe0de600bf85e3802fe02ba00bf85e4802fe07a200bf8035802fe079e00bf8363802fe11be0bd2805dc34bc01770c67005dc01b40177007106264022e011600bb8697802ee0f4a00bb83d3802ee123200bb8210802ee116e00bb814b802ee052600bb802f802ee096200bb8633802ee106e00bb8173802ee07f200bb8000802ee089600bb8052802ee125200bb84ce802ee099200bb80b8802ee0ebe00bb85b4802ee0f0600bb825b802ee0ec200bb84f9802ee07a200bb8035802ee00ae00bb85bc802ee079e00bb825a802ee0be600bb8363802ee132200bb8519802ee02ce00bb803280d8a01170d2f0045c1084011708b70045c0a5c011702930045c05c401170c670045c01e401170b5b05de401e600be00798697801e60f4a007983d3801e61232007982fb801e6096200798633801e6106e00798173801e607f200798000801e6089600798052801e6084200798494801e6133a0079845b801e60c3a007982e1801e60992007983c1801e6031200798699801e61a62007980cd801e6022a007985fb82fa200bf0001002fc34bc00bf0855002fc0a6400bf077f002fc1e0c00bf07a7002fc1e9400bf0c67002fc05bc00bf028f002fc0a4c00bf0297002fc22dc00bf08ff002fc280c00bf02fd002fc108400bf0829002fc0fa400bf056d002fc0a9400bf091d002fc007400bf0063002fc05dc00bf00a3002fc027c00bf02c7002fc0af400bf070b002fc1b1400bf09f1002fc01e400bf005f0045c061c01170a550045c2f6c1069) (ReplayFast.packedGroup 3 0xd3803c8034e095e00d380688034e052e00d381498034e096e00d385b48034e0eaa00d383c18034e0d8200d382fb8034e01a600df80948037e01be00e183768038612ae00e185bc8038619a600e185a080386199e00e181e8803861a2e03c8806fc34bc01bf07a5006fc1e9c01bf0911006fc000401bf0983006fc319c01bf04b1006fc1d7c01bf0b69006fc1e0c01bf0837006fc12d401bf065f006fc031c01bf09d3006fc275c199100d3802f8034e0bee00d386978034e0f4a00d383d38034e122200d380008034e18ce00d382588034e0ebe00d380458034e130600d3806e8034e000e00d384948034e133a00d3803c8034e095e00d380688034e052e00d381498034e096e00d385b48034e0f06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4af0017c0344005f02970017c0a4c005f00dd0017c001c005f099d0017c24a4005f00d30017c2684005f0bc70017c0aec005f04f70017c00bc01bf0585006fc2f3401bf0bd9006fc019401bf03f506264034e1a5e00d380008034e18ce00d3802f8034e096200d383af8034e011600d383d28034e0f4e00d384c18034e01ba00d380038034e133a) (ReplayFast.packedGroup 1 0x17c34bc005f07a50017c1e9c005f00010017c260c005f00790017c022c005f0c670017c017c005f04b10017c1d7c005f08370017c0b9c005f0b690017c0624005f))))
def a5 : List (Nat × Nat) := [(23,0xaa80f00700278138010), (47,0x2e895501e009e), (60,0x2aa03c013c070), (69,0x2aa03c013c031), (93,0x2fc03c0062011), (95,0xed674038105f81e00e003f81840a803e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd825b80376136e00dd807080376125200dd806e803f6193200fd8123803f6070a00fd80bb820d201c30d2f0070c034c01c30c670070c1d7c01c302fd0070c018c01c303e90070c0294054900dd8697803760f4a00dd83d38037600be00dd800b80376096e00dd84db80376000200dd82588037601a600dd800380376030e00dd804580376174e00dd86338037616d200dd83aa803760f0200dd845b8037612520cc0800bc34bc002f0001000bc017c002f04b1000bc034c002f0007000bc061c002f008b000bc2e9c002f015d000bc01e4002f077f000bc319c002f016f000bc2f74002f025d000bc096c002f034f000bc0344002d00d383d38034e106e00d383d28034e0eb600d384908034e0e6600d383988079201a306f30068c1e0c01a307d90068c1bd401a3032f0068c0d4c01a3077f0068c1edc01a307a70068c1e9401a3025d0068c21e401a3058f0068c094401a3073b0068c155401a3023b0068c04c401a3030904354005e1a5e001783c18005e0002001783bf8005e000e001786338005e02de001780c38005e0116001785d38005e02ba001783798005e17920017802f8005e0962001783af8005e00f2001785ee8005e002e00d1801780346052e00d181498034607a200d183ec803460dea00d1819780346030200d181a980346030a00d183d3803460f4a00d18257803460bea00d1869d80346043600d1839b803460eca00d183c380346125200d181d6803460b9e00d1801682232005f0d2f0017c22dc005f001d00314005e1a5e001786338005e014a001781528005e07d20017817e8005e116e0017814b831c2000f008b0003c017c000f04b10003c0004000f0c670003c34bc000f0b690003c1e9c000f07a50003c260c000f0007000bc24a4002f002f000bc26dc002f00170068c268401a30cbf05e34005e1a5e001783d28005e0f4e001780178005e136e001780ab8005e00020017802f8005e0962001780458005e1306001780038005e12520017845b8005e00f2001786338005e16d2001783bf8005e0f06001780b78005e006e0017800b8034602c200d180688034e0ec600d385ca8034e181200d380cf8322201a30d2f0068c1e9401a307a70068c26dc01a300070068c24a401a308370068c0b9c01a30c670068c2da401a307830068c12d401a30cbd0068c067c01a3098906144005e005e0017802f8005e09620017801b8005e1a5e001783d28005e0f4e001784db8005e0002001780458005e1306001780038005e12520017845b8005e00f20017841b8005e05ce001781fc8005e18ce001785b48005e095e0017865d8005e002e00d180cf8034614da0c528017c34bc005f00010017c017c005f04b10017c022c005f07a50017c1e9c005f09830017c001c005f08b70017c0a5c005f02930017c01e4005f077f0017c319c005f016f0017c12dc005f002f0068c1d8401a300df0068c034401a70bdd0069c21e41a0900d1869780346000200d1802f80346096200d18045803460f4a00d183d380346130600d1800380346116e00d1814b80346052600d1825b80346005e00d1806f8034602da00d180698034601a200dd84948037600f200dd8633803760ebe00dd841b8037605ce00dd85b4803760eaa00dd836080376031200dd80b780376122200dd80948037601ba00e182f98038612ae00e184d580386022e00e18071803860cd200e181d080386122600e185f48156201bf0761006fc0f4401bf06ad04f94037600f200dd806980376025200dd8697803760f4a00dd83d380376122200dd80688037600be00dd825b80376005e00dd83b080376000200dd825880376011600dd84c180376000e00dd845b80376052e00dd814980376125200dd84ce8037618ce00dd83af803760b7600dd82568037616d200dd83aa803760efe00dd83c180376106e00dd836080376031200dd806f803760b0a00dd864080376165a00dd806e80386096a00e184ab80386047a00e185bc8038619a600e1801f803860bf6027c806fc04a401bf0c67006fc34bc01bf0b69006fc1e9c01bf07a5006fc08d401bf03e3006fc209401bf082d00ef4037602da00dd8094803761a5e00dd845b80376052e00dd8149803760f4e00dd83d280376125200dd84ce8037618ce00dd83af8037607fa00dd85b480376106e00dd80c48037602de00dd81f580376146600dd80328037609ea00dd84d580376094200dd866b80f1a01a700d10069c00bc01a707490069c017c01a704b70069c34bc01a700010069c12c401a7008b0069c1e9401a707a70069c260c01a700070069c22dc01a702970069c0a4c01a700790069c319c01a7075f0069c20dc01a702e70069c0fe401a707810069c1e0c01a7025b0069c0a9401a709a10069c0fa401a700d3006ec019401bb00e3006ec01a401bb00dd006fc17cc01bf06a9006fc289401bf019f006fc314c01bf0c29006fc261401bf013905c840376096e00dd83b0803760e9200dd869780376116e00dd814b80376052600dd83d3803760f4a00dd849480376133a00dd8633803760ebe00dd83bf803760f0600dd841b80376146600dd843a803760a8e00dd825a8037602be00dd84bc8037616f200dd86178037605d200dd81e88037602aa039a8069c34bc01a708b70069c0a5c01a702930069c1e9c01a707a50069c24a401a70c670069c2da401a707550069c1ae401a708370069c062401a7035d0069c176c01a7016b0069c1a8407a100d1802f80346096e00d18017803460ec200d1869780346000200d1825880346011600d183d2803460f4e00d184c180346000e00d1845b80346052e00d181498034600f200d186338034616d200d183c180346106e00d180b78034602ee00d1864a80346171a00d1805280346014200d18638803460f8600d1825a80346054a00d184d080346078e00d180cf80346079e00d1801a8034607d200d184888034618e600d18598803460d5a00d180f280346144a00d18072811d2000f0c670003c1d7c000f02fd0003c001c01a303e90068c02940549) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f814b8017e0526005f80098017e0c12005f82c28017e133a005f841b8017e0b3e005f83d28017e0f4e005f86958017e18ce005f80008017e132a005f80528017e01a6005f83af8017e16d2005f83c18017e0312005f825b8017e00be008b84fd8022e0fb2008b860b8022e0de6008b837a8022e19c6008b86408022e0d52008b81f68022e09c2008b81468022e095a008b80f88022e1462008b821c8022e01c6008b806c8022e12260606803cc1c4400f306bf05314017e1a5e005f80038017e17fa005f800b8017e0b42005f845b8017e052e005f81498017e0026005f83048017e0b0a005f84ce8017e106e005f82cf8017e0f4a005f83d38017e1a56005f86338017e0002005f84ca8017e014a005f80698017e0ebe005f85b48017e0f06005f83608017e0312005f84888017e0252005f821b8017e19c6005f86408017e02ca005f82f98017e0d52005f81f68017e16f2005f82708017e051a005f82568017e03e2005f85188017e1352005f821c8017e01c6005f80ca8017e0a06005f845382df2002f0d2f000bc1e94002f07a7000bc001c002f0d2b000bc319c002f0001000bc2654002f00a5000bc034c002f075f000bc2ff4002f028f000bc15b4002f0293000bc00bc052d000780008001e18ce000786978001e16d2000783bf8001e0f06000783d38001e0f4a000780b78001e00be000782588001e01160007803c8001e000e001780c38005e174e001785ee8005e02ba001780698005e002e) (ReplayFast.packedGroup 0 0x17e1a5e005f80038017e17fa005f803c8017e002e005f82d08017e116e))))
def a6 : List (Nat × Nat) := [(3,0x15501e009e), (11,0x17441e009e), (23,0x32e83f81e007102f00f806000e), (47,0x3c013c010), (60,0x2aa83940e2051), (104,0x4001dc0e50708274130091), (105,0x7f03940be01f), (111,0x5f804e8244058010)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d003ac085400eb004b003ac01d4011703e90045c1564011702fd0045c2674011709290045c20a4011709cf0045c1534011700870045c025c0117015f0045c0234011709750045c08a40117015b0045c0edc011705d30045c1574011706c70045c1b2c132100758018801d600260075825b801d6003a0075802f801d6000200758697801d60efe007583c1801d618b200758037801d60792007583ca801d6135e0075814b801d6078e00758039801d601be007580b6801d618ce0075804c801d6096a0075800b801d60f4e0075841b801d60f4a00758152801d60066007583e6801d6191e007585f4801d6152e0cda8039c12d400e70d2f0039c1e9400e707a70039c244400e700010039c20dc00e702e70039c1d5400e7077f0039c1e0c00e704af0039c0e1400e704e50039c07bc00e70d0d0039c135c00e704110039c01cc00eb03e9003ac0bf400eb099d01dc401ce18ce0073804c801ce1a5e007383d2801ce0f4e00738488801ce16d200738152801ce123e007385f782fa200df00010037c34bc00df077f0037c1e0c00df0c590037c1e5400df09af0037c004c00df00310037c007400df005f0037c005c00df07a70037c1e9400df08550037c319c00df08b70037c280c00df02fd0037c20a400df03e90037c00bc00df0b7301524017e002e005f86978017e0efe005f80008017e0fba005f83c18017e0f2a005f80b18017e106e005f81738017e18ce005f85b48017e0f4e005f83d28017e0dc2005f86208017e12e6005f84cc8017e18be005f84bd8017e12da005f802f801be0576006f83e8801be0622006f81f4801be0bd6006f82ee801be046e006f85e7801be14c2006f850d801be021a068e802fc34bc00bf077f002fc1e0c00bf0001002fc058c00bf06e1002fc25b400bf07dd002fc25cc00bf0999002fc310400bf0017002fc1394082500318009800c6002e00318697800c60f4e003183d2800c618ce00318149800c6000e0031814b800c614060828800ec004c003b0017000ec34bc003b077f000ec0004003b07dd000ec20dc003b02e7000ec0fe4003b0c67000ec2da4003b0783000ec1e9c003b07a5000ec0624003b04c9000ec1084003b05c3000ec1874003b0919000ec22dc003b099d000ec24a4003b0829000ec0074006302a50018c00c400bf015d002fc2d9c00bf0cc3002fc0f2400bf00bf002fc045c1a4500318009800c6099200318697800c6106e00318173800c607f2003182e1800c60c3a003183d2800c60f4e0031848c800c608420031845b800c6133a00318494800c6003a00318152800c60062005f825b8017e002e005f86338017e096a005f83488017e0066005f841d8017e153208948019c1e0c006707a50019c067c00670989033f400c618ce00318414800c6052e00318009800c6002e00318697800c60f0600318000800c60f2a0031841b800c605ce003185b4800c60efe003180c4800c602de003184d7800c618b20031824f800c607920031805f800c6022e0d22800ec34bc003b07a5000ec1e9c003b0919000ec2444003b0421000ec2674003b077f000ec0004003b07dd000ec1e0c003b0795000ec058c003b0837000ec0b9c003b03f9000ec1b84003b0c41000ec25cc003b0999000ec317c003b097b000ec25b4003b04e5000ec10f4003b04fd000ec32c4003b065f000ec07bc003b0237000ec1f3c003b0821044a4005e1a5e001783c18005e0002001783ca8005e10aa0017814c8005e052a001783bf8005e18ce001780b78005e02e20017800b800760526001d814b80076116e001d82108007600ea001d80398007600de001d825b80076135e001d862c800761782001d81de800760d8e0a2a800bc05c4002f0d2f000bc1e0c002f0001000bc1e54002f077f000bc319c002f016f000bc02ec002f04b7000bc26bc002f0c59000bc2f04002f03d1000bc01ac002f03cf000bc1b1c1455001386978004e0efe001380008004e0fba001383c18004e0f2a001383d38004e0f4a001386338004e02de001381478004e05260013814b8004e116e0013847f8004e14060013817e8004e0842001384148004e07d2001382b68004e000e001383e98004e123a001382028004e17ba001381528004e0d9e001383708004e11e6001381908004e0b360013838c8004e114a001382cc82572000f0d2f0003c1dfc000f00010003c1f74000f07830003c1e54000f00130003c1b84000f0007000bc2374002f06df000bc1b3c002f08f3000bc166c002f0719000bc2294002f059904ae4004e1a5e001381498004e052e0013845b8004e05fa001381f48004e0842001383bf8004e0002001383ee8004e0f06001383ca8004e10aa0013814c8004e0eaa001383c08004e18ce001381528004e005e001380518004e02ee0013804f8004e058e001383ef8004e12ee0013815e8004e070a079e8003c34bc000f07830003c0a4c000f02970003c22dc000f08ff0003c0acc000f03cd0003c1084000f001d0003c0bf4000f03e90003c1dfc000f00010003c1f74000f08550003c0a64000f02950003c0a44000f01890003c3104000f09730003c2664000f0c5f0003c1a04000f02a30003c2a54000f00e30003c0394000f060b0003c0594000f0c570003c2544196d00018633800061a5e000185b4800060efe000183d380006106e000183d2800060312000180008001e000e001385fe8004e1a56001384ca8004e0ebe001380698004e014a0013800b8004e0b42001382cf8004e116e001384ce8004e052e001381498004e00260031803c800c600be003180ab800c60116003184fd800c6182e00318671800c60066003180188036609ce00d9853e80366172e00d985bf80366170600d9868c80366054e00d98626803660242049c8045c017c01170d2f0045c001c01170bfd0045c01e4011700170045c1684011708b70045c0a5c011702930045c004c0117099d0045c0004011707a50045c1e9c01170d2b0045c034c011709950045c20dc011701890045c319c011700370045c04a419c5) (ReplayFast.packedGroup 3 0xcb505ea402ee096a00bb801d802ee095e00bb863a802ee0b4e02b08052c20dc014b02e70052c1e0c014b07a50052c067c014b098906144022e096a008b801d8022e18ce008b83898022e1a5e008b83d28022e0f4e008b84888022e002e008b80008022e0efe008b83c18022e116e008b80178022e18b6008b80bb8022e0fbe0c74803ac004c00eb04b5003ac00c400eb001d003ac017c00eb0017003ac0ff400eb0d2f003ac1dfc00eb0001003ac1f7400eb0783003ac1e5400eb0837003ac0b9c00eb0c67003ac2da400eb07a7003ac1e9400eb0189003ac05bc00eb04b7003ac26bc00eb0c59003ac01bc00eb0297003ac0f2400eb03c7003ac026400eb01f5003ac082c00eb0073003ac037c00eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a7003ac244400eb0013003ac00c400eb001d003ac017c00eb0017003ac1dfc00eb0001003ac1f7400eb0c67003ac2da400eb0783003ac05bc00eb04b5003ac01d4011701570045c1c4c0117003b0045c022c017f0297005fc0294017f083b005fc0f0c017f00bb005fc1b5c017f09b1005fc1f84017f0951005fc0f24017f0d29005fc05dc017f) (ReplayFast.packedGroup 0 0xeb0d2f003ac1e9400eb))))
def a7 : List (Nat × Nat) := [(0,0x1e009e), (3,0x5f9078017806000e), (9,0x1744aa80f0), (11,0x17401e0031), (14,0x55407803800e005e), (24,0x2fc95501e005e), (25,0x1dac1fc0e50700260102061), (47,0x17e0ba00ff07803800e205e), (55,0xcba554078038012205e), (57,0x2e803f81e00e004e02601220710308178076037), (58,0xaa80f007002600c205e), (82,0x1fc0e50700260102071), (93,0x6872e8038019809c04c02000c205e02800c002200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa58451802960eda00a58399802960e6201e48017c00bc014b06df003a400be0026002f8697800be0efe002f83c1800be0002002f80b1800be0dc2002f84b6800be0f2a002f83ee800be12f6002f84b9800be1882002f800e800be002e002f841b800be05ce002f8633800be16d2002f83d3800be0f4a002f84cc800be18be002f801780296014a00bf815d802fe0fa200bf8188802fe07d200bf82f5802fe0bba00bf85e7802fe046e00bf8530802fe143600bf808681a3a014b001d0052c00bc014b00010052c34bc014b077f0052c1e0c014b0c410052c317c014b07dd0052c25cc014b09990052c004c014b01630052c1b84014b096d0052c1e54014b097b0052c1dec014b07750052c005c014b05bb0052c12b4014b028d0052c319c014b0b690052c05bc014b04e50052c00c4014b02970052c022c014b00c10052c0324014b00cb0052c0334014b0a5f0052c12dc014b06d10052c26bc014b0c590052c018c014b0cf10052c2f2c0941008b83bd8022e106e008b80378022e133a008b83ff8022e07d2008b81538022e0546008b82ee8022e016a06188037c1a0414410063814b8018e1a5e006383c18018e0002006383ca8018e0efe006386338018e135e0063862c8018e078e0063804c80f22006308b70018c23fc0fa5002f8697800be0f4e002f841b800be0f4a002f8264800be0842002f848c800be133a07fe800ec004c003b0001000ec34bc003b0837000ec0b9c003b03f9000ec15ec003b0781000ec1dfc003b0783000ec1b04003b025b000ec319c003b016f000ec0074005f01870017c3484005f0bd70017c01bc005f00750017c258c005f00a50017c12bc005f0a8d0017c00bc0063069d0018c0aa4006301270226400be0002002f8697800be0efe002f800e800be18ce002f80b7800be030e002f85eb800be0026002f8052800be095e002f8546800be0f4e002f83d2800be0116002f825b800be136e002f803a800be0f06002f83ee800be0f2a002f8367800be1392002f8017800c6079200318690800c6052e003181e3800c601320031800b800c60e2600318031800c6125200318360800c60f020031812d800c612c600318037800c6006200bf841b802fe05ce00bf81fc802fe16d200bf80c4802fe017e00d982ac803660a9e00d984e68036609fe00d9807180366195600d9848983132017f0d2f005fc1dfc017f0001005fc1f74017f0c67005fc30b4017f0b830626402961a5e00a583d2802960f4e00a5800980296011600a5825b80296136e00a5863380296000200a583c1802960efe00a583ee802960f2a00a5800e802960d9e00a584e480296005e00a581e4802961a4200a5814b80296078e00a5804c80296006200a5800b8029616d200a580c48029616d600a585a58313201170c670045c000401170d2f0045c1e0c0117077f0045c1f74011707950045c0074011706cf0045c27240117002f0045c0f2401170d210045c0a5c011703c70045c02640117025d0045c05bc0117025b0045c061c01170bd70045c01d40117034f0045c004c011700170045c2e9c0117015d0045c00c401170b690045c2f24011706f50045c0344011709550045c0f4401170b650257400be003a002f8697800be0efe002f8633800be02de002f80c3800be17ae002f803a800be00de002f8000800be0f06002f83ee800be0f2a002f8367800be1392002f8690800be0026002f800b800be0f4e002f83d2800be10aa002f845b800be1406002f817e800be1052002f81f4800be005e008b85b980a9200eb0001003ac1b3c00eb0d2f003ac1dfc00eb07dd003ac1e0c00eb0795003ac1b8400eb08f3003ac237400eb059b003ac1c6400eb08a5003ac166412b9006f8000801be1a5e006f83c1801be0efe006f83ee801be0f2a006f800e801be0d9e006f84e4801be1a42006f80c3801be0026006f800b801be174e006f841b801be05ce006f81fc801be18ce006f85b4801be0f02006f83d3801be0d82006f83d2801be0312006f812d801be0842006f830e801be116e006f84ce801be1252006f814b801be0792006f8414801be078e006f80fa801be0416006f804c801be139a006f808b801be010e006f8037801d60896007584b1801d614ea00758293801d609fa0075817f801d601e600758082809d200df0c670037c000400df0d2f0037c1e0c00df077f0037c1f7400df07950037c1b3c00df09c90037c0f2400df0d210037c0a5c00df03c70037c026400df01f50037c2da400df016f0037c1b8400df08f30037c237400df015f0037c056c00df054d0037c2f2c0ba5001d8018800760026001d800b800761a5e001d83c1800760002001d83ca8007602c6001d841b8007605ce001d86338007616d2001d83aa800760f02001d83bf800760f4e001d83d28007602de001d800e801be00be006f8037801d6080a007584d0801d6178e007585ee801d609ee0075815d801d618aa0075845b801d61252007584c4801d60b0a007581f4801d6014a0075814b801d6054e00758109801d600ea008b84a88022e12a6008b80b28022e0dae008b840a8022e096e008b863f8022e070a008b80f78022e14fe008b804f8022e0f3e01dc803ac319c00eb0829003ac004c00eb0017003ac34bc00eb0b69003ac20dc00eb0189003ac05bc00eb049f003ac180400eb0a9701e3401be0026006f8018801be003a006f802f801be002e006f8697801be0efe006f8000801be0fba006f83c1801be0f2a006f8633801be16d2006f83d3801be0f4a006f80c4801be1222006f803a801be12ee006f83c9801be16ce006f80bb801be0b12006f8627801be095e006f80378022e0e26008b80178022e052e008b81e48022e16d6008b81e38022e16960c4c8037c004c00df0d2f0037c000400df07830037c1e5400df077f0037c1f7400df07930037c2d9c00df05890037c313c00df04af0037c25dc00df01770037c00c400df00170037c319c00df0b690037c1d5400df06c10037c05bc00df04b70037c01bc01170b430045c255c16c9) (ReplayFast.packedGroup 3 0x3c7006ec026401bb083f006ec2db4189900d9845b80366182a00d9817e80366182e03e88068c34bc01a3001d0068c00bc01a300bf0068c1b0401a307810068c096c01a300010068c1dfc01a307830068c348401a309630068c1f7401a307950068c1b3c01a309c90068c029401a30bc70068c057401a30c670068c05bc01a30bd70068c097401a3034f0068c1ae401a307a70068c1e9401a308ad0068c1bd401a300d1006cc0cf401b302f5006cc093c01b3033b006cc0e3401b3074b02bc40326005e00c9800e803261a5e00c9841b8032605ce00c981fc803260f4e00c983d28032613fa044a805fc0294017f07a7005fc20dc017f07a5005fc2704017f080704d0402960f4e00a5841b802960f4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13006dc034401b704b7006dc032401b70001006dc34bc01b70783006dc1dfc01b707dd006dc1e5401b7001d006dc00bc01b700bf006dc1b3c01b709c9006dc348401b700a5006dc2f1c01b7015d006dc1dec01b70017006dc319c01b70b69006dc12bc01b704a7006dc297c01b70061006dc036c01bb00d9006ec0a5c01bb03c9006ec0a4c01bb) (ReplayFast.packedGroup 0 0x1b7))))
def a8 : List (Nat × Nat) := [(14,0x15501e005e), (23,0x15501fe0f0), (24,0x32e83940c205f), (49,0x32e03c012203f), (55,0x35885801f80f8070014004001d), (58,0x8003fc1e00e1), (69,0x5801f80f807283800e206102f808003a019), (82,0x7f03940c205f), (95,0x7f03941c005f), (100,0x15501e0070), (104,0x15501e0091), (108,0x19742e00fe07283840e2030), (109,0x15501e009c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfd0003c0074000f09950003c001c002f0775000bc02fc002f0777000bc1de4002f06cf000bc3484002f002f000bc2724002f0963000bc1684002f0609000bc16fc002f0613000bc1854002f059f000bc005c00bf0b73002fc22dc00bf099d002fc161400bf0c17002fc0a9c00bf0297002fc0f2400bf0801002fc18d400bf03c7002fc10ec00bf053b002fc03ac00bf065d002fc163400bf011702164001e1a5e000783d38001e0026000783d28001e003a000784ca8001e17fa0007803c8001e0efe000780008001e0fba000783c18001e0f2a000786338001e16d2000783c08001e106e000783608001e10aa000780c48001e04b6000780038017e0d9e005f86908017e1392005f84b18017e16e6005f80178017e0b42005f83048017e0c2a005f82cf8017e002e005f845b8017e182e005f81538017e052e005f83288017e0a96005f81498017e078e005f80f68017e02d2005f84718017e189a005f808b8249a005f00010017c34bc005f077f0017c1e0c005f0d210017c1e9c005f00130017c1e94005f001d0017c2654005f0c670017c2154005f07dd0017c1e54005f06cf0017c2724005f0b730017c1b04005f07810017c096c005f09630017c2ff4005f028f0017c15b4005f02930017c0364052d000786978001e0f4e000780098001e0f4a0007800e8001e132a000785fe8001e00f2000783bf8001e0002000783ee8001e18ce000785b48001e0f060007841b8001e10aa000780c48001e13f6000780948001e000e002f82d0800be0c12002f800b800be116e002f84ce800be0b0a002f814b800be0526002f80178017e02ae005f83898017e00be0063836b8018e1362006384a88018e0b12006385b98018e189e006386408018e096a006383488018e1076006386948018e14c6006381e88018e100604c6802fc319c00bf002f002fc1c4c00bf0157002fc34bc00bf0013002fc001c00bf05a1002fc22dc00bf0297002fc005c00bf0837002fc167c00bf0bfd002fc1e9c00bf07a5002fc007400bf0995002fc27ec00bf0129002fc1dfc00bf0001002fc1f7400bf0163002fc2da400bf0783002fc12bc00bf0693002fc169c00bf0c77002fc17bc00bf0c79002fc191c00bf00c1002fc1ecc17d1002f8697800be0026002f8003800be0b42002f845b800be052e002f8149800be002e002f841b800be0b3e002f830a800be0c26002f82df800be0c12002f85fe800be0f4e002f83d2800be003a002f84ca800be13f6002f8094800be0f06002f8000800be0f2a002f8633800be16d2002f83bf800be0312002f825b800be135e002f862c800be00c6002f81e3800be0792002f80178017e00e6005f806f8017e0096005f83e68017e191e005f82398017e17d2005f82c68017e03e204ec8017c0004005f0d2f0017c1dfc005f07830017c3164005f03c90017c0a5c005f07950017c26bc005f03c70017c1b44005f02930017c004c005f0bfd0017c1f74005f0c670017c2da4005f07550017c1e9c005f06c10017c1e94005f016f0017c2de4005f0b430017c255c005f087d0017c05b4005f0d0b02f74001e1a5e000780098001e17fa000783d38001e0f4a0007800e8001e132a000784fd8001e0252000783c18001e0002000783ca8001e10aa0007814c8001e052a000781488001e18ce000785b48001e0efe000780c48001e051e000782b68001e052600078003800be052e002f8389800be116e002f847f800be0b2a002f817e800be0832002f84d7800be07d2002f8163800be0d2a002f8090800be1622002f849582fa2003b0d2f000ec004c003b0bfd000ec1dfc003b0001000ec1f74003b0783000ec1e54003b0163000ec1e9c003b0837000ec1e94003b06e1000ec3104003b0973000ec017c003b09fb000ec2664003b0c5f000ec0074005f002f003ac167c00eb097b003ac25b400eb04e5003ac0a9c00eb02a3003ac177400eb01ef003ac022c00eb0213003ac12fc00eb0237003ac208414c5005f836f801d2005f0d2f0017c004c005f0bfd0017c0074005f05a10017c017c005f08b70017c0a5c0525001d8000800761a5e001d83bf800760f06001d86208007618be001d83ee8007612e6001d84cc800760f4e001d8009800760f4a001d84fd8007617fa001d803c8007610aa001d814c80076052a001d814880076051e001d82b6800760526001d814b80076116e001d82ec800760bf2001d83408007600de001d807282a5200270d2f0009c00740027002f0009c02fc002700c90009c004c014b02fd0052c0fa4014b0c17006e4004e0002001386978004e0efe0013800e8004e005e0013805f8004e18ce001380b78004e014a001385eb8004e01b6001385468004e0192001383608004e0f020013812d8004e0f06001386908004e12c60013841b8004e05ce001381fc8004e133a0013800980346182e00d1834e8034607d200d184008113200270d2f0009c1e9c002707a50009c24a40027099d0009c0004002707830009c1dfc002707dd0009c1e540027001d0009c00bc002700bf0009c1b3c002709c90009c004c01a300170068c1b0401a307810068c096c01a30d210068c258c01a300c90068c036c01a307e10068c05dc01a300d90068c0f2401a302970068c319c01a3016f0068c029401a30bd70068c2a3401a300d10070c12dc01c30bc70070c0ff401c308370070c0b9c01c303f90070c2da401c301890070c037401c303e90070c156401c308010070c273c01c304ff0070c113401c300e30070c2f3c01c303ff00f240376000200dd8697803760efe00dd83c180376003a00dd801780376017e00dd869080376002600dd800b803760d8200dd83c08037604b600dd84b180376019200dd83678037601b600dd83f08037602ee00dd806c80376052e00dd81e380376052600dd86338037602de00dd80528037617ae00dd85468037602c200dd83bd803760eea00dd83ee80376054a00dd815380376170600dd83218313201b30783006cc062401b308b7006cc23fc01b300d9006ec048416b9) (ReplayFast.packedGroup 3 0x62b0017c103c005f021900d2400760002001d80b7800760dce001d84b280076129a001d8147800760526001d814b800760542001d8424800761096001d814e8007612de001d8465800760fde001d8414800760532001d815e80076031a001d814a80076058e001d8161800760c8a02c0800bc0004002f06e7000bc2594002f094d000bc1ec4002f07b9000bc05dc002f08f9000bc0c94002f0013000bc217c002f07d7000bc1fbc002f086f000bc0984002f026902bf4004e05320013864980b1a000f01930000c319c00030d2f0000c096c000301890000c2154000307a50000c1b04000308370000c1e9c000307830000c1dfc000307810000c2da4000300010003c1e54000f07dd0003c004c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6e70017c1fbc005f018d0017c0bf4005f03e90017c2c14005f02a70017c232c005f09650017c2534005f07b10017c1ee4005f07990017c2514005f01410017c1d44005f031b0017c183c005f02a30017c1cec005f02610017c08dc005f07b70017c0d04005f030d0017c0664005f03890017c0834005f01830017c1a34005f048f0017c043c005f) (ReplayFast.packedGroup 0 0x5f00010017c1f5c005f086f0017c0644005f))))
def a9 : List (Nat × Nat) := [(0,0xf0), (3,0x71), (9,0x1978bf20ba05b027807e02f), (11,0x2fc83fc1c80d4058027807e02f), (14,0x3581744aa80ff072035016002f), (23,0x1ac41fe0e406a033416009c04202000c2010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd837380336033a00cd83dc80336032e00cd810680336019200cd83dd803360d8a00cd836e80336134a00cd838080336064a00cd83788033602ca00cd80ca803360dd600cd856580336153600cd80638033601f600cd85ab8033601420ae88064c05c4019300630064c0a3c019302930064c0a5c019308470064c1014019300790064c214c019302990064c0a54019307270064c1cac019305890064c0324019b006d0066c01c4019b02c30066c21b4058100c9800080326051e00c9814980326052e00c9842380326080a00c9803c8032610a600c9800980326057a00c9814c80326058e00c98106803260e5200c9839a80326140600c984148032602de00c9814a80326052200c985238032605fa00c981f480326132e00c980be803260dce00c9805280326145200c9804580326088e00c98151803260e2e00c983db8032617da00c984e38032610ee00c984b880326142200c980c6803261a0200c98160803260816052c8052c214c014b02990052c0a54014b02910052c0594014b0cf30052c2d2409d5008b811b8022e032e008b85658022e153a008b807d8022e015e0458803cc000400f30729003cc0a3c00f30293003cc0a5c00f30735003cc291c00f30847003cc0bf400f303e9003cc214c00f30299003cc0a5400f30419003cc24b400f30727003cc05f400f306e7003cc067400f307b9003cc1ff400f306e3003cc1fa400f30a43003cc1acc00f306c5003cc1c0400f302a3003cc0a9c00f302c3003cc0af400f3061b003cc059400f30237003cc222c00f3025f003cc2b2c00f30a9d003cc299400f30477003cc03ec00f300af067f4018e0002006380b88018e051e006381498018e052e006383738018e033a006383dc8018e0f62006384a68018e12ca00638031801e614a600798370801e60f7e00798192801e60e0200798625801e6032a007980b2801e60da20079836b801e6011600798039801e6058a0079817e801e60532007981f4801e610be00798503801e600f206568045c0004011706e70045c05c4011706e10045c1c04011706d70045c1b44011701650045c1ee4011707b10045c0c94011701950045c1efc01170c4b0045c25940117094d0045c294c0117028f0045c0a4c011702970045c06740117001d0045c0bf4011704050045c0fa401170a070045c195c011700790045c217c011707f70045c1fe4011708af0045c0a64011702bd0045c291c011702c70045c102c011700990045c2b2c0117020d0045c0334092500798000801e6080a007980b8801e60dce007984b7801e6119600798017801e61776007984df801e604260a9a8031c000400c706e70031c259400c7094d0031c1ec400c701710031c0a3c00c702930031c0a5c00c707b90031c018c00f30073003cc0bf400f30405003cc0fa400f300790045c217c011707f70045c1fe4011702990045c0af401170a470045c0b14011702c70045c2e6c011706e50045c0a9c011703250045c1c04011709a30045c0834011701950045c0594011702370045c0dfc0117046f0346401e6000200798373801e6129a007983d8801e602e200798147801e612de007983eb801e611960079803a801e600ee007981ec801e60dca0b50803bc0b0400ef00770161401d6000200758039801d605fa007581f4801d6160a00758153801d60fae00758437801d60dce007583f7801d612de007583d8801d60f7200758017801d610d20075803a801e60e5e00798497801e60d8600798151801e6063200798135801e60e76007983f3801e60f6e007980d5801e6034200798438806c200eb0001003ac1b9c00eb0073003ac00bc00eb0869003ac0bf400eb03e9003ac2c1400eb02a7003ac1f5c00eb086f003ac1fbc00eb08cb003ac259400eb094d003ac1ec400eb07b9003ac1e6400eb0945003ac340c00eb0751003ac0c6c00eb060f003ac0a8c00eb030d003ac098400eb07e7003ac0c9400eb02c5003ac06bc00eb01ad003ac069c00eb01a1003ac05dc00eb0299003ac1ce400eb0aff04ee401ce000200738373801ce129a007383d8801ce05260073814b801ce054200738424801ce053a007383eb801ce053200738162801ce0dca0b508031c000400c706e70031c259400c7094d0031c05c400c7016f0031c007400c704050031c018c00e7085f0039c22bc00e702990039c0a5400e702c10039c01ac00e702c30039c1acc1279006380008018e02e2006383738018e12de006384658018e00be006380368018e00e203be802fc000400bf02fd002fc0fa400bf0171002fc2c1400bf02a7002fc1f5c00bf086f002fc1b9c00bf07ef002fc232c00bf096f002fc253400bf07b1002fc1ee400bf002f002fc1d2400bf0869002fc017c00c7072f0031c24bc00c706c30031c0a8c00c703190031c16ac00c702370031c09a400c7026b0031c160400c703410031c1cec00c7017f0031c065400c707b70031c261c00c7030d0031c2ee400c7020d0031c02d400c702ed0031c13ac00c70c9d0031c01ac07b9005f80008017e0dce005f80b88017e005e005f84348017e0e92005f83eb8017e10de005f80c88017e0fde005f80c68017e05fa005f81f48017e160a005f81538017e1196005f84b78017e12ca005f84a68017e0f62005f83dc8017e0f32005f84a28017e1a06005f80a08017e0d76005f83918017e0636005f81518017e061a005f85dc8017e04c2005f81068017e016a005f81a08017e091e005f80cc8017e0732005f807b8017e021e005f81ab8017e05de005f81a28017e02b2005f80b28017e06fa09868017c0004005f07d70017c21bc005f01910017c1b9c005f07ef0017c0634005f02fd0017c0fa4005f0b050017c0a9c005f096f0017c2534005f07b10017c1ee4005f002f002fc1cbc00bf092f002fc1b0c00bf02a3002fc0c6400bf05ab002fc08dc00bf0269002fc09ac00bf0581002fc0d0400bf073b002fc05fc00bf0195002fc1edc00bf0987002fc0c3400bf020d002fc0c2c00bf010f002fc0bac00bf021f002fc08740345) (ReplayFast.packedGroup 3 0xd98346803660a8a0a648068c000401a3016f0068c214c01a302990068c0a3c01a302c70068c0a5401a302910068c0a4c01a302970068c1ca401a307350068c280c01a308470068c1c9c01a3072d0068c265c01a3017d0068c05c401a306e70068c1cfc01a308ab0068c0d1c01a302c10068c102c01a301950068c01c401a3006b0068c082401a302c30068c1acc01a3081b0068c240401a30c9b0068c111c01a301770068c1b7401a308cf0068c0af401a30081024940336000200cd80318033610a600cd814c80336051e00cd80b880336052600cd814b80336108e00cd82028033600f200cd8163803360e5200cd839a80336148e00cd817e8033607d200cd8501803360e4e00cd83908033602fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc9814a80326083200c98496803260e4e00c983908032602fa00c9837380326033a00c983dc8032601a200c9815380326041a00c9806480336019a00d98362803660dba00d984d2803660e0e00d98380803660de200d9811b80366065600d980b2803660d8e00d980c680366159600d9816080366063600d9821a80366021600d984a7803660316) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc980318032610a600c9814c80326051e00c980b880326052600c9814b80326108e00c982028032600f200c98163803260e5200c9839a80326148e00c9817e8032607d2) (ReplayFast.packedGroup 0 0x3260002))))))
def a10 : List (Nat × Nat) := [(23,0xd620ff072035016009c04202000c2010), (47,0x35883fc1c80d404f021010006102f00c405e010), (49,0x5d12aa03fc1c80e006a02000bc031), (57,0x1ac0bf20ff072035016002e), (58,0x5f92aa03fc1c80d40580278108080030817805c010), (59,0xbf45d105602a0062011), (60,0x5d107f83901aa0b705802000c205e), (69,0xd6208003e81e40c205402800ec06e020), (82,0x3541740b604f0184042010), (100,0xba255407f83901c009e040017806202f), (104,0xba255407f83e41aa0b604f018406202f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78d0072c107401cb01f90072c1c9401cb066d0072c07ac19b900e3817e8038e083200e3842e8038e113e00e3855d8038e086200e381b08038e009a041e8070c000401c3016f0070c0a3c01c302930070c0a6401c302bd0070c0a5401c302c70070c026401c302c30070c135401c30a0d0070c029401c302150070c012c01c300690070c063401c303710070c0644066500df80008037e02de00df81478037e052600df814b8037e0f7200df81508037e109200df814e8037e0fae00df814c8037e057a00df814a8037e058e00df804c8037e058600df826a8037e141a00df80528037e042a00df80258037e00d200df80c68037e06e200df80c880cca004700010011c05bc004706e70011c25940047094d0011c1ec40047028f0011c0a4c004702970011c0674004707b90011c0074004702fd0011c1064004704050011c0fa400470023006fc2bcc01bf02a7006fc05dc01bf0967006fc236401bf0b05006fc0a6401bf02bd006fc08e401bf014d006fc1fdc01bf07f9006fc1d4c01bf06bd006fc24ec01bf0295006fc0b1c01bf01f5006fc286401bf0829006fc26f401bf02b5006fc227c01bf02c1006fc102c01bf0c87006fc021c01bf0209006fc01f401bf0195006fc088c01bf0341006fc0f0401bf024f006fc296c01bf0389006fc097c01bf026f006fc09a401bf0477006fc0d2401bf022b00524008e00020023800e8008e05fa002381f48008e0dce002384b28008e129a002381478008e05260023814b8008e033a002380118037e0dc200df85038037e0e0200df80b28037e01a200df842f8037e0fee00df83fc8037e053200df815e8037e137a00df85238037e011602c68068c000401a306e70068c1f5c01a307ef0068c018c10dd002380008008e003a0023820c8008e05fa002380b78008e0dce002384b28008e129a002381478008e05260023814b8008e0f720023800b8008e01a20023811c8008e029a0023842f8008e0fee002383fc8008e1276002384578008e072e002384148008e05320023815e8008e137a0023844f8008e052a002381638008e03ea0023850c8008e0582002381068008e0816002382af8008e0cba002380338008e010e002382ea8008e032a002380778008e13ca0023823b8008e0782002381f38008e0e2a0023834c8008e004600df81a68037e031a0b1a8068c000401a3028f0068c005c01a3001d0068c0bf401a303e90068c106401a3016f0068c1b9c01a309650068c253401a3096f0068c1f5c01a308cb0068c1fbc01a3086f0068c063401a301910068c029401a3085d0068c230401a308c30068c20a401a302a30068c032401a303d70068c2adc01a30a190068c086401a303db0068c01a401a302c30068c135401a3004b01b84032602de00c9814a803260b5e00c9803382822014b028f0052c0a4c014b02990052c0af4014b05af0052c0b1c014b006705064018e0002006383d88018e0dce006383dc8018e11f2006381928018e04d200638130815fa00af0007002bc000400af028f002bc0a4c00af0297002bc1b9c00af019d002bc1ee400af0171002bc018c00af00c9002bc265c00af0853002bc0a6400af00dd002bc015c014b02c50052c1e84014b06e50052c263c014b08bb0052c162c014b00d90052c15fc014b05290052c09bc014b095f0052c1c1c0645005780008015e051e005781498015e052e005780b88015e00c6005780648015e01ba005784298015e05320057814a8015e108e005782028015e00ae00a58340802960e7e00a584558029601a200a58160802960dc200a58035802960f5200a5835980b0a00af0001002bc0a3c00af0293002bc0a5c00af0847002bc106400af02fd002bc1ca400af0735002bc24b400af089f002bc214c00af0299002bc0b1c00af02b5002bc0a5400af0a03002bc1c9c00af0721002bc265c00af06e7002bc1d2c00af08ed002bc0e0400af00cd002bc33b400af0939002bc130c00af0199002bc0af400af0177002bc1b8400af0191002bc0b0c00af02af002bc07d400af006d002bc01ac00af00570052c0854014b008d0052c029401bf02c1006fc024401bf03a7006fc284401bf0a8b006fc1e34035100dd800080376108e00dd8393803760dce00dd80ce803760fd200dd852181a02019300010064c05c40193028f0064c1b9c019300c9006ec036c01bb08d9006ec2e6c01bb029901624036e000200db80398036e0dce00db856b8036e0d0200db83728036e118600db814c80b12019300010064c1b9c019309650064c2534019301710064c05bc0193001d0064c032401b70681006dc259c01b708d9006dc2c1401b70299006dc0a5401b702c1006dc01ac01b702c3006dc1acc127900c980008032602de00c980b8803260f7200c983a580326118600c98497803260e1200c9814c803260e5e00c9814a80326115e00c9849e80326058200c9803580b0a00c700070031c000400c701710031c0a3c00c702930031c0a5c00c706e70031c067400c707b90031c018c019309970064c214c019308470064c0a64019304050064c01e4019300c9006dc0b1401b707a1006dc1b9401b7098f006dc22ec01b7058b006dc036401b7057f006dc14a401b7026f006dc257c01b70707019140366000200d98372803660dce00d981318036608f200d98195803660e0e03248064c0004019300630064c214c019302990064c0a3c019301710064c0a4c019302970064c211c019304050064c01e4019302c70064c0a54019302910064c1ca4019307350064c291c019302fd0064c0fa4019306e70064c1ee4019300c9006cc058c01b306d9006cc1b8401b30701006cc0c8c01b30325006cc066401b30195006cc033401b302a3006cc036401b702a7006dc22ac01b70901006dc0b0401b706b3006dc01ac058500d980b280366032e00d9810680366159600d9854d80366021600d983158205a019b00010066c214c019b02990066c0a54019b07270066c1c84019b01710066c24e4019b097d0066c0b0c019b06c70066c01ac0581) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe580bb80396147e00e580648039600ce00e580658039600d200e5808480396031a00e5830680396193e00e581998039607aa00e58415803960b2600e583cc803960bd200e5853580396078200e581518039604f200e5850e8039608ee00e580ff8165a01ab0001006ac05bc01ab06e7006ac253401ab028f006ac0b1c01ab040b006ac0a5401ab04d5006ac0b0c01ab02c1006ac1ee401ab0965006ac038401ab08c1006ac20a401ab00df006ac0bf401ab0419006ac217401ab089f006ac0ad401ab03e9006ac038c01ab02a3006ac2e1401ab0177006ac032401ab09ed006ac063401ab0305006ac035401cb00690072c021c01cb00ab0072c0ccc01cb004d0072c20ac01cb01910072c178c01cb) (ReplayFast.packedGroup 2 0x356000200d5837380356129a00d5814780356058e00d5814a80356058200d5810480356058600d58148803560f7200d584b2803560fae00d5807080356118200d584148035601be00d5817e80356083200d5842e80356113e00d5846a80356113200d581f48035602de00d580ce8035601aa00e5857980396054e))))
def a11 : List (Nat × Nat) := [(17,0xba255407f83901c00d4058020006002f), (43,0x1744aa80ff07203800bc031), (49,0x1fe0ed07483901a80be), (82,0xcbc5d105d02d815c0ac05401a007c030), (100,0x6b131b174416c0ac05402780d006401f00c005e004), (102,0xba20fd06a82f806202f), (104,0x1fe0e406a02f8160084), (106,0x31b1744aa80ff07203501580a804f0240108080030817806002f), (108,0x3fc1dc0e705802bc14e08e), (109,0x5f907f83e01c80e006a02c010202e), (110,0x19741fe0e006a82dc160081), (111,0x1ac0ba210007203501740b605602a006002f), (112,0x1978ba210007703401740b605602a006002f), (113,0x6b132f82000fa07901b80c005e02d014809804800e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa470045c1c3401170b9b0045c1b94011702a70045c1c0401170b850045c0594011500758000801d60046007583d8801d600ae00758147801d60dce007580ce801d60f72007583eb801d6149e00758465801d600ea00d58386803560e8e00d581628035607b200d5814c80356052200d5816080356058600d5826a80356053a00d581508035605fa00d582028035607d200d5846a8035601aa00e5837080396147600e5850380396189600e5832b8039601c600e585618111201ab0001006ac0a3c01ab070d006ac0b1401ab0299006ac235401ab085d006ac0a7401ab02a1006ac0bf401ab02b5006ac0fa401ab06e7006ac259401ab03d7006ac0f6401ab02c3006ac085401ab094d006ac0f8401ab02c1006ac082401ab08c1006ac07d401ab04d5006ac0a4401ab0747006ac221401ab07b1006ac09ec01ab028b006ac067401ab07b9006ac035401cb00fd0072c0394020b0af30082c1d04020b07450082c03bc020b02bf0082c03dc020b041f0082c11fc020b00830241403be041200ef80fa803be110a00ef82c4803be059200ef83e5803be051200ef816e803be05b200ef8142803be020a00ef80c7803be0b7a00ef81c8803ba020b02e10082c1064020b02090082c0abc020b041f0082c097c020b00430082c0e54020b02cf0082c0b44020b02830082c0a04020b02d70082c09fc020b02db0082c0adc020b02870082c1c7c020b071d0082c0b8c020b0791016f40396000200e5817e8039607d200e5820c80396042a00e581048039603ea00e58386803960dce00e584a68039612ca00e582c4803960f6200e5813d80396051600e583dc8039601ca01058076804160546010585c28041608ee0105820f804160e96010583a28041604be010582de8041601ee010581c880416057e00ee807ec201401fb09590223403de042a00f782d1803de012a04848077c0b2c01df02d30077c0b5c01df02db0077c0a1c01df02c90077c1f2c01df02890077c0b7401df02e10077c0b6401df02d50077c0b3401df02810077c09fc01df02b70077c1c7c01df071d0077c0b8c01df0791016f403b6041200ed8021803b60b9200ed8076803be0106007a8072c08dc01cb06790072c0c3c083d00d5814e80356054200d5817e8035607d200d580bb80356013600d580718069a00eb0001003ac1b9c00eb08cb003ac293c00eb0023003ac259400eb094d003ac015c00eb028f003ac01cc00eb0b05003ac1fbc00eb00d1003ac0bf400eb0419003ac101400eb018d003ac05dc00eb06e5003ac1b8400eb03e9003ac029400eb02c5003ac0f6400eb03e1003ac01d401ab02a7006ac217401ab08c3006ac0f5c01ab02c1006ac0b0c01ab067701514008e0002002383738008e12ca002384a68008e00ae002381478008e05260023814b8008e02de00238011803560d6e00d583648035601be00d5817e80356083200d5806a80396029a00e5842f80396127600e5841480396053200e5815e80396113e00e5814a80396058e00e5816080396058600e5820580396013200e58104803960a5a00e5843e803960a1e00e583b3829a201ab0001006ac1b9c01ab0057006ac253401ab0965006ac008c01ab06b7006ac1b2401ab00df006ac0bf401ab03e9006ac221401ab0589006ac067401ab00d50072c1b8401cb0a3b0072c312c01cb0ad50072c32cc01cb07df0072c0e1401cb07570072c1d3401cb0383012440356000200d583738035612ca00d5802b80356004600d5835b803560d9200d583a380356129a00d5806f80356080a00d5806a8039607ae00e583dc803960fae00e5807080396118200e5841480396113200e581598039605fa00e5820c8039610ba00e5844f8039611aa00e581f4803960f6200e58072803be03ea00ef804c803be097a00ef8033803be019600ef8034803be010e00ef804b803be01f200ef8084803be01de00f78153803de193e00f7807b803f607ba00fd81df803f60b2600fd801e803f6041200fd8535803f600fa00fd82af803f6054600fd8111803f611d200fd81f3803f6083e00fd822b803f6045600fd810380dca01ef0001007bc026401ef01f5007bc235401ef085d007bc1b9c01ef0965007bc253401ef07b1007bc1ee401ef0215007bc012c01ef064b007bc023401ef015f007bc08a401ef0199007bc0f2c01ef089b007bc0d0401ef0195007bc051c01ef057f007bc11dc01ef078f007bc011401ef0343007bc124401ef0185007bc088406e900ef804c803be03ea00ef817e803be083200ef842e803be113e00ef846a803be113200ef8106803be0cba00ef823b803be083e00ef807b803be077e00ef801e803be0abe00ef803e803be032a00ef8077803f602b600fd81e0803f607ce00fd838a803f60d3200fd81aa803f6044a00fd80c080dd201ef0055007bc083401ef0197007bc026401ef01f5007bc085401ef064b007bc023401ef0229007bc17fc01ef068d007bc226c01ef0207007bc03bc06f100f38160803ce058600f38282803ce10fa082a8072c000401cb06e70072c259401cb00570072c008c01cb06b70072c1b2401cb07470072c253401cb00df0072c101401cb00d50072c0f5c01cb07b90072c1f5c01cb00e10072c230401cb08290072c0bf401cb04190072c217401cb089f0072c0a7401cb03e90072c0f6c01cb030d0072c0a4401cb02c10072c0b0c01cb04d50072c038c01cb01770072c1d0c01cb07410072c27b401cb051d0072c019c01cb0b090072c055401cb000f0072c164c01cb00370072c00ec01cb03d30072c20ac01cb01b30072c189401cb04f30072c2ccc054d00e380008038e0f6200e380ce8038e0f7200e3832b8038e170a00e3811b8038e0cde00e3824c820aa01ab0001006ac1ee401ab06e7006ac253401ab0965006ac1f5c01ab00e1006ac230401ab0829006ac037c01ab02fd006ac0fa401ab016f006ac1ec401ab028f006ac067401ab0295006ac0b1c01ab02c1006ac0b0c01ab04d5006ac102c01ab00d50071c1b8401c70a070071c038c0cad) (ReplayFast.packedGroup 3 0x758149801d6052e00758373801d6033a00758363801d6143e00758045801d60b1200758436801d600ea02c28045c0004011706e70045c1b14011706dd0378401d600020075814b801d6108e0075817e801d6083200758394801d60e6a00758496801d6113e00758501801d6105200758429801d60f720075815e801d603ea0075804c801d6042a00758025801d614320075832e801d6012e0075823b801d6011a007582f0801d6117a007580cc801d60e9608ec8011c00040047028f0011c0a4c004702970011c1b9c0047094d0011c259400470023003ac01d40117085f0045c1fdc011707f90045c2124011702990045c0af4011709bd0045c0bf4011704050045c0b1c011702c50045c0fa40117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe5806a80396057a00e58362803960dba00e584d280396120200e5838080396054e00e580b280396129e00e584458299201ab0847006ac0bf401ab0419006ac1ca401ab0735006ac24b401ab089f006ac05bc01ab0645006ac21f401ab050f006ac1d9c14c900758000801d610a60075814c801d6051e00758163801d6052a00758393801d60e56) (ReplayFast.packedGroup 1 0x396000200e5814b80396108e00e5817e8039607d200e58393803960e4200e584298039602fa00e5837380396033a))))
def a12 : List (Nat × Nat) := [(17,0x2e895501fe0e4070035010005e), (58,0xba255407f83901aa0b605802a406002f), (69,0x7f82ec1700b0), (106,0x32e835407603701780b405200e), (113,0x76b32f83fc1c80d405f02000c203001680a4048011), (114,0x18d41fe0d505801840bc03701780b405200e), (118,0xb603c819c07c03701900c0052024), (119,0xe5a6b12e892601bc0d005e02e81700b605702b015006402f014007803b01b80a404800e), (121,0xcbe5fa2e884a01580a803700ec06e02f), (123,0xba03781ac07c03b01900c005a024), (126,0xba455404f024001e004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd820f8003608c6000d858d80036040603ba8004c0004001300570004c008c0013010d0004c1b9c0013094d0004c25940013016f0004c0104001306b70004c037c001301290004c1d04001307430004c1b84001301770004c0294001308c10004c20a4001302fd0004c10640013085d0004c227c001304050004c2354001303e90004c1d1c001307b10004c1ee40013004d0004c0f5c001302150004c012c001303ef0004c0184001300670004c01a4001300870004c025c001300ab0004c0024001b03db0006c07d4001b064b0006c0234001b02290006c0664001b089b0006c0d04001b01950006c0034002b02a7000ac051c002b0477000ac0114002b0597000ac1244002b0201000ac005401e7060301784003605fa000d820c80036113e000d8106800360cba000d817d80036083e000d811981c92001300010004c012c001302150004c2304001308290004c217c0013029d0004c0b04001304d50004c03cc001305770004c14740013030d0004c0f4c0013082b0004c0554001300090006c0034025704bb0095c193c025704f30095c0ab4025701bf0095c06cc025702a70095c26041665012983df82b5a009b00010026c1b9c009b00570026c2534009b09650026c008c009b010d0026c1adc009b00a50026c2304009b08290026c05bc009b00410026c037c009b02fd0026c1064009b085d0026c227c009b04050026c2354009b085f0026c0fa4009b04a50026c2214009b05890026c0a3c009b019d0026c0a54009b02c70026c0b04009b04d50026c102c009b004d0094c2bcc025302a70094c05dc025306e10094c1d04025307450094c0324025308f70094c0634025300670094c01a4025300ab0094c18340253082b0094c04a4025702a30095c29ac025702710095c29ec025703850124404a605fa0129820c804a6113e01298090804a60a1a0129820f804a60ee20129811681c92009b00010026c0a54009b02c10026c0a3c009b02c70026c2304009b08290026c0bf4009b04190026c2174009b089f0026c0fa4009b04050026c1294009b03fd0026c065c009b012b0026c2b5c009b0a070026c05dc009b00c90026c23dc009b03050026c019c009b00690026c0134160100a580008029602de00a580208029601be00a5814780296052600a5814b802960f7200a5814c80296057a00a5807080296052a00a5816380296013200a583eb80296058200a5816180296014a01298506804a6127601298419804a600ce0129843e804a60c1a0a688086c0004021b016f0086c1b9c021b09650086c2534021b001d0086c049c021b010d0094c1acc0253093d05274049e0002012784618049e11b206808086c0004021b016f0086c0104021b028f0086c0a4c021b02970086c1ee4021b02990086c0af4021b00e10086c0a54021b02c70086c0264021b07d70086c0b04021b02c30086c0294021b093b0086c0854021b004b0086c0634021b08330086c11ac021b0191019a401060002004184848232a004700070011c0004004700570011c0a3c004702930011c0a5c004706e70011c0674004707b90011c008c008309970020c214c008308470020c0a64008304050020c0104021b02c50086c1c34021b07a10086c24c4021b06e50086c263c021b08bb0086c162c021b00d90086c15fc021b05290086c09bc021b095f0086c1c1c0645004180008010610a60041814c80106052a00418148801060e52004181478010605260041814b801060e6a0041852380106125a004184238010605fa0041815a8010607d20041825280106083200418501801060e4e00418390801060dce004180ce8010607fa004183dc8010602de0041841480106113e00418086801060d6e00418364801060e8e004184428010605860041826a801060582004180208049e058e012782058049e01aa0127815e8049e0d8a0127836e8049e134a012780908049e055e0127820f8049e0292012782188049e0646012781538049e0db20127839f8049e0fea012783e38049e031a012780b28049e08a20127857b8049e008e012784058111a024305150090c01340243006901b04010600020041814b80106108e0041817e8010607d20041820c801060e520041839a80106125a004183938010610a600418126801060dce004180ce801060f7200418385801060dc6004185218010616e20041815380106057a004180938010602420041836c80106141e0041817c80106064a004181518010608ee004180ca801060ce20041811b801060082046c8093c0004024f02150093c211c024f02fd0093c1064024f07290093c1cd4024f092d0093c227c024f02b50093c0fa4024f0a030093c265c024f0a190093c2b94024f00690093c0a8c024f05e306764048600020121810a8048610a60121814c80486052a01218148804860e520121839a80486148e0121849680486108e0121817e80486056a012181f4804860832012184cb804860dce0121804e80486088e012180908049e0546012783a58049e19da0127843d8049e0bc60127802c8202a024302370090c19bc024304990532404360002010d8147804360526010d814b804360e52010d839a804361406010d841480436148e010d849680436108e010d817e80436056a010d81f48043610a6010d814c80436052a010d820c804360e4e010d83908043602fa010d8373804360f72010d803c80436058e010d803a804360582010d8072804360586010d8359804361272010d815180436020a010d815e804360dba010d8380804361202010d80b280436054e010d82d9804361596010d84a780436055e010d807d804360216010d8532804360a02010d828580f9a020b00010082c0a3c020b02930082c0a5c020b08470082c0bf4020b03e90082c1c9c020b07210082c24e4020b02a30082c214c020b02990082c0b1c020b04190082c1ca4020b07350082c24b4020b089f0082c0ad4020b072d0082c1ee4020b01f50082c0264020b08e90082c321c020b02af0082c0654020b05b30082c1cfc068d) (ReplayFast.packedGroup 3 0xdf0004c0bf4001304190004c1014001303e90004c02940013085d0004c2264001308c10004c23540013089f0004c20a4001301290004c05dc001300090006c0b0c001b03bf0006c0a54001b03db0006c00f4001b02090006c0fd4001b03d70006c07d4001b055f0006c019c001b00870006c025c001b00ab0006c0654001b007d0006c0d04001b015b0006c088c001b01990006c0f04001b03e70006c0034002b02a7000ac2c54002b03d5000ac1184002b0203000ac0234002b07f1000ac014c002b0227000ac0bc4002b0789039240036007a000d81048003603ea000d820c8003605fa000d844f800361052000d81fa80036010e000d803e80036012e000d8033800360abe000d832e8003601ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d8160801360aee004d81b8801361056004d82f8801360462004d821280136015a098c800ac0004002b02a1000ac01cc002b029d000ac1c34002b02990162400360002000d8373800360d92000d85248036a001300010004c1b9c001309650004c2534001307b10004c008c001300570004c1ee40013016f0004c01040013010d0004c1adc0013) (ReplayFast.packedGroup 0 0x4d81618013609aa004d807b80136042a))))
def a13 : List (Nat × Nat) := [(4,0x2e895501fe0e407003500bc02f), (6,0x2fc83fc1c80e006a02a410202e), (10,0xd605f907f83901a802e), (17,0x1744aa80ff072038010005e), (32,0x2000e406a02d815c0a9), (38,0x65f2fd174425812805d02b0150079035817807c03b01900c005400e), (82,0xcbc5d108003901a80ba05b02b006002f), (130,0x2e884001c80d505b02c015a0a801d80c005e00e), (144,0x7d03701ac06002f016809804800e), (147,0xd6265f0800380160081), (148,0x1ac41fe0e4070035017c081)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23003ec253400fb0041003ec1b8400fb0701003ec034400fb06d1003ec212400fb0bd5025b401ee0002007b83eb801ee0962007b83db801ee177e007b85ce801ee096a007b82fa801ee18a2007b810782aba00eb0001003ac1b9c00eb0965003ac05bc00eb0023003ac253400eb0041003ac1c0400eb00d1003ac059400eb014d003ac212400eb0297003ac0f2400eb0cf5003ac0f1c00eb006505454005e0002001780048005e001a0017814c8005e0dce001784a68005e02de001780208005e12ca001782dd8005e095a001781468005e0526001781638005e052e0017815e8005e0536001784248005e10960017804c8005e053e001780688005e0dc2001782588005e00ae0017825b8005e188e0017842d8005e17d60017801482a22001b00010006c0a64001b02950006c1b9c001b09650006c05bc001b00230006c2534001b00410006c0034002f0017003ac04a400eb06e1003ac12c400eb0075003dc0f4400f703bd003dc01c400f704b7003dc015c00f70d0f003dc2f1400f70d13025a401d6000200758258801d60dce007584a6801d602de00758020801d612ca00758036801d600d60075825b801d6079e0075802b801d61a1e007585e2801d6095e007585ff812d200af0001002bc1c5c00af07b7002bc2efc00af0b9d002bc12d400af0bff02574005e0002001783738005e12ca001780b78005e0046001780068005e080a0017814c8005e052a001784a68005e00820017800b8015e07a2005781de8015e0526005781638015e00e20057814b8015e096e0057838b8015e17ea0057802f8015e0fee005783fc8015e1a12005786878015e178a0057852383402002f0001000bc1b9c002f0965000bc05bc002f0023000bc0034002f0405000bc2534002f0041000bc01b4002f006b000bc12dc002f03cf000bc1c5c002f0bf5000bc0a4c002f005f000bc005c00af04b1002bc0a5c00af02bd002bc1fdc00af07f9002bc342400af0d0f002bc1d7c00af0a47002bc32a4095d002380008008e0d660023849e8293a001b00010006c0034004702990011c0a54004706e70011c25340047016f0011c0104004709650011c0f44004703bd0011c0a4c004700710011c0a5c004704b70011c212400470bad0011c1c5c00470bf50011c1edc004704b50011c12c400470b9d0689400360002000d837380036129a000d80b7800360082000d84b28003600da000d803580036096e000d81e7800360e2e000d85fa800360526000d825880036052e000d842480036175a000d83db80036096a000d85ce8003617fe04ae8004c001c001300010004c1b9c0013019d0004c1ee40013028f0004c0024001b09970006c214c001b02990006c0034004702c50011c1c34004707a10011c24c4004706e50011c263c004708bb0011c162c004700d90011c15fc004705290011c09bc0047095f0011c1c1c0645000d8000800360012000d8429800360532000d814a800360522000d839480036051e000d814980036052e000d839a80036108e000d820280036148e000d8252800360832000d817e80036125a000d8501800360e4e000d8390800360046000d802b800360dce000d81fe800360f72000d841480036001a00758160801d6009e00758163801d600ce0075835b801d60e8e00758161801d601aa0075815e801d60d8a0075836e801d6108600758340801d60e7e007583fa801d60c42007583e3801d6031a0075836c801d602ca00758228801d615ee00758023801d6101604468033c000400cf08530033c0a6400cf028f0033c013c00cf02c70033c0a5400cf02c10033c0a4c00cf02970033c211c00cf04050033c1c9c00cf07210033c1b9c00cf00e50033c0b0c00cf01050033c24e400cf02bd0033c1a0400cf073f00454013e0002004f81478013e0526004f814b8013e108e004f817e8013e0832004f83948013e0e6a004f84968013e113e004f815a8013e10a6004f814c8013e052a004f83938013e0e42004f84cb8013e0dce004f80ce8013e0f72004f83718013e1486004f806e8013e0d02004f835b8013e0e96004f84768013e0702004f85228013e19da004f82618013e0586004f826a8013e0296004f815e8013e0e0a004f80a28013e042a004f80258013e0b0e004f82f18013e02ce004f803480d82001b00010006c0a3c001b02930006c0a5c001b06c90006c037400e9000980008002600460009802b80026051e00098373800260f62000984a68002612ca0009800480036001a004f800a8013e080a004f80948013e02ee004f83728013e0dc2004f81628013e0532004f842f8013e11aa004f80938013e0e8e004f83a28013e149e004f80008013e051e004f81628013e0532004f84608013e07b2004f81488013e01fa004f81f08013e0582004f81048013e1132004f842e8013e07ae004f80fa8013e05fa004f81f48013e0dce004f83dc8013e0586004f826a8013e042a004f80268013e054e004f80398013e0086004f80278019e0106006780498019e014e0067803d8019e032a006780788019e045e006781a08019e07ce006780cc8019e0fe2006782418019e044e07248027c0004009f03d90027c0b04009f028f0027c0f84009f00430027c1354009f02c30027c0824009f02c50027c0a64009f08c10027c1b9c009f00670027c1034009f03730027c0eac009f004f003ec054400fb018d003ec0f5400fb02f1003ec195400fb041b003ec053c00fb01a1003ec04d40cb100738000801ce05fa007381f4801ce08320073823b801ce083e0073809d801ce028e00738342801ce073e02a28033c0b0c00cf02150033c135400cf02c10033c082400cf00430033c0dcc00cf03ab0033c08ac00cf082b0033c124c00cf008502bb401360586004d810a8013609aa004d8160801360412004d842e8013603ea004d807680136083e004d82de8013601ee004d80338013606e2004d8026801ce012605f08033c07d400cf00850033c025400cf00a90033c023400cf01070033c08cc00cf089b0033c0bec0e49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d000bc12c4002f0075000bc05dc002f075f000bc1b9c002f0965000bc05bc002f0023000bc2534002f0041000bc005c010703cf0041c020c010b08490042c0a5c010b03c90042c33d4010b04890042c21fc010b02150042c01a4010b03b105334020e0002008380f98020e00120083803e8020e09620083803a8020e02ee008383af8020e0dce008384b28020e02de008380118020e129a008380208020e07fa008383f78020e00f6008380c68020e096e008385d88020e0536008384258020e109e0083842d8020e053e008382998020e188e0083825a8020e112e008384348020e0052008380238020e00b2008382578020e11020083831f82c6a00fb0001003ec1b9c00fb0965003ec05bc00fb) (ReplayFast.packedGroup 2 0x5e0002001780048005e001a0017814c8005e052a001783738005e12ca001780b78005e0046001784a68005e00820017803e8005e09620017800b801d607a2007581de801d6052600758163801d6052e0075815e801d6053600758424801d6053e0075802b801d6096e00758623801d610b60ca4800bc0004002f0009000bc0034002f))))
def a14 : List (Nat × Nat) := [(4,0xba255407f83901c005e), (6,0xcbc5d007f83901c00d4058017806202f), (11,0xd6065e2aa03fc1c80e006a02c00bc02f), (17,0x2000d405d02c015c0ad), (38,0x6b132f97e8ba20ba05b02b81580a803c81780a003e01d80dc06000e), (39,0x17441fe0e4070035416e0a804080c005e00e), (43,0x1978bf25d007203501740b6058024410801f), (51,0x2e883fc1c80e006a82c015008102f00c005e00e), (57,0xd620ff07c83901740b8033019007c03b01900c005a024), (61,0x17401c80d405d02d816009e04882100bc03e01780b4052012)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7583a3801d609d200758258801d608320075817e801d60dce007584b2801d602de007584a6801d60082007580b8801d60d6e0075825b801d617aa007584df801d60e26007582dd801d6095a00758146801d600be007581e7801d615da00758014801d6008e00758030801d601820075803d801d602ee007584fa801d606ce007584f7801d6113e007580ad801d602be007583be801d60f0a0075803a8020e08a20083815e80f1a00f702fd003dc0fa400f70405003dc1efc00f70129003dc2b2c1709005f814c8017e0e26005f81498017e058e005f80098017e057a005f85408017e0052005f80328017e08ba005f84078017e06b6005f82048121a00af0001002bc1b9c00af0965002bc05bc00af094d002bc010400af000d002bc05c400af06b7002bc002400af0747002bc12dc00af0bd5002bc221400af0589002bc1ee400af0849002bc015c00bf0163002fc1b8400bf0ad5002fc310400bf07df002fc250400bf07bf002fc1d5c00bf074d002fc0e1400bf038301244015e0002005780048015e0dce005784b28015e02de005784a68015e0082005780068015e02e20057835b8015e0e8e0057825b8015e17aa0057814d8015e053e005784248015e188e0057814c8015e052a005784df8015e09620057802b8017e07a2005f84e88017e0526005f81638017e194a02bc802bc000400af0009002bc12c400af06e7002bc259400af016f002bc253400af0041002bc003400af0171002bc1adc00af0747002bc12dc00af0bd5002bc0a6c00af029f002bc212400af0c47002bc213c00af084b002bc26fc00af0713002bc2fac00af0029002bc011c00af0061002bc01fc00af0017002bc0f3c00af005f002bc015c00f70177003dc220400f709ef003dc056c00f7015f003dc01d400f702bd003dc0f1c00f702090517401d6096e007584ee801d60d1600758449812d200bf0001002fc0a6c00bf029f002fc0b9c00bf04f7002fc0aec00bf0bb3002fc161415a1005784278015e109a005784258015e05360057814f8015e17e6005781f48015e1142005782a38015e19ce03c6800bc0a64002f0293000bc0b1c002f0a8b015e400360002000d837380036129a000d80b7800360082000d84b2800360f62000d8004800360046000d80068005e053a0017842f8005e10ba001784608005e11860017846c8005e0542001780688005e0d020017817e8005e0832001782028005e02ee001783708005e07d20017846a8005e0962001781518005e002e0057801e8015e158e0057859c8015e01960a0a801ec0004007b07b9001ec339409d1001780008005e053a001781508005e05fa001781f48005e054e0017846a8005e11820017844c8005e10be001783738005e129a001780b78005e00820017802f8005e00da001780388005e006e0017856480712001b00010006c1b9c001b09650006c05bc001b00230006c2534001b00410006c1ec4001b00090006c1ee4001b02990006c0a54001b000d000bc005c007b02fd001ec1064007b0405001ec01d4007b03d1001ec0ef4007b0293001ec0b1c007b0297001ec0af4007b003d002bc082400af01f5002bc026400af0057003dc053400f707f7003dc1fe400f7093b003dc20a400f70a19003dc26f400f7089f003dc019400f7055f003dc065400f70325003dc1b8400f704b1003dc342411e9005780008015e0dce005784b28015e02de005780118015e00ea005781e88015e05260057815e8015e052e005784a68015e0532005781638015e052a005780208015e077a0057800b8015e080a005780048015e001a005780688015e0dc2005782588015e00ae007b825b801ee188a007b84df8329200eb0001003ac005c00eb02fd003ac0fa400eb0405003ac002400eb000d003ac1b9c00eb0965003ac05bc00eb0023003ac253400eb0041003ac1ec400eb019d003ac1ee400eb0075003dc0f3c00f7007b0041c01f4010701630041c1b8401070a3b0041c281c01070c4b0041c2504010707010041c04a4010706570041c30ac010701650567401f60002007d80a6801f61052007d80f9801f6080a007d8373801f6129a007d80b7801f60082007d84b2801f60012007d8258801f61a12007d803e8020e07920083867a8020e09120083864a8020e198a0083810a8020e00ca008380348020e151e036e803ec101400fb0d09003ec12c400fb07f9003ec1fdc00fb014d003ec106400fb02fd003ec24ec00fb0a47003ec227c00fb007d0041c05dc0107089d0041c019401070a390041c31ac01070d0f025b401f60002007d83fb801f60ff2007d84de801f605fa007d81f4801f60f62007d80ce801f60f72007d832b801f6170a007d83ea801f6129e0a68803dc000400f706e7003dc253400f7016f003dc010400f70009003dc003400f70017003dc01d400f703cf003dc07cc00f702fd003dc0fa400f70405003dc259400f70023003dc0ff400f70b05003dc1fbc00f700d1003dc0a9c00f7018d003dc05dc00f706e1003dc084400f704b1003dc01ec00fb075f003ec12dc00fb0c45003ec2ec400fb09bf003ec202c00fb0533003ec2b8c00fb0029003ec011c00fb04b5003ec00f400fb080d003ec27bc00fb036d003ec21a400fb0c11003ec007c12b500758000801d6080a0075820c801d605fa0075814c801d6052a00758373801d612ca007580b7801d60046007584a6801d60082007583d8801d60b7600758256801d6051a007583dc801d6052600758163801d6052e0075815e801d60096007580fa801d601320075810a801d600ea007d80a6801f60fee007d83fc801f61276007d8414801f613da007d84de801f600ca007d804b801f6011a007d80cc801f60646007d8370801f60962007d8684823d200eb0001003ac0a4c00eb0297003ac0a6c00eb029f003ac1b9c00eb094d003ac0a6400eb02c7003ac259400eb02bd003ac026400eb0405003ac034400eb06e1003ac12c400eb0057003ac12dc00eb0c47003ac2a0400eb09bf003ac1a2c00eb0029003ac21a4162d) (ReplayFast.packedGroup 3 0x747002bc12dc00af0bd5002bc26fc00af07b1002bc067400af07b9002bc015c00bf02fd002fc101400bf03e9002fc017c00eb06e1003ac28ec00eb0a07003ac04a400eb0325003ac195c00eb0c4b003ac065400eb04b5003ac1a4400eb0213054d4017e0002005f802b8017e080a005f83738017e12ca005f80b78017e129a005f80208017e001a005f80b88017e0d6e005f80048017e0e8e005f825b8017e17aa005f84df8017e0b76005f82568017e051a005f82588017e09d2005f80418017e00be0075803a801f600fa03ce8041c0004010702990041c0a54010706b70041c05c4010703d10041c2744010702930041c0b1c01070ca5015e401d6000200758004801d600ae00758202801d6001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f81f48017e080a005f84608017e0dce005f84b28017e02de005f84a68017e0082005f85ea8017e137e005f83898017e0962005f82ef8017e1672005f85668017e1412005f80e98017e0392005f80bb8017e03e6005f80948038a00af0001002bc1b9c00af0965002bc05bc00af094d002bc010400af000d002bc05c400af06b7002bc002400af) (ReplayFast.packedGroup 0 0x17e0002005f814e8017e0542005f817e8017e10ba005f820c8017e113e))))
def a15 : List (Nat × Nat) := [(6,0x2aa03fc1c80e006a02c00bc02f), (11,0xcbc5f92aa04781740b602f008003e004), (30,0x2e803901bc0d404f02100c2021), (43,0x32f15501fe0e407003500bc02f), (47,0xcbe5d02aa04b81fe0e4070035015809e01800bc040011), (61,0x6b10b003fc1c80e006a02f80a0020), (65,0x32f15501740b605881780a002f016008003e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f84658017e149e005f84608017e1132005f84a68017e024e005f80688017e1186005f846c8017e02ee005f83728017e0546005f81538017e1592005f80e88017e157e01c68028c000400a307b10028c002400a306e70028c067400a307b90028c01d400a302fd0028c101400a303e90028c014400bf0163002fc1b8400bf0a3b002fc281c00bf0941002fc23e400bf0129002fc0c9400bf0657002fc312c00bf0237002fc066400bf0195002fc12d400bf0519002fc043c00bf062b002fc30ac1359005180008014600ea0051820280146053200518006801460dce005184b280146129a005182dd8014600120051825680146051a005182588014600a2005f835b8017e0d92005f83868017e0e8e005f81e28017e058a005f81ef8017e096e005f82748017e052e005f815e8017e137e005f85778017e0136005f801482a0200a300010028c002400a304b10028c017c00a300750028c101400a302990028c003400a306e70028c259400a3094d0028c16ec00a304ad0028c0a3400a300570028c024c00a302390028c053400a307f70028c1fe400a30d090028c021400a301770028c1b9400a303c50028c0b1400a303df0028c15a400a300230028c1f9400a302970028c0af400a303d10028c2a2c00a3093b0028c07cc00a302150028c016c00a300810028c024400a306870028c107c00a3069f0028c0144012b00f7004ac17fc012b05f1004ac1e2c0745009380008024e00ae009382588024e0532009383738024e12ca009384a68024e0f62009382dd8024e095a009381468024e149e009380688024e007a009380bb8024e0dca009381e28024e058a009381ef8024e052e0093815e8024e01260095825b80256137e009585408025600520aee8049c0004012707d70049c1edc01270bbf0049c2e74012704b50049c295c095d005f80008017e0532005f80068017e0dce005f84b28017e129a005f80b88017e00ae005f802f8024e0dc2009385298024e0e02009381628024e004600938368813ba00bf0001002fc05c400bf0057002fc01d400bf0405002fc0a6400bf000d002fc1b9c00bf0965002fc253400bf05bb002fc002400bf04ad002fc0a3400bf04b1002fc017c012702390049c0534012707f70049c1fe401270d090049c0214012701770049c1b94012703c50049c0b14012703df0049c15a4012700230049c1f94012702bd0049c2a2c012703d10049c13bc0127002d0049c020401270d0f0049c2f140127069f0049c12bc01270423025a402160002008580048021609620085802b8021600ea0085817e8021607d20085820280216001a008583738021612ca008584a6802160f62008580ce802160f720085847c80216025200858192802160cae008585c2802160e02008580cc80216032a0085826e8021600fa008581e7802160422008580428024e052e009381e48024e0ba2009381e28024e078e009380fa8024e04320093819b8024e1516009380b58024e0122008c8042c26f4010b0a470042c288c010b0a9b0042c042c010b062b040c401f60526007d800b801f6052e007d8063801f6137a0a22802fc05c400bf0299002fc034400bf005f003ec1b94058900758000801d6053200758006801d60dce007584b2801d6129a00758004801d6002a0075803a801f60dc2007d803e8021602e20085835b802160e1a008583a38021611de008581e880216078a008581ef80216096e0085814b80216057a008584df8021610920085842580216165e0ae6803ec000400fb06e1003ec1b9c00fb0965003ec253400fb0a53003ec034400fb03c5003ec2124052d00758000801d6001a0075800a801d6053200758373801d612ca007584a6801d600120075803a801f600fa0085835b802160e1a008583a38021611de008581e880216078a008581ef80216096e0085814b80216057a008584df802160536008584248021610960085857380216188e029e803ec000400fb0009003ec003400fb0075003ec12c400fb0015003ec1b9c00fb0965003ec253400fb07b1003ec1ee400fb0057003ec0f3c00fb007d0042c0534010b07f70042c1fe4010b06cd0042c1af4010b08490042c2564010b02970042c0f24010b05d10042c0f14010b03c70042c1b94010b08e50042c1c04010b03250042c12dc010b01650042c0654010b09ff0042c188c010b07a30042c00a4010b069b040c401f60002007d8006801f6002a007d802b801f6079e007d8004801f600ea007d8258801f60532007d8373801f612ca007d84a6801f6149e007d8068801f607a2007d80bb801f60dca007d81e2801f607be007d814b801f6057a007d814d801f61096007d814f801f612b2007d803e80216096e0085862380216137e0ae6803ec000400fb07d7003ec12c400fb07b7003ec2efc00fb0b9d003ec12d400fb05f5003ec3034095d00758000801d609620075800a801d60dce007584b2801d6129a007583d8801d60f72007580b8801d600ae007581e7801d600be00758366801d60d7a00758424801d6052e007582e8801d6078a007581e3801d60dca00758472801d6064a0075825b801d609de007580ca801d60f4600758359801d6096a0075837581bc200bf0001002fc05c400bf0057002fc0a6400bf06e7002fc259400bf094d002fc1f5c00bf0a4f002fc2f8c00bf04ef002fc0f1400bf03df002fc1edc00bf0bbf002fc0af400bf0b9d002fc12d400bf0a5702574015e0002005783738015e129a005783d88015e0f72005783638015e1196005780208015e103e005784f38015e0dca0057838d8015e00c603028006c0004001b06e70006c2594001b094d0006c1ec4001b00090006c0674001b07b90006c05bc001b00410006c003400af0171002bc1adc00af0747002bc12dc00af0713002bc2f5400af029b002bc0a7c00af0057002fc0a7400bf085f002fc217400bf02a1002fc311c00bf02fd002fc106400bf03e9002fc227c00bf0b09002fc017c00eb06e1003ac281c00eb0c41003ac1f7c00eb0129003ac2af40cad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x510006c0a74001b085f0006c0a84001b02fd0006c1014001b03e90006c0034007b0163001ec1b84007b0ab9001ec281c007b0c41001ec04a4007b0657001ec26b4007b01650567400360002000d802880036053a000d815080036080a000d846a800360dce000d842f800361196000d8527800361182000d8006800f60f62003d8004800f60962003d845f800f6007a005f802f801ee02e2007b8386801ee0e8e007b825b801ee00ea007b8014801ee0182007b803d8021602ee008585918021606ce008581b2802161642008580ad8021602be00858449812d200eb08c1003ac2c3400eb0aa700e14017e0002005f814e8017e0542005f82028017e11aa005f817e8017e07d2005f83738017e10be) (ReplayFast.packedGroup 2 0x2d8000800b60f6e002d8432800b6052e002d8149800b60dce002d83fe800b60fd2002d866a800b602ea002d8359800b60632002d81e4800b6192a002d81c5800b607a2002d8136800b604d6002d8487800b60036002d85b1800b6005a03b28006c0004001b00090006c0674001b07b90006c1ec4001b))))
def a16 : List (Nat × Nat) := [(6,0xaa80ff07203801a805e), (22,0x6af32e15501fe0e407003681980b70580278138091042015005e02000f807403200e), (43,0xff07203501600a9), (58,0x197caa811005702b0150030017008003e011), (62,0x1ac4cbc5f92aa03301900ba05b02000f206102f008003e004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2181638008605fa0021849680086056a00218202800860832002184cb8008602fa0021837380086033a002183638008614920021850f800860c6e002185148008607ce00218340800860042004983a58012611da0049867680126027e004980cc80126055e0049802a80c1a005b09970016c271c005b07b70016c2fb4005b00490630400460002001180058004605fa001181f480046080a00118006800460e4e001183908004600120011837380046033a001183dc800460e02001180b2800460022002d8362800b61086002d8045800b6134a002d8480800b60d02002d80b9800b60dd6002d8153800b6159e002d825a800b6016a002d811b800b6095e002d83b0800b6096e002d83b5800b61536002d821a800b6032a002d80c6800b6064a002d838380caa002300010008c1b9c002307010008c05940023000b0008c10140023000d0008c2d7c002300090008c12c4002307270008c1cd4002307290008c1cb4002308530008c05f4002300110016c00b400f70051003dc12dc00f7076b003dc017c00f70297003dc0f2400f70c95003dc0a4c00f703c7003dc23d400f70ca5003dc00a400f70065003dc024400f703cf003dc249400f7082f00154017e0ed6005f820c8017e05fa005f80b78017e0962005f84968017e1406005f844f8017e159a005f815e8017e078e005f833d8017e0bbe005f80308320a00a3000b0028c0bf400a303e90028c101400a304190028c003400a30b5f0028c002400a304b10028c1cd400a307290028c214c00a309970028c271c00a307b70028c2fb400a304af0028c12d400a30c510028c00f400a30bff0028c24b400a30a030028c0f3c00a3089f0028c150c00a303c70028c0af400a3009d0028c085c1555002d8000800b602ca002d817e800b607d2002d8202800b61152002d83fe800b60fd2002d8153800b60d66002d83a4800b60d02002d8151800b6095e002d8567800b6017a002d8376800b6096e002d83b5800b61632002d82d3800b615c2002d863480752002300010008c1b9c002307010008c05940023000b0008c003400230b5f0008c0024002304b10008c0044005b002d0028c012400a304b70028c01b400a300710028c014400bf0bbd002fc20bc079d00518000801460e6a0051839480146140600518373801460e02005180b28014605fa005181f480146080a005184298014605320051814a801460e4e0051839080146002e005180638014600a2005f81de8017e0d66005f849c8017e1202005f83408017e00fa02a68028c000400a306e70028c1c0400a301650028c101400a307350028c1ca400a3017d0028c067400a306c70028c292400a30a1f0028c25f400a30681051140126000200498202801260e520049839a80126148e0049817e8012607d200498258801260e4e004983908012610a6004984cb801260dce004984e3801260f6e004985f680126095e0049825a8012617fe0049801e80126079e004980358012607a20049849c8012610360049834080126054600498153801260cfa0cf8801ec0004007b0735001ec1ca4007b06e7001ec0674007b06c7001ec287c007b0a11001ec2acc0545002d8000800b602ca002d817e800b607d2002d8202800b60e4e002d839a800b60e52002d8429800b61072002d80be800b60dce002d80ce800b61486002d806e800b60ffa002d83f4800b6054e002d8359800b60e92002d8151800b61446002d8257800b61566002d8063800b60dda002d84e9800b6177a002d815e80a4a001700090005c12c40017000d0005c211c0017000b0016c05dc005b06dd0016c1b8c005b002d001ec0594007b0b49001ec3144007b09c70273400b60002002d8423800b6052e002d81e3800b60792002d82c4800b60526002d839a800b60e52002d8494800b616be002d8258800b60e4e002d8395800b60e42002d8373800b60aa6002d8032800b60122002d8016800f60056003d867b800f610da003d825b800f6079e003d84ff83292005b00010016c0a5c005b03c70016c0f24005b01f50016c1624005b016f0016c1c9c005b072b0016c1c84005b06e70016c00b4007b0cf7001ec21b409e1002d81e4800b6052e002d8149800b602de002d8244800b607a2002d85de800b6042a002d869a81692001700010005c0034001708470005c0a5c001702930005c1cd4001707290005c24a400170b5f0005c05bc001700090005c12c40017072b0005c1c84001708390005c05f4001706e70005c1ee4001707010005c0594001700110005c002c005b03c70016c19ec005b002d001ec022c007b0173001ec1b1c007b06eb001ec0f3c007b047b001ec12d4007b0567001ec1814007b04c1001ec07f4007b01fb001ec0124007b049b001ec0dcc007b05e5001ec0634007b07170195400b60002002d814b800b6078e002d8149800b61252002d8373800b60792002d82a9800b600ca002d8048800b60056002d867b800b6105e002d825b800b6079e002d84ff83292005703c90015c0a5c005702930015c05bc005704890015c0f44005702f30015c08540057064b0015c007c05e1000b80008002e02ca000b814b8002e0526000b80b78002e0962000b83858002e0ffa000b80458002e0d66000b83a48002e0792000b864a8002e0912000b81e88002e095e000b82e38002e121e000b800d8002e0016002b8015800b60122002d8339800b60b3a002d8180800b605e2002d8204800b60dda002d80f48156a002300010008c1b9c002307010008c0594002302970008c0a4c0023000d0008c2d7c002300090008c12c4002307270008c1cd4002307290008c1c84002309970008c20e40023017d0008c09340023024b0008c1ee400230c6d0008c1c5c002308650008c34d4002307b70008c1bb40023032b0008c12bc002304b50008c00b4002303c70008c3144002303870008c130400230011001ec082c007b06c5001ec210c007b008b001ec00ac007b055b001ec2404007b06c7001ec0544007b031b001ec1844007b086b001ec138c04f1) (ReplayFast.packedGroup 3 0x71000bc0084002f0293000bc005c052d00218393800860e56002185de8008610da03ce800bc0004002f02fd000bc1064002f000d000bc1ca4002f0735000bc24b4002f089f000bc0ad4002f0a03000bc0fa4002f0853000bc0a64002f0295000bc1c9c002f072d000bc1c84002f05bb000bc0024002f04ad000bc0a34002f06e7000bc1ee4002f0293000bc0b1c002f00170010c0af4004300650010c0244004300210022c0ef4008b09390022c0a8c008b08730022c0abc008b09e50022c16cc008b00450024c1cfc009303470024c1344009301950024c014c15d50021800080086001a00218429800860e6a002183948008614060021800b800860122002180408008605260021815e800860532))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780be8005e002e002b8028800ae096e002b83b5800ae00be002b814b800ae0792002b8149800ae078e002b847a800ae194a002b81e7800ae0052002b8032800ae0122002b8436800ae124a002a800bc0044002f06dd000bc1b8c002f0589000bc05dc002f000b000bc0034002f0b5f000bc0024002f04b1000bc00b4002f04b7000bc01b4002f) (ReplayFast.packedGroup 1 0x1780088005e0dba001783718005e0b12001780bb8005e0016001782028005e001a001785af8005e0012001782588005e0e4e0017839a8005e0e52001783958005e10a6))))
def a17 : List (Nat × Nat) := [(5,0x6b02aa03fc1c80e005802780bc02f), (8,0x55407f83901c00be05802780bc02f), (11,0x55407f83901c00b004f017805e020), (16,0x17e01aa0b204800c405e028), (30,0xed665d2e803fc1aa0a904e0260122061), (47,0x6b132f1974ba055406603201740b604f01840bc030017808002200e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f10008c100c002308a90008c07a40023036b0008c0844054d000f80008003e0016000f80048003e0962000f80068003e10a6000f814c8003e0e4e000f839a8003e0e52000f83908003e132e000f80be8003e0dce000f80ce8003e001e0011817e80046080a001181f4800460022001f83628007e140a001f836e8007e1086001f80458007e134a001f84488007e078a001f81628007e07be001f83808007e1202001f83638007e0dd6001f814b8007e02ca001f81538007e0d02001f825a8007e1566001f85118007e016a001f83b08007e0186001f82f280eba0023000d0008c0024002304b10008c002c0023000f0008c101400230011000fc33f409d100118006800460012001182588004600160011800780046132e001180088007e003e003d814b800f6078a003d80248006a003f0001000fc0024003f000d000fc12c4003f000b000fc003c003f0011000fc0bf4003f03e9000fc1014003f0853000fc0a64003f0727000fc1cd4003f0729000fc1c84003f017d000fc16ec003f04ad000fc0a34003f0a47000fc24b4003f0a03000fc00f4003f04b7000fc0144003f001b000fc0f14003f0569000fc0b14003f03df000fc1f94003f02bd000fc2b7c003f0053000fc0824003f009b000fc0204003f0091000fc24e4003f069f000fc0a8c003f001f0021c0864008707f10021c040c0087056f0021c0f9c0087004302004014e07a20053827782b9a00370007000dc000400370729000dc265c003706e7000dc0674003707b9000dc1e84003706e5000dc263c003708bb000dc006c00a700d90029c0cd400a7095f0029c15fc00a7031b0029c1c1c00a7026f026f4014600020051800480146001a005180058014609620051800780146080a0051817e8014607d20051800880146007a0051825b80146132e0051839a801460e520051850180146117e0051849680146056a005182c48014608320051842980146053200518393801460e56005180be801460dce005180ce801460d8e005185248014610da0051850f801460092005181e280146058a005181ef80146057a005181e88014615be0051804d80146010200518514801460c6e005183408014607ce0051867680146027e0051857e80aba009300010024c1e84009306e502c5400f60002003d8258800f610a6003d84cb800f610ca003d84e3800f60f6e003d85f6800f6095e003d825a800f6007a00498022801260dca001a8022c0a64008b03c50022c0f7c008b0a57015e4006e0002001b80038006e033a001b83dc8006e131e001b82948006e01b2057e8008c0004002302fd0008c0fa4002304050008c1c9c002307350008c1ca40023072d0008c214c002309970008c05f4002306e70008c24c400230b4f0008c1b8c002308a90008c1ff4002307e90008c0f14002307010008c0a9c002306810008c1acc002307490008c0a8c002302970008c0af400230a230008c0f44002304af0008c2acc0023088b0008c03140023001b0008c1bb40023051100d84003e000e000f80008003e0e6a000f83948003e132e000f83738003e033a000f83dc8003e108e000f84948003e052e000f84ac8003e0526000f81e28003e0f42000f84988003e1266000f83728003e140a000f84c78003e1176000f82c58003e078e000f81e88003e0e02000f81e48003e0ba2000f806c8003e0726000f80b58003e042a000f80b28003e03ea000f82a98003e029e000f80488003e05e2000f800f8023a001700010005c0024001704b10005c0034001708530005c0a64001707270005c1cd4001707290005c1c84001709970005c05f40017019d0005c05bc00170b5f0005c002c001f01710007c1adc001f06c90007c1d1c001f08850007c12dc001f00110007c0bf4001f04050007c0fa4001f04e90007c1dac001f000f0022c2dc4008b09a50022c00b4008b02970022c0a4c008b03c70022c11ec008b03cf0022c2bb4008b067b0022c011c008b057d000b400b60ed6002d8496800b61406002d8015800b6058e002d81ce800b615da002d81e8800b61562002d8023800b600b2002d8060800b603e6002d810e800b603b2002d8232800b6099e002d81f9800b60dfe002d866680bc2005702fd0015c10640057089f0015c12c4005700a10015c233c0057006502ef4003e080a000f85af8003e02de000f839a8003e0e52000f84298003e001e002b802f82f52001f04050007c1dac001f02fd0007c0fa4001f0b5f0007c05bc001f04b10007c1c9c001f072d0007c22a4001f02a70007c003c005702970015c0f2400570c950015c1224005702930015c0f3c00570aed0015c0f44005702110015c00a4005700470015c0164005701f30015c0854005704b905484003e05fa000f81f48003e0e5a000f83938003e1152000f81538003e080a000f83b58003e0832000f839a8003e0e52000f84298003e02fa000f84968003e1406000f85668003e057a000f81498003e079e000f85768003e07a2000f80238003e00b2000f80608003e03e6000f82798003e1446000f82898003e14ca000f83408003e0172000f84f28003e01ae000f81fd8003e0b82000f8007800ae10c6002b8102800ae101208188008c12dc002308850008c05bc002304b10008c1cd4002307290008c211c002309290008c27fc002302970008c004400570b710015c0f1c0057067b0015c005c005701650015c2d2409cd001781498005e079e001781e38005e0412001785778005e0052001780238005e00c20017803f828ba002308470008c12dc0023016f0008c12c4002307270008c1ca40023072b0008c1cb4002309970008c2f5400230c950008c22a400230011000bc0594002f05cd027340046108e0011814b800460526001181e88004607920011810a80046079e001180f9800460e6a0011839480046096e001184ff80046125200118577800460d160011801480046008e0011802c800461716001184dd82a420017000d0005c00240017000b0008c101400230011000bc1b74002f00170015c33f409d1) (ReplayFast.packedGroup 3 0xb83908002e0012000b80ce8002e0962000b80058003e001e001180b8800460d6e00118364800460e1a001183a38004611de0011844280046078a0011816280046096e0011850080046052e001181e880046107a0011852e8004603e60011817e80046080a001181f48004609d200118576800460182001180088007e057a001f84d28007e16e2001f85588007e07be001f80eb8007e0412001f82678007e0dfe09928008c0f14002302970008c2974002308530008c0a64002302c50008c1cd4002307290008c20f400230aed0008c0164002300470008c00a4002302fd0008c0fa4002303d10008c07cc00230a030008c2804002307270008c1cb4002300530008c109c0023062f0008c13ec0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2970007c0f24001f02930007c31b4001f05250007c297c001f0cb90007c0bc4001f02ad0007c009c001f00190007c0164001f07690007c0dec001f03c70007c1ff4001f07e90007c1acc001f061b0007c0c54001f04890007c0f44001f026f0007c10cc001f015f01a54002e0002000b80068002e10a6000b814c8002e0e4e000b839a8002e0e52) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7130007c05bc001f01ef0007c1b9c001f07010007c0594001f07b90007c0c8c001f07350007c1ca4001f09970007c0934001f024b0007c211c001f09290007c27fc001f) (ReplayFast.packedGroup 0 0x7c0004001f))))))
def a18 : List (Nat × Nat) := [(5,0xaa80ff072038013c05e), (7,0x35815501fe0e406f035417c0ba058027012008e0178074032011), (11,0x6342aa02d815c0ac054014007c030010007c022004), (13,0x3fc1c80d505b02c015e0a8), (21,0x6b12e8155013c084032015006e030017808001c004), (22,0x6b132e98d8ba0554066032016c0ac054027810807d03081780a8030017808002200e), (34,0x32f02e816c0ae017007c03a019), (36,0xff07202bc152084), (41,0x2fc15501580a804801400760370148080022004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d0023c0a3c008f07eb0023c1c0c008f0a4d0023c1bdc008f06e70023c1ee4008f086f0023c0cac008f000b0023c018c008f06e50023c0b14008f00230023c00340531003d8000800f60fd6003d83dc800f60dce003d8381800f614b2003d8526800f60b12003d80b7800f60082003d801e8011e02e20047835b8011e014a004784428011e10be004785cc8011e070a0047801f8011e0086004783a18011e0e82004783a28011e1296004784b48011e070602488021c0004008707990021c1fac008707030021c2934008706f70021c1b9c008707b90021c1efc008709e10021c23e400870b9f0021c16440087025901a8400fe0002003f83f5800fe0e06003f8526800fe0dee003f8373800fe007e004383a18010e1296004384b482bc2007f0001001fc1fac007f0703001fc2934007f06f7001fc1b9c007f07bf001fc278415e1003d8000800f60dce003d83f5800f60f72003d8381800f614b2003d80b7800f60082003d8526800f60dee003d8011800f60016003d8006800f60532003d8070800f6052a003d8160800f600d602c28006c0004001b06f70006c21bc001b07eb0006c1c0c001b06e70006c1ee4001b08db0006c2364001b08870006c16ac0b21000b80008002e0fd6000b83818002e149a000b837b8002e0dce000b83dc8002e0f32000b83fb8002e0c82000b84a282bc2001300010004c1f6c1749000580008001600120005800680016132e00058429800160e520005839a80016053200058005800160dc200058002800f602e2003d835b800f60d92003d8386800f60e8e003d85f8800f6096e003d825a800f60032003d8257800f603de003d801e800fe11de003f81e2800fe058a003f8107800fe0006003f814b800fe07a2003f852e800fe127e003f8352800fe0436003f83298075a007b0001001ec0034007b0997001ec0014007b0747001ec002c007b06e1001ec1b24007b0bf1001ec0024007b04b7001ec1adc007b0019001ec129c007b04af001ec12d4007b070d001ec05c4007b07b9001ec1b9c007b06d9001ec0c94007b0323001ec1c9c007b0735001ec1c84007b024b001ec00f4007f003f0021c210c008706210021c05240087038f0021c0c64008702610021c0ccc0087017b0021c297c008700470021c03040087006f0021c211c008702970021c0a4c008703c70021c1794008703d10021c113c079d003f8389800fe094e003f8257800fe096a003f84cb800fe0fba003f839a800fe0e52003f8429800fe17aa003f814d800fe107a003f8496800fe14ba003f849f800fe0176003f817e800fe0832003f844f800fe18de003f801380f42007b0001001ec0034007b0997001ec0014007b0747001ec002c007b06e1001ec1b24007b0bf1001ec0024007b04b7001ec1adc007b0019001ec129c007b04b5001ec2214007b0171001ec1b9c007b07b9001ec1b64007b0323001ec1c9c007b0729001ec1cb4007b024d001ec22a4007b0b71001ec283c007b02f9001ec186c007b031b001ec09a4007b0333001ec05ec007b0011001ec1014007b0681063a400660dae08828008c1cd4002307290008c211c002309290008c0a5c002303c90008c0a4c002305e50008c0f44002303cf0008c2bbc002302150008c07cc0023020f0008c011c002300590008c11940023036b0008c00fc05e10005800080016001600058370800160db2000580b180016001a0005842980016053200058393800160e6a00058394800160e42000584cb80016049600058004800160dce000583dc800160e02000580b280016102a0005836a800160da20005825b80016000a00118008800660032003d83dd800f6140a003d8421800f60116003d8310800f6078a003d8162800f60482003d8363800f60b6a003d814b800f60bca003d84c5800f6107a003d8501800f614ba003d80a7800f600de003d8402800f605e2003d8060810a200330001000cc1b9c00330701000cc0594003307b9000cc0c8c00330853000cc0a6400330727000cc1cd400330729000cc1cac00330721000cc09340033024b000cc162400330019001ec006c007b07e5001ec007c007b03c5001ec0b14007b03df001ec0a5c007b02bd001ec280c007b0a5d0029400460e4e0011839680046132e00118498800460022003d81e2800f6108e02968002c0004000b00090002c002c000b06e70002c1b84000b07010002c1b44000b04b70002c1b5c000b06d50002c058c000b08150002c204c000b07b90002c1b64000b03250002c0034000b09970002c1f74000b07270002c1cd4000b07290002c1c84000b024b0002c1c4c000b003d0002c1eec000b08430002c022c000b063d0002c1884000b02410002c05cc000b06c70002c16d4000b038f0002c262c000b031f0002c0984000b02670002c0994000b014f0002c0cac000b031d0002c19ac000b017b0002c056c000b05710002c1794000b00030002c0014008702930021c072c008701cd0021c073c00870ab3014b400f60002003d8004800f60016003d8373800f60dc2003d8380800f60da2003d825b800f60dae003d836a800f602c6003d840a800f61026003d80b2800f60f72003d836c800f60646003d8006800f6132e003d83ee800f60e4e003d839a800f60e52003d8395800f60e5a003d8390800f610a6003d8126800f60496003d8007800f605fa003d820c800f6080a003d83b5800f60022003d82c4800f60032003d800f800f60052003d8149800f6004e003d814b800f6125a089e8014c1b44005304b70014c10140053076b0014c1c4c005301630014c2054005308130014c0594005303cf0014c2ef4005303d10014c31bc1871002783898009e05320027814a8009e0526002781638009e057a0027804c8009e0a6e0027829a80ef2003f0001000fc1b9c003f07b9000fc1acc003f0939000fc2404003f05b301c440066000200198373800660d8e001985248006610da001984be816d2002302fd0008c0fa4002304050008c22a4002307e90008c1a04002302a70008c2b3c0545) (ReplayFast.packedGroup 3 0x59814e8016610be0059815080166007e005985608016602ee0042802ac000400ab06e7002ac1fac00ab07b9002ac1c0c00ab0a59002ac05bc00ab0041002ac293400ab0051002ac057400ab003d002ac002400ab000b002ac008c00ab000d002340146186a0b988023c05bc008f015d0023c139c008f04b10023c12dc008f04af0023c3454008f05a90023c295c0579003d8000800f60fd6003d83dc800f60dce003d8381800f614b2003d8526800f60b12003d8147800f6007a00478023801460d6e00518364801460e1a0051844280146058a0051814c8014610be005185cc80146007e005181c2801460086005183a1801460e82005183a2801461296005184b480146070602488023c0004008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55838180156149a0055802880156095e005580048015609ce0055825880156096e005583dc8015614b2005580b78015600820055802a8016602e20059835b80166008e) (ReplayFast.packedGroup 0 0x55800080156000a005580c380156178e005580ae80156007a00558373801560fd6))))
def a19 : List (Nat × Nat) := [(2,0x55407f83901c005e), (4,0x7203841a8091), (5,0x1fe0e40708334160098), (6,0x197c1fe0e407083301600ac), (8,0xd6055406a82e81580a804c02400a00300178080032011), (12,0xd5056027c13a090), (15,0x7f83ec1e80e406e03681900be05d02c015a0a8), (19,0x65e2fc82e816c0ac05401b80a002f0100074032011), (20,0x6b12fc1740aa80e006f02b01500a104f82380bc02f), (30,0x5d107f83901c2098), (31,0x3fc1c80e106402c4130084), (33,0x7f83901c20c905f02b0130084), (35,0x1978ba00ba05b02b015009e04e024005e019), (40,0x4001c80e106a02e813c09d), (42,0xaa80ff07202780bc02f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74b002dc1ac400b70327002dc016c00bb067f002ec259c00bb0c85002ec229c00bb02c1002ec135400bb018d002ec04ec00bb006b002ec083c00bb0a41023b4016e0832005b817e8016e137a005b85238016e0cc6005b86118016e0182005b80658016e138604468001c0004000702c30001c08540007004b0001c0a44000707b90001c1f5c000708cb0001c1fbc0007032d0001c0b04000704d50001c0634000701910001c01ac0007020f0001c0dc40007005b0001c01740007036d0001c000c00c7041b0031c145c088d005580008015605860055810a801560096005581478015605260055814b8015605360055814f80156000a005583dc801560e2e0055802a8018e029a006383fb8018e0ff2006384248018e1276006385238018e137a0063817e8018e08320063850a8018e07d2006381528018e013e006380308018e0c62006383268018e0cfe006381608018e0cc6006380658227200c308490030c0bf400c303e90030c0a9400c307f90030c1fdc00c30a470030c1a0c00c30c210151401560002005583dc801560e2e0055819580156031a0055819680156032200558161801561196005583db8015600b2005581608015609aa0055803580156041e005581b88015600ba005581b68015602a20055820d801560672005580a9801560d7603168005c0004001700070005c1c2c0017028f0005c0a4c001702970005c0a6c0017029f0005c0b9c001707b90005c067c0017073d0005c1d640017000d0005c1b4c001707ed0005c002c00ab0405002ac13dc00ab02bb002ac0a8400ab084d002ac213c00ab0a85002ac0c4400ab03e9002ac0a7400ab0165002ac1ef400ab05eb002ac0a8c00ab0299002ac0af400ab009f002ac285c00ab0af9002ac08dc00ab0295002ac044c00ab0111002ac048c00ab0811002ac234400ab0291002ac0b0c00ab0a9f04634002e0002000b80038002e0da6000b83ac8002e0e7a000b80cf8002e0f72000b800580156053a0055842f8015615720055846a801560542005580b28015605fa005584448015611ae005581f48015601860055807d8015602160055815180156054e0055860982b12001700010005c1b4c001707590005c067c0017028f0005c0a4c001702970005c0a64001702bd0005c0a54001700430005c0a44001702c30005c212c001708490005c2a14001708570005c254c001701650005c2aa4001700c50005c030c001700c10005c2a7c001704490005c331c0017000b040840036000e000d8000800360eb2000d839e80036033e000d8147800360526000d814b800360536000d814f8003605ce000d800280036001a005582028015609ee0055815d801561766005585d580156054200558426801561092005582c2801560622005581f480156053a005583de801560bd6005581518015605320055815e80156175e0055857c80156046e0055810980156052a0055809180156024a005584088015608b6005581618015607520055807380c4a001b00010006c1d64001b073d0006c0a3c001b02930006c0a5c001b029b0006c0a7c001b00050006c003400ab029d002ac217c00ab08d5002ac0a8400ab02fd002ac010c00ab03e9002ac0f5c00ab02a3002ac0a9c00ab0295002ac0a4400ab02c3002ac147c00ab082b002ac1f3c00ab00550030c016400c300610031c00ec09d500618000801860e7a0061814e8018605420061817e8018607d20061815380186016a0061846a80186033e0061855680186121a0061832d82dba00b30001002cc1edc122d00558000801560e7a005580cf801560996005582208015619f60aac8006c067c001b028f0006c0a4c001b02970006c0a6c001b00050006c0a64001b02bd0006c0a54001b02910006c0b0c001b00430006c003400ab02b1002ac331c00ab003f002ac1d2400ab0055002cc1abc00b3097f002cc05dc00b300590030c00ec09d50059800080166008600598424801661096005983ac80166033e0059855480166018e005980608016613ba0059854f8111a00ab0001002ac010c00ab0849002ac212c00ab0759002ac067c00ab0165002ac1d8400ab0aa9002ac031c00ab00c1002ac2a7c00ab0b6f002ac2774088d003f8000800fe052e003f8021800fe1092003f8425800fe0eb2003f80cf800fe0996003f8220800fe1552003f867d800fe018e09dc8006c0004001b02970006c010c001b00050006c1fdc001b003f0006c1edc001b09170006c132c0019003f8021800fe007e0055801d813aa008700010021c001c008707590021c1cf40087019f0021c0bf4008708890021c0fa40087070f0021c027c008702a30021c0a9c00870ba30021c1484008702370021c048c008709870021c03a40a31003f8000800fe0fee003f80bc800fe0eb2003f80cf800fe1096003f8554800fe10ae003f8408800fe018e003f8059800fe0cb6003f85b7800fe13ba04468006c0004001b07f70006c05e4001b07590006c067c001b02970006c212c001b0aa90006c215c001b08110006c0314001b00c30006c031c001b000b0006c1104001b0cfb04ee4002e0002000b80598002e0e7a000b80cf8002e03de000b826b8002e0846000b81788002e0916000b82298002e0426000b847d8002e054e03e88002c0004000b07b90002c1b9c000b00050005c061c001706f70005c1c0c001707eb0005c2f1c0017015d0005c002c001b06e10006c1b3c001b0a350006c3444001b03250006c2294001b07f90006c094c0679000b80008002e000a000b83f58002e0012000b80c38002e178e000b80ae8002e007a000b825b8002e0f72000b83738002e0e06000b852c8002e149a000b82588002e09ce000b80288002e095e000b802a8002e0016000d80b8800360d6e000d8386800361886000d80228003610be000d856080036007e000d80bb8010a001700010005c0574001707eb0005c1ee4001706e70005c1c0c00170a590005c2934001706f70005c21bc0017032b0005c002c001b00630006c1b94001b00450006c008c0019) (ReplayFast.packedGroup 3 0x1002ac0a7400ab085f002ac217400ab0899002ac230c00ab08d9002ac235400ab02a1002ac1fbc00ab0683002ac0bf400ab018d002ac0fa400ab02a5002ac0a8c00ab02a7002ac08dc00ab00b5002ac084c00ab0369002ac10d400ab0123002ac059400ab08cd002ac05dc0e01000380058000e0e16000381478000e05260003814c8000e057a0003814a8000e0522000380018015602ca00558265801560e9206b08001c0004000702c30001c0a440007070b0001c0a3c000702930001c0a5c0007029b0001c0a7c000700050001c015400070003002dc053400b707f7002dc1fe400b70849002dc24ec00b70829002dc0bf400b70419002dc285400b703e9002dc0a9400b7009f002dc018400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3002ec1b4c00bb0701002ec25f400bb0165002ec016c00bb0849002ec24ec00bb02fd002ec285400bb03e9002ec018400bb009f01524016e0002005b83858016e0da6005b83788016e0486005b84be8016e0f2a005b83dc8016e0fae005b84658016e0fde005b83ee8016e065a005b85698016e0f32005b83618016e0632005b813581cea00ab) (ReplayFast.packedGroup 1 0x700010001c002c0007070b0001c05bc0007028f0001c0a4c000702970001c0a6c0007029f0001c0014000700550001c0af40007))))
def a20 : List (Nat × Nat) := [(1,0xba255407203801a80ba05b82c0158098030817805e019), (2,0x2aa03fc1c805e), (5,0xba255408083901c00d405d02dc1600ac04c017805e019), (6,0x1744aa810107203801a80ba05c02c015809e04c017805e019), (31,0x31a9748aa810107f038017409e04e02600c205e01d80bc038019), (33,0x358997420206102f00ec05e019), (42,0xcbe10007f03901c00d405801840bc019), (44,0xe406a0274122084), (45,0x100072035016e0b005702b013e084), (48,0xcba0fe07e038010a06e030817807c020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698380801a612fa006980b280182009700010025c0014009702fd0025c0fa4009702a50025c027c0097070f0025c1064009705bb0025c0a44009704ab0025c0ae4009702c30025c08540097004b0034c2f1c00d3028f0034c0a4c00d302970034c1ee400d3075f0034c01a400fb014d003ec1fdc00fb07f9003ec24ec00fb0a47003ec01fc00fb0061003ec01f40103067f0040c259c010306310040c0b04010307170040c01ac01030acd0203401fe02ca007f801b82dd200fb0001003ec0a3c00fb0293003ec0a5c00fb07f9003ec2f1c00fb07f7003ec291c00fb093b003ec1b3400fb014d003ec08e400fb02fd003ec0fa400fb02a5003ec027c00fb070f003ec0b0c00fb029b003ec0a7c00fb0c03003ec018400fb0aa1003ec1f8c00fb02a7003ec245400fb0967003ec27a400fb0bb9003ec2a8c058100698000801a60586006983dc801a60fae00698465801a6065a00698160801a609aa006980c8801a600d6006984fa801a600d20370803dc000400f7028f003dc0a4c00f702bd003dc0a6400f70295003dc0b0c00f70215003dc012c00f7000d003dc05bc00f70297003dc0a6c00f7029f003dc1ee400f7084b003dc213400f70849003dc20a400f70a15003dc1f5c00f708cb003dc016c00f7032d003dc0b0400f704d5003dc2e8400f70191003dc01ac00f704db003dc01a406e1000b80008002e000e000b80018002e178e000b81478002e0526000b814b8002e0536000b814f8002e000a000b82dd8002e033e000b839e8002e0eb2000b8005801ee053a007b842e801ee1132007b8460801ee0542007b850a801ee1052007b817e801ee1112007b81f4801ee0546007b8153801ee046e007b801c801ee07ae007b80dc801ee052a007b8148801ee0956007b815c801ee00ca007b8036801ee0376007b834a801ee01d6007b8106801ee0246007b8092801ee0752007b8283820aa00db029d0036c0a8400db08d50036c230400db085f0036c1b4c00db08230036c254c00db01650036c101c00db0ac70036c01b400f700c105864019607ae0065814a801960522006580da8019617420065855a8019602ca0065826580196006e006584bf8111200730237001cc0a74007302a1001cc235400730899001cc2cac0073009f001cc148400730481001cc047400730123001cc049400730987001cc2c1c1055000b80008002e0e7a000b80cf8002e178e000b81478002e0526000b814b8002e0536000b814f8002e05ce000b81fc8002e000a000b82dd8002e07fa000b814c8002e057a000b814a8002e0522000b81618002e0956000b80258002e042a000b815c8002e00c6000b84258002e109a000b84248002e109e000b8005800e600720065841480196142a006583eb80196058e006585e180196111e006580fa801960132006580f3801960582006582e58019612aa006582038019600da00658481801960cce0065804380196012e0065807c801960212006584d38019609fe0065829f8019610e600658280801960c5a02e48031c000400c700070031c1d6400c7073d0031c067c00c702fd0031c222400c703e90031c1c3c00c7009f0031c0a8c00c702a70031c0fdc00c700ff0031c148400c702370031c046c00c701230031c023400c709870031c07dc00c700e90031c02bc06f1003980cf800e6178e0039814d800e6053e00398173800e607f200398425800e6109a00398424800e610ae00398414800e6142a00398005800e602c600398369800e61046003984a9800e61292003980b2800e6102e0039854f800e60a6a00398060800e6013e0ce08005c212400170bc70005c110c00170ba10005c002c00730037001cc132c0073005902224002e0536000b814f8002e109a000b850a8002e1096000b84148002e178e000b842b8002e1092000b82dd8002e0956000b815c8002e042a000b80258002e00160039821f800e600b200398203800e600da00398298831aa001700010005c0a6c0017029f0005c213400170a150005c213c001707590005c067c001709d30005c2d1c001700c70005c0fa414a1000380028000e0006000b8005800e6001a0039814e800e600aa0039820280a82001b016f0006c0104001b02990006c0294001b02950006c0b0c001b006b01604002e0002000b80038002e0006000b81478002e0526000b814b8002e0536000b814f8002e000a000b80cf8002e0e7a000b83ac8002e0016000d814e8003610ba000d844c800360542000d850a8003605fa000d844480036080a000d81f4800360086000d815180036054e000d81eb80036046e000d805a80036058e000d82f380036024606948005c0004001700030005c0a3c001702930005c0a5c0017029b0005c0a7c001702e70005c0a64001702bd0005c0b1c0017000b0006c1014001b04f70006c2edc0575000b80008002e0532000b814a8002e0586000b81488002e0006000b81478002e058e000b81498002e057a000b804c8002e052e000b814d8002e053e000b80028002e0f72000b80218002e109a000b84248002e142a000b83eb8002e1786000b84478002e0582000b83638002e001a000b83ca8002e0fba000b84aa8002e0016003980b2800e600760039801c8018e08920063853c8018e0e760063802e8018e0e5e006382f08018e027a006382bf8018e04d608b4802ec000400bb0751002ec1d3c00bb07b502bf4002e0002000b81f48002e10ae000b84278002e109a000b83ac8002e0e7a000b80cf8002e0536000b814f8002e05ce000b81fc8002e1552000b808f8002e0bae000b85398002e17f209a68001c00040007016f0001c0a3c000702930001c0a5c0007029b0001c0a7c000702e70001c0014000707b90001c002c00070003002ec101400bb02bb002ec27e400bb0bab002ec0a8400bb084d002ec2a9400bb0849002ec0c4400bb03e9002ec0cac00bb029d002ec2ed400bb005b002ec17ac00bb05b9002ec0a8c00bb0689002ec063400bb02bd002ec2ecc00bb0213002ec2be400bb053d002ec02dc1021) (ReplayFast.packedGroup 3 0x2b08001c00040007016f0001c0a3c000702930001c0a5c0007029b0001c0a7c000700050001c000c00170bc70005c002c0097004b0034c0a7400d3085f0034c217400d308c10034c230c00d308d90034c0a8400d308cb0034c285400d308290034c1a0c00d302fd0034c0fa400d302a50034c0a8c00d302a70034c00e400d303d70034c06e400d300650034c06dc00d302950034c016c00d3006b0034c06ec00d300a3056c4012e0002004b80058012e0006004b85e38012e02de004b81478012e0526004b814b8012e000a004b814c8012e057a004b80068012e052a004b83858012e0522004b803d8012e05fa004b81f48012e054a004b83878012e013e004b8025801a6088600698369801a600b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb815e8002e02de000b80118002e0eb2000b839e8002e033e000b83598002e127a000b814d8002e053e000b81738002e07f2000b80bb8002e013e000b80098002e054a000b84d38002e09fe000b83858002e046e000b805a8002e0426000b83e38002e02ca000b85548002e086a000b807d8002e0216000b80c68002e15ea000b845a8002e0286) (ReplayFast.packedGroup 0 0x2e0002000b81498002e052e000b842b8002e109a))))
def a21 : List (Nat × Nat) := [(1,0x1744aa80e407003501740b005602600bc02f), (5,0x3581978bf20fe07203801a80ba05802b413c06102f00fc05e019), (6,0x65e2e884001c80d405d02d815802f), (28,0x32f835010007f03e81e40dc06102f00ec05e00e), (46,0x1c80d0066832c1600a9), (49,0x6b108082e80c205e01e00ec05e02a), (50,0x197c1fc0fc07203801a80ba058027813008003080e805e018), (54,0x32f95f8aa80d405b827c10007d030817805e02d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8425800fe1052003f814a800fe0522003f85e3800fe0e7a003f80cf800fe02da003f8173800fe07f2003f84d3800fe09fe003f801f801a600d2006b80b2801ae0d56006b84a8801ae195e006b8163801ae15ba006b8160801ae00e2006b833c801ae11d203f08034c000400d300050034c0a5400d3003f0034c0a3c00d302930034c0a5c00d3029b0034c0a7c00d302e70034c0fe400d3073d0034c13fc00d309a70034c08dc00d301e70034c172c00d303e90034c1f7400d307950034c058c00d30bc70034c215c00d3084f0034c213400d3084b0034c0a4400d302f70034c1f5c00d3019f0034c1ee400d30bf90034c301400d3046f0034c0b1c00d300cb0034c03ec00d3010b0034c12cc00d303e50034c254400d309530034c22cc00d308170034c111400d3062b0034c01c400d301010034c0b0400d303f10034c2c9400d30cff00de400fe0002003f8147800fe0526003f814b800fe0536003f814f800fe05ce003f81fc800fe134e003f810c800fe0e7a003f827f800fe046e003f80b1800fe109a003f850a800fe1096003f8414800fe178e003f842b800fe0522003f80cf800fe16b2003f80b2800fe0da2003f840b800fe180a003f8222800fe017a003f8062800fe0182003f8067800fe0216003f8653800fe00e2003f8175800fe076a003f8160800fe0322003f8044800fe0f2e003f80aa81232006f0001001bc058c006f0293001bc0a5c006f029b001bc0a7c006f084d001bc2854006f0299001bc0a54006f0291001bc0af4006f0759001bc1cf4006f019f001bc2f0c006f02a5001bc0a8c006f02a7001bc2544006f03f7001bc03fc006f0817001bc04940c550035814d800d6053e00358426800d6142a00358425800d61052003585e3800d610ae00358427800d60522003580cf800d60886003585d0800d6006a003781f4800de007e00378539800de15060037801b81aaa007f0001001fc0a44007f0443001fc0a6c007f029f001fc2134007f0a15001fc212c007f0829001fc2f1c007f0857001fc213c007f073d001fc0b9c007f03f9001fc269c007f04ff001fc00ec007f0c910355400ee0536003b814f800ee14960bfa801ac0004006b029b001ac0a7c006b084d001ac2854006b0759001ac1cf4006b019f001ac0a94006b02a3001ac0a9c006b0ba9001ac14ac006b011f001ac2044006b0a37001ac02c4006b042f03554002e0002000b80038002e0006000b80b78002e0d66000b849e8002e0fae000b80118002e0eb2000b839e8002e033e000b80b68002e051e000b81498002e052e000b814d8002e053e000b80028002e0f72000b8005800d6053a0035842e800d605420035850a800d605fa00358444800d6080a003581f4800d6008600358151800d6054e003581eb800d6046e0035805a800d6052a00358012800d602ca0035801a800ee11ce003b84a8800ee02ee003b8163800ee1746003b80918179a004b02130012c2354004b029d0012c0a84004b0ac70012c2a6c004b00c30012c03ec004b010b0012c18cc1589000b80b78002e0006000b80118002e051e000b81498002e052e000b815e8002e00160025802181012001700070005c0004001702990005c0a540017028f0005c0a4c001702bd0005c05bc001700030005c008c001707590005c1cf40017019f0005c1acc0017093d0005c0a5c0017029b0005c0a7c001702e70005c0014001707b90005c213400170a150005c002c004b04f70012c0aec004b03110012c0fa4004b07bd0012c17ac004b02a30012c027c004b0baf0012c084c004b052b0012c048c004b02b10012c2044004b00b70012c146c004b0a2d01604002e0002000b80028002e051e000b81498002e052e000b814d8002e053e000b84268002e142a000b84258002e1052000b84278002e0532000b814a8002e0522000b815e8002e02de000b80018002e0046000b83ac8002e033e000b83598002e127a000b842b8002e0016002583ca80096007e002580348009600d60025853980096022e0025808c80096023e0025824b80096155200258012800ee02ca003b801d801ee13b6007b84a8801ee0ad6007b8224801ee061a007b856e801ee0416007b8205801ee0a4e007b82ab80d8a00d700010035c0a3c00d7016f0035c008c00d706b30035c24f400d702930035c0af400d700690035c0a5c00d7003f0035c1e5400d7029b0035c0a7c00d7084d0035c285400d702990035c0a5400d702910035c1d6400d7073d0035c067c00d702e70035c0fe400d709a70035c13fc00d70adb0035c012c00d701650035c00ec00d709db0035c254400d704490035c0c3400d70add0035c0b0400d706790035c0fc400d705570035c21cc00d70097026d401a6000200698149801a6052e0069814d801a6053e00698426801a6142a006983ac801a6033e006985e1801a6054a00698151801a60da600698411801a607ee006980b2801a6023e0aa8801fc0004007f0759001fc1cf4007f019f001fc0a6c007f029f001fc0b9c007f03f9001fc1ee4007f0177001fc027c007f0a85001fc0a94007f09a7001fc13fc007f016500254002e0002000b80028002e0526000b814b8002e0536000b814f8002e109a000b850a8002e109e000b814c8002e052a000b815e8002e02de000b80118002e0eb2000b839e8002e033e000b83598002e127a000b80b68002e05ce000b81fc8002e0016003f801f801a6006a00698554801a6023e006982eb801a614e6006980258269a006b003b001ac00d40d4d004b80008012e0426004b805a8012e046e004b842b8012e109a004b814d8012e1552004b821a8012e01f6004b80858012e031a004b857a8012e116a004b80a180ac2007f0001001fc0014007f0297001fc0a6c007f029f001fc2134007f0a15001fc212c007f0299001fc0a54007f0291001fc0af4007f0759001fc1cf4007f019f001fc0a94007f02a3001fc0a9c007f0adb001fc0fdc007f052b001fc00fc009701150025c047c009708110025c016400970c3d0025c18e4088d) (ReplayFast.packedGroup 2 0x3f801b800fe07d2003f82ac800fe007e006b8333801ae013e006b823e801ae023e006b8034801ae0d56006b8657801ae00e2006b856e80b0200d308570034c0a6c00d3029f0034c0b9c00d303f90034c15ec00d308510034c2a1c0551003f8000800fe0f2a003f8002800fe051e003f8149800fe052e003f814d800fe053e003f8426800fe142a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x35839e800d6033e00358359800d6127a003580b6800d6052e0035814d800d6053e00358002800d6109600358426800d6109e00358414800d6142a0035801a800fe0f2a) (ReplayFast.packedGroup 0 0x358011800d60eb2))))
def a22 : List (Nat × Nat) := [(5,0x1744aa80e407003501740b004c017805e019), (18,0xcbe08404001fc0fa0790308178040019), (26,0x1ac0cbc63631a97e8bf25d22e895501e20e407003501740b005702b413006102f00ec05e018), (27,0xed66b032f17e42020fe06a02e813e084030817805e018), (29,0x3811974aa80e006a01f40f206e03081500a003e017808003e00e), (37,0xed46b032e83f01c80e006a02c015a08404001f40f206102f00ec040019), (52,0xe046b032e85801f80f804001840bc020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1697 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1697 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1697 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1697 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1697 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1697 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1697 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1697 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1697 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1697 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1697 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1697 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1697 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1697 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1697 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1697 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1697 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1697 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1697 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1697 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1697 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1697 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1697 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1697 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1697 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1697 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1697 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1697 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1697 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1697 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1697 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1697 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1697 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1697 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1697 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1697 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1697 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1697 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1697 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1697 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1697 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1697 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1697 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1697 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1697 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1697 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1697 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1697 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 55, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1697 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3127) : outRef i%2≠0 → outRef i/2<1697 ∧ newAt (outRef i/2)=i := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := routePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := routePg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := routePg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
        · by_cases he6_7 : i<448
          · have h := routePg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases he9_10 : i<640
          · have h := routePg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
        · by_cases he12_13 : i<832
          · have h := routePg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases he15_16 : i<1024
          · have h := routePg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
          · have h := routePg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases he19_20 : i<1280
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases he21_22 : i<1408
          · have h := routePg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases he22_23 : i<1472
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
        · by_cases he24_25 : i<1600
          · have h := routePg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases he27_28 : i<1792
          · have h := routePg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases he30_33 : i<2112
        · by_cases he30_31 : i<1984
          · have h := routePg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases he33_34 : i<2176
          · have h := routePg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := routePg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := routePg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := routePg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3127 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3127 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3127 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3127 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3127 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3127 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3127 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3127 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3127 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3127 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3127 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3127 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3127 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3127 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3127 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3127 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3127 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3127 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3127 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3127 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3127 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3127 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3127 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3127 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3127 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3127 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 33, newAt (1664+i.val)<3127 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1697) : newAt i<3127 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
