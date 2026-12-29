import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x679ea7ba9d6a6ba986a53a90aa35a848f633eacf6655e157f5c555765e78ef951c165da904cb34c04cad32aea404600a2e217c82520f8846a83ea31a8383a94bd03a74bc421c45c2a2fa832a0b3288395327ca2b0be8447169c59e16741e5078c3690da0367113044b04f03570c181d2 else (if page < 2 then 0x52b5b6752a1b606d8aaacaa72a914ef93c16afd2b74b15a634af5ca569852c0aa5aa87a9baa46a8e2a163c64f163c61b503ca5b4c6d3aa5c381cdf73800e056965bee2228879694487c220887f6cdea86a91458f16445d11741b3f6cdaa8567a1aab6792a8c0c7c31e6781a09a96d9ed else 0x94fa54894ea5519c9a53d9ec65479c6e37c58a16c699ae6d9991e715995e6569b2a6c998e269d9a9269e9839fcb980e60290824008ffe48b837e4218e39fb08e3e1f67e1d956aac6a8ba92aa8a5ef97ccaabea89a8616a15a8d6a25acdbf7732ea88a996a39a85dcd052554915249494)) else (if page < 4 then 0x11c432408ba8aba2be9baa7b68b4a7069f1a7de9f9a0e283ba68a7bf9f227cba62a7369cd673ca5669e49bce6f29c12943a7826839a3a9119a2e90f958e562a54299ea4e2936a67245c919a45b918e901a4c2947a49e9268785b72a4c68ce83fe06ca3028e06811a03680657066d19be else (if page < 5 then 0x4d6d3474cc5200473ce873a10e7c39e8e7439c8e6d3914e4338d0e243888e213854e10241090324088f864a28bb6751d8a7619d7d758dd5f7509d3e74a9cfb73a9ce27361ccc72d1c887101c2a702dbd86e95ac269958b25c8d5c452d53cf4c212c746391273cd0e0a32eca3e26c45d4 else 0x69e5cde737118a448512467cd9f242f10b842ddcc742d9c1869ddc1328e8a3c28edbef249491f707091e6fd9bf02475bd40480dee5c692a359609b044989a426a511f57511184449096420107741d89a024348d823248c80dc01d907403840804159abe6af268b9a1f686d4315089362))) else (if page < 9 then (if page < 7 then 0xab9eae6ab96ae3ab8aae1ab82adfab7aaddab6c0401f6a437a2f04f890da1cda50290e9cdcf8527128fd403955fa279a4da5de9f3a75a8d7a35a971a5b5ec59b8a859a0266dc911642e911279690ea36997a235fa16e7f49e123619e0a5da8d6a0e082c1f2f7ba5edd72b1d3a74b9307 else (if page < 8 then 0x6d6d4ae6a29094373cc504e01398aba5b5c526400e003569f00425c299a8fa4948209e005106d00488bf00a8026008c0220074016007c985591d4364dc122971e9bb26cb8b2a72e9ca17281c117041bc66f15aa4748dcdb736806c691dd5275728846c5a8069e4d64f7615d78abc2aef else 0xd2219b97ce766a56c431966dff596767629fa5ffa8842874a1d9f7b96e221e84fe13b971a9a39f3df4a029aaf35ab980707d115c996d6cb95e232aa26e92ba10a7855f9a6f89d292c39a15abc31c5899723eaec8d91ecd99725f59c721ca00e4d973ea9d4e4e6e4246a395415a29c90)) else (if page < 11 then (if page < 10 then 0xa34d70b7c6601c7ef643e8740fb90d0a7c93df95702670c644a9cdb637a078f5208a395be554d9b596f6401e92c866934e5c118126a5454c001500c432c41e0b102c15bf8441616985c13e5561558c4d215102619d443c12be83e02565c4f092659fa56a886a14e01d97f20a0a1ce854 else 0x1f8dbac6ee5b496d1241809227c214604195f009cc13e823596702db9f91f5072ddbad6ed8db3728937148a94376921b2f6a95aa64dc922b6cc1c79704964950e1a4946dd1b86a18ebf6eadbb5a0f27137d31f0c67226e70e7a37b913113271049565f2814e5bc116725798489d1a002) else (if page < 12 then 0x960815543c549858c65396d1643c7c79d1f28c24ad452dc8e43955493c96aed430c92927d101c6ebda356a1d32471e02eb6d20f240359c961e20e6c90ada2c68b5b5a249a1a706888580b0002f4312af102a03e80f69c8d03208f26d7dba68570153430892874cc1f8abd184c7cedc89 else 0x6d1949d6d644bc11448284e9143d44f515e10007a705c478b12b49a61684dab361c7931e9040c0dd8a005a793a38078f2390aa95305da026190cb1738a642950cd40da4f50c6131c89d2b704f53d08cae5b3c5310edcfb549e805d3d6c6f828988620e044c214485033b7857b4ab496a)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x71acea3226107441d4e0c382e55999d27fe7821d35161c4a1856c8fd4a4a47f23c0fbe6de4ffe3c504f780304c85bec888553a97b59828f04f8e5806f75cb5221c49ba74c1977d3979f973e0293ea68401021bdb378693b9cca9ae95c5cb006669793c54daf12e842e5e4d5253e3cfe4 else (if page < 15 then 0x710c86584f853a654cf7644050fc12b877e91de1b23e116e9427d01810d9802103c0491e7df31748675f403419047f8200722a8a7920cd9902601ab1288c6735e272712929d19cc48640c243eb68841153cd8f78954e883603d49023b852e6d74f756a60e3a3a78e8f486cacc6ea8b26 else 0x1579032567668f568927c994485d1ffe59175ddbe9670cfd636f59cb9fae978741d2277198e9d2a44e752c70aaf50a54234d85dda4705e01780a7ab9eaa0437d75de7231de0476411933ea214d6eedec21a2d6e746255399014969097e7df917696c9bdd4016cc92c244a0a04151c95c)) else (if page < 18 then (if page < 17 then 0x1dd03fe3e0449912484931eac7671df477707782dc0ae24389ebc3c4455a028a1be3f73b0945b4aa43fc3b2db5754ad2b0a19c7ba31fd69a128c4a621c0975946081c27407b665451419725b4384f01fb9728e044e1c77b7565d098dfdd0a3a6e5353a55c5838a1a4671769c52264328 else 0x98f9469719c4d716a887236a928d621552d56b52ac328c27866519b7970e0ee98fdbe439283e27a415755671634200df3695707fa5e6d28f7481d1e053e846a10d59a1ed5eb1a1b077574385703f815236d090003f4e0f17792aea712a9c6088e40d223db9801685da02588140bc4256) else (if page < 19 then 0x3aa089577adde9912deab9bfa9ee719272d94be9bea4d101e853a46500d1deaa76a77ca5a659891267399ce1eb9a52a3a7a555d2c74ae9c4a52e566a55a97d9cce44f957e965a70d1bd3e224788de55dbabde9bc9b1444d9f1892a9b80dd93bb078e41fc7f31ec56f44c952d407e6664 else 0x56bd59f7cddea9565decc7a70fb8568cf2142ec033ab686eb470df177056ad90f5d32300d800a618411611d4c62545c79177600ad71c2451956e41da2496e557186e21ff479c5bb9e69902e9f29f311957a95ea480e657f9d0089398f28669b49e63917e6d37a8e62e9eb489690423fa))) else (if page < 23 then (if page < 21 then 0x86ae70c590d78e7a7e4a4468c8854690a2f3c4c5020bb422f7bbdb1305207ea165e841a1c165c7ac9cfc1d98a90556c79043046e375c599025d0dbc6ca9cb36d283dc80c032b6c99b31a35589e96826e33a9e6e596059999d35ff99f5688d9d41995a2604a56c31d4b3d212d8622843a else (if page < 22 then 0x7ade1d36274f8b2ca5b1192888911f347a3585d6161e0dd4a7a00f8d9134b2877d9e00785026b744ca06929883aa3c8e9f62b58ae7d352a25aed88775b4a8d722c78ca115e062381574392dd341bb0420437c90c1ba9dd94228a72127449c541a72910cc41d36927566a08ea51e81930 else 0x7bc19ab90c06e672e59ca1428498747177e9c85a407461961955d5108844f891f2449695542ef949a5bf569a6723a6879b218c7827145ec475346d29178786a74245671d9e8f71de635542a49953a52ab127c7cc905cc9c75d13993e54dae6881a4e545a6787c58f711c35b271f19394)) else (if page < 25 then (if page < 24 then 0x4955ead99840a0906ca7b906596556b99974dd593844c4a09111043c54a1596566514e279d1be1f866fa49ca371573dc7439f665468ac2b9370cf391f7c873718486605c0953237d97e204886000065311f4a00d52f501b0f9000236a47d53df4f7c3f897201fa50121b2640f3730dcd else 0x3639bb05948dc05220d9a5b594897474edd52e8d9264cd4fb90b59aa10192834a41509375187a544d554752151e3e6951403568643f86575531967655467b8563d1b6625ddef689d8946255a1d4679e853798c45379d4e11404fe842554977a6c9d940edc7554094be7dd0e6e5541376) else (if page < 26 then 0x8405f407c1d9e1b9d19464dd19c10e043729c51a8981dd5821c50a01dcd15b751cd8406681df08943b6669d0dc9055031945e70f7601b209eedd5410289716204da13fbcdb83fb85b536f8de232c0d743c74d775629d32742cc6a5404a6d32041b550bd2783d74c8d51296eb75ccc53 else 0xabe862a9b346291c30dcb29bc60b212544329b94411b68a704065281368c626189cddb18a13b5227199321d46cd36b49cb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x54e07c7630eb42ad080737aa6b42ad084a11295ac791a47bead087d0ad0ab42ad0ab4237647d675847ad0f944a8435c79bad09ac3153c7cd1efce58ad09daa1f46b42026477437506fc1e1c3d92c387caad087c91f4c7d21f3162bad0870c4712b422a907c800047b81ec2595a2e070e else (if page < 2 then 0x56d2b429156b42ad0ab42ad0ab42ad0805f1c34b2aad0ab424ac2448541c79360a6b4222915021eeeb4212807d700207bd72647b9ad095062186b423d918acad0800c31e88621fbeb42ad0ab4243588aa132cebd4ae8e124f247b71ddc8637661349ad0a4843b403141e087ab9252b42 else 0xad0ab42ad0ab42ad0ab421f0eb4236a97d395c51295692b4238dab421ec6b4237e2b42ad0ab421ece47dad0ab42ad0ab42ad0ab42ad0889dad0a7fcad0ab42ad0ab42ad09a5e1c3eb421e544c8ad087a74732b42ad0a49b1f107b2ad0a9191f2eb42ad09343ad09a5aad0879454d156a)) else (if page < 4 then 0xad0ab42ad0ab42ad0ab42225eb42ad0ab42ad0ab424ce4889ad0ab42ad09a5f6b22b42ad0ab42ad0ab42ad08792ad0ab42ad08779ad0ab425794affad0ab42ad087d5ad0ab42ad0ab42ad0ab42ad0ab42577ab421e5ab425792b427b86b429146b42ad0ab42ad0ab42ad0ab42ad0ab42 else (if page < 5 then 0x4836b425f1276d1e0c79cad0ab42ad0ab42ad08dc2ad0ab42ad087c0ad09645ad087bcad0ab42ad0ab42ad0ab42ad087c1ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad087c2ad0ab42ad0ab42ad08797ad0ab42ad0ab42ad0ab421f16b42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42609967ead0ab42ad0ab42ad0ab42ad087cf1f50fe0ad0ab42ad088965f16b42ad091cd))) else (if page < 9 then (if page < 7 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else (if page < 8 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42)) else (if page < 11 then (if page < 10 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42) else (if page < 12 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else (if page < 15 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42)) else (if page < 18 then (if page < 17 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42) else (if page < 19 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42))) else (if page < 23 then (if page < 21 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else (if page < 22 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42)) else (if page < 25 then (if page < 24 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42) else (if page < 26 then 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42 else 0xad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x62815409a045a084ee82137a084be8212da084a68211fa0847682111a0020008203e01e00e0060020a0030010004101f00f0070020a0030010004101e00e0060020c102080e40638204101f80c70408203f01cc101f80e4063fc08203f01dc101f80ec03f0407e03b017c101f80ec06f3b08fdd81ec07601bbb03d80ec0577603b015806ff01d80ac0373708fdb81dc06e027b701b809c02fc4082031008c101880a40230406202d008c101880bc0232f088cb423b2d088f602f015802f580ec05a02bec05a02b005f602f01680af7014809c00fb80bc0520278f84763e1118e8446d80ec03a01bec03a01b005f601f00e806eb80dc03e017a201100780268804401e00d9e02f008803e7807c02200fbc03e011007cf008803c00ff008803c00f3c02200f005de011007802fe011007802e6807402200db403a011006f402200d002f402200d005c9014804401348044012007,0xa970a680a520a3c0a260a1009fa09e409ce09b8095408f0088c085d082e07ff07d107a3077507470719070306d406a5067606490633060405d505a70579054b051d050704f104db04ae04800453042603f903cc03b603a0038a035c032f030202d402a60278024a021c01ef01c101950167013a010e00e000b30087005b002d0000) else (if page < 2 then (0x1fc0e206f017ff03881bc09fc40de067017f1037819c09fc40de06b027db42bb6d0a5db428bc40da04d016f1036819405bc40da06b026f90348124053e40e2069014f903881a4093c40d2065014f903881a40cbe40d2067024f1034819c053610a4d8428361097d8423f6108ed84223fc0be04f00fdf02b813c03f840be04f00fff030817c09f840be05700fe102f815c09f840be05b027d74257f40c205d00ee102e813403b840ba05500ee102e816c03be40c2059024f903081640afc40c2051008f10288124023c40c2051024f10288134023c40a204f008e1028813c023c40c2051027d3c2834f08fd380dc05e028013c09404600753819c06e028013c0940460076781bc09e00fcf02f813c01f9e06f028813f3c0be051027d34283b40ba04d022ed02e814409b740a204d022d2c28ba4092045004d90248114013a40b2049022e7027812408f45095e281940aa045,0xa890a5b0a2d09ff09d109a3098d097709610933090508d708a9087b084d081f07f107c30795077f07690753073d0727071106e306b506870659062b05fd05cf05b9058b055d052f050104d304a504770449041b03ed03bf03910363034d033702d3026f0240021101e201b3019d016f0141011300fd00cf00a100730045002f0000) else (0x3fc17e0af04fff82fc16e09fbf05b82bc13ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057fb02f81700b7059029812dec0be05c02dc14c09601b7b82dc14e037f106082c4153e20c105882b7c41620ad054f883041620aff105882bc153820b105782a7c41620af056e082c415e0adb105782b4153620af05682afac1760af055dd82bc15a0abe705b82bc14f6e0af053821f9c15e0a9053db82bc1520a7e10608284133c20a104f82670414209f04cef828413e09bdb04f826c117c20d905082668413e09904bdb826412e087b704f826412f9e0af04f823ea4132089043c081e40e2041bf8586fe141bf847efa141fe07b02d80eff81ec0d603bbc8586f2141bc8447b819c0ae037fe07702b80dfc81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2141b884b6e211db88447881bc0da069fe06f02780bf7819c09e02fde06b02780bf881bc09e02f,0xaee0abf0a900a610a320a0309d409a50976094708f1089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a6037703480332031c030602f002c20294027e02680252022401f601c8019a016c013e0128011200fc00e600b8008a005c002e0000))) else (if page < 4 then (0x11a00d89004c3801e020fd0708306020fd0788306020fd0788386020fd07c83c6020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6020ff07e83eff41f60eb05dff83f41f60bbff07e83ec1b7fe0f706b82dffc1ee0e705bff83e41ee0b7ff07c83dc1affe0ef06782bfc41de0cf057ff83c41de0afff07883bc19f0107e83c41dbfa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bfa0f107683afc41d20c9054fc83c41d20a9f907883a4193e20e907382a7c41d20e7064ff837c19e09fe106f833c13ffe0e106f833ffc1c20df06dfe83841ba0cdfd06e836c19bfa0e106e836fe41b20c904cfc83841b2099e106c8324133c20d906b8267c41c20d1064f883841a20cdf1070834419fe20d10678337841a20cf066f703781a00cf065031811dbe0cf047813fc41da0d1066f6834419a0c5db067832c117a20c90628227641920c7062eb833c1920c7e506a831408baa0cd0628117541920c5022c001820be05e02e01600a0808304142041808304162041,0xbcd0bb80ba30b8e0b5e0b2e0afe0ace0a9e0a6e0a3e0a0e09de09af09800951092208f308c4089508660837080807d907a9077a074b071c06ed06be068f06600631060205d305a405750546051704e804b9048a045b042c03fd03ce039f03700341031202e3028d025e022f020001d101a201730144011500e600b7006000300000) else (if page < 5 then (0x1e00e005601c00c002ce006402b00c00480167c02d815807801b00b3801900a80300120051c00ae054018005c028f007002780e006000f7f033813c07e027007bf819809e03f013003df00cc04f01e009801efe06402780fc04800f7c032013c078024007b3019009e026012003df00ae04f01e005c01ef005702780e002e00f7802b013c070016007be015009e03c00a003de00a804f01c005001ee005402780c002800f7c02780f002300f57027805c02300f7802b00e002c009f002b00c002c009e602b009802c009f802a00e0028009e7831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05dd902cea8157440a39a04dc9024df80fee407362031af017d680b6ac05752029a7013d280967c03f3a01d9b00dcb805e5402b1e00f,0xa0909c00977092e08e5089c0853080a07c10778072f06e6069d0654060b05c20579053004e704ab046f043303f703bb037f03360320030a02f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xda06b025fb03681af781b40d7a40ce027ca045012ed03280976819408ba40ca045e6023d6023ce023d6067ca023f605f02ddf02d812ef81740b75c08e017be05700bd902b805fb81640afcc0276c027cc0b75c027cc0af6c0af54027cc0ab4403201500980480228012080f403be408203982039014c101c80dfa8057a8096500af2015e404bd80dc0679405a025b4052025cc0475808e7011ca023aa01d00ae6013d804ee013a804eb007802e3802400fe009003cc0173003cc00bda8eafc58e07c00ce064018009c048f006603200e004c0247003301900600260123f81f00ae03f01e005dfc0e005701f80c002ef005601cc0e002c,0x7b40793077207510730070f06ee06cd06ac069806840670065c06480627060605e505c405a305820561054d05390525051104fd04e904d504c1046a04490428040703e603d203be03ab03980385036503440324031102fe02eb02d802b702a402920280026e024e022d020f01fd01eb01d901c101a90160011700ce0085003c0000)))) else (if page < 9 then (if page < 7 then (0x1ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c084003001280080038810407c03c01c008002300070830417c0bc0580267981c80d606a03301900c7062c001840bc05802800f804001f00d003bc41c20c105f02f0160099ee05f02c015e0a60477141ca0cde283941930007883b01d00d0057d0018008002080f80600208f013c07c02000f806802dc50668326c008003081780b80500105c010007103601a00a0030e106f03701b00d0060f1409a049fd07a8357f41f20f5f7074839f741aa0c5d906a83176c1abae0d5e406a03301900c50427e82f415bfa0c105efe82f41777a0bb056fc82e4133720a904ce082e4133f20b905bdc82dc133ea095f5052d28257d417b7a0b9f5059d98256f41675a0a9052ea826412b5609b045cd82341178a0a5042e2823410b8a089042f903a8197e81e40ebdc0e7ec0d602b,0xa650a4d0a350a1d0a0509ed09d509bd09a5098d0975095d091e08ad085607f30776072006d706b40691064705f005990576051f04c8047f045c043a041803f603d403b2039d0388033f031d02fb02d902b7029502730251022f020d01f801e301ce01b901a4018f017a01650143012100ff00dd00bb009900770056003500210000) else (if page < 8 then (0xeac70303881bc0c804feac71707281c40de02fae01f00c005d02d01500992e03700f806002f011d040f205501e00e006402400ef1026c11e02b80e004c02000f806a5807103280ec05e02deac7030b803901000710370140092030016eec357f5638183900fe06f032013fa01c5c0de04f017f903901a80d202901100480140060027203881a80d202901100480140060025e010007d03c817c0ae037e4071036819805a022009002800c004e706382e01600a90527883b01ce0d006782c01534006002000fe04101e00dc041c00df06d035819c09eea06d033019608ae406a033019004401200500180095903901a80cc0640117202d01580a8022009002800c004ae81c80b405602a004b02022009002800c004b6808802400a0030012ba022009002800c004ac808802400a003001256022009002800c00484808802400a00300128a022009002800c004a081d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051c08dda0e00306da35783581a805602a6b0343833809d6a0afe09800c74038a83a81cc06a03372c38183900c9c58dda0e403270236c83680b5bb0d860da02d6da35883500a9b60d5e0d402a6b03438330099d58e820f003875639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e38a0ce06071418004ee202eb880b6e200dbb583f80fddac1f807ce286ede046db,0x1078102c0fe00f890f3f0edb0e6a0e200d930d7b0d220ce30c670beb0b940b180acf0a790a1509cc0990092108d70868081e07d4078a074006f606ac0662061805c1058f055d052b04f904c7047b0449041703cb039903670335030302d1029f026d023b020901d7019801660127010200df00bc00a60090007a0055003000180000) else (0x5280d405a026012c015bc0be04f826812c08eee05f02c015e0aa0534001e20ee07603a01610007883b81d80e80684b00d803001680a80190007083701b00d00506c02e013209604a0222000e106f03601a00a08003c41dc0ec06802c2000f907a03a01b00b8d805c028013209404470030014209e04e0242000ff07b03b81bc0be8003fc1f40ee06f02fb1814c096047022010fd00b805802a414c0a4f006883381980c80487602f01600ad0520233b01780ad0550290119d80bc05802b41540a48003f41f40ec06e4001f20e806a8314171c50648216aa007c02200f002740381de010007903a01c40ce037be02000fa07302e00f23c03e01b808003e01a008801f8813602c815c082026f107282dc15e0a9e282dc06ffa0e106f03701a00c10506c02e014009904b0253f41f40f106e0334183fa0f907883b81d00cf066c001fa0fa07a033418a0bce202cf8a0bb01dc001fa0f4078837015b0007883b81ca0c505875638183900f206a03480a6000f107703b01a00a9e2819409b3a05d00f8076039015006b8804101ff4037681a80cc064e046b1e4066032018a095f107203501a20cf0628213c41da0b705782a7b41d60be05802bc14d9c0bf05b82bfb817c0af055029811d5500140060024700c205501d807c03b4006001c408203e01e00e0041dac2020c103e01e2e008003881b809e04d01800b7f41aa0bc05c02c8148099e006601a80cc0640300132e008003881b80d004d0185f810007f03d01c40ce03e01bf5638181a80cc064,0x1167111d10d4108b10410ff70fad0f630f1a0ed00e860e3c0df30daa0d600d160ccd0c840c3b0bf20ba90b600b230ad90ab60a770a5f0a0809be095a091008d408b1085b081207c90773071c070606e30699064f05f605ac05890532050f04d004b8047c042603ea03a10372032902f702ad0249020a01a6015000fa00a3003f0000))) else (if page < 11 then (if page < 10 then (0x3fc1e20e106a833c18b7804001e40e606801c6c03141700a004c82179c1700b005482901116e0b005482901320878003fc1f20d505b8267b817c0af05502a411d4005d820008203b0104a80d402e01600ac015fe0fd07c83a016f8008003081780b805002080f80600208003c41dc0e8068030015c0a804800c2e810007a02080f8076030010006802b1d05d02000f404101f00ec06002000d6002000e206e028012408203e01e00a6c008003881840bc04d0100076740ba03f816c07c03b01900765804101680a804801d008dc00e2068030813c08202fbc02000f207402b80e002f7804001e40e805f02b80e2e008003881b00d004f0187f83f41e20ee06802c015b7804001e40ec05d02a80e2c008003081700ae0500104001fa0f107703a019e0cdff06782f813e09a04b023ad807c03681a80c804c0165e010007903b01d00b0038be02000fa07a03a01b00796c03e01c00da06a03201325c06e01f00c005e02600742009002800c002400c004b002000c205e02c01400412803400e006002901300925803c01800b40540240064a00d003801800a40480089400e006002901300900117804001e40e806802c00e29806c02e014009a0440065f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00d003ae008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e01f00c005e02a013003a20050018008002200e0044001fa0f1077033c19a0b088014006002000880380195803001640ac05402400623803c01000740340140064700b803c0100074034014c002040fc07c03c01c00c11002800c00400110060022000e106f03701a00a08003841bc0dc06c0342020fe07c03c01c00c08003f41e80ec06e02f3a01700b00548290111ec0ee074039c18c0a6ca055026811c08c045ff83e81ec0ee06f02fa000fd07d03d01b80bc,0x158a154114f714ae1465141c13d21389133f12f512b9123c11be114110c310460fe20f7e0f270ed00e790e220dcb0d750d1e0cc70c700c1a0bc30b6c0b150abe0a670a1009b90962090b08b4085d080607af0758070106aa065305fc05a5054e04f704a0044903f2039b034402ed0296024c020201b8016e012500dc0093004a0000) else (0x16004001840bc0570248080023ac40b405602a6b103f81840be054e046af03f817c0a804fe046af030817c0a804fe106f037019e0c905002662004f018008002200c0047f83f41f20d805bc780c205b01f00ec04001f00771028208003e818404001d0065f010007d03881ac0b803b8f017807c03b010007c03a0168f01fc0c203e010007c03400ef006002000e80680280110070030011fa0e106f03601a00a09401c40ca03801800a4011fa0f907403841b00b8d5c1c5042eae0e281977601680ac054d620d702d01535885801a8080030815009e04d01000778a03900c974c15802cba60a80145fb05700bb2f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276db07001836d83680b58d016c036c680ae0176860640122e882b015002c0145fa05602a0058028d600ce0660138099c40bf047810007f02b808003fc08d5e05a02b0153811abc1ae05a02a7f03f41f40f807a03801b80c005e4001e20ec068033c1600afe2833410b8a0b8050026412c085e203040830007883b81a00cd06082b68203b01800b404001d005f141820b705902bc14c0968003841bc0d00648304133280340194070030014809be01c007803501980c80608e013407802000e80680297c04001f40e807103580ee3803c0100074034011002de010007903b01d0092038a081d80dc068033811804d1c02e00ec04001f00e8052fc07f03b01c40c204f01f4001e20e50678314161b00c1050026412c088,0x111110ad107b103c0ff00fa40f4e0ef70ebb0e570df30d9c0d380cd40c590c100bb90b700b4b0b260af40ac20a420a1d09f809d309ae09890964093f091a08f508d008ab08860861083c081707f207b30774073506d10692065305e3058c0569052004fd04a6044f03f803a1034a02f4029d024601ef0198014100ea009300490000)) else (if page < 12 then (0x8003841bc0d806683141412801c00c005202600880165807103580ec06002d01273e38a81bc09e02fc680f605f02e016409601b4001c20c105e02e01600af04feb1030817c0a804ff907a039c1920b704cfa02f01700b2056826410bac41e0070e2050410007f03880c005e017e203fc1fa0f907002725c07103580f8076030017809b5881a80cc0649401c40ce04101b80a40497004001c40d0067030813c061ac40fe05f02a007fab9ac758808f58804f88136033815c07002f00b7100fe07d0106da35783841b209902b01532e83c41c20d102701234383c41c20d102701331a030416202e0166b10700182aa00a402200a004eaf07001fc0be054027f0235781fc0be05400ff203201680ac054026012008a01200275638181fc0e206f032554088013c0920300100074023c507802780e004c024007b880f906482bc152099d6065d0e28130091ab838a04c02476a35781c40de064027d54009ef02ec16e09f04d026411dd0038a0c803901680ac054009002800d7004001fc0e206b02680c00232801c00c005202300474003901680ac054009002800c004e806ed011f3e376d54027804401e0048e018409a03c010007402800caa8110028013c08a0300100044019da8d5e06a0330192aa044009e04d02280c005202000880126c0b601f00e006e026009f4037681fc0de064027eaf07001800b405602a7883ac1b80cf06682322004f02280c005a0200088017b51abc047c08d5e013e046af039c400a004f01800a4040011003f6a381df810007f039813c07dd80c505e02b4154085ed46af03901a80cc064,0x125011f911a2114b110c10b3104f10100fc70f710f4c0ee80e9e0e3a0e080db10d4d0d0e0cf60cde0cc60c6f0c3f0be60b9a0b4e0b0f0aea0aab0a5f0a130997094b08e5088e0844080507d30787076f07190699063505eb05780553053b04fc0498042503e60366030f02c30277022e01ca01a50180015b00f700df0095004c0000) else (0xdd806102f815009fabc1fc071037819005fabc1fc071037819009f4104001c40dc04902280c00400110075c025008003881b00ca038014804401bda8d5e17004001fc0e204d0148047ab1c0c38814104001f40cc030016db82000fe06b02080ec06e030017de025008003c81d80d0030014809a000f207603701a00ce058023009a5811c01800b405402000e8068019100278124060029010007c023c4096047006002d010007400bc40a082000fa04d0100074023100278124082029010004401d4105d81f40e204101d80b402b55022004f02280c0040011007df023808003e816c07602000ef10282055020809003e01d9601b006002d01200740236004001840aa04900e80463805c01d808003e01d00647007602000e805002200be284d80ec04101d80dc02d7804001f40f205802b80df8814104001f40ca030016fc83c41600a905202235783800fe05f02a007f880f906482b4152099ff07883b01d00e1067cb006002d015007400bf20e5054829811174813c09000f0042aa838013006000c5a7054027805001ef106482b4152099aaa0fc05701f005d5541980ae02600bbf41f40f1070833781808e3e0ce04001fc0e406e03201780a8050027813407c022009003af008003c81d00d006002d015009003800c004af015804001e40ec07403001580a803800c4b823c0b703700dc06002f010007c03400ef207103601840a004101f00f0052020be04b017608003e81c4076030016806fab1c0c2f817803e81e40ec07101d80e30010006e02080f806002f013008001d40078030010007403401400880380190007903a01a00c205e02c0140070020bc04a016e08003c819406e030014f2035019006e02f0138048014004f2071027812408203e01e00bc0410004101f00e005a01d00d00500236004001f40c2057010007402f7e01d80bc0568230082031008cb807c03b01800bc04c011005cb80dc04101f00bc05401100771028207b01800bc04001f0074780bc03e01d808003e01d0077101c0080038818006002f00fcb80e206b01f00ec06002f0075c01000710370140092041014c700c205b01d808003a014,0x1870183117e51799171b169d162a15b7154714d6146613f51391132d12c912651201119b113710e0108910320fdb0f840f2d0ed60e7f0e360dea0da00d570d0d0cd10c920c530c140bd80b990b5a0b1e0b060a3a09a20917088c08100792071206950619059c052b04bc044d03dd0379031302af024b01e70183011f00bb00570000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x55507f03800fc060ba009e00f7f03f01f20c0008dd02d3808ae916a40456a413c02200f5d22d3827804401ee106a830413f0007c83d01e20d805c02a6000fe07e83d01be0dc06082eb601900c1054028013209404802135881cf2e04b81740ae05601b807c03000744009e04d018008003a0110077e83b01b60d006783341193a05d00f807803b015004ee008003c81c40dc05001800a7f41f40de06d833c19a09a8f017807c02000f804e800c003c818408203e01e0082000e106a833c18a0a0027d8010006102e016009e020e046af02f815009e01f8f018409e03e010007c03400ed706482e014009f04c82223c03e010007c02600ebc02000fa079034015c071ab838a05102780475707142e008003881b80d804f0186ae0e283578a13602f815c08203b01beb032e87141980c8c680c105f80d805d0007083781b80c906282835707140abac0cba1c5032eb032e87140a204f008eb032e87142e011004001c40dc050017808003a0110076ae0e2839758197438a005d6065d0e282171b02d815c04101f80ef4419a0c505e02c015a0a4e805c02c015a0a90446002000fe076037017808203e01e00e00410007e83d01e20d106683141791c02e008003a01a0066b032e87140ab40040018408203e01c00c003b0007e83e81d80e1066f102000ff07d038419e0afe204001fe0fa077037bfc1fa0c105f02e01600a0d601c5042819757071400bac0cba1c506aeb102f815009e01fd6216004001840a804f024811404001dce04001b80c205e027812408a030010004401d2c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bb802000e206502801140617f04001c40dc06102f012408a03001058010006102a814008a020,0x13e713a813831347132212fd12cb128c125d120611a21132111a10a710430fed0f960f320edc0e920e2e0dd70d800d340cd00c7a0c300bd90b9a0b270b020aab0a6c0a2d09d609b1097f0933087f085a082807f607aa0754070b0681061d05d305a1053d04f3049c045203fc03ca03a50373033402b4021d01c6012c00d500570000) else (if page < 15 then (0xd5e0e003501980c8060f005702b0082031008f883ac1780b005682901192e01f00c005e0230075e010007903981a0083c40a0010407803001065c31a04b01740ae05601b008203c01263409402a00d004101b80bc049100280124082029010004401dc08d5e55408f04700c203e01d807c03a011e203e815e0ad04d6f02dc14009f04d023b0010007f03b01b80bc04101f00c00417804001e40ec06502280e2740ba03d00f807803b011eb10e201f40f00600104001f40e807103580ec06002d0065f010007d03881940b803c8e01840b603b0100074019550220050018008002e0110040013581974aa81c5060020008203801800740238a0b805802a414c085e060f00387e83c41dc0e806802c35885801f008003081780b405001071409a005aaa1c50540130090028e204b808202f016804400fc0c0e406a0330193f41f40f10760370183960ba04e026f2e04e817407301f00f003e01ded46af2aa04b80e406e03200f8076030017803800955008a01d008803400d10024810405a01d008803a740ba01f00f007602300d4700aa04501d808003e01de202fc15fac0cba5540e2844009e041018007402200ed6065d0e28397f41e20ec07403841920afbf40ac0540104062011d0c0d705b826412802900880263805c020808003a0140067141e00e50380130091da8d5e55409701c80c804f01f00ec06002f00250410006102a814007803801900900418008003081540a004502080f8060020e202fc13fc407f82ffab1c0c2f808003e81e80e807103300f3ab1c0c0de06402780bf0010004f02080f8078038010007c0278004101f00f0070030017808c04000eeac6af07801fc0de064027d000f206102080f8078030010689080039019e0b003e01c009955415809e016007aaa83f813c07e00f55507002780c001eaaa0e0054018005155415c0980170063b5169c0b405602a55507f02600fc018,0x15c8157c153314dd1493144913ff137f131912b5122811eb11a2112510ce1077102b0fbb0f640f0d0e9a0e0d0dc40d9f0d560ce30cc00c740c1d0bde0b950b660b000a590a0d09b6095f090808e50858082607d00784071e06c7067d05e3056504e804c504a2042203d6035902dc0283021f01b9017a013b00fc00bd007e003f0000) else (0x12e03f813c07c03001780a801ddac3880fe07e0082fc02b0120041018fe83e41ec0f1054e340570240082031bc04a010007903380dc060029e203c415a0a9b802000e206c0340184060011aa812c09400ec07002d0148098023fe0fd07083781a00cd05076b07c830417c0b005001f36d07141ac0d4032815bfc1fa0f9066830417c041d621c40408104041ac42c00f804001840bc05001000772f8714083f20f607a03c41b00b8ed45550e283575887100f807803855507e02a00f8028aaa0fc07001f00c15541f809e03e007ae8030414201e00c555064027809001eba455507802600e0018aaa0a804c00a00318d8aaa0f005701c005d5541c00ae03000baaa83801580600167702dc15e0ad054826411c084bf45d107883341920bb05c00b00515e09f04782133c13e08f0424001fe0fd07a833c17c0b78003fc1c80d406782f816f920a904502273415a08d0437702f815e0ad05482381095f8aaa012cf057823c109140860426362e883b813208e04200d805c02c01450018008003f81040760380107e83e81d80dc05802b4119ac438a0f9030817c0a9fa0f907883841a80cc0648314182084aaa0ae04800b80217804001e40ca05802280e2f008003c819c0b0027b802000e206b0278134061fe0fd06082c013e0998003081780b605001d808003a014c0040014008203e018008002200e0047e83e41e20e106482e2000f907a03c4192099d841c506a7f83f41f20ec06e02b758071415c09c030817409002ee283fc1f204ee806ed03881a80d2029bf45d105602a004bc409b01a40ce03e01c005a5c07101f00bc05402600747009a03b010007c03a014,0x12dd1279123a11fb11bf1180111c10ec108810150fbf0f660f1a0ec40e850e120ded0da40d720d330cf40cb50c760c370bf80bac0b6d0b210ae20aa30a4009cd099e096f091808c108920863080d07e807b90797071706b3065d06110594055504fe04b4045d041403a4032702de0294026f022601c001900144010500ae00570000))) else (if page < 18 then (if page < 17 then (0x17809e04d01f00ec06002000f80740237403e01d80c005a02a010007403400cc003f81c40d605e028010407c0300106e02800f807602f016808003a0110075e02e013407c03b00f807402200ec205e02680f807601f00e804401dc409704780ee030017808003e01196047008203c01680a803a01a008d540b0817807c03b00f80740231e03f813c07602000f807402310038818406001d008803000f4104001e40b004901800a401180080034010405a0290100023fc1fa0f9072036c1800b604cc001fe0fd07703901bc0be05bfc03c010007c03a01300700326c0b603f81e407c03b01b809bb017e0bc05c02bc15a0a90444001fe0fd07703901bc0d405f7f03e41c20cf062830413c099e205f823c08003f816c04001fe205f825c08003f819c06002fe205e00f207102c010407c029e406002d015008003a01a00671026c07902b80e004c01fe283f81e00e0037818009f7004001c40ce04f02480c2e007903881b80a0041014c001fe0fd072035019e0beb702f010406e02f00f80467407f03580f007602f00d5e010007f03c81600aa03788014008202d00e804401d10030813406001d008803ac00790308178092041008f100fe07903281040400148003f81c20d5062828013d2e03f813c06e02f01480463c07f03080ec03e01d00b71025c06b01780a403e011bc01e40ec0710328106500710328104052026ec05d82c015e0ad0526af07f01840be054027fe833415a0aa05202325006801780a4022007fd07582c015e0ad05268706601f40ba05600ef1025c07103380bc05bc401780b403e01d008f3f07f03e00fc078aaa0f807801e00e1c407b02bc152096e7e0f807801e00e1d041f009e03c007b880fd06d82a813f5541e009e038007aaa83c01c0070030555054027805001eaaa0fe06401f8091abc1c00730307d83dc1de0e48083e41e20118e01f40e4037011008003e01d00d005c01800a,0x15d9155d14e0146313e7137813091298122711c1115d10f9109510320fcf0f6b0f0a0ea60e430ddf0d7c0d180cb40c500bef0b980b410aea0a930a3c09e6098f093808e1088a083307dc0785072e06d70680063605ec05a30557050e04c4047b042f03e5039b035c031d02e002a10262022501e601a70168012900f700c800980000) else (0x3880af05682a6fc08003f81e80f207101f00dc05fac43880f903e01823c03e01d808003e01d00b003b57033813c011007f100fa07903b01a0082011a082e013209604402000c205b02800ec04001dd5e17007c02000e206e0278134060029cbc63605d02b813c04101fdc010007903881b809e0490187f83bc19e041018dc0100071037013c092041014dd005f028012c08e01d80740371002800c005a02000e8044011cfc1f80f80780204083820ad0548107dc1ce0b805802a4149960bc05802b414808be283941780b805802b4153c08cba1c502d015b1b02b813c09002080c403d7408002080f807803b01800a804001f00e8050019c80cc06403141780b805902901098d816c0ae048010406c031c6c0ae0560240082031f605f02e016e0b0054829814209901b4a00e206501c00a404c011f1062830416c0ae0548216000ff07e83b81c80e1060827e000e206e028013407803001680900237e04001fc0ec07103580f8077abc2e00f804001c40dc06d02680c0053da8dda0f003876a35783c00e11c01d808003e01d0088016000fd07d039418a0bc8003f41f40d506282f2fc02a0120041018cb80dc04101f00bc04c01f008f2033c17c0b705802bc109ab838a10007f83f419e0be8e017009a03b010007c03a011d621c403f01f00e17e09702ec16e08003f81b807c03b01b80c005e00ed5e16007f02000c2058028013c08a020b802000e20650278114061fc0f003801840be054027d8019e08003781840b004f0106af0b003f81800bf04001840b00500278104041ce0e406782c015e0ad054822fb81c80c105802bc15209f0470213b51d04d5f97438a0e003501980c1c58d6065d0e283925c06e02780f806002f014801ff41c20de068032413e099d5c1c50308144023ac038a09003881840a355029006802c014009e04900880280096a0aaa0900090043ab1c0caa80c004001b80c804101d80e006002f0070012aa04b825006501f00ec06e03001780a402355029c0ce03701780a004f00700340130005002080f807003000e804401c008,0x1796176616f516b61652161315bc152414a4144b13e713ab134712e1127d1231120211b91170111910da10810fdd0f6d0f140ec80e4b0df40d9e0d3a0cbd0c590bd90ba70b750b1e0ad40a8a0a4b09e70991093808d4089507f00770071906c3065f05c5056204f204cd0481044203de0388034902fd027d023e018a00fd007d0000)) else (if page < 19 then (0xba00ff06f835003dc407c8384180011ee072030417c0af0568238109dc0e406082f815e0a90470212000e106a033c1920c104cf2033c1820be05782b4109fa0ed07302b7880fd07c83c77687101fc0f903f01f00c1fe0f907203781a80c1057f2033c17c0af055029813fc407e83e41c3c20dd06b0337880f907081f4041c407603981600ad0467c83681b2099d5e07203501980c80220050018009e20e405f02bc15208e0427c83c41d40e9ba05b02cffc1c20df06a7141e20e106e03601a80d00507f83f41f20ee07203781a80cd05f8267fc1de0e4057f883bc1c80afe406f034019e0ca06302bc109c20df06a033f7c1ba0d404bf883bc1c80cfeae072ed47410397f83c41de0e4ff06f835019ffe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15f00070835019e0cd06082677c1a80cf04fed03581a9d40e60725fa2e8871015e02c0147102e016009d02000e206b030816c0a003e0180083880ff07582f015e09ae203fc1f20de05882bc13e096e200cfb41cff880ff07e83d81c3c407f83341600af056eb034383f41600ad055007402200dfd07c83c41da0e807202df76004ff41f40f406e03341780ade204e80fe05b0150076aa87101e00e005702000c003000fcb0078030016808c03a0119401e40e203801800a40472e038813c07c02f01180463c05b02780f807602000f8047ab1ac438817c0bc04e810007903a01c00b005401c6362e887101e202e0165fa2e884b01580a802680f006002a88014009a0300168080022007e203c415e0a9,0x11ac116d113010cd106a10130fbd0f8e0f5e0f050eaf0e590e290dfa0dbd0d730d440cd10c7b0c4c0c2a0bfb0b970b1a0aeb0abc0a590a2a09fb09cc09b4098f09600931090208d308a40875081e07ef07cd07ab075f06ba0670060c05f605de05a1055704e4048e0476042003d60363030c02b5025e01fa01530107009400300000) else (0x1c502700c70415c09002080c7141700b705802bc1520858003c41c80e106a03141820b005782b41097e81580a80480104063c80e106a034419e0c50424001fa0f107203501980c506082c015e0a904268832e87142000fd07883b819a0bc05802000f206102f00e00417e018209002080c75881840be05400ff6a07801c0047c08d5e17004001c40cc06402800c005e02d011002800c004d625d02aac7807c02f010007c026011bf45d10e203c4058028b7054828013e099042f102fc08003f81e40ba05bed46af2e815562006102480c005202000880331b17441820b101700b3b515540d406603200880140060024801a80cc06401100400140060027102fc08003f81e40e206b01f756381955025c0ae042019009e03e01d80c005e004c204d02080c004001d00a004401d74017409c04800f807603001780b404001af906a83041520410184b00d604101800b404801d008ff83501820a004f826411c084b5009002780bc02400f00265d0e2835418209f0306b032e87142000e106a033c182099e106f830413f0007083781b80d70500267f41f40f4078839818a0c1d6217806282000fe079035015408a038d6213605b01680b204501f00e006e032d625d22aa82400212c038813407803001680900231c030816c07602d00e8047a01bb42f008003c81d80d406102480e3880fa077036817c0bc05782a814c09c0427141fc0fd07c832418209f04cf101fe0fd078c001fa0f906f83501780b8c6c5d1072033c17c08e04200b80580288003c41dc0d406803141820a90424001e20e406a033c18a0c10548213f41f20e8070835019e0c90628222000fd070835019e0c90628283e41e20ee072034019a0c10587e83e41e20e406a033c18a0c00580210023fa0f907202bc15a0a9ff07e83e41c80d406782fa000f107603901a00af056ea033c17c0a004f8264109fa0f9070835019e0cd04cf101e20af056c001e20ee06a034018a0b00548213c417c0b705782a8153fe0fd07d03c41c80d405f02df880f90788300023c4070827c133800be05b828013e099,0x17a91786174a16f41669161d15c7152f1461142213e313b112f012cb1274122811df1188115610f210a610330fc30f5f0eb80e490dbc0d730d0f0cac0c530c070b940b650b0e0ab80a3809b80979091508be083e07b3074f071f06c8064805d7056604f60492042f03a5035c030602af0259020301d30162011900b6007900490000)))) else (if page < 23 then (if page < 21 then (0xe2830416e0a004f826411dc508003fc1f60f807883901a80be05c02dc1600af8003fc1fa0fb07703901a80be05c02dc15e036bf02000fe06b02f013c07c03b8003c41c80e106a03141820af05482138a10007e83941c00d405e0272fd174418204101600a32e87141c00510278046fc030408202c0147102f012804001e40e202900beaf07f017c0a804f00feaf08f03800a804f01f00ec04001f00e803aaa011402e00a004dd02aa801f3813c09004782172e87141aa0b705802bc09d1002280c00400110070016c008003081780b004f01000472e871429c0e006701b80c005e028013c09200e8003f41f20f1068833418a0bc8003fc1fa0ee07603ac1a80bee0617e04001fc0e406e032017807c03b01bf2033c1820b705802bc109da8dda10106081f00f00720384001840bc050026808003a01a008f6a2aa830414201e00c7030b802000fe07903901c40d406402800c38812c01780b404801d008d54011f6a2aa8240021dac2020c103f01f37687101f00e00408106e8047013c09c02680ec040014d0e16007c033010006102f014004001daaa1c506a833809d97438a0cc06401975881fc0be054027c7007802000e804c019ca0c505c02c0152088aa814105b014008203b01b80c0040011007002b8a0ff07e83c419e0cc0277141fe0fd070813a000f107703941a00c5e283fc1fa0de06a033813c04e01ffe83e41c20de0680282000f107703901a00c9062830415b7402000ff07e83b81c80d4060807a000fd07883b81920c506082b6000fd07883841bc0c90628283b583f01f0081020f142000fd07883901a80cf06482c3e01c00d406402e014009904a0222000f907a035c18e0b88003f41f20ef072033418a0c18003f41e20e40678334161cfc1fc0f80780204083c508003f41e20e106703341830006102f013406001d008803b8a0f9067033019009902776b07783901920c103e01e32e02e813c09c040010407c03801900c0054020cb813a05d027813803e01e00c805597017409e02080fefd17441580a804001e40e206102680f006000c,0x17a4174d16a8161015ac152e14ca147e143213f3138f134312b612771252121611bd11661102106810040fa00f130ebd0e570de70d9b0d0e0cb70c9f0c6d0c2e0be20b7c0afc0abd0a7e0a3f09f509ac091208bb087e083407c3077a07090696063205ce058f051e04ae0464040003a9035d02f90296023f01e6014c00d9009a0000) else (if page < 22 then (0x7141fe0fd078039019e0c105782138a0c105b82bc15208ecba1c506a033c1980c803e013807f0007c83c01be0d406082e008203001076a3579748aaa09800c71413e04e8003f41e80f107583981c00d406603141820bc04e65d0e283800e2051008f0335895502e012e08802000f2071028011408203e01800bc040011e2818409c04d01f00740238d8bf20de06a030415209f04c821006dbc0d406082f816e0a904f8264108036a082000c205e024811406002d0100074023dac1be0d406082e00f8078ee072030417c0af054827c1090107c83040820300107883841bc0c90608266e807141bc0c105b82b815009f0420063c41c80c105f02dc15e08e0427141fe0de06082f816e0ae054028013e0990478213941980c506082bc15a09c0480212fd1744b500ac0540270100050022810407c0300100048022008e7e0ef06782bc0fc070cb813605d02d815c0a801c005b8a0ff07e83941c00d40608273bc182080038813408203001680475707141980c8ba01c5064030416e0af054824010801ec1057821407ffe0c1057821407fc506a8216f008003e81e40ec07101c00a7fc1ee0e405f02ec16e0af04700df2f02e816c09e02080ffb583fc1dc0e406f03501820be03f01f2e807141820b70470078031abcba057e2aa81a80cc064d62160062830417008003f818409e02000e8046000fd07a03981b80c505e6c032016e0a805002641280900424700b803c0100074027c507c83c01c20ce06680c2fd030413c09002080c403dd58d5e073e200b4026011eac7030bf04b01c80bb04001fc0e203e01e00ec06e03001680900192803c819c06e03001480938817009b02000e206702800f8070030009c7007802d0100074026011de06a030417c09f04c8238109974182079038813808203f017008ee915fc1b00c104a022004401e00c40018409a04101f00c004001d008803a000a004d02080f8070030010007402200eed60f0076037018207802080c2000fd07c83c41a00c506082be5806c01d80c005e02d00665c05d02b815809e04e00f80600200066b10a082000fa07903401500760380100076000ff07883b81d00cd05867033018204e0265d007f83f41c80d406082bc03d8d02580c1057010407603901800740230007f03e41e00cf064830409c041,0x1a1f19ae196418f1187318271804175f1713163815e1156114e414591400139d1353130a128a12271182111210440ff80f920f2e0ebe0e8c0e0c0ddd0da10d7e0d1a0caa0c5e0bde0b850b2c0a920a3b09cb0981092a08d108ac087c07a1074a06bf066806050592051f04a2041803b2034e02f7027701ea0193015700f100710000) else (0x33815c0900478216000fd07c83c01c00d806082e015a09c020c001f20f406482a4133ab838a14102780f806002f0100074024011cba1c506603200d4066e284001fe0fd07d03e01e20e406a0334083abc23c0e002a013c08203b00f807401dac0cba1c5088014009e04101800a404001d008803aaa87141e00d50385d02aa84e817407a01f00f00770007f83b81c80de06a02dc15f740aaa0f006401c009155438a0f004281c2040fe041fd07083701a00c104ff141f20f0068833818209002080c38a0e5066030415e0ad04e0242aa07142000fd07883a41c80e006803201800af05602a012007f03c018009e0410180082aa03801900c005d02a00fe068030013c08203c01c00c005a020008d54088014009e045018009c04001d008803a000fd07883841920c5060827efc15502200c104e01400820110070034013e20e106082f01700af050027fc41d40e405b82c01520a4c6c5d10e203c4120041018c001f20f407382dc153748b4e0f804f01e003dda8d105a709604a01900ac054010407803701680740238d815c0a80480104062011e20170082030016808003a011fe07e83e41e20e106482400f00700304001fa0f907883901a80d10628304109dacd6065d0e284001fa0f907783040f8078ba455507002400c00108003f41c20de068033c19a099d5c1c508003c41c20d4067033018209902780f006002000e8047b51ac0aaa1c5072c001f20e50708314133abcba055507001838a10007e83e41c80e106a0340140084ed45d02aa83800c1e20ee07383401980b005602a6fc85001800ba05b0200082030dd06b031413741078033017209f04c81c408203e0186af0b803f81f00f0038819009e04902080a72e87142820f807002000a004f02400c004001d008803b00100071027813408a04101f00c005e020008c001c20d40678324140099e2050410007f03b01ac035dac3880f407081f80f9ac42e0080038819009e04d01800b6e8044013c09c048013c09a03001070235785800f206102f014008202000ef141e00d50380130091c50270127e41e20cf06283041520410184001f20f1077039019a0c1054f083141820b604f026410be40c205e028012408203e01e00c0041c08d5e5d00b0033418208003081500a0049022808003e018008f141fa0f906f035019e0cd0274001c40dc061024810407c0300148080023da8d5e17004001c40dc050024811406002d,0x1b861b4a1abf1a7519e8199c1911189117ea17ab174516e116951656163415eb157a151613fa131f1292122e11a1113e10e8108f10450ff90f450eec0e880e0b0d8d0d000cb40c500b820b430af90aba0a3c09fd099a09340905088707fa074606af0658060105b5054204cf044f040503e2037f031b02c50249017b0117008d0000))) else (if page < 25 then (if page < 24 then (0x358871028208003c81c008203e01800b40530007f83c41c80d4067831415e0ad0424001e20ee072034019a0af054f5638197e8aa812e05602a00c804f01f00c005e00e0026b032e87142000e106f033c140099bf05e026c0b604001fc0f2056027811407c03b01c00dc03c0188003841bc0cf0668280133dac3880f1048020408374c3880f102080c7b587101f00f104081075787102820e004001b40cc064030010406002f016e5f0a0833810005e02a01075784a01e00e003501980c003801800a404d97038a13605d02d80ec04100b65e31b17442580ba05702b015000cc6c5d109602b81580a801d80335785c01e00e004001b80d40660300114061c506702a013e09002080c6fd15541e00a80480104063dac38814107f03e010006e01f00c005e026ed61c409b03f81f003e013005afd03c41820b101600a3881790208080023c407f83f41c20add621c407083000f807902080bc053aa0c505c02801320969d02e80da06b01f00f0076032d5e5550e283801980c8030555066027809801ee506282dc1600af054d550660320098048e202000f207102080c00520200047102f811c04001f40d805c01000778816009b02000c205c02b810404c020e203c415a09903f01e0082020008f1015a0810208047a083e01c0078030710082031008f1028207401c008003e01d002f102ba14107082000f207603901a80cc05a02b013007c0220100074034014e2057428208003c81a80c004c02080c004001f00e804f7687101f00f007282dc102041ba20f805b82bc13807802080f805a029008dd10e283e016e0af03c0104062011a082000e206502800f00700320180053fc19e0be05782a814c09fe0465d2aa0714180080030814008203e0180080023c20d7050027c132088e8071706002d810007f02f013c08203e01d80dc061dac3880fc07881e0041c408e008003e01d00a0032400880300120080028012006002702357871028208003e81840a00380100076820cf04001c40c2050027813408a0300100047811abc1e00c004001fc0c8061028013c08203e01800835783c018008003f81b40c806102f014009e04101f00c0041abc2c00fe04001840b805002781140418d816c0a802080e78a0f9078033012006102700800236007e83e418a0c105c02000c205e0280083e41980900308144021c407f83e41ae09f04ceaf0e204e80fe05602a008c03b00071037013c09a03c01800b404801d,0x1bc61b391abb1a5719a319301864180d17c117821736168f163615a9154314d0146a13dd1386132d12a0123a11ee11b11174110110b810540ffb0fbc0f730f340ec30e520dd40d630d260ce70cb70c530b600aae0a4809bb094808ca087407cd078406dd0691063a05cb053e04a603f2033102b1027202010176012d00e3007d0000) else (0x702357871028207f03c81c408202f00f80776d1abc1fe0fa072035019e0be05b81580a9d58d5e14107001f40f207103001680a803b01c00df8814104001f40aa02000ef5638187102820f8072038419e08003e81e40e2041017eb10e205041e00e104001e40e204100f8077ab1c0c2820ff07703901bc0be05b82000fa0790388198078038ba21c40a083e01e00e407082040e2041017eaf2e815541e0070e202000e204f02080c005e01fe061780b803e010007103081240700370187023578710100061028010406001f00ee8832e97442e00c805402000e206e02781072e87141fc0f8078038019c0c104001f80e204c02080c2000fd07c83901a80cd05c02dc152099ff07e83e41dc0e406f035019a0c104c81078a14101f00f007602a010007403400ccba1c50a083f81e0080038818409e04c02080f8060029cba1c50b80380100071030013c060029bf014006002b015008002080c25807102680c005a02900ee5c06a033c1740a0042010407ff20f006082f81600a002080c32e87142e010107083540e206e02780c3b583841bc0d005001f00f1f20f006a8304082030d6065d0e2850410007103701840bc0500180083e41e00e106a03401820a002080c3a01bb4c6812e05701b80c804f01f00ec0600120027f83f41c80e106a033c17dac42c008003081600a004f0228082000fe070835418a0c10506af0e285f82f017007f03e01c80d4066032015008003881b809e04101f00e0061dac1fc0f806001b80bc04101e00df2e87142e00f806a82000e206e02780c2000ff07c839418a0b7bf00e406782f815e08e04201040637e01c80af055829c058028cb80ba05b010407ffe0e405f02dc1600af0470212aa871410a04c02465e2fc82e815c04101fe5c05d02b808203fe283c010a0700260122fc07141fe0cf057827c11c03101600a39019e0b705802bc13e084d5e65d0e285041fc0f006082000e206102f013c08203000ed540a0817809e04501f00f004001f00e806b5897e438a16007f83b81bc0c005f02000f806102f01680a805002080c003bc08d5e0c004001840be04f022810407c030d6211e08e018408a03e01d808003e01d00765d2e9155438a16007803801aa09c0400178090020bf45d10e284b02500ac05400f0070030011e5d0e283c00de04f017e7831417c0b705802bc1520849b02d807c03801b808c02d0404397438a0f1068833c0c1dace826af31b174438817c0bc04b82500f107002dc15c0a804001e40c00410186af2e885e025c12807002b815008003c81c40c004101f00ec06e030cf06282e016e0af05682a410dc506a827809804800f6b132e87142e008504001e40e206e02780c3819ac438814107c03c410006002080c005e02d,0x1f171e8a1dfd1d561cff1c4b1bbe1af01a631a2419c0193318b31826177216f4166a15ec153814b8145213fb1395133212b21259121011761106105f10090f960f3f0e3d0dca0d4a0d000c8d0c340bf50b920b530b070ac80a7e09fe09a808e7085a076506d8064b05a4051704cb0468041103fd03b102af01d401710127009a0000)) else (if page < 26 then (0x17e8b4e1c405782b013207903881a80cc06002080ec05c02200e806000fc407e82b013208003c81c008203b01880b803a01800876b2fd174438814107e83e01580a804802000f207001f00f007603801800b403a010003e7832416e0af04c821c109ac438808003c81c40c004100e80480237443880ad03800b8058028e045d10e205e026c0ae056826410007d03c81680a8041c6c5d10e200b8058028ed46af09601c80e206a03300f006002d0064b00e206b01d80c005a00cba01c402080ec03a018bf45550e203e41ec0e0066827c13206001600a3a819a0bc05b82bc15a0aa053dd02aa83f81f007e03c5800e206102f0170082011d5e1c40a082000c205a0280104078023aa811e08e04400c203e01d80dc06002000f8074023c40a082000c2057028010404dda41aa0bc05c02c814809903e01e357871028207902d00f007002300f8076e8155400b10018009c040011006001e6c07602b80f807003701900a400f740aaa00b91020de02500b704001e40e806801c00dc0600290124001fe0e1068032418a0a004cf6b0e204041e20e10104001c20d5068031414009eff078839418a0c105802bf2e87142000f907a035416e07ecba1c5067032009d0007e83e41e20ee07403901a00b7cba1c507883541700a903f01e23e0c0040010407c03c00e806801941026811408203001680a403a014cbc0f107203041600af04f023808203fcb81c50a0833c1740ae04f013c07c03c018008003babccba5d02aa87142c00e004f02000f204f02600832e87142c00e00660320100079027808003bac0cba1c50b002000f206102f013c098020d621c50b003e0180080030808003a00fd6216007c038010005e028008003bc08d5e0c004001e40c2050027811408203e0180076e8155426c0de05b028013e08e01f00e006e01be2850419e04f01f00f0076030017808003e01dcba1c507f017c09e01fe046af0a082000fa07901f00ec06e02000f80778807102080c6e815540e7cfc3880fd078038415e07e03e01c38813a09601ac07c03001680900357443880e005401e40e206a0300104061abc3880e003c81c40d4066030010406002e0168074031c40b804e810007103581a007c03000d71028207203501980c8030016808804001d009001b8810007c038415c07e03e01e005dc0c28207903881a80c804101b80c0053abc2820f807002000f207102d012407003701800838814104001f40f206b01f006bb51abc38808003f8190082030017de01000790388154092038ed61c407283840fc07ced4740357871028208003e01e40e206a032015809c030017808003e01a,0x1dd11ce91c371b1b1ac51a4519ec193818ec185f180817bc172216bf1673161c159c14f51491141e139e1379132212b1128c127711df117b112f10d81082101c0fdd0f6c0f060e950e240da40cfd0c560bc90b3c0abc0a4909a2090808700824078a075a073506c2065105d1051d049f03fa03890309026201fe018b013400e80000) else (0xe061c40b8050427408003f81c80e206602800f807803801900c0034014bf45d12aa87101fa0f904c81c40c205102080ec03a010e203f41f20e606c033c19a0c905782b6aa871010007f038818408203b0178074021c407e818408203b00e8060023abc38814103f81840a00410118077880f8030810407601d00c55504c0240030010ed45fa2e887102e012e09402a010007102800e005e011e061c40bf05e025c0fe04001e40e203e01c00c005fc4038018408203b00e80631b174438814107e83e41800ad04f82640ca03c01c00c005f748aaa0f004801c002155038804101d8074031ac43880f90300083ab1c0c38817e09403f41f20d405782a813e09904202000fe07101c00c0053ac4d1217e0b003f41e80bc05682000fe07103081680a803e01b808003bc40a082000fe071030816c07602c0100074021ac4cbe1c407e83e415a09904001c40c205a02080ec05c02800e80438808003e81c40c204101d80b403b74438814107e03d817c0b8056026410006102080ec05801d0086b10e205c01fc0800388184092041016eaf0e205041f808003e81e00e206102800f0076030010007803a0180096ed0e20380102041dda1c407c8204082011e203f41f20900380180021c408e03fc1fa0e006482b415209f04c80f004001dd6211e030815007c03b010007c03a016,0xf5c0e740dc00d420cb50c510bde0b870b480a9409ed099608d50889083d07fe07090621058904ae043d036f02ef020701c8017c012500800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1692 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11002 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000100000000000204000000000000000000000000000000000000000000000180060040000100005105000004100000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11003 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11003 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11003 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11003 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11003 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11003 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11003 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11003 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11003 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11003 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11003 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11003 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11003 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11003 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11003 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11003 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11003 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11003 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11003 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11003 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11003 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11003 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11003 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11003 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11003 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11003 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 28, refAt (1664+i.val)<11003 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1692) : refAt i<11003 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11003, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1692) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11003, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1692
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3181b8800c606ea003181bc800c606fa003181f7800c607120031815f800c6084a003181c6800c6071600318162800c6199e00318607800c6045a00318684800c609e200318038800c600e60031803d800c601b200318088800c6025200318691800c6193e00318695800c606520031801880256012a00af8522802be1a5200af81c2802be0ffa00af863c802be0cba00af805f802be0ada00af8688802be0e3a00af80ee802be155e00af85df802be0ad600af83ae802be03fe00af8687802be111200af811b802be014e00af837b802be06de00af81b9802be06ee00af81bd802be06fe00af82be802be0bca00af8309802be177a00af8118802be0f0a00af82f0802be1a0200af82eb802be041e00af84b1802be0a9200af837a802be0f4600af80aa82e92014f03ef0053c08b4014f0d090053c303c014f02a90053c18c4014f0bbd029540256006200958695802561a460095868e8025619d6009581b68025606e2009581ba8025606f2009581be80256015e009581c2802560b0e009582108025606fe009581bd8025606ee009581b98025606de0095857b80256070a009582c3802560842009581bf8025606f6009581bb8025606e6009581b68025606e2009581ba8025606f2009581be802560b1a009583d98025606d6009580598025607de00958116802561a120095864f8025618d2009583ea8025607160095828f802560df6009580ee802560e3a0095819480256181e009581c68025609e2009580888025601b20095804a8029e00fa00a7803a8029e00e200a781c48029e057e00a784928029e086a00a781628029e026e00a780b68029e041e00a7866e8029e014e00bb831b802ee102e00bb83ec802ee017600e381dd8038e0f0e00e384d88038e0e460702805dc10d40177071d005dc0e2c017701dd005dc0ca401770137005dc05b40177020f005dc0e24017702bf005dc232c01770587005dc10840177037d005dc0a3c01770aa9005dc226401770241005dc327c017703ef005dc08b401770d09005dc169401770923005dc0e3401770331005dc02ec01c707890071c160401c707f10071c12ec01c705e10071c08dc01c7020d0071c0ecc01c7082b0071c336c01c7093f0493402ee071a00bb80a8802ee066200bb82c3802ee084200bb8059802ee193e00bb81be802ee07de00bb8116802ee1a1200bb8212802ee0a3e00bb81c5802ee181e00bb811a802ee125600bb8673802ee0e0600bb81d0802ee017600e383908038e001600e38075812c2014f05870053c1084014f037f0053c0dec014f03770053c0dcc014f036d0053c0dc4014f03750053c0de4014f037d0053c163c014f00b30053c327c014f0c0f0053c0e34014f03ef0053c08b4014f0d090053c13c4014f01110053c01e4014f00770053c01c4014f04250053c029c01c7060f0071c0eec01c703f30071c207c01c707490071c199c13d100af8691802be016600af8018802be1a5600af8120802be193e00af8607802be071a00af8675802be06da00af81b8802be06ea00af81bc802be06fa00af81f7802be045a00af8684802be09e200af8094802be01b200af8039802be00e200af8212802be071200af8162802be18f200af832e802be017e00af82b6802be155e00af8224802be099e00af8002802be000e00af8685802be004600af8223802be19c203d28053c0e34014f03310053c0e2c014f051f0053c1bec014f01dd0053c1c74014f00b30053c0ca4014f02410053c327c014f01110053c0364014f00790053c01d4014f036d0053c0dc4014f03750053c0de4014f037d0053c0fbc014f022d0053c3424014f05a50053c248c014f03890053c0afc014f04350053c303c014f05870053c349c014f03810053c2e5c014f0c690053c191c014f03150053c1f54014f03970053c336c014f01370053c2e14014f06570053c05b4014f03b50053c083c19b900318695800c61a460031864f800c6181e003181c6800c619d6003181b6800c606e2003181ba800c606f2003181be800c607de00318116800c61a1200318278800c602220031803b800c600ea0031868e800c6071200318104800c6199e003182f4800c61a5e00318522800c61a52003181c3800c61a62003183d1800c61542003181b9800c606ee003181bd800c606fe00318210800c60bb2003182ee800c6136a00318444800c6006200a78053802be1a1a00af82a5802be0b7600af82a7802be055e00af82fd802be0bc600af8200802be01da00af807180d32014f037b0053c0dfc014f05dd0053c176c014f04210053c0d14014f038d0053c0ccc014f038b0053c0ca4014f0c9f0053c303c014f04f10053c04b4014f00d90053c01d4014f00710053c0e24014f02bf0053c1094014f04350053c3454014f05510053c17bc014f01510053c344c014f0d170053c0894014f04110053c34640de900318697800c61a3a00318667800c619d600318691800c61a5600318694800c61542003181b9800c606ee003181bd800c606fe003184da800c60bba003182ed800c60bb200318210800c606da003181b8800c606ea003181bc800c606fa003181f7800c6045a00318684800c60412003182f4800c6148a003181c3800c61a62003183d1800c6068a0031864f800c6181e003181c6800c609e20031803b800c600ea00318038800c607120031815f800c6071600318053800c6015e003185c3800c60a92003182a5800c6035a003182dd800c60be2003182a7800c61a66003182a8800c60a3600318333800c6055e003182fd800c60bc600318200800c6105a003182b0800c600620b988550c08b4154302090550c17a415430ccf0550c2914154303870550c327c15430c0f0550c0e341543036d0550c0dc4154303750550c0de41543037d0550c0fbc15430d090550c13c4154301110550c01f41543007b0550c0e24154302bf0550c1094154309250550c0b141543036f0550c34d415430d2d0550c1bdc154308890550c0a74154302a10550c0b5c1543058d0550c2a841a6d) (ReplayFast.packedGroup 3 0x66f0059c3324016702390059c08cc09d100af81c4802be022e00af8607802be058a00af85da802be0eea00af8038802be17a600af81f7802be057e00af81c5802be076e00af84c1802be0de600af8422802be0b8a00af8152802be09a20506804ac0eec012b0217004ac0dbc012b0c0f004ac2f4c012b0bb5004ac0db4012b0371004ac0dd4012b0379004ac0df4012b03ef004ac0e24012b02bf004ac1094012b051f004ac333c012b0587004ac163c012b08bd004ac1634012b03b7004ac07d4012b09e3004ac1fcc012b07b3004ac260c012b002f004ac0dac012b06f3004ac21cc012b08b3004ac08e4012b04e9004ac08cc012b0515004ac19bc012b0c8705dd400c61a3a00318675800c606da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3930059c0eec016702170059c0dbc01670c0f0059c0b1401670bb50059c1dd4016701290059c01e4016700750059c2f4c0167036d0059c0dc4016703750059c0de40167037d0059c10940167051f0059c0e2c016703890059c333c016703870059c045c016700af0059c1134016707530059c278c016707f30059c00bc01670c0b0059c2f640167) (ReplayFast.packedGroup 0 0x167))))
def a0 : List (Nat × Nat) := [(24,0x38806102080ec03a018), (74,0xed45fa2e8955438812e09404781fa0d004c82000e006002080bc058011), (83,0xd5e1c40b004d80c205c02d0150082023), (87,0x3811abcba45a70e2026410007f03c818008203b017808803a011), (89,0x3b598d8bf45d12d387101fc0f80680264100070030010407602f016008803a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe380598038e072600e38071803a6070e00e98455803a6135200e981bf803a6101a00e981bd803a6193600e981bb81f2a01c70d1d0071c2a9c01c707b30071c0dac01c70bb50071c303c01c702c50071c1dd401c700770071c01c401c706670071c146c01c709110071c002401c70b450071c0dbc01c7012d0071c01cc01c70bd30071c00c401c70ceb0071c0db401c703710071c0dd401c703790071c0df401c703890071c0afc01c704250071c045c01c709df0071c134401c700bb0071c1d4c01c700e30074c260c01d306f30074c008c01d304470074c2e6c01d3052d0074c0f2401d302bd03154038e181e00e385da8038e168a00e385e98038e071200e3815f8038e09a200e381628038e0eea00e3803b8038e00e200e383338038e122200e385538038e042a00e3803d8038e00ea00e381b68038e06e200e381ba8038e06f200e381be8038e084a00e384928038e071600e384038038e0f9200e382ca8038e120200e383838038e0f0e00e3830d8038e0fea00e386698038e139203d6805dc04b401770073005dc0fbc017703b7005dc14ac01770983005dc14b40de500b385da802ce181e00b38162802ce0eea00b3803b802ce00e200b38333802ce0a3600b38488802ce154e00b38004802ce06de00b3803a802ce00e600b385e9802ce06da00b381b8802ce06ea00b381bc802ce06fa00b381f7802ce071200b3815f802ce084a00b381c5802ce041200b38147802ce0b0e00b3845e802ce155200b38210802ce076e00b381bf802ce130600b381bd802ce0de600b381bb802ce004600b38223802ce173600b381de802ce10e200b3815c802ce057a00b38480802ce006e00b381dc802ce175600b381f483332015f036f0057c01f4015f00750057c0db4015f03710057c0dd4015f03790057c0df4015f03ef0057c0e2c015f03890057c0eec015f0cf50057c02ec015f00910057c0e4c015f03870057c186c015f07f50057c045c015f00af0059c0aac016702ed0059c0bbc016705a70059c24540167077f0059c25140167039f0059c3364016709830059c263404b100af81b6802be06e200af81ba802be06f200af81be802be015e00b381b5802ce0f6600b38149802ce052a00b38148802ce054200b3816b802ce163a095e8057c02bc016707530059c241c0167098d0059c0ddc016707c90059c0dec016709830059c0dfc016706f30059c179401670023058e402be06da00af81b8802be06ea00af81bc802be06fa00af81f7802be084200af82c5802be076e00af81bf802be128a00af84c1802be06f600af8379802be06ee00af8011802be120e00af858e802be073e04228048c0db4012303710048c0dd4012303790048c0df4012305870048c22f4012304210048c241c0123037f0048c0dec06ed001f81b78007e0716001f81938007e181e001f81628007e176a001f83ba8007e00ee001f80378007e00e2001f81c68007e0666001f81b68007e06e2001f81ba8007e06f2001f821a8007e003e00918048802be001200af8553802be122200af840e802be006600af8524802be107e00af8335802be0f6600af8106802be040200af800d802be040e00af81b5802be081200af8379802be130600af82d8802be0b9600af849980eca01230c0f0048c0b1401230bb50048c1dd40123012d0048c01f40123007b0048c01e4012300750048c01cc0123006f0048c2f4c012302450048c0db4012303710048c0dd4012303790048c0df4012303ef0048c0e24012302bf0048c1094012309250048c0e2c012303bb0048c02ec012300910057c0e4c015f03870057c19c4015f08550057c02bc016702a70059c0b9c016702a90059c0aac016702ef0059c18c4016705a70059c0fdc0167077f0059c2f5c016709150059c2514016705290059c2e0c0167039f0059c24e4016704d90059c33240167023d0218402be176a00af8607802be058a00af83ba802be00f200af8096802be070e00af842a802be071600af81c4802be0ce200af81c9802be06de00af803a802be17a600af81b6802be06e200af81ba802be06f200af81be802be016600af805f802be0ea600af82c6802be015e00e381b581eca017f0389005fc045c017f036d005fc0dc4017f0375005fc0de4017f037d005fc0e2c017f09e3005fc00bc017f061b005fc19bc017f0835005fc1dfc017f00e902e84024606de009185da8024606da009181b88024606ea009181bc8024606fa009181f78024607120091815f80246199e00918607802460b0e009182c780246117a0091804a802460842009182c680246076e0091837b8024613c6009180d080246034a009181bf80246005e009182fe802460766009181cb80246138a0662800fc0dbc003f0c0f000fc0b14003f0bb5000fc1dd4003f0079000fc01dc003f0071000fc0914003f036d000fc0dc4003f0375000fc0de4003f037d000fc007c01230b450048c002401230aa70048c24440123081d0048c1d2401230a490048c146c012306670048c2a3c012307b30048c0f34012302b10048c0244017f036b005fc130c017f06f3005fc0ba4017f098305f54007e0446001f86078007e058a001f85da8007e0eea001f803c8007e00ea001f80398007e048a001f81b68007e06e2001f81ba8007e06f2001f81be8007e07de001f81c48007e057e001f82128007e0a3e001f81dd8007e012a001f805d8007e0166001f81778007e0b4e001f838a8007e128a001f81cf8007e003e00bf82d58278a01670bb50059c303c016702c50059c1dd4016700790059c04b4016703870059c21540167038b0059c0e24016706710059c0e4c0167036d0059c0dc4016703750059c0de40167037d0059c02cc017f036b005fc1ecc017f029d005fc0a4c017f0295005fc0a44017f02d7005fc20e412bd00b381c3802ce072600b381b7802ce06da00b381b8802ce06ea00b381bc802ce06fa00b3828f802ce016600bf8057802fe06ee00bf83a9802fe06f600bf84f1802fe06fe00bf85e78172a017709a9005dc2f441019) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7e50057c2904015f0bb90057c0dfc015f09830057c0eec015f037b0057c2d14015f00090057c2a9c015f09110057c146c015f06670057c0ddc015f02290057c1ecc015f036b0057c1bcc015f00230057c111c015f081d0057c2e6c015f08710057c0f3c015f03bd0057c0ae4015f00370057c1254015f0c9b0057c1964015f0bed0057c2404015f02370057c2264015f03b90057c2d24015f04550057c2a8c015f072f0057c06f4015f01e701d74007e181e001f81628007e176a001f83ba8007e17a6001f81228007e0062001f868e8007e19d6001f81b68007e06e2001f81ba8007e06f2001f81be8007e07de001f82d28007e0712001f815f8007e003e00af80578038e154e00e383d98038e06d6) (ReplayFast.packedGroup 2 0xfc303c003f02c5000fc2ed4003f0775000fc01dc003f0075000fc01cc003f0071000fc0914003f0031000fc3474003f0ceb000fc0db4003f0371000fc0dd4003f0379000fc0df4003f03ef000fc1694003f0383000fc1094003f038d000fc0e24003f036f000fc007c015f02490057c2d94015f))))
def a1 : List (Nat × Nat) := [(15,0x17e83880fd07c02640e004101d8074030011), (72,0xed45d10e201c005c02c), (89,0x3b517e8ba25a70e203e0132080038018008203b01700b403a011), (93,0xe046af2e9169c38814104c82000fe06002d0150044020), (95,0xbf45d10e205e025c128078834410007f03c81a80cc06001800bc058011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f0146c1ecc051b09830146c2f44051b037b0146c0dac051b081b0146c0ddc051b06f30146c215c051b0cf10146c0ef4051b00bb0146c19d4051b01510146c0a94051b065b0146c0e84051b0b9b0146c0834051b01ff0413409660776025981b780966181e0259816280966176a025983ba80966025a025980888096600fa0259803a8096607120259815f8096603ce025984c18096617a2025981188096619ee025981128096606fe025984878096606f6025981bb833c20463012d0118c0db4046303710118c0dd4046303790118c0df4046304250118c0e2404630c0f0118c0a74046305d90118c16340463037f0118c161c0463037b0118c0e1c046303770118c274c046308390118c323419e10225860780896058a022585da808960eea022580888089600fa0225803a8089600e6022580388089617a6022581b68089606e2022581ba8089606f2022581be80896084a022581c5808960712022583d98089619ee022581b58089606fe022583798089606f60225801180896088e0225845d8089606ee022586788089601ce0225830d808960fea02258536808960eee022586498089612be02258006823e203cf03bb00f3c0db403cf037100f3c0dd403cf037900f3c0df403cf03ef00f3c109403cf038d00f3c0edc03cf07c900f3c161c03cf092d00f3c23fc03cf00e700f3c325c03cf09d300f3c324c03cf038700f3c081c03cf01e503b54038e003e00e3811d8038e181e00e381628038e176a00e383ba8038e19d600e381b68038e06e200e381ba8038e06f200e381be8038e07de00e381c58038e01c601e785208079e175a0c708071c007c01c700310071c347401c70ceb0071c06f401c700e300f3c0dcc03cf037700f3c0dec03cf037f00f3c108403cf05d900f3c33dc03cf039302c34038e06de00e3807180eea037b0c0f00dec0b14037b0bb500dec1dd4037b007900dec01dc037b007100dec2f4c037b003100dec33ac037b036d00dec0dc4037b037500dec0de4037b037d00dec0e24037b02bf00dec0024037b0aa700dec2444037b03f300dec207c037b051b00dec199c037b074900dec2924037b0ced00dec1674037b0c9100dec0f24037b02bb00dec0e4c037b02c900dec0b3c037b030303154038e181e00e381628038e176a00e383ba8038e025a00e3803c8038e06da00e381b88038e06ea00e381bc8038e06fa00e382128038e071a00e381c58038e071200e38071806f6130601bd85e8806f603ce01bd80de8089605ce0225833e80fe203cf03ef00f3c169403cf039300f3c206c03cf058700f3c03fc03cf058d00f3c22a403cf07b300f3c005c03cf0b4b01b5406f6181e01bd8162806f6176a01bd83ba806f6025a01bd803c806f600e601bd85e9806f6071201bd815f806f6084a01bd81c5806f61a4a01bd82c6806f60f6601bd81b5806f60de601bd8011806f6002e01bd8439806f60c5201bd8417819f201c702170071c0e2c01c703270071c08ec01c70c0f0071c0b1401c70bb50071c1dd401c7012d0071c044401c700790071c01d401c700710071c2f4c01c7038d0071c0ccc01c7036d0071c0dc401c703750071c0de401c7037d0071c0fbc01c703890071c0afc01c704250071c10d401c705cb0071c0edc01c7053d0071c201c01c709130071c0dfc01c7028d0071c113401c709450071c1c2401c70bb70071c1c7c01c70d250071c302401c701e50071c340c01c703150071c0e5c01c704090071c185c01c70c850071c02c401c700e50071c322c01c703b30071c12a401c702cd0071c0ff418f9001f86078007e058a001f85da8007e0eea001f803b8007e048a001f868e8007e19d6001f82128007e003e00e380748038e01c601bd8382806f601d601bd81b9806f606ee01bd81bd806f606fe01bd82ec806f60bb601bd82f6806f60fb601bd83d9806f6131a01bd8480806f6076201bd83e6806f60dee01bd85ff8154201d7036f0075c1f3c01d7098d0075c0eec01d70aa70075c244401d707b30075c1bdc076100e98607803a616ca00e983f2803a60e0200e981bf803a6135200e981bd803a60f9e00e981bb803a606e6036e8071c00c401c70d1d0071c007c01c7063d0071c303c01c702c50071c2ed401c707750071c091401c7051f0071c038c01d303730074c0ddc01d3037b0074c0dfc01d304210074c176401d305db0074c17b401d307db0074c2f3c01d30c010074c1ecc01d307cd0074c0ec401d307f30074c15440ded00e380188038e1a3a00e3800f8038e0c7a00e386078038e058a00e385da8038e0eea00e3803b8038e17a600e386758038e06da00e381b88038e06ea00e381bc8038e06fa00e382128038e0a3e00e381c58038e071200e386678038e06de00e383e78038e15ee00e384d48038e199200e381c38038e0ce200e3805f8038e154e00e384888038e0f6600e3837b80ec2017f0079005fc04b4017f0387005fc2154017f0393005fc0e24017f0117005fc085c017f0075005fc0eec017f09e3005fc02fc01c707f30071c00bc01c70bd90071c19bc01c702390071c08cc09d1001f86078007e058a001f85da8007e0eea001f80968007e00e6001f85e98007e048a001f80188007e1a3a001f86758007e0712001f815f8007e084a001f800f8038e06e600e381bb8038e06f600e381bf8038e084200e382ec8038e0bba00e383f28038e0bda00e382e58038e115600e383ed8038e0f6600e384c18038e022e00e381b58038e01c600e982a6803a6131a00e98480803a601d200eb85a2803ae17fe00eb84ef803ae09a200eb831d803ae0a5a057c8074c0e2401d301170074c01d401d3038b0074c1c3401d305330074c008c01d3061b0074c1fd401d30b1d02004038e0b9600e386078038e0fca00e383748038e084200e381628038e176a00e383ba8038e025a00e3803c8038e0a3e00e381c58038e071200e385e78038e180200e383388038e10aa00e383a38038e107200e381528038e015e00e383868038e0fe6080a8057c0e2c015f03890057c177c1089) (ReplayFast.packedGroup 4 0x25981c48096606de0259812c80a9e168a02a7800480a9e154e02a7848880a9e0a3602a7833380a9e19da02a783d980a9e06d602a7814680a9e072602a7814780a9e0b0e02a7855480a9e084202a781db80a9e19de02a781bf80a9e130602a781bd80a9e0de602a781bb80a9e004602a7822380a9e173602a781de80a9e10e202a781e580a9e057202a7815280a9e00a602a784d980a9e07f602a7820180a9e121602a7840d80a9e076602a780f280a9e03de069a8146c0144051b0d1d0146c2a9c051b07b30146c0dac051b0bb50146c303c051b02c50146c1dd4051b00770146c0024051b0ced0146c01c4051b06670146c146c051b09110146c2d14051b02150146c0dbc051b0bd30146c00c4051b0ceb0146c0db4051b03710146c0dd4051b03790146c0df4051b03890146c33dc051b037f0146c0dec051b03770146c0ef4051b044b0146c3254051b0cff0146c260c051b03cb0146c1bcc051b0b9b0146c0ae4051b02a50146c26cc051b06590146c0fec051b02d301f140146181e0051816280146176a005183ba8014600ee005181c480146057e0051821280146071a0051815e8014605760051830a8014600a204dc812cc0dbc04b30c0f012cc0b1404b30bb5012cc1dd404b3012d012cc044404b30073012cc01c404b3036d012cc0dc404b30375012cc0de404b3037d012cc0fbc04b305a5012cc0e3404b303bb012cc0964051b03930146c161c051b058f0146c1084051b058d0146c0edc051b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x259803b8096600e60259803880966048a02598018809661a3a025986758096606da025981b88096606ea025981bc8096606fa025981f7809660b4a0259821280966071a) (ReplayFast.packedGroup 0 0x96601c60259800f80966181e0259816280966176a025983ba80966025a))))
def a2 : List (Nat × Nat) := [(15,0x1c407e83e00e004101d8074030011), (40,0xe202000ea04101d80b403a011), (87,0x35887100fe05402080bc03e011), (95,0x3b597e8ba21c40bc05042000fe07c03c418009004001a80c003e01800bc058011), (113,0x3880fd07c026408203b0178074030011), (116,0x2aa87101fa09804081c0082018), (117,0x5fa2e8955438812c05782600e003c0180074030011), (222,0x7101f0080038810407602f0168074030011), (243,0x5fa2e8955438817e0b804e81fa0e004001e40e206002080c005c02c), (274,0x5d22e8955438809e04001e40e206002080ec05c02c0110074024011), (280,0x2e887102820fe04001e40e204101800b8058013), (300,0x17e83880fd07c026410004101d8074030011), (326,0xbf41c404c82000f8079038810407602e0168074030011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1d000fc333c003f000f000fc2914003f0c0f000fc007c016307e50058c2fc40163037f0058c347c0163037b0058c0dbc0163037701b94007e1a3a001f86678007e001e001f85228007e0062001f86828007e0726001f86948007e19d6001f82128007e071a001f86078007e09e2001f800f802c60f4600b18058803b606e600ed81bb803b606f600ed81bf803b6136a00ed82f6803b6131a00ed8480803b617de00ed82a8803b617fe054e8058c333c01630d1d0058c003c01630ceb0058c00c401630d290058c007c016307a30058c303c0163038d0058c13c40163012d0058c04840163007d0058c01dc016300750058c01cc016300710058c291401630d050058c0e4c0163036d0058c0dc4016303750058c0de40163037d0058c0e24016302bf0058c10940163038b0058c0b140163036f0058c2cf401630d1f0058c260c016309a90058c2634016309010058c18fc016303870058c0eec01630cfd0058c0ee4016307870058c008c016308570058c146c016306670058c33ec0163061b0058c1fd401630c990058c336413a9001f86078007e071a001f82788007e199e001f85228007e1a0a001f81c98007e048a001f828f8007e003e00b181b7802c606e600b181bb802c606f600b181bf802c6084200b182f6802c60b9600b185e7802c617de00b182a7802c6180200b183f981542003f0c0f000fc0e34003f04f1000fc04b4003f007d000fc01e4003f0073000fc01c4003f0ccf000fc2914003f0d05000fc0e4c003f0245000fc0db4003f0371000fc0dd4003f0379000fc0df4003f0389000fc0afc003f0425000fc0b14003f09b5000fc2cf4003f0d1f000fc0dfc003f0983000fc26a4003f037b000fc18fc003f0387000fc0ddc003f0023000fc14b4003f0857000fc045c003f0843000fc2d3c003f0cd9000fc2154003f06f7000fc2224003f029d000fc0b2c003f02d7000fc2abc003f0511000fc2ec407f5000f81228003e0062000f868e8003e19d6000f81b68003e06e2000f81ba8003e06f2000f81be8003e07de000f82128003e071a000f81c58003e0712000f81628003e0412000f86078003e176a000f83ba8003e00de000f803a8003e00ee000f80888003e025a000f80078007e1a36001f84b48007e0bd2001f84b88007e1a0e001f81bf8007e076e001f84038007e0c7a001f84b78007e101a001f81bd8007e128a001f81bb8007e06e6001f800f802c6077a00b1807f802c6001200b18676802c601da00b182dd802c6029200b181cb802c60162015384728054e03fa015383208054e154a015381f88054e056205c08076c085401db036d0076c0dc401db03750076c0de401db037d0076c201c01db09450076c0fbc01db03b70076c1c1c01db07870076c1a2401db05e30076c03b4080100ff8607803fe1a3600ff81bf803fe06f600ff81bb803fe06da00ff8162803fe048a00ff81b8803fe06ea00ff81bc803fe06fa00ff81f7803fe12d200ff8104803fe0bd200ff84b7803fe003e00ff81de803fe06e600ff8403803fe128a00ff84b8803fe101a00ff81db803fe068a00ff81c5803fe065200ff83ba803fe025a00ff803a803fe00e600ff8038803fe071a00ff8199803fe086a00ff8496803fe077600ff80a8803fe0bde00ff8071803fe0e1200ff8011803fe0a5a00ff842b803fe0b2a00ff8152803fe0cb600ff85cd803fe0a2200ff8106803fe03fe00ff841380e8201c7038b0071c0ca401c7038d0071c0ccc01c703890071c0afc01c704250071c10d401c701370071c204401c70d190071c258401c703130071c102401c704710071c083401c701fd0071c178c01c705610071c12d401c704010071c012c1185001f86078007e1a36001f81bf8007e06f6001f81bb8007e06e6001f84b48007e12e2001f84068007e06da001f81b88007e06ea001f81bc8007e06fa001f84038007e07de001f81db8007e0eea001f80968007e00f2001f803b8007e0712001f815f8007e0a3e001f81c58007e0c0e001f83388007e10aa001f83848007e0e8e001f81f98007e1a4203ba8007c3474001f0ceb0007c0db4001f03710007c0dd4001f03790007c0df4001f0c0f0007c007c001f00e30007c003c01ff07e5007fc04c401ff037f007fc0e4c01ff037b007fc2bdc01ff0377007fc0dcc06dd000f80188003e1a3a000f80718003e0c7a000f800f8003e181e000f81628003e176a000f83ba8003e00ee000f86758003e06da000f81b88003e06ea000f81bc8003e06fa000f802a8003e06fe000f81bd8003e06ee000f81b98003e06de000f8007803fe15ee00ff81c9803fe01fe015385538054e1222015383d98054e0dee03b0807fc1c1401ff036f007fc01d401ff0389007fc0afc01ff092d007fc0eec01ff090f007fc2f4401ff06f7007fc08c401ff03b103d9401560842005582ec8015619ee005581c98161a001f001f0007c06f4001f00310007c3474001f00e30007c18f4001f0c0f0007c0b14001f0bb50007c1dd4001f012d0007c01ec001f00790007c01c4001f0bd30007c33ac001f036d0007c0dc4001f03750007c0de4001f037d0007c0e24001f02bf0007c1094001f038d0007c0e2c001f036f0007c0eec001f0af70007c2f44001f03930007c1c04001f0d250007c23f4001f09d30007c045c001f05eb0007c03fc001f058d0007c162c001f00550007c20bc001f0bd70007c22a4001f050d0007c003c0c3100e3800f8038e047600e381c68038e066600e381228038e19d600e381b68038e06e200e381ba8038e06f200e381be8038e07de00e382d28038e071600e381c48038e041200e386678038e01c60153812c8054e0492015385b28054e0262015385208054e1422015385d68054e191e015384c18054e0e3a015380f28054e1242015384a88054e0d36015380b48054e03be0153855f8054e0d32015384978054e14c6015380da8054e02a609ac812cc007c04b30031012cc0964054f03730153c0ddc054f037b0153c0dfc054f04210153c1764054f0cf70153c0e4c0b0d) (ReplayFast.packedGroup 3 0x3930058c18fc016300230058c02c401db07a30076c03b401ff0387007fc320c01ff0b1b007fc079401ff01ef007fc254401ff0347007fc255c0d3100ed8212803b6181e00ed8162803b6071200ed815f803b60a3e00ed8207803b6025a00ed8039803b600e200ed864f803b6199e00ed84e9803b610ae00ed866c803b60dee00ed8444803b6053a00ed8165803b6155e00ed8288803b6175e03fa8058c25a4016303930058c327c016302450058c0df40163038b0058c31b4016303b30058c02c401db02470076c1c7401db01ef0076c1ef4163500b18212802c6181e00b18162802c6071200b1815f802c60a3e00b18207802c6025a00b18090802c600f200b1864f802c6070e00b18692831fa003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb181c4802c6057e00b1828f802c6081e00b1811d802c6199e00b18522802c6048a00b18058803b606de00ed81b9803b606ee00ed81bd803b606fe00ed82ec803b60bb600ed847d803b60b9600ed8444803b6072600ed84c1803b618ea06f48058c333c01630a450058c09140163037d0058c0e34016309b50058c2cf4016309690058c260c0163) (ReplayFast.packedGroup 0 0x2c6084a00b18607802c6058a))))
def a3 : List (Nat × Nat) := [(7,0x7101fa04101d8074030011), (15,0x7101fa07002080ec03a018), (42,0x6b10e203e0100071030010403a011), (88,0x34395543880fd04c82000e206002080ec03a010), (113,0x1d58e061c40bf04a01fa0f905782a813e09904202000fe07102080ec060029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981c48012600460049800b8012610e600498314801260c160049847a80126021204c4801bc303c006f02c5001bc2ed4006f0775001bc01e4006f0073001bc2f4c006f0425001bc0e24006f0587001bc2264006f058f001bc1634006f07b3001bc0dac006f06f3001bc008c006f0017001bc21cc006f0c6d001bc3284006f0605001bc23e4006f082f001bc00841901002f8094800be00e2002f81c4800be100e002f83eb800be128a002f863c800be0cba0c7a800fc303c003f02c5000fc2ed4003f0775000fc01dc003f0075000fc01cc003f0071000fc003c003f0031000fc3474003f0ceb000fc0db4003f0371000fc0dd4003f0379000fc0df4003f03ef000fc1694003f0389000fc0afc003f0425000fc147c003f038b000fc0824003f00b3000fc007c005f0a410017c0924005f07e50017c238c005f0bb90017c2874005f037f0017c0a3c005f05870017c163c005f037b0017c2aa4005f058d0017c0ddc005f07b30017c0dcc005f036b0017c0dbc005f03bb0017c2bdc005f0b450017c0024005f051b0017c199c005f09830017c08a4005f06f30017c008c005f04470017c2074005f0b9b0017c21c4005f03bd0017c0ae4005f00370017c2404005f03b90017c2d24005f0bab0017c2a8c005f03e90017c06a4005f01a50017c1674005f05150017c123c005f00490017c08ac0ad1001f828f8007e1a3a001f80188007e0166001f86078007e058a001f85da8007e0eea001f80948007e00ee001f80388007e001e001f86758007e06da001f81b88007e06ea001f81bc8007e06fa001f807f8007e06ee001f81b98007e06de001f800f800be15ee002f83e7800be01d6002f81c2800be173a002f8382800be18f2002f832e800be005e015384f18054e154e015384888054e0f660153837b80ec2005f007b0017c01e4005f00750017c303c005f0bd30017c2ed4005f03890017c0afc005f04250017c0e2c005f002f00a9c186c02a707f500a9c183c02a705fd00a9c04c402a7052b00a9c18c402a706f700a9c03b402a703b103d9404c60712013182228193a01ff0c0f007fc0b1401ff0bb5007fc1dd401ff0129007fc01f401ff0071007fc2f4c01ff0389007fc0afc01ff037b007fc0dfc01ff0421007fc177401ff05ed007fc172c01ff0587007fc332401ff0385007fc1ff401ff0b9d007fc31e401ff065d007fc199401ff0305007fc15f401ff0557007fc151c01ff04d7007fc242401ff0967007fc068c01ff0be9007fc089c01ff01b70247402ce130a00b384be82032003f036f000fc0e2c003f0327000fc003c003f0031000fc3474003f0ceb000fc0db4003f0371000fc0dd4003f0379000fc0df4003f03ef000fc1694003f0923000fc303c003f001f0059c260c016700ff0059c0e4c016708150059c0e54016705870059c163c016705d50059c163401670bbb0059c1ecc016703bb0059c0dac016706f30059c2074016500ff8675803fe1a3a00ff8018803fe001e00ff81c5803fe064e00ff800f803fe130600ff81b7803fe181e00ff8162803fe176a00ff83ba803fe00f600ff803b803fe00ea00ff8038803fe17a600ff81b6803fe06e200ff81ba803fe06f200ff81be803fe071200ff815f803fe084a00ff807f804c602a601318004804c6154e01318488804c60a3601318028804c60f66013181b5804c60de601318059804c60046013185cd804c6070a01318644804c6057201318152804c60cca01318326804c6026201b5832c806d6199201b5811b806d602d201b58374806d6151601b582f2806d61002078480b4c0db402d3037100b4c0dd402d3037900b4c0e2c02d3038900b4c0dfc02d303a100b4c0dec02d301a300b4c0ddc02d303bd00b4c240402d3035700b4c0ee402d3023306664054e181e015381628054e176a015383ba8054e0252015380388054e17a6015381b68054e06e2015381ba8054e06f2015381be8054e07120153815f8054e084a015380488054e0776015381c28054e0ffa0153863c8054e0cba015383328054e0262015384838054e131a015381bb8054e0c6a015381bd8054e039a015381bf8054e1516015382be8054e0466015381f28054e0c8a0be88098c1d4c02630ca10407403fe06de00ff8607803fe058a00ff85da803fe0eea00ff803b803fe1a3a00ff807f804c6154e01318488804c6103a013183d9804c60de6036a807fc085c01ff036f007fc303c01ff02c5007fc2ed401ff0775007fc04a401ff007b007fc01e401ff0075007fc01cc01ff0071007fc2f4c01ff000f007fc00c401ff0d1d007fc33ac01ff036d007fc0dc401ff0375007fc0de401ff037d007fc0e2401ff02bf007fc109401ff038b007fc0eec01ff00b1007fc0e1401ff0c79007fc197401ff0305007fc33cc01ff0631007fc1d4c01ff09e3007fc00bc01ff061b007fc1fd401ff060f007fc17f401ff00ed007fc1ecc01ff036b007fc1bcc01ff0023007fc111c01ff0873007fc213c01ff03c90315403b6052600ed8150803b605ae00ed86448257a0163036f0058c0db4016303710058c0dd4016303790058c0df40163038b0058c0e24016305870058c163c016308bd0058c1634016309e30058c1ecc0163061b0058c1fd40163036b0058c16740163083103794007e181e001f81628007e176a001f83ba8007e0252001f803d8007e00e2001f85e98007e06da001f81b88007e06ea001f81bc8007e06fa001f81f78007e0712001f815f8007e084a001f81c68007e0b96001f81db8007e100e001f84068007e0fae001f81bf8007e089a001f84a28007e18f2001f832e8007e0cca001f81bd8007e176e001f82ca8007e0742001f81bb8007e060a001f808c8007e0c9e001f83658007e09b2001f82228007e0a16001f83c28007e072e001f83398007e0f86001f80178241a001f00310007c3474001f0ceb0007c0db4001f03710007c0dd4001f03790007c0df4001f03ef0007c333c001f000f000fc2914003f0d29000fc007c016300b10076c04c401db0d090076c25a40725) (ReplayFast.packedGroup 3 0x389001bc0afc006f0ceb001bc0db4006f0371001bc0dd4006f0379001bc0df4006f0d1d001bc00c4006f000f001bc0b14006f0bb5001bc1dd4006f001f001bc00bc006f0983001bc0904006f0055001bc0dbc006f0129001bc0444006f007b001bc01c4006f0bd3001bc2494006f0217001bc06f4006f03bb001bc00dc009303850024c31e40093065d0024c0c1400930cf30024c143c0093044b0024c18c4009300490059c1bcc0167036b0059c1ecc0167029d0059c0a4c016702950059c0a44016702d70059c0f040167095f0059c2514016702f50059c08bc016700e10059c135401670c7701d940126060a0049860780126058a004985da801260eea004980948012600f200498039801260716))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49815f8012619d6004981b68012606e2004981ba8012606f2004981be801261a3a0049801880126001e0049816280126176a004983ba80126003e00498017801261306004981b78012600ee004985e980126051e004982c3801260b1e00498554801260b1a004981128012600120049802880126051a004983af8012608960cee801bc303c006f) (ReplayFast.packedGroup 0 0x126006e00498607801260712))))
def a4 : List (Nat × Nat) := [(7,0x3880fd02080ec03a018), (15,0x7100e004101d8074030011), (23,0xd5e5550e205041f80e004001e40e206001d80e004001d), (27,0x17e838809904001e408203b0178074030011), (36,0x1da8bf41c404c82000f204101d8074030011), (88,0x3b517e8ba25550e205e025c12804f02000f207001800bc058011), (118,0x6af0e2050410007d03c81980c803e011004c014004), (152,0x1c40bc04d810007d03c815c082026), (180,0xd605fa2e887102f012808003c41d80e104001e40e804c01c00c005c024)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0f001bc02a4006f0681000f400c615ea00318588800c615da0031837e800c60b72003181b6800c606ea0370800fc303c003f00a9000fc15dc1629000f86678003e181e000f86758003e06da000f81b88003e06ea000f81bc8003e06fa000f81f78003e1a3a000f80188003e001e001f800f800de148a00378694800de070a0037801b801261a12004984b282872006f0c0f001bc333c006f0a45001bc1ff4006f071d001bc0e14006f037d001bc0e24006f02bf001bc1094006f051f001bc0e34006f038b001bc0b14006f04f1001bc31e4006f0071001bc01cc006f007b001bc0484006f0129001bc1974006f0049001bc0dfc006f037b001bc0ddc006f0373001bc0dbc006f0b3d001bc00dc00a709650029c260c00a703930029c18fc00a703050029c012c00a70bb30029c328400a7044b0029c1bdc00a708890029c0a5400a702d70029c1c5c00a706db0029c03b400a709450029c0ecc00a7022b0029c08bc00a7093b063940126181e004981c68012609e2004980948012600e20049832e801260242004980398012618f20049821280126071200498667801260bb2004982ed801260b96004982be801260ec200498444801261306004981f2801260c9e0049837a8012605b60568801bc303c006f0ccf001bc2914006f0385001bc0e34006f04f1001bc04a4006f0071001bc1974006f0121001bc01ec006f0073001bc31e4006f037d001bc0e24006f02bf001bc1094006f051f001bc0b14006f09b5001bc2cf4006f0d1f001bc260c006f0cc9001bc2e74006f063f001bc012c006f0023001bc1bdc006f0889001bc0a74006f02d1001bc2abc006f0717001bc1b6c006f0511001bc2084006f0229001bc0ecc006f05cf001bc08ac006f0bf3001bc04f4091d001f80078007e19d6001f81b68007e06e2001f81ba8007e06f2001f81be8007e07de001f82d28007e003e0037811d800de006e004986838238a006f001f001bc00c4006f0c0f001bc00dc009303730024c0ddc0093037b0024c0dfc00930d1b002a400de003e00378607800de058a003785da800de0eea00378094800de00f60037803a800de00e2003785e9800de001e00378018800de1a3a00378675800de06da003781b8800de06ea003781bc800de06fa003781c4800de057e00378212800de0a3e00378492800de071a003781c5800de06de0037801b801260c7a0049857b8012612fa004981c28012600aa004981c98012618f20049832e80126060a004981bf801260a1e004981bd801260166004981bb8012600960049837b801260092005381d88014e19e20053855381eca009702a90025c18c400970131029540126060a00498225801260252004982878012600f200498038801260dee004981d8801260f660049814e8012605260049814a8012605220049816b80126146a004982c68012612be004984a2801260c460049838d80126174e004980258012600a60049800e81e0a006f001f001bc303c006f02c5001bc2ed4006f0775001bc04a4006f0077001bc01c4006f000f001bc00c4006f0d1d001bc33ac006f036d001bc0dc4006f0375001bc0de4006f037d001bc0e24006f02bf001bc1094006f051f001bc0e34006f00370024c012401bb00dd007dc0e1401f707fd007dc0e4c01f70965007dc1d8401f70c79007dc197401f70665007dc1f2401f70595007dc0e8401f700fb007fc1f1c01ff0625007fc19840c2900fb838e803ee00f600fb8039803ee071a00fb81c4803ee02a200fb8070803ee0e1200fb8011803ee07ea00fb8010803ee041e00fb81a9803ee11f200fb81d9803ee040200fb80ec8105201c3038d0070c054401c3091f0070c0cc401c3038b0070c077401c3071d0070c0c9c01c304350070c260401c301370070c249c01c3016d0070c050401c3092906734037606de00dd860780376058a00dd85da803760eea00dd80948037600f600dd803b8037600e600dd80388037606da00dd81b88037606ea00dd81bc8037606fa00dd81f7803760b4a00dd849180376071200dd815f80376084a00dd828f80376071a00dd82c3803760b1e00dd8210803760b1a00dd81db8037606fe00dd83d98037612fa00dd84c18037606f600dd81b580376072a00dd81bb803760de600dd82ea8037618f200dd832e80376077a00dd801180376103600dd8381803760e6a00dd81fa80376004200dd81078037606a600dd847c80376076600dd81008037603b200dd820a80376042600dd80a88037610e203ba8024c0e2c009303270024c0dbc00930c0f0024c0b1400930bb50024c1dd4009301290024c01e4009300770024c01c40093037d0024c0fbc009303890024c0afc009304250024c147c009304350024c012401bb0385006ec1ff401bb0393006ec259401bb0761006ec31e401bb065d006ec199401bb071d006ec077401bb03b7006ec201c01bb0607006ec165401bb03a1006ec18c401bb0709006ec0b4401bb0137006ec05b401bb020f006ec179c01bb00dd0070c33a401c303f30070c207c01c30749064840376047600dd803d8037600ea00dd81c48037617ce00dd807d803760bae00dd806e80386023a00e1816f81422009301290024c01cc009300710024c0fbc009305a50024c248c009303890024c161c0093058f0024c1634009303b70024c1ecc0093097d0024c260c0093036b0024c0e54009306f30024c31e40093065d0024c005c009307030024c008411f10037800f800de181e00378162800de176a003783ba800de02520037803b800de00ea00378038800de001e00378018800de19d6003781b6800de071a00378120800de00aa003781bf800de06f6003781bb800de006e004981de80126009200e181c28038618f200e18182803860a1e00e1805980386125a00e18004803860c4a00e183308126201670c0f0059c2f4c016703890059c0c140167044b0059c2ed4016702bf0059c10940167038b0059c2b040167090f0059c2f04016708530059c186c016703030059c0464016700030059c0f540935) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x335006ec0cac01bb0143006ec1ccc01bb083f006ec061401bb037502e6402ce00a600b38161802ce084200b383f0802ce06ee00b381b9802ce049a00b38125802ce058a00b38667802ce181e00b38035802ce0e2200b384f7802ce13fa00b38022802ce13fe00b38021802ce06e200b3801b802ce049e00b38539802ce06ea00b38069802ce01aa00b38357802ce0e6200b383b6802ce129e00b3837e802ce02ea00b3857182f7200a704210029c1f8400a703770029c10cc00a7024b0029c01c400a700730029c036400a700370029c2bd400a7038f0029c012400a7021d0029c23bc00a70abd0029c280c00a701610029c2b1c00a703790029c1cc400a708b101d9401260842004983b6800c2006f) (ReplayFast.packedGroup 2 0x3ee15ea00fb8054803ee049a00fb8348803ee0d5e00fb8398803ee0d6200fb8499803ee0f7e00fb84c8803ee128e00fb820e803ee027600fb83a8803ee08fa00fb8119803ee040e00fb8527803ee0b7200fb805b803ee096600fb8445803ee057a0652806ec2bd401bb024b006ec0b1401bb0c0f006ec01a401bb065f006ec07dc01bb))))
def a5 : List (Nat × Nat) := [(7,0x1c402080ec03a018), (15,0xe046af0b001e40c2054027810403a011), (24,0x35807140c204e01f007803a011), (27,0x1c08d5e16004001e40c204f022810403a011), (36,0x3811abcaa81c508f04700c204e01f00ec03a011), (37,0x1abc38817809b02000fa07902d0150082023), (41,0x702357955038a14107882000f206102080ec03a011), (89,0x702357955038a0f104001e40c204101f00ec03a011), (110,0xd605540e285002200fd07882f813e099040014008203801800b803a011), (112,0x1c407f83e419a0c005782b413e099), (125,0x1ac0cba5540e285e029011c07e83c419e0be058027c13208003c81840bc03b01c008003a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe500f2c0dd403cb032700f2c0dc403cb01cd00f2c086403cb09ef00f2c1fdc03cb08b500f2c0e4403cb017b00f2c27ec182501cd812680736049601cd82cf807360cbe01cd80ff80736001201cd839e80736094201cd82a1807360b1201cd80fe80736066e01cd82a08073602c601cd851980736062a01cd83bd82d4200a7000f0029c10cc00a702c50029c303c00a702c30029c014c039b013100e6c0df4039b055d00e6c0de4039b008f00e6c068c039b006d00e6c06f4140501a381be8068e06f201a381ba8068e06e201a386678068e034607fa80dec082c037b037500dec0dc4037b036d00dec303c037b006900dec01b4037b0c3300dec30ac037b07c1055c4023e06fa008f81bc8023e06ea008f81b88023e06da008f83498023e0866008f81258023e181e008f80388023e00de008f80da8023e15ea008f84ff8023e1622008f85018023e0dfa008f82db8023e089e008f854a8023e011e08ac80dac0df4036b037900dac0dd4036b037100dac1a4c036b0c0f00dac1b24036b05a300dac20fc036b054300dac068c036b05bf00dac1b940b6d01a381be8068e06f201a381ba8068e06e201a382ae8068e0d6601a386678068e043201a384f78068e0fee01a3845a8068e072201a381968068e062a01a384118068e125e01a3844e8068e09f201a3809981eba02a7069300a9c168c02a706c900a9c303c02a705bf00a9c2a540b6d013182c3804c60842013183f0804c606ee01318219804c6058a013181f7804c6117a013181db804c60262015380a98068e02da01a3810e8068e140601a384778068e157a01a381938068e02a201a381c88068e0282075680b6c07d402db07e100b6c0ddc02db037300b6c093402db0ccf00b6c303c02db006b00b6c01b402db032b00b6c051c02db021900b6c050402db09ef00b6c27f402db015100b6c0dc402db017700b6c105c02db037500b6c310402db0b0b00b6c1cc402db0a7700b6c27e413ed015380fa8054e049a015386678054e181e015380a28054e01f6015381c88054e141e0153819a8054e0656015385ab8054e16a6015383608054e1856015384fe801b2026304210098c1f84026303770098c10cc0263006f0098c04240263013100a9c23bc02a70abd00a9c087402a70a0300a9c0c9c02a7015100a9c0e4402a7014103ab4054603ea0151819a80546028e015180b080612026304210098c01bc026301090098c01c4026307e10098c0ddc026303730098c092c026302c50098c333c02630c0f0098c04c402a309ff00a8c050402a3039100a8c2aac02a3002300a8c1cdc02a306d30610405060432014180fa805060fc2014181bb8050606e6014181268050603420141828180506128e014185098050608da014180e38050603960141849780506165a072c8098c10840263006f0098c0424026300710098c07d40263024d0098c092c026302c50098c303c026301190098c04a40263065f0098c16fc0263024f0098c1ccc026306e50098c283c026303750098c0e84026303710098c14d40263036d0098c2b7c026306fd0098c08ac026300230610404a6028e012980fa804a6049a01298588804a6145a01298620804a6023a012981d9804a6141e012981bc804a60a6a01298297804a606ea012980d4804a6034a012981b8804a612aa012981b6804a604520129845681bf2023b0147008ec0684023b094b008ec10fc023b0563008ec069c1271011980388046608420119812580466058a0119860780466071e011983ab8046606ea011981b88046606da0119837e8046600460119839b804660da60c208084c07d402130ccf0084c303c021300dd0084c0864021300fb0084c0e44021303350084c0cac021305f504fe403ee028a00fb80fa803ee034200fb80dc803ee092200fb82b1803ee034e0938806ec2bd401bb01f5006ec093401bb024b006ec197c01bb05bf006ec1b9401bb00dd007dc0e4401f70a0f007dc2d5c01f703a1029a40376028a00dd80fa80376034200dd80dc803760dae00dd84ce80376167600dd81d0814d200a702c30029c003c00a704330029c0b1400a70c0f0029c014c01bb037d006ec1acc01bb055d006ec0de401bb0375006ec0dc401bb036d006ec02cc01bb006f006ec036c01bb021d006ec017401bb0c33006ec30ac01bb0a03006ec1f0401bb0ab9006ec0e4401bb0c3700344036e058600db86678036e181e00db80358036e13de07108059c0df4016703790059c0dd4016703710059c0db40167000f0059c1574016706b30059c1a4c016704330059c303c016700b3006dc087401b7005d006dc30cc01b70c2b006dc280c01b707c1006dc2bd401b70ab9006dc168c01b70391006dc30dc01b705bf006dc20f40b6d00b380598036e162200db8576816da0167037d0059c0de4016703750059c0dc40167088f0059c1574016706b30059c1a4c01670ccf0059c168c0167083f0059c150c016700b3006dc086401b707f7006dc22d401b709ef006dc0cb401b70315006dc0e4401b70823006dc24bc01b7089d006dc13e401b7013303d7402ce0d2600b382d1802ce181e00b382df802ce152e05b68029c161c00a704330029c092c00a708bd0029c014c016700b3006dc037401b70af5006dc036c01f700d3001b40376043a00dd8210803760fc200dd81bb8037611de00dd855e80376140600dd8357803760e6200dd806e803ee043200fb8032803ee11620390806ec108401bb0731006ec1abc01bb0379006ec0b0c01bb07e1006ec092c01bb02c5006ec303c01bb0069006ec058401bb0cb7006ec294c01bb0201006ec0ecc01bb0037006ec03440e6500db80598036e00b600db810e8036e00a600db81618036e084200db82198036e049600db86078036e15ea00db80548036e006e00db80688036e01b600dd80918037601ba00fb810c803ee00ca00fb81c8803ee01fe00fb8350803ee0aee00fa807fc086401ff021d007fc333c01ff0375007fc30cc01ff0c2b007fc0dc401ff0135007fc075c01ff035d007fc05241169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb90118c14ac0463057f0118c16e4046303750118c280c046303710118c1db40463036d037e408960842022583f08089606ee02258219808960496022586078089600920225810e8089614060225847780896157a02258357808960e620225810b8089615b6022581c7808960cbe0732810bc1abc042f0379010bc0804042f07b1010bc1ccc07650049821080126049600498607801260eda004980248085e0dfa0217832f8085e06da021783998085e06ea037080f2c036403cb007b00f2c01bc03cb042100f2c093403cb024b00f2c333c03cb0c0f00f2c2bd403cb00a900f2c1a0403cb057700f2c297403cb034f00f2c02f403cb00b900f2c14ac03cb057f00f2c0b6c03cb02d900f2c16e403cb) (ReplayFast.packedGroup 2 0x2318054808c6084202318607808c60d4202318358808c60aee023182d1808c60f3202318399808c6152e02318295808c601a2023182bf816e2044b04210112c10cc044b024b0112c303c044b00710112c01bc044b00730112c0364044b01e50112c0894046309ff0118c02a4046306810118c15dc0463034f0118c02f40463))))
def a6 : List (Nat × Nat) := [(36,0x1c08d5e5540e2847823811004f018408203e01d80c003a011), (41,0x3b515501fa09904001e40e004101d8074030011), (71,0x357155038a14107e826410004101d80e003a011), (89,0x35715502200fd04c82000c204101d8074030011), (109,0x2fc0500100079030810407c03c), (110,0x6b02aa07142200fd078838413e099018008003a011), (125,0x1fa0f1070833c13e099), (127,0x32e03c419e0ba04f810407e031), (132,0x358155038a11007e83c41c209f04c810403a011), (140,0x1c08d5e5540e2850418009e040010407c03b01c00c003a011), (142,0x3f41e20e106a033c182099), (148,0xd601c508e03f41e20e1060827813204e01d808003a011), (152,0xed46af2aa07141fa09904001c00c004101d80e003a011), (160,0xe283f41e20e10678104062011), (168,0x7e83c41c20c105f02e015e099), (169,0x357155038a110040013c08203e01c00c003a011), (182,0xd601c50a003f41e20e104f026410004101f00f0070011), (209,0xd5c1c507e8264082031), (218,0xd5c5540e284401fa099027810403a011), (222,0x32e07142800ba04f821010004101e00e0060018), (230,0xbf05540e284401fa0f105c02dc0a004f018008003a011), (242,0x1c08d5e5540e285041fa0f105d027c132080030810403a011), (267,0x1ac0cba5540e2844015e08f02080c003a011), (274,0xe046af2aa07142820fd078826410006102080ec03a011), (280,0x1c08d5e65d2aa0714100061027810407c03b0180074028011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x670133c050407210261816080986057e026180fa809860b0e026182108098608660261810480986199e02618607809860212026181308099e06ea026785018099e06e20267829c8099e06da026782a08099e0dfa026780118099e04ce028d819a80a3614de028d80b380a36139a028d835f80d7a04cf0a030133c0b1404cf0c0f0133c0e3c04cf03910133c0d5404cf0cb50133c068404cf015f0133c106c0a49026182c3809860842026180848098605820261815b809860436026183f08098606ee026181b980986086602618357809860e62026181308099e043a0267802e8099e11de0267855e8099e00c60267837e8099e0722026781dc8099e02be08b08130c161c04c304210130c09ec04c306b10130c1ae404c307310130c1abc04c306910130c0de404c301f50130c0a3c04c30aa90130c093404c30c0f0130c0d5404c309c10130c0ecc04c30a0f0130c08c404c306c10130c0e8404c300290130c00fc04c307950130c1e0404c307250130c098404cf0a770133409ee181e027b8038809ee00de027b8118809ee0252038e8118c1ac4046305a30399404260436010980fa80426049a01098084808c6028a0231807d808c60076023181c8808c6141e0231819a808c616ae023185a9808c60d82023181ba82a0a0167000f0059c10cc016702c50059c303c016702310059c0df4016706930059c223c016700b3013dc068c04f70379013dc00a404f7006f013dc00ec04f70375013dc0dc404f7036d013dc09ec051b0a030146c1bf4051b006d0146c0d54051b00230146c113c051b02b70146c0b04051b0a6f0146c00240c3d027b81be809ee06f2027b81ba809ee06e2027b8007809ee0aba027b8362809ee0d66027b8349809ee0866027b8162809ee181e027b8105809ee15ea027b80de809ee0b46027b815b809ee057e027b8160809ee139e027b8329809ee0a72027b82a0809ee0a8a027b81cc809ee026e027b81a8809ee04f6028d81c880a3606aa028d849980a360f7e028d810e80a361856028d823e80a360292028d849b80a3606220414813dc0dc404f702c1013dc150404f702bf013dc14e404f7036d013dc333c04f70ac90541408c600a6023182c3808c6084202318007808c60fc2023181bb808c6086602318126808c6117a02318112808c60462027b80b7809ee0432027b813d80a3600ba028d850180a3611de028d855e80a3600ca028d837e80a360d22028d835780a360e62028d81c880a3613320ba8813dc003c04f70225013dc05bc04f709ff013dc0b1404f70ccf013dc303c04f7027b0146c0dd4051b03710146c0db4051b09ef0146c1fec051b06fd0146c0cdc051b01cb0146c008c051b00cb0146c0064051b06090146c1844051b01ff065d409ee001e027b8112809ee02de027b84ff809ee0152027b8021809ee008a027b8210809ee0fc2027b81bb809ee06e6027b8126809ee0496027b8667809ee181e027b81bc809ee0d42027b8358809ee0aee027b82d1809ee04f6028d819580a361556028d853980a3610de028d843a80a361712028d851e80a36160e05b8813dc089404f7016f013dc27fc04f70421013dc1ac404f705a3013dc1a8404f70577013dc1cc404f706af013dc1a4404f700a9013dc010c04f70045013dc010404f70219013dc1f8404f70377013dc093404f702c5013dc303c04f70391013dc01ac04f7041d013dc251c04f702b7013dc0afc04f70751013dc1e6404f7028d013dc14ac04f707b1013dc1eb404f706fd013dc21bc04f70875013dc15fc0b71016f8210805be0fc2016f81bb805be0866016f80b7809ee1406027b8477809ee157a027b81bc809ee0d5e027b8398809ee0492027b81c7809ee0766027b80b08294a02df043300b7c0b1402df020900b7c303c02df006d00b7c0d5402df02b700b7c0afc02df02c100b7c096402df037500b7c0dc402df053900b7c0db402df054100b7c29bc02df06fd00b7c238402df000900b7c2a3402df08d500b7c05bc04f7021304c44096608420259812480966162202598576816e20463000f0118c161c046308bd0118c0894046303ef0118c1694046300530118c1084046304330118c0934046302c50118c333c04630c0f0118c08c404b30219012cc096404f70391013dc09ec052300ff0148c0dd40523006b0148c0dc4052307f70148c086c052302bf0148c22d4052307fb0148c075c052301350148c14e4052309fb03e2409ee0722027b810c809ee049a027b8607809ee0d22027b8357809ee0e62027b8499809ee1332027b84a3809ee04f6029183d580a4600d60291840d80a46043a029180f68216a04f70731013dc251c04f70219013dc093404f706af013dc1a4404f7041d013dc1d4404f70043013dc1f8404f70377013dc0afc04f7028d013dc309404f70b8d013dc09ec052301bf0148c0c5405230823049740a360082028d810c80a360fc2028d81bb80a36199e028d85a380a36119e028d846880a36077a028d80e280a36066e028d80e580a36062a028d836080a360c22028d827b81eda04b30219012cc0a3c04b30aa9012cc0fbc04b30245012cc333c04b30335012cc0cac04b30143012cc294404b309fd012cc05d4030902318007808c615ea023182c3808c6117a02318112808c600a602318219808c6049a02318162808c604620259810e809660492025981ba809661866025986158096606e2025981938096604b2028d803180a360582028d81c880a360a82028d80af80a3613f60c12812cc30ac04b30c0f012cc01a404b30ac700de4092601520249821080926181e02498350809260d62024982bb809260b460249839980926141a02498068809260b72024981a7809260afe0249805c814aa04630af50118c161c046308bd0118c08940463028f0118c2aa4046303ef0118c0914046302c50118c303c0463006d0118c0d540463021b0118c0adc046302bf0118c0b04046303350118c050c04630a510118c08c4049303750124c0dc4049305390124c1504049301710124c059c0309) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28d82b280a36006a028d801680a3614ce04a48047c068c011f02c50047c303c011f008f00364099e0346026786078099e071e026781aa8099e00de01b48130c0df404c303790130c0dd404c303710130c0db404c3000f0130c068c04c3055d0130c1b1404c306b30130c1a4c04c304330130c0b1404c30c0f0130c082c04c30af50130c06d404c300290130c01bc04c3003b0130c06f404c302b70130c0afc04c302c10130c194c04c305390130c150404c303990130c04dc04c302610133c2ae404cf07c1054140986181e026181c88098606aa02618499809860f7e0261810e8098618560261823e80986126e02618188813ca026305870098c0fbc026308bd0098c04c404c303b70130c098404cf) (ReplayFast.packedGroup 2 0x23e001e008f82198023e0496008f81628023e181e008f81be8023e0d26008f80d18023e06f2008f81ba8023e06e2008f81b68023e04c2008f85018023e0dfa008f80118023e089e008f81338023e011e028d815b80a360582028d853780a360012028d843e80a360932))))
def a7 : List (Nat × Nat) := [(71,0xd5c55407e826410004101d8074030011), (89,0x3b515501fa09904001c00c204101d8074030011), (132,0xd605540e283f41e20e104f826408203b01c80c003a011), (152,0xed46af2aa07141fa09904001e00e006002080ec03a011), (183,0xe046af2aa07142800f104f02000c204101d80c003a011), (280,0xd6065d2aa071422004f02080c003a011), (292,0x3811abccba5540e282000c204f02080c003a011), (300,0x3811abccba5540e282000c204101f00c003a011), (317,0x1ac0cba5540e285041fa0f1070827813204101d80c003a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f810e805be00b2016f802f805be11de016f855e805be1486016f81c3805be158a016f80b780a9e049202a7812780a9e0ea602a780b080a9e03aa02a7866280a9e10c602a7815280a9e067602a7819e80f6a054b01d50152c29ec130d029181bc80a4606fe029184f880e8202df024d00b7c1e2c02df016f0148c1d4c052301610148c331405230a610148c29f4130d016f81bc805be0842016f80b780a460e620291857f80eca04b3032b012cc091404b3024d012cc092c04b302c5012cc303c04b30711012cc1a7c04b302590148c0e4c0523040d0148c0b04052307530148c0d14052307930148c0a54052300a90148c0a44054b028d0152c0344054b0b890152c1a040be5029581c980a56048a0295812680a5604960295858880a5615da0295866080a56072e029582a380a5603120295857282c12009300b30024c0cac009307e10024c0ddc009304330024c093400930c0f0024c098400930049014ac1d4c052b01f7014ac0894052b021d014ac017c052b08ef014ac2af4052b0387014ac0584052b078b014ac3314052b0a61014ac29f4130d022580fb8089616220225803b80896066a022581168089606e60225812580896041202258576808960b72022580e2808960dfa022586028089614ea022580ed8089603ba022580b38089602ca022580b08089617c20225800480eea03bb024500eec1c3c03bb0a1b01cb4076e198201db81a882a1a038b007300e2c01c4038b08bb00e2c113c1835013180fb804c6048a013180b3804c60a06013184a3804c60e1e013183a8804c6038a03968024c0cac009302610024c01cc0093006f0024c01c4009303790024c1f84009303770024c10cc009304210024c0894009300490098c1abc026307310098c0ecc0263005f0098c23bc02630aff01c3402ce07de00b382d2802ce0fc200b381bb802ce086600b38607802ce071e00b381c8802ce049200b383a9802ce01660131810d804c6056e01318161804c60726013181a2804c603e6013183c9804c6026201db81aa8076e043a01db802f8076e11de01db855e8076e070e01db85698076e198601db80ee8076e127e046480c9c014c0327008f00c9c003c0327024d00c9c092c032702c500c9c082403270c0f00c9c2bd4032700a900c9c076c0327037500c9c0dc403270193014ac0cd4052b032b014ac0794052b006f014ac00ec052b00d1014ac1a04052b0293014ac1d4c052b01f7014ac099c052b0711014ac1a7c052b0393014ac0afc052b02c1014ac2a0c052b0b89014ac14e4052b0541014ac05d4052b0443014ac253c052b022b014ac218c10510293805480a4e04960293860780a4e0d020293812680a4e006e029382bb80a4e1712039280f2c303c03cb065f00f2c167c03cb0b5502504064e07de019382d28064e0866019381628064e181e019381c88064e032601e581aa8079600d201e5810e8079600be01e5861980796185601e5816180796070e01e5856980796072601e580f580796037601e580ee811920327037500c9c0dc403270af500c9c02a40327024b00c9c303c0327006f00c9c197c0327059f00c9c20fc032704a100c9c07fc0327000500c9c150c032705c900c9c0cdc0327054100c9c0c540327019300f2c1d4c03cb01cb00f2c058c08b5019381ba8064e06e2019381258064e15ea019386078064e00de0193832f8064e0152019382508064e0b3e019380028064e0b92019382a08064e107e019382a18064e03fe019385ac8064e107a0193852f8064e01b2019383408064e0b7e0193803c8064e07de019382d28064e03ca0193801b8064e0aee019385898064e0e4e0193840a8064e1852019381a78064e0746019384cb8064e0f7e019381cc8064e0172019381d48064e18560193829b8064e03260293809f80a4e0946029381098121203b7000f00edc2bd403b700a900edc014c03b7008f00edc093403b7024b00edc0b1403b70c0f00edc092403b7075300edc076c052703350149c0cac052701f70149c0984052702670149c1c440527069f0149c0e4c052702c10149c0d14052707930149c0a34052702910149c0344052706810149c17cc1711029180fb80a46066a0291805480a460fc2029181bb80a4606e60291812680a4604960291860780a460b7e0291832f80a46107e029181cb80a46107a029185ea80a460a8e029181ad80a4614b20291850a8266a051b03930146c0cac051b00a90146c0914051b024d0146c303c051b06910146c1cc4051b06a10146c08c4051b06c10146c2cfc051b0ae50146c0344051b0c610146c20a41711026780a18099e0656026781058099e0fc2026781bb8099e0866026781268099e043a0267802f8099e030a026781c38099e02ce026780b08099e185a026783568099e06da0267809b8099e1572026782908099e179a0267849e82b6204c300a90130c08b404c3024d0130c092c04c30c0f0130c01bc04c300d90130c08c404c305bf0130c197c04c306810130c2c8c04c305f305c44076e15ea01db83f08076e06ee01db86078076e072201db80598076e043601db815b8076e058601db81c98076e068a01db80f98076e0f2601db80988076e06aa01db810e8076e00be01db81c38076e037601db80e98076e08ca01db82318076e03ba01db80ed8098603c6026185c680986197a09308098c02a40263024b0098c303c026300710098c01bc026300d90098c1804026302310098c16fc0263065f0098c167c026306810098c310c0263057d0098c0e5c0263083d0098c07fc026302270098c133c026305470098c11ac026302290098c164c12b500b38054802ce045a00b383f0802ce06ee00b381b9802ce049600b38162802ce181e00b383ab802ce00d200b38037802ce01b200b382df802ce0cbe00b382cf802ce107e00b38250802ce0d0200b38621802ce164600b38002802ce0b9200b382f9802ce044e00b381a2802ce065e00b380f9802ce069e00b38377802ce045200b38218814c200a7008f0029c003c00a700530059c02cc0261) (ReplayFast.packedGroup 3 0xc700b7c1c4402df069f00b7c0e4c02df040d00b7c0afc02df02c100b7c0d1402df053900b7c150402df09cb00b7c2d3402df0a7500b7c318c02df092f00b7c2bcc171500c785768031e162200c780118031e06ea00c782d98031e086600c781258031e00e200c780378031e00e600c7803e8031e0eda00c782088031e117600c7866f8031e0e8200c783a98031e089e00c7829c8031e03ee00c782b78031e0ace00c783048031e070e00c781158031e018e016f80b9805be0b86016f8117805be128208628059c092c016702c50059c303c0167038f0059c0d54016700cb061040126045a00498122801260fc2004981bb801260866004981268012604960049805980126065600498024805be04b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4982198012604960049810480126181e004980c980126009200c781ba8031e140600c781b88031e06da00c7837e8031e004600c780598031e018e016f8054805be0032016f80f2805be005606d08063c008c018f00b30063c0cac018f03350063c0dd4018f03710063c08b4018f02450063c0934018f02c50063c0824018f0ccf0063c303c018f) (ReplayFast.packedGroup 0 0x12600a60049804780126001e))))
def a8 : List (Nat × Nat) := [(36,0x2aa03f4132080038018408203b0180074030011), (41,0x1da8aa80fd04c82000e004101d8074030011), (89,0x155038a0c0040018408203e018007c03a01a), (152,0x19741fa0f1068033c18a0c105481c0098048), (226,0x1ac4aa8141030811407c03b010007c03a011), (237,0xcba1c5067030409c04c), (238,0x32e87142000fd07883901a80cf05801c0098048), (242,0x17e0aa811006082700a004f0228104060011), (274,0x65d31b155038a14107e83c418209e038018409c03e01d808003a011), (300,0x76b3579974aa81c50a003f418209904001c00c204101f00c003a011), (304,0xcba5540e285041fa0c105c02000c204f02080c003a011), (307,0x3b587142000f106082f013e09902080fc076018), (326,0x1dacd606af32e955038a10007e832018209904001e00c204f02080c003a011), (328,0x358197438a10007e83c41dc0bc05802000f206102f0130070020), (329,0xed670235787142c00fd06082e0100061027810403a011), (330,0x76b32e87141fa0c806082e00f006102700f803a011), (338,0x4001fe0fd07883901a80be05c02dc15e036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38700b5c2b4c02d7014500b5c06ec02d703b700b5c1d4c02d701ed00b5c118c02d7046500b5c218c02d701e300b5c078402d7018b049840266001e009981c880266007e009981ba8026615ea009980248026600a6009980478026607de009982d980266048a00998126802660496009986078026606aa009980378026600f200998090802660b7e0099832f8026614be00998372802660132016b83a9805ae1626016b8614805ae0e4e016b82c5805ae076e016b8499805ae128a016b80a2805ae13ea016b81cf805ae1322016b82b1805ae189e016b8448805ae044e016b8161805ae0512016b83d0805ae0fda016b81d5805ae070e016b8389805ae188e016b80bd805ae0a72016b85cf805ae10820578804cc003c01330af5004cc092c01330c0f004cc0d540133006f004cc197c013306e5004cc16fc01330391004cc03ec0133009900b5c0d6c02d7035901434026606ea009980b780266001e009986078026615ea009981aa8026600de009982df8026604960099832f802660dca009981c88026601f60099808480266011e0099840380266128a009981f780266076e0099803c8026600ee0099803a8026604f20099804c805ae070e016b80bf8211a0133000f004cc0e4401330947004cc05bc0133008f004cc03ec01330807004cc2514013303ef004cc0edc01330af5004cc092c01330c0f004cc0d540133006f004cc197c013306e5004cc16fc0133012d004cc04840133007b004cc082c01330ccf004cc026402d7027700b5c0e4c02d7034500b5c1e4c02d7028700b5c072402d7019f00b5c10e402d70bfb00b5c264c16b9009981c880266026a009984a380266181e0099857a8026606aa00998037802660b7e00998125802660cbe009983728026601f600998084802661266009980968026606e20099821980266049a009981048026608820099819380266026e009980e68026602f600998111802660132016b804b805ae08fa016b83b3805ae095a016b83a1805ae047e016b8121805ae0336016b80c9805ae0bee016b80b5809f60726027d818b809f60636027d80a7809f6197e027d80e0809f6142e027d821b80d8a04f30947013cc092c04f30c0f013cc197c04f306e5013cc297c04f305bf013cc0dd404f30371013cc10cc04f302c5013cc14dc04f30279013ec14e404fb0327013ec073404fb0223013ec026404fb06e7013ec183404fb01cb013ec00e404fb042b013ec104c04fb089302a0409e606ea0279829b809e6128e02798084809e6086602798125809e604f2027d8143809f608a2027d850d809f613a2027d8179809f605e2027d817b809f60ee6027d80b181dc204f30351013cc148c04f301c9013cc067c04f309d1013cc10ac04f30885013c405be001e016f81c8805be181e016f857a805be06aa016f8037805be0b7e016f8125805be0cbe016f8372805be01f6016f8084805be1266016f8047805be100e016f84a2805be07de016f81db805be14be016f8096805be0242016f803d805be06e2016f8105805be0866016f8126805be058a016f8104805be1006016f80f6805be0726016f81c3805be0586016f80b7809f60a6e027d809a809f604ee027d8193809f6026e027d80e6809f602f6027d823e809f60132027d804b809f60e86027d8353809f614f2027d8089809f60326027d811781dfa032702c300c9c2bd40327039100c9c303c0327035500c9c01bc032701cd00c9c0264032702c500c9c025c032706a700c9c044c0327011500c9c04b403270a7900c9c088c0327013500c9c16fc0327024b00c9c197c032706e500c9c04240327093300c9c14f40327094700c9c064c04fb0287013ec066c04fb0407013ec06340fd102778161809de001e02778125809de181e0277832f809de0a720277842f809de022e027785fa809de16b2027783b2809de0d860277804c829520327052300c9c0d44032702c300c9c303c03270af500c9c0d540327006f00c9c16fc0327012d00c9c0e440327043300c9c0b14032701cd00c9c30940327009700c9c057c0327015b00c9c29e40327027900c9c09f40327042d05ad405be0586016f8403805be128a016f81f7805be076e016f8607805be06aa016f8096805be0242016f82d9805be020e016f8443805be060e016f8178805be0102016f8316805be0b8e016f8093812b20213024d0084c092c021301890084c061c050d003f8024800fe00a6003f8047800fe07de003f8122800fe001e003f83f0800fe06ee003f80b7800fe066a003f80a1800fe1386003f801f80426043a0109802c8042600be0109852180426070e0109813380426127a010983a9804260bda010981db804260d5e0109839880426118e010984e38042612a2010983568042615d20ad8801fc05bc007f0173001fc00fc0213006f0084c2bd40213024b0084c09340213024f0084c270c021301430084c0fbc021302c50084c333c02130c0f0084c01b4021302c30084c0e4c0213010900c9c1d4c03270b6100c9c3124076d01098161804260726010981a280426048a010982068042615ea0109812580426049a01098127804261386010980a1804260656010983c9804260212019382e58064e141e0193859a8064e03560193827d80ce2021303ef0084c064c021302450084c0b0c0213040d0084c0e4c021303450084c1e4c021302c10084c270c02130af50084c1f84021303770084c0dcc0213024d0084c1abc021307310084c1ae4021306b10084c042404ef0b3f013bc1b0404ef0b41013bc168c04ef0807013bc147404ef0b0d013bc2a4404ef0945013bc2fe404ed019382108064e021203b680b9c2bd402e7024b00b9c093402e7024f00b9c303c02e7023100b9c16fc02e7065f00b9c1b9402e705ed00b9c172c02e701f500b9c2d5c02e70a0f00b9c151c072d016f857a805be181e016f81c8805be018e016f8348805be0e62016f8118805be0eae016f8037805be0586016f81aa805be0726016f810e805be00be016f84ca80e1a018f05ed0063c03ec0b95) (ReplayFast.packedGroup 3 0x16f00c9c0794032709bf00c9c088c0327043f00c9c11bc032701a7049c405e606e20179815f805e6058601798160805e60a72017981c9805e60a82017980b8805e602ce07ea80b7c2bd402df001b00b7c07dc02df033500b7c091402df024b00b7c082402df0c0f00b7c01bc02df007900b7c16fc02df0a5f00b7c1b9402df003300b7c042402df0a75001c405ae02ea016b80b08061200730387001cc05e40073093d001cc2504157500338083800ce0ffe0033801c800ce0066016b8209805ae11260a6e804cc00fc01330049004cc014c0133008f004cc0fbc013305a5004cc003c01330433004cc09340133024b004cc0e440133009900b5c087402d7005f00b5c30cc02d70c2b00b5c260402d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16f00cdc1d4c033703b700cdc064c0337022300cdc2d84033701e500cdc0e4c0337006f00cdc0b0c00d9019384df8064e0286019385b18064e0ac6019380d3824e202df014300b7c0cac02df033500b7c0dc402df0af500b7c091402df024b00b7c0b1402df020900b7c303c02df01f700b7c05ac02df053700b7c05e402df006d00b7c01bc02df) (ReplayFast.packedGroup 1 0xb7c2bd402df024b00b7c093402df024f00b7c0dc402df02c500b7c082402df0ccf00b7c303c02df))))
def a9 : List (Nat × Nat) := [(25,0x5f82aa04b818207f027810407c03b01800bc01c004), (28,0x3b583c41c80d4060827c0fc07c), (31,0x65d2aa03f413e09904001c008203b0180074030011), (76,0x55407e830013e09904001c008203b0180074030011), (99,0x1ac41fa0cf04f82640e0060), (132,0x38a0e006a8180098048), (181,0x8003c41820bc05c02bc14009f), (183,0xed66ed31a155038a0fd060827c132080038018008203e01d80c003a011), (185,0x65d2aa07142200fd060827c0e006002080c003a011), (188,0x76b31a03c41820a004f81f0082039), (201,0x1fa0e1068030413e099)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21d013ac017404eb0059013ac017c04eb0a03013ac23bc04eb0abd013ac290c04eb0387013ac097404eb05ed013ac09d404f70691013dc1cc404f70957013cc254416d5025d819580976049a025d80b08097602a2025d8662809760b96025d834880a92019b03ef0066c1694019b019b0066c0cac019b024d0066c0b14019b0ccf0066c303c019b025d0066c0dd4019b03710066c0db4019b06fd0066c033404f30753013cc0edc04f301f9013cc051c04f30277013cc01b404f302c3013cc0e4c04f30c4d013cc2cd404f301ab013cc312404f304fb013cc27d416c102778219809de049602778607809de00e202778039809de11760277839b809de089e02778304809de11f202778134809de05ba052a8066c0dd4019b03710066c0db4019b06fd0066c008c019b04330066c0b14019b02090066c333c019b0c0f0066c09dc019b00cd013cc01b404f302bf013cc0b0404f30539013cc150404f30a6f013cc238404f30009013cc273404f3087d013cc2a3404f306bf013cc084c131100cd81ba8033606e200cd81b6803360dfa00cd800c80336049600cd812680336049e00cd80fb80336004600cd82d980336086600cd816280336041200cd866780336181e00cd80388033600de00cd80398033600fa00cd80b780336184200cd845d803360e6e00cd82df8033603ca00cd858b8033614d200cd8485803360e8200cd811580336019a02798111809e60b86027980a3809e60a2e02798507809e6198e02798117809e60d2a0338813bc07dc04ef036d013bc1bf404ef032b013bc093404ef02c5013bc303c04ef0b11013bc09dc04f3006d013cc0b0c04f302c1013cc0e4c04f30541013cc0d1404f30b7b013cc2c3c04f306ef013cc06ac051502778219809de049602778607809de00e202778039809de11760277839b809de089e02778304809de11f20277816e809de04d2027782be809de025205948134c008c04d30c0f0134c0b8404d302e50134c139c0a0d025d81f7809760b4a025d80cd80976058a025d866780976181e025d81bc8097604ba026983a9809a60bda026981db809a60d22026980fc809a6028e026984e0809a6076602698118809a600de02698036809a60586026981c9809a616c20c48812ec0cac04bb024d012ec092c04bb02c5012ec333c04bb0c0f012ec07dc04bb0277012ec093c04bb0269012ec01b404bb02c3012ec0b0404bb0393012ec0d1404bb0793012ec097404f30147013cc283c04f301ab013cc2cd404f304fb013cc1bbc04f3041f0375409760726025d80fb80976048a025d8126809760b96025d8348809760d5e025d8398809760d42025d8358809760462025d859f809761682025d82d1809760056025d84d18097616e6025c8134c092c04d3024d0134c093c04d301f70134c0cac04d302c50134c303c04d300710134c01bc04d301210134c04b404d305bf0134c197c04d302310134c1b9404d305cb0134c05bc04d30c050134c051c04d30a0f0134c09a404f30451013cc1e9404f30a1f013cc069404f301a9013cc332c04f30393013cc08ac04f30955013cc0e1c04f302c3013cc29e404f30229013cc24e404f30949013cc26e404f30557013cc10f404f30027013cc080c092d027780fb809de049a02778162809de181e02778588809de04ee02798036809e60586027981c9809e6068a027983c5809e60f2602798660809e6072e0279842c809e60b96037e813bc2c4404ef01f7013bc1f8404ef024d013bc092c04ef0c0f013bc01c404ef019f013bc051c04ef027b013bc174404ef0cc7013bc047404ef0cc1013bc076c04ef01a9013bc002c04ef007f013bc255404ef03a5013bc08a404ef01af013bc14ec04ef002703514067e00ee019f80398067e1622019f80fb8067e06f2019f81bb8067e0866019f81268067e0b96019f81bf8067e0d22019f83578067e0e62019f83508067e0d62019f81d98067e0b72019f81cb8067e1342019f84a38067e0442019f80058067e1436019f85108067e145e019f80b08067e070e019f85f18067e0dfa019f82278067e0c92060880cdc1f840337037700cdc10cc0337039100cdc066c033f021d00cfc0174033f005900cfc017c033f0a0300cfc23bc033f0abd00cfc0e1c033f0ad300cfc0c9c033f019f013bc17b404ef0275013bc1a4404ef073106224067e049a019f86068067e03da019f85158067e054a019f827f8067e0b96069080cdc0e440337038f00cdc092c033702c500cdc303c0337035500cdc01bc033705bf00cdc197c033706e500cdc025c033706fd00cdc16f40337036d00cdc02640337037501b84025e00de0097832f8025e14be009780398025e0046009786108025e11f20097804b8066e0eb2019b82cf8066e000a0a66804cc0e3c0133024b004cc303c0133006f004cc197c013306e5004cc297c013305bf004cc01dc01330075004cc0e44013307e1004cc0ddc01330373004cc0b1401330231004cc3034013305cb004cc07d40133016f004cc1bf401330c05004cc252c01330b3b004cc09a401330359004cc286c0133009900cdc057c0337015b00cdc0ee4033703bb00cdc0b040337000900cdc146c033707ef00cdc335408250099812580266071e009980b7802660dfa009981b68026606e60099804c80ef202df007100b7c008c02df0c2100b7c1cdc0d1d009980fa802660bba0099821080266071e009981258026600de0099832f802660dca0099852f802660b7e0099803c8026600ee0099803a8026600e2009981c880266049a00998652802660dfa009986028026612960099859d8026604d200998228802660352009984e880266091e009981798026605e20099817b802660102009981148026612720099832c802660aae009981dd80266004e0099831c802660d46009981dc80266104a073c801fc0124007f0053001fc023c007f03ef001fc003c007f0433001fc00fc01330375004cc026402df014300b7c05bc0337005f00cdc30cc03370c2b00cdc0e1c03370a7f00cdc2b140f81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x33f00cdc0d04033706ef00cdc10c413ed00cd84ff80336015200cd811680336043200cd812680336049600cd8607803360d0200cd8024803360a0600cd850980336019a019b850d8066e0d82019b83468066e0aaa01dc8066c27fc019b07e10066c0ddc019b03730066c0934019b024b0066c303c019b03470066c061c019b03410066c32c4019b04310066c0e4c019b072d0066c0cbc019b01c3022940126015200498125801260d0200498116801261006004980f68012607260049845380126171e0049841480126016e0049805e80126195605b8801fc014c007f008f001fc0fbc007f05a5001fc0914007f000f001fc1f84007f0377001fc10cc007f0049001fc00fc019b019b0066c033404eb) (ReplayFast.packedGroup 2 0x7ce072201f3810c807ce0fc201f381bb807ce06e601f38126807ce199e01f38607807ce00d601f3836c807ce043601f381c9807ce03e602758281809d60336027584cc809d6061a02758184809d6061602758325809d613ee0275819b809d60396045a80cdc07cc0337034500cdc1f840337037700cdc0dcc0337024d00cdc333c0337))))
def a10 : List (Nat × Nat) := [(31,0x15501fa09904001c008203b0180074030011), (36,0xed66af32e87142c010107e83c4100061027808003a011), (75,0x5540a0833c09e04501f00f0076030010007c03a011), (76,0x32e955038a14107e83c418009e04c818008203e01d80c003a011), (102,0x3b59abccba1c50b003f41e20cf04c82000e006102080c403a011), (183,0x1ac4aa8141027811407c03c01d808003e01d), (205,0xe283f41f20f106a82e0082031), (207,0x1dacd5e65e32e955038a14107e83c41c00c104f018009c03e01d808003a011), (249,0x76b0e285001fa0f106002000c204101f00f0062011), (302,0x65d0e284001fe0fd078830417c0b705782640c0036), (308,0x47017408002f816c08203e01d80c003e01d), (315,0x702357955038a141040010407c03b018007c03a011), (316,0x4001fe0e406f035016e0af)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd380658034e10de00d3801b80e4a009b09ff0026c02a4009b05ed0026c1d4c009b00430026c0114009b07e10026c0ddc009b02c50026c333c009b0c0f0026c1cc4009b06a10026c15dc009b02750026c0364009b086f0026c1b64009b08d70026c097c009b02630026c265c0725002180228008600c20021813f800860086002184ff800860fc2002181bb8008606e60021821980086049a0021812580086058a0021866780086181e00218069800860502002181ba80086051200218195800861556002184f78008613fa00218127800860516002182e58008602a2002180bb80086082e002181c380086077e002184368008605660021801680086009a0021802b8008609be0021839b800860afa0021808d80086004206508145c27fc051707e10145c0ddc051703730145c333c051702c50145c01140517027f0145c010c051702810145c0dd4051702890145c2aac051700190145c008c0517024b0145c09340517024f0145c019c051703ef0145c291c051705b30145c303c051706a10145c1adc051701bf0145c0e1c05170a6b0145c21b405170c210145c04ac0517016d0145c1614051700a301db406fe199e01bf84fe806fe0e6201bf84a7806fe0d5e01bf8348806fe03ee01bf819a806fe043201bf83f0806fe06ee01bf81b9806fe049a01bf80cb806fe13ee01bf8510806fe09a601bf8360806fe0d4a01bf819181aaa032f017700cbc253c032f01f700cbc268c032f09f300cbc065c037f0a8900dfc295c037f01bf04974028e0146028b84a280a2e0d72028b835080a2e0e62028b81f680a2e14b6028b8317816e2051303910144c0504051305cb014440a0604320281866780a0606e2028183fb80a06116a028183fd80a06065a0281818a80a06066e028180e580a0611b60281841180a0608ae0281849780a06186a028180df8117a04ff0219013fc1f8404ff0377013fc0dcc04ff0433013fc093404ff021d013fc017404ff08ef013fc2af404ff0065013fc1bf404ff0327013fc0e4404ff03b9013fc27ec182500d384ff8034e015200d381168034e00c200d383f08034e06ee00d381b98034e049a00d386678034e181e00d380668034e065600d385558034e13de00d380118034e019600d381b88034e149e00d384378034e171200d386558034e06ea00d3865780e4a00c300430030c27fc00c300450030c0fbc00c304330030c303c00c3027d0030c087400c300590030c017c00c300650030c018401a703870069c0e4401a708eb0069c09fc01a707530069c17b401a701230069c1a4401a707310069c034c05030c4501db4048e00ca012381c88048e06ea012386158048e06e20123809a8309a01a700a90069c06ec01a706910069c1abc01a707310069c1a8401a706b10069c265401a708470069c1efc01a709910069c15dc01a703a30069c0e4c01a701e90069c04ec01a702750069c120c01a704cb0069c034c024701230140c08fc050302070140c293c050305b90140c142c050302bd0140c1804050306530140c0ea40503013f01cc409fe11d6027f80dd809fe0432027f83f0809fe06ee027f8126809fe199e027f80f6809fe085e027f8423809fe10c6027f8561809fe11a2027f81df809fe0f7e0c36813ec010c04fb09ff013ec086404fb0245013ec093404fb024b013ec333c04fb027d013fc0cd404ff032b013fc050c04ff09ef013fc27f404ff024f013fc1e6c04ff0371013fc05d404ff0bdd013fc0e1c04ff0375013fc061404ff08e1013fc07dc04ff01f9013fc103404ff0281013fc1d4c04ff05ed013fc09fc051700370145c2514051706a10145c1ae4051708a30145c04bc0517039f013d409f613fe027d810c809f607de027d8126809f6058a027d8667809f60722027d813e80a2e018e028b814580aa60ea602a981db80aa6028a02a980dc80aa6054e02a981ba80aa606e202a983fb80aa6116a02a983fd80aa6065a02a9818a80aa6066e02a9846d80aa6104602a9849780aa6029602a9844e80aa609f202a983aa80aa6026607ae8153c162c054f09450153c0e04054f03910153c0914054f024d0153c303c054f06910153c1abc054f07310153c1a84054f06b90153c2fdc054f09f50153c07bc054f0c4f0153c158c054f03870153c0b0c054f05d30153c15e4054f07130153c04540d4d028b81c880a2e0086028b802280a2e0432028b866780a2e01f6028b814480a2e06ea028b81b880a2e0fee028b845a80a2e0ff6028b80eb80a2e065a028b818a80a2e066e028b80e580a2e11b6028b841180a2e08ae028b849780a2e186a028b846f80a2e07c2028b80df8121a051303910144c27fc051302190144c1f84051303770144c0dcc0513024d0144c303c051306910144c1abc051307310144c1a84051306b90144c3034051309990144c251c051303930144c0b0c0513006b0144c04b4051302870144c0e1c051301ed0144c134c0513098b039640a1e100e028784a280a1e07de028781db80a1e0b8e028781f680a1e14f20287825780a1e02260896813ec27fc04fb0219013ec092c04fb02c5013ec333c04fb0c0f013ec033404fb0753013ec17b404fb058b013ec251404fb039f013ec09f4050f03750143c0dc4050f07f70143c22d4050f07fb0143c0cb4050f03370143c236c050f09970143c0e4c050f00370143c03640db1027d8054809f60722027d8162809f6181e027d8348809f60e62027d8350809f60d72027d81d1809f60aee027d813a809f601a6027d806c809f6025e027d8035809f60db2027d815b809f60726027d8300809f60752027d813d809f6070e027d8432809f602fa0994813dc162c04f70945013dc1c4c0d0d027581a7809d6017a0275805c809d60b72027582bf82362019b03910066c010c019b00450066c0864019b02c50066c333c019b01f30066c0364019b00cd013ac0dd404eb0371013ac1fdc04eb08b5013ac1fec04eb032d013ac0c5404eb0337013ac072c04eb08db013ac115c04eb0823013ac30d404eb092f013ac06fc08bd) (ReplayFast.packedGroup 4 0x5780108015e0ea6005781f78015e009a005781db8015e058a005784ff8015e008a005780308015e04fe005782f68015e0722005783488015e1296005781538015e027a005783588015e0b46005783578015e049a005783988015e13ea0057835c8015e0d42005781bc8015e0b16005784a28015e073e005780218015e00820057810c8015e0fc2005781bb8015e00ae006b83d8801ae126e006b80358034e070e00d380f78034e167600d382478034e0d8200d381d08034e045200d3849c8034e035e00d3843b8034e031a00d3812f8034e04c600d384a68034e062a00d3819b8034e104600d3846e80f6200d702c50035c303c00d7027b0035c04b400d7012b0035c0f7400d7086d0035c1eb40df9005784ff8015e0bda005783588015e0b46005781bc8015e00820057810c8015e0866005781258015e058a005786078015e04ca005783be8015e0046005783048015e18420057802b801ae1976006b80358034e123a00d381098109a009b00210026c17b4009b07530026c0114009b00610026c09fc009b09ff0026c1f84009b03770026c0dcc009b0ccf0026c303c009b00a90026c034c009b03750026c1a84009b004d008dc15dc02370aab008dc21bc04e900d380228034e04fe00d384ff8034e043200d381258034e199e00d381b88034e0fee00d381b68034e116a00d383fd8034e0dfa00d381968034e066e00d3846d8034e132e))
def a11 : List (Nat × Nat) := [(16,0xed66af2aa07141fa0f104c82000e004101d80c403a011), (38,0xed66af2aa07141fa09904001c00c204101d80c403a011), (43,0x3b59abccba5540e283f418009904001c00bc04101d80c403a011), (48,0xed66af2aa07141fa09f04c82000e004101d80c403a011), (81,0xe066b032e871423e0e006702000fe07203001780a004f01f008802400e), (102,0x1dacd5e1c507e83c418009904001c00c204101f00c403a011), (145,0xcb81c507f82e813e04101f80c4058028), (203,0x3fc1fa0f1072035018a0c105802bc152084), (223,0x6b032e87141fe0fd0788304082031), (314,0x3811ac0cba1c50b002000c205e028008003a011), (317,0x7403811abc2fc0f004001fc0c805e02a013c07c03b), (318,0xed66af0e283f413e09904001c008203e01d80c403a011), (319,0xe2827813204101f80ec062028), (320,0x6340e283f41e209902080c4058028), (323,0x1abccba1c50bf03901c008003f81e40c806002a013c07c03b), (324,0x1dacd5e65d0e283f41e20c0040018008203e01e00ec062011), (339,0xed67023581abccba1c507e83c01c20de0600280132080027810407c03c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d0035c013400d701f70035c1f7400d7024d0035c092c00d702c50035c303c00d7006b0069c1bf401a700230069c034c01af024f006bc035c02070b2f0081c283c167100d783648035e003200d781258035e181e00d7854b8035e019600d781b08035e0da200d782db8035e011200d780158128201a7037d0069c0de401a703750069c0dc401a7036d0069c1f7401a70b110069c14fc01a705b70069c047401a70aed0597401ae06fa006b81bc801ae06ea006b81b8801ae06da006b8026801ae03ee006b8195801ae066a006b83ee801ae049a006b8125801ae058a006b8607801ae0416006b857a801ae0286006b8127801ae02d6006b829b801ae00d600d385978034e141e0b388035c006c00d706c90035c0df400d703790035c0dd400d703710035c0db400d70c9d0035c250c00d706bb0035c1a4c00d7055b0035c161c00d704210035c2cdc00d702c50035c303c00d70a970035c16dc00d7006b0069c19fc01a703ab0069c0fac01a708790069c29bc01a702c10069c000c1101006b800d801ae0496006b8126801ae049e006b8668801ae14ca006b82c3801ae0842006b859b801ae0aa6006b83ee801ae181e006b8584801ae0d16006b811c801ae0206006b8083801ae020a006b82fc801ae1446006b84eb801ae1036006b83bc801ae01ae0b88802bc0cac00af000f002bc161c00af0421002bc2cdc00af07dd002bc1f8400af0377002bc0dcc00af036f002bc10cc00af09dd002bc163c00af0899002bc163400af036d002bc1ecc00af0371002bc0dac00af0375002bc225400af00570035c017400d70c2d0035c293400d7016b03794015e0842005781b68015e06e2005781ba8015e0d42005781f78015e0fc2005781bb8015e06e6005781b78015e181e0057802b801ae0de6006b8030801ae0032006b8369801ae10fe006b8304801ae0b72006b8015801ae0cd2006b839d829ca00c303790030c108400c30b110030c0ecc00c305b90030c270400c30aed01db4015e06da005781b88015e06ea005781958015e0fc2005781bb8015e06e6005781628015e181e0057857a8015e02860057835b8015e02d6005781de8015e0036005781f58015e10f2005785398015e0582005785b88015e00de006c8029c22f400a708bf0029c27ac00a7037d0029c246400a703790029c1ecc00a703750029c0dac00a703710029c0db40df1004d81c8801360b0e004d821080136166e004d83ee801360866004d860780136009a005381ba8014e06e2005381b68014e13ba005382ae8014e00a60057810e8015e14060057862a8015e1866005786158015e12660057807d8015e0f7e0057809d8015e184a005785978015e12ba0057823e8015e02b6005782a08015e040e0057862c8015e0a86005780388015e00de005780048015e13b6005783518015e017a05b68029c013400a703750029c0dc400a7036d0029c327400a709430029c277400a70cd70029c334400a70a650029c0e4400a7038f0029c161c00a704210029c2cdc00a704330029c0b1400a702090029c333c00a70c0f0029c0d5400a7006f0029c01f400a70b6d0029c090c00a70053002bc2cbc00af00fb002bc18cc00af0b1702a24014e0486005386078014e06aa0053803e8014e00de005380388014e071e005383648014e0d76005382ad8014e0722005382198014e058a005380298015e0cfe005780628015e01860057804d8015e0756005782d48015e152e0057824e8015e155e005783708015e0a8a005780ff8015e0452005781808015e0b26039a8029c303c00a703550029c036400a7007d0029c01bc00a7038f0029c1b2400a706bb0029c10cc00a7024b0029c0b1400a704eb0029c297400a702290029c02f400a700b90029c151400a705b70029c072400a70ae70029c15fc00a700890029c150c00a705a90029c124c00a703370029c245c00a706e10029c07fc00a703230029c084c08b1004d81c880136071e004d82c3801360842004d859b801360fc2004d81bb8013606e6004d81b7801360866004d816280136181e004d81bc801360d5e004d8350801360d6e004d81be8013607de004d84ee801360b1e004d82c68013606da004d83d98013606d6004d80268014e043a0053802e8014e185a005383798014e0f620053807d8014e12ba005381db8014e0772005382bb8014e05820053813a8014e01b200688026c0de4009b037d0026c0fbc009b04210026c1a84009b03910026c0e3c009b07e10026c0ddc009b03730026c0dbc009b0c0f0026c0d54009b00730026c00fc009b03b70026c03ec009b06f30026c0064009b06d30304400fe181e003f81aa800fe01b2003f81bc800fe06fa003f81c7800fe0842003f835b800fe0496003f860e809d20043000f0010c1f84004303770010c0dcc00430ccf0010c303c0043008f0010c0fbc004300530010c00fc004302190010c0114004309ff0010c01840043027f0010c0084009b07530026c17b4009b058b0026c2514009b039f0026c013400af03b7002bc015c00d703350035c0cac00d70aab0035c27bc00d709fd0035c07e400d701470035c0dc400d701850035c0dd400d701770035c1a8400d706b90035c0e1c00d70ca30035c09ec00d7012b04364015e0432005781268015e199e005781c88015e00ae006b81ba801ae06e2006b83fb801ae116a006b83fd801ae065a006b818a801ae066e006b846d801ae1046006b8497801ae113a006b80a5801ae09f2006b83aa801ae026607ae802bc0e4400af0021002bc1d4c00af03ef002bc013400af03b7002bc17b400af0061002bc010c00af09ff002bc011400af0219002bc169400af07e1002bc0ddc00af0433002bc093400af0ccf002bc1a4400af06af002bc1cc400af06a1002bc252c00af09f5002bc015c00d706d30035c15e400d708d70035c097c00d702630035c0e1c00d70ad30035c1ec400d7032d0035c0c5400d703370035c208c00d707c50035c07bc00d7092f0035c256400d70b3b0035c227400d704f90035c1ee411a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b81bc801ae0722006b81c7801ae0fc2006b81bb801ae06e6006b8607801ae0dca006b841f801ae16e2006b81d0801ae0776006b81dc801ae02c60a12802bc18c400af0379002bc10cc00af09e7002bc327400af0b6d002bc1be400af0731002bc1ae400af0945002bc0dac00af03ad002bc1ecc00af029d002bc0a8400af0a35002bc2abc00af06e1002bc144400af01ff002bc08a400af0301002bc0e8400af059301ce401360042004d8007801360866004d802980136009a0057819a8015e03ee0057802b801ae06fa006b82ae801ae06f2006b81ba801ae06e2006b81b6801ae00d600d3802e8034e140600d386198034e185600d383e082ae200d7037d0035c0de400d703750035c0dc400d7) (ReplayFast.packedGroup 2 0x1a7036d0069c0de401a70c0f0069c0d5401a7006f0069c0e4401a7038f0069c1f8401a703770069c0dcc01a7024d0069c092c01a706910069c1abc01a7041d0069c01ac01a7001b0069c026c01a703bd0069c13ac01a700bd0069c16e401a703a10069c2b9c01a701c90069c264c0775))))
def a12 : List (Nat × Nat) := [(16,0xaa80fd04c82000e004101d8074030011), (31,0x1c08cba1c506002000c204101f00c003a011), (38,0x1da81fa09904001c008203b0180074030011), (41,0x3b515541e0070), (43,0xe0665d2e8155438a13a08e03c419e03e01e00ec04001d), (48,0x3811bb4cba1c5080035018209902700f803a011), (53,0x3581974ba21c508804001fa0f107203000a0041018007402200e), (105,0x6b032e974438a10007e83c41c80c004001840a004101f00c003a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18b837f8062e024e018b80928062e0182018b83728062e013a018b80c580636013604ae80c5c04540317011300c5c15640317074701db40306058a00c1803e80306086600c181be8030606f200c181ba8030606e200c181b68030616da00c1809280306024e00c181218030619a200c18362803060f2200c1835d8030600e200c181c880306071e00c1812280306181e00c182a2803060b6e00c180af80306031600c1837c8030606d600c183d980306153e00c18557803060dc200c1827780306018203fa80c5c18c40317073900c5c0edc0317020700c5c1b74074d015f83648057e00f2015f80378057e181e015f800d8057e16f2015f83ff8057e093a015f841f8057e0ede015f812a8057e0426015f80ff8057e0e0e015f819b8057e062a04588064c0df4019303790064c0dd40193038f0064c1b2401930c0f0064c0d54019300710064c0e44019302c50064c057c019301630064c2abc019304eb0064c2de4019300c900c5c14dc0317038700c5c05fc115d016381148058e017a0163822a8058e0392054480afc0e3c02bf06c900afc303c02bf035500afc036402bf080300afc07b402bf039300afc0e1c02bf00c900afc13ac02bf083b00afc02f40b6d014b81c88052e071e014b83f08052e06ee014b82198052e049a014b81258052e199e014b810e8052e00b2014b802f8052e070e014b80e98052e03da014b80a58057e027a015f80db8057e0376015f849f8057e0332015f82338057e11de015f85618057e0626015f80c58057e030e015f819f8057e12ba0ab080a5c0874029707e100a5c0ddc02970c3300a5c0efc0297000300a5c0db413cd013d8231804f603c6013d8232804f6049a013d8125804f610c6013d80f0804f6031609308001c1a4400070731042340006001e000181c780006009a00018010800060fc2000181bb8000606e6000181b78000608660001812580006058a000186078000606aa000180388000600de000180398000600ee0001803e80006000600018000804f6020a013d8095804f60236013d81ba804f606e2013d81b6804f614ca013d864e804f619a2013d866b804f60dfa013d8011804f60032013d839b804f61216013d81a9804f60c12013d839c804f60d9a013d816e80f4a02370391008dc068402370209008dc046c0205012b82ec804ae0bb6012b83d9804ae06d6012b8379804ae0032012b839b804ae0d1e0608808dc0db4023701f5008dc0e440237038f008dc1f8402370377008dc0dcc0237036f008dc0b1402370c0f008dc1a4402370731008dc1adc0237094b008dc01ac02370b3b008dc006c02370019008dc2f1c023706c1008dc0ef40237000b008dc286c02370a35008dc056c023707b3008dc1c340237036b008dc24440de5010583848041600320105839b829a2020703910081c3034020703790081c0e3c02070ccf0081c303c020709e70081c2c5c02070b330081c1a44020703a10081c07d40207094b059d40006181e000181aa8000600e6000181c78000604960001811680006015200018390800060002010381ba8040e06e2010381b68040e0dfa0103800c829a200070c0f0001c0d540007007d0001c01c40007000f0001c0e440007038f0001c0134000700210001c10cc0007024b0001c0b14000700fb0001c000c020703750081c0dc40207036d0081c299402070c9d0081c334402070cd70081c2db402070b330081c090c020700b50081c040c020b06310082c1be4020b036b0082c1ecc020b0a9f0082c2abc020b05430082c08a4020b01cb022a4040e0152010386078040e06aa0103806c8040e183a010386548040e09d60103852e8040e0726010381148040e044e010381a28040e065e010382358040e12b6010380e381152016b024b005ac0e3c016b00a9005ac303c016b0721005ac090c016b0355005ac0364016b007d005ac01c4016b0433005ac0b14016b0803005ac0744016b01ed005ac0e4c016b0387005ac229c016b0b8f005ac32a4016b00b50081c049c020702290081c18c4020703d30081c2a7c02070a350081c1b84020705430081c07fc020702130081c0cdc020704590081c0c8c0a4d000380078000e07220003807d8000e181e000381aa8000e025a000380908000e00ee0003803a8000e00de000380388000e07de000381c78000e009a000380108000e0fc2000381bb8000e06e6000381258000e058a000385388000e0002000386068000e1666000381db8000e018e000383188000e0d22000383988000e0d420003835c8000e0d62000384a38000e01ae000380358000e0036000380088000e002a000383e48000e0006010381108040e0692010380058040e0d820103851a8040e09260103850d8040e078a010380af8040e02b60103825f8040e0f8e010383c38040e05820103832c8040e19720103811b8040e01260103815e8040e08ee010383518040e0466010380e08040e004e0103831680e4a000707310001c251c00070c0d0001c0de4000707e10001c0ddc000703730001c16e4000703a10001c0724000704cd0001c2fec000709930001c08cc000707070001c1e1c000702c10001c000c096d00d784018035e03da00d781c98035e050e06fe8000c0e3c00030a710000c303c000303550000c03640003007d0000c01dc0003006f0000c01c4000303910000c0914000307e10000c0ddc000303730000c0dbc0003024b0000c0b14000302090000c01240003003f0000c1c84000306310000c1bdc000300570000c034c000305d90000c1a3400030c430000c17cc000300d70000c089c000304eb0000c32ac0003031d0000c0c7c000303370000c02f4000306ef0000c0eec00030ad50000c1e1c0003074b0000c1964000309c90000c146c000305910000c0004020702f30081c0f34098500d383988034a01af024b006bc303c01af0721006bc0d5401af00d9006bc0e3c01af024d006bc310c01af05f3006bc089c01af04eb006bc32ac01af0229006bc0d1401af032f006bc1f7c01af046b006bc0d0c1565) (ReplayFast.packedGroup 3 0x3910060c1acc018309470060c1b14018300770060c01bc018300710060c03ec018309330060c03240183018b0060c056c018305450060c0304031b038700c6c22bc031b095305ba4056e06fa015b81bc8056e06ea015b81b88056e06da015b83628056e0d66015b81c88056e071e015b81108056e0016015b83728056e1596015b851a8056e0036015b850d8056e0f66015b829b8056e02b6018d81b5806360f8e018d848881be2018305450060c07240181018b81628062e181e018b81aa8062e00fa018b82198062e06fa018b81bc8062e06ea018b81b88062e06da018b85b68062e193a018b835d8062e0ab6018b80968062e00de018b81c88062e071e018b84018062e03a2018b80f68062e0726))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc181bc8030606ea00c181b88030606da00c1853280306193a00c1866880306018200c9837e80326004600c9800c80326121600c981a9803260c1200c9839c803260d9a00c9816e80f4a018302c50060c303c018302090060c052c018303550060c01f4018304330060c0df4018303790060c0dd4018303710060c0db401830b6d0060c090c0183) (ReplayFast.packedGroup 1 0x1800780006071e000180268000600420001821980006058a0001810480006181e000180a58000606aa000180008030600e600c1803e8030606fa00c18349803060d76))))
def a13 : List (Nat × Nat) := [(0,0x7e83c418009904001c008203b0180074030011), (1,0x358197438a10007f83f419e0be), (90,0xed66af2fc07142020fd078838018008003d81c80c204101f00ec06001d008802800c004), (105,0x3581974ba21c508003f41e20c004001840a004101f00c003a011), (107,0x1dacd5e65d2aa87142fc10107e83c41c80e004001900c005402780f8076011), (129,0x1abccba5d02aa87142200fd078830013c09c04c8180082030), (130,0xd5e55508f04701c009e030013c08a03e01d808003a011), (141,0x1ac0d5e65d2aa871425811c08803f41e20e1060027813206002080c003a011), (149,0x6b12e9155423c11c04f013c08a03e01d808003a011), (158,0xe284001fe0fd077037817c0b7), (165,0x1dacaaa1c507e83c418009c04c810407e03b), (175,0x6ae2aa87142820fd07603800fe060027812408203e01800bc03a011), (177,0x35704001fa0fa07881840ba01d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb81b68032e06e200cb81ba8032e06f200cb83f08032e06ee00cb81b98032e06de00cb82198032e049600cb81628032e181e00cb80388032e00e600cb803e8032e01b200cb80958032e052600cb83188032e0de600cb81b58032e0f6600cb854f8032e146a00cb83708032e077600cb81098032e02ca091c8054c0db4015301f70054c0cac015303350054c1f84015303770054c0dcc015302c50054c303c015301430054c02a40197006d0065c0afc019702c10065c0efc019703b90065c05c40197016700c2402a60fc200a981bb802a606da00a980fb802a6066a00a98195802a6028600a980b5802a6077a00a9800d802a606e200a981ba802a6015200cb81b98032e049a00cb86078032e00de00cb806c8032e107e00cb81dd8032e14e600cb80b28032e16e200cb83cd8032e156a03868042c003c010b024d0042c0cac010b00c30042c02140df900c380548030e058a00c386078030e004600c3800c8030e019600c383688030e00e600c3806a8030e0e2200c385c480e4a010b09e70042c07dc010b032b0042c0cd4010b02450042c003c010b07e10042c0ddc010b024d0042c0b14010b0c0f0042c050c010b016b0042c02140187006d0061c1c44018701790061c0e4c018703750061c2cfc018706910061c1abc018707310061c2b9401870b410061c268c01870add05c6402160152008580fb80216066a00858122802160866008581268021604960085816280216181e008580388021600fa0085806c8021616da008581498021604860085831880216116e0085845c802160df20085801c8021606d600858123802160f66008585c780216153e0085811480216017a0085821d802160e8a008580e58094a00270b110009c2bb4002700130042c076c010b0a870042c0dd4010b03510042c0dc4010b05350042c0db4010b09e701d94004e15da001385888004e15ea001380fb8004e066a001383f08004e06ee001381b98004e06de001381268004e0496001381628004e181e001380608004e00e2001380398004e010a001381b68004e06e2001381ba8004e0b72001382ec8004e0bb6001383d98004e06d6001383798004e11760013860d8004e0e6e0013800b8004e001a001380098030e077a00c381e18030e03ae00c380b08030e058e00c3824f8030e0a0600c380ee8030e030e0a388042c2bb4010b0b110042c30bc010b0af50042c279c010b06fd0042c16e4010b0375004240306049a00c186078030600da00c1838880306058200c181c980306161e074a8042c0dc4010b00230042c10cc010b024d0042c01c4010b00730042c01f4010b07390042c2db4010b06f90042c090c010b036b0042c22dc010b08b90042c1ecc010b029f0042c2794010b0a9f0042c20cc010b05370042c150c010b0bfd01c340006009a0001801080006001e000183f08000606ee0001821980006058a0001860780006071e000181c8800060002008585b38021616de0085804280306043a00c1802e8030600b200c1802d8030600be00c18407803060f9600c181c380306126600c183df80306132200c180ec80306028a00c1809d80306101a00c1823e80306018200c381be8030e0d6600c3835d8030e115e00c381bc8030e132a00c380f48030e06ea00c386198030e103200c382418030e06e200c381618030e047e00c380ef8030e03c200c381b68030e00d200c384978030e126200c3864e8030e01b200c380908030e046a00c3809f8030e128a00c383d78030e073e00c3867c8030e16d200c3841d8030e135e067e8060c0e3c018300a90060c17b4018307530060c1f84018303770060c0b1401830c0f0060c31bc0183036d0060c0dc4018303bf0060c0dd40183013d0060c1a84018301eb0060c15dc018308190060c09d4018302c30060c036400d1008581c880216071e0085816280216181e008581aa8021600e60085803e802160242008580608021606fa00858349802160d76008581bc8021606ea008581b88021606da0085853280216193a0085866880216128a008581cf8021601860085840680216010a00df84078037e004600df800c8037e121600df81a98037e0c1200df83668037e05ba05a88042c2d9c010b06b30042c2dbc010b024d0042c27d4010b037d0042c0de4010b03750042c0dc4010b036d0042c3274010b09450042c0e7c010b04330042c2db4010b02430042c156c010b02450042c24cc010b08910042c0514010b0b690042c2b2c010b0c4f0042c158c010b07ed0042c089c010b01a70042c0e1c010b09310042c0494010b06dd0042c081c010b07390042c1be4010b036b0042c1ecc010b09190042c165c010b04230042c021401bf00df0089c044c02b7079f03364030e058a00c386078030e06aa00c3803e8030e086600c381be8030e06f200c381ba8030e06e200c381b68030e16da00c381218030e19a200c3864e8030e14ca00c381c78030e0d9200c380378030e072200c381268030e049600c380628030e0a8a00c382db8030e0186015b840c8056e068a015b80ad8062e086e018b819b8062e0a86018b841f8062e01360ae680adc07ac019100c5860780316152e00c5805e80316013604ea8061c25140187039f0061c1b24018706bb0061c10cc018702c50061c303c018705450061c16dc018703510061c2c24018700c50061c030c02b7009b00adc16bc02b7049d00adc20fc02b7076f00adc095c02b706e100adc07fc02b7025100adc0cdc02b701cf00adc084c02b70315022c40326045a00c981be8032606f200c981ba8032606e200c981c7803260d9200c9835d80326181e00c981aa80326049600c9845180326091a00c9827580326068a00c9811480326017a00c982a2803260b6e00c98573803260a8600c9819b8245a01830c0f0060c0d54018300730060c2dbc018305ed0060c1d4c018303910060c0e3c018302c50060c31bc0183036d0060c0dc4018303750060c00fc018306a10060c20340183094b0060c0a9c018301450060c203c018300190060c1b4c0c11) (ReplayFast.packedGroup 3 0x6ed01a54021615ea008580fb8021608660085812680216058a0085866780216181e008584f3802160dfa008585998021600460085809480216145a008580a38021600e20085827280216106e008580368021604860085808e80216058600858319802160726008585a18282a002700010009c07dc0027032b0009c0cd40027004d0009c00840027000f0009c1f84002703770009c0dcc0027024d0009c0b14002702090009c303c0027022d0009c004c010b00c30042c02140153036d0054c02a4019700cb006fc01b401bf0711006fc0afc01bf02c1006fc0e4c01bf03bf006fc0ee401bf0345006fc2d3401bf09cb006fc059c01bf07f9006fc070c01bf09bb006fc29d401bf091b006fc201408f1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa98588802a603ee00a9819a802a606ee00a98126802a6041200a98606802a6015200cb808e8032e0b9600cb853a8032e06fe00cb83578032e0b7200cb84a38032e134200cb81cb8032e001600cb850d8032e144a00cb80b082f8a015301f70054c09340153024b0054c0d1c015301890054c061c0153033f0054c0d0401530a2f0054c2f240153) (ReplayFast.packedGroup 0 0x2a606da00a981b8802a606ea))))
def a14 : List (Nat × Nat) := [(0,0x3f418009904001c008203b0180074030011), (9,0xd5e0fd0788264100070030810407c03b0180074030011), (66,0x1dacd5e5d02aa87141fa0f10608264100070030013808203e01d80c003a011), (84,0x3579978ba25550e284b01fa0f10678304174099030013803a011), (96,0x1dacaaa1c50a003c419e0c1040018409804802080f8078030), (97,0x1dac1fa0c506082e0100061027810407c03b018007c03a011), (98,0x678300100061028013c09a04101f00c003a011), (100,0x35707142020fe07e83e81e00c004001c00c204101f00c003a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4370089c0c94022703450089c2864022708190089c07f4022700b70089c23940227086905374037e0d7600df81228037e058a00df86078037e03f200df80f88037e081a00df84068037e114600df83888037e161200df806c8037e0b6e00df805e80d3a0153024b0054c0934015300850054c093c015305ed0054c1d4c015307e10054c0ddc015303730054c0b1401530c0f0054c31bc0153036d0054c0dc4015303750054c1a84015306b90054c02a401bf00df0089c203402270113008ac203c022b0019008ac1b4c022b087f008ac1824022b05b9008ac00ac022b0669008ac1cec14e5011380a38044e0bda011386378044e06da011381b88044e06ea011383508044e0ea6011381c08044e16de0113819a8044e049a011386678044e181e011380c98044e137e011385b08044e1032011381618044e00da011380908044e02260115822e8045603220115835e80456174209388089c06cc022705ff0089c0654022709bd0089c089c022705d30089c1a740227048b0089c24c40227023d0089c078c022704c70089c0454070d00df86378037e06da00df80428037e16de00df85b38037e0ea600df81958037e048a00df83f08037e06ee00df81b98037e049a00df81628037e181e00df81498037e018600df806c8037e101e00df80368037e0e2200df815f8037e058200df85728037e15d603b88054c1d4c0153058b0054c25140153039f0054c0914015301f90054c290c0153040d0054c2034015305c70054c09ec0153012f000f4021616de0085858880216010a00a981be802a60a7e00a982db802a60a6a00a98576802a6101a00a980fc825da010b0b110042c2dbc010b05ed0042c1d4c010b03ef0042c31bc010b036d0042c0dc4010b03750042c0184010b05b90042c07e4010b0aed04064004e0002001381958004e066a001380268004e001e001383f08004e06ee001382198004e049a001380fb8004e00260085810e8021600b20085802f8021604ce008581c38021611de0085855e80216158a008580b08021602a2008580ea80216198a0085809e80216054a008585298021606760085819e80f6a002700010009c07dc002703350009c0134002700210009c09140027000f0009c10cc0027024d0009c092c002702c50009c303c002700130042c0df4010b06930042c1aec010b03790042c0dd4010b03710042c0db4010b0a650042c3274010b0cd10042c02140153024f0054c1b24015300a9006fc1bf401bf08f7006fc008c01bf00cb006fc01b401bf02b7006fc0b0401bf061f006fc002414dd00cb80118032e00e600cb803e8032e121600cb81a98032e0d9a00cb83048032e0e7200cb816e80f4a015306c90054c0df4015303790054c0dd4015303710054c1b14015306b30054c0cac015302c50054c303c015301430054c05ac015301790054c00e4015305370054c01b4015301070054c006c0153006f0054c21e4015306e50054c29bc0153066302db4021606fa008581bc802160aba00858362802160d66008580fb80216049a008581048021615ea00858588802160a7e008582db802160a6a008584a380216083a00858005802161436008585128021602c20a8c8009c0004002701f70009c0cac002703350009c0134002700210009c003c002707e10009c0ddc002703730009c0934002702c50009c303c002700130042c0214015300a90065c0db4019700cb006fc01b401bf02bf006fc0b0c01bf02c1006fc0efc01bf0393006fc0ee401bf0345006fc1bbc01bf0b7b006fc2d3401bf01ab006fc258401bf0bc9006fc06c4156500cb81b68032e06e200cb81ba8032e06f200cb81258032e049a00cb81278032e03ee00cb83f08032e06ee00cb81b98032e06de00cb86078032e00e200cb80378032e00e600cb80658037e020a00df80958037e028e00df85078037e0d2200df83608037e074200df856f8037e034a00df80d48037e001600df82398037e0ae600df84a48037e03fa05008065c02940197006f0065c0db4019703710065c0dd40197024b0065c09340197024f0065c07dc0197032b0065c0cd4019707e10065c0ddc019703730065c082401970c0f0065c050c0197016b0065c0ef40197001b0065c1b94019700cb006fc283c01bf0193006fc2d5c01bf0223006fc2f0c01bf083f006fc1dbc14e500cb800d8032e138600cb81f78032e03ee00cb819a8032e048a00cb81db8032e0b9600cb84038032e14ea00cb85388032e0d4200cb835c8032e0b7200cb84a28032e007200cb82e38032e0e320a5a8054c003c0153024b0054c09340153024f0054c07dc0153032b0054c0b1401530ccf0054c303c01530b330054c051c01530a0f0054c02a40197006d0065c0b0c019703930065c0d14019707950065c2cd4019701ab0065c107c019704fb0065c1bbc0dd500a9866b802a619a200a9864e802a614ca00a984f3802a6001e00a98125802a6049a00a98127802a603ee00a9819a802a6086600a98162802a6181e00a98038802a600e600a9803d802a600fa00a985b6802a6048600a9845b802a6117200a980548032e0dfa00cb80118032e003200cb839b8032e121600cb81a98032e0e7200cb83668032e0c1200cb816e80f4a015301f70054c283c015301470054c0cac015303350054c09140153024d0054c333c0153020b0054c2d5c01530b530054c1b04015303390054c0dd401530b7f0054c1484015301790054c2ae4015302050054c232415a1008580fb802160fc2008581bb8021606e60085812680216058a0085860780216010a00a981b6802a606e200a981ba802a6015200cb80368032e058600cb81608032e072600cb81dc8032e068a00cb85878032e16f60cc08054c0db4015303710054c0dd4015303790054c2bd4015303770054c0dcc0153036f0054c10cc015300710054c01dc015300a90065c28ec019703b30065c3304019701db0065c1764019705db0065c172c019701a50065c06a4019707b30065c051c019709550065c0dac019702290065c22b40de5) (ReplayFast.packedGroup 3 0x3710089c0db402270b6f0089c2d9c0227032b0089c09140227024d0089c0b1402270c0f0089c030c0227080f0089c1f4c02270113008ac01b4022b0711008ac0afc022b02c1008ac2b94022b0539008ac1504022b017105744044e06fa011381bc8044e06ea011381b88044e06da0113864e8044e128a011381cf8044e19a2011385328044e010a011383648044e0d76011383498044e0866011381628044e181e011380388044e00fa0113806c8044e16da011381218044e02260115800580456017a011583ad80456146a01158267816a20227006f0089c08b40227037d0089c0de4022703750089c0dc402270b6f0089c0cac022703350089c093402270c0f0089c1514022705b70089c0d440227))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12580428049608660125803e8049616da0125812180496024a01298407804a611ee00ca8092c051c024b024d0092c064c024b09bf0092c0454024b0acb0092c0644024b06bd0092c2e841271011580ca81a720227000f0089c00840227004d0089c0004022700130089c0214022700a90089c1b24022700df0089c0df4022703790089c0dd40227) (ReplayFast.packedGroup 1 0x12581be8049606f2012581ba8049606e2012581b68049619a20125864e8049614ca0125835d804960d26))))
def a15 : List (Nat × Nat) := [(9,0x3f41e209904001c008203b0180074030011), (66,0x155438a0fd078030413207002700f803a011), (84,0x3b59abcaaa1c507e83c018209904001c008203e01d80c003a011), (101,0xa082e80e405402780f807803b010007c03a011007002800c004), (111,0x3b59ab8aaa1c508083f41e00c104001c00a004f02080f806001d), (137,0x7e8264100070030810407c03b0180074030011), (138,0x4001fa0fa070834419a0c5), (146,0xd5c5550e285042000fd078038419c0c104c81c007c03c01d808003a011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9817c8179200cb05870032c277400cb003f0032c0db400cb037501b84011600020045800780116071e00458055801160722004580238011608660045812580116058a0045860780116011e004581f78011600ca0045810e8011600be0045805480116008a00cf80348033e043600cf81618033e010a00cf80508033e0b0e00cf81db8033e019a00cf85018033e186600cf80a282602019b05870066c1084019b03ef0066c1694019b038f0066c02ac019b03910066c011c019b02310066c1cc4019b06b90066c1a44019b010b0066c16d4019b0c450066c12a4019b081b0066c08cc019b01ab02af4011600ca0045802f8011600b60045810e80116071e0045805580116072200458023801160fc2004581bb80116086600458126801160496004586078011600de00458088801160b3e004582df801160cbe004583728011609420045841f80116114a004580ff80116000a0045839e8011603fa004580fd80116008a00cd81ba80336046200cd8210803360bba00cd82e5803360b0e00cd81ff80336070e00cd825380336036e00cd80f780336046e00cd80268033611de00cd855e8033603b2013c8054c01940153005b0054c0e3c015300ab0054c0e44015300470054c10cc0153024d0054c092c015302c50054c303c015300070054c01a40153021b0054c0b04015300850054c0284015305870054c0924015303750054c30cc01530c2b0054c0dc4015305410054c150c01530315003340286058600a1810d8028600be00a1802c80286043a00a183f08028606ee00a1821980286049a00a181c380286072600a180f580286068a00a18046802860d5a00a184ac80286157a00a181df80286171a00a180ec80286026a00a182a1802860f6a00a1819b817ba011b04f50046c30e40f750085816280216181e008580048021600da008582cf802160b46008580148021600760085828680216009e06428036c002400db02b70036c0ad400db02c50036c303c00db083f0036c187c00db003b0036c013c0971006786038019e02ae04f68003c0e3c000f00ab0003c0e44000f00470003c0934000f024b0003c303c000f006f0003c0294000f00d90003c0444000f0b950003c167c000f05bf0003c197c000f04a10003c1a04000f08a50003c0014000f00070033c002400cf073d0033c0b1c00cf01fb0033c0a6400cf008d0033c011400cf03750033c08c400cf02490033c177400cf05f30033c0ffc00cf0ce30033c028400cf04a70033c02e400cf02ff023f40196071e0065805580196072200658023801960fc2006581bb8019606e6006581268019604960065816280196181e006581aa80196012e006580378019600f200658088801960b3e006582df801960cbe00658372801960942006584528019603fe006580028019600120065839e8019616b2006580fe801960b92006580fd801960086006580228019606ea0065811880196008200658210801960bba006582e58019607fe0065825480196094e0065811980196046e00658026801960dfa006581b6801960772006581dd80196077a006581968019602ae06a88026c0934009b024b0026c0514009b01b90026c2e84009b09390026c15d4009b03970026c151c009b01890026c0674009b06e3049840116181e00458037801160942004582e48011606e2004582a0801160a8600458196801160a6e0045860380116146205388021c040409810041860780106071e00418055801060496004180238010606aa00418037801060b3e00418003801060b7e0041808880106114a0041832f801060dca0041806c801060d020041816380106011a004181168010609420041839e8010605320041800280106014a0041811880106174600418591801060bba004183d38010607fe00418671801060142004182538010601720041817f811fa00430c0f0010c02ac0043024b0010c011c0043059f0010c00140043065f0010c1284004305c90010c07f4004300090010c001c004308a50010c0a3c004305870010c16d400430aa90010c10840043073f0010c12a4004302310010c08cc004303750010c0dc4004305370010c1504004305430010c0cb400430157035440006001e000183f08000606ee000181b98000608660001812680006058a0001866780006181e00018010800060002004180228010613fe0041802180106034600418020801360656004d80328013613de004d80338013614e6004d81b88013618de004d84f38013614ca004d864e8013619a2004d866b8013613ba004d81ba80136037e004d813e801360d6e004d835080136070e004d855580136019e004d8011801360032004d8436801360196004d806a8013602da004d859980136149e004d85c480136196603928020c068c008300430020c0104009b02190026c1f84009b03770026c0dcc009b0ccf0026c0e44009b004d0036c2d9c00db0bdb0036c1f2c00db0c6f0036c0cb400db03bb0036c0cdc00db08db0036c0c5400db08230036c24bc00db089d0036c13e400db013303d7401360722004d80d1801360086004d8022801360082004d810c801360fc2004d81bb801360412004d81408013606ea004d8009801360296004d802180136008a004d81408013606ea004d80d180136058a004d806680a22002703730009c0934002705870009c1f74002709dd0009c10840027036d0009c0ee4002703bb0009c2cdc002706af0009c0ef4002703150009c072c002708230009c1074002703df049740006004200018007800060fc2000181bb80006009a000180008004e0026006d85b3801b616de006d80368021600ba0085802d8021600be00858407802160f96008581c3802160286008583e08271a00db000f0036c008400db00130036c2dbc00db0b670036c000400db004d0036c093400db024b0036c0b1400db0ccf0036c303c00db00850036c093c00db00a90036c1acc00db06c90036c037c00db01130036c203400db01470036c049400db006d0094c0b0c025308190094c2d841661) (ReplayFast.packedGroup 3 0xc0f006fc1cc401bf0691006fc16e401bf03a1006fc033c01bf0937006fc24cc01bf0c6b006fc022401bf0953044f40356026a00d580378035600f200d5808880356015200d580968035601b200d5805580356049600d586078035602f600d5809b8035611e600d5806780356188600d582f9803560afa00d583a780356044e00d5816c803560ae200d5828280e1a019f00470067c092c019f01110067c2294019f006f0067c02ac019f07e10067c0ddc019f0c0f0067c1cc4019f06af0067c16e4019f0b710067c2694019f084b0067c19e4019f0c9d0067c03dc0e8d00a98023802a6049600a98452802a6015600a9811d802a6181e00a9800d802a6182a00a98260802a60c0a00a9826d802a60d6a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf81df8037e056600df815f8037e071e00df80558037e181e00df80238037e0f2e00df801f8037e049600df83908037e072200df80628037e06aa00df806c8037e00f600df806f8044e1886011382f98044e136e0113805c8338a01bf0391006fc04d401bf0379006fc048401bf0111006fc036401bf038f006fc02ac01bf0047006fc092c01bf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd580fe803560fc200d581bb8035606aa00d580378035600f200d5808880356015200d581de80356007e00d5803280356049600d5839080356072200d580628035601aa) (ReplayFast.packedGroup 0 0x356071e00d5805580356181e00d58023803560f2e))))))
def a16 : List (Nat × Nat) := [(0,0xfd04c82000e004101d8074030011), (3,0xd5e5540e2850418009904001c40c204101d80b803a011), (9,0x76a3579974c6c5550e283f41e20cf05800b8058028), (16,0x3b51abcaa81c50b804b822009904001c409e04101f00ec03a011), (32,0x1974aa81c506002000e206102080f803a011), (33,0x9701c409e03e01800bc04c00e), (34,0xaa80fd060026410004101d8074030011), (38,0x32e87141fa0ec070833c13e0990460220098048), (50,0x3b51abcaaa1c506002000c204101f00c003a011), (51,0xcf06282e016e0af05682a4148099), (54,0xa004101f80ec072030016807402200e), (66,0x2aa014009e04502080fc07603901800b403a011), (70,0x8003fc1f20cf06282f816e099), (80,0xed61c507e833c13204101f80ec07202c), (84,0x197438a1700970440100071030813c08203e01d80bc03a011), (102,0xed46af32e955038a0fd070830017c0b804c82000fc078038810403a011), (103,0x1c0cd6065d2aa87142820cf05f0238100071027813008202e016007402200e), (106,0x3579974bf25550e283f41800b804f8264100071030810407c03b016007402200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x118110800460692001183a680046001600118590800460dca0011824980046146a001181de80046040200118008805ee0032017b804d805ee002a017b804e805ee03fa017b83d9805ee0952017b8253805ee06d6017b8119805ee0126017b8351805ee004e017b80bd805fe0c62017f81e2805fe0de6017f825f805fe164e017f862d805fe11e2017f80d58157a02f7024b00bdc093402f7007f00bdc088402f703ef00bdc0e4402f707e100bdc0ddc02f7042100bdc0edc02f7052900bdc1cc402f7069100bdc1abc02f706c100bdc252c02f7093900bdc24dc02f709f500bdc06a402f7099f00bdc123c02f7089100bdc230402f701ef00bdc1bf402f70c3d03d6405e607de0179805c805e6071e01798023805e6049601798607805e606aa01798088805e6114a01798096805e600fa01798039805e600e201798055805e607220179811d805e60fc2017981bb805e606e6017981b7805e6049a01798162805e602b60179800d805e601360179804e805e6077a01798254805e6094e01798119805e6046e017980b0805e601aa017981dd805e6066e017980b2805e60dd201798095805e60b96017980a2805e602ce017980b6805e6132201798291805e608a201798186805e60612017982c1805e60a8e01798593805e618ce017980aa8122202db017f00b6c05ec02db038700b6c2954077d016781c88059e071e016781268059e18a206d680b2c0dfc02cb073100b2c16e402cb021f00b2c23b402cb0c6700b2c265c0725016181bc805860722016181c7805860842016181db805860d22016182dc8058607420161847680586131e039280adc02e402b7038f00adc011c02b7024b00adc303c02b7035500adc044402b708a500adc01cc02b7006f00adc01c402b700ab00adc0e4402b707e100adc0ddc02b7037300adc0dbc02b7079700adc127402b701fd00adc07fc02b7013300adc052c02b704a700adc19e402b7023700adc16e402b7012b00adc01340b95014b81bc8052e0722014b81c78052e049a014b81ff8052e01ee014b833d8052e01f2014b82ee8052e112e014b83988052e0d22014b83578052e0742014b80db8052e03de014b84fa82cea026703790099c0fbc0267038f0099c092c026701110099c2294026703910099c0934026704210099c0edc026707310099c1a44026706af0099c16e4026703a10099c252c026709f50099c19e402670b3b0099c07bc0cf5012f81f7804be071e012f8023804be0496012f8607804be06aa012f8088804be114a012f8037804be0156012f81c8804be049a012f82c3804be0fba012f82c7804be1132012f82da804be0842012f82c6804be076e012f8254804be166e012f8358804be0d5e012f84fa804be025e013381a4804ce0016013383ce804ce0dca01338249804ce0f1201338008804ce002a013381e2812fa025f03910097c252c025f05870097c1084025f038f0097c011c025f024b0097c303c025f03550097c0444025f08a50097c16d4025f03790097c0fbc025f05a50097c02ac025f05b90097c0e84025f084b0097c19e4025f08ed0097c263c025f0b3b0097c1674025f009b0097c07bc025f087b040d402e6008e00b98607802e606aa00b98088802e601b200b981c7802e6015600b981c8802e6049600b98062802e60172012f82db804be0252012f804d804be013a012f825e804be010e04a88094c011c02530c0f0094c0d54025300d90094c02ac025307970094c19e4025300890450402e6008e00b981c7802e6072200b98055802e6018a00b98607802e606aa00b9803e802e600ee00b98038802e6086600b98125802e6058a00b98032802e60172012981ba804a606e2012981b6804a616da01298092804a6153e01298488804a60f660129837c80daa024b02430092c0db4024b0c9d0092c2514024b0cd70092c011c024b00ab0092c303c024b07210092c0d54024b01110092c2294024b02450092c150c024b03370092c044c024b06310092c0ffc024b06f90092c129c024b036b0092c0bf4024b04c90092c2adc024b00f10092c212c058d011380238044e0156011386078044e0e42011381aa8044e0222011384528044e01b20113811d8044e183a0113800f8044e1726011386718044e0726011381c38044e0452011381a28044e03d60480805cc011c01730065005cc092c0173038f005cc02ac01730c0f005cc1c8401730391005cc031401730355005cc0444017308a5005cc01f40173006f005cc01c4017307e1005cc0ddc017302c5005cc00fc01730631005cc03540173036d005cc037c017300b90089c00240227051b0089c20fc02270a9f0089c16440227086b0089c026c022703c30089c2b9c058d00df81b68037e022200df81b98037e181e00df81968037e064e00df81978037e077200df81df8037e072600df83138037e0dbe00df817d8323201ab0631006ac092c01ab08a5006ac10cc01ab09e7006ac327401ab06f9006ac16e401ab0945006ac0dac01ab084b006ac0ffc01ab07b3006ac1d1c01ab04a7006ac0a8c179500b981c7802e6008e00b98607802e606aa00b98037802e600f200b98088802e6015200b98032802e6049600b98055802e60e4200b98116802e6114a00b9806c802e600e600b98038802e6072200b9811d802e6048a00b983f0802e606ee00b981b9802e606de00b98104802e6077a00b9806a802e6013600b9804e802e619c600b9825e802e6095200b98253802e6189600b9805c8037e010e00df85c88037e025600df860c8037e070e00df84998037e02fe00df80ec8307a01ab07e1006ac0ddc01ab038f006ac011c01ab0c0f006ac0d5401ab006f006ac01e401ab0111006ac02a401ab03bd006ac092c01ab00ab006ac1c8401ab0391006ac031401ab022d006ac01cc01ab0071006ac0dcc01ab036f006ac29a401ab0797006ac07f401ab00d5006fc1bf401bf012b006fc2f1c01bf070d006fc1cc401bf06af006fc2dc401bf01cf006fc0cdc01bf0937006fc1ec401bf03b9006fc21740f69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x118007800460002001180228004601720011802380046181e001181aa8004600de001181c880046071e001181268004604120011866780046025e001180088056e06da015b84f38056e1666015b83988056e0d22015b83578056e1296015b84fa8056e02b60161811080586162e0161844881b0202b703ef00adc02e402b7004700adc303c02b7035500adc044402b7007d00adc0e3c02b700ab00adc0e4402b702c500adc056c02c300d500b0c027402c100118007800460002001180228004601720011809780046008e001186078004606aa001180888004600de0011803880046071e001180558004607220011811d800460fc2001181bb8004606e6001181b7800460496001181628004602f2) (ReplayFast.packedGroup 2 0x3d6059600f5816a803d60b1a00f58557803d60dc200f581ff803d607f600f58180803d6094e00f5807a8132202b7037500adc0dc402b7036d00adc0b1402b7020900adc0aac02b702ad00adc1de402b7073900adc281402b7053700adc081c02b7013500adc051402b701b900adc1da402b7053900adc0afc194d))))
def a17 : List (Nat × Nat) := [(8,0x6af32e83f4180099040010407c03b0160074030011), (92,0x5550e283f418009904001c40c204101f00ec03a011), (106,0x3819974ba05550e285c0274080038814009e04c01f00f0076030), (111,0x3b59c0cc6c5d10a082e413208003881900c205002080f8078030), (122,0x1d58d5e17009d047017408003e01ec0e2064030014009e04c01f00f0076030016008003a013), (137,0x3b59c08d5e0fd07d0300178080038818409e04502080f803a011), (146,0xed66af2fc15541fa0c004001ec0e2061027813008a04101f00b003a011), (148,0x678300100071030813c09204502080f802200e), (151,0x3b51abccba5550e283f418009904001c40c004101f0074030011), (153,0x3811abccba1c50a083f418009904001c40c004c018008002200e), (165,0x3819abccba1c507e830013207103781900c004c), (173,0x32e1554274136097038419e0ba04c810407c03b018008c03a00e), (178,0x3b59ac0cba5d10e285c01fa0af05682000e206e0278130082030), (179,0xcba1c50b803841aa0c005001c40dc030), (182,0x1dace066362fc85f817e0af04f82000e406e032017807c03b)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb330050c1bf4014306910050c1abc0143014504c84021e00220087802f8021e00b60087802c8021e00ba0087810e8021e008a008780008021e001e008781c78021e0156008781c88021e008e008783f08021e06ee008781b98021e06de008782198021e181e008780508021e02220087800a8021e010e010f805c8043e009a010f81008043e013a010f80808043e06da010f81dd8043e185a010f81df8043e021a010f81c38043e02ca010f80ec8043e0b96010f80db8043e03de013c8086c1f84021b03770086c161c021b04210086c2cdc021b05b90086c1abc021b060304d24040613ce010180498040611da05b8805cc087401730375005cc280c01730c33005cc0dc401730981005cc0db40173014505994013600de004d81c7801360156004d82508013603fa004d824e8013603fe004d8125801360222004d8452801360722004d8099801360c62004d80a5801360cf2004d8253801360b72004d811b801360bb2004d82e580136009a00b983d9802e60de6036a8050c017c014300590050c08740143038f0050c02ac014303910050c011c014307e10050c0ddc014304330050c0b1401430c0f0050c01a4014302b50050c0adc014302c30050c022c014300090050c01b40143009d0050c013c014304a90050c08cc014300a1005cc0dd401730c33005cc0dc40173036d005cc277401730387005cc13b4072500a1804980286014200b981df80db2009f010d0027c043c009f04990027c013c097100a1825480286046600a1804d80286070e00a1827680e4a0137024b004dc161c01370b01004dc10840b71009384f38024e13ba009383988024e0d22009381c38024e132a03928045c0b040117021b0045c0e44011707e10045c0ddc011703730045c10cc0117024d0045c0284011709dd0045c0db4011703bb0045c0ee401170c2d0045c2cac0117031500334021e00220087802f8021e00b60087802c8021e008a008780008021e001e008781c78021e0156008781c88021e008e008783f08021e06ee008781b98021e0866008781258021e0412008786078021e01b2008780888021e002a008780458021e04020087804d8021e013a008786718021e097a008782548021e094e008781148021e010e0093811b8024e185e00938049802e60b7200b983c6802e606ea00b98619802e606e200b981b6802e60a8600b984ee802e6070e00b980ec802e60f1e00b983e2802e6072600b9836f81502012704210049c279c01270cad0049c161c012703bb0049c1e3c070d008b81c78022e008e008b81258022e0222008b84528022e01b2008b80378022e043a008b80558022e0722008b83f08022e06ee008b81268022e181e008b824e8022e03fe008b80458024e06ea009385018024e1866009386158024e06e20093809b8024e026a009381b68024e0a860093864e8024e13ba009384a28024e070e009380ec8024e03760093809e8024e0996009380f58024e03d2009381c98024e09060093801b8024e03be009380f08024e07fe009384b98024e16520093833c8024e0dbe009383d48024e02ae074a8045c01bc0117038f0045c02ac011704a10045c092c011701110045c2294011700d90045c08b4011700890045c19e4011705b90045c2c8c011704210045c279c01170c430045c161c0117036d0045c089c011703870045c15c4077d008981c880226071e008981258022601ee0089807c802261142008982f280226011205b88008c0114002300010008c003c0023038f0008c02ac002303910008c011c0023023b0008c10cc0023024b0008c0b14002302090008c333c00230c0f0008c0d54002300710008c01bc002300750008c01e40023007b0008c01f4002301110008c2294002300b90008c0054002300110045c0df4011706b30045c1574011703790045c0dd4011703710045c0db4011705430045c299401170c9d0045c3344011703370045c022c012702210049c002c0127079d0049c2c84012706e50049c2c5c01270acb0049c2c9c012704930049c28d4012705370049c08040127009d0049c07f4012707b30049c24dc012706c70049c0dac012702370049c024c020306f90080c1ca4020302eb0080c056c020302b70080c080c0203010100b0c1c1c02c3090f00b0c144c02c301ad00b0c11a402c3013b02384040610ba07b48045c0cdc0117037d0045c0de4011703750045c0dc40117055d0045c1aec011706930045c011c01170c0f0045c0d54011701110045c01bc0117038f0045c02ac011703910045c092c011702c50045c1514011705b70045c073c011701010045c006c0117009d0045c14dc011704a90045c138c0117008b00b0c150402c3049300b0c0c5402c3015700b0c07fc08b5010181b88040606da0101802380406181e010181aa8040600de010181c7804060156010181c88040608660101812580406058a010183cb8040601960101833c804060cc6010180fe804060dfa0101811c804060202016182a0805860f7e0161829b80586065a0161842e81ed2002b000f000ac0e3c002b0047000ac092c002b0111000ac2294002b0077000ac01bc002b0071000ac02ac002b0391000ac0b14002b0c0f000ac0024002b051b000ac20fc002b0a9f000ac2444002b08e5000ac1644002b0ced000ac005402c3009d00b0c0f1402c303c300b0c12a402c3040b00b0c022c02c302c700b0c12fc02c302c901f340046001e0011800080046008a0011805c80046071e00118023800460496001186078004606aa0011808880046114a0011803e8004600f60011803c8004600e2001180558004607220011812280046086600118162800460022016181ba8058606e2016181b680586193a016185b6805861666016184a28058602b60161837c8058606d6016183d980586053a01618150805860a2200f480adc0dd402b7037100adc0db402b702c500adc082402b702ab00adc0ab402b7073900adc056c02c30a0500b0c081c02c3020100b0c051402c301b900b0c1da402c3053900b0c0afc194d) (ReplayFast.packedGroup 3 0x9310043c0c84010f020d0043c1cac09690045800880116008a008780008021e001e008781c78021e0156008781c88021e008e008781628021e181e008780438022e021e008b80348022e056a008b80458027600da009d804e82e02021f00870087c0044021f00590087c0174021f021d0087c0114021f00010087c003c021f038f0087c02ac021f03910087c011c021f07e10087c0ddc021f03730087c10cc021f024d0087c092c021f0c0f0087c01bc021f01110087c0054021f0b950087c1b94021f00b90087c0274021f00a10087c0db4021f03bb0087c30b4021f03bf0087c0c9c021f010f0099c0ee40267031500334043e080a010f81198043e11e2010f862d8043e0356055e8050c279c0143))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3910043c1b14010f0c550043c04ec010f07bf0043c24cc010f047d0043c1acc010f0c2b0043c30cc010f0c250043c0dd4010f03710043c0004010f00470043c01d4010f00150043c150c010f03370043c055c010f01550043c1504010f096b0043c0b04010f020f0043c0534010f014f0043c1ebc010f09730043c04fc010f030f0043c1164010f) (ReplayFast.packedGroup 1 0x43c0044010f021d0043c003c010f04330043c0114010f037d0043c0de4010f0a030043c1574010f))))
def a18 : List (Nat × Nat) := [(8,0x1fa0c004c820008203e01d8074030011), (10,0x2820c004001c408203b0168074030011), (34,0xd5e0fd060026410004101d8074030011), (38,0xd5e65d2e9155438a14107e83001320800388180098030010007802200e), (39,0x5c407e03c01d80c005a024010007402800c), (67,0x2820fd060026410004101d8074030011), (68,0x32e87142c00c004001c40de0640308130040009), (73,0xd5e65d2e8155438a0fd06782f80fc078), (77,0x3b51abccba1c50b802000e206e028013006002d), (80,0xd5e65d2e8155438a0cf05f02640c001e), (92,0x6af32e15541800ba04c818008203f), (128,0x3579974ba05550e285c01fa0cf05f02000fc071037013c098030), (134,0x76a32e9744aaa1c50b8033c17c08e04001c40dc050026010405c02c), (173,0x1970aaa13a09b04b81c20cf05d026408203e01d80c004601d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f85d08027e094e009f84248027e1272009f811b82a4a011703790045c0df40117007d0045c10cc0117024d0045c279c01170a650045c327401170b6d0045c2ccc011706a10045c0e84011700cb0045c090c011701f90045c06cc011706fd0045c045416c50087800b8021e048a008780128021e00d2008780558021e02220087806c8021e00f2008780378021e0656008780238021e0fc2008781bb8021e06e6008781268021e0496008786078021e0d02008780548021e010e008b81b68022e077a008b80458027e0402009f804e8027e013e00a582f980296171207e2804fc05dc013f01f1004fc092c013f05b9004fc1cc4013f0691004fc1abc013f0951004fc216c013f097b004fc08ac013f0ae701dd4027606f2009d81be802760476009d84148308a0117032b0045c0914011700170045c0094011700690045c021c0117006f0045c01e4011701110045c02a4011700ab0045c01cc011700710045c011c0117023b0045c1f84011703770045c0dcc0117036f0045c092c01170c0f0045c20fc01170a730045c276401170b710045c31740117079b00954021e06f2008781be8021e0156008780888021e01b20087803e8021e008e008781628021e13ba0087806a80a4a00d30b110034c2a1c00d301db0034c0d4400d303750034c14d400d303710034c0ecc00d3036d04f34009600de0025802380096058a002586078009600d2002583a6800960016002580568009609260025824e80096052e0025820980096004a0087814d8317a00d3006f0034c011c00d3024b0034c082400d3001d0034c0dd400d303710034c0db400d300690043c02ac03c900698039801a600e200698219801a6049600698607801a615ea00698588801a6150e0069837e801a606a200698011801a611760069839b801a6089e0069829a801a609560069847c801a6076600698134801a605ba057c800ec0444003b00a5000ec01bc003b0047000ec092c003b0c0f000ec076c003b0231000ec02ac003b08a5000ec167c003b065f000ec1084003b05dd000ec0ffc003b0005000ec0024003b073d000ec1284003b04a7000ec0a64003b0883000ec027c003b02e3000ec0bfc003b047f000ec03cc09910017803e8005e00e2001780238005e0fc2001781bb8005e06e6001781b78005e0866001781268005e0496001781628005e181e001781278005e15ea001780348005e003a001781108005e0016001785768005e146a001783d98005e06d60017800b8021e07de008781be8021e0d8a008785658021e06f2008780418021e06ea008783848021e06e2008780118021e06da0087839c81be2002f0069000bc01c4002f02c5000bc303c002f07e1000bc0ddc002f0373000bc0dbc002f0047000bc092c002f024d000bc093c002f001d000bc002c002f0a35000bc1ecc002f036b000bc2bb4002f0af5000bc0444002f007d000bc01ec002f0079000bc10cc002f000d000bc005c010f03750043c056c010f03710043c0db40df1000d80568003600de000d860780036008e000d800580036093a000d824980036052e000d803b8003600e2000d8162800360e12000d80068021e0f020087815c826ca002f00ad000bc10a4002f0b11000bc2bd4002f024d000bc28b4002f0147000bc07e4002f0859000bc20dc002f0b1f000bc0184002f09c1000bc2024002f0587000bc1ba4002f05ad000bc292c0725000d803880036058a000d8607800360016000d851a800360e9a000d821980036076e000d8384800360c62000d8011800360f02000d800b80036001a008781e38021e18be008782738021e060204ee8041c07e412ed001d85888007615ea001d80888007601b2001d803e8007600e6001d8038800760866001d812580076010e001d81ba8007606e2001d81b68007619a2001d866b8007616da001d837e800760046001d839b800760e72001d837c8007606d6001d83d980076153e001d851a800760dc2001d83668007613ca001d800e8020e0602008382778020e0d0a0083804180b1a010f0b110043c2bd4010f032b0043c0934010f024b0043c16e4010f00450043c1764010f05db0043c2bc4010f05cb0043c1ecc010f06810043c0dac010f06f30043c27b4010f0b8903f1401a600de00698023801a6058a00698607801a600d2008783a68021e0016008780568021e09260087824e8021e052e008782098021e004a0087814d8317a00d305b30034c092c00d3024d0034c093c00d30b110034c2bd400d301110034c01f400d300770034c01d400d300730034c01c400d300470034c091400d304330034c0b1400d30ccf0034c303c00d300690043c0dd4010f03710043c0db4010f06fd0043c008c010f08bb0043c1cdc010f07410043c113c010f04ab0043c23e4010f02690043c0b74010f057d0043c170c010f03d10043c0bcc010f06850043c0bdc010f06590043c2234010f0a6f0043c0fec010f02c10043c19dc0ca900698125801a6049a00698127801a616220069857a801a601b200698195801a6041200698607801a60b7200698210801a60b0e00698022801a615e2006982e5801a60d02006980e2801a60dfa00698602801a606da006980348021e070e008782bd8021e171207e28034c108400d305870034c092c00d3024d0034c093c00d301110034c01e400d3006f0034c011c00d307e10034c0ddc00d30c0f0034c07c400d3078b0034c2b3c00d308470034c0e4c00d301770034c2bbc0779004585888011615ea0045812680116145a004580a38011603f20045841b80116163e0045849a801160a8e03968008c0004002300470008c003c002304330008c0b1400230c0f0008c0e44002300110022c0874008b00450034c0df400d306b30034c1b1400d3055d0034c0de400d30c550034c0dd400d30a030034c30cc00d30c2b0034c04ec00d303710034c24cc00d30c250034c1efc00d309370034c11f400d302070034c021c00d300690045c0b04011705410045c055c011704f30045c150c011702130045c002410a1) (ReplayFast.packedGroup 3 0x9f81258027e114a009f803e8027e0476009f82198027e0286009f853f8027e02ea009f84e38027e077e009f854e8027e0cf6009f81598027e137e009f82538027e17960bde8045c0df4011704330045c0934011709e70045c2db401170b330045c1bf4011703a10045c090c011701f90045c0454032500058043800160222000580238001604960005800b80016048a000580128001600d200058452800160156000580398001600de00058038800160476000583f08001606ee000581b98001606de0005816280016181e0005852f80016093a0005841f800160942000580028022e03fa008b80458027e14e6009f85b88027e18b6009f82108027e0bba009f80958027e028e009f82c38027e07fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f803b8027e00e6009f80388027e0656009f811d8027e06e6009f81b78027e181e009f82dc8027e0d22009f83578027e0742009f84258027e013e00a5808280296028e00a5855680296014a00a9854f802a6122200a983d9802a60de6036a8052c0db4014b03bd0052c08ec014b03730052c29cc014b09d90052c2c94014b0177034b4027e0222) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f800d8027e058a009f803e8027e06f2009f80438027e0032009f80458027e06da009f81de8027e0402009f81be8027e0222009f80238027e0496009f84528027e0156) (ReplayFast.packedGroup 0 0x27e0fc2009f81bb8027e002e009f81228027e004a009f80348027e000a))))))
def a19 : List (Nat × Nat) := [(2,0x197438a14107e8304132080038813008203e01d807402200e), (6,0x1bb4aaa1c50a0838013c080038818009a04101f00ec03a011), (8,0xfd060026410004101d8074030011), (11,0x1c50a083f419e0c104c82000e204101f00ec03a011), (14,0x65d2aa07142820ce06082000f8071026010403a011), (18,0x5540e2850419c0c104001f00e204101f00ec03a011), (34,0x65d0e283f41c20cf060826409c04c), (52,0xaaa1c5067030409c04c), (65,0x3f41c20d40678324182099), (67,0x197438a14107e8304132080038818409804101f00ec03a011), (69,0xd0e5d02aa87142740fd06082640c004c01f00f007601e), (78,0x65d0e285041fc0c104001c40c2054027810406001d), (79,0x1ac0cba1c50a083f418209904001c409804101f00ec03a011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b802f8006e00b6001b802e8006e043a001b803b8006e00de001b80238006e0fc2001b81bb8006e06e6001b82198006e049a001b81258006e058a001b81048006e199e001b86078006e0036002781108009e0e9a002780058009e015a002782cf8009e09260027824e8009e15ea0027814b8009e0402002784778009e157a0027837e8009e08260027857e8009e158e0027828d8009e0536002784828009e15ae002784ec8009e12ea00278618809ca0037006f000dc011c00370245000dc09340037024b000dc082400370017000dc02ac0037024f000dc07940037001d000dc0dd406e10017810e8005e066a001781228005e0fc20017857a8005e16220017855e8005e1406001786028005e03b6001780228005e0b72001782108005e0b0e001785218005e070e0017853a81eea000b007d0002c01ec000b006f0002c01c4000b00110002c0004000b00470002c0914000b000f0002c10cc000b02c50002c0824000b0ccf0002c303c000b00170002c0094000b0005000dc002c003700ad000dc28d40037049d000dc1ecc00370201000dc0dac00370087000dc006c004f00190013c009c00e703750039c0dc400e705370039c0db400e70b170039c1be400e707d30039c2ae400e701750039c1ce400e705390039c239c00e702bf0039c08141821002780008009e000a002780568009e00de002786078009e008e002780058009e093a002780078009e0022002780438009e00320027800d8009e048a0027800b8009e004a002780388009e058a0027851a8009e0f66002781b58009e0402002782498009e03fa002781258009e049a0027803f8009e0692002780888009e00fa002780398009e06560027819a8009e0fc2002781bb8009e06e6002781b78009e0866002781048009e06f2002781be8009e01160027804f8009e06da002781de8009e0152002780828009e0fa2002783798009e028e002780fc8009e0352002783188009e0e72002783b18009e08d200278013802f6048600bd8192802f60a5200bd849c81202015302210054c08ec0153024d0054c333c015301430054c05d4015300a50054c07e4015301930054c26fc01530ba10054c117401530939035e40296008e00a583f08029606ee00a581b9802960b9600a5862d802960e6200a58357802960e0e00a5853980296159a0978804fc0de4013f037d004fc0884013f032b004fc0934013f0ccf004fc303c013f09e7004fc2c5c013f0b33004fc1f4c013f06c1004fc1b3c013f01f9004fc26fc013f0939035e4022e01b2008b80388022e09c2008b805e8022e0b42008b82bb8022e0daa008b81018022e0c62008b811382a62010f02450043c005c010f00250043c01c4010f02c50043c303c010f000b0043c28d4010f07b30043c0dac010f006f0043c02b4010f00470043c124c010f01fd0043c01f4010f07e10043c0ddc010f03730043c0dbc010f04330043c2bd4010f053f0043c28ec010f0aed0043c0fbc010f000d0043c07e4010f00870045c0dd4011703710045c0db4011706f90045c1bf401170023039c4021e028e0087829f8021e07de0087857a8021e0656008786608021e00c2008780d48021e0c62008782348021e0de60087810181e02000b000f0002c0914000b00010002c0044000b00170002c0094000b012d0002c01f4000b032b0002c011c000b023b0002c10cc000b02c50002c01a4000b00050043c0dd4010f03710043c0db4010f0b6d0043c090c010f00870045c022c013f0201004fc006c013f0019004fc2ae4013f0537004fc1bf4013f0539004fc05d4013f02bf004fc027c014b06b30052c1b14014b055d0052c2a14014b0a9d0052c08ac014b09bf0052c2cbc014b06ff0052c2134014b0ae50052c045c095d009f837e8027e02ea009f80888027e0496009f84528027e025a009f80908027e0656009f819a8027e0476009f81268027e199e009f85998027e03f2009f83788027e0326009f84df8027e1172009f82fa8027e150a009f85b08027e022a009f854e8027e02ba009f833d8027e08a20c3e8045c0dd4011703710045c0db401170c9d0045c2514011702c50045c01f4011704330045c2db4011701110045c011c0117024b0045c2294011700ab0045c01e40117006f0045c01c4011703350045c0914011702090045c303c0117083f0045c29bc011702c10045c1dbc011705b70045c2ccc011700f50045c07e4011707b30045c0dac011706f90045c0aac011702ad0045c243401170a070045c14dc011705cd02fa4021e06e2008781b68021e01560087806c8021e0656008780238021e049a008781258021e058a008786078021e010e008b81008022e0036008b800c8022e1572008b829b8022e0dfa008b829c8022e02ea008b80458027e0d66009f83628027e0aba009f82db8027e150a009f854e8027e0456009f85c48027e15ce009f85848027e14de009f86728027e01fa0b028045c0afc01170c9d0045c251401170cd70045c334401170a650045c0444011700470045c092c011708a50045c02ac011700d90045c01ec011709dd0045c0a4c011706310045c0ffc011706f90045c12a4011704a70045c0dac011702fd0045c1ecc0117095f0045c0be40b31008780558021e04960087806c8021e181e008783408021e06da0087864e8021e128a0087866b8021e0222008780238021e114a008780378021e048a0087841f8021e14de008783b78021e0b6e008781638021e13ba008780788021e0526008781ff8021e094e0087817e81322000b01110002c011c000b024b0002c005c000b02450002c0094000b00690002c2294000b007d0002c01cc000b00710002c08ec000b07e10002c0ddc000b03730002c0dbc000b02c50002c333c000b0c0f0002c0de4000b00870002c0014011702010045c006c011700190045c022c013f036d004fc0ef4013f009f0052c1084014b05dd0052c04ac014b05cb0052c161c014b03ff0052c270c014b01750052c064c014b09bf0052c2d84014b0a9d0052c300c0725) (ReplayFast.packedGroup 4 0x1600220005819a8001600020005802380016001e000583f08001606ee000581b98001606de0005821980016049a0005812580016058a0005810480016181e000580388001600de0005803a8001600ee0005808880016000a001b810e8006e00ba001b802c8006e00b6001b802f8006e00c6001b800d8009e00f6002781bc8009e004e007d81be801f60016007d8056801f600fe007d851a801f60926007d824e801f60f66007d80fe801f60402007d81b5801f600fa008781278021e01160087804f8021e06da008786168021e077e008780528021e01520087857e8021e03f2008781b28021e0de6008780ac8305a00fb07e1003ec0ddc00fb0373003ec0dbc00fb0af5003ec1c2c00fb06f3003ec1e2c00fb0a9b012d401ee1406007b8619801ee1856007b8563801ca004f02090013c005c004f00ab0013c0874004f00d90013c011c004f07e10013c0ddc004f024d0013c092c004f0c0f0013c009c00f7036d003dc30b400f703bf003dc2b1c00f70073003dc2f1c00f7070b003dc0d6c00f70189003dc07c400f70279003dc1f9c00f7022b003dc255c00f70cab003dc1c2400f70275003dc32bc00f708130226401ce0286007383e0829fa004f03790013c0df4004f02450013c092c004f09e70013c1bf4004f07d30013c2774004f05b90013c1cc4004f06910013c1abc004f0a430013c0e1c004f0a230013c271c004f02390013c08040cf1))
def a20 : List (Nat × Nat) := [(2,0x14107e826410004101d8074030011), (11,0xe283f41820ba04e02640fc04e026010407e01e), (57,0x7141820b7057827c132084), (61,0x197038a0c105d026408203f), (82,0x65d2e8955438a170070030417c0af04702000e20600278134082011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x209000cc303c00330367000cc0ad4003302b7000cc0afc003302c3000cc0b040033002b000cc0064004703750011c0dc4004705390011c0db400470a6f0011c1504004702150011c0024004700230014c1bf400530a8d0014c235400530afd0014c0aac005302010014c1be4005308610014c0dac0f65002381608008e06e2002385378008e0012002382a08008e057e0023829c8008e008e002386078008e15ea002380a18008e14fe002384f08008e0156002381008008e0f820023824e8008e00760a82800cc0cac00330047000cc08ec00330245000cc1f8400330377000cc0dcc0033036f000cc0934003302c5000cc082400330c0f000cc0de40033007f000cc0df4003300190011c0d240047000b0011c008c00530029001ac29cc006b09b3001ac00f4006b0729001ac1e04006b05a1001ac08a4006b008b001ac1f44006b0709001ac1034006b0ae5001ac051c0d7900298110800a606f2002981be800a6199e00298607800a613ce002984ee800a6147e00298360800a6072600298206800a600520035858b800d60766003583c582a02004700ad0011c10a4004702210011c0de40047037d0011c08ec004700470011c01fc004707e10011c0ddc004703730011c2bd4004701430011c008c006b036d001ac29cc006b03b9001ac0efc006b08c5001ac2784006b0aeb001ac24f40cf5002381058008e06f2002381be8008e048a002384f38008e13ba002383988008e0d82002381c98008e081a002385048008e144609aa800cc0de40033037d000cc08ec00330047000cc01fc0033032b000cc1f8400330377000cc0dcc0033036f000cc0b1400330c0f000cc006c003300ab000cc01c400330035000cc0db400330a73000cc0ee4003303bf000cc00240033008f000cc008c00330019030f4023e0656008f81228023e178e008f81ad8023e0116008f81c98023e081a0c628045c161c0117058f0045c1634011706f30045c0dac0f6500358125800d6049a00358127800d606f2003581be800d6047600358023800d600fe00358607800d613ce003584ee800d6006a008b81d08022e0186008b81c98022e155a0b328038c092c00e3024d0038c08ec00e3001b0038c093c00e300ab0038c011c00e3007f0038c1f8400e303770038c0dcc00e30c0f0038c082c00e301430038c00d400e3036d0038c29cc00e303b90038c0efc00e309e10038c29fc00e300730038c080400e303bd0038c305410f1003581bc800d606fa0035819a800d6047600358122800d6049a00358125800d613ce003584ee800d60b7200358398800d60d420035835c800d60742003581c9800d6081a00358556800d6068a0035850a800d616660035821b800d6144600358121800d60cf600358414800d6070e00358341812b200570c0f0015c0004005702c50015c0014005703670015c0b04005702b70015c0044005700470015c003c005707e10015c0ddc005703730015c0824005700350015c00ac00e3074d0038c002c00e300ad0038c022c00e30a730038c29bc00e300750038c01c415e9008b80568022e056e008b815a8022e1366008b801e8022e0076008b83298022e12060412803ac28fc00eb06fd003ac00a400eb044f024e400d605820035815f800d6056e00358023800d6049600358104800d606ea003581b8800d60a7200358537800d60a8200358016800d615ea003580a1800d614fe003584f0800d60156003580f2800d60f820035801d82a0a005b00090016c0854005b03750016c0dc4005b036d0016c10cc005b024b0016c0b14005b02090016c303c005b06fd0016c2a34005b00230016c2354005b0afd0016c1264005b00350016c0804005b002d003ac159400eb0a67047c400ae011e002b8607800ae0002002b8162800ae000a002b81b3800ae0582002b8161800ae056e002b815a800ae0022002b8023800ae0476002b8007800ae0fc2002b81bb800ae06e6002b8125800ae0036002b8055800ae00fa002b8038800ae00560075837e801d614e600758004801d60b3e00758014801d6007600758085801d60e520075832c801d60d0a00758114801d6046e00758549801d60b6a009a8015c08ec005700470015c01fc0057024b0015c09340057001b0015c093c0057032b0015c091400570ccf0015c01d4005700870015c161c005703930015c2b9400570b610015c00ac011705cb0045c051c144d002b800c800ae06f2002b8023800ae0476002b8607800ae0462002b8350800ae0742002b80158022e155a0a688043c0064010f0c0f0043c1084010f02310043c1a84010f002b0043c1b4c0c11007f8626801fe0d22007f81c9801fe0b0e0420803ac093400eb0249003ac030c0b0d00718007801c60fc2007181bb801c6181e00718000801c6058a00718002801c606ce0071815f801c6077e00718055801c6011e007181f7801c6058200718161801c6002200718195801c6008e0071811d801c6048a007181b9801c6049a007180a1801c614fe0071809b801c6040200718290801c6179a00718039801c6077a0071860a801c610f200718539801c600e20075803a8009a00fb00ab003ec0b0400fb02c3003ec0adc00fb02b5003ec011c00fb023b003ec092c00fb0209003ec303c00fb01e5003ec29bc00fb0029003ec00ec00fb010b003ec002400fb0659003ec1ca400fb0685003ec08dc00fb0229003ec2a4c00fb05b5004d401d6137e00758572801d60b0e03b68038c0b0c00e302bf0038c0cac00e303350038c091400e307e10038c0ddc00e3024d0038c092c00e302090038c303c00e302490038c161c00e303930038c103400e303450038c313400e309a70038c009c00e303bf0038c2e3400e301e50038c2dec00e300d10038c0a3400e306810038c17cc1711002780a18009e0656002781268009e02e20027809b8009e0a42002780398009e15d20adc800dc0cac00370ccf000dc303c00370b11000dc076c003705b9000dc011400370421000dc172c00370587000dc0a5400370393000dc0d441715) (ReplayFast.packedGroup 3 0x2b836f800ae0472002b807b800ae0cf6002b807c800ae0bca002b8398800ae0d220a228011c003c004704330011c0164004700190011c0db40047007b0011c017c0047005b0011c0174004707e10011c0ddc00470c0f0011c008c0057015d0356400a6049600298126800a615ea00298127800a6028600298195800a6066a0029811d800a60f36002980c2800a603f20c648011c0904004701430011c2bd40047032b0011c093400470ab90011c04dc004709e10011c1f0400470bcd0011c009c0047022b0011c25fc004709bf0011c32ac00470caf0141400660fc2001981bb80066185a001981df80066158e00728002c001400330011000cc000400330047000cc003c00330433000cc0b140033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8195800ae049a002b8607800ae026e002b8013800ae0a42002b84bf800ae15f2002b803980a12005301430014c08ec00530c5300144008e001e002381258008e0d0a002382198008e00b20023800c8008e06da0023857a8008e00f6002381bc8008e06fa0023802f8008e00ba0023810e8008e0482002380148008e030200238011800ae0a82) (ReplayFast.packedGroup 0 0xae0286))))
def a21 : List (Nat × Nat) := [(2,0xfd04c820008203e01d8074030011), (12,0x5f90e2830417409f04c810407e036), (13,0x65d0e283f41e00c104c81e009c04c02080f803a011), (17,0x1700b003f418209f04c82000f2071028013008203f01d80c003a018), (19,0xba01c506f03501820b704f826406c018), (20,0xcba1c507e830417c0b004f826410007e0388130082030), (21,0x5d00e284001e00d406082dc13e09903f01e008203601800b803c018), (22,0x32e155038a0c105b82a413c08002080f80760300168074028011), (58,0x5d02aa027813805002680ec06002000a0044018004), (62,0xd5e65d2fc155038a0c104001c409e04c02080e403a011), (63,0x32e87141e00d506081e0082030), (67,0x7023579974aa81c5027810407c03b018007c03a011), (69,0xed46af2e9155413c01e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3870004c28dc001301070004c12b4001306210004c090c001301270004c2d64001305570004c29c4001309390004c07d408a9000580f68001602fa000580dd804f2000302450000c003c000307e10000c0ddc000303730000c0dbc000304330000c09340003024b0000c0b14000302090000c0004000b00470002c0044000b032b0002c00140013021d0004c0174001300590004c017c0013007b0004c0de40013037d0004c0024001700230005c23bc00170abd0005c1bf40017008b0005c1c2c00170ac70005c290c001700170005c0d240017000b001ac1f44006b0029001ac0d64006b0187001ac0844006b0951001ac09e4006b022b001ac2b94006b0957001ac1c24006b0a0d001ac2804006b020104bd4005e048a001783f08005e06ee001781b98005e06de0017803d8005e06f2001781be8005e0116001785218005e0e160017855e8005e11de001780318005e043a001781958005e066a001781268005e0496001786078005e002e003585e3800d60156003581a8800d606b6003580c4800d60fce003583e8800d612a20035813c800d6072600358072800d614f600358115800d612ae0035821b800d60e120035811e800d6016e061c8011c10cc0047007b0011c0de40047037d0011c017c004700590011c0174004707e10011c0ddc004700190011c0db4004709e70011c2774004707310011c1a44004703870011c25fc00470a850011c009c0d59000980078002608660009800880026000a0009803d8002606f2000981be8002600c60009802f8002600b60009802e80026043a0009819580026066a0009800080026008e0009811d800260fc2000981bb8002606e6000981268002604960009810480026199e000986078002600460009847780026157a0009837e80026158e00098004800d60442003583a6800d6085200358005800d6015a00358014800d6006a003b82cd800ee007600718085801c6023e0071862b801c60f3a007181dd801c613b2007185af801c600e2008f819c8023e011e00a9804f802a615c200a980d6802a606ca0b7c804fc0e4c013f05b504784023e06f2008f81be8023e07de008f819a8023e008e008f80738023e0dbe008f827e8023e0cf6008f807c8023e03e2008f83a38023e06ca008f812480eda00e3023b0038c093400e3024b0038c313400e301870038c30ec00e300f905bb400d6043a0035837e800d6001600358014800d6015a003583a6800d6044200358563800d606f200358023800d6048a003583f0800d606ee003581b9800d6041200358667800d6181e0035801a801c6007600718068801c618ae007181dd801c613b2007185af801c612ea00718530801c6076600718139801c6145a007183c5801c6145200718115832aa006b0ac7001ac0cac006b024d001ac1274006b0493001ac0804006b01fd001ac0a5c006b0369001ac04e4006b014d001ac1184006b0519001ac0c64006b0471001ac0cfc006b018f001ac2bec198100298056800a6008e002983f0800a606ee002981b9800a6181e00298539800a6077200298566800a601de002980ae800a602920029857e800a608f600298100800a604260029824e800a6007604748004c10cc001307e10004c0ddc001308ef0004c2b1c00130abd0004c01ec001303790004c0df4001300630004c017c001300590004c01740013021d0004c0cac001303350004c011c0013023b0004c09340013024b0004c082400130c0f0004c005c001300ab0004c00a40013007f0004c0024006b002b001ac042c006b0685001ac00d400e30ae10038c269c00e3003d0038c30e412d9003d8138800f60cf6003d81a8800f611d2026c801ac09bc006b0393001ac0d44006b05b5001ac23a404d50009837e80026065600098023800260fc2000981bb8002606e60009812680026181e000981dc800260012003580ae800d615c2003581a2800d6178a003585bd800d618c603388014c02ac005303790014c0df4005303ef0014c011c0053024b0014c303c005302410014c0024005300e70014c00ac0053010b0014c047c005306850014c1b7c005304fd0014c08e4005300f70014c19ec005300f90014c00a4006b01f1001ac04f4006b0747001ac255c006b024901db400ae0b3e002b82c481cf20013024b0004c09340013024f0004c02ac001306fd0004c0cac001303350004c011c0013023b0004c1f84001303770004c0dcc00130c0f0004c29cc001303b90004c00240057015d0015c167c0057003b0015c042c00570ced0015c00a40057002b001ac1a5c006b0185001ac07e418c9002b8126800ae02ba002b85e2800ae0292002b8195800ae0476002b80c1800ae028e002b8466800ae18ca002b80ef800ae12a2002b8497800ae08320a568014c09340053024b0014c0624005301870014c30140053084b05bb4008e001e002382198008e0022002380028008e00f6002381bc8008e06fa0023802f8008e00b60023802c8008e00ba0023810e8008e0002002380238008e0476002383f08008e06ee002381258008e0412002386678008e181e0023857a8008e0286002380558008e0032002381b68008e03ca0023801d8008e01a2002380858008e004600298110800a60052002b8356800ae158e002b83e0800ae00560035862b800d60a86003580ac800d616be003584bd800d618a60035811c823c2005707c10015c011c00570af50015c02ac0057024b0015c1a1400570a6f0015c150400570b190015c2b340057015d0015c1cc41135002980a1800a6065600298126800a6026e00298290800a6179a00298039800a6004e00298115800a612fe002984df800a609c202828011c003c004704330011c0164004700190011c0db4004701430011c01ec004703790011c0df4004703ef0011c16940047005f0011c016c0047005d0011c08740047032b0011c08ec004707e10011c0ddc00470c0f0011c008c0053007f0014c00a4005701810015c00ac006b06ad001ac2b1c006b07c1001ac271c006b0a9d001ac2be41035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36d0004c0dc4001303750004c303c001303550004c01bc001302310004c1084001305870004c17740013024b0004c197c00130a5f0004c04b4001300790004c01dc001303910004c1f84001303770004c0dcc0013024d0004c0ef4001309d10004c08bc001302f30004c0bdc001300810004c251c001306590004c0eec001301cb0004c00140013) (ReplayFast.packedGroup 0 0x2e085a08668004c0e3c0013))))
def a22 : List (Nat × Nat) := [(0,0x7e826410004101d8074030011), (2,0xe283fc1fa0f1077033c16e09f), (4,0x5d12aa07141fa0f106002dc15c09f042020008203e01d80c003a011), (5,0x3ab1c0c1c80c004001e40d404101680a4040008), (20,0x5d10e2830417c0b705782000e204d02080a002200c), (21,0xaa8110028013c08a030014808003a011), (30,0xd5e1c50b803f813c08003f01c40c804f026010405201e), (79,0x1abc2e00f804001e00e20640278134060029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1692 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1692 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1692 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1692 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1692 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1692 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1692 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1692 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1692 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1692 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1692 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1692 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1692 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1692 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1692 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1692 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1692 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1692 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1692 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1692 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1692 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1692 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1692 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1692 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1692 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1692 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1692 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1692 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1692 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1692 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1692 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1692 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1692 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1692 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1692 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1692 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1692 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1692 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1692 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1692 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1692 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1692 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1692 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1692 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1692 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1692 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1692 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1692 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1692 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1692 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1692 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1692 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1692 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1692 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1692 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1692 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1692 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1692 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1692 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1692 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1692 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1692 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1692 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1692 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1692 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1692 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1692 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1692 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1692 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1692 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1692 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1692 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1692 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1692 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1692 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1692 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1692 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1692 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1692 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1692 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1692 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1692 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1692 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1692 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1692 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1692 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1692 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1692 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1692 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1692 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1692 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1692 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1692 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1692 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1692 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1692 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1692 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1692 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1692 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1692 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1692 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1692 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1692 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1692 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1692 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1692 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1692 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1692 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1692 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1692 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1692 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1692 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1692 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1692 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1692 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1692 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1692 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1692 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1692 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1692 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1692 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1692 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1692 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1692 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1692 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1692 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1692 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1692 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1692 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1692 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1692 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1692 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1692 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1692 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1692 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1692 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1692 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1692 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1692 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1692 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1692 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1692 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1692 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1692 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1692 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1692 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1692 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1692 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1692 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1692 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1692 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1692 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1692 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1692 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1692 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1692 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1692 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1692 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1692 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1692 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1692 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1692 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1692 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1692 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1692 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1692 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1692 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1692 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1692 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1692 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1692 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1692 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1692 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 2, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1692 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11074) : outRef i%2≠0 → outRef i/2<1692 ∧ newAt (outRef i/2)=i := by
  by_cases he0_87 : i<5568
  · by_cases he0_43 : i<2752
    · by_cases he0_21 : i<1344
      · by_cases he0_10 : i<640
        · by_cases he0_5 : i<320
          · by_cases he0_2 : i<128
            · by_cases he0_1 : i<64
              · have h := routePg0 ⟨i-0,by omega⟩
                rw [show 0+(i-0)=i by omega] at h
                exact h
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
            · by_cases he2_3 : i<192
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
              · by_cases he3_4 : i<256
                · have h := routePg3 ⟨i-192,by omega⟩
                  rw [show 192+(i-192)=i by omega] at h
                  exact h
                · have h := routePg4 ⟨i-256,by omega⟩
                  rw [show 256+(i-256)=i by omega] at h
                  exact h
          · by_cases he5_7 : i<448
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
            · by_cases he7_8 : i<512
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · by_cases he8_9 : i<576
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
        · by_cases he10_15 : i<960
          · by_cases he10_12 : i<768
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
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
          · by_cases he15_18 : i<1152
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
      · by_cases he21_32 : i<2048
        · by_cases he21_26 : i<1664
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
          · by_cases he26_29 : i<1856
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · by_cases he27_28 : i<1792
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · by_cases he30_31 : i<1984
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
        · by_cases he32_37 : i<2368
          · by_cases he32_34 : i<2176
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
          · by_cases he37_40 : i<2560
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
    · by_cases he43_65 : i<4160
      · by_cases he43_54 : i<3456
        · by_cases he43_48 : i<3072
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · by_cases he46_47 : i<3008
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
          · by_cases he48_51 : i<3264
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
        · by_cases he54_59 : i<3776
          · by_cases he54_56 : i<3584
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · by_cases he57_58 : i<3712
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
          · by_cases he59_62 : i<3968
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
      · by_cases he65_76 : i<4864
        · by_cases he65_70 : i<4480
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
          · by_cases he70_73 : i<4672
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
        · by_cases he76_81 : i<5184
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · by_cases he79_80 : i<5120
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
          · by_cases he81_84 : i<5376
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
  · by_cases he87_130 : i<8320
    · by_cases he87_108 : i<6912
      · by_cases he87_97 : i<6208
        · by_cases he87_92 : i<5888
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
        · by_cases he97_102 : i<6528
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
          · by_cases he102_105 : i<6720
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
      · by_cases he108_119 : i<7616
        · by_cases he108_113 : i<7232
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
          · by_cases he113_116 : i<7424
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
        · by_cases he119_124 : i<7936
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
          · by_cases he124_127 : i<8128
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
    · by_cases he130_152 : i<9728
      · by_cases he130_141 : i<9024
        · by_cases he130_135 : i<8640
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
          · by_cases he135_138 : i<8832
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
        · by_cases he141_146 : i<9344
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
          · by_cases he146_149 : i<9536
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
      · by_cases he152_163 : i<10432
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
          · by_cases he157_160 : i<10240
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
        · by_cases he163_168 : i<10752
          · by_cases he163_165 : i<10560
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
          · by_cases he168_171 : i<10944
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
            · by_cases he171_172 : i<11008
              · have h := routePg171 ⟨i-10944,by omega⟩
                rw [show 10944+(i-10944)=i by omega] at h
                exact h
              · by_cases he172_173 : i<11072
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11074 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11074 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11074 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11074 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11074 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11074 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11074 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11074 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11074 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11074 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11074 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11074 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11074 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11074 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11074 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11074 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11074 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11074 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11074 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11074 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11074 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11074 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11074 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11074 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11074 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11074 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 28, newAt (1664+i.val)<11074 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1692) : newAt i<11074 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
