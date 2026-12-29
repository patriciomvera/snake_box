import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xb9d0ab08190a3080d0a1428075b1ac8b3199e2669996666899609bc107cc650d70c600d68c5d995c2df29001f628cc1f428bc2ce158055e15b41d90cd0333157c557155832e0cb442c106442604d813404cc41a105841504c012f0c8c31f0c782eb0b942da0b582d504b012a04981ca else (if page < 2 then 0x99c054c5a016ea598165d5ba03745b9d6e60bb821059f567c060417f59516533a90ea352793459aae6a19a2267d31bd20c31aa6aa9a826959a1e66d27e50ae29088522178883455e69f9a5268699ee66c997057115c10a59a4e68599ea66b996d2030db91ff0db11fc9a1267999aa65a else 0x9ace6a99a766909a0e6759999866648d86864919739aca69c99d1854615591866495be56bd5bd9b526b19a9e69b9a3a68199cd83a60f190565c94d653994d553953685e997a84ad52b24acd1bf46f16dc3b2579436acda85ca4db860dcc002ff56d22ff96d423248d123288cd5b1e68b)) else (if page < 4 then 0x57355d3572a0e95759fa653d94fa53cd4fe53d54f953d1f0c7c85f2e8b59e1f788232774d22ef72a228f8a15e7f7ac1e647b3de6e7fbe1ac8391d1d83820dc7f11c027eedf3f7265da17875bed6fa5d077415d046f95b346ccdb307255ca47259b296c99b246c8db22663e6e39b5a6bf else (if page < 5 then 0x90de42d8f7e3e096f65be8f96378967e37496766368c0e31295ce30f95c662b88d25ba87a6187964618e85f2596973618a97ce0b6829a56d82c256482ce5db7d51f4d958df50963df5296925605dbd75b5d9575f5ed57c25ed17c75f05d3c9529c22950d67859de528871e1c58321562 else 0x46b506626fc9c341701734164172415cfe826f415705589b804a252059399c966fd9b2664d97465c195a649591a644990763f18be61ad85660f982d60457e65b89689591d536506d38a4b1d21447510bc419cfd13b8cdbd31dcc15293c9cb23d858310cc3780bc8187938a493927e42c))) else (if page < 9 then (if page < 7 then 0x97d257a97c9fcd9781fd095325da7e4653a7e4a53997265dd97325c885b646f85763588232402820e2f17dc9f9489a9f8b92fe4627e3a26591763ef6e11b836d61f8a6d59f866d55d0373ddcf573b5bec6ca1b256f75b2c6c7580f637980e637596c5a1d826602cd9c4a9cbe25268bee else (if page < 8 then 0x2850c2e9c397a105b5bc97379ce026a09a526909a3268899e26a89a1267c9a04c8926d452977763558045c6990b5b11982663a46c55f63ff52519bb66b670c9c2e70a9c227059c127039c0a6ff00b9df77c602a830e633b8ea49de5889fa0974a5d18cc257e8a5e62e8a5a54f98b657b else 0x7749c2877d227596e619d867c3fd8885c817145c357505c2d888e3d08f523d27125e2a78e1ba588f22a38cea24967c59f072da5fa90f42908c580875e5deeb0ef12bf40ddf5702323f494d19cd8db25374739f3a8c1e7104550a777f69df567bc028968419e88a03bb67f5b4b479e067)) else (if page < 11 then (if page < 10 then 0x99c2bb0af15ec0eb450a0a710390fa83e80a7829b547c40b088449a12904c3140c49714842200e1c26c257c26625fc3b308a9b76927a4a171164979261f7e7d99d516ea5fb088965b809c1e2c7f6e4b978b5fd36ea9ba76c79c6171aa51d7909c7d91720d592f24ba7f81c430a9e100 else 0x5be8353926c6965fae491273dcd78e19d528c781ea09e897d0a8438507001220484120426109b426509647b504c412c9b526d11f541441233164a2006f411e424c3150c581be8daa22489fa48971a5c6c70383f99185cc782ea3fb6b7dcc697197ca92653fe1c4158d363a58c0d324af) else (if page < 12 then 0x63123322f591663b58a030b0a711405895809584963e34d1a2f5d0b242c5bf248358a40ef82bf1d302be114483c1bba7155cca44f02243a596bd8c39498075022014c818444f0e4db1841fe7185fb022990c49e578ba4510869f6e70a57f55b157785c6d26f453184452413245fc90e5 else 0x9750ec52e780905dc83fa42f98c9256c2d203084421ca013c0e3424112a501e05a608921547f41f5c85f53b827f74e41fc0f5035208f096825cd1d941d82ab05b85c716b8a969665e9c127499927d44c8267011d08743f428d834613504ed0a7c345456da4108dc1427d54b340d455e0)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8c5d06826f884770482603f0a31909e4b245b7c2726300ec092d883812ca39b02582847755b1974221e0939558c4d91ca15c286792c88e543450fe43f94dbf675a2541ae118765a23cb07fd7be118496d975408472f03d10fddb1307bcc0f65b414103b4b7a4de5fe3153d37a6388505 else (if page < 15 then 0xf30e943ac0d8f05760bb3111a18091219308cc2d3218c6cc0cac15a0cf5d4e8434b5b0cf198b86ee61c8610d8277d9c36147cfa04d7c548065c17550506d23a39c2f8b39c6274a1b39678e05e64be5c3013004a7b2221468dd9e968cda387231a352479a3a673c09108c050e2cd4223 else 0x7a31b3e40a1f3836611ea6c0d1070c3d8c848a62e478ed60264d849c086e183750c47d829613207c487b09565e52925ade796d6463f1238e7cf59351639c6f761c2759c3dcc21614536036c6e611817701e6c6c90e30532121c5001a5d1591b284ae45614eb151038e0a503f30a80283)) else (if page < 17 then 0x22226fd43ba6fc1b7c1e9458cc2b7dbd9f2022d63602362157c5c39a9221a3b887264592c9e728d4c8fd814603480bd76188626426b845e47b01d6b8621d6c75c21318875a2598c23ec886a3c68eada2389f21ec9699fcf8a1e5b3657261b975e5e6970a61a411598350ca71b7e91bfd else (if page < 18 then 0x48a802f0eb8b3216c0a713f256a8786de1a0bce56c92141ee6cf618f792e07802f9aa57c9808389055d07a762f57c59e94638de975d2d76874aa0f10a5432a6e7c22692a9a3c1a0d03110022a47f8855d3b0db3c72de4ed440976d1d750146fe1e0a745616b639178e74019e441a8c95 else 0x3dfca00431d0ef7b4e1f37cd9f0d8a98494937138f697a2a17bf13623b38c307b68f157a457b712e434f7b19ee76281e8a70f1b476d39a4278a5d3f6ce1ded72d20357a9d0477c3a54153f004d3ea0a01012c9c86c7dbb16fbcfa57159f5672255d4090ddbb3f28fcf1264fbe5378189))) else (if page < 22 then (if page < 20 then 0x1af47340e50b75360e30587c9ed17ca00018748b3a8ed9b4f4d05e86794debb8f55e7788581440d1c14745901e32d9230c7d8484f6e0649d82ca25b8b8dbd07604f8c3e7207f21e215996b88820e84802755c0ae02c43a78c1a27f721c8d778e9aa602156a31abc19b1ab205b8e44b1f else (if page < 21 then 0x5d4a0ca8414a9712d5e3f59d22ed85700f253b08a7119805804486a1014c516052c19c216c3636b81e6311c82480c29a5100a47b61cb06a420962ec5d8c7680add4f05ee86b61ad1774215050f080436582794f17c3e4121a2dc780ab54123e91a2982adee9470613a3a747363ab52a9 else 0x21f4409642078d1e3878c22a089279247ce02710e90ffe2eb0f607cf10f46a343402fb21946d80b302dd2085d6a781a1c223048b95db8889026c0947bc878f0e542f51f581a444187d420b419007b01a20e043f57a7ded4094873e1f3073a08713a48728ee01acdb54850db718588471)) else (if page < 24 then (if page < 23 then 0x1710631178865218445ab5a7c6222b08dea438cff237e922533290ff2b389463ce935a4d7a0ad0e3d270478051b12b121d37c52f826b10f443f4b627c8cbea43449ce4371efd7a484be8d5059c17b4bdd8171e33132644e7f20392921087021d87fa1c587391f948a91c542fa21a0867 else 0x45253206215719343ce522c7457855dd31f45225a393c64f093c977a55e493f44fc94440410034488c8d2a50dda4bace1b6674ab349a52674991261494124b491114645113152bd96c05af0cbd4be4e2a5d1d7465d14cee33a4ce25c597124bc4e244c713184c6912844b0cac4508fec) else (if page < 25 then 0x3c4a4e723cc0d79399ad80985f3112a1b6f6e0850c26c5bb346e450b79288625c800d013800ec4589f225b2807209700b92e2d63584d5802737563962ec383670640d4d70c8b69580d80efce4c328141082bcebf08d47a302b64ef505c6153e245ff2a2467493a09c16464d0e19d56c3 else 0x9c7877a2dd0e78016562b1e2c69534dcd2c3d9474a1c9c73b34600eb1c5c0c73d98d1939907350310efb1c7472a3e4851d697d7573994f6769bc9b005f0e5c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x25c07471d355c04c45bd79b5a6d63bc10e484026d69b584d101414e912a95b89b583a5842cb9c7290b8c787085611e84c09b582d001443f9036c0012dd41fb4c480a118ec5f145f487907e9186277e46b441c8fc49e59b070992bb2f904371d047982f9c2ea11352ba53859ab92aa4a3 else (if page < 2 then 0x9b5851008b04cd4dba6d6018e6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6028a6d69b585939b599b39b580a936626d649766d69b5a6d69b5a5229b5a6d69b5897102746ea3ba21de9b5a6d69b5a6d69b58f156ca074e9b5a6d69b5a6d62dd899c else 0x9b5a6d69b5a6d69b5a6d69b587dc12c471e9b5a6d69b5a6d69b58eef092e6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d60e366d69b597619b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6)) else (if page < 4 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b583bb9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d61aaa6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b58ee29b5a6d69b5a6d66c9e6d69b5a6d69b5a6d69b5a6d6 else (if page < 5 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d61aa26d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d610ee6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d623526d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5876e9b5a6d69b5a6d69b5a6d6094e6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6))) else (if page < 9 then (if page < 7 then 0x9b5a6d69b5a6d69b5a6d62dde6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else (if page < 8 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d609466d69b5833b9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b586ab9b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d60cf26d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6)) else (if page < 11 then (if page < 10 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6) else (if page < 12 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else (if page < 15 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6)) else (if page < 17 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else (if page < 18 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6))) else (if page < 22 then (if page < 20 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else (if page < 21 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6)) else (if page < 24 then (if page < 23 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6) else (if page < 25 then 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6 else 0x9b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d69b5a6d6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3480a404a009ce037017809f7017809c00f9c06e029013ee029013801f380bc052027dc05e029013e10108074023080740320118403e01d00cc7c23b1f08cc7c2231d08cc742237404201d00af4036015006db01d807c037d807c03600bb603b00e806fb00e806c017d807c03a01b8c8446100c80540135c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805f1008803c0134409e011007e202f008803e780bc03e00f9e01f007801e7807c01e00bbc03e00f005cf017804401f3c03e011007de01f008803ef008803c017f008803c017b409a02d006e202d0088036680b403a00d9a02d00680166807401a005b403a00d002cd016804401b3403a011006da01d0088036d008803400bd008803400b6807401a00bb402200d005f402200d005e902480a401324052019004c9014804401324032011004d20190088026480a40120059201900480172011004801648064012007,0xace0aa00a720a450a1709ea09bc098f09610934090708f108db08c508af0899086b083f081107e407b60789075c0746071906eb06be069006630636060905db05ae05800552052404f704c9049b046e0441041503e703ba038c035e0330030302d502a7027a024d022101f401c7019b016d013f011100e300b60088005a002e0000) else (if page < 2 then (0x29e119a703380dc05e028013c08c00ede051027811ef814409e04bda05d0268116e814409a045ba051026812e7813409600bd604f026812ed813c09a04bb204902280267812408e007ce04f024811eb813c092047ca04d02280166812408a005ca04d0248116a8134092045fe03f017807ff01d80bc03ffc07e03b01bfe03b01b80be7612f9d84b67611f9d8476ec0f603b00ddd81ec07602bbb01d80ac03737097cdc25b37094cdc23f3708ccd80ec03e01c00dc06402600b5b81dc06e027b701b809c02f880b4052011c405e029008e202f0168047101780b40532f096cbc2532f08fcbc23b2f08ccbc223bc05e027007e202f013803f101780ac04f2d094cb423f2d08ecb42332d088eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847e5211d94846652111,0x98e0978091408e608b8088a085c082e080007d207a407760748071a06ec06be069006620634060605d905ab057e05680552053c052604f704c804990483046d04570441042b03c703980369033c030f02e202b5029f02890273025d02470231020301d601a90193017d01670151013b010d00e000b2008500580042002c00160000) else (0x2fe12fbf84b6fe129bf847efe11dbf8466fe1118103f81bc0bf0207f03b81be040fe07b02fc081fc0f606f8103f81ec0ef7d097df42537d08cc081f40ea05d8103e81ec0bb0207d03d81b6040fe07d03dff03d81ac077f40f605b01dfd03d81ac077790a7de425f79096de42537908fde423b7908cc081e40d20598103c81d40b30207903a81a6040fe07903bff03b815c06ffc0ee06701bf903b815c06fe40ee06701bff037813c05ffc0de067027ff03781ac09ff40da04d016ed032813405bb40d604d016f90348124053a40ca049014f90348194093fc0be04f00fff02f816c09ff40ba04d00edd02a813403bf40ba05b026e102e816c03b020790308167c8164092019b20550248067c81640aa049b20570248067c81640ae049a204d02480470814409e011a204f02480468813c09a011a204f02681269e11f,0x9de09c809b2099c09860970095a0944091508e608b7088808590843082d081707e807b9078a075b072d06ff06d106bb06a5068f06790663064d0637060805d905aa057b054d051f04f104c3049504670439040b03dd03af03810353032502f702c9029b026d023f021101e201b401860158012a00fc00ce00a00072004400160000))) else (if page < 4 then (0xfb05d826c077f60bb05580eeec15609b01dfd82ec15609bfb05f82ec077ec0be05c02dc1640a604b7b82dc12e037f705b829c06f6e0a704b80dfdc17e0b701bdf82dc12e037bf05b829c06f720b704b80dfc41620a9048f882c415a091f105882bc123e20b105782a6c415e0a7047d882bc15608feb05d82bc157760af055822fc41d20b1054d882a414a089e705b82bc14fce0af054829f84142099048f0828413a091a104e8264123c20a104f82468413e099048d0827c13a099e106f828413fb60bb04f826eec13e09b045ed82ec13a09bbb04f8274137ae0b704f825edc13e097043eb82dc132097f106882c4123a20a1048822744142091046e782bc13e08fcf057823c10f5e09f047821f3c15e08f045e7827c11e08baf04f823c1173e091047821f3413a08d042d6827411a085ad048823410b42099048822724152099044d48264122089c9054822410b52099044821724122089042d4824411208599048822410b0207f03e81e6fe179bf853efe13b,0xb9c0b6d0b3e0b0f0ae00ab10a5b0a2c09fd09ce099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba018b015c012d00fe00cf00a000710042002c00160000) else (if page < 5 then (0x3fc1ee0e705bfc83dc1ae0b7f10748344163e20ed06882c7c41da0e9068f883bc1d20d1f107783b4163fa0f107682b7f41e20ed066f883b41d60adf107683ac19bfa0f107683afc41d20c9054fc83c41d20a9f907883a4193e20e907382a7c41d20e7064fc83c41d20e7e106e8344143c20dd06c8347841be0cf04ffe83741aa09dfd06e835419bfa0e106e8277841ba0cd04efe83841ba0cdfd07083741abc20dd06d8277f41c20dd06dfc83841b2099e106c8324133f20e106c8327841b20d504cf083641aa0c9e106c835c133f20e106c835fc41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419e091f1070834419fe20d10678327b81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b7c19e08f027ef833c18e04fd1067823c09fbe0d1067813f4419e0c7027ed833c19608be706b833c18fce0c9063821f5c19e0c9063ea833418a045d5064831408baa0cd0648317fc17e0af04fdf82ec15e09ffa05f02f01760b2055026af81780bb05902a813403a,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c50496044003ea0394033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (0xe406e029ea0259402bc8057280b404b6809400b94052025a404a005b40520259c0475403a015e805400b900a8017a01900ad4012005e283138a044808207fc0fffa07dfb03dfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05dd902ceb815f540aba2051c9024e3811efc07f72039b1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130a005ff07d83dc17ffa0fb06d82eff41f60eb05dfb839c1ae0b7,0x61c05fc05e805d505c205a10581056005400520050d04ec04cd04ae048f0470045a0444042e0419040403ef03da03c503b0039b03860371035c03470332031d030802f302de02c902b4029f028a02750260024b02360221020c01f701e201cd01b801a3018e01790164014f013a0125011000fb00e600d100bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x7d83741b7ba0db065ef83741b7ae0c704bfb837c1afb20d704bec835c18fbe0d906bea831412bba0d5062ec835412bb20d5062ee83641abb60d7db06aeb8357f417a09dfd05e82eef417609dbd05d82b7e4172099f905c82dee416e099b905b82a7d01780b80590290129ea095f5052d28257d417bea0b9b904adc8296f4173720b3ad0528216a414a085d504a82175413a0959d04a8217541320959904a82166c11e08bcb046822eac11a08b8f046822e9c11e087a50448216541120858b043c582161c10bf40ea055fa075032f903a8157c81d40cbf40f2075de067023f702c815fa81740abe80b403be80ec05bc80a4033e4072037e406e019,0x7d307b1078f076d074b0729070706e506c306a1067f065d063b0619060405ef05da05b80596057405520530050e04ec04ca0481046c04570442042d0418040303ee03d903c403a20380035e033c031a02f802d602b402920270024e022c020a01e801d301be01a90188016701460125010400e300c200a100810061004100200000) else (if page < 8 then (0x136037819c07c03801b80c802de80d803e01d80c005a02a012006b761abfab1c0c1c807f037819009f7903a00f0070032014807400bcc0ce064031c10db40ce066032c115d40da066032c1157903a00f007003201200526e07401e00e006402400a4bc0e803c01c00c80480149681d007803801900900292903a00f007003201200522207401e00e006402400a5fc0e803c01c00c80480148f81d007803801900900291903a00f007003201200523a07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051ac0d0e0ce02772c38183900c9b68d620d402a6b03438330099d58e5a0ea03568832e8320091da41f80f803e01e3b583e00f1c405d710075c405b71006ddac1fc07eed60fc03e6b0344eae343e8832fe8632ee362fde342fcdfa2e9df82e8da62bfd54043021000c004ee05d82c015e0a604778833c17c0af05502465006502480e00520260044e80f403e01e00ec05401afc076839c1980ac8003c41d80e806802be3c04f01f008003e01a00b5f80fe07a03b01b80bc03ede05f028013e09a04b7e83d41abf20f506af783ac157da0eb065f7839c14fee0ef073f4839c14fd20e7063f5839f7c1b60cb,0xda50d410cd20cba0c610bfd0bc10b850b490af20a9b0a4409ed0996093f08e80891083a07e307b1077f074d071b06e906b706850653062105e205bd05a70591057b05650540051b050304eb04d304bb04a3048b0473045b0443040403bb0372031b02c40288023e01e7019001470125010300e100bf009d007b0059003700220000) else (0x37817c09f04d025811da00b00488238118088ee05802bc1540a60477702f81600af055029a000f107703b01d00d0fe06f83681ac0ce04f7f03801be0da06b027a5806c01800b405400c8003841b80d80680283a01b00d00648310111b00b8050026412c088d0058028012208e0446802c01400910470233401600a004882301110007083781b00d00504001e20ec07403401610007883b81d80d00584001e20ee0740340161b00b80500264128088c0050827813809804870030014209e04e024320150098048022410dd00b805802a414c0a4f807483981c80c80547e03b41d40e406602b3b01780b005682a8149980ac04e0234114084cc056024011a08a0426602b0138090046822a000fd07d03b01b90007c83a01aa0c505c4600ea0580100064011ce0cf05f02dc1600af05555400f804401e004d620d5030817c09f0007883841b80d805002463803b00f807403200ceac70303e81b40cc02d96013407803001680a8049b00b8050026412c094aa802f00f803c009c4059c001fe0e106a834019e0c5c805402601120860424001fa0f4078837015b0007083781aa0d0062f5638183900f206a03480a6000f107703a01c20af048c001e20ee0760340153c08d632e03700f806e03001780a80536a013809800e0062000f807083701a80d00640280131dc0be05782a814c08ecc04e024011a08a0425540050018009fc0e006f83681ac0ceaa8085005001bc41c20de06e03601417807603700f807403200ccc056027011e08d0426803141600a004882165e07f03701b00d604a01d80abf41aa0bc05c02c8148099,0x1256120d11c4117b113210e8109f1056100c0fc20f790f300ee70e9e0e550e0b0dc10d770d2d0ce40c9b0c520c090bc00b770b2e0ae50a9c0a530a0a09cd0983093908e308a40865080e07c40778072106d806990683062c05e30599054f04f6049f0455043d03d9039a032902e002970265021c01ea01a1014c010300ba00560000))) else (if page < 11 then (if page < 10 then (0x23005801c006402c0140045200d00580280124088008a401a00b005002481180117c03e81e80e806c02e00f23805c01e00740340140064b80dc03e01800bc04c00e9401a007002901300900112c03600f006002d01500925806c01e00b40540240064b007803001680a804800c9401a007003001480900112801c00c00520260120022f007903b01d00d005801c5300d805c028013408800c88014004001100700300111e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d1e01f008003e01a00b003a5c06e01f00c005e02a007440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e017007802000e80680291c02e00f004001d00a003220050018008002200c0046e031417809d04d0216000fd07a03c41d60bb8003f41f40f407602ef8417009904b02501110007e83d01d80dc05dc001fa0fa07a0370177e80dc06c0354188094dc05e028013a09a04a6e02f013a09a04a02333815c090047822810dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e0260121f00c005c82d81500988003f41e80ec06e02f3801800a104f0260121c00c00508278138098ce057027811e08a04357027812008f045021b10148094046022010bd00b80548298148088e805c02c01520a40447603701a00cd0650313001620ae05602a0121b00d006483181880888003e41ec0f407402e3e81bc0dc06d83281350007e83e81e80ec05e4001fa0fa07a0370179f00d906b0350190098b8050026412c0940444a00d00300148098011f80dd06d035019809c,0x13e2138b133412dd1286122f11d81181112a10d3107c10250fce0f770f200ec90e720e1b0dc40d6d0d160cbf0c680c110bba0b630b0c0ab50a5e0a0709be0974092a08e10897084d080407bb0772072906e00696064c060205b90570052604dd0494044b040203b90370032702de0295024c020201b9016f012500dc009300490000) else (0x343833819804e02671006002f014808003e019005ff83f41f20dc05dc600b002900f806402c011e046af02d01580a90007e83d01c20db05dc600b00370100074032016ed05702b015608a8003c41d80d006782c015fc20bc04e826812808ccb05702b015728034019c060029008801e3005801b808003e01900447009a03c01000740340149400dc06002d01480980111002480c004001100700325e046013005801c008003d2408802400a0030010005968110048014006002000b29022009002800c00400169207603701a00ce0460135e40ec06e034019c08c026a781d80dc068033811804d2f03b01b80d0067023009a5a07a03701b00d604a0154b40e806c03401940880249481d00d806803281100497903a01700b005502200529a07402e01600aa04400a5fc0f406e03601ac09402abf81d00d806803281100497f022009002800c0040016fa07a02f01700b604a00d4640ec05e02c015c08c0168c811804c016007002000f19022009002800c00400163a07603701a00ce04601347409402a00d003801800b8f812805401a00700300171f023009802c00e004001e000f107703a01a00adf907083781b80d00507b03c41ce0cf064829bf41e80f10708334177ce0b805802a4148088e706482dc1520a40445b82c01520a404c821e5803b01780b405200c8003f41f40ec05cef827813809b0457e835414009d04d7f03dc1cc0d605b7202b01500a50426d027813809b0457e03e01ea0e406a71019e04f8003fc1fa0f406e02ee000f107703a01a00c005702a01200308f01fc09e03e010007c034011bf01fc0ec06e02d813c07c03b96013407602f01680a403b0007e83c41dc0e806783363805c01e008003a014005c001fa0f4078837019a0bc,0x13fa13bb1357131b12c41285123b11e411a81151110810d91082102b0fd40f7d0f260ecf0e780e210dca0d730d1c0cc50c6e0c170bc00b690b120abb0a640a0d09b6095f090808b1085a080307ac075506fe06b4066b062205d90590054704fe04b40477043b03ff03c30387034b030f02ec02a2022401c0015c010500ae00570000)) else (if page < 12 then (0x6b103501980c90007f03f01e20e806803381980b005702b3f819c09e04901b80a4048019e201b80d802f01680a75881fc0be05400ff100fe067027812407c02900b5540148064014009eae6b1d62023d62013aa811002800c005e02000e8044011f00c005e02a013008003e01a00b003b8807f03e80838807d02a80e004802000f8077e81e80d805502680f007003201200671a02b8150037013e362e882b8150037013ec02dc140099048821f1a02b815803b015eb107001838811901800b404802000e80640195500520110050026aa044009e049018008003a011aa8019008802801355022005002680c0040019008803a5806c02680f006002d0120046aa044009e04d0180080032011e7c6edeac70303e81b40cc04d8003e41ec0e106a82e2aa013c02200f0025540880140092030017808002200cf907883b81d80e8070833fb51abc0d40660327101c80d4066032018bd58e0655409701b80c803e01800bc05a00e002554017804401e004a004901e00c005a02a010004400bc408003e41d00d805002662004f02480c0040019008803ac013c06002901000640280110067101c80d406403141092e02780f807603001780b404dda8e07ac40b405602a44009e0300100044018008ff07e83e41b00b78f017807c03b010007c03a0168003841bc0d8068030013c0980487c83d81e80f10708360171e00c004001d00d005002200e0060023841b60bb0500274129c20b00488238118088d620d702d01532f8320091a2419c04ed120cc0265f805600b2fc02a0051b6c1b405ac680b601b63405700bb5883581a805602a5fa05602a0058028,0x12a7127511ea1188113e10ff109b105c1044102c10140fa10f260ef60e920e160dd70d8b0d420d030cde0c6d0c2e0bc80b890b160ab20a4c0a3409e8099e095f08ec08960857080d0773073406c5066e060a059b055104ed04d504a3044c041003ac033b02e5026a022101d801a60181015c0137011200ed00c800a3007e003f0000) else (0x1ac0cba1c506aeb102f815009e01fd0058028012408c030014808003355009e02f0078013b81cc0de06b034019e0ca064013a5806c01e00c005a02900663405b02b8150027eac70307303900cc0648f81d007803201880a404001900b0052aa014009e03b0180074032011004d5409700f806e02f01500a4022004bc05801f00dc05201f00c804401de807c03b01800b405401f00e8047801800a404c02000e804401c005dc03e01d80c005e02d0120038019780b003e010007c0320160070022e00f807803700f80740340190077903b01d00d005801800a404c024e204b0238030016808003a005e203d01980c806282f0170099ca04d02480f007002d0148046aa044009e04901800b4040011aa8110028013c05a02901000465c06e02780f806e02f0148047a01b00b7054828013208801bcbc0b003001480980400190047e83b81d60cf05d82b41172801b80c005202400c801e3805c01d808003e01d00647009a03b010007403200b88014005a02000880380111802c00dc04001f00c80523005802b80dc04001900a4b00fa06501800b40552803c81940600290134a006e02f01680a40112c01800b405401d002dd204e0240038010ba4098048006002174813c09800f0063f41f40f10708337f41aa09d04d02478807601c00c005e026010007c02c00ee806801e00e00640300148098048014ec06801f00dc0640300148098048016f403e01e00ec06002f015009803400ee806c034019408803c01c00c8048014e804401e00e006402400a0030010005e006002901300900400110070030011a007803801800b40540290130032fc0b703f81e80dc03700f806c02f2e01f00ec06002f01300440171e02f00f807602000f807401d2e03700dc06002f014807c01d2803c812406002901200225803b01800b4048011005ee03600ec06e02f01680a7701980bc056028013a09404802137014007c0300178098040011007002230038010006402c011002f101f2091aa81c401800bc05a01f00e80663803b016808003a019005df00fa07a032817009a03c,0x17a91777173816c9168a161a15c31584153814ba144713d4136512f61288121911aa113b10cc106810040fa20f3c0ed60e720e0f0dab0d550cfe0ca70c500bf90ba20b4b0b010ab70a6d0a2309e409a50966092a08ee087007f4077806fc068006040589051a04a9044503e1037d032602cf027a020a018e0137011400ae00570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xe907382f816e0b005782aafd17441580a8012dd204f027013001e00acb80dc03e01780a804c011de05f028013e09a043ca006e02f0148090022008ba409e04e0260120021fd07703b01d60ca05d82aa3007902480dc04001f00c80223804d01d808003a01a00ceb103c81a80d2049e806c03401940b0050026812407001900b00238181c80d406603271007e01f8003f41e80eb06e02f25806c01e00b4054024008c780bc037017808003e01900771017e0afba055408f02ec13a09b01f008002c0110027102f206801800a40400190047101bc09f04d025811dc407203501980c50427101f40be05e023c117c405f827f880ff05fdd004f027012006102e016009e03e01df5638181bc0c804f017eb0278130097044e89080039019e0b003e01c0099740120010ba009800c5d004f007ae80270039740b4e022ba45a90115d22d3827804401ebb04f826c10c084d906a82f01700b20525540e204bc06002d00e80640232e03f81ac07603701800bc053ac40e7fe0fd07883a01a00cf0584b80dc03e01800bc05201f003c001c20d5067831414004ffa04f02680c005a02000e804401d1802c012405202000c80532f87141abac4aa814e06701b80bc054028013c09a00e0027703a41ce0b005782b011c08a8e017004001d00d0033700f807803701780b40540290064001fa0ec07203301900c505e02123005801c0080032014003eb103c81680b2019ed610007d03b017607903af803801800b405402000c8058022005aa81c408f00bc05602000f80123007902a80dc04001f00ce8706701fc0de064017fc03801b20c804c6b10a703380dc06402f01500a004f024803b5881fc0de064017cf824411e0659700f807603001780b404c00e,0x13cc1376133712eb1294124b11f411a8115210ee109710580fc20f830f600f160ebf0e5b0e380dab0d470cfd0cb30c690c460c230ba30b570b1b0ab50a900a6b0a460a2109fc09d70998095c091308ad0849083107db0777072006b1065a0635059b053804ee047f040e03b70378031f02a4023e01e7019b015f00d2009300640000) else (if page < 15 then (0x23e03001680a804001d00d00338813603c815c07002600fc7c0ce05802b813c06e01f9601b009a03001680a403b1801b80a404001f00c8016000fd076037014009d04d4e80fe06b01e00ec05e01ade05d82dc14009f0470213b01b80bc05a0290070022000fe070835418a0a004f71003e01d00c804401c008aa81c408f007c032011004cb80fe04f01b80bc052011e201d805e02900f8064023c408f008003e019007002f0014809804001900b00178811e00f806402200bfd07882b41540910466a83141760a004f82763006102480a403a0198e00ec03a019008802f9f83f81f007e03c7101fa0db055027fec1ee0ef0724001c20de06c034013bf40f407403600e0064030016809004201df105f02bc1540a60476002dc13c09c04c82581280900444b80fe04f01f00c005e02a00776b0e203f81f8020e200fc05f8d038812e07882b80dc03e018003ae800b404a012005001afc15503880910128016fc02b0150090018f902f013c09203e01b807c0320119701b809e03e01780a804c01ff106782bc12208c0447101e20ad054f882e01520a60520223880fa05e02bc13a08bd0058028012208e042f203301900c505c02801320880427c83c41c20de0680280133ac438807c03c01c3ec1be0d606a5d004c00dc0440170050012bf00dc0320170050013c419a0a9050027c123f20f1070835019e0c905057827c11e084de05f028013e09604482127c12208f04267827c11e084c905482281139e0910478212bf15540259e0af04782122810c084d625d004f021009e00f0025802800e006002000c805002200e0044b80dc03e01780a805200ebc04901d80dc03e01d00cec02800c005a02a0088038018008,0x1376131212bb1264120d11b6115f110810b2105e10070fb00f570f000ea90e520dfe0db40d6b0d220cd80c8e0c4f0c120be30b990b100ac70a5709f309b40991091e08d20886084707d80774072b06fb06b20668061f05af0559051a04eb0492044603fd03a70378032202f302c4029502660241021201f00197011b00c4006f0000) else (0x1c20cd05802bc132091ce057027811e085d5e12807f03e00fc06a03200c005e0290127e83e41e20cf05782478813a03f816c05401de204e80ba05b01f00ab880ee06782c015e084cbc1c40a003001500300145d02bf155023009e04c02400b00370056b10e201ec0e00660326362e887101e202e0167101e20af054f101fe0e406702f01600af055027813a090e200f75887101c008103e01c23c03e01d808003e01d00b003ae8027013005001c005802200e0060022000fc07b83841ba0d406802770017809e04e826813009404802322004f02680c005a020008803b681b20c904ceb03341760ad0500276aa04a023003701800a404001900b001e5c06e02780f806002f01500462005001800b404001d0088022000f907b03a01b174013c09801b805f901980c806282f01700b205202138419209904b0247880fe060027807f97818009e04c0240043dc0e8073835c18c0b7057c001e20ee0738324160091d621c403f01f00e17481380980480054021d00b00548298111d80b005682a811974023009c04c00e004001600476a3a09abfa81c20de06a03401980cb064028013008ab5055504800480218d016c0ac054012408a03e01d80c005e00eaa8111037017807c030017808003e01900255408802100a004f02280c005a02000c80477014007c03b01780b404001d008803bb81ce0de06b834019e0cc063013b8812e08f01dc06002f010007c0232808c00dc060029013007c032011bc05c01f00ec04001f00e8038019e40ce04f02480f806e030017803b6013407c03b01780b404c0110076801f00ec07002f01680a404c00e9404600600290130080032016008ff034013c07603701780b40533701b80c005202600f8064023780b803e01d807c03a0190076e026811407603701780b4053c20bb05b82bc14e09f04200deaa071025c08503700c005e00edc03e01d80bc05a0290070032780ec06e02f01680a403e008fe06b027813407602d0120033f819c09e04901b80a4048008e204740d00300148080032008,0x173916f016b4162715de1594154a150014a7142713db138f135f12d412be1272120e118e112a10ba105610270fde0f5e0efa0e960e590e1a0daa0d6e0d310ce50c8f0c380bf90bad0b710b350acf0aaa0a2009e1095408c7083a07be074e06dd066c05fd058e051f04b0043f03dd0379031702b5025201ec018a012800c600640000))) else (if page < 17 then (0x5d00e2038413202f0168047589740aab7e8ba21c407880b0051da8d5e5d02aaf102f205801800a4040019008ca00d003701800a4022007e204b009a02f01680a6e802e813809001f00ec06002f0168080035be0db05e028013a094cc05802b014009c04c824411c08a0425a8048013c05e01200780135887100f807001fd54027807c01e004fd07883841bc0d70648283c41ce0e405f02dc15e0aa048f100dc05c01800bc03e01d0088033f41e20e60708334177c00dc06603001780bb056027413609804a0240109fe0f1070836019a0a0e203fc1fa0f18003f41e80df06c8350179c4060027c132091e203c415e0ade203e41e20c0008f101c209f04ce002f816e0a004f8267880e104e8267b81c80de06a034019e0c9047013a000f9070833c19a0a0e203f41f20f1e406782f815e0aa0530212e8071013a01e0084001c20cd05d8274123ac0cd05d828013a08ce106e835813bb80d605d828013a08cdf06e03581780a004e8233880e104f8276000f907083701a00cf05078839017c0af0548238109f20f107503a6e816c0b38003e41c20de06803341410007c83c41dc0e40680334161e20ef07202bfb81c80be05802bc15208e04275639683d81dc0ea074039018c0a6e106f835013fc20df06a033f7c1ba0d404bf5039016e0a9053f883bc1c80cfeae072ff07883bc1c9fa0e106e835be41c20da06ced03581a9d40e60725d2096027012006c02680f006002d0126b10e202040fc078e200cfb41cff880e705f02e01600a9052025b880f605f02a412c087,0x11af1156113110e510b3104f0ff80fae0f210ed80e5b0e020dc30d840d2e0ccb0c5a0c110b6d0b240af40a9d0a600a3009f309c3097a094a08da08900860080a07cb07810738070906c0066a063a05e3058d055e053c04e50481045203ef037c034d031e02ef02b30284026c023d020e01df01bd019b011b00dc00c600ae004a0000) else (if page < 18 then (0x18d03880f101700b2aa026412208900300138811c010007c03a0140067100fe07901780a403e01d00cdd208e02ec13e09b048013407602000c8042e8071012201c00c5d00e20384120021cbe0fe07e83841b009f0478138091fc0e1067828413e08ffe07e838419e0a104f823efc02a0130090004f083681b20c98003f41d80e106f03701a00c905df100ec05801c00bc04001900a001f3815c0900478216000fd07a03ac1c209d8003c41dc0ec068030015c0ac0487403841a00c906302a413355022004f02680c005a0200088012000f907a03c41d00e406603141320848003f41e20cf06282b41238d0aa812e05702b015007f02780f801c004f1075039016e0b00548292000fd07883981760af05580ef841be0dd06a034016009c04d8246000f907a039c16e0a98003f41e20e406802f816e0af0550246000fd070837819e099048f101fa0f1070837813e091032c001fa0e106f0340132091e4070835019e0cd057821009ddc0e4070835019e0cd047013bb01780bb05802b414808bea066032c1377e02200ac04e02400a00300100022500ec05a02900e804401c00be2835410b74013809802780e006002000b00440180088003f41e80e606e0314179b00c805b82a014009904a0240109c4016804c0232803c819c06e03001480925806c01d80c005e02d0067c03bc1d20e406402a3e01ee0d906a032013155038812e09400bc052011007eaf07f017c0a804f00fe7027812008f042e60314158090046822ae807101f20e10606362e8871016002e0147e82f409dc409600bc05a02400e8046aa008f601920b804c8258128087e203b81bc0d0067831811db80cd05e02ec13a094045c001fa0fa06a82f013b97438a0cc06401975881fc0be054027f703ac1bc0d6068033c19008e045e402a012008f04482134013407803801800b40540290135d00e2038403c01c,0x1565152614da1483141f13921353131412a11258120211c31194112310b21076102c0fbb0f650ef20e740e1d0d900d3a0cd60c660c1c0b9e0b470ae30a8c0a2909c60970094108ce086c084907bc076506f506c5066e061705ce0585051f04d30497044e040f03c303a1034a033202dc0285022f01e501a6016700f700ae003f0000) else (0x6b10e203e40c0020e061c409b03e00f807001f009802d8d83880f101700b00517e03880f101600a3880f107082bc13e0918003f41c20d506802f01700b2052028388100078838419e0af048c001e20e106482dc152091f807583a41900a8ba01c408f027812203e010006002c00e8003fc1f40f6078839017d8d8ba212e05702b015004f01f00ec06e030ff078839019e0af04f8244109f00e9072032018e0a88003f41e20ee07203401580a9048eaf07f01bc0c804f017e5d0e283f80be04f00ff1027412c03580f806002d012006b880e1067827c1238d023c0ae04f027013004f01f00ec06e0208003841a80cf066826412300070835419e0c504c824409f974ba01c508f02700bc03e010007c03200eec06002d012008003a019005f101fa0f10708274123c4078834019c0cc06403141600ae05002472e87141e20d10678183c41c20cf0568264123a00b0057828013a0910446202a413a091042f8832416e0a904882178a10007e83d01e20d505002741280900424001fa0f9078836818a0a004c8250121a00a9050024411c08cd0052828012208e042f101c20d4050027c11dc20d5068033819a0c4046022b601aa0b7050027c133e20cf054828013a0919601ec0d603c01800b4049e20e706482dc152091f507403541a00c906378839c19e0c905c82dc06f7403880c0048808802e00a00265e0e2030015802c010f6b0e204d81fc0f801f009802d5f806e01f00b80280097403880e102a8057880f5066032014808c0440217b01760b0056824410d6e0a004c8250122087e1056827812a0910148087880fd06c02b414009e04e0264111c20da05b828013209604a4c82441140898003f41d80dc05d82c015a03bdc06801f00c005e0290130038011a00b005682801320910477082b413c0980488086e80278138098010ee02f00f805e02a014807c0340160075d004f02600c2021ba011804f027013005801be5d0e28330190005,0x163315f41581153514f614ac142e13d71380134412c4126d11e0117d113410c31077102b0fba0f7d0ef00e990e350da80d470cfd0c720c260bdd0b870b4b0b020a7709f909b00967091d08ba0871082807d10788073f06e90683063705d10585054604e20499045003fa03890333030402a0023101db0192015300d70098003f0000)))) else (if page < 22 then (if page < 20 then (0x11c02e013407601d00c80463c07f02780ec03e01d008ee02f014807c0320110067100fe05b015008003e019c005402781300280108077f41e20ee0708334153c407f83c41c80e104ff083241600ad04f824788100078833415a091e203fc1e20e40708353fc1fa0f106782dc13f1c02680ec03e01d00cfe83c41c20cd05d82c3c41d40b7054824410b8d03880f104800c405fc20c905802b4132091e106482e0132094048f101e20e10568274123fa0f907883b81a00b0f106682bc140099048fc83c41c20de06482823003700f80640220059600ec05a029008802e3803b00f8074022005e201b80d002f01680a78811e00f80740220078e018409a02d00e8066000f907a03c41b00a9d706482dc14009904a5540e200bc05a029008ed833417609d042fe83e41e20e905dc001f20f606a8267141580a8052fe83c41c80e106802bc153b00b704c8250110087fd07882c015a0a404676b0e203c40f0020ed61c407883b81c20de06c03581a80d005f0083880ee06f03601ae0d0067832415e0999601f409a03001680a8023c408003f41e20e406e033c15a09de203fc1e20e4070833fb51abcba01c409704b006002f01680462004d02480c00520200088032200fd07c03c41dc0e407003701aa0c005e02ec16e0b005482740760300100047880fd076037015a09d04a0232e8071028203e01800bc04001f0088012aa04780bc03b01b808003e01100268832e844015209904481340600200088033880fd07d83b81d00e406a033c153c407e83ec1dc0e8072035019e0a6e807383541a00cf06482232e87141aa05102780478a10007e83c41a00cf05782a41380908003f41f20f1074039019e0c504c8212e9027805e022009004401e004cba1c506a8130091ac0d0e11c07e83841ba03b0100074032011bf05540e204b025011c08c03c4070030010007403200a0036b032e847023010007083781aa0d001d80e004001d00c8046000f1070837819a0a004cf142000ff07e83b81bc0b7057eb12e91554130018,0x170d16b6165f160b15b4155e151514cb1482143813ee13a5135b131212c9127d123411eb11a11158110f10c6107c10320fe80f9e0f540f0a0ec00e770e2b0def0db30d760d470cf10ca80c5f0c200b860b080ab10a4009f609760912081207ae072e06bb062e05bd054c04f604aa042c03ae03480309027c01bb00fa00a3003f0000) else (if page < 21 then (0x3b81bc0d0067832815c09e048022809dfa0eb05f02ec1640aa04d4001fe0fd06a831414009e04edd00e2027403c018d6211e02a013c07c03b010007c03200eeac70332e87142000ff07e83e41e20e4070030013a0908003fc1fa0f907883801aa0c505e0117c41d40e406b833c16e0b1054c001fc0fd06a831417409daa811e02f013c076037010007c009bc0d806b83381900b705802b814e0a404b021806f740aa81c408f0470230110070827407c0380180046e807142200cc064030009e030010007402200eafc5540e2014007003000e80640280110070013ab1c0caa812e032013c07c03b01800bc0095500e803c01d80e006e02400e8068032011ba055408c02701300370148080014004d625540e284b80dc03e01780b405200eba01c404f026005a0290110080022005aa81c409404600600290100064014006aa812e094019407603701800bc052011dc04f01f00ec06002f016808003a00be203701b00d506603201780a50427083301920b80580280138099048ec028013407802d014808002200ec205002680f006001d00a004401155038812808c00c005202000c802b841980c905802801380990488212bf071023c02000f806401c0060026801f00dc05e02a014809003e011bc04f02680f807603000f80740233c09204501680a404001d00c80479f87101fc0fc06001e00400118003f41e20ee07203401600a9f107203841a80cf064823809d740aaa1c409600c005a01d008e340e203c416209102680a4011e20d005b82a414009904880de000f1070833c18a09d04c813eaa071025e0300148074032011e204a006002d0148074032011f107383901bc0cf065032409d55022208501d80dc05a029008e501d80dc06002f01680a401d28034012406e029012001e5803001780b404801d005ff83f41f20f106d0314133e20e105b82a413209101bc001fa0f106783141520918003fc1e20e406f02ec16f1803c812404001900a0047a81d00e405b82c015208894019406e03001780a4011fe0cf057828013e084018f082b413c09103e00a4043fe0e405b82c015e08e0424001fa0e106f033c19a099fd078838419a0bb05002471a07102580ae056013405300070835019e0c905002767407d02d80f807602a00fdd02aa071013001f00e80466c0b603c815c07603700fdfc0fe06b027813407602d,0x1aca1a4d19f71993195418d4182017a2173f16e8167515d1152a149013f6136912dc125c11dc115c10dc105c0fe00f6f0eff0e900e210dae0d3e0ccb0c5c0bed0b7e0b180ab40a5109eb0985092208be085807f40791072b06c90672061b05c5056f051804c1046a041403bd0367031102bb0264020e01b5015e010700ae00570000) else (0xe806ed2e815503880e104e80f807003001780b4023d58e061c408003f41e20e403f81e40ea04f02680b4019d58e0610007e83c41c80bb03c81d40d5ac03880ce06002a413c09802f00f807003001780b404001f008f1019c0c0057027813807d03a017807003001780b404001f008eb10e204b01fa0f1072038419e0c005702a412007601c00c005c02d010007c023740aa81c4096838413a03e01c00c0023ac438812c036019809a0300168046000fd07883901a00cf064831c1800ae05602431a07101f00e106002b813c07c03c81c006002d01400800237e03880c005480f806002f016809c04001f00c80440097e82000fd07883901c20cf05800b0051c409603f41e20ed07202c015202d0150032000fd07883901c20cf05802a75887100e005b01f00c005a02a0100074019ac03880ce06002b813809801800b4050020008df82aa07101800a901800bc05a02000e806402200ebf05540e2030015203001780b404a02000e80640230007f03f41e20e4070833c1920c005b82b815809f0480138058028ba05540e203c417c0af01c00c005a029010007c03a011005756381955038812e09403900f203e01780a40237e0aa81c406002a40a003001780b404e02000c8046aa07100a003001780a404c02000e804401c009d1065d2fc035416e0a804f8240022009aa81c508803541800ac0540140040011fd06a831413e09d04677039017c0bb05b82c015e08ee203b81c80cf05802bc13fc407f030015e07e0188047880ce06002b809c031008d55067030009d9783880c004f027005e02d008dd02aa07100a004f01c00c003a0190088012bf155038805001800bc03a01900a0044009e20ea07202dc1520a4048d540e2014009a03e01800bc05a02000f8046aa07101e20af02800e006002d01480800320110065540e2014007c03001780b4040019008803001555038811f07882bc06002d014808002355009a02d006801b1a07101e202e0145540e204641e20af01c00c005a02901000472f071018009c0108046aa04600b0037010006401a00a00371025c03e01800bc05a011003d5400e804401a0068003c41dc0c004800f807603001780b404c0200088038019a20cba0fd07883b816009101e00e006002d01500a404c00ce203f81fa0e006a83381980b005602a414009f04e0247880f107202bc13e091ba01c402780c005a0290100074022008d5e5f80e203f81e204f02480f806002f01680a804001d008eaf07f013c09203e01c00c005e029013008002374038811f07882bc06002d014808003a011e200f806002f014809804001d0088038018008d601c407f03f41f00f107203801aa0cf06002bc13809001f00c3880fd07d83c41c80cf057827ff81c00d506002780be01fe200c005e02d0148074032011e203d01780a904a0217f41aa0bc05c02c814809dda06a032416e099042c001fa0f4076035417609da004d01e00c005a02a012008002200e,0x216820c1200d1f8d1ebf1df31cf11c711bfe1b661aa519f1197118e6188217f5175b16b4160d1534147313d91332129812181198114f10ec1095103e0fe70fb50f4f0ec20e350ddf0d520cab0c110b910b520b130a860a3a09c709630924086507a406f206a80628056704cd044003a802da0276022001bc0172011c00d3007c0000))) else (if page < 24 then (if page < 23 then (0x18009c0480070021800ae04800b80218009e0480078021980c00480130021800a804800a0021800980480060021980c80600130091800ac04800b0021800ac04c00b0031800ac04f00b003d800ac05400b0051800ac016008f0015c09e017007b0015c0ac01700b30015c09c01700730015c0a801700a30015c09801700630015c02e009eb132f07141c00c005d02d81580a804f024007c020d6265e0e283fc1fa0f107703401800ba05602a00f203e017f141fe0fd078839018003f017c001fa0e106f03641a0099fe06c02780f806002f01680a801c00ce284001fa0f106a8300059ac438a0d506603001740b604801e40c203e01e00ec06002f0157d03701ac09e04d01f00ec05e02900770235787100fa079027809003e01d00c803b880f1072030015809102700b8059c407883901c20c0048813805c01ed601c4078839018009102700bba013c07c03c01d80e006402f01680a404c014e203f41e20e4070830012204e01700a3c416209101700a3880fd07883901c20c004880f805c02c00e8067f41e20e407082ec15a091d601c407883901c20c004881f005c0198003f41e20e4070830017609102700b0051ac0d0e0fd07883901c20bb054824407c03b00f8074032016bf40f10588244058028fd07883b81c80e105602a41230007e83841a00cf04c8246f00f807603001780b404c02000f806801d0007e83c41c80d005d82c015b7403880c000f0060021c408f03f01e20e4070830013c0900178080021c409b01e40ae03e0130067e41e20e10668280133c407c83c41c20b005682a01400990487100f406e01f00bc05402900d003a000f907403841aa0b8e204001f20e805802a412fc409603d01e20c005e025012006c0140040019fa0f1077038419a0c905de340e203c4062029008e5e0e203c41c20c0057827c120029008dd12aa87102500f1070830017c0a804f80c005c020008f0235797403880f1057815009e03001680a404001f00e804758955038812907c01f00e003001680a404001d008e5e0e203c41800af04e02601200290100046e8155038812f070827407c0380180046aa071018009e04e026412002f01500a404001f00e8046e8155038812904e026005202000e806802200aeac7032aa07102f20e403c80bc052011eac7032aa071026e0e403c80bc052011,0x1a751a3919fd19c119851949190d18d118951859181d17e117b21776173a16fe16c21686165715b014ef148b143413b8136112931217118a111910a810420fac0f2e0ef20e5a0e040d840cf90c380bec0b890b320aa90a4509f90961090a08c1084307d2078807310699064305f7057704c30402035b02ce024e019a010000800000) else (0x55506002a00515541800ae0176350e202c00e6060aaa0cc0600132aa830013801caaa0c004f007aaa8300130018c004f024009e02f007e603201800ba01d7141980c806002b805dc506603201800a801471419d8dc181978c6a0c0cb80c0e2813b2f030017403ac005400a0027800a803980a30015802c009fe03000f8023cc0600130047900c005401200518009e04e00780398009e04c0078031800a804f00a003d900c0057012005d900c004f012003dfc0fc06001f80f9800a804c00a0031fc0c005601f8059f80c005601f0059f00c005601e0059800ac03980b3381800ac02700b3301800ac02600b3201800ac02400b3f81800a803f00a3f01800a803e00a30015c07301766030013004c00c7f032018007e0247c03201800780246002b013802c00e67030015c04e01767030013c04e00f7f033818007e0277e033818007c0277c033818007802767030013804e00e66030013804c00e64030013804800e7f033018007e0267c033018007802666030015c04c01766030013c04c00f7f030015c07e0177c030015c0780177e030015c07c01766030015004c01467030015004e0146002a013802800e7c03001500780146002a0050023,0xdd30da10d6f0d300cfe0ccc0c9a0c680c1f0be30b990b4f0b390b210afc0ae40ace0a9c0a6d0a3e0a0f09e009b10975093908fd08c108850849080d07d107950759071d06ee06b20676063a05fe05c205930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00e300a7006b002f0000)) else (if page < 25 then (0x6892e804001fa0e106f034013c09c04c01fc09e03b01c00dc041c507883901a80c0ed60fe07e0300102011aa811f01800b405202000f8074032004f107203801a80c0e204001fa0f1072037819e0af04f8213ab1c0c2220e403c813407603801800b40520110047101fc0fd07883901c00c00578246e8071023c0a004882140bc03e00f806001dc407a02b4132085e204001fa0f106a033413a085eac7030e204001fa0f107703901a00ae01780b40540290076340e202b815008103f81e409e02d00a7e83c41760ad048821afa07403601a00ca04d02480a65c03e01b80bc05a02a014803a000fd07883b819e0cd06002b81580909401e409203701780a40238d03880ae05602a009e04daa81c403f81d80bc050027813407002f015007c0320160025d00e2047812205e017808003e00eaa81c403701780a004f02680bc05402000f80138807f03c813c09202f01680a6000fd07883901a00bb05682471a07102000fd07883b81c80d005702b012204d024eb12e8027812006e03201840a004d01f00c005e02d0070012fc155415809c048014007803001000440115500a004f01d80dc06002d0148080022004c680b605702a00fe06102780c003e019d6265e0e283fc1fa0f107703401800ba05702b015007901f4001fa0db05d828013b740aaa0fe07c038018008102a4001fa0f407503301960bc04565e0e283f41f20f107203301900c004881fc07fdac1fc0f80408186fc04001e20e4068033c17c0af054026012008402800b40400110070033c41c80c00407e83e41e20ee07203401760b7cbc1c5070830012207f01f80bee8028412201e00e78839019e0cc06282d815e0a004c8244109974ba05540e282700dc05e01f00f005e029010007c03a0190026b1088838417c09f04701e407803b010007403200ce283c41c20d506001f003de20e406002ec16e09c01600a00397e01e20e406782f815e09004702100630007e83841bc0dc06802672f03001740b601f807e2004f026808003a01100700235884780a804f01d80dc04001f008f56381955010806e032014009203e01780b404001f0088013b51554181da83880c005702400639783880c001700b0021c407f03f01f00c003c00832f07101800ac01580a0021c20ce060013803c018aaa0c00480042aa87141aa0c0c0057027013002e00aeb0066030015807d036e5e0e2030013801ccbc0c00480042aa8320180048,0x1b8f1ac11a841a3819b8197c18fe185717e61759171c16b815f71577152e14ca146613e81391133812771204116a110610a20ffb0f3a0ead0e200da00cdf0c950c2f0bcb0b310af20a0a09db0978091208d30849077b06d4067d060d058d053604ea048604130352032d02e10295023e01e5019c016a013800ef00a3006400320000) else (0x3b59c0cd625d10e203c41c80e106a030010808103c813c05202000feb12aa07101e20af02f013c05a029010007c02355038811e07702bc10808103c817809e029012008003e019ba00f10720350180084027808003fac4aa817e0a704402000fd078838419c0c906002b80fe07602f015009e03e01700b405002000880380097e07e83c41c20cd05481fc0ec05e01f5d00e203f81e20e106a030013a098040813c05202000f80474497403880fe07c03c41c208102780a404001f00c8058023e20e406a0300130090027808003e01dd125d10e203f41e20e106002400fe07602780bc04001f00ef883901a80c004c821009e020c681c407f03c418009e04e026412004f017808003a011e201fc09e02f014807c03a011eac7032fd1744aa81c408003f41e20e403f81d80bc04f01f00bc05202000e80472f96a038810007883b81c80e106f835012007602780f805a029012008003e01dcbe5d00e204b025011007e83c41dc0e106002b013209002780a404001f0025540e2047c0ec03801800b404001f00e80475897e0aa81c40bf04b025010007e83c41be0dc06a02e012007f03c81d809e03e014804400997c1e20e406f0350180099048013c04197cb501c408003c41dc0e407083781a80be04c82400ec04f01680a404802000f80774497441e20e406a030013209002780bc04001fd1211c07e83841ba03b00f807402355038812c09400b405201100265f2e807102000fd07883841bc0c0057026412007f02780b8041a24aa81c407e83c41c207f03b013c07c02f010007c03a0118e03f41c20dd06002b807602e00f8074023e20e406a03001220840106340e204b815c0ac014803b841bc0bb05b827c1220848003b81c20de06a034019e0a0047013b2f97401fa0f107082ec13c09c04c01fc0f207602f013c076037010007f4483c41c80df06a030015c099048813c041c4078839015e0910426362e8871015c0a804081fc0f204f01680535887102000fd07883900fe07903b016009e04d02480b400bc403f81d809e03001780a804001f,0x177e16a31609154814d51385130712461185110810470fe40f300ecc0dca0cc80bd30b460a1d099d088e07f40781071b064d058c050104ab045203fc037e0296020901bf013200710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1636 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10014 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000080000000000000000000200000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002001200100001000000000000001202000000000080000000020180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10015 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10015 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10015 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10015 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10015 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10015 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10015 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10015 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10015 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10015 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10015 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10015 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10015 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10015 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10015 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10015 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10015 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10015 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10015 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10015 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10015 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10015 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10015 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10015 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10015 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 36, refAt (1600+i.val)<10015 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1636) : refAt i<10015 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10015, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1636) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10015, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1636
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf78310803de018e00f78277803de01ee04c8807dc007401f706c3007dc0b9401f703bf007dc0c0401f70807007dc1f9401f703c3007dc190c01f707df007dc018c01f703e5007dc012401f70757039f40116003a004582e880116008a00fb83ab803ee00ae00fb8045803ee01e205348064c0074019303bf0064c1b0c019303010064c0f14019303c30064c010c019305a50064c22d4019300630064c014c019300810064c024c019300490064c1d5c13110043800e8010e0ba2004383368010e0eae004380458010e0a660043804b8010e059a0470800dc032c00370cb3000dc31dc00370c7d000dc27b4003703c3000dc0efc00370c37000dc0b74003700fb000dc0eac003703af000dc2f94003703b5000dc0ee40037041d000dc16a400370745000dc26d4003703bd000dc04fc003700d7000dc03240037001b0021c01cc008700b30021c04d4008707670021c05fc008700a30021c142400870043012dc002404b7069503264010e0166004381df8010e00e60043801b8010e17ce004381d88010e075a004381d58010e075e004385f28010e076a004381dc8010e0bde0043835d8010e078a004385f98010e0c62004384e28010e106a004384108010e07b20043820c8010e04e2004382998010e15a605ea800dc032400370c7d000dc03ec003703ab000dc0ebc00370be5000dc0ed4003703b9000dc1074003705a9000dc26d400370c77000dc27b400370745000dc0efc003702ff000dc032c00370cb3000dc0f14003703c3000dc0f0400370be7000dc1fac003703db000dc02d400370827000dc048400370bf5000dc2f3c00370aad000dc00240037001b0021c02dc008700150021c158c00870043012dc02040ca5001b80048006e17ea001b805a8006e05fe001b83048006e0956001b86248006e022a001b80828006e1792001b858b82e42002b0009000ac02d4002b02ef000ac0efc002b02ff000ac0f04002b0049000ac02dc002b061f000ac006c002b001502084075e016a01d78586828ba0243082100da4032618ee00c9863e8032613da00c9807d80326075600c981d78032617ca00c981da80326077200c9820e803260b5200c981de80326136a00c983a280326054e00c9806580326196600c9864980326078a00c981e180326078200c981df80326186e00c9816e8032617ce00c981d880326075a00c985bd8032616ea00c9841a803260da200c98410803260c6a00c983dd80326036a00c986428032616fa00c982ef8032607b200c98138803260192012181578048613ce01218595804861222012182c78048604660121812d804861026012182c980486036e0121808a804860d4a012181ca8048600ca08f68064c31dc01930c7d0064c27b40193041d0064c16a4019303bd0064c04d4019303c30064c0efc019300d70064c30dc019309b50064c04fc01930be70064c0ec4019303ad0064c17bc019306bb0064c17c4019305ed0064c0bfc019308070064c1f94019300c90090c048403af088900ebc1a5403af031500ebc01fc03af04f500ebc1ac403af086b00ebc108c03af03f70273401fe077e007f817f801fe100e007f83f2801fe02a2007f8326801fe07d6007f803f8139a01930c770064c31f4019309ed0064c16a4019303bd0064c04d4019303c30064c0efc019300d70064c30dc019309b50064c04fc019307450064c0bfc019308070064c1f94019303c50064c0b74019301d70064c106c019304f50064c1ac4019300c9029dc21ac0a770afb029dc0e5c0a7702f101f14075e181a01d781e18075e077e01d7806b8075e014e01d780528075e02fe01d780558075e072e01d785258075e05ae01d783228075e0c5e0b78807dc31f401f703bf007dc0bfc01f700cb007dc32cc01f70c93007dc31dc01f709ed007dc0f1401f70c37007dc0b7401f70be3007dc0ecc01f703b7007dc1b1401f706c1007dc1b0c01f70881007dc20d401f70821007dc002401f701b5007dc050c01f70743007dc00dc01f70073007dc02cc01f70a97007dc2a4c01f7001f007dc004c01f70879007dc300401f70bf9007dc1d1401f70233007dc09bc01f7024d04734004e006e001380598004e0d86001380048004e0e86001381df8004e00e6001385498004e002600fb817f803ee0cca00fb844a803ee146200fb855f803ee154a00fb852f803ee0e4600fb8328803ee01f6053a80dac1b44036b03c500dac0f0c036b03c100dac0efc036b082700dac1e34036b071b00dac1054036b01d700dac07ec036b070b00dac06d40dad0143863e8050e0012014381718050e11fe014385f28050e076a014381dc8050e083a014382d48050e136a0143863b8050e13da014383a28050e10fa014381728050e078a014381e18050e186e0143816e8050e16ca014381388050e0a660143800c8050e055e014384f38050e1656014384888050e1726014381198050e0582014382c98050e13fe014380328286a00330009000cc0b94003303bf000cc0bfc00330807000cc1f9400330abf000cc0bc40033001900a1c1694028705af00a1c050c07c9053381da814ce057205338082814ce020e053382c7814ce0b26053381268239a05c700b5054d4032e196600cb86498032e18ee00cb863e8032e13da00cb81e28032e078600cb81df8032e186e00cb85f38032e076200cb814f8032e0dca00cb86608032e075600cb81d78032e17ca00cb81da8032e077200cb820e8032e0b5200cb83a28032e136a00cb81de8032e024600cb809f8032e198e00cb81eb8032e10f600cb83f48032e07b600cb85f88032e026a00cb80448032e190200cb81578032e016200cb84f38032e181a00cb85ba8032e0b1e00cb80238032e0dbe00cb84fc8032e00d200cb80548032e02f200cb834a8032e09b600cb81cb8032e0cc200cb83208032e00f600cb806580b8e05c605338208814ce156205338078814ca198f0c370663c31f4198f0cc10663c0eac198f03af0663c2f94198f03b50663c0ee4198f041d0663c16a4198f09b50663c331c18ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c301f5c0c0407d703c101f5c02dc07d7007b01f5c2a94116903e583ab80f96011e03e5805381f4204b70037012dc1d0c04b70511012dc0f0c04b70089012dc2b8404b706b3012dc107404b70747012dc0ef40b5100f78361803de05ca00f7863e803de077e00f78180803de18ee00f7844e803de13da00f78403803de0fca00f781e2803de078600f7861b803de05ba00f785f3803de155e00f784bd803de07b600f785fe803de16ba00f785d8803de171e00f785c6803de17ca00f7800e803de102e00f782f3803de076a00f785c5803de077200f7820e803de019200f78157803de13ce00f785c9803de020a00f7857e803de008a00f7807d803de0b8600f7817a803de14c200f781f4803de07ba) (ReplayFast.packedGroup 2 0xfde006e03f783a180fde0d8603f781e280fde078603f7812d80fde12f203f781d780fde17ca03f781da80fde077203f7820e80fde0b5203f783a280fde077a03f7809a80fde07ca03f782e880fde07d603f7830580fde020a03f7829980fde04de058e81f5c0efc07d7))))
def a0 : List (Nat × Nat) := [(9,0x1740aa81c404e026009e02f014808003a011), (10,0x5540e200b405202000c805c02200e), (12,0x5d02aa0710102079028013c0600290100074032011), (13,0x7883901a80c0042013c052020), (33,0x197caa810007e83841bc0bb02780ec06002d00e8064022009), (34,0xaa804f02680ec06202d00e8064022009), (63,0xe204bc0f207603a01600600290130080032014), (100,0xcbe5f82e8155038810007e83c41c20de04e026009e030016808003a011), (101,0x7883901a80c0042013c04001f), (123,0x17401e20e406f03501800ae04e026009e02e014008003a011), (125,0x5d00e2027013007402800b404001d009004401c008), (144,0xe203c41c80e106a02bc13e084), (161,0xba00f107203781a80c0057013c05c0290100074032011), (218,0xe203c41c80e106f02bc13e084), (235,0x35895503880f803e01c005a0290100074032011), (301,0x2aa07101fc0c0057027013004f01800bc05a0280100074032011), (369,0x5d00e2013c05a0290100074022008), (498,0xdc04f01f00ec06002f00e806402200b), (501,0x5d02aa071013809802780c005e0270100074022008), (507,0x1740aa81c408003f81e20e106f030015c09c04c013c06002f014008003a011), (665,0xcbe10007e83b01c20de05d814409e011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a48079c206401e70c370079c0b7401e708df0079c11dc01e7041f0079c1c3401e709b10079c25941121002f863e800be18ee002f8427800be0d82002f84f6800be0f8a002f8425800be0d7e002f844e800be1926002f8362800be0036002f81e1800be186e002f816e800be17c6002f81d9800be076e002f8017803ce016600f38019803ce013e00f3843c803ce158600f383a2803ce077a00f38115803ce103e00f38507803ce184600f385fc803ce058200f3800f803ce10c200f380b881e7a013f06bf004fc1b14013f00b3004fc1b04013f0033004fc0efc013f02ff004fc01cc013f0665004fc1f14013f03c3004fc2f8c013f03b3004fc0edc013f0895004fc2c1c013f06bd004fc023c013f0091004fc1a3c013f03a9004fc1754013f0411004fc021c013f00a9004fc02fc013f0923004fc285c013f0531004fc1aac013f0925004fc0c3c0b79002f863e800be18ee002f8427800be0d82002f8425800be0d7e002f8649800be0d8a002f800d800be013e002f8413800be10a6002f8017803ce055e00f3805a803ce0fe60bba8017c31f4005f0c930017c1b14005f0c770017c212c005f06bf0017c213c005f06c10017c027c005f08530017c006c005f07e50017c00bc01e7087d0079c2b0c01e703b90079c1c3401e708c30079c28ec01e703b50079c2fe401e70c010079c2f9401e7010b0079c003401e703af0625400be18fa002f8649800be0d8a002f863b800be1096002f835f800be109e002f8360800be013e002f8429800be0dba002f81df800be05fe002f844e800be100e002f83f2800be0786002f861b800be01e6002f801780506087a0141856c805060baa014181788050613a20141817480506177e014180428050607ba014180a0813aa01e70c7d0079c324c01e706c50079c31dc01e7084b0079c1afc01e7084f0079c1b0401e7009f0079c214c01e708270079c27b401e707c50079c006c01e703c30079c30dc01e702dd0079c032c01e70bbb0079c23fc01e70bc30079c08ac01e7081f0079c1c3401e708c30079c2f9401e705e70079c28ec01e70bb90079c0ed401e70bc10079c164c01e7001f0079c308c01e705610079c018c193900cb836e8032e077e00cb817f8032e0fca00cb81e18032e078200cb816e8032e003a00cb854a8032e15b200cb830b8032e0fc200cb84e98032e117200cb80458032e016e00cb804b8032e012600cb83338032e0c3a00cb83238032e09a600cb80b68032e02be00cb81648032e01e600cb85d18032e172e00cb828282f1a013f02a7004fc006c013f0c93004fc31dc013f0c7d004fc27b4013f03c5004fc0f0c013f0c37004fc0b74013f0be7004fc0f6c013f0ba7004fc2e3c013f022b004fc207c013f05e7004fc2e2c013f0a0f004fc308c013f0b55004fc1b54013f0b93004fc204c013f0c95004fc007c013f0063004fc027c019702af0065c2cac0e75009f863b8027e174e009f81158027e134e009f85e58027e1476009f81078027e0522009f82488027e051604d4800dc324c00370c77000dc31f4003709ed000dc10b4003703c5000dc0f0c003703c1000dc30dc003702dd000dc2f9c003703b1000dc32cc003700cb000dc006c013f04ab004fc0eac013f03d7004fc21ec013f03af004fc1fa4013f0351004fc2f94013f03db004fc0ed4013f0743004fc0224013f03b9004fc1074013f05a9004fc1d14013f09b5004fc0ef4013f013f004fc04d4013f0023004fc00dc013f00b1004fc1f44013f017f004fc028c013f07d9004fc163c013f022f004fc27d4013f024d004fc18bc013f085f004fc32f4013f0751004fc0a14013f01f7004fc0e2c013f02c3004fc07d4013f080f004fc0dd409590023863b8008e18fa002384f68008e076a002381dc8008e083a002382d48008e077a0023809a8008e186e002384da8008e027e002381df8008e0606002383a28008e17ce002381d88008e075a002382f78008e0d76002382f88008e0bda002383a18008e100e002383f28008e078a002381e18008e05ba002381688008e181a002385bd8008e16ea0023841a8008e0c6a002383dd8008e0046009f81578027e13ce009f82c78027e0052009f857e8027e0a6a009f84358027e013e03ed817a80fb607ba03ed81f6814ee07c6053b8264814ee164a053b8284814ee023a05a6829ac00a40a6b03bf029ac0ed40a6b03b9029ac10740a6b05a9029ac26d40a6b0303029ac0f0c0a6b0089029ac201c0a6b07e5029ac0f040a6b00f1029ac14ec0a6b00b7029ac01ec0a6b053502b1c10440ac704cd02b1c0bd407bd053b809a814ee0e86053b83f2814ee0786053b826d814ee014e053b80bf814ee018a053b8264814ee0a12053b8592814ee023a05a6829ac0a2c0a6b02a5029ac01ec0a6b07b9029ac10440a6b0267029ac00140b2500f18014803c60c0600f1802b803c601e205348011c04d4004705ed0011c0f0c004700890011c1d0c004703c10011c0efc0047053b0011c16ac004704d70011c02dc0047086b0011c0bd40047002302b1c0efc0ac70ae302b1c1a540ac705d702b9414ee0786053b83a1814ee026a053b852a814ee077e053b8181814ee014e053b80bf814ee015a053b8284814ee0cb6053b834a814ee11ca04108255c006c095700cb0255c32cc09570c930255c31dc09570c7d0255c27b4095707e50255c0f14095703c30255c0f04095703bf0255c30dc095702dd0255c1b14095706c10255c1b0c095708810255c20d4095708210255c0484095703010255c0b94095700f70255c1d0c095700370255c0fdc095702af0255c278c09570c170255c2f94095707450255c0ef4095703b50255c279c095701350255c0ee40957058f0255c21f4095701050255c007c0957041b0255c174409570c1f0255c1f7c095700630255c028c095700b70255c1594095700c7037c4106e003e041b801b8106e0eae041b80478106e00ae041b8078814d207ef051101fbc0fdc0837087d020dc0ee408370ae1020dc0ed408370979020dc2f94075d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c30017c30dc005f02dd0017c2f9c005f03b10017c212c005f084f0017c1afc005f07c50017c1b04005f002f0079c03cc02bf087f00afc00cc02bf097900afc0ebc02bf0be500afc0ed402bf03b900afc164402bf041d00afc08ac02bf081f00afc16a402bf074500afc0ef402bf0a0f00afc308c02bf0ae900afc163c02bf02c100afc0abc02bf001f00afc1e7c02bf01710430403ce003600f38649803ce18ee00f3863e803ce13da00f3861b803ce05ba00f385f3803ce155e00f384bd803ce17ca00f38155803ce076a00f381dc803ce0b2200f3820e803ce103200f38115803ce103e00f382d4803ce0e8a00f38507803ce184600f385aa803ce102600f380798057e04d2015f8406805060426) (ReplayFast.packedGroup 2 0x3ce18fa00f3863b803ce113a00f38362803ce186e00f3816e803ce174e00f385fe803ce103200f38115803ce103e00f38502803ce0a1a00f38360803ce0e2a00f3851d803ce12ca08908017c31f4005f0c770017c2274005f0c930017c1b14005f001b0017c27b4005f))))
def a1 : List (Nat × Nat) := [(13,0x3c41c80d4060021009e020), (17,0xcbe0f107203501800a904c024009e02f016808003c010), (23,0x2e803c41c80d40600264108020), (79,0x5d02aa07101fc0f8060027813809904800bc052020), (101,0x1740aa81c407f03c41dc0c0057820409c03e01800b405202000f807402200e), (120,0x9e04d01d80b405402000e806401c00b), (121,0xba00f107203501800ae054026012008402700c005c01d), (160,0x77039c1bc0d7068033c19804e), (507,0xba01c408003f81e20e106f030015c09c04c013c06002f014008003a011), (525,0x27813407602f00e806402200b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f816e800be17ce002f81d8800be0d8a002f8079800be06e6002f8156800be005e044f81578113e0162044f860b8113e158a044f857481d12005f03730017c0ab4005f00f30017c00bc089f06c30227c31f4089f0c770227c2274089f0c930227c1b14089f09ed0227c30dc089f02d10227c2f8c089f03b30227c0edc089f044f026bc220409af06bf026bc0a7c09af04d70282c016c0a0b087d0282c21e40a0b03b90282c1d140a0b09b50282c0ed40a0b02d90282c2f9415d9005b83a18016e077e005b81808016e15e6005b85848016a09af0c93026bc1b1409af0373026bc31f409af0c77026bc113c09af0881026bc00cc09af03bf026bc00bc09af06c3026bc011c09af029f026bc1afc09af02ad026bc03cc09af0301026bc227409af001b026bc27b409af0c37026bc25e409af03af026bc2f9409af03b5026bc0ee409af041d026bc16a409af0745026bc26d409af03bd026bc04fc09af062b026bc0a9409af05910255c31dc095702510255c31f4095703c50255c0f0409570c370255c0b7409570be70255c0ec4095708190255c08ac0957081f0255c167c09570ae90255c26b409570b6b0255c237c095703510255c0754095702690255c266c09570a710255c12ec0957080f0255c121c0957034b0255c06ec0957048d0255c08540957071303984016e112a005b835e8016e0752005b80198016e077e005b80238016e0e86005b81808016e0fca005b81e18016e1352005b80448016e154e005b81de8016e09ae005b83488016e148e005b80b58016e0822005b80678016e00b6039e8227c31f4089f03730227c1d0c089f02ad0227c03cc089f002f0227c1b0c089f0c770227c2274089f0c930227c1b14089f001b0227c0f0c089f0c370227c0b74089f02d10227c2f8c089f03b30227c1244089f06c10227c0c3c089f03d50227c2e7c089f05910227c2e1c089f03b50227c1ccc089f0be50227c2eec089f03af0227c176c089f001d0227c2b8c089f06950227c2b0c071b001d01c6c0b94071b03bf01c6c0c04071b03c301c6c2b74071b095101c6c175c071b05d1026840c3e18ee030f841080c3e18fa030f836880c3e085a030f81e280c3e0782030f861b80c3e05ba030f840c80c3e0456030f838a80c3e061e038d846080e360446038d839980e36083e038d82b580e36071a044f84068113e089e04ab840d812ae117a04ab8130812ae06ba04ab84cc8080a0923029d0248c1d0c092306c30248c1b14092307e50248c0f0c092303bf0248c0a7c09230a050248c00cc092300550248c116409230ac30248c197c0923022b0248c207c092302c1025740dce01e60373863e80dce077e0373801780dce0d860373818080dce18ee0373844e80dce19260373836280dce0036037384f680dce186e0373816e80dce17ce0373855780dce12f6037385f280dce076a037381dc80dce0b220373820e80dce10fa037382d480dce0e8a037381b9812460d820491810981246140a049185b0812460d7e0491857281246055e03ed861b80fb618fa03ed820e80fb60b5203ed84da80fb618ee03ed84f680fb6077a03ed809f80fb6078603ed81df80fb601ae03ed83a280fb610fa03ed836280fb615e60af481b9c31f406e703c501b9c0d7406e70c7701b9c2abc06e70be501b9c0ed406e7059101b9c207c06e7022b01b9c206406e70be701b9c25ec06e702ab01b9c10b406e70c3701b9c0b7406e706d101b9c31d406e7071501b9c2d8406e708df01b9c317c06e7022301b9c2b9406e701d501b9c09a406e7056b01b9c22f406e7099b0101403ce18fa00f381df803ce005e00f38361803ce060200f3863b803ce113a00f38649803ce0d8a00f384f6803ce01e6037383a180dce00e60373805980dce06e603ed844080fb60d7e03ed802380fb60eca03ed83c980fb6124a03ed860c80fb6161203ed83d180fb600d203ed804381e5a06e70c9301b9c1b1406e700f301b9c02cc06e702ad01b9c00bc06e706c301b9c002406e702a701b9c31f406e70c7701b9c227406e7001b01b9c27b406e70c3701b9c0b7406e70be301b9c0ecc06e7015f01b9c1b0406e7030f01b9c0f5406e70ba301b9c2e7c06e7041d01b9c17c406e705e701b9c2e8406e70ac30178c16a405e306c30178c0b9405e300b30178c0efc05e300730178c1d0c05e303010178c201c05e307e50178c0f1405e303c30178c225405e30a310178c186405e306b10178c2c0405e30ad70178c2bec05e309250178c0f9c05e302f1039140c3e18ee030f841080c3e18fa030f861b80c3e05ba030f840c80c3e0456030f838a80c3e0a1a030f851d80c3e12ca089080afc00cc0ed500f38649803ce0d8a00f3800d803ce18ee00f3863e803ce13da00f3861b803ce05ba00f380798057e055e015f858a8057e016a015f85f28057e076a015f81dc8057e0b22015f820e8057e1032015f81158057e0fe6015f82d48057e08be015f85b28057e04e207448079c00bc01e70c7d0079c31dc01e7089d0079c324c01e706c50079c006c01e700f300afc220402bf06bf00afc0a7c02bf06e500afc057c061f08530187c084c061f0ac30187c05c41775021384138084e18fa0213863b8084e186e0213816e8084e0456021383868084e1476020f840f8083e0b3e020f84488083e06e6048680b8c0efc02e306c300b8c0c0402e30af300b8c225402e30aad00b8c296c02e30ab300b8c326c02e3008500b8c020414d1015f863e8057e18ee015f80798057e1102015f814f8057e1926015f83628057e005e015f83618057e0012015f81538057e077e015f81808057e113a015f800d8057e13da015f861b8057e05ba015f85d38057e171e015f85c68057e1032015f81158057e103e015f809f8057e0a1a015f82cf8057e0592015f815f8057e0db2015f82b38057e09ce015f80418057e05fa04ea8079c0a9c01e7002f0079c324c01e706c50079c006c01e70c7d0079c31dc01e7029d0079c03cc02bf0b0b00afc048402bf03b500afc1b0402bf03b900afc21f41409) (ReplayFast.packedGroup 3 0x215824680856042a044f81a68113e089207da81b9c0efc06e7004701b9c01cc06e7062b01b9c1d84085d021380798084e18ee0213840f8084e04560213840c8084e18fa021381e28084e07820213861b8084e05ba021381a98084e141e021386118084e16aa021384098084e0366021380a08084e101a021381348084e09860213846f8084e083e0213823b8084e069a021383258084e08a20213844981c2a01e70c770079c207c01e7022b0079c206401e70c7d0079c30dc01e702dd0079c1fa401e701210079c1c3401e708c30079c084c01e70a3b0079c224401e70c230079c259401e708130079c0e6c01e701410079c09a41019002f800d800be1926002f863b800be18fa002f84f6800be186e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21584da80856077a0215809f80856077e0215818180856078a021581ae80856103e02158115808561032021581e08085605ba021581d880856061e021585bd8085606e6021581eb8085610f6021583998085613ea0215820f8085615ca021580ea808560c0a02158134808561336021585bf8085614e20215812880856101e0215825d808560376) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x215863b80856058a0215863e808560772021584bf8085613da0215820e808560b52021583a2808560426021585ba80856181a021585f38085601e6021581ed80856186e) (ReplayFast.packedGroup 0 0x215864980856003602158017808560756021581d78085617ca021581da808560b22))))))
def a2 : List (Nat × Nat) := [(23,0x17401e20e406a0300108020), (45,0x1abcba05540e203f81c209d04080c005e02d010007c032011), (121,0x3f41f00f1072035019e0c0057824010804e), (175,0x71005e01f00e8064022008), (184,0x1740aa81c4078838415e09e04e826007c03001680a4040011), (263,0x38810007c03b81c20d4068033c1900c004f026012008e), (265,0x3f41f00f1072035019e0c004c824010804e), (266,0x7883901a80c004200c0040010), (376,0xeac7032e8155038810007f03f41f00f107202600fe07901780a403a011), (391,0x7c03c41c80d4067830015c09f048021009c030), (441,0xaa81c403b00e006002f014808003e019), (454,0x5f82aa07101800a902c00c005e02d0100074032011), (502,0x6b12e803c41c80d4067830015c0a904e824007003001700b404001f), (584,0x5d00e204001e20e106a030013009002700bc03e01d), (597,0x3f41f00f1072035019e0c0057029813c09d04c0240058028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f861b800be05ba002f814c800be1096002f8427800be039a002f8510800be06a6002f80c4800be065e002f8017807b60ffe01ed847a807b6165201ed83e2807b608b601ed8232807b614a201ed8396807b6097e01ed8413807b60dba01ed8429807b6084201ed802a807b6057e01ed811d807b6051e01ed8228807b6052201ed814b807b608be01ed8164807b609b201ed8407807b6073a01ed8431807b6059a01ed8035807b6013201ed80a5807b60aea01ed8154807b611f601ed8169807b605f201ed817d807b609de01ed85e1807b6177e01ed809f8139a01e70c770079c31f401e709ed0079c0f1401e703c30079c0efc01e70c370079c03cc03db0aaf00f6c2f9403db03b500f6c0ee403db041d00f6c16a403db074500f6c26d403db03bd00f6c253c03db0b4100f6c04fc03db06bf00f6c07b4042b06c3010ac084c042b07e9010ac2a74042b0bcd010ac048c19150213863e8084e155e021385f28084e076a021381dc8084e083a021382d48084e136a021385f38084e12f60213863b8084e13da021383a28084e1682021381e28084e167e021384f38084e0b1e0213861b8084e05ba021381de8084e058a021385fd8084e102e021380148084e15fa0213809f8084e077e021381818084e06ba021381558084e0036021382168084e0786021381e08084e16c2021385988084e0672021380c58084e1286021384f28084e06a2021383988084e092e021385e58084e071e021381418084e03d2021381648084e022a021381018084e09ce0213814d8084e029206ec80f6c31f403db0be700f6c03cc03db097b00f6c31dc03db09ed00f6c2abc03db0be500f6c0ed403db03b900f6c107403db05a900f6c1d1403db094f00f6c1afc03db03c500f6c2cfc03db09e700f6c163c03db002900f6c0f0c03db03bf00f6c0ef403db00d700f6c2d0403db087d00f6c08dc03db029300f6c006c03db028900f6c0f0403db0c3700f6c0b7403db029900f6c00bc03db08c500f6c2ca403db06dd00f6c232c03db02c300f6c219c03db005500f6c0aa403db077f026e403ce18ee00f3811b803ce052600f3863e803ce113a00f3800d803ce13da00f381e2803ce078200f3861b803ce05ba00f385f1803ce076600f381db803ce054e00f38079807b60d8601ed80f68084e104e0213836e8084e10a6021382108084e03c20213854e8084e15960213822f8084e0d82021381488084e0426021583a2808561826021582d480856083a021581dc80856168a0215859c80856076a0215860a8085605de021585a5808560d7e021580e580856107e021584a380856073a021580c681142042701ed0109c209c04270c7d0109c0f14042703c10109c0784042706dd0109c2b2c042702910109c03cc042703bf0109c2a74042707cb0109c1b0404270c770109c27b4042707c50109c1b0c0427001b0109c0a24042703c30109c0b640427094f0109c2ce4042706bf0109c21f404270b3d0109c31e40fc101ed8079807b60d8601ed800d807b6051201ed863b807b618fa01ed84f6807b6078a01ed81e1807b6077e01ed85fe807b6171e01ed82f3807b6171601ed84a7807b6167601ed835f807b616ca01ed8177807b612a201ed8206807b614be01ed80418192201e70c7d0079c0efc01e702ff0079c0a9c01e70c770079c08dc01e702930079c227401e7001b0079c27b401e707e50079c0f1401e703c30079c0f0401e70c370079c0b7401e702990079c213c01e701cd0079c0d4c01e701890079c0cbc01e708f50079c2ca401e707c50079c116c01e709df0079c12fc01e700550079c0afc01e7023b0079c0a5c01e701ef0079c07ac01e7080f0079c00bc01e708270079c214c01e704210079c078401e709d90079c0e9401e702c90079c114401e7045f0079c119401e704790079c0a4401e7039d0079c0a3c01e702a90079c1f8401e705750079c033c01e7014b0079c1dfc01e702d30079c0e7c01e70bc30079c2efc01e701690273400be18ee002f811b800be18fa002f84f6800be186e002f816e800be0b0a002f85c7800be17ca002f82f3800be076a002f85c5800be118a002f8597800be19120ba6800dc31dc00370c7d000dc27b4003702c5000dc30dc003702dd000dc2f9c003703b1000dc324c0037001b0017c00bc01e703ab0079c0ebc01e70be50079c0ed401e703b90079c164401e7041d0079c25fc01e708190079c08ac01e705a90079c1d1401e700f300f6c0f6c03db021500f6c07b4042702af0109c02cc04270a3d01eb407b6042a01ed8649807b6003601ed8017807b6075601ed81d7807b617ca01ed81da807b60b2201ed863b807b6058a01ed863e807b6077201ed84bf807b613da01ed820e807b60b5201ed83a2807b6042601ed85f3807b601e601ed81ed807b6078a01ed81ae807b6077a01ed840f807b6045601ed840c807b60be201ed8216807b6078201ed81df807b6186e01ed816e807b6076201ed8187807b60b3e01ed815f807b6089e01ed81eb807b60e6601ed84fa807b6083e01ed8572807b603aa01ed8134807b6133601ed8406807b6103601ed8538807b6090e01ed8295807b6145a01ed80f6812360ad6048d845e8080a089f0c370227c16a4089f09b50227c04fc089f03c30227c0efc089f00d70227c0c0c089f03c50227c0b74089f0be70227c0ec4089f03ad0227c0a9c089f00730227c1434089f02c90227c113c091b06310246c0024091b08770246c1934091b04e70246c1ac415f5044f81df8113e0606044f81e28113e0786044f861b8113e05ba044f83b28113e17e6044f85818113e09ce044f817e8113e15f6044f804882912042b0be7010ac00bc042b03ab010ac324c042b001b010ac0ebc042b0be5010ac0ed4042b0591010ac31dc042b02c5010ac31f4042b03b9010ac25fc042b09ed010ac1074042b05a9010ac1d14042b00f3010ac0f6c042b022b010ac2064042b03c5010ac30dc042b02dd010ac0ec4042b02150227c0abc089f0a3d0227c2cac089f03d70227c02bc16e1) (ReplayFast.packedGroup 3 0x213863e8084e077e021380178084e0d86021381808084e01e6021381578084e18ee0213844e8084e0036021381448084e13da021384038084e0fca021381e28084e07860213861b8084e05ba021385fe8084e1762021385c78084e171a0213840b8084e0bce021385c58084e1672021384a78084e1676021384f38084e083a0213835f8084e1812021385b28084e1726021381098085605de021580148085603da021585a38085615fa021581ee8085607be021583228297a03db03c300f6c0efc03db09e900f6c102403db006500f6c1a340bed002f8079800be055e002f863b800be046e002f8149800be18fa002f844e800be0036002f84f6800be0fca002f81e2800be0786002f81e0800be077e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c1010ac03cc042b02af010ac1b74042b0acb010ac0a44042b002f010ac0efc042b0a9d010ac1f2c042b06c1010ac31dc042b09ed010ac1f14042b06c3010ac08dc042b03c3010ac30dc042b02dd010ac0b44042b02d9010ac253c042b08cb010ac2ce4042b06bf010ac0aa4042b07bd010ac1c9c042b07e1010ac27e4042b0069010ac1a541205) (ReplayFast.packedGroup 0 0x42b0213010ac209c042b0c7d010ac0f14042b))))
def a3 : List (Nat × Nat) := [(13,0x1e20e406a0300108020), (23,0x5d007883901a80c004c824405c020), (121,0x5d007883901a80c004880c005c020), (246,0xd621c403f81e409a02000f807403200c), (265,0x5d007883901a80c0057024405c020), (266,0x5d007e83c41c80d4060024405c020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba700a1c048c028708db00a1c019c14d900f7863e803de17ce00f7807c803de12f600f78155803de07b600f782c5803de18ee00f784f6803de171e00f782f3803de171600f785fe803de01e600f78017803de0d8a00f7800d803de063a00f781e0803de186e00f7816e803de053a00f78502803de0d8200f78410803de01ee014385d38050e1032014381158050e15ca0143820f8050e0ae2014381348050e0ea6014385388203a01f30585007cc2f9401f303b5007cc0ee401f30c7d007cc31dc01f309ed007cc2e3c01f305e7007cc2e2c01f30bfd007cc03cc01f306c3007cc00bc01f306c5007cc227401f303c5007cc30dc01f302dd007cc0b4401f30213007cc1b0401f30881007cc208401f301d7007cc03e402870143010ac2d94042b02af010ac2e9c042b022b05954084e0b0a021385f28084e076a021380798084e0d86021380178084e0d8a0213863e8084e18ee0213844e8084e00360213818e8084e0636021384f68084e077e0213861b8084e05ba0213814f8084e008e0213865c8084e093a021385d38084e14760213840c8084e0456020e807cc00bc01f306c5007cc03cc01f306c3007cc002401f302a7007cc2ff401f3001b007cc0a2401f30c7d007cc0f0c01f303bf007cc31dc01f30c37007cc0b7401f3029d007cc281401f306c1007cc208401f30143007cc2e9c01f30819007cc08ac01f3050d007cc0b2401f30781007cc1d5c01f3040d007cc297c01f30083043a403ce005e00f38362803ce18fa00f3863b803ce113a00f3800d803ce13da00f381e2803ce078200f381df803ce186e00f3816e803ce17ce00f38425803ce109e00f3835f803ce0f8a00f38360803ce031e00f38079803e6104e00f9836e803e601f2021385578084e12f6021385ff8084e176a021385c18084e17ca021382f38084e027e021381818084e076a021385d98084e07720213820e8084e0b52021380b68084e055e021384f38084e1596021384508084e0a22021381158084e103e021382b78084e16aa021381348084e1366021380a08203202db028900b6c10f402db03c300b6c329c02db09cd00b6c185c02db040d00b6c05b40427008b0333403e601e600f98413803e618fa00f9863b803e6109e00f98360803e6078600f98425803e60d7e00f9802a803e613da00f983e2803e6005e00f98362803e6003600f98144803e6077e00f9861b803e617c600f981d9803e6076e00f9817f803e601f20213863d8084e0b520213860c8084e083a021381dc8084e076a021385f28084e162a0213847f8084e152a021381778084e0196021385878084e0a16021382f282f1a01f30c7d007cc03cc01f306dd007cc209c01f30c77007cc213c01f3002f007cc006c01f309ed007cc0f1401f303c1007cc30dc01f302dd007cc03e4042702af0109c279c04270acb0109c2284042705110109c08ac0427081f0109c15bc04270c230109c09a4042708130109c0504101900f98429803e6109e00f98360803e6109600f9835f803e60d8a00f98144803e6078600f981e0803e605ba00f9807c8084e04260215847f808561776021585f28085604560215840f80856076a02158507808561846021582c780856048e0215864e80856003e021585428085600c6021584d38164a0427084f0109c1b04042707c50109c212c042706bf0109c0f0c042702dd0109c0074042700cb0109c2b0c04270a390109c207c042700970109c191c042702c10109c08ac184500cb821e8032a01f303bf007cc0bfc01f30853007cc1b7401f3084f007cc1b0401f307c5007cc212c01f306bf007cc1b1401f303c3007cc00d401f30213007cc27f401f30617007cc0ef401f30bc3007cc306401f30ad9007cc312401f300f9045c4084e10a6021384278084e0d82021384258084e0d7e021383628084e00ce021380438084e01320213854a8084e1952021385f2823fa01e70c7d0079c006c01e7002f0079c31dc01e7084b0079c213c01e7018f0079c03cc16c1018f81978063e0782018f81a98063e077e018f819c8063e031e021383988084e03de07488079c084c01e702af0079c31f401e70c770079c27b401e70b8f0079c179c01e70b8b0079c30dc01e7089d0079c2e3401e7013f0079c2f9c01e703db0079c213c01e707c50079c00bc01e7001b0079c0a2401e703c50079c0b7401e702a70079c03cc042b073b010ac2e9c042b022b05954084e18fa021381df8084e18ee0213844e8084e171a021381818084e186e021384f68084e171e0213809f8084e109e021383608084e005e021383628084e0036021381448084e17fa0213821e8084e17ce021381ed8084e0f8a021384258084e0d7e021381978084e0786021381e08084e0426021584bd808560b160215865380856031e021583f080856052e07488109c30dc04270c7d0109c31dc0427089d0109c2e34042709ed0109c2e3c0427013f0109c006c0427031d0109c0c6c0427084f0109c00bc0427049d0109c1f14042702890109c0b74042702a70109c03cc04270ba70109c20640427022b0109c207c04270a3b0109c2244042709650286403ce0b0a00f385f2803ce076a00f381dc803ce0bce00f385c5803ce113a00f385c6803ce17fa00f385f3803ce07b600f38427803ce0d8200f381e1803ce109600f3835f803ce00aa00f381e0803ce06a600f38362803ce193200f38285803ce00d600f38043803ce013200f380bc803ce192a0ca48017c31f4005f0c770017c2274005f001b0017c27b4005f03c50017c0f04005f0c370017c0b74005f0be30017c0ecc005f03b70017c0a4c005f02370017c03cc005f02af0017c00bc042706c30109c084c042b0827010ac1b74042b0853010ac1fa4042b0421010ac2a74042b0acb010ac117c042b06c1010ac0a44042b0215011dc1d1404770c13011dc16a40477041d011dc0ee404770b45011dc2ce4047703b5011dc179c04770c15011dc2ed4047702ef011dc2d2c047706bf011dc072c0477083f011dc251c0477039d011dc063408a1) (ReplayFast.packedGroup 3 0x3c5007cc0b7401f30019007cc041401f30533007cc09bc177100f7800d803de18ee00f7863e803de13da00f781e2803de078200f7861b803de05ba00f785f3803de07b600f785c7803de0bce00f785c5803de01f200f782c5803de067200f7807b8050e0d7e014381288050e0286021381578084e11a6021381348084e0506044480a1c30dc028702dd00a1c31f40287001b00a1c31dc028709ed00a1c2e3c028705e700a1c2e2c028700f700a1c1afc02870c6b00a1c2e4c0287088100a1c2f9c028703db00a1c03e40287058b00a1c25ec0287058500a1c2f94028703b500a1c0ee402870bfd00a1c0efc028700f300a1c1b0c0287030100a1c00bc028706c500a1c0a24028703c300a1c0fb40287))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf982d4803e6140a00f983a2803e6136a00f98360803e605b200f98410803e603ae00f9807c8050e1776014381158050e03560143851d8050e1182014384488050e0b26014385dc8050e056a0143808a8050e025201438085819ea01f302d1007cc0ed401f303b9007cc21f401f3089d007cc0b6401f301d7007cc107401f305a9007cc26d401f3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf98413803e601e600f98361803e6005e00f98362803e618ee00f9844e803e613da00f9861b803e605a200f9814e803e6161600f981da803e6077200f9820e803e610fa) (ReplayFast.packedGroup 0 0x3e618fa00f9807b803e610a6))))))
def a4 : List (Nat × Nat) := [(23,0x2e803c41c80d4060024405c020), (101,0x1740aa81c407f03c41dc0c0057820409c03e01800b405202000f8074022004), (121,0x2e803c41c80d4060026405c020), (123,0x2e803c41c80d406002b805c020), (124,0xba00f1072035018003001700a404001d), (182,0xaa81c404282040fe07601f00e006002d010007c03a011), (199,0x1c4078830015209e04e0264120085)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9816e803e617c600f981d9803e6053e00f9824e803e601f2016f8361805be0f96016f8004805be0f26016f80af805be124a016f835f805be0b52016f865d805be083a016f81ea805be1032016f8115805be1476020e807cc006c01f3031d007cc0c6c01f3002b007cc0ab401f30c37007cc31dc01f30c7d007cc27b401f3002f007cc0a7c01f3049d007cc1b1401f302a7007cc227401f302dd007cc2f8c01f303b3007cc0edc01f3084b007cc1afc01f3009f007cc21f401f30879007cc0ef401f30caf007cc0f5401f30819007cc08ac01f3081f007cc28ec01f3050d007cc25941121002f81df800be00e6002f817f800be0e86002f83f2800be05ba002f8149800be046e002f8017803e60d8200f98440803e6165200f98368803e612b600f98410803e6038e00f98172803e6095e00f98231803e6127200f98160803e6057e00f98148803e60d0600f9807b803e609ea00f98053803e6014a00f98265803e6099e00f9814d803e6052e0394807bc2f8c01ef03b3007bc0edc01ef0961007bc1a2c174500f383f2803ce077e00f38053803ce014a00f382818297a005f03bf0017c0bfc005f089d0017c0a24005f03c30017c2f8c005f03b30017c0edc005f002f0079c1b0c01e7057d0079c018c01e706bf0079c277401e7094f0079c1d1401e70c130079c306401e703730079c10bc01e705f30079c04fc01e7076f05e14018e0d86006380218018e10f2006384da8018e11f203bc8021c0a740087029f0021c0efc008707cb0021c1d0c008703c30021c10bc00870a5f0021c01a40fc1002f814f800be046e002f81df800be00e6002f817f800be0e86002f844e800be0512002f8403800be0786002f81e0800be05ba002f85f1800be0766002f81db800be07f6002f82e4800be0532002f80e6800be06a6002f80c4800be065e002f847a800be090a002f802a800be052e002f80178010e0086006382178018e12da006383158018e0bd2006380438018e01520063805f8018e01220063830a8018e124a006381ff8018e02de006382de8018e0c7607548021c2f8c008703b30021c0edc008708790021c2b0c008707450021c207c1191002f814f800be077e002f8039800be0e86002f8156800be0786002f8288800be007e002f81cc800be0ffa002f82f4800be0152002f8396800be0112002f830a800be03c6002f809a82f0a00570c7d0015c31dc0057089d0015c006c005709ed0015c0f14005703c30015c0f0400570c370015c0b7400570be70015c00bc005706c50015c03cc005706c30015c03dc005708270015c1b74005707e90015c018c00570aaf0015c25ec00570bff0015c2f6c00570bdd0015c2ed400570b830015c2f94005708170015c179c005703b50015c2ecc005703b90015c1074005700430015c0abc0057002b007cc2b2c01f309e7007cc0a4401f30b89007cc015c01f3029f007cc20d401f30ac9007cc220401f30591007cc011401f30105007cc2bf401f50057863b8015e18fa005781e28015e13ce005784138015e07820057836e8015e15960057861b8015e05ba005784508015e0a22005781158015e103e005782cf8015e0ade0057822e8015e04d2005784068015e04be005780a08121a00870c7d0021c018c00870aaf0021c2f94008703b50021c0ee4008700f70021c1fa400870c770021c27b400870bb50021c179c00870bb30021c227400870b830021c2e0400870bff0021c2f9c0087097b0021c1b74008708270021c03cc008706c30021c00bc008706c50021c006c008702890021c1f94008703c50021c0f0c008703bf0021c30dc008702dd0021c03e4008706c10021c2204008708350021c20840087001d0021c010c00af0b87002bc08ac00af01ab002bc230400af0849002bc30ac00af0b89002bc164c00af000b002bc042c0f9d0043800e8010e0d86004381728010e0602004382e18010e00860057845a8015e0b360057802b81c8a01f305e7007cc2ecc01f30b81007cc1af401f303a9007cc0f0c01f303bf007cc035c01f30bff007cc1b0c01f30301007cc1b1401f30289007cc0a7c01f30a05007cc10f401f306bf007cc31ac01f30af3007cc2e2401f30021007cc03e404270b870109c08ac0427081f0109c167c042702bf0109c051c042700690109c1904042707ef0109c0bec0c210147814f8051e0d86014783628051e077e014783af8051e0ed2014783f78051e00a604d4807cc0f0c01f303bf007cc048c01f308db007cc019c14d90063863e8018e01ee006384298018e0dba006384138018e077e006380798018e0d86006381808018e005e006383628018e18ee0063844e8018e0036006381448018e13da006381e28018e0786006381e08018e186e0063816e8018e00120063807c8018e055e006385638018e016a0063858a8018e1596006382f38018e01ae006385b48018e177e006385f28018e0522006385e08018e027e006381da8018e13ce006381dc8018e1772006380a38018e0d82006384408018e106a006385648018e003e006382c88018e020a0063860f8018e0fbe006380318084e0eae072280a3c0a44028f030100a3c0a7c028f004700a3c2284028f022b00a3c207c028f059f00a3c1174028f02bf00a3c0b24028f057900a3c19a4028f01470109c17dc042703150273403e6005e00f98362803e601e600f98361803e6001200f9863e803e601ee00f98429803e618ee00f9844e803e6003600f98144803e613da00f981e2803e6077e00f9861b803e605ba00f985f1803e6076600f981db803e601f2021384408084e0d7e0213814f8084e0dca021380238084e06b60213865d8084e0666021380a18084e16d2021385ec8084e17760213835e8084e04560213840f8084e0752021382cf8084e0e1e0213815f8084e087a021382bc8084e00a6021380348084e09aa0213836d8084e051e07da80a1c0efc028706c300a1c011c028706e500a1c0a7c028708af00a1c05c40287087900a1c1c3c028703a900a1c1af4028702ed00a1c1e4c1249) (ReplayFast.packedGroup 3 0x7450109c20640427022b0109c1434042702c90109c1e04042704830109c262c042700830109c12b4042702bf0268402f60d8600bd81df802f600e600bd817f802f60e8600bd8403802f6078a00bd81e1802f6112a00bd8518802f60b6e00bd8335802f609ea00bd830c802f6018e00bd8048802f614be00bd8391802f6160a00bd805e8084e07fe0213852b8084e124a05bc80b7c1b0c02df000900b7c0efc02df007300b7c1d0c02df001300b7c00dc02df087900b7c26d402df03bd00b7c04d402df076700b7c243c02df01450326403e6186e00f9863b803e618fa00f984f6803e6003600f98015803e6005e00f98362803e6077e00f98039803e60e8600f98156803e6113a00f9818e803e60636))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bf0017c01cc005f02ff0017c0a9c005f02ad0017c31dc005f089d0017c006c005f02890017c27b4005f03c30017c30dc005f02dd0017c2f8c005f03b30017c0edc005f002f007cc1b1401f300f900b7c1b0402df088100b7c20d402df084f00b7c208402df06c300b7c002402df02e500b7c05bc042700bd0109c21f4042708790109c2b0c0427) (ReplayFast.packedGroup 0 0x5f002b0017c31f4005f))))
def a5 : List (Nat × Nat) := [(21,0x17401e20e406a030005c020), (23,0x2e803c41c80d406000c0052020), (33,0x1740aa81c404c00bc05202000f8074014004), (43,0x7e83e01e20e406a03001600af04f0260120085), (49,0x6af2e807101fc0f104c00bc05202000f8074014004), (94,0x1abcba05540e203f81f009c04c00c005e0290100074022004), (121,0x2e8155038812f04e02600b80290100074028004), (123,0x1fc0ce06001bc0c802f), (161,0x35797403880fe07c03c41c20af04e826006002d014808003e011), (163,0x5d02bf155038811e04c02400b0030010007c01c00c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd0035c2f8c00d703b30035c0edc00d7006b00ccc10bc0333087d00ccc21e403330bff00ccc2cd40e89006b8361801ae05ca006b802a801ae053a006b8023801ae053e006b8180801ae0fc2006b832f801ae00d6019980348066605820199821b8066612060199826680666051e0199815f806660516019982568066608fa0199840f81ff201f3002f007cc00ac01f302ad007cc006c01f3031d007cc31dc01f30c7d007cc27b401f303c1007cc30dc01f302dd007cc2f8c01f303b3007cc0edc01f300f900ccc1b040333088100ccc20d40333084f00ccc208403330199010ac1b14042b03f7010ac0854056b0879015ac2ffc056b0ac3015ac1d14056b0733015ac2b94056b0819015ac08ac056b08df015ac15c4056b0269015ac1d4c056b0a71040740856186e0215816e8085618ee0215863e8085613da0215807c808560d820215842780856005e021584108085611020215801580856055a0215841a808560036021580cc808560d8a021581fb808560d86021581728085605120215844a808560b6e0215835e8085607520215855e808560476021581d78085617ca021581da8085607720215820e808560b52021582c880856042a0744811dc162c04770adf04bc4085610320215815c808561042021581da8085604260215847680856095e0215840980856049a02158432808560b1e021580858164a042703b50109c0ae4042708490109c2304042705930109c042c0b1d019981df80666109e0199836180666060201998410806660e860199815680666078a019981e08066605ba019985f1806660766019981db80666046e019984ad80666038e0199849c80666095e01998231806660522019983418066605820199815f8066601ee019980b78066610fa0199843c8066617fe019981dc806660e8a019984da80666077a019980f2806660672019980c58066613ca019981a880666076a0199809f80666092e01998134806660506019985f280666059201998349806660e82019980a88139a02df02e500b7c0efc02df030100b7c1f9402df078b00b7c029c02df00a500b7c140c02df04c900b7c1a5c155100f98017803e6005600f98156803e618fa00f9863b803e6113a00f984f6803e605a200f985f1803e6076600f981db803e6053e00f9807c805be0d8a016f80b78066610fa0199843c8066617fe019981dc806660e8a019984da806660e66019981da8066605b2019985f280666075e019985768163202df00f900b7c05bc033301990109c1afc04270c7d0109c0efc042706c30109c0c040427029f0109c1f2c0427002b0109c1b14042700330109c00bc042707430109c0ab404270c770109c22740427001b0109c27b404270c370109c2f8c042703b30109c0edc04270b090109c016c0427078b0109c25e4042703af0109c2f94042703b50109c0ee40427041d0109c16a4042707450109c26d4042703bd0109c04fc042701350109c18ac042705910109c0a940955019980158066618fa0199863b80666186e0199816e80666196e049080b7c31f402df002b00b7c1d0c02df001b00b7c0a2402df00f900b7c1b1402df09a100b7c0c7402df031b00b7c0ab402df029f00b7c127402df002f00b7c31dc02df089d00b7c27b402df0c3700b7c0b7402df084b00b7c1afc02df018f00b7c2ffc02df0bb500b7c2e0c02df07f100b7c179c02df013f00b7c0ed402df0bb300b7c325c02df0b8700b7c206402df022b00b7c207c02df0a3b00b7c143402df09650448403e6005e00f9863e803e618ee00f9844e803e6003600f984f6803e6078a00f9807c805be0d7e016f84a7805be06b6016f8199805be0a26016f8544805be176a016f82f382eca01f3029f007cc31f401f303bf007cc00e401f307cb007cc1b0c01f3002f007cc00ac01f30743007cc006c01f30c77007cc27b401f303c5007cc0f0c01f30c37007cc0b7401f30be3007cc0ecc01f303b7007cc2f9c01f303b1007cc03e402df087d00b7c21e402df0bff00b7c2cd40e8900f981e1803e600aa00f9814e803e6077e00f98361803e6060200f9814f803e60f9600f9811b803e60e8600f98156803e6051200f983f2803e6085e00f98302803e60fc200f9832f803e6166600f98035803e600d200f98160803e6086e00f98481803e60f6a00f98147803e6057e00f98145803e6095a00f9823e803e6103e07fc801cc31dc00730237001cc00bc0073002b001cc0ab400730c7d001cc27b4007303c1001cc0efc00730c37001cc0b7400730a21001cc162c00730bb5001cc0ebc007305e7001cc2f9400730bb3001cc0ed4007308c5001cc2cbc00730c8902c8400be0056002f800d800be0512002f863b800be18fa002f84f6800be078a002f861b800be05ba002f85f1800be0766002f81db800be005e00398059800e6015e00398362800e6046e003980b0800e60d7e0039801c803e60d8200f98594803e6109e00f984ad803e6104200f980e3803e605ca00f98257803e6127200f98160803e6052200f98341803e601ee00f98079803e610fa00f9843c803e6077200f983a2803e6076a00f9859d803e617ca00f981d78163201e706bf0079c0efc01e700730079c1d0c01e707e50079c0f1401e703c30079c03cc01f304db007cc023c01f300c7007cc297c01f300650265400e6015e00398059800e60d8a003980b0800e60d7e0039811b800e6055e00398156800e6113a00398144800e605ba003985f1800e60766003981db800e6053e0039807c800e202c309dd00b0c253c02c30bc300b0c179c17810039814f800e6077e003983e5800e60d8600398039800e605fe003983a1800e6100e003983f2800e6078600398168800e6053a0039802a800e600c600398172800e60072016183b180586011e01618337805860cbe0161803480586017e016180678058602c2016f8185805be0fea016f8481805be0176016f84be805be061a0576807cc073401f30189007cc1cb401f30465007cc1ff401f30199007cc2cbc01f30bc3007cc179c1781) (ReplayFast.packedGroup 3 0x2830047c0a94011f02c90047c3044011f06930047c136c011f015102734019605ca006581df801960602006583a1801960512006583f280196078a006581e180196112a006580328023e0996008f82818023e018e008f82068023e00f6008f834b8023e014a04da8032c0efc00cb03010032c1d0c00cb03c30032c0f0400cb00650047c029c011f04cf0047c24a4011f00b70047c023c09b50199811b806660396019984a780666080a019984a280666176a019982f382eca00d70c7d0035c0efc00d700390035c1b0c00d700470035c31dc00d702370035c03e400d702af0035c00bc00d7002b0035c1d0c00d702ad0035c006c00d702890035c27b400d707e50035c0f1400d703c30035c30dc00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bf0032c01ac00cb06c10032c208400cb095b0032c071c00cb04af0032c118c00cb09390032c0b0400cb02bf0032c0a4400cb06830032c03dc00cb00650047c21f4011f08790047c2ffc011f03b90047c1d14011f09b50047c0ef4011f07330047c0ce4011f018b0047c2794011f03510047c1cc4011f04970047c0ed4011f013f0047c09a4011f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc77001cc27b4007303c5001cc0f04007303bf001cc30dc007302dd001cc2f8c007303b3001cc0edc00730293001cc08dc007300390032c1b0c00cb03010032c066400cb) (ReplayFast.packedGroup 0 0x1cc03e4007302af001cc00bc00730c7d001cc00ac00730743001cc006c0073))))))
def a6 : List (Nat × Nat) := [(23,0x17401e20e406a0300052020), (28,0x17401e20e406a0300122020), (121,0x5d02aa0710138098037017005e029010005001c004), (124,0x17401e20e406a0300060020), (176,0x1c407f03c41c20c004e8244058020), (183,0x2aa071010a06e02e016006002f010007403200e), (204,0x7101fc0f1070830016009d0488214050020), (265,0x197c1dc0e407083781a80cf047014409c011), (285,0x5f82aa07101e20c001800bc05002000e806402200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4181d78010617ca004181da8010607720041820e801060b52004183a280106058a004184bf8010600360041818e80106085a004181e280106186e0041816e801060a220041811580106103e004180208017e08b2005f802b8017e095e005f86468017e03b6005f84098017e048e005f81268017e0282005f828a8017e14fa080c8020c207c0083022b0020c1444008306dd0020c209c008309ed0020c1d140083042d0020c0f14008303c30020c283c00830b550020c308c008309b30020c091c008301410020c14540083080d0020c234414f90039861b800e618fa00398015800e60756003981d7800e617ca003981da800e607720039820e800e60b52003984da800e618ee003984f6800e6077a0039809f800e60786003981df800e601ae00398181800e60e8a003985f3800e60762003981d6800e60bde0039835d800e60be20039800d800e60512003981e2800e607820039816e800e6046e003984a7800e61676003981ec800e60072004181ed801060112004180208017e17ee005f802f8019607ae006580f2801960672006580c5801961442006584a18019613ca006581a88019615ca0065851e801960e620065824b801960832006582c9801960596006582c880196059e006581528019605920065808a8019615f60065833c8019609ce006580a88136a00bf0c7d002fc31dc00bf09ed002fc00ac00bf03ab002fc0ebc00bf0be5002fc0ed400bf03b9002fc107400bf05a9002fc1d1400bf094f002fc010400bf0bf7002fc2f9c00bf0039002fc0f6c00bf03b1002fc0f1400bf0b3b002fc0f6400bf0237002fc30dc00bf09b5002fc0ef400bf013f002fc006c00bf0289002fc0b7400bf005f0032c2f4400cb08210032c256c00cb01c70032c164400cb04af0032c314c00cb08130032c21941731005f80578017e0786005f80448017e0772005f82f88017e083a005f86408017e085e005f82c88017e10320c688020c00e40083002b0020c2f9c008303b10020c31f4008303c50020c31dc008309ed0020c0eac008303af0020c2f94008303b50020c0ee40083041d0020c16a4008307450020c2cec008303d90020c253c008302370020c30dc008309b50020c0ef40083013f0020c0efc008303030020c17c40083001b0020c0c6c0083042d0020c0f04008302dd0020c010400bf03d7002fc079400bf0339002fc062c00bf0943002fc279400bf0351002fc2b9400bf0a3d002fc1cc400bf0497002fc279c00bf02cb002fc09a400bf0283002fc0e3c00bf01e9002fc07bc00bf02c9002fc163c00bf0afb002fc111400bf0a7d002fc00a400bf02c1002fc233c00bf0813002fc0a6c00bf0a6b002fc1a7400bf02bf002fc052409cd0041863e801060786004180158010617ce004181d880106078a0041863b8010613da004181d580106075e004185f280106076a004181dc80106083a004182d4801060e8a0041859d8010607b20041801c8010607b60041804480106186e004184da80106077a0041809f80106077e0041806b801060be20041800d801060512004183f28010605ba004181d680106054e0041803980106015e00418177801060082005f80328017e00d6005f82c88017e190a005f809a8017e0b56005f83ca8017e0d36005f80568017e01a6005f82118017e00be095c8035c0bbc00d700af0035c0efc00d700730035c0f0c00d700890035c08dc00d709ed0035c0ed400d703b90035c107400d705a90035c0ef400d700d70035c26d400d707450035c17c400d705ef0035c201c00d705110035c206400d7081f0035c256c00d70c690035c1ae400d706310035c0a4400d703a90035c254400d708490035c1c8400d705930035c04a40c4d0065801c8019618ee0065811b8019618fa006584f6801960056006581d580196075e006585f280196076a006581dc80196083a006582d4801960e8a0065861b8019605ba0065814c80196118a006585978019619120c0e8020c2f9c0083002b0020c0eac008300390020c0f6c008303b10020c31f4008303c50020c31dc008309ed0020c0ebc00830be50020c0ed4008303b90020c1074008305a90020c1d1400830b3b0020c0f64008300af0020c0f0c008300890020c08dc00830c370020c26d4008303bd0020c04fc008305f10020c006c008302890020c0b74008308f90020c3204008305910020c206400830b2f0020c31a400830bf30217400e60056003985f3800e607620039863e800e6078a0039863b800e613da003981d5800e6075e003985f2800e6076a003981dc800e6083a003982d4800e60e8a0039859d800e607b2003984a7800e6046e003981de800e6136a0039800d800e60512003981e1800e60782003981df800e6186e0039816e800e6104e0039836e800e60fd2003984b9800e60842003980f0800e6153a00398465800e608be003981eb800e60dfa003982c8800e60592003984f3800e6055200398468800e6059a003982c7800e6058e003983df800e60b2600398017800e60052003985e8800e617ee00398091800e6156200398536800e6010e0a268017c17c4005f041d0017c1f94005f03c30017c1e14005f04ef0017c2bf4005f05ff0017c037c0a99002b800d800ae0512002b863b800ae18fa002b84f6800ae078a002b81e1800ae077e002b861b800ae05ba002b8168800ae17ce002b81d8800ae113a002b8015800be055a002f83a1800be005e0039807c800e6055e0039801c801060d8a004184f180106182e00418020801960162006585f2801960e8a006584da80196077a006581da8019605b2006585748019613ce0065809f801960772006582c8801960b1e0065847180196083a0065843e80196026a006580828019600ca006b8440801ae0d7e006b814f801ae0246006b8425801ae0f96006b8536801ae18aa006b805f801ae013a097c8032c041400cb03b90032c21f400cb07430032c1f9400cb03c30032c325c00cb001f0032c1b0400cb06d10032c213c00cb06c30032c106c00cb0c2b0032c174409c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41861b8010605ba004182888010604560041840f8010600820065842780196035600658424801961182006581118019604420065822a80196088e006584b28019607360065813480196187e006581a58247a00bf0c7d002fc2f9c00bf002b002fc0eac00bf03db002fc1b7400bf0827002fc1fac00bf02ef002fc0a7400bf0039002fc30dc00bf03af002fc2f9400bf03b5002fc0ee400bf041d002fc16a400bf09b5002fc31dc00bf09ed002fc0ef400bf013f002fc0f0c00bf03bf002fc035c00bf03b1002fc0eb400bf05ef002fc1aec00bf02dd002fc0a7c00bf0041002fc164400bf0cab002fc3284196d0041863e801060dba004184138010600720041863b8010613da00418015801060756) (ReplayFast.packedGroup 2 0x10617ce00418015801060756004181ed80106104e0041863e801060fd600418155801060072004181e28010618ee004184f680106075e004185f280106076a004181dc80106083a004182d4801060e8a004181ae80106058a004184bf8010600360041818e801060636))))
def a7 : List (Nat × Nat) := [(21,0xba00f10720350180020), (23,0xd621c408003f41e20e403f81e40d8068033013c09a04901680a804800c), (28,0x1e20e406a0300122020), (32,0xf1072035019e0c0054027005c020), (47,0xf1072035018002e014808003e01d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49800d8012618fa0049863b8012617ce004981d88012610960049842780126011e004985e88012607ae004980248019600be0065864f8164200930be70024c0ec40093002b0024c31dc00930c7d0024c006c009300390024c212c0093008f0024c0f5c009300230024c213c00930bd10024c2fdc009303ad0024c18d4009309ed0024c0eac009303af0024c2f94009303b50024c0ee40093041d0024c16a4009303bd0024c0a24009303c30024c0efc009307eb0024c0f6c009300410024c02d400930ab30024c16440093012304cf4008e00720023863e8008e18ee002384f68008e0056002381d58008e075e002385f28008e076a002381dc8008e083a002382d48008e0e8a0023800d8008e063a0023818d8008e07820023861b8008e05ba002385f38008e07620023814e8008e0092002381eb8008e0e66002383f48008e011e00238011801960b220065840c8019604560065857280196083e00658032802de0ae200b78134802de0ea600b785388203a00470c770011c31f40047001b0011c00e40047029d0011c2f9c004703b10011c00ac004700490011c0f5c0047008f0011c0eac004707e90011c0f6c004703390011c21ec00470c370011c0ebc00470be50011c0ed4004703b90011c1074004705a90011c26d4004709ed0011c0ef40047013f0011c0f0c004703bf0011c035c004707450011c0eb4004705ef0011c1aec004705ed0011c0a24004703c50011c0f04004701350011c21ac00470cb50011c008c016f07a7005bc0414016f0107005bc163c016f0593005bc217c016f019102924023e109e018e8024c0a74009300390024c30dc00930c7d0024c00ac009303ab0024c0ebc00930be50024c0ed4009303b90024c1074009305a90024c26d400930c770024c27b4009303bd0024c04fc009303c30024c0efc009300d70024c0f14009307450024c0d7400930be70024c0ec4009303ad0024c17bc009306bb0024c17b40093001b0024c0a24009300490047c0ab4011f00730047c017c011f08e30047c1644011f01350047c21ac011f0cb50047c023c016f00b70069c034c01f304f5007cc1c1401f302af007cc02bc01f302a9007cc0f6401f3033b007cc09c4089900d384108034e0da200d381e18034e077e00d3806b8034e05b200d381628034e077200d384bf8034e083a00d383f28034e078a00d381688034e014e00d380bf8034e018a00d382848034e12fa00d3814b8034e08fe00d3814d8034e03fe00d380df8034e0c5e00d384078034e0b1e00d382ca8034e05d605648063c0abc018f00af0063c2cac07b100b781df802de17ce00b781d8802de075a00b785bd802de17ea00b78318802de016600b7851881d9a011f0c770047c31f4011f00390047c0124011f0c370047c00ac011f03ab0047c0ebc011f0be50047c0ed4011f03b90047c1074011f05a90047c26d4011f09ed0047c0ef4011f013f0047c1d14011f029d0047c017c011f05910047c32d4011f03c30047c0efc011f00d70047c17c4011f02dd0047c2f9c011f03b10047c213c011f0ca30047c2dec011f0bf50047c0b0c1959005f81568017e054e005f801c8017e18fa005f81df8017e0056005f81d58017e075e005f85f28017e076a005f81dc8017e083a005f82d48017e136a005f81818017e18ee005f84f68017e0e8a005f816c8017e058a005f84bf8017e0036005f818e8017e0636005f81e28017e186e005f816e8017e17ce005f81d88017e0a22005f840c8017e0456005f840f8017e00be008f80328023e00d6008f81ec8023e0a5e008f81388023e011e00b7804e802de056e00b7851d802de11ce00b78478802de048e08e8804ec207c013b0511004ec2594013b096f004ec2244013b0227004ec23b40f61008f81158023e1032008f84608023e049a008f858b8023e11da04168035c206400d703bf0035c01cc00d702ad0035c0a9c00d707e50035c0f0c00d70c370035c0b7400d702d10035c0aac00d700890035c02bc00d704930035c143400d706c70035c0b2411050065840f80196093a0065822c8323200bf081f002fc08ac00bf0819002fc144400bf084f002fc283c00bf0c23002fc127400bf0a7f002fc091c00bf0849002fc088400bf03f1002fc259400bf0269023b40126054e0049814e8012600720049863e801260786004981df8012618ee004984f6801260056004981d580126075e004985f280126076a004981dc80126083a004982d480126077a0049806b80126136a00498181801260e8a004982f880126003600498403801260fca004981e280126186e0049816e8012617ce004981d880126075a004983f58012607b60049817780126104e0049802f801260082004982c88012600ca0049842780126104200498024801ae055e006b805a801ae00d6008f84f38023e16ea008f83dd8023e0466008f82c78023e0b26008f80148023e15fa008f808a8023e07be06a48024c213c00930be70024c0eac009303db0024c1b74009307eb0024c0a9c009303b10024c0eb4009303af0024c2f94009303b50024c0ee4009305ef0024c1aec009305ed0024c0124011f07af0047c2604011f0b110047c0074011f00090047c02040b49006b8177801ae053a006b81df801ae0606006b81da801ae0772006b82f8801ae083a006b8403801ae0fca006b81e2801ae0786006b8157801ae016a006b84f3801ae08be006b822e801ae0f76006b82c7801ae059a006b8134801ae0592006b8014801ae101a006b83c2801ae15fa006b8163801ae04be006b82ff801ae0b26006b806f8188a009302ef0024c0b64009302c50024c0ed4009303b90024c25fc0093041d0024c0f14009303c30024c0efc009302d10024c01ac009309510024c1034009300770024c0124011f06490047c030412f9006b8144801ae17ce006b81d8801ae075a006b8319801ae1456006b8624801ae11b6006b8299801ae04de0bae8032c0a2400cb0b7b0032c2fd400cb00b50032c28ac00cb05d30032c236c00cb0bc90032c2c5c1721) (ReplayFast.packedGroup 3 0xb782c7802de055e00b7805b8034e16f600d385fa8034e0c6200d385158034e0b8600d380828173a016f03bf005bc1074016f05a9005bc26d4016f0303005bc2f9c016f03b1005bc0eb4016f05ef005bc1aec016f05f1005bc17b4016f03c3005bc048c016f00b70069c1ebc01a709810069c008401a701050069c00d401a700090069c31cc09a500b78177802de0fca00b781e1802de077e00b78662802de14da00b785ba802de00d200b78043802de013200b78525802de011604328032c2f9c00cb03b10032c0eb400cb06350032c2fdc00cb04190032c02d400cb0a2b0032c195400cb05cb0032c2e6400cb0b1705cd4012600460049801c801260056004981d580126075e004985f280126076a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65863e801960fd6006580248019600460065801c8019618ee006584f680196075e006585f280196076a006581dc80196083a006582d480196077a006583a2801960762006581d6801960bde0065835d80196058a006584bf8019600360065814480196078a006581e180196077e0065861b8019605ba00658032802de106a00b78635802de00ae) (ReplayFast.packedGroup 0 0x19617ce00658015801960756006581ed80196104e))))
def a8 : List (Nat × Nat) := [(17,0x1e20e406a030004001d), (36,0x1e20e406a0300132020), (47,0xf1072035019e0c004e00bc052020), (50,0x7883901a80c002780b8052020), (53,0x6890e203c41c80d0067830012007c01c00bc05a029), (71,0x1c407883841800a904e0264120085), (78,0x1c407f03f41f00ee07483901c20d4068033c1980c8054027c13008a), (99,0x17e8ba210007e83c41c80d005d80c405e029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb63005bc2d94016f0c09005bc2d7c016f0b93005bc0eac016f0817005bc04fc016f02ef005bc2ce4016f0029005bc2424016f0785005bc1074016f0afd005bc2084016f0423005bc0fbc016f0463005bc0afc09cd0049801180126054e0049863b80126046e0049863e801260c0e0049800d801260542004984f68012607820049861b8012605ba004981a980126065e004984ef80126009200b78289802de18da00b7803b802de104e00b78210802de03c200b784ec802de08be00b781ce8114200ef0b8f003bc2e3400ef018705c54012618fa004981e08012606a60049800d8012605420049801180126065e004980c480126090a004980d980126101e0049822d80126057e004981df8012603d60049863b8012613be004984f680126109e004983e28012610960049814c80126063a0049817f80126046e00498303801260fca0049821680126078a004981e180126186e0049816e8012617ce004981ae8012616760049850680126118a00498409801260aea004981428012605860049828e8012606960049816980126123e004982228012604060049814780126059a00498154801260ae20049846880126104e004982108012603c2004981638012605920049834f80126052200498024801de00be007781d5801de075e007785f2801de076a007782c9801de0772007782c7801de0fd6006b8168801ae05b2006b83de801ae0e4e006b8177800ba00bf0293002fc31bc16510049804c80126029600498020801261786004985df80126027e04e68020c0bbc09dd0023863b8008e046e0023863e8008e0c0e0023800d8008e0542002384f68008e078a002381e18008e0782002381df8008e186e0023816e8008e05a2002385f38008e190e002381ed8008e0b0a002385d88008e171e002385c68008e0756002385f28008e102e002380c38008e01ae0023809f8008e076a002385c58008e0772002384a78008e1676002385068008e083a0023835f8008e16ca002385c98008e05de002380148008e0f0a0023857e8008e084600238011801061212004184108323a00470be70011c0f6c004703ab0011c1afc00470b930011c00a4004702ef0011c161400470be50011c0ed4004703b90011c1074004703c50011c2e2c0047035d0011c181c00470b8d0011c2ff4004703bf0011c0bfc004702930011c201c004707e50011c0f04004702990011c231400470b290011c008c008302af0020c292400830bcb0020c00e40083002d0020c0ba4008300e10020c001c0c41002d8016801060bba03a6801cc0efc00730077001cc013400730a27001cc030412f9002d817f800b6057e002d842b800b609ce002d81a6800b6029a002d848d800b6144e03a68011c0bbc004703c50011c0d74004703bf0011c0bfc004708070011c1f94004703c10011c00ac004700230016c0ba4005b03e90016c18a4005b07790016c01e4005b012d02ff4008e0046002d82ee80e9a005708070015c0efc005700770015c01340c4d0023815f8008e10ae0023832e8008e069a0023803b8008e123603a6800dc31dc00370c7d000dc27b4003703c1000dc0b1400370c37000dc0b7400370be7000dc0ec40037001b0011c00ac004703ab0011c0ebc00470be50011c0ed4004703b90011c10740047097f0011c16a4004707450011c00e4004700490011c00b4004703d70011c1ccc004707e90011c0ce4004703510011c008c008305910020c20640083022b0020c207c00830ae50020c237c008301d50020c09a40083081b0020c29c4008304990020c204c008301910020c121c0959002385f38008e0056002381d58008e18fa002381d88008e005a002381eb8008e0fd2002381ed8008e00360023819c8008e10f6002380118010600720041861b80106075e004185f280106076a004181dc80106083a004182d480106136a0041863b8010613da004181de80106027e004183a280106075a004182f7801060d76004182f6801060512004181e28010607820041816e8010610d6004180208017e106a005f81288017e18d6005f82c78017e00be006b8157801ae11a6006b8134801ae05060444802fc0f0c00bf0089002fc0efc00bf00d7002fc320400bf0747002fc2dec00bf0bf5002fc028c11b50041809a8010607860041804480106077e0041806b80106078a004185f3801060762004181d6801060c6a004185fb801060162004183e8801061902004180518010617a2004183ec801060caa00418410801061736004185cc80106045e0041813780106049a08e68016c0124005b00230016c00e4005b0c7d0016c0efc005b002b0016c0eac005b03af0016c2f94005b03b50016c0ee4005b041d0016c16a4005b09b50016c0c0c005b0c770016c27b4005b07450016c0b64005b03bd0016c006c005b0c370016c0b74005b0be70016c0ec4005b00410016c00b400bf0591002fc08ac00bf005f0035c01ac016f0251005bc26b407b1002d81e1800b6077e002d806b800b60772002d820e800b60b52002d84da800b6075a002d82f7800b60d76002d82f6800b60512002d816e800b6026a002d8435800b600ca002d8128800b618d6002d82c7800b6016e002d81ec800b60bf2002d801681e22016f0333005bc066c016f027104d14019600e60065831a801960832006583288019601660065800480196121e006580a281932008302a70020c0124008300390020c31f400830c770020c27b40083002b0020c0eac008303af0020c2f94008303b50020c0ee40083041d0020c16a4008307450020c0b140083097f0020c006c0083042d0020c0f14008303c10020c30dc008302dd0020c2f9c008303db0020c209c008306dd0020c0194008305910020c08ac0083081f0020c0104016f074f005bc20d4016f0c6b005bc015c016f00b70069c083c01a704870069c229c01a701dd0069c0dd401a701410069c07d401a7080d0069c0d1411c100b781ae802de147600b78474802de03b600b780dd802de050a02028041c003c010706130041c020c0acd) (ReplayFast.packedGroup 3 0xb78168802de17ce00b781d8802de05b200b784a7802de167600b78506802de016e00d384138034e0dba00d382108034e03c200d3854e8034e119600d3822f8034e059200d383e28034e121200d381548034e11a200d381668034e075600d383f58034e0dfa00d381638034e0f7e00d381d78034e17ca00d381da8034e0b2600d381dc8034e0b1e00d380358034e083a00d380148034e17ee00d385e88034e00720ab0805bc31f4016f03c5005bc31dc016f001b005bc0a84016f0a0d005bc2cec016f094f005bc0b64016f0049005bc0efc016f02ff005bc08dc016f0607005bc27b4016f0807005bc1f94016f03c3005bc30dc016f02dd005bc2f9c016f03db005bc2ec4016f0b8f005bc2e34016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3822f8034e01a600f98484803e6075600f981d7803e617ca00f981da803e6077200f9820e803e60b5200f981de803e6078e00f980c380eea01a7083f0069c251c01a7039d0069c063408a100b78024802de054e00b7863b802de046e00b7863e802de0c0e00b7800d802de054200b784f6802de078a00b781e1802de078200b7861b802de05ba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2383038008e0036002381508008e13da002381e28008e186e0023816e8008e004600498024802de016e00d3803b8034e104e00d384298034e084200d380f08034e153a) (ReplayFast.packedGroup 0 0x2381538008e18ee0023811b8008e18fa))))))
def a9 : List (Nat × Nat) := [(13,0xf10720350180020), (17,0x7883901a80c0048813c05c029), (21,0x1c403b01a007c030014809003e007), (22,0x55408003f41be0d405e02dc14009904882100f207603a01a0092037014809000c004), (28,0x38187101f007c03801a009203e014809003e007), (32,0x4b00d803c01680a805200c), (47,0x174038811e060028012208502f00f803000e), (50,0x2e916a013809804802040f206e02780f806e02f014808003800e), (53,0x35887102000fd07883900d8068033013c09a04901680a805200c), (59,0x3f81f80f806002b810202e), (65,0xf205802480dc060029012008003e019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1846380346127200d182bf8034601ee00d181488034600520788805dc1d0c017707e5005dc0f0c017703bf005dc0b7401770be3005dc0ecc0177084f005dc2cbc01770b9d005dc2e9401770ba3005dc15fc01770bbb005dc015401770873005dc00a401770089005dc03440177069b005dc05ac073d002580118009618fa002583038009600360025863b8009613da002581e280096186e0025816e8009617ce002585a380096168a0025814f80096083a002582d4800960182002584a7800961676002585a48009605de00258012802ee121200bb81d5802ee075e00bb81ed802ee17ca00bb84b9802ee0b2203b48012c31f4004b03c50012c31dc004b0c370012c27b4004b06070012c2d14004b041d0012c16a4004b00c10012c2cec004b0b490012c006c004b02a10012c2834004b094f0012c2d1c004b06e50012c08dc004b07e50012c0f0c004b03c10012c0b74004b0be30012c0ecc004b03530012c2cbc004b08c50012c2e9c004b0b9d0012c15fc004b02c30012c209c004b06dd0012c0784004b0c870012c232c004b00550012c00a4004b045f0012c2b2c004b01890012c0cbc004b02a90012c0b34004b02910012c1214004b04ef0012c0a5c004b009902704008e18ee0023811b8008e18fa002383038008e0036002381508008e13da0023861b8008e05ba0023801180096004a00bb8060802ee0b5200bb860c802ee083a00bb81dc802ee076a00bb85f2802ee075e00bb81d5802ee017600d383618034e002e00d3805b8034e13ba00d384f78034e03c600d384858034e13e200d384108034e082e00d382318034e090200d381b28121a002f03b9000bc0ed4002f0be5000bc0efc002f0073000bc1d0c002f02ad000bc0a9c002f03c5000bc0f0c002f0be3000bc0ecc002f02ab000bc02bc002f0c5b000bc16ac002f03cf000bc02ac002f00ad000bc20fc002f0639000bc1484002f0c05000bc005c0be500c181de80306078e00c180c380eea01770c7d005dc0f0401770353005dc31dc0177084f005dc212c01770607005dc009401770513005dc0efc01770023005dc01cc017702ad005dc1444017702ff005dc08dc0177001b005dc0a84017709ed005dc201c017707e5005dc10b4017703c5005dc0f0c01770c37005dc0b7401770be3005dc0ecc017703b7005dc0fec017705c9005dc1b04017706bf005dc01540177003f005dc0124017700b7005dc27bc017701e3005dc246401770a13005dc0d64017709e1005dc24340177091b005dc0d3c0177049f005dc0c9c0177091d005dc0a8c01770465005dc0b340177026d005dc0a2c0177080d005dc0b1c017700bb0060c0ef4018307550060c2eb401830b970060c16a4018303110060c04a40183011f0060c13cc018300c10069c059401a703e70069c1df401a704f90069c248401a7015702bb402ee0fca00bb85f1802ee076600bb81db802ee030e00bb80ad802ee026a00bb807c802ee078e00bb85d5802ee172a00bb82de802ee024e00bb808f802ee062e00bb863181802016f0bc3005bc2efc016f018705e040126077e00498039801260e860049817f801260c0e00498403801260fca004981e18012617c6004981d980126076e004981778012601120049805780126145200498630801260c4a0049807b8012601560049805680126018a00498498801260bf200498512801260c6e004983fd8012602ba004980b48012617ae00498494802ea004b0c7d0012c0efc004b00230012c01cc004b05110012c31dc004b02370012c181c004b001b0012c0a84004b09ed0012c0f14004b03c30012c30dc004b02dd0012c0b44004b094f0012c2cec004b0a0d0012c00b4004b06bf0012c0094009306c30024c2424009302e50024c1b44009308210024c231c009309390024c12bc009304630024c03dc009302910024c204c009302470024c0afc009303750024c23a4009303950024c0a6c009301ff0024c0124016f0927005bc2f0c016f0bbf005bc2ee4016f0bb7005bc0ed4016f013f005bc03e4016f0129005bc040c016f000f005bc0ee4016f05ff005bc039c016f0557027d40126077e00498039801260e860049817f80126100e004983f280126078a004981e1801261686004982fc8012605a60049816681302004b06bf0012c0ab4004b05110012c181c004b02a10012c0f0c004b02dd0012c213c004b08c50012c0b0c004b06c10012c0094009300550024c00fc009301890024c1ff400930049005bc11a4016f0927005bc2f0c016f0bbf005bc0abc016f013f005b400b60e86002d8156800b6054e002d81e2800b60786002d81df800b6186e002d816e800b617ce002d81d8800b60756002d8063800b607b2002d81d7800b612d2002d85f2800b6015a002d81da800b610e6058e8012c0b0c004b084f0012c0f14004b035d0012c0b64004b03bf0012c01cc004b07430012c1444004b06070012c0a84004b03c30012c0f04004b02dd0012c1b04004b06bf0012c0154004b003f0012c0124004b09270012c2f0c004b0bbf0012c2ee4004b03b50012c04fc004b01350012c0ee4004b041d0012c21f4004b00b70012c0abc004b0a490012c164c004b01290012c040c004b00f90012c03f4004b05ff0012c0bcc004b00390012c034c004b00250016403f601ce00fd82a9803f201f30743007cc0f0c01f30091007cc0564163d00d380948034e078a00d381ae8034e05b200d381df8034e00e600d383a18034e05fe00d383038034e078200d3801c8034e005a00d381748034e01c200d380038034e0ab204f28016c00b401a703a70069c0b4c01a7085702ee402de076a00b781dc802de026a00b7801f802de077e00b78039802de0e8600b7827a802de015200b780bf802de015600b78270802de072e00b7831d802de052e00b783f6802de0f8e00b783ce8164a009303c30024c0154009307430024c0efc009302ef0024c0224009300af0024c28a400930c610024c03dc009300ad0024c241c009306370024c141c00930a250024c2f541251) (ReplayFast.packedGroup 3 0xbb8012802ee004600bb863b802ee046e00bb800d802ee054200bb863e802ee13da00bb81e2802ee186e00bb85f3802ee076200bb84a7802ee167600bb8506802ee017600d180688034e07b200d385dd8034e12b609088068c30dc01a30c770068c31f401a309ed0068c08dc01a300230068c009401a3094f0068c0f1401a30b3b0068c006c01a302a10068c283401a300bb0068c0ab401a303c30068c0b7401a300890068c034401a703ab0069c0ebc01a70be50069c0ed401a703b90069c164401a7041d0069c17c401a708190069c207c01a70c8d0069c0a4418d100d181e280346054200d1850680346129e00d183a180346078600d185f180346076600d1835f80346121200d184108034612b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x118156800460e860011803980046017600118060800460b520011820e800460772001181ea80046076a0011840c80046103e001184ad80046191a001185f2800460522001181d7800460756001180688004612160011848480046016e00118504800460f32001183b780046002203ca8068c255c01a309490068c0f3c01a30a0b0068c02b41921) (ReplayFast.packedGroup 1 0x11863b80046046e0011863e800460c0e0011800d800460542001184f6800460786001181df80046186e0011816e8004617c6001181d98004605fe0011801180046004a))))
def a10 : List (Nat × Nat) := [(8,0x1e20e406a0300122029), (11,0x3581550388100070830012204f01780b4052019), (22,0x2e887101fa0f107203401980c0056013c05e029), (36,0xba01c407f03f019c0c0048820405e02d014807403400e), (91,0x3f81f80f806002b010202c), (96,0x76b07f03f01f0081), (124,0xe201fc0dc06b01780a403400e), (126,0x3380ec06e034019c0bc050027812404c00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd383688034e104200d384638034e082e00d381dc8034e191e00d382318034e058200d384098034e083a00d3819c8034e031600d381ba8034e100600d383988034e092e00d382328034e072a00d383388034e054a00d381648034e051e00d3814d8034e01ce00d3829b813da009b0c7d0026c0f14009b0c770026c006c009b02a10026c2834009b0b3b0026c253c009b02d90026c0094009b00230026c1d0c009b00110026c08dc009b06070026c0f0c009b03c10026c0efc009b02c50026c30dc009b02dd0026c0b44009b0be70026c0ec4009b03ad0026c0224009b004d0069c0eac01a703d70069c0ebc01a701e50069c25c401a703510069c2cc401a70be50069c2fec01a704170069c0b3c01a703b50069c164c01a708170069c0b0401a708130069c0ee401a7058f0069c040c01a702bd0069c107401a705ef0069c1c9c01a707bd0069c1aec01a703030069c04fc01a700cd0069c2fdc01a704190069c045401a70c830069c19e401a700d10069c2f4401a706d10069c208401a708c70069c06dc01a70c8f0069c0ce401a7018b0069c200c01a707310069c125c01a706710069c0a9401a702c90069c039c01a70551026d40346077e00d1809180346008e0c588066c0efc019b02d90066c0b44019b07270066c0c0c019b07bd0066c1074019b01030066c00a4019b0afd0066c02ec019b05a70066c0bac019b00dd0066c0444019b05470066c1394019b05490066c04ac019b06eb0273402ee078600bb8284802ee030207f68027c00a4009f03bf0027c0b64009f02d10027c1c9c009f03030027c1ef4009f01030027c1444009f07e50027c320c009f04e70027c0524009f01530027c13dc009f02eb03504013618fa004d81e1801360046004d804480136078a004d863b801360036004d815080136141a004d859d80136129e004d8012801360e86004d8156801360a22004d811b8013613da004d83f2801360782004d861b8013605ba004d85f1801360766004d835f801360d86004d84848013605ca004d8368801361042004d8463801361272004d864780136095e004d807b801360522004d8160801361026004d80db80136072a004d814d80136009a004f81dc8013e079e004f81da8013e0052004f85f28013e09ee004f862d8013e014e004f819c8013e0316004f81a88013e09b6004f815281cc2009b0c7d0026c31dc009b094f0026c006c009b00250026c2424009b06d10026c0a84009b08210026c0f04009b02370026c30dc009b02dd0026c12bc009b08130026c06dc009b03950026c0a6c009b08650026c0b04009b09390026c0a44009b09ed0026c008c009b05110026c231c009b00f70026c0f14009b0c8f0026c1afc009b06c30026c0b94009b03c30026c0224009b0a0d0026c0b64009b07430026c1f94009b03bf0026c0b44009b041d0026c17c4009b07270026c1ef4009b013f0026c0134009f00290027c13dc009f00a70027c0334009f04db0027c1dcc009f007d02ff4013618ee004d863e8013613da004d8011801360a22004d807b801360022004d811b801360036004d8150801360fca004d81e0801361712004d85b98013603ca004d819c801360316004d81a8801360a4e004d839880136092e004d8232801360ce2004d8152801360592004d81478013601ce004d829b813da004b00230012c0ab4004b0c7d0012c1444004b00110012c31dc004b02370012c181c004b001b0012c0a84004b09ed0012c0f14004b03c30012c0f04004b03bf0012c30dc004b02dd0012c2f9c004b03b10012c212c004b084f0012c2884004b03530012c2f34004b03d70012c162c004b0bff0012c2e04004b0bdd0012c2ed4004b0b830012c2e14004b01230012c0154004b03af0012c04fc004b01870012c2f94004b0bb30012c0ed4004b0b3b0012c2834004b03b90012c2dac004b058f0012c0224004b00290012c0094009b02af0026c2944009b0bd30026c00bc009b004d0027c1ff40e59002f81e1800be0f0a002f8375800ba009b003f0026c1d0c009b03bf0026c0bd4009b004f0026c101c009b04650026c0a2c009b08fd0026c01ec009b004d005dc03a40177053102704013e05ea004f801f8013e0e86004f81df8013e10da004f82348013e051a004f81458013e0e7e004f84948013e00f6004f80748013e0a6204e08017c013c005f08a90017c1184005f02cd0017c09a4005f002f005dc0b1c1019004f822f8013e08ba004f81668013e08a2004f8163800ba004b00290012c0f0c004b00890012c04d4004b00550012c048c004b003f0012c1d0c004b07e50012c0efc004b07470012c198c004b00a70012c02a4004b017f0012c0bec004b04f70012c1384004b05090012c0474004b004f02d34008e00220023863b8008e046e0023863e8008e0c0e0023800d8008e0542002384f68008e078a002381e08008e077e002381628008e186e0023816e8008e17ce0023859f8008e155e002384bd8008e1136002385fd8008e17ca0023840b8008e076a002381dc8008e083a002382d48008e077a002381e38008e0182002381818008e027e002384a78008e141a0023835f8008e0b1e002380148008e15fa00238011800961212002584bb800961042002584638009616c2002586478009608c6002581fc800960672002580c5800961286002581a8800960a4e0025815f800960e620025824b8009617960025833880096054a002581648009601ce002582aa8139a00470c370011c31dc00470c7d0011c27b4004700110011c2abc00470be50011c0ed4004703b90011c1074004705a90011c0ef4004706070011c0f1c0047013f0011c0efc004703030011c0f0c004700d70011c030400470be70011c2cfc0047089b0011c08dc0047001b0011c0a84004703c50011c0f04004702dd0011c0a6400470a210011c0d4c004708c50011c2d84004702c30011c209c004706dd0011c108400470c870011c2b2c004702c90011c06240047032f0011c0a440047045b0011c017c004702bf0011c052c09cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bd008ec059c0c0100dd808180376077e00dd818080376078600dd804480376027e00dd808a8037601a200dd839e8037605ce00dd80138037601c200dd8002803760aba04fc8069c08dc01a702a10069c105c01a709090069c208401a7071f0069c118c01a704810069c0d94090d004d8012801360046004d80088013618ee004d811b8013618fa004d8303801360036004d81508013613da004d83f280136078a004d81e080136186e004d816e8013617ce004d81d880136129e004d859d80136009a00d3843d8034e166600d386138034e0b0200d385b78034e124e00d385de8034e178600d385df8034e121200d384b88034e06a200d381728034e076a00d382c98034e102e00d3809a8034e027e) (ReplayFast.packedGroup 2 0x5808180016077e0005818080016078600058044800160e86000583038001607f6000582e480016100a0005809a8001602460005806e800160792000580ad8001601720005806880016072e0005839e8001605ce000580138001601c2000580028150201730135005cc1d0c017307e5005cc0f04017303bf005cc02e4023b013b008ec1cdc023b))))
def a11 : List (Nat × Nat) := [(2,0x1da8d5e5f82aa07101f809104081fc0d406802e013c09a04901780b403e019), (17,0x3c41c80d4060024409e02e), (18,0x3c41c80d4060026412204f), (23,0x35887102000fd07c03c41c80d006402c015007f03c813c09a04901680a804800c), (38,0x3f41e20e406a030012204f), (39,0x6b12aa07102000fd07883900ec07403701a00bc05c02c013c09a049016807403400e), (93,0x1c403f81d80dc05b02780f805401d), (102,0xeac6b10e204001fa0f107201d80dc05c02b013c09a04901f00b405401d), (104,0x5540e201fc0ec050027813407002f015007c032004), (105,0x5d008003f01f00f107083501900a904e0260122021)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d10028c0b6400a307270028c001c00a300250028c0f6400a302710028c213c00a30bf10028c04d400a303bf0028c01cc00a303c10028c0d4c00a3013f0028c211400a303c30028c035c00a302a10028c0f1400a300c70028c13d400a3017f0028c031400a3097d0028c0a5c00a3002f0028c164c00a302430028c118c00a304310028c0b0c00a3034d0028c0e5c00a302d70260400be077e002f8039800be0786002f806b800be17e2002f809a800be09ea002f8055800be0c76002f80bf800be0d5e002f820e800be0782002f83ce800be18ba002f8373800be0fda002f85bd800be0c3600f88012c04d4004b02ad0012c0a9c004b02ab0012c17e4004b09cf0012c314c004b04930012c0b34004b02c90012c164c004b023302304001e18fa0007863b8001e109e000784258001e186e000784f68001e0036000780028001e11e6000781d58001e075e000785f28001e076a000781dc8001e083a000782d48001e077a000781688001e05b2000783938001e027e000781df8001e0606000784228001e07860007806b8001e0be2000784038001e0fca000781e28001e07820007816e8001e17ce000781d88001e075a000783f58001e07b6000781778001e104e0007836e8001e005e000781198001e045e000782c98001e0b1e000780948001e004a000781578001e016a000785658001e181a0007831a8001e16f6000781488001e0052000780918001e00720007802a8001e15fa000780288001e0116000782088001e05d2000780708001e000e06208028c00a400a302d10028c0b6400a307270028c04a400a302ef0028c17c400a3041d0028c013c00a301330028c0fe400a3012d00354013e05a2004f816c8013e0e4e004f820e8013e0be2004f80148013e15fa004f81e18013e077e004f806b8013e0176004f802780146021a005180888169a009f03bf0027c0b44009f02d90027c1c9c009f03030027c201c009f07e50027c139c009f004f0028c018407dd002f863e800be17ce002f863b800be0036002f8002800be11e6002f81d5800be07b6002f836e800be104e002f83f5800be05de002f8153800be1096002f81d7800be17ca002f81da800be0772002f8168800be05b2002f8393800be108a002f84f6800be083a002f82d4800be077a002f8150800be085a002f81e2800be0782002f861b800be05ba002f81d8800be075a002f8008800be0b1e002f8028800be0b26002f8012800be055e002f805a800be08ba002f831a800be08a2002f8014800be0dfe002f8154800ba00a303530028c090c00a3046f0028c118c00a308130028c207400a303770028c271c00a301f50028c0d3400a301d10028c130c1019002581778009618fa0025863b80096109e0025842580096077e0025800d80096000a00258479800960756002581d78009617ca002581da800960772002581688009605b200258393800960606002584f680096083a002582d480096077a002583f2800960786002580128014616fe00518010801460f0a004c8012c31f4004b0c770012c006c004b00050012c23cc004b03ab0012c0ebc004b0be50012c0ed4004b03b90012c0b44004b02d90012c1c9c004b01290012c0bbc004b03bf0012c0c0c004b08450012c0f0c004b09ed0012c1074004b05a90012c0ef4004b00d70012c17c4004b08070012c1f94004b0c370012c0b74004b00290012c2bf4004b07850012c009400a3008b0028c013400a30c0d0028c2dec00a300390028c104400a302e90028c038400a3000703104013605de004d8006801360cae004d83c1817fa004b02d10012c0b64004b07270012c04a4004b03bf0012c0c0c004b06af0012c1074004b07e50012c220c004b00790012c01ac004b012d037340046130a00118126800460c5e001182378004606e207248002c006c000b02a10002c31dc000b0c7d0002c27b4000b03c10002c0efc000b0c370002c2f8c000b03b30002c181c000b00110002c0014004b00250026c0304009b05a90026c1074009b03b90026c0f54009b03b50026c256c009b0be50026c0ebc009b03ab0026c162c009b0a210026c24cc1211002580028009600220025800d8009618fa002581e080096077e0025863b80096186e0025816e8009617c6002581d980096129e0025801180096009a002584848009612b60025801280f52009b0c370026c0b74009b0be70026c0ec4009b03ab0026c0f5c009b03af0026c0794009b0be50026c2b94009b059101da40096186e002581688009618fa0025816c800960f7a0025839380096027e002581df800960606002582f880096083a002581e180096000a0025863b800960022002585a080096078a0025816e80096166e00258044800960e860025811b800960036002581508009613da002581e0800961042002584ad80096118e0025849c80096191e0025823180096170e0025807b8009605220025819c800960316002584f280096057e002580f28009606a20025839880096092e0025816580096054a002581648009615f60025826d8009602a204e68011c08dc00470a210011c2cbc170d000580088001618ee0005811b8001618fa000583038001605260005800d800160542000584f680016100e000583f280016078a000581e1800160782000581df80016186e0005816e8001617c6000581d980016076e000581fd800160b920005828880016004600058156800160e860005801280016009a00058060800160b520005860c80016083a000581dc80016076a000585f280016075e000581d5800160b16000584bc800160d86000580f2800160e66000584b88001601120005818080016082e000581e58001605820005806980016106a0005841f800161082000583e5800160bfa000581e7800160592000581308001602060005840680016059600058002801460eaa005185e38014606220051808a80146180e005180138014601ee005182de8014600fa0051809b8014601ce005182a881cda004f02f70013c037c004f06e90013c01440c45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8450003c27b4000f041d0003c16a4000f03bd0003c0a84000f03c30003c0f04000f0c370003c0b74000f0be70003c0ec4000f00070028c009400a303d90028c09c400a300510030c08cc00c3022f0030c164c00c3002f0030c0abc00c309110030c096400c308130030c091c00c309170030c06cc00c309150030c0d2400c303210030c26dc00c308bf0209400be17e2002f820e800be0b52002f81de800be026a002f81df800be00e6002f81e1800be01ae002f827a800be005e006180628249200a30c770028c31f400a3001b0028c001400a308f30028c2f9c00a303b10028c30dc00a302dd0028c0eac00a303af0028c2f9400a309ed0028c0ed400a303b90028c107400a305a90028c0ef400a3) (ReplayFast.packedGroup 2 0x14601120051809a8014601ae005183a3801460f3a005180568014608660051817b801460dce0051807780146025604028003c31f4000f0c770003c213c000f084b0003c006c000f00050003c23cc000f03ab0003c0ebc000f0be50003c0ed4000f03b90003c0b44000f02d90003c1c9c000f03c50003c0d74000f))))
def a12 : List (Nat × Nat) := [(2,0xf10720350180091), (3,0x7e83c41c80d4060026409e029), (8,0x10007e83c41c20d40680334140099), (17,0x4001fa0f1070830016e099048813806e028), (18,0x65f0e204001e20e106002400fe07902780bc05a029), (19,0x1d00d806803281600a004d02480f00700320168084032016), (23,0xd621c407f03e018009e04801e40e004f02480c005e029), (38,0x35881fc0d404f026812407803801b80b4052011), (39,0xd625540e204001fa0f107201fc0ec06e034017809e04d02480b4054024010807403400e), (40,0xe0607f03c81c809e04d02480f007603701800bc05a00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f85f88013e00a2004f80588013e181a004f85bd8013e16ea004f808a8013e190600d08012c001c004b00050012c006c004b02a10012c31f4004b03c50012c31dc004b0c370012c0b74004b0be70012c0ec4004b03ad0012c0094009f006b0027c1bcc009f08210027c12bc009f086504094009618fa002581e18009617ce002581d88009618ee0025800d80096000a002584798009600220025843d800960756002581eb800960fd2002581ed800960112002584f680096075e002585f280096076a002581dc80096083a002582d480096077a0025809a80096000e0025861b8009605a20025816c800960e4e0025809f80096108a002581df8009601ae00258357800960be200258150800960fca0025816e80096075a0025820b800960b26002581608009604a20025840980096049a0025837980096057a002582c780096127200258066800960522002585bf80096016200508008c001c00230c7d0008c31dc0023001b0008c0014002308f30008c0eac002303af0008c2f94002303b50008c0ee4002302d10008c0b64002307270008c1444002303c30008c0efc002309ed0008c1074002305a90008c0ef4002300d70008c0a84002303c50008c0f0400230c370008c0b7400230be70008c0ec4002303ad0008c0a9c0023004f0008c08cc0023022f0008c164c002301290008c015c002308350008c1b44002308210008c24e4002302910008c0044004b02ad0012c01cc004b01350012c009400fb08e3003ec0f6400fb0271003ec003400fb090f003ec0abc00fb0911003ec204c00fb01b7003ec0e5400fb01bd003ec07ec00fb041303db40036001e000d8006818ca002309390008c2084002306d10008c20d4002302330008c08bc002305bb0008c2114002303ab0008c10b4002303c50008c0f0c002303c10008c0efc002307eb0008c0f6c002302ab0008c209c002301210008c0684002301a70008c111c002304550008c004400fb007d0055c02ac015b02590056c204c015b01b70056c0e54015b01fb0056c11e4015b01d10056c07c4015b03f50258402ae104200ab8205802ae114e00ab8243802ae06ea00ab81ca802ae03ea00ab80ff802ae03a200ab8222802ae04d2080c803ec068400fb0827003ec1b4400fb042d003ec0f1400fb03c1003ec09e400fb01db003ec077400fb0753003ec203c00fb03f3003ec06dc00fb06f1003ec07d400fb028104064015e18ee005780278015e045e005780038015e18fa0057800d8015e000a005784798015e0756005781d78015e17ca005781da8015e0772005781688015e05b2005783938015e13da0057820e8015e0b52005781de8015e0542005781e28015e07860057861b8015e05ba005785f38015e0762005781d68015e0de6005781288015e00f20057813c8015e04ee0057802b801f604e2007d801280f6200af0c37002bc0b7400af0c7d002bc0f1400af001b002bc0a8400af0be7002bc0ec400af03ad002bc001400af06f3002bc310c00af080f002bc0f0400af03c3002bc31dc00af0251002bc01e400af0269002bc203400af0281002bc0d7400af0845002bc23cc00af03ab002bc10b400af07eb002bc0f6c00af02ab002bc209c00af06dd002bc015c00fb060d003ec074400fb07c1003ec0d0c00fb037900fa401e60eea007980ff81112009f00070027c0014009f001b0027c0a84009f0c7d0027c0f14009f0c770027c30dc009f02dd0027c2f9c009f03b10027c0eb4009f004f003cc01ac00f306f3003cc208400f304af003cc21941025006b8128801ae1886006b8474811ba009f02a70027c001c009f0c7d0027c2114009f05110027c31dc009f001b0027c0014009f08f30027c0a84009f042d0027c0f14009f03c30027c0f04009f0c370027c0b74009f0be70027c0ec4009f03ad0027c105c009f02510027c204c009f024d0027c1bcc009f01b70027c1b44009f08210027c24e4009f03950027c118c009f032d0027c07fc009f08a70027c013c00d702ad0035c00b400d704b30035c09c400d703250035c147c03e9004f83688013e0b76004f81d58013e085a004f81e08013e0fd6004f81ed8013e0556004f84138013e0242004f80d38013e088e004f822a8013e0022004f80fa8013e03a2004f80ee8013e08a2045c8008c0d0400230343024d4001e186e0007863b8001e18fa000784f68001e0036000780028001e11e6000781d58001e075e000785f28001e076a000781dc8001e083a000782d48001e077a000781688001e05b2000783938001e027e000781e18001e077e0007806b8001e0d5e000781508001e0fca000781e08001e05ba000785f38001e0762000781d68001e1096000784278001e000e001181eb8004610f6001183f480046011e001181ed80046026a001185f88004600c2001182c9800460022004f81178013e0b1e004f80288013e0162004f86068013e0c6a004f85bd8013e0246004f802a8013e009e006b8375801ae02b2006b850080e5a00c302430030c099c00c3019503274004618ee0011863e800460036001180028004611e6001181d580046075e001185f280046076a0011861b8004605ba00118150800460022006182c7801860786006185f3801860762006180038018610f6006181eb801860fd2006181ed801860112006184278018617e2006184f68018607720061820e801860b52006181de80186026a0061842580186011e006181688018605b20061839380186027e00618357801860fca006181df80186075a0061802880186055e0061805880186181a0061831a8018616f6006180148018602460061802a80186009e00618164801860dd6006182308018602b200618077801860256006182a782b9a009f03bf0027c0f0c009f07e50027c1074009f06af0027c0b44009f02d90027c1c9c009f00510027c0abc009f01030027c0224009f01350027c1444009f05f10027c0f04009f004f0030c0a8c00c302f50030c0bdc00c305230030c234c00c303a70030c0e0c00c3007b0030c03f40ce1) (ReplayFast.packedGroup 3 0x4f82c98013e0b1e004f802780146106a00518410801461272005181488014611c6005180288015e01620057831a8015e00ae007d8205801f60582007d8409801f6057a00cc802bc1b4400af03c5002bc229c00af0487002bc0dd400af0801002bc1adc0729004f863b8013e18fa004f800d8013e000a004f84798013e0756004f81d78013e17ca004f81da8013e004a004f81178013e0b1e004f81198013e0b26004f815c8013e0786004f85f38013e0762004f80088013e10f6004f81eb8013e0fd2004f81ed8013e0112004f80038013e186e004f84f68013e0772004f820e8013e0b52004f81de8013e05a2004f816c8013e0e4e004f809f8013e077e004f81818013e0d5e004f83f28013e05ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x785f28001e076a000781dc8001e083a000782d48001e077a0007806b8001e0d5e000782f88001e0542000783f28001e186e0007816e8001e05a2000785f38001e0762000781d68001e05b2000784228001e0e4e0007809f8001e000e001180088009607ae0025843d800960fd2002581ed80096026a0025804480096004a004f81198013e045e) (ReplayFast.packedGroup 1 0x1e18fa000782888001e0786000781df8001e18ee000784f68001e0036000780028001e11e6000781d58001e075e))))
def a13 : List (Nat × Nat) := [(3,0x1fa0f1072035018004f), (6,0xba40980480124052009), (48,0x7883841920b70548280132037), (53,0x8003f41c20d006482ec14009d), (60,0x8003f41d80dc05d828013a03b)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db002ec238c00bb0089002ec2d4c00bb02af002ec2c6c00bb0395002ec1c6400bb06b7002ec0c940f710025849c80096052200258410800960da20025841a80096083a002582d4800960776002584f680096077a002581e28009600ba00258205800960902002581b280096037e002581ca80096052e00258012801ee021e007b80898160a00bb06d1002ec0f1400bb02bf002ec204400bb0025002ec06fc00bb029701ca4015e11e6005781d58015e075e005785f28015e076a005781178015e0b1e005785ba8015e0786005781df8015e01ae005781508015e078a005781e08015e17ce005781d88015e075a005783798015e16f6005780288015e07ae0057843d8015e0fd2005781328015e025e005781ed8015e17e2005780448015e00ba0057812c8015a00bb0265002ec272400bb07cd002ec0d3400bb027d002ec1664101d005781aa8015e10220057811c8015e0b320057841c8015e0692005781a68015e051e005782478015e16a6005780f88015e055e04528028c0efc00a300470028c048c00a303ab0028c0ebc00a30be50028c0ed400a3022f0028c163c00a302330028c164c00a303010028c0f0c00a300d70028c0ee400a306af0028c17c400a3041d0028c201c00a307e50028c0f0400a30be70028c0ec400a303ad0028c003400a305f50028c171c00a3005d0028c1fac00a30051002bc0bbc00af0259002bc20ec00af05e3002b4017601ae005d803980176026a005d85f880176169a005d83738017605e6005d818b8017601be005d81d080176024e054a8028c107400a305f10028c0efc00a300470028c0f0c00a300d70028c17d400a305c70028c048c00a303c50028c0d6c00a303010028c0eac00a308070028c1f9400a303c10028c1fac00a303db0028c0aac00a302ef0028c178c00a30051002ec102c00bb0057002ec203c00bb0839002ec1c9400bb086f002ec1cbc00bb033302244015e06aa005782ca8015e04fa0057802e8015e0236005780768015e0a7e005782ce8015e05a604f88028c0c0400a302bf0028c204400a302390028c166400a305830028c0a5400a3013d0028c039400a3053d027f40006186e0001863b8000618fa0001800d80006000a00018479800060756000181d78000617ca000181da8000607720001820e800060b52000184f680006000e0001863d8000617ce0001816e800060542000181de800060182000180088000616ea000181dd8000602b6000181e08000606aa0001828880006078a000181df800060762000181d68000600020051841a801460da200518410801461272005183dd80146095e00518231801461056005184eb801460522005181608014609020051815f801460b1e005182c980146037e005181bf801460dee005181ca80146052e005180f980146004a005181eb801460fd2005181328014609660051824780146068e06d28012c040c004b03bf0012c0c04004b05110012c0f0c004b00d70012c17c4004b041d0012c1f94004b000d0012c17d4004b04ff0012c171c004b00ff0012c058c004b04f90012c1804004b03190012c0fe4004b0889034340006186e0001863b8000618fa0001800d80006000a00018479800060756000181d78000617ca000181da8000607720001820e800060b52000184f680006000e0001863d8000617ce0001816e800060542000181de800060182000180088000616ea0001860680006077600018288800060786000181df8000601ae000181d880006075a000183798000616f6000180238000600a2000182c980006004a000181eb8000610f600018399800060fd2000181328000607b6000185f88000601120001802b800060b1e000182fe80006025e000181578000616a6000183a38000615620001803d800060002007d80748157a00af03c5002bc0d6c00af03c1002bc093c00af082b002bc11bc00af0811002bc270c00af086f002bc0e0400af05ad002bc0d3400af0495002bc233400af026b0406401460482005181318014608de005183ee81f32004b0c7d0012c0efc004b0c370012c31dc004b001b0012c0014004b08f30012c0eac004b03af0012c2f94004b03b50012c0ee4004b041d0012c16a4004b09ed0012c001c004b0c7b0012c2f9c004b02dd0012c0a84004b03bd0012c0304004b00110012c2dd4004b0b7b0012c011c004b03b10012c0eb4004b06f30012c0c04004b03bb0012c056c004b03c30012c035c004b06af0012c17c4004b03c50012c0034004b05f50012c009400a300730028c04d400a30bf10028c1e1c00a303d90028c014400af058f002bc171c00af0b4d002bc1b9c00af02f3002bc0c5c00af00df002bc0e8400af012702a540146049e005183ea801460472046e8012c0efc004b00470012c0f0c004b09ed0012c0ee4004b041d0012c16a4004b03bd0012c035c004b05f50012c0ec4004b03ad0012c0044004b000d0012c048c004b03010012c0f04004b03550012c0eec004b05f10012c0eac004b08070012c1f94004b03c50012c1fac004b03db0012c0aac004b02ef0012c10d4004b08270012c009400a3058f0028c178c00a303d10028c013c00a302c10028c092400a307dd0028c204400a305890028c167400a3005d0028c03b400a3053f0028c0b4c09f1004f81e28013e06b6004f82968013e08de004f81b88013e1022004f841c8013e0e4a004f84378013e0e5e004f819981122004b035b0012c093c004b082b0012c20a4004b046f0012c0abc004b02bf0012c0dc4004b08110012c20f4004b086f0012c0a3c004b02950012c19d4004b0095027f400460782001181aa800460a22001181d580046078a001181e180046077e001181d88004610960011842780046048a001182d9800460592001181318004604ca001184178004607ae001180088009604f60025813a800961642002581ec800960f2a002581ed800960dba002585658009603b2002584508009608f2002584428009603de046a8008c2c8c002302450008c1ca40023046f0008c0dec0901) (ReplayFast.packedGroup 3 0x781268001e16aa000783798001e10ca000780a08001e0346000784068001e04d20007820f8001e013a04768000c31f4000303c30000c0efc00030c770000c27b40003001b0000c0014000308f30000c0eac000303af0000c2f94000303b50000c0ee40003041d0000c16a4000303bd0000c035c000302a10000c0f1400030c370000c0b7400030be70000c0ec4000303ad0000c1444000300070000c31ec000300c10000c0eec0003015b0000c004400030b750000c0004004b02330012c08bc004b05930012c163c004b00570012c20d4004b06d10012c2084004b09390012c18d4004b07bb0012c0a44004b011f0012c009400bb03d7002ec21ec00bb07e9002ec099400bb0029002ec04bc00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b90000c1074000305a90000c0004000f05910003c2064000f022b0003c207c000f04af0003c118c000f00070008c0304002308470008c1c74002308110008c08e40023037d0008c19dc0023025d0008c16fc0023052f01ce4001e0456000781508001e103e000782318001e095e0007840c8001e191a000784f68001e108a000781288001e1026) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc370000c0b7400030be70000c0ec4000303ad0000c31dc00030c7d0000c27b40003001b0000c0a84000300050000c23cc000303ab0000c0ebc00030be50000c0ed40003) (ReplayFast.packedGroup 0 0x3))))))
def a14 : List (Nat × Nat) := [(0,0x7883901a80c0), (39,0x1c408003e41c20dc06a03401980af056028013a090), (40,0x2e887101f20f107083501a20c0050027813a09804801fc0fa07a02780a403e019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc51001fc1634007f0c5b001fc0794007f0abb001fc24bc007f0349001fc1a24007f094d001fc12e4007f0255001fc3014007f0a9f001fc00a4007f06c1001fc2a340811002581c98009604a605008008c0b64002302d10008c30dc002300050008c1f8c002303b90008c0ed400230be50008c0ebc002303ab0008c216400230c710008c1614002302dd0008c0004002303930008c0f14002304c30008c0d740023042d0008c0f04002302930008c2f8c002303b30008c0a64002308550008c0cc4002303530008c100400230b290008c2a340023003f0008c0044004b02a10012c065c004b0c570012c02a4004b001b0012c162c004b0c910012c3194004b04270012c0d9c1371001b84068006e03ca001b8130828620023080d0008c1444002303c50008c0f04002303bf0008c246c00230c650008c001c002302310008c06c4002303cf0008c316c002301930008c098414310007851a8001e0a2e000783fe824ea000b00010002c30dc000b02dd0002c2f8c000b02df0002c0b84000b0be90002c19fc000b06a30002c302c000b0b510002c287c000b036d0002c082c000b03690002c0834000b08d70002c2064000b022d0002c1074000b05f10002c1764000b0be50002c2fac000b09010002c222c000b00050003c0044000f0007000dc1fe4003709db000dc1614003702af000dc19e4003706cb000dc006c004b057b0012c168c004b0b570012c2fbc004b05870012c1eb4004b078f04c64006e17c6001b816f8006e0002001b81708006e041a001b81058006e1202001b86058006e0d46001b85f28006e17d2001b83fc8006e0b0a001b833c8006e075e001b81d58006e0d86001b833f8006e083a001b82d48006e186e001b816e8006e143e001b85f58006e045a001b846b8006e16a2001b81de8006e187a001b846a8006e0152001b80128006e00360057814f830c2000f00010003c2f8c000f067f0003c1074000f05a90003c2fa4000f08b70003c1c44000f0c370003c0b74000f02e10003c287c000f08d70003c145c000f05d90003c08b4000f02df0003c0834000f020b0003c0db4000f03930003c30ec000f0007002bc143c00af0bed002bc078400af0967002bc284400af04a1002bc20b400af04a7002bc0d7c0f9100118000800460d46001185f280046075e001181d580046000a001183618004605be0011817080046041a001185f1800460416001184458004612020011861b8004605ba001185f480046143e001185f5800460cfe001182ec800460be20011820e8004616a200118605800460022005783fc8015e0b0a0057833c8015e0d960057802b8017614e6005d85ab8017606be005d852e80176004a06be802bc2f8c00af02df002bc000400af02e1002bc083400af020b002bc240400af0c0b002bc1a8c00af0be5002bc2fa400af0011002bc1fe400af0585002bc19e400af03af002bc0eac00af06c3002bc19fc00af041d002bc16a400af0c37002bc0b7400af0a1f002bc2fac00af022d002bc235c00af0b51002bc0ef400af0c3d002bc235400af00a9002bc006c00af0025002bc1afc00af075b053740096014a00258053800961396002583ac826320037067f000dc1074003705a9000dc0ef400370be9000dc2064003709db000dc0abc003703af000dc0eac003706c3000dc10ec003702e1000dc1b0400370905000dc254c00370c47000dc30d414dd001180008004617c60011833f80046083a001182d48004617d20011845b800460e22001181168004610320011861b8004605ba001181708004611ae0011816f80046041a0011810580046143e0011861d80046000e001185f68004603c2001184b3800460d5a001182338004614f60011822880046070e00118225800460652047a8002c0004000b06a30002c2f94000b03af0002c0eac000b0be30002c19fc000b05d90002c10ec000b041d0002c16a4000b02df0002c0b84000b020d0002c082c000b088b0002c2404000b0c370002c0b74000b0be90002c287c000b0beb0002c17c4000b022d0002c2064000b0b510002c22dc000b03930002c0d8c000b00050008c0a84002301c50008c065c002301c90008c1b04002307090008c1afc00230011000dc1fe4003709db000dc236400370a23000dc1614003702af000dc0974003709c1000dc0ef400370671000dc2fbc00370c3d000dc01d4003700550596400460002001185f1800460cfe0011820e800460b52001185f480046116e0011838880046045a0011840c80046186e0011816e8004605c20011846b8004605be001181068004604160011850f800461876001180038004617da001180f0800460e6a00118356800460896001181948004608a2001181c3811ea000b00010002c1a8c000b0be50002c2f8c000b067f0002c1764000b0be90002c08b4000b0c370002c0b74000b02e10002c235c000b02df0002c0834000b03690002c287c000b08b70002c0e4c000b03630002c0d84000b00050008c24d400230c2f0008c1614002300070008c2364002309bf0008c288c0023025d028c4001e0002000785f18001e0cfe0007820e8001e0b52000785f48001e1032000781708001e06da000783518001e07260007861b8001e05ba000781e38001e1876000782878001e16ae0b588002c0004000b06a30002c2f94000b03af0002c0eac000b0be90002c22dc000b07110002c2f8c000b067f0002c1764000b022d0002c2064000b02df0002c0b84000b020d0002c082c000b03930002c0d8c000b03610002c30dc000b02dd0002c1b04000b00050003c2364000f03570003c288c000f082f0003c1cac000f04730003c221c1225000580008001617c60005833f80016083a000582d4800160d46000585f28001617d2000581168001610320005861b8001605ba000581708001611ae0005816f80016041a000581058001606da0005850f80016116e000581c980016078e0005861d800160a1e000585f780016000a000786228001e01b205848002c1c44000b01e10002c2844185d) (ReplayFast.packedGroup 3 0x3af001fc0eac007f0011001fc1b0c007f0363001fc0d84007f0511001fc2164007f040f001fc31c4007f03c3001fc0f04007f03bf001fc00fc00bb0235002ec06c400bb03cb002ec015c00bb0c05002ec017400f70075003dc319400f70a9f062d401d60636007580cf81dc200bb06c1002ec2a340e05005781e28015e06ba005781e18015e0a36005780ff82232007f02d9001fc0b44007f0c37001fc0014007f07e3001fc2f8c007f03b3001fc0b74007f0001001fc0f14007f035d001fc0094007f03cf001fc0ee4007f03b5001fc2f94007f03af001fc0eac007f0011001fc1b0c007f0393001fc130c007f080d001fc2164007f0c71001fc1444007f0845001fc0f0c007f03c1001fc0efc007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29003dc079400f70261003dc2aec00f709e5003dc24bc00f70461003dc1a2400f70ae7003dc294c00f70097003dc0b040991005d81ae801760c5a005d80ff82232007f02d9001fc0b44007f0c37001fc0014007f07e3001fc2f8c007f03b3001fc0b74007f0001001fc0f14007f035d001fc0094007f03cf001fc0ee4007f03b5001fc2f94007f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6c3003dc0b9400f703c5003dc0d7400f70025003dc0e4c00f704c3003dc203400f70845003dc1f9400f703c3003dc0f0400f70c51003dc176c00f7058d003dc316c00f7) (ReplayFast.packedGroup 0 0xf703af003dc0eac00f7))))))
def a15 : List (Nat × Nat) := [(2,0xe283f41e20e4070030012204f), (3,0xf1072034019c0b705702b014a0a004f0264122037), (8,0x7e83c41c80e0060026412204f), (13,0x3c41d40e405b82a4122088), (18,0x2000fd078835419a0bc), (31,0x7e83c41c80e0060028012204f), (43,0x38810007e835414009d), (46,0x4001fa0d505d827412203b), (58,0x3781760b7050027c122087), (61,0x31a07102000fd07883901c00d506802b8130091027813404001d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8557801ee055a007b84f18096a00e303c10038c01c400f706d10426401c6075e007181d5801c60786007183e2801c60d8200718658801c6151a00718557801c611fe0071805a8290a007f0005001fc0004007f0363001fc30dc007f02dd001fc2f8c007f02e1001fc19fc007f041d001fc17c4007f05d9001fc16a4007f003f0038c0a8400e30071003dc01f400f7007b0046c0f1c011b0a230046c29d40951007d861b801f605ba007d8000801f616a2007d816f801f605c2007d8105801f6041a007d81c9801f606da007d8038801f60a1e007d85f7801f6060e007d801f801f60542007d8351801f617ca007d81d7801f60756007d85f1801f60cfe007d820e801f61116007d81e9801f6000a007d8601801f60bb2007d8084801f60be2007d85f4801f61032007d845b801f61816007d822b801f606be007d8446801f60dc6007d834c801f61166007d81e6801f6059a007d8046801f600fa009d85f6802760e1a009d804e8029603be00a584128029604c200a580e78029608ba00a5814380296042e0822804ec0aac013b02df004ec0b84013b020d004ec082c013b0c0b004ec2fac013b0acf004ec0bbc013b00930370401f60d82007d816f801f605c2007d8106801f60416007d8480801f60b86007d8084801f61116007d833f801f60be2007d820e801f6116e007d806c801f60162007d8365801f61836007d86268263200f70c37003dc0b7400f70001003dc2d4400f702df003dc0b8400f7020b003dc083400f70393003dc0db400f7050f003dc2fbc00f70307003dc1a8c00f70be5003dc0ebc00f70c03003dc042400f70be3003dc240400f708b7003dc302c00f70be9003dc27ac00f70715003dc161c00f7007b003ec081c00fb0c25003ec20c400fb0c4905f5401c6007e00718150801c6000200718351801c617ca007181d7801c6000a00718601801c617c60071833f801c60bb200718084801c6083a007182d4801c605be00718170801c6041a00718105801c6111600718480801c6186e0071816e801c616a200718155801c60be2007181b4801c606de007181b6801c6116e00718605801c617d2007181c9801c61876007184e4801c617d60071839d801c6159e00718177801c6010200718049801c600e2007d8221801f61322007d819f801f6067a007d8158801f606aa007d8251801f60952007d8475801f609d2007d82c3801f614de007d8566801f610ba007d8339801f61892007d8102801f6113e007d81948080200e302c90038c097400e309c10038c19c400e30bef0038c15a400e309d30208400fe0002003f8351800fe17ca003f81d7800fe0756003f85f1800fe0cfe003f820e800fe0b52003f82ec800fe17d2003f840c800fe05c2003f81b4800fe06de003f81b6800fe186e003f816e800fe16a2003f845b800fe000a003f81c9800fe1282003f835f800fe0612003f801f801c6013a007184e4801c6078e0071861d801c60a1e00718038801f613d6007d838a801f600f6007d8103801f603be08248038c0b7c00e300010038c0b8400e3020b0038c083400e303930038c30dc00e302dd0038c0db400e30be30038c19fc00e3041d0038c16a400e303690038c272400e30c3b0038c143c00e30bef0038c0f1c00e301170038c1a8c00e30c030038c2f9400e303af0038c0eac00e306bf0038c01c400fb0c0b003ec240400fb05c3003ec10ec00fb0be9003ec206400fb0b51003ec0aec00fb06c1003ec01f4014b00110052c0864014b099305f6402760d46009d85f280276075e009d81d5802760d86009d8172802760612009d86018027600e2009d8084802760556009d816f8027605c2009d8106802760416009d85f18027617d6009d839d8027611d6009d852080276149a098c801fc30dc007f02dd001fc0004007f0b51001fc1a8c007f0be5001fc0ebc007f03ab001fc0014007f0393001fc0b84007f036f001fc22dc007f0941001fc1afc007f0309001fc300c007f0be3001fc19fc007f05d9001fc01c4007f0c0b001fc0b7c007f020d001fc082c007f0901001fc170c007f0109001fc10ec007f041d001fc16a4007f0be9001fc2064007f0369001fc0db4007f02bb001fc0d8c007f093f001fc0f1c007f0c3b001fc045c007f050f001fc2fbc007f003f004ec0864013b021b004ec01f4013b0935004ec161c013b007b004ec081c013b0a15004ec20c4013b0c4905f5401f617de007d8601801f617ca007d81d7801f60756007d835f801f600e2007d8360801f60022007d85f6801f61306007d8610801f60b0e007d8366801f60c2e007d808c801f6017e007d85018169a007f02df001fc0004007f02e1001fc082c007f020d001fc0e4c007f0c37001fc0b74007f036d001fc2f8c007f067f001fc1764007f041d001fc16a4007f036f001fc0014007f0363001fc24fc007f0c3b001fc143c007f0bef001fc0f1c007f0b51001fc1a8c007f0be5001fc0ebc007f03ab001fc22dc007f0941001fc1afc007f0309001fc300c007f0071001fc0424007f0901001fc0da4007f0c0b001fc2fa4007f003f003ec24d400fb0587003ec01ec00fb0993003ec285400fb0c4905f5401ee0d46007b85f2801ee0b0e007b816f801ee05c2007b8105801ee041a007b85f7801ee0556007b8601801ee17c6007b833f801ee17da007b82ed801ee01aa007b805882d3a007f0bef001fc300c007f05d9001fc2f94007f03af001fc0eac007f06bf001fc01c4007f02ab001fc2fa4007f06c1001fc0044007f0bed001fc264c007f08b1001fc308416b50011835f8004600aa0011806c80046016208708002c0004000b03930002c0b64000b0c370002c0b74000b02d10002c2f8c000b03b30002c0014002303c10008c0f0c002303c50008c2164002307e30008c0d74002304c30008c31c4002303b90008c0ed400230be50008c0044007f0025001fc0f3c007f003f003dc0a8400f7005d003dc301400f7007b003ec06bc00fb01ad003ec006c00fb0c5b003ec09c400fb075d003ec07f40915) (ReplayFast.packedGroup 3 0x2ab004ec0234013b0585004ec176c013b09e3004ec00dc1501008d81d7802360756008d81e080236055a008d83f480236155e008d856880b8a00f702ab003dc0ebc00f703c3003dc161400f705db003dc1d0c00f709e3054c401c6186e0071801f801c610b200718422801c600020071815d801c605b200718168801c60fc6007181dc801c6076a007185f2801c6075e007181d5801c61882007185f1801c607660071816e801c6078a007181ae801c6004a007181e7801c6000a00718601801c6020a007181e1801c600ae00718555801c6180a00718038801ee0d86007b803e801ee00f6008d8022819b200fb03af003ec0eac00fb0979003ec004c11fd007b81d7801ee0756007b8361801ee05c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d822b80276180a009d800f80276013a00a584bc8029611fe00a5815380296016600a58039802960e8600a5801b8029615a20a92804ec0414013b07e5004ec0f0c013b) (ReplayFast.packedGroup 0 0x9d815080276076a009d85f280276075e009d8601802760782009d81df8027617c6))))
def a16 : List (Nat × Nat) := [(2,0x3f41e20e4070030012204f), (8,0xba00ba04e024007602f016808003e011), (31,0x7141fa0f1072038018004f), (56,0x3f41e20e4070030014004f), (61,0x6af31a07101fc0f1057024009e049016808003a011), (62,0x18d0aa81c4078827013004f016008003a011), (70,0xd1065d31a07101e20d5057827c12004f016808003a011), (78,0x34407101e20e006a830014209c048013c09a024)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d861b800b605ba002d8257800b60586002d81b1800b60872002d8474800b6047e002d815f800b600e2002d81e0800b60786002d81e2800b60726002d825d800b603fa002d8261800b6101a002d80fb800b610c6002d84a7800b605ae002d825e800b60a52002d8216800b6077e002d8213800b617c6002d81d9800b6005a00a785f28029e180a00a781d78029e0bb600a781d58029e0d8600a781728029e060200a78053802ae077200ab81e7802ae079600ab8627802ae18b600ab8014802ae04e600ab81c4802ae071600ab81a8802ae003600ab8573802ae03ea00ab8145802ae012a00ab814b81ed2014f03bf0053c0c04014f05850053c1d0c014f08070053c1f94014f03c10053c0b64014f02d10053c1c9c014f07bd0053c04fc014f0c670053c04d4014f001b0053c0274014f03970053c0a2c014f01750220400b600e2002d842c800b60a22002d8000800b606c6002d81b0800b6000a002d811b800b60496002d861b800b605ba002d8257800b608ea002d8161800b60782002d81e1800b6078a002d81c9800b60976002d80fe800b60986002d8406800b603ee002d8431800b605ae002d825e800b60a52002d8213800b605b2002d8168800b617ce002d81d8800b6076a002d81dc800b60e4e002d83de800b610d2002d809f800b6014e002d81d5800b607b6002d8016802ae011200ab809a802ae07ae00ab81cb802ae03ca00ab84f2802ae02fa00ab838b802ae15ce00ab8147824f2014f0c370053c0b74014f00710053c0ed4014f03b90053c0b64014f02d10053c1c9c014f07bd0053c0014014f00010053c092c014f04390053c0afc014f03930053c0f14014f05290053c163c014f03630053c23a4014f05930053c04fc014f0c830053c0efc014f03030053c21a4014f05f10053c1074014f02370053c12bc014f02c30053c08fc014f03c10053c0f0c014f04bb0053c07f4014f04c30053c2034014f01f70053c218c014f094f0053c0b5c014f08070053c1f94014f04270053c1afc014f06c30053c21f4014f00290053c0b94014f0afd0053c0274014f00a50053c2d84014f06790053c0224014f08e50053c03c4082100a58403802960fca00a581778029607be06a4804ec2cc4013b0abb004ec0b3c013b02a3004ec0f8c072d008181778020607d207788038c000400e303930038c30dc00e302dd0038c001400e3024b0038c109c00e302c50038c0b6400e30be30038c0b7c00e302e10038c2fa400e3067f0038c1a8c00e30c0b0038c22dc00e30b510038c30a400e3094b0038c1aa400e3020b0038c0dbc00e3020d0038c10ac00e308190038c107400e305f10038c2f9400e3029f0038c257c00e304250038c0a8400e309010038c222c00e305a90038c0ebc00e3021d0038c219c00e303d30038c0ef400e303ab0038c0fe400e300710040c300c010309950040c0274010306bf0040c28cc01030a6f0040c0d6c010308e10040c2234010306c30040c0b5c010300a30040c1614010309bb0040c2fac0103073b0040c2b3c010308eb0040c0bbc010303050040c05cc010300810052c13a4014b04eb0052c0a94014b02c90052c208c014b02d50052c0e5c014b02b30052c30e4014b08430052c0a3c014b01f903ed4028e016200a3806d8028e0f5607a8804ec0004013b0be3004ec1a8c013b0071004ec300c013b0995004ec19fc013b05f1004ec1074013b02df004ec0b84013b020d004ec082c013b088b004ec2fa4013b0005004ec0b14013b094b004ec30dc013b02dd004ec10ac013b05a9004ec0ef4013b03f9004ec2f94013b03af004ec0eac013b06a9004ec0a84013b02d9004ec30a4013b0b51004ec302c013b0393004ec092c013b0427004ec0c24013b001d004ec0274014705850051c26ec01470beb0051c1cec01470acf0051c019c014700930051c27f4014706750051c2f7c014702cd025e4027617c6009d84808027610ce009d8445802760162009d806d802760b72009d80518299a00e300010038c2f8c00e3067f0038c17c400e3041d0038c0b7c00e302e10038c083400e3020b0038c222c00e30be90038c001400e302c50038c252c00e30c370038c0b7400e3042b0038c16a400e303bd0038c0fe400e306a30038c2f9400e303af0038c0eac00e304250038c087c00e309010038c1aa400e302a10038c0b6400e30c290038c257c00e308190038c2d4400e308b70038c302c00e303930038c092c00e304270038c255400e30a1f0038c072c00e306c30038c2fac00e306bf0038c0c2400e3003f0038c161400e304210038c078400e307f90038c114400e303870038c1a7c00e3047b0038c0c7c00e303290038c10a40b2d003f85f2800fe075e003f81d5800fe0d7e003f85f1800fe18660c2c8002c0004000b03930002c0b64000b02bb0002c30dc000b02dd0002c0b44000b0be30002c0ecc000b0005001fc00fc00e303bf0038c0f1400e308450038c216400e307e30038c0d7400e303b90038c009400e303b50038c0f3c00e30be50038c300c00e303af0038c041400e303ab0038c310400e30071004ec0a84013b009d0052c1b0c014b04a30052c12a4014b03010052c0cd4014b02550052c06e4014b0a830052c109c014b04b50052c0b34014b058d0052c0a3c014b00a50053c0ab4014f07e90053c2abc014f073b055b40296075e00a582c680296020a00a581e1802960b0a00a5862d802960e8600a584f180296006e00a5856a81e6a013b0071004ec0a84013b0c37004ec00fc013b0859004ec2114013b0001004ec0aec013b02d9004ec0b44013b07e3004ec0ee4013b03b5004ec2f94013b03af004ec0eac013b0c41004ec2f8c013b03b3004ec0b74013b03c5004ec0d74013b0025004ec0f3c013b0005004ec300c013b0105004ec1f94013b042d004ec0f04013b0393004ec0a64013b0353004ec1004013b02a3004ec0274014b01c30052c0954014b0a790052c2a0c014b07c50052c109c014b00350052c0b34014b058d0052c293c014b0aaf0052c278c1571) (ReplayFast.packedGroup 3 0x5980148016615fa0059804e801660b1600598177801660252005981f78139a005b00050016c08dc005b00010016c092c005b0c370016c0b74005b04af0016c0b0c005b04390016c08fc005b02bf0016c01c4005b03c10016c0f0c005b03c50016c0e4c005b04bb0016c07f4005b04c30016c2034005b01f70016c218c005b094f0016c0b5c005b05290016c2164005b08450016c0efc005b04270016c0aec005b002d002cc2d9400b3058d002cc2f0c00b30bbf002cc2ea400b30b6f002cc2ee400b30743002cc0ebc00b30135002cc04fc00b302e5002cc2f9400b30397002cc0ed400b30177002cc05d400b303b9002cc1bb400b3063f002cc01640b4d002d8002800b6046e002d8000800b60496))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59800280166078a00598294801660b1e005981b18016605ba0059812580166087200598474801660b260059811b80166095e0059816180166047e0059815f801660782005981e1801660976005980fe801660986005984068016603ee0059843180166129e0059816b80166100e005983f280166084e005985f38016607b6005985b1801661812) (ReplayFast.packedGroup 1 0x59803880166077e0059816c8016605a2005981da801660772005983938016606060059861b801660f7a0059809f8016610d2005982f880166083a00598000801660726))))
def a17 : List (Nat × Nat) := [(2,0x1fa0f1072038018004f), (22,0x7e83c41c80c0050024409e020), (31,0x65e2aa07141c20c004e02440fe06e02f00f005e029010007c032004), (44,0xcbe0fd07883901800a0048813c05c02d), (56,0x38a0fd078839018004f), (64,0x1d00d804d01e00e006403001680a403a014), (78,0x3f41e20ea072038416e0ac05482440fe07a03b01d00bc03e01e00e0064014), (81,0x155010807f03701780a004f02280bc05a02000f8064022004), (82,0x38807402c012407002d0148080032014)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab81ed802ae16c600ab85fe802ae181200ab85af802ae004200ab8082802ae075600ab8064802ae15fa00ab8157802ae0e7600ab8022802ae11a600ab807d802ae054600ab82e1802ae0f0a00ab8310802ae01c606e68053c0e4c014f03c50053c14a4014f035d0053c2164014f03c10053c092c014f03630053c0d84014f084f0053c0cc4014f023f0053c0d4c014f04750053c12e4014f06590053c08cc18450059801680166186e0059816e801660002005981c98016600e2005981e28016609860059840680166058e005980028016604960059825e80166059a0059825d8016605ae005982948016610b2005981e1801660576005985f1801660766005981db8016600ae0059804e8016600b200a783a18029e011200a780378029e17ca00a786028029e180600a781d78029e13c600a7800e8029e155600a7801b8029e153200a785a982eb200df07430037c0f1400df03c30037c0b6400df02dd0037c0b4400df03b50037c164c00df03b90037c163c00df041d0037c17c400df06af0037c1c9c00df07bd0037c222400df013f0037c04d400df03970037c280400df0afb0037c1bac00df06e70037c0bdc00df00df02a140166186e0059816e801660002005981c980166000a005981258016600e20059842c8016600b2006f802b801be005a006f80378029e17ca00a786018029e0b0a00a785578029e15560b0a8037c30dc00df02dd0037c000400df00050037c092c00df009d0037c0e4c00df00710037c216400df00590037c015c00df002d0037c0f1400df04bd0037c0b3400df03c30037c12ec00df01fd0037c07dc00df02d70037c130c00df080d0037c14a400df05110037c1f9400df03c10037c109c00df02d90037c0aec00df03630037c0d8400df02d10037c2f9c00df03b10037c0eb400df03b50037c164c00df03b90037c163c00df041d0037c17c400df07270037c1ef400df08690037c222400df013f0037c01bc014f08270053c1fa4014f01d10053c11e4014f074b0053c0abc014f02790053c11bc014f04af0053c0da4014f036b0053c11d4014f01a10053c1c6c014f01a70053c111c014f04550053c126c014f02a30053c202c014f017d0053c0e5c014f01310053c0fe4014f0afb0053c1bac014f00df02a6401be186e006f8168801be00e2006f816c801be076a006f81dc801be0f7a006f8393801be027e006f82f8801be0bda006f820e801be0002006f81c9801be000a006f81e2801be0a52006f82c7801be05ba006f8125801be013a006f82c9801be0206006f842c801be00b2006f802b801be005a006f85f3801be16fa006f81ed801be16c6006f85fe801be16be006f8010801be0756006f80378029e001600a7808a8029e15fa00a7807d8029e190605c2804ec08f4013b0233023740166109e0059819880166047e005983b6812e2005b00710016c0f0c005b03c50016c0004005b03930016c30dc005b02dd0016c0014005b024b0016c12ec005b01fd0016c07dc005b04c30016c2034005b05110016c2164005b042d0016c0f04005b03bf0016c109c005b02d90016c0d8c005b03610016c0b44005b0be70016c0ec4005b02370016c253c005b08630016c00b400b302a1002cc071c00b301cd002cc1f1400b30475002cc12b400b302bf002cc23a400b3004b002cc024400b30be5002cc0ed400b303b9002cc1c9c00b307bd002cc0c0c00b30c7f002cc0eac00b303d9002cc016407b5009181d78024612b2009181d58024600d20902802cc0f0c00b303bf002cc0b6400b303b5002cc164c00b303b9002cc1c9c00b307bd002cc0c0c00b30c53002cc0f5c18fd004b84068012e1662004b81a88012e1036004b800d8012e0712004b8364807d2005b00710016c0f04005b03c30016c0f14005b00010016c0e4c005b0c370016c0b74005b00050016c092c005b04bb0016c07f4005b04c30016c2034005b01f70016c218c005b094f0016c08dc005b04bd0016c0b34005b02d70016c14a4005b08590016c2114005b08070016c1f94005b03bf0016c109c005b03630016c2f9c005b03b10016c10e4005b04af0016c0afc005b023f0016c23a4005b02c30016c00b40097004b002cc2d9400b30927002cc2ef400b30bc3002cc2efc00b30ba9002cc2dbc00b30bb9002cc2edc00b30743002cc0ed400b30817002cc04d400b3013f002cc0c0c00b302e5002cc0ee400b30397002cc107400b3017b002cc061400b3000f002cc160400b3009d002cc2bec00b300ef002cc02440a89000f81818003e00e6000f8007801660252005982798016605fa04e68025c0014009702370025c00040097024b0025c30dc009702dd0025c12bc009702c30025c0d8c009704390025c23a40097023f0025c0afc009700710025c0f04009703c30025c0f14009703930025c12ec009701fd0025c130c0097080d0025c07dc009708630025c253c009702d70025c12f4009705290025c10b4009703bf0025c109c009702d90025c0aec00970be30025c0ecc009700590025c2f9400970c050025c0ebc009705db0025c0eac009706c30025c0b94009703010025c012c014f03b90053c0f3c014f03cb0053c313c014f0c5b0053c00a4014f02730053c0e24014f038b0053c0d44014f001b0053c2b9c014f01f50053c0a2c014f00950053c0a5c09fd004b81df8012e0602004b81728012e0b0a004b83a18012e0782004b81688012e0e4e004b83de8012e027e004b86338012e026a004b800d8012e072e004b805d8012e0516004b80ba8012e0b4e004b8025813fa00b30005002cc08dc00b30001002cc092c00b30c37002cc0b7400b304af002cc0b0c00b30363002cc10e400b308e9002cc0afc00b30393002cc01c400b303c5002cc12ec00b302d7002cc14a400b303c3002cc0efc00b302d9002cc0b4400b303b5002cc164c00b303b9002cc163c00b3041d002cc17c400b30727002cc1ef400b30869002cc04fc00b30303002cc0164014f01350053c0e5c014f01850053c2804014f0afb0053c1bac09cd) (ReplayFast.packedGroup 3 0x7e90056c0744015b01b50056c11e4015b031b0056c0c74015b03370056c0abc015b02790056c111c015b04ad0056c1094015b08e90056c164c015b04550056c126c015b02a30056c202c015b017d0056c0e5c015b01310056c0fe4015b0afb0056c1bac015b00df02a6402ae000a00ab802c802ae005a00ab861b802ae05ba00ab8000802ae00e200ab8288802ae014e00ab822c802ae038200ab81df802ae05b200ab8168802ae076a00ab81dc802ae0e4e00ab8181802ae0f7a00ab8357802ae0be200ab82f6802ae083a00ab81c9802ae078a00ab8294802ae0b1e00ab8150802ae098600ab8406802ae058e00ab8403802ae0fca00ab81e1802ae078200ab8125802ae084e00ab85f3802ae16fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41d0055c0e4c015700050055c0f14015705290055c163c015700590055c0b74015705110055c029c0157002d0055c092c015704bd0055c0b34015703c30055c12ec015701fd0055c07dc015702d70055c130c0157080d0055c1f94015703c10055c109c015703630055c2f9c015703b10055c0eb4015704590055c0704015700ab0056c209c015b) (ReplayFast.packedGroup 1 0x1570c370055c0b44015700710055c0b64015703b50055c0ee4015707bd0055c1c9c0157013f0055c0004015702bb0055c2224015708690055c17c40157))))
def a18 : List (Nat × Nat) := [(7,0x2f012803c81d80b004901b80bc052019), (22,0x1fa0f1072030012204f), (37,0x1fa0f107503901c20d605f02dc1640ac0548278130091), (44,0x3f41e20e4060028009e02d), (55,0x197c3880fd07883901980c804081e80d806602a013c05e02d), (72,0x18d015c09e04e02600b004f01f00ec06e020), (78,0x4001e20e106e03541920a0), (83,0xe204001fa0f1070835419c099), (85,0x65f07e83c41c80c004e013c05c02d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318001800c6066a0031812a800c6150600318446800c600ae00318543800c6151200318166800c603fe00318150800c6094600318151800c60b9a0031825a800c60e2a00318049800c608920031802c800c6134a00318195800c607960031813c800c615de02248001c2f94000703af0001c27140007058b0001c0084000707430001c1f9400070c050001c2aac00070adf0001c2b74000708970001c0b94000705b70001c00c4000700970001c1324000700030038c156c00e300f5055a400de000a003785f0800de07820037816c800de05a20037861b800de0fc6003781dc800de076a003785f2800de075e0037800c800de10b200378422800de00020037815d800de075600378620800de006a00378601800de138a003782c5800de06a20037816e800de0726003781e2800de098600378406800de04c20037844c800de004a003785f1800de0766003781e7800de0042003784f1800de078600378044800de07aa003783f2800de085a00378200800de054600378276800de01260037801b801c60542007184ce801c600b2007181e5801c604520996802cc042c0b81003781e0800de00ae00378560800de0da2084c801ac0014006b0be1001ac0f0c006b0019001ac0224006b02ad001ac0b64006b02d1001ac30dc006b07e3001ac0ee4006b03b5001ac2f94006b03af001ac2f8c006b03b3001ac0f54006b0819001ac0b74006b0001001ac2264006b0025001ac0f3c006b02ab001ac0e4c006b03c5001ac130c006b080d001ac1f94006b03bf001ac0174006b022d001ac258c006b0c05001ac313c006b058b001ac1784006b0029001ac0f2c006b02ff001ac02bc006b0aa1001ac097c006b0a37001ac0a2c132d0019816c8006605a20019861b80066000a001985f0800660fc6001981dc80066076a001985f28006617c6001981d98006607aa0019844c8006600020019816e80066168a001982c280066155e0019860180066003200358016800d6111a0035802b800d6151e04a28016c2aac16150019861b8006605ba0019800080066000a0019844c80066004a001985f18006607660019816c8006605a2001985f0800660fc6001981e7800660772001981da80066168a00198601800660042001985f280066155e0019805a800660b0a001983f48006610b200198422800660576001981d7800660756001986208006607aa00198155800660726001981e28006609860019840680066085a001981e1800660782001981df8006606c6001981988006606a6001981a780066137a0019828b80066145600198191800660032002d8150800b6134e002d81e5800b60452002d83eb800b604be046c800cc001400330be1000cc1b7400330be3000cc0ecc003302d9000cc0b4400330c37000cc1f8c003303d5000cc216400330845000cc0f0400330001000cc0b7400330057000cc2134003307c50548400160002000581c98001605760005861b8001605ba000585f380016076200058002800660496001982138006600e2001981df800660786001981e280066108a0019842c800660a2200198261800660a520019825d80066101a0019816b8006603ee001980fe80066005a0019805380066006a001981ec8006616e2001982c6800661786001985df8006616d2001985ec8006616de001985dc8006611e6001981d78006601ae0019809f800660d7a001980828006617ca001981d480066076a00198387800660772001984448006600320037801b80166026a005981cb8016602f2005980b98016603060059860e801660d42005984408016600060c1e800cc1634003303af000cc2f94003303b5000cc0ee400330bd9000cc2f9c003303b1000cc0f6400330b69000cc1af4003303a9000cc1c3c00330105000cc0f0c003303c1000cc0efc00330001000cc0aec00330c37000cc25ec00330b65000cc209c003301d1000cc105400330479000cc0a44003302af000cc173c00330019002cc019c00b30c1d0440400d6186e0035816e800d6000200358002800d600e200358288800d6014e00358016800d6072600358125800d6078a0035825e800d6059a003581e1800d60976003580ff800d606ba0035842c800d6108a003581df800d60576003585f1800d60766003581db800d600b200358150800d601560035801a802ce17ca00b38601802ce075e00b381d5802ce0d8600b38037802ce011200b384f1802ce006e00b38059802e6053a00b9819a802e6096a00b98440802e6051e00b98451802e60dbe00b9804c811c2016702ad0059c2f94016703af0059c0eac016706c30059c301401670a8b01fb401be17ca006f81d7801be0756006f8601801be17c6006f81d9801be076e006f82c2801be155e006f805a801be1616006f8589801be028606c0801ac30dc006b02dd001ac0004006b0005001ac092c006b0071001ac2164006b0511001ac0164006b00ab001ac02b4006b0393001ac0f14006b04c3001ac2034006b02c7001ac12f4006b02cd001ac12ec006b02d7001ac14a4006b02bb001ac01bc006900ad811e802b6046604ac8055c0d8c015703610055c070408e900358016800d600e2003581e1800d6078a00358000800d607260035861b800d605ba00358002800d604960035825d800d603fa003580fb800d603fe00358261800d6101a00358294800d606ba00358288800d6078200358213800d601560035841a800d6066a0035825a800d6006a00ad8413802b603a200ad820a802b6114200ad819381122006b0005001ac01c4006b00ab001ac20d4006b0c37001ac0b44006b02d9001ac0ed4006b03b9001ac1ef4006b0727001ac04fc006b0001001ac0aec006b0889001ac21a4006b0059001ac0a84006b02dd001ac1444006b00a7001ac00b4006b0859001ac2114006b03c3001ac0efc006b0be7001ac2df4006b03db001ac2ff4006b0b5f001ac2d9c006b03ab001ac011c006b0739001ac00d4015b0c1d0056c32e4015b05930056c01a4015b00670056c0404015b01790056c2754197d) (ReplayFast.packedGroup 3 0x7270018c30dc006302dd0018c0004006308990018c00940063058f0018c0f0c006303c50018c0e4c0063024b0018c1224006301fd0018c07dc0063094f0018c0e8c00630b470018c2cbc00630b630018c2d7c0063006d0018c00a403d90019815580066186e0019816e80066000200198002800661132001980128006617c20019842c80066108a001983f280066085a001981e2800660786001981e08006607260019816c800660576001981688006617c6001981d9800660fc6001981dc8006607aa001981e780066076a0019840c8006617ca001981d78006607560019862080066003200318156800c6006a00318601800c613c600318010800c6138a003182c5800c606a20031801b800c60d86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35861b800d605ba003581c9800d6000a003585f0800d6078a00358261800d6101a0035844c800d6004a00358216800d6078200358198800d6047e003581a9800d608020035825c800d6137a0035832c800d60fd200358130800d615de08dc8018c0064006300050018c16440063022b0018c0b4400630be10018c0b64006303b90018c1ef40063) (ReplayFast.packedGroup 0 0xd6003200358115800d6000200358125800d60556))))
def a19 : List (Nat × Nat) := [(1,0x1978aa81c4060027009a03001780b4032011), (2,0xfd078839018004f), (12,0x1fa0f1072038018002d), (22,0xcbc1c4078830015e09c04c0240052011), (24,0x34483f41e20e4060024405c02d), (26,0x7e83c41c80cf060026412002d), (44,0x5540880134092030017808002200c), (55,0x32f07101fc0f8078838418009804800b805a020), (86,0x4001e20e106f03701aa0c9)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa181e18028617c600a1860280286158200a1800e80286151600a1812b80286115600a182c580286095a00a1804b80286012a00a1815f80286130e00a1843e80e3201370005004dc2f84013703c3004dc00c401370089004dc226401370c37004dc0b7401370001004dc0e4c01370019004dc092c013704a5004dc0b34013703c5004dc1224013701ff004dc0b5c013702ab004dc130c0137080d004dc0b1c01370025004dc216401370845004dc1f940137042d004dc0f04013703bf004dc0b64013702bb004dc0b4401370be7004dc0ec4013703ad004dc0ed4013703b9004dc163c01370591004dc17b4013705ef004dc1c9c013707bd004dc20640137013f004dc01c40137009b0050c00d4014300ab0050c20d4014303350050c015c0143056d0050c02cc014302a10050c0a3c014305930050c0284018700b10061c2bc40187010b0061c024c018704d30061c16d4131d00a1820e802860b5200a183a180286077e00a185bd8028616ea00a1858c802860bee00a1802380286013200a180be80286018600a1826f80286072e00a1805082492015700050055c0ed4015705910055c026c015700350055c00640157022b0055c206401570c370055c0b74015700010055c2264015700250055c163c015703b90055c2f84015703c30055c00c4015700890055c0e4c0157024b0055c1294015702cd0055c0f14015704890055c07fc015704c30055c2034015708590055c1f940157042d0055c0f04015703bf0055c2f9c015703b10055c0eb4015700ab0063c0a84018f04590063c095c018f08ef0063c2244018f00ad0063c12b4018f06d70063c0e14018f05930063c0afc018f02970063c079c018f045d0063c1ad4018f02af0063c0a8c018f04f10063c0254018f00930063c0314018f00210063c042c018f00590063c131c018f000b04c04031617ce00c581d880316075a00c5831a803160ae60b748055c0014015703b50055c16440157009b0055c00d401570be10055c226401570c370055c0b74015700010055c0e4c015700190055c092c015704a50055c0b34015700310055c0ee4015700250055c163c015702d90055c0b44015707270055c1ef4015700710055c0efc015703030055c04fc0157022b0055c0f0c015700890055c1d0c015704890055c0b5c015707e50055c10b4015703c10055c02740157046f0055c12bc015705930055c0afc015702c30055c095c0157006d0055c2b94015703510055c0abc015709750055c0a8c015704f10055c05f40157014f0055c0e5c015706850055c0c4c0157012502734026e000a009b85f08026e1132009b861b8026e05ba009b80008026e0726009b800c8026e0496009b82528026e059a009b80188026e0772009b80128026e0b1e009b816c8026e05a2009b83938026e0f7a009b80388026e0b22009b81158026e1032009b81558026e129e009b84ad8026e12c6009b8597801b200e303c30038c0efc00e308730038c01cc00e300af0038c183c00e3009b0038c18ec0d09006d85c2801b6179a006d85e2801b60052006d84fb807b2006300050018c2f84006303c30018c0f1400630c370018c0b74006308990018c0004006303930018c00640063024b0018c1224006301fd0018c07dc006304c30018c2034006308590018c2114006303c10018c00c400db0be50036c0ebc00db05850036c0eac00db08630036c23cc00db006f0036c00d4014d00318002800c611320031861b800c605ba00318000800c607260031800c800c6049600318252800c6059a003185f0800c60786003181e2800c60912003180fe800c603ee003180ff800c6055600318261800c6101a00318163800c6004a00318216800c60782003181df800c605b20031815d800c605a2003181da800c60772003182c7800c60b2200318393800c60f7a00318434800c6103200318018801b6006a006d8036801c6054200718038802ae106a00ab819a802ae0ada00ab8147802ae016600ab82c9802ae015600c583f48031603a200c5821f80316082a00c5842180316055e00c5814880316098a00c5825c80316057e00c5805c8031615e200c580498158201730be7005cc0ec4017306c5005cc2dec01730b75005cc2ddc017306fd0041402ae16fa00ab85fe802ae16be00ab85b3802ae0bee00aa8059c08ac0167023d0059c097c0167092b0059c265c016704b90059c11740167034f0059c074c137900ab8023802ae022a00ab8005802ae0dde00ab8330802ae087a00ab817a802ae05ce00ab8070814e200e3006d0038c0a8400e300050038c0ed400e305910038c00c400e300350038c006400e3022b0038c206400e30be10038c0b6400e302d10038c0ee400e307270038c30dc00e302dd0038c000400e308990038c009400e3058f0038c0f0c00e303c50038c0e4c00e3024b0038c122400e301f70038c0aac00e304c30038c203400e308590038c1f9400e30be70038c116400e302570038c23bc00e30a8f0038c224400e300ad0038c2df400e303db0038c2d7c00e30b630038c0e1400e305930038c008400e3010b0038c002c00e30c2b0038c117400e302af045d401b6000a006d81da801b60b22006d8018801b6006a006d85f0801b6077e006d816c801b605a2006d81dc801b60e4e006d8181801b60032006d8115801b61032006d861b801b605ba006d8000801b61132006d8012801b60b1e006d81c9801b60496006d8252801b6059a006d81e1801b6078a006d8244801b603fa006d80fb801b60556006d8261801b6101a006d83f2801b60782006d85f3801b60762006d81d6801b600ae006d804e801b608de006d8257801b60b26006d815f801b606d2006d81b5801b604ae006d801b801b60fd2006d80e8801b6087e006d820a801b61086006d8157801b6034a006d80d4801b6088e006d822a801b60936006d8151801b61016006d804a801b60136006d8481801b607ae006d8094801b6001a04ea801bc2f9c006f0b7d001bc0f6c006f0bfd001bc2d8c006f0b67001bc0eac1409) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3816c8000e05a2000385f18000e0766000386018000e13c6000384798000e0156000385618000e173e000382bf8000e138a000380018030e106a0aec8055c0064015700050055c2f840157009b0055c2f94015703af0055c0eac015708f30055c00c4015709e30055c300c015703bf0055c1b0c015703010055c0f0c015700890055c1d0c015708990055c30dc015702dd0055c0004015703930055c092c015704a50055c0b34015703c50055c1224015701ff0055c1f94015708190055c08ac015700a10055c0a74015708350055c0cd40157056d0055c2204015707cb0055c0a3c015709fb0055c00cc015706910055c162c01570aeb055140286077e00a181808028617ca00a181d7802860756) (ReplayFast.packedGroup 2 0xab0237002ac0eac00ab03c3002ac022400ab0743002ac0aac00ab0819002ac256c00ab0963002ac1b0400ab058b002ac0154015702ef0055c02bc07f90003804d8000e17ca000381d78000e0756000383618000e0062000381568000e00320003861b8000e05ba000380008000e000a0003844c8000e004a000385f08000e108a))))
def a20 : List (Nat × Nat) := [(1,0x3f41e20e4060026012002d), (24,0x1fa0f1072030005c02d), (27,0xe2030015c09e04e026012002e), (42,0xbf01c408003f41e20e4070833c12207a03600bc05a01d), (54,0x35887101800a804f027013007f03c813405a028), (56,0x6b10e201fc0f206c02680bc05a029), (77,0xcbe0fd078839018002d), (80,0x65e0e204001c20dc06a834019e0c004e01b006002f0168080032011), (89,0x8003d01e20ee07383841b80d506783241780b705902b0128037), (92,0xc005602a013c09804801e40b004901b80c0040010), (98,0x2300c004e026012005801b808002c010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3181d8800c6075a0031831a800c616ea0031838182dea003f03c3000fc0f04003f03bf000fc0d8c003f02dd000fc1d14003f03bd000fc0304003f08f3000fc2044003f0391000fc2724003f0355000fc0f5c003f0b1d000fc0b240f2900198001800660002001981b080066186e001981158006613560019800c8007e003e0031841a800c610760031800e800c60b520031820e800c60772003181da800c61806003183e1800c610a2006e800fc26ac003f022b000fc000c003f0001000fc0d8c003f0c37000fc2f9c003f03b1000fc0eb4003f0005000fc16a4003f041d000fc0ee4003f03b5000fc2f94003f0c03000fc1614003f002d0557400661356001981158006610320019815580066077e00198001800660002001981b080066186e0019816e8006617c6001981d980066076e001981fd800660b9200198156800660e860019846f80066059a0019800c8007e106a001f841d8007e003a001f82d48007e0f66001f860c8007e182e001f820e8007e0772001f81da8007e17ca001f86018007e0f86001f81d78007e147e001f81d58007e06060afe800ec0b74003b0745000ec0304003b02a104194006607860019804480066055a001981df8006606c60019816e8006617c6001981d980066076e001981fd800660b92001985f3800660762001981d680066000a001982d480066182e0019820e800660772001981da8006617ca0019860180066180a001981d78006615560019851f8006615820019800e800660756001981818006604ae00198238800660d860019804b80066012a09868002c0b74000b07450002c0304000b02a10002c1bcc000b08110002c095c08c5000380008000e05760003861b8000e05ba000381688000e17c6000381d98000e05b2000381c98000e000a000385f08000e1132000381df8000e0782000381e28000e085a000383f28000e108a0003842c8000e004a00038001800660032001f83f18007e0772001f81ea8007e079e001f81da8007e17ca001f81d78007e11fe001f81d58007e0b1a001f84bc8007e1882001f83998007e04e2001f82138007e00e6001f817f8007e1506001f81608007e180a001f80188007e1806001f84f18007e0052001f85558007e003e003581a9800d608020035804f800d6054600358568800d60dea0035830f800d6010a003582db800d605d204c88018c08b418a1002985f2800a6075e002981d5800a60d8600298602800a6077e00298039800a60e86002981e1800a61806002984f1800a611d600298555800a6003e002984ff800a6146200298549800a6010a08a4800cc000c00330c37000cc0b7400330001000cc0e4c00330005000cc2f84003303c5000cc130c0033080d000cc226400330025000cc10b4003303c1000cc0efc0033024b000cc109c00330bbb000cc2064003300190014c0cc40053023f0014c0d4c005300b30014c19640971001980028006617c200198422800660006001980008006607260019861b8006605ba0019812580066084e001985df8006610b2001985e18006617ce001981d88006607b2001985dd80066078a00198361800660032002984a7800a616920029859b800a612b6002985d4800a611f20b6c800cc000c00330be7000cc0ec400330001000cc0e4c00330c37000cc0b740033024b000cc109c003303d9000cc1b0c0033058d000cc0ebc00330be5000cc0ed4003303b9000cc001400330be1000cc0f0c003303bf000cc216400330bc3000cc035c00330bbb000cc2064003303c5000cc226400330489000cc07f4003301f7000cc211400330bbf000cc130c0033080d000cc10b4003303c1000cc0aec003306c5000cc00640053097b0014c2d94005301d10014c105400530a8f0014c210c005302910014c2db4005303370014c17dc005300b30014c19a40053011505db400660006001985f3800660762001980008006607260019861b8006605ba0019812580066084e001981ec800660d8a001980028006617c200198479800660d86001982c680066075e001985f280066076a001981dc8006617b2001985b4800660d7a001981d4800660e1e0019842280066177e0019842c8006617860019809f800660786001981df8006601ae001985dd800661032001981e2800661132001982448006603fe001980128006617720019826180066101a001982168006607820019815d8006600320029835f800a611020029819a800a60ada00298023800a60eca00298019800a60bee00298059800a6051e00298574800a609be002985db800a6055e0029803380162003302ad000cc000c00330be7000cc0ec400330001000cc0e4c00330c37000cc0b740033024b000cc109c003303d9000cc1b1400330005000cc2f84003308f3000cc1b0c0033058d000cc0ebc00330be5000cc0ed4003303b9000cc107400330bd9000cc2da4003306bd000cc0ea40033070f000cc2ef400330817000cc226400330025000cc2ee400330845000cc2efc00330859000cc2f0c00330bbb000cc0f040033001f000cc2814003302e5000cc0bc4003306c1000cc2ba400330adb000cc0abc00330bb7000cc286c00330053002c4000e186e0003816e8000e0002000380028000e1132000380128000e17c2000381e08000e07260003800c8000e049600038001800a606620029811f800a606a600298053800a6006a002984ef800a60cb204b88001c026c00070be50001c0ebc000700050001c2f84000703c30001c00c4000700890001c1d0c000708990001c30dc000702dd0001c0004000703930001c00640007024b0001c1294000702cd0001c0f14000704890001c07dc000702d70001c0aac000704c30001c0094000708590001c21140007042d0001c0f04000703610001c2f8c000703b30001c000c0053094f0014c3014005300550014c0f5400530ba30014c2e7c0053057f0014c04fc005300710014c00a40097058b0025c079400970b310025c27940097004b0055c2b9c015702cf0055c323c0157017d0055c0b0c072d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc370018c0b7400630be70018c0ec4006303ad0018c0ed4006303b90018c16440063041d0018c17bc006305a90018c0eec0063001f0018c0b6c006309f30018c2874006308090018c1bcc00630bf10018c1164006302c30018c0c0c006303110018c00c4006b0593001ac08f4006b009d001ac216c006b02c1001ac163c006b00350025c02c4009706a70025c2bdc17a1003585f3800d60762003581d6800d60c6a003585ba800d60f220b7a8018c2fc400630be70018c0ec4006303ad0018c1bcc006303c30018c0224006302ad0018c1f9400630031001ac02c4006b0107001ac2bdc006b05b5001ac2f44006b06b9001ac1bec006b0bf5001ac18c4006b03a90532400c60786003181df800c617ce) (ReplayFast.packedGroup 2 0x318156800c6003200318001800c60062003585f2800d6180600358602800d6075e003584f1800d6155600358560800d60756003584f9800d60d86003583a2800d61516003582d4800d6083a0ae08018c1d0c006302ad0018c0064006303c50018c0f0c006303c10018c0efc006300030018c00040063))))
def a21 : List (Nat × Nat) := [(1,0x7e83c41c80c0), (2,0x76b2e907101fc0fc07083681a00cf04e0260120081), (12,0x1c407883901c20cf060026012002d), (14,0x76b0e203f81f80e106e034019e081), (15,0x76b2fd07101fc0fc07883841aa090040813c05e02d), (20,0x65e2aa07101e20c0054027013009002e013405e029), (24,0x3880f1072038418009c04c024005e02d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b81e2800ee06b6003b81e1800ee0782003b816e800ee0e8a003b84da800ee0076003d853b800f600d2003d8043800f60132003d801e8016e055e005b83f38016e03b2005b80fe8016e101a005b813f825aa007b07e5001ec0f0c007b03bf001ec1f4c007b0a59001ec22b4007b008b001ec10d409e1003b81df800ee0076003d801e8016e10ce005b82068016e0eee005b80348330a00630b750018c045401710009800f800260012003185f2800c61806003182c2800c6005a0aae8004c007c001300190004c0aac001303c50004c0f04001303bf0004c000c001300010004c30dc001302dd0004c2f9c001303b10004c0eb4001303b50004c0ee4001305910004c1074001305a90004c0eec001300310004c1bcc001300370004c1164001307450004c26d4001307e90004c2874001303030004c0c44001302c30004c00cc001300210004c0f5c001300b50004c002400b70bcf002dc2fcc19890021835f800860d820021843e82812001303bf0004c0ed4001303b90004c1074001305a90004c26d4001303030004c17c4001302ab0004c0f0c001303ad0004c0f5c001306fd0004c0024004300550010c164c0043023d0010c216c0043058f0010c008400b70c7302d240156077e0055818180156022a0055805280156010606fa8019c2f9c006703b10019c0eb4006706f30019c201c006707e50019c0f0c006703bf0019c1b14006706350019c2dd4006707bb0019c2dec006706fd0019c1b94006700470019c0f840b4100318001800c6076a003181dc800c6083a003182d4800c6077600318357800c60be20031800c800c60b220031800f800c6055600318403800c6078a003181e0800c6077e00318000800c606c60031861b800c605ba003185f3800c60762003181d6800c60da2003184f9800c60e8a003181de800c618f600318060800c611e6003180ad800c60c6a003185be800c616ea00318408800c60722003184e4800c606aa00318413800c60602003181eb800c60dfa0031858e800c60b8a00318131800c6105e003180f8800c60b2600318165800c603b2003182fd800c60dce0031823c800c6086a0031818b800c6055e074c800fc0064003f07e5000fc0f14003f03c3000fc0f04003f03bf000fc000c003f0c37000fc0b74003f02ad000fc1d0c003f0089000fc00c4003f029d000fc20d4003f001f0019c2f9400670c030019c1f0c006703af0019c278c006703ab0019c1b0c006708810019c1f2c006703010019c00cc00ab0691002ac00d400ab0055002dc016c00cf0a1d0033c0b0c00cf04df0033c2be400cf00690033c021c00cf058b0033c17840f41005b814e8016e1102005b85f18016e0766005b81db8016e0e8a005b860c8016a00ab03c3002ac022400ab0743002ac107400ab05f1002ac21f400ab05a9002ac2bcc00ab0b09002ac0eec00ab063d0531400d6053a003581d5800d6110200358019800d6077e00358180800d60e86003581e1800d61586003584e2800d61612003585c3800d615d60680800fc0004003f0031000fc0cd4003f0361000fc20ec003f03c5000fc0d6c003f0835000fc0f0c003f0089000fc1d0c003f0019000fc0f04003f03bf000fc000c003f0c37000fc0b74003f0be7000fc0ec4003f03b5000fc0ee4003f0591000fc1074003f05f1000fc2fc4003f05a9000fc0eec003f001f001ac0b6c006b06cf001ac2874006b0809001ac0c0c006b0311001ac00d400ab00b1002ac015400cf02a10033c12dc00cf08370033c027400cf01ff0033c0a3c00cf05930033c25ac00cf01070033c1e7400cf02d50033c09fc00cf04350033c19c400cf04710033c1c0400cf02f70033c049400cf014f0033c139c00cf00eb02a640156006a0055805880156186e0055816e801560782005581e28015617ce005581d880156000200558001801560032005581da801560b22005581dc80156083a005582d480156003e0055850e8015605860055816d8015610120055840a8015607760055801880156106a005585f8801560be20055819a8015606c20055841d8015606b6005581e180156011200558156801560556005583f280156077e00558025801560b1e005584478015600a6005582c980156020e00558005801560b6a005585e78015617e6005584cf8015600ce06548029c000400a703350029c0d8400a7083b0029c30dc00a702dd0029c08f400a702330029c237c00a7026b0029c082400a709370029c203400a704b90029c067400a7025f0029c24b400a7021103854012e135e004b804981f62001700b10005c0efc001703030005c0f0c001700890005c1d0c001707e50005c041c001701150005c16c40017000b0025c1e74009707070025c024c009704350025c0bec0dc100358001800d6076a003581dc800d6083a003582d4800d607760035861b800d617ce003581d8800d600020035800c800d60b220035800f800d605b600358404800d60622003581df800d606060035816e800d60782003581e2800d6143a00358161800d60d9e00358018800d6106a003585f8800d6066a003581b0800d61076003581ad800d6078600358044800d60e86003583f2800d616ea003585bd800d6008e0035801a8012e0542004b825b8012e013a004b814d8012e03fe004b82c98012e09c2004b84b58012e022a004b80678012e0296004b816a8012e073e004b82738012e02aa06ea801ac0efc006b0b7b001ac011c006b0003001ac1074006b05a9001ac0eec006b0c37001ac2f9c006b03b1001ac0004006b001f001ac0b6c006b0809001ac0c44006b0303001ac0b74006b03c1001ac0f14006b0a1d001ac0b0c006b0bf1001ac17c4006b03c3001ac0224006b0743001ac1f94006b02bb001ac2c9c006b0069001ac0264006b00a9001ac02fc006b00cf001ac052c006b0c61001ac281c006b0b77001ac1a54006b05a7001ac133c006b0661001ac1dec006b0139001ac2c94006b02fb001ac0a2c006b0435001ac139c006b02a5001ac13c4006b02c9001ac0abc0f71) (ReplayFast.packedGroup 1 0x1ec0b5409cd003b82c8800ee0772003b833e800ee077e003b8023800ee0dca003b836e800ee104e003b820e800ee0b52003b81dd800ee0be2))
def a22 : List (Nat × Nat) := [(4,0x1c407883901c20c004e026012002d), (5,0x75638187100fa079027812405e02d010006402200e), (15,0x1c407883901c20c004c024005e02d), (16,0x1ac4ba01c404f0270130011), (24,0x6002b015009e04c02400f204901b80c0040010), (25,0xe203001580a804f027013009003a0178070010), (26,0xbf01c4070833818009d02700c005e02d0100064022004), (29,0x1a24aa81c407e03c41c80ce057827813a090040815005a029012008003e019), (30,0x5e01ee07903a01a00b0038), (37,0x7d027813406002d015008002200e), (41,0xf107703901c20ce06683241800ae056027412008a), (42,0xba41c404f027013007903a012406002d0148090040019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1636 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1636 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1636 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1636 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1636 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1636 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1636 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1636 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1636 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1636 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1636 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1636 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1636 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1636 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1636 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1636 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1636 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1636 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1636 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1636 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1636 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1636 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1636 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1636 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1636 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1636 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1636 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1636 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1636 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1636 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1636 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1636 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1636 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1636 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1636 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1636 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1636 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1636 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1636 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1636 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1636 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1636 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1636 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1636 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1636 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1636 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1636 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1636 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1636 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1636 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1636 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1636 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1636 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1636 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1636 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1636 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1636 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1636 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1636 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1636 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1636 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1636 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1636 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1636 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1636 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1636 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1636 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1636 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1636 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1636 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1636 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1636 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1636 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1636 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1636 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1636 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1636 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1636 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1636 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1636 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1636 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1636 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1636 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1636 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1636 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1636 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1636 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1636 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1636 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1636 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1636 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1636 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1636 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1636 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1636 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1636 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1636 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1636 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1636 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1636 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1636 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1636 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1636 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1636 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1636 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1636 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1636 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1636 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1636 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1636 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1636 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1636 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1636 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1636 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1636 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1636 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1636 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1636 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1636 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1636 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1636 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1636 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1636 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1636 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1636 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1636 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1636 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1636 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1636 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1636 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1636 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1636 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1636 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1636 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1636 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1636 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1636 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1636 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1636 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1636 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1636 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1636 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1636 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1636 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1636 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1636 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1636 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1636 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1636 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1636 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1636 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1636 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1636 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1636 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1636 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 22, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1636 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9942) : outRef i%2≠0 → outRef i/2<1636 ∧ newAt (outRef i/2)=i := by
  by_cases he0_78 : i<4992
  · by_cases he0_39 : i<2496
    · by_cases he0_19 : i<1216
      · by_cases he0_9 : i<576
        · by_cases he0_4 : i<256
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
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
          · by_cases he4_6 : i<384
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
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
        · by_cases he9_14 : i<896
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · by_cases he12_13 : i<832
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · by_cases he17_18 : i<1152
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
      · by_cases he19_29 : i<1856
        · by_cases he19_24 : i<1536
          · by_cases he19_21 : i<1344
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
          · by_cases he24_26 : i<1664
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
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
        · by_cases he29_34 : i<2176
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · by_cases he32_33 : i<2112
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
          · by_cases he34_36 : i<2304
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
    · by_cases he39_58 : i<3712
      · by_cases he39_48 : i<3072
        · by_cases he39_43 : i<2752
          · by_cases he39_41 : i<2624
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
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
        · by_cases he48_53 : i<3392
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
      · by_cases he58_68 : i<4352
        · by_cases he58_63 : i<4032
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
        · by_cases he68_73 : i<4672
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · by_cases he76_77 : i<4928
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
  · by_cases he78_117 : i<7488
    · by_cases he78_97 : i<6208
      · by_cases he78_87 : i<5568
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases he82_84 : i<5376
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
      · by_cases he97_107 : i<6848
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
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
        · by_cases he107_112 : i<7168
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
    · by_cases he117_136 : i<8704
      · by_cases he117_126 : i<8064
        · by_cases he117_121 : i<7744
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
        · by_cases he126_131 : i<8384
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
      · by_cases he136_146 : i<9344
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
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
        · by_cases he146_151 : i<9664
          · by_cases he146_148 : i<9472
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9942 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9942 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9942 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9942 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9942 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9942 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9942 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9942 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9942 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9942 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9942 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9942 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9942 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9942 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9942 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9942 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9942 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9942 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9942 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9942 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9942 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9942 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9942 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9942 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9942 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 36, newAt (1600+i.val)<9942 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1636) : newAt i<9942 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_19 : i<1216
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
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
