import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6aa47641e70c791e65acd6b11ab96aa1a986b0dab86a9da9735c42ba0ae0d6c6addab06a99a96068019e31b458621e454c15885af2179aa56a5443d2569aa46a5095b0aa49576a4c797064078b0cc432a10f817610e443510d017509f83350ce43330cbc32e03f427109342470910243 else (if page < 2 then 0x6bcdada6b49ac96afdab56ab1a9f46991a74694e883a58e8a3a5ce953814e07382ce12451127e354510a352525e49d1ad96b45ac86af9ab46aada9e4688b522cfcb5029ad1e5247c91824691d344046c21ac46b043fc6b41acd1381ad86b5454dabd10c9ac66aedab32580d762579aba else 0x112034167719e26791980662998d6511948638d8b961ed7b85e09a295e29a275f7971e5a40faf642986c58e98ab58fd84d590d85b62955c557195386015823524575e5b1d7505cb972f5cb167c589d4e048e123a49052b96be5af66ba1ae26b75ad46b31ac26ab92044a4d0353ea0fac)) else (if page < 4 then 0x133c4ce13344c713084c012f44bb12e84b912d84b2128049f1278498122448712184851210482120047c11ec47511bc46d11b0469119845f11644544c4930b4c052ea4b4d2cf4afd2944a3d2884a052794999248481d1f947a4f093a64e1835f0d533200bd92d58a6f25a09231d206c6 else (if page < 5 then 0x20b082a20a0827204080e2028809202080520087ff1ff87f91fd87f41fcc7f21fc47ef1fb07ea1f747d91f487cb1eec7b91edc7b31ec07af1eb86f41bc46eb1b8c6e21b706db1450512144450d14205061414503140450013fc4fe13ec4fa13e44f813d84f513804de13744da135c4d4 else 0x2a34a852a00a7f29f89e427889e1277c9dd27709d727549d4274c9cf27389cd27289c927209c627149c426cc9b126c09ae26b49a626909a2268099b266499726589952650993264098e262898925e897525d097325c896c25ac845211084120f483c20e883820dc83620d083220b882d))) else (if page < 9 then (if page < 7 then 0x43a4e593934e4a3920e4038f8e3938dcdb736d0db236bcdad36acda936a0da73694da4367cd8c3628d863370cd93354cd33344cce3330ccb3324cc83318cc53310cc33300cbe32f0ca63290ca13244c8f3230c862facadc2b5cad52b44acd2b28ac92b18ac52b10ac02afcabe2adca91 else (if page < 8 then 0x3334ede2ebcccf2ea8bac447cee232fda4569d9a8d6255a8469f180d69d1a7d69d5a525a9da4365ad9235a1d680545d50e518540a49852c2445d25d44511d54708f6d2408d341d1cc431d04c3c04b012b30e8bee2fa473e045c0011b6826f6ccdb2c487d21c48592144525129446d11a else 0x493db2733a09ee2140018554d2db66ece934480ec84940d551dd51733a60dc66c95a4c1b4000b00246d71cdc7353978dbd338123746d114d27b484f47b11c044c92b7052d0f94b9d2e865a900f6484f6b4c25b236c89b216c7db1e6c75b1c6c6db1a6c65b16355c93e1d447501d70acf)) else (if page < 10 then 0x5e8fcc65f14c165ed9741e999d553d94fb53d48533f28fbe1c6199807c822e3f20bad2edcbab309830e08643133f0cfc43f3508b4234eef3b90ee610401cc0b3c2e41c7c2eb06f995555195d052e595d66e59a25acc2214775746572189e6765a6601d9b2d3e9cf9d3a4807b6458400 else (if page < 11 then 0x46e525708c56f51bfc35c15fc6e03015b2b18a407746ad66704147006cb91ad49251b046e83db5ffc75d24747560f056d708a856822951b14830dbe3384e5f43e914e44cd134338914f48d8e601f04c960a84afe5dc453146bcf9f6000e41103c08330712080800906045410b0b34268 else 0x12304a811c87e21f8c83b260c7c32a1c6fc337d6525c2977d5e0d9cf301d0480e707601dac42808b0d1f07346210a502043e1c8b20f38dc52e0872a30b8faa33b8e8f457c20a596108630643e21db493734411fa0ac92b34938b4d1da82356ca0ba631ec2301464d8f48d423217e8b4c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x21451ae212d22a2b989ef2f98be729c8a716608ee00e20ba250a525165cc2fd24792cd041c0cf22804142d38b4a4958572046c8ad0e74a0b35601d5342470f084034e0744c2b370862506b0d171b442022150196176c58a19f088b3e805371c347175088b4b335cb4822c58764aa8510 else (if page < 14 then 0x2b609e04864a86487440e3a08146348152c5bfd29c00dcdbb26847c5261082b2af07f73938db164d14d21b613674c5c1c922dcc4e311520b5230e0c19cc3070c155cf1d5d9de4ad5a512eb99d25f35a704928b3719603ad0e816780978ba91d609e92a5512a14687a92b88ad23348982 else 0x5b2cc9c26352a30f5d5eb5e11770660ce6d315818a65dc1de1e79768241cfa54ad12b21d352a24b75b260178449106839e17f45ff1a1c62e31681d93550088055cd1a22e092508182a20d7c2f924899ad0904686159811a0a2c91c219548d0a286693474dcd16c121a4b999d74a7d2a0)) else (if page < 16 then 0x2ee12ac3638c3e06087c600556ce0114d4b2d552ad4ae8cf53f016515aa925867356403274f6c6911a8f6a319ab6a2c4774891a6f58258e560917314b052c068cda3f69c4bbe0458112042417b5c858803c7db31261d62a22a4b2730046144b907162ba42650d7506e489c476326d787 else (if page < 17 then 0x65c52f421349eb2d6cd454b205221bc92975d90c1e4a5911d3f2d22866cd2b663c04551e68fbf3f1c43825a4b4f28941ab07cd2f34bc88f9308ccac1620c513e78c02180051822ed2f831c52f548ad77665bc6443e28b4925d864b6794c8e49ec47a61544c548bd9d032acc932290980 else 0x578d9d462a123e5d5048b5b9193e165567634840912ee9b156c5d2b12b943fc11c419828589420c94323108413f09682c43eac949373ce61038029c1da4c9a62f41d32f309cc20c4ee52621222080447d34dc7e6017c1252c84b034b547bf3e8418762fc3456504add212450934e0c06))) else (if page < 21 then (if page < 19 then 0xd3ca1200b441b2358df11a482da28008f00064357185c8a6155c3e32824cf022d46ae0a3d7aa30618de19c052514b0660238c87f16f453e16dd1fe075d74a62c0b2f0214b2e0b6089708f8b511d8cb25522810a0a555cb12ccc871b10cf75aa577f5df88813e588f619a96205929a6e else (if page < 20 then 0x186010f147060c3a4414f05784aa1634e9017a862a48351e40c0cd321264b5e2db448e0abc5a728205a600f05a837c086d1cf11bc170cee9050818505348fd1534b0163358c53bb05740de514a18c03593040af127689ec17c868d5db032c5ce458c3754257281056a15bc02c0440dca else 0x2398de437d8df533e46893730dd3224472417c053409841e03455997066489216949fb17ac4120ffc38349186075eb07aa5f1c4e15f10b542c997c25ead7c6184c3bc04988f22bf43ae0b6460e17c410e17f82565d3c8a32380e6b15dc55b15785762bf061618882f42c005f6095461d)) else (if page < 23 then (if page < 22 then 0xbe876c17202c62918cfa16f85ec225489438248e422ac9f5249093a514c85923a076224995be15ac53035385f416888bc0df060118185b62bec8ac345061b4c403e51a888a727e4a111d68dc129311e13154aea23188ae2320944219cb162c74b1b290c61a1828b192c70ece2c38b1a else 0x139020315cc5440c808bf10ac4741324462117846048b847911745e927d859e16745a4167c53c193055d2ba055c189c5580c705590a80a072c44938028864d12dcd4616b453a157c56414ec0871eb48992268496168c67b66f9727148d8e460685960d305f5147853515ec3821d492be) else (if page < 24 then 0x4c20491294d29e29457b612f04900bb8a522910db85aad11c4880adf62e84f734704a4125c866224c7c71f30b12132846a33585d92b391a4123c5150c8410d0b8049a315c4572c344732c08cf620f86c301740f75bdc7cd346121b5bd84c32010b1049dcd1b6a409e5200084213555a6 else 0x6cd050412484a7131050e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x581999c66715ff667199c07748961f34429667199c1fc56075d584f366715bd1f7199c667199c10c599c22a09232484584667199c22bd99c66707cc66708f556eca1f582599c16155e3667199c5738583248843d3f704c91df87a42ef841922f085d1de90ce000041a1148d5129304eb else (if page < 2 then 0x667199c667199c667199c667199c667199c667199c667199c667199c129599c667199c66706f4667199c6670e73667199c667199c667199c667199c667199c6671041667199c66706f2667199c667199c667199c667199c6670b74667155c66706fe23d199c667199c667199c667199c else 0x667199c667199c667199c667199c66708aa667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c223599c667199c667199c667199c667199c667199c667199c667199c22ec520667199c667199c667199c667199c667199c)) else (if page < 4 then 0x667043239d199c667199c667199c667199c667199c667199c667199c667199c66704cd667199c667199c667199c667199c667199c667199c667199c667199c667199c1c2999c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else (if page < 5 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c))) else (if page < 9 then (if page < 7 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else (if page < 8 then 0x667199c667199c667199c667199c667199c667199c465599c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667117d265199c667199c667199c667199c667199c66709e3667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c)) else (if page < 10 then 0x667199c667199c667199c667199c667199c667199c667199c54c199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else (if page < 11 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else (if page < 14 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c)) else (if page < 16 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else (if page < 17 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c))) else (if page < 21 then (if page < 19 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else (if page < 20 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c)) else (if page < 23 then (if page < 22 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c) else (if page < 24 then 0x667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c667199c else 0x667199c667199c667199c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x26e1199b01d807c03801b80c804c016b703b80dc02f6e07701b809edc06e02700bcbc25b2f094cbc23f2f08ccbc2232d094cb423f2d08ccb4223ac07602f015f602f015802fb01680ac017d80bc05a02b94847e5211d94846652111dc05e027003ee029013801f701780a404f84042019008e10108074033080740320118403e019008c201f00e8046100f80740331f08cc7c2237c03e01b007df010807c0371d08cc742236c07601f00df601f00d802fb00f807403719088d701b807c02fb807c02e007dc03e01900bd1010804401b0804401e00d9e02f00f803ef00f803c00f3c05e011007cf00f804401f7807c02200fbc02200f003de011007802e8813402200d9a02d00e8036680b402200d9a01d0088036d00e804401b6804401a005b402200d005c9014806401324052011004c900c804401348064022009,0x9da09c409600931090208d308bd08a70891087b0865084f08390823080d07df07b2078507580742072c0716070006d306a60679064b061d05f005c3059605690553053d050f04e104cb04b50487045a042d041703e903bc038f03610334030602d902ab027d0250022301f601c8019a016c013e011100e400b70089005b002d0000) else (if page < 2 then (0x1710b0dc425f71096dc42537108fdc423b7108cdc4223020710348146040e206d028f103681a40a3bc0ce04f017ff03781ac05fc40de04f017ff03881bc05fc40de06b017ed032813405bc40da04d016f1036819405bc40da06b016f103681ac09b0207903881a7c81c40d2029f20710348127881a40ca029f20710348197c81c40d2067b084bec212db084a6c211fb08476c2119b08447081740b2051fe06102f807f0817c09e01fc205f02b807f081740b601d8103c81840b3e40c205900cf902c8154033e40b205700cf903081640af840b2057024f10308144023c40a2049008e10288124023c40c2051024f10288134023840a204d008f1030814409bc40a204f008e1028813c023c40c2051027d3c23f4e06701b80bc050027812801d3b094cec23f3b08edd81ec07601bbb03d80ec0577603b015806e6e11f,0x9dd09c709b1099b0985096f09590943092d08fe08cf08a108730845081707e907bb078d075f0731070306d506a60678064a061c05ee05c005aa0594057e05680552053c052604f804ca049c046e0440041103e303b503870359032b02fd02cf02a102730245021701e901bb018d015f014900e500cf00b900a30074004500160000) else (0x47803e3401b0107e83841830107e83e41830107f83f4183fa0fb06d82eff41f60eb05dff83f41f60bbff07b835c16ffe0f707382dffc1de0cf057fe83b419a0adf90748324153fe0df067827ff41ba0cd04efe83841ba0cdfd06e836c13bfa0dd06d8336020c10588287e817c0bc05d82c815409af605f02e016e0b2053025bdc16e0a701bc041e20c1058f883041620a9c105882a4123e20c105882b7041620ad048e082c415a0a9c105882bc123820b105782a7041620af056d882bc14e08fb105782ac11f760af055822fa41620a9052f482c41520a7b7054829c10fc20c105082770414209d04ce0828413e09ddd0508274137b60bb04e826eec13e09d04dec8284132095c10588284123920a904c8226040f2071030c081fc0e20618103f81e40c30207f03c81c6fe171bf8586fe13bbf84defe12fbf84b6fe129bf847efe1198103f81bc0bf0207f03d81bfd81ac0b603bf207703380dff81e40ee037,0xafb0ae60ad10aa10a710a410a1209e309b409850956092708f808c9089a086b083c080d07de07ae0758070206d306a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd01ae01980182016c01560140012a011400fe00e800b9008a005c002e0000))) else (if page < 4 then (0x7002b012006001600433815809002700b0021980ac0480130058010ae056024005c02c0087f02a012007e0140043e015009003c00a0021c00a80480180050010ce054024009c0280086602a012004c01400432015009002400a00215c0a804800b8050010ac054024005802800870027812006000f00433013c09002600780219009e048012003c010ac04f024005801e0087f027012007e00e0043e013809003c0070021380900398070021e009c04801c0038010e004e02400c001c00864027012004800e0042b813809001700700215809c04800b0038010a804e024005001c0084f027012001e00e0043f813009003f0060021f009804801e00300109804801cc030010e004c02400c001800864026012004800c0042a013009001400600213c09804800780300109c04c0240038018008404103fe07ffd03efc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee8177640b362031af017d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665402b22011,0xc0f0bc60b7d0b340aeb0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606ed06b10668061f05d6058d054404fb04b20469042003e4039b0352030902c002770261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 5 then (0xe006602600c004c00c7f032013007e0240063c01900980380120031c00c804c0180090018fe05702600fc02e00c7c02b813007801700638015c09803000b80319c0ae04c013805c018cc057026009802e00c7f02b013007e0160063e015809803c00b0031e00ac04c01c0058018e005602600c002c00c5702b013002e0160063f815009803f00a0031f00a804c01e0050018f005402600e002800c7002a013006001400633815009802700a0031900a804c0120050018ae054026005c02800c5602a013002c0140063f813c09803f0078031f009e04c01e003c018c804f026009001e00c54027813002800f0063f813809803f0070031f009c04c01e0038018f004e02600e001c00c64027013004800e0062b813809801700700315809c04c00b0038018a804e026005001c00c7802b00e002c009fc02a00f0028009fc02780f001e009d6027005801c009d4027005001c009d60260058018009ce0260038018009ff03e012007e03c0043f812007e0398043e01200780398043f81e009003f01c0021fc0e004801f80c0010f807002400f00600087002400e60600087803801200700300043f819c09003f0138021f00ce04801e009c010f006702400e004e0087003381200600270043e019809003c0130021e00cc04801c0098010e006602400c004c0087f032012007e0240043e019009003c0120021900900398120021fc0ae04801f805c010f805702400f002e0085702400e602e0087002b812006001700432015c09002400b8021fc0ac04801f8058010,0x11a4115b111210c9108010370fee0fa50f5c0f130eca0e810e380def0da60d5d0d140ccb0c820c390bf00ba70b5e0b150acc0a830a3a09f109a8095f091608cd0884083b07ff07c30787074b070f06d30697064e061205d6058d054404fb04bf0476042d03e4039b0352030902c00277022e01e501a90160011700db009200490000) else (0x1c00ac04f018005801efe05402780fc02800f7002a013c060014007b3015009e02600a003d900a804f012005001efe07c02700fc07800e7f02700fc07300e7c02700f007300e7f03c013807e0380073e01e009c03c01c0039e009c03981c0039fc0e004e01f80c001cf807002700f006000e7002700e606000e7803801380700300073e019c09c03c0138039e00ce04e01c009c01ce006702700c004e00e7c03301380780260073c019809c0380130039c00cc04e018009801cfe06402700fc04800e78032013807002400738019009c0300120039fc0ae04e01f805c01cf805702700f002e00e5702700e602e00e7002b813806001700733815c09c02700b8039fc0ac04e01f805801cf805602700f002c00e7802b013807001600738015809c03000b00395c0ac04e00b805801cfe05402700fc02800e7c02a01380780140073c015009c03800a0039c00a804e018005001cce054027009c02800e6402a01380480140072b815009c01700a0039580a804e00b005001cac04e00b004601ca804e00a004601cfe04f02700fc01e00e78027813807000f00738013c09c03000780399809e04e013003c01cc804f027009001e00e56027813802c00f0072a013c09c0140078039fc09803f01cc031f009803c01cc031fc0f004c01f80e0018f807802600f007000c7802600e607000c7f038013007e0300063e01c009803c0180031c00980398180031e00e004c01c00c0018f806702600f004e00c7003381300600270063e019809803c0130031e00cc04c01c0098018,0x11b11168111f10d6108d10440ffb0fbf0f830f3a0ef10eb50e6c0e230de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3f09f609ad0964091b08d20889084007f707ae0765071c06d3068a064105f805bc0580053704ee04a5045c041303ca03810345030902c00277023b01f201a9016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x7803801900700300123f81f00ae03f01e005dfc0e005701f80c002ef807002b80f00600177002b80e60600177c033815c07802700bb8019c0ae030013805df00cc05701e009802ee006602b80c004c0177f03e015807e03c00b3f81e00ac03f01c0059f00f005601e00e002cfe07002b00fc0600167c038015807803000b3c01c00ac0380180059f00ce05601e009c02cf006702b00e004e01670033815806002700b3e01980ac03c0130059e00cc05601c009802ce006402b00c00480167f02b815807e01700b3e015c0ac03c00b8059c00ae056018005c02cfe07c02a00fc0780147c02a00f00730147f03c015007e03800a3e01e00a803c01c0051fc0e005401f80c0028f807002a00f00600147002a00e606001478038015007003000a3e019c0a803c0138051c00ce054018009c028f806602a00f004c01478033015007002600a3801980a80300130051fc0c805401f8090028f006402a00e004801470032015006002400a3301900a80260120051fc0ae05401f805c028f805702a00f002e0147002b815006001700a3f81580a803f00b0051f00ac05401e0058028e005602a00c002c0145702b015002e01600a3e0150078014008ff81f009e03f01e003dfc0f004f01f80e001ef807802780f007000f7f038013c07e030007be01c009e03c018003dc009e039818003de00e004f01c00c001ef806702780f004e00f78033813c070027007b8019c09e030013803df00cc04f01e009801ef006602780e004c00f70033013c060026007b8019009e030012003df00ac04f01e005801e,0x11ff11b6116d112410db109f1056100d0fc40f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aaf0a660a1d09d4098b094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476043a03f103a8035f031602cd0291024801ff01b6016d012400db009200490000) else (if page < 8 then (0x80830415007c03c01800517003c81c40dc06803081400616004001840bc05c0280082020c105401f80f80600145800c205e02e01600a0020b001e40e206102f01600a0020f807803a81900c005d02d0132e008003881b00d00500185a00e00690330190090028fd07a8357f41ea0e5fd07c83d7bc1d60abef07683afdc1d20e7ed0728297b41d20e5eb073f58397dc1be0d7d906b825f6c1ab820bd05de082e416fea095a504acd823c1175608d045c7822410f16085f2075032f7039ef035812f38196e816c0976c0af5c0abe4072037e406e019e406e029ea015ea0259402b9405a025b404a005a404a005b4052025ac0473808ea806402b900a8017a01900adc027e00d005f6a3abf16381ff03e01c007e03c0183e01c00780398183f81e00e003f01c00c1f00f007001e00e0060f807003380f00600277f03c019807e0380133e019c0cc03c0138099e00ce06601c009c04c,0xaa00a4909e5098e093708e0087c081a07c3076c074a0728070606e406c206a0067e065c06470632061005ee05d905b705950580056b05490527050504f004cf04bb049a048604650451043d041c03fc03dc03c803b403a10380036003400320030d02fa02d902ba029b0289026b0253023b01f201b6016d012400db009200490000) else (0x1d00dda06a0330193811ac65c06e01f00dc06002f01500a6d30270039698130018aa800a0030013701780a004e8268119dac2020c103e01e3880c105ff5638181c40de064017f003300d406603201800997004001c40dc06802680c3ab1c0c0d40660324b00e206501e00c005a02a9b01bc0ce03e01c00dc064016eac70303881bc0c804feac71707281c40de02f9601c40ca03b01780b7761abff81f00f7073035b901a80cc06402d01580a80220097203501980c8022009002800c004e405a02b015004401200500180096903901680ac0540094bc0e803c01c00c80480148c81d007803801900900298d8bf20ae0175fa2e882b00597e8ba20a801470237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c70236c83680b5b60d5e0d402a6b03438330099d58e820f00385540450218014006d1065d0640123b483f81f007e03c76b07c01e3880bae200eb880b6e200dbb583f80fdac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff7105b81e40e8071037016007c03701800bc0553a03d00f807803b015006a3c04f01f008003e01a00b58410007903b016004001900b4780bc05b01f00ec04001f00b40418209e03f01f00c001e,0xe810e420e2a0dc60da10d7c0d4a0d010cc20c9f0c530bfd0ba60b670b100aac0a600a1409ca09b2097609070898082907df0788073106ff06cd069b0669061d05eb05b905870555052304f104bf0480044e040f03ea03d403be03a80392036d0355033d0325030d02f502dd02c502ad0295027d026501cd0176011f00bb00570000))) else (if page < 10 then (0x8c016003e019008801ef008003c81cc0d00388003f41f40f906682ef9c1920b705482901110007f83f41e80cd05dff83f41dc0de06082ef0414206000f0070031fa0f90740360183be09e04e026c115d40ae05602ac115b409e04e026c1151e02f00f806e02000f80680337804001e40ec07103280e2f008003c81d80ba05501c4600c205701b80800320148003f41e80f106e03341791802c00e003201600a00229006802c01400920440045e010007903b01d00b0038b002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104b00d803c01800b40540249600f006002d01500900192803400e006002901200225806c01e00c005a0240065e00f207603a01a00b0038bc02000f207403401600717804001e40ec07403400e2fc08003f81d80dc05e01f5f810007f03d01b80bc03eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e88014006002000880380111002800c004001100700323803c01000740340140064700b803c01000740340148e017007802000e80500191002800c00400110060022000f907b03d01920b8dc05e02741340940467802c415c0ac0540243a01700a905302901110007c83d81e80d805c4001fe0fa07b03b817d0007e83e81e80ec05e7003641ac0d406402625006801800a404c008bc02000f20760340163801ba0da06a0330139c00a104f0270130090f007683a81c80cc0567e83e81f20dc060c001fa0fa0760372aa007c02200f002740381de010007903a01c40ce037bc02000f2071033816006fd00dda071037819005f55005e01f0078013880b39700f806e03001780a805200e,0x1370132612dc1292124911ff11b6116d113110f510b9107d10190fc20f6b0f140ebd0e660e0f0db80d610d0a0cb30c5c0c050bae0b570b000aa90a5209fb09a4094d08f6089f084807f1079a074306ec0695063e05f405ab0562051904cf0485043b03f203a8035e031502cc02830247020a01cb01b3015c010500b9007a00640000) else (if page < 11 then (0x3811abc0fe06102f8153ab1c0c0fe0710378192aa006402200a004f102000f906482a413355002755022005002680c0040019008803aaa044009e04d01800800320118c016007002000c804fa01bb4047cf8ddb55022005002680bc052020008d54017804401e004d5e0e003001680ac054cd05d828013e09d04a4400a0030010004401c005e046af009f6a381f6a03901a80cc06402d01580a9da8d5e07203501980c9ac40b405602a6b103f81840be0548f01840b603e01d808003e00eff07e83541820bb05b82923c06102d80f807602000f805b811abc0f205a02c80663c05e01f00ec04001f00e805a3c07f03080f804001f00d003b88100060827413328038819407003001480238811e02d80bc03e019008f1023c07f02d808003e019dd805a02b0153a003800d40660320182e982b005974c150028bf60ae01765f064012344833809da2419804cd5c0cc0265f805400a357033809db6c1c0060c680ae01757f04e0260038018ba20ac05400b0051c401800bc05202000f8064017c40bf047810007f02b808003f0007e83d01b60bb04ec600b002900f806402c011e046af02d01580a97803c81d80e807102c00df880d906a8304149ac019c0ae02700ba5c07f03580f806002f015003aaa047807c03700f80680320110024a00e206701b80c0052024f807001e00d406603201823005801b808003e0190045e00fe079038812406e0199600f006002d015004400b1c01e008003a01a008801620049018008002200e00647c09402a00d003801800b,0x119a114e110210c3107910610fee0f880f3e0f190f010e9b0e5c0e100dc70d700d4b0d330ccd0c810c4f0c100bac0b560af20aa60a4209de09a1094a08f3089c086a081e07f907d407af078a07650740071b06f606d106ac06870648060905a5054104f704a00461040a03cd038e032a02b70260020a01b3015c010500ae00570000) else (0x5d204e0240038010ba409e048007802174813009000c0042aa827813001e00c5d204f026003c018aaa0e004c018003174813c09c00f0072e9027013001c00c5a7054027805001eed406a03301900275541fc0a803f00a3880ff07e8304123c407e8384182099e204001c20c104ec001fa0e50668277fc1fa0e5066830781808e000c105d8244077c403b00e006002f013008003e0160077603400f806e03201800a404c02400b79037019c07c03701900c005e02a00b4001fc0e206702f014007c030017803af012804001e40ec06801800a40117809402dc10007903280dc0600298801c40c2030010004401c008b002000fe06102c012403e0119700f8076030017809802200ba481a00b00300148080032008bf01fc0f2071037017807c037bf82000f207603080dc03e0198f017807c03b010007c03a00e8003c81c40dc06501d80bc05bfc0ec071030816009e03e0104700c205b01d808003a0149601c40d603b01800b40497804001fc0f207403400df701b007603701780b4053d001c007f03781900c002fd6206102f815009f18030815407002000c8023880f9048f0235787102fc08003f81b80bc05401f71010007f038819c05e02901271010007f037017806002f015007c01dc403f819c07003001780a802de80e206b01f00ec06002d012006ba01bb438808003f81c40c805e01680a7ab1c0c38817e04001fc0e206402f4b0076030016809003a00bd620f00386b103501980c9ac40fe05f02a007f8808003f81e80e206701f00a402d5500520190050027ab9ac6c008003881840b805b02780831b174415c0a801b809eaa009c01a00a004d7e04800431a030416202e0166b10700182aa00a402200a004d540880140092030016808003e011e046af03f817c0a801f,0x144f141013d113921353131412d512961257121811d9119a115d112010e310a6106a105210150f970f1b0e9f0e220db10d400cdc0c780c140bb00b4c0ae80a840a2109bf0968091108ba0865080c07cd0776075306d3066f05f1058d051e049e042b03d403af037d033e02cd028e0276021201c601870162012300fe00bf004c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xba009800c76a2d381680ac054aaa0fe04c01f80315541fc0e003f0182e8027803d74013801cba05a70115d22d4808ad4827804401eba45a704f008803dfe0fd07a03841b80bbb802000e206e032814006110030813406002d010004401d6004001840b80580278083341760a004f827410bcf80d40660327f83f41e80dc06082ee3805c010007403400cd6207902d0164033dac2000fa07602ec0f2075f007003001680a804001900b004400b55038811e01780ac04001f0024600f205501b808003e019e206502780f807602f016803b7601fc0be05400feec030817c0a801fed46af03f81c40de064e204d01e00b405202000c8047a01b00d006501e00e006402000c805800bc08d5e5540e2018406002f014807c033b80bc03e01800bc04c02000f805801dac4aa81c40bf81fc0c202d00f8076000fe071033817806e03001780aa800dc06002f00f806402801100455404001c40ca05001e00e005a029e046af08c01840b403700f8064029c40bc04601000790308080032008bc05801f00dc05201f00c804401d780b003e010007c03201600700238808003f81c40d602f01680938808003f81e80ce03001780b6aa04400a004f01680a4040011aa811802c00dc0400190050022ec0fe07903880ec06e02f014fc03c01d40c805a02b01500252f02c00c00520260100064011ac4388129030807c0340199400dc060029012006400f2c03600c005a02400e80465003701780b4052019008ca00e204901b80bc052011b002000c205502800740337804001fc0f207402c00de3c06102780f803e016008c600b0037010007c0320148c01600ae0370100064029e80bc05902a4132085d5e0e003f817c0a801fbf45a707802a00e0028e046af030817c0a801f8c01840aa03700f8067f41ca0cd06482a79f83f81e007e03874107802400e0010,0x151014eb14ac146d142e140913e413bf139a1368132912e01289122511ce11851153110a10c0108110280fad0f470ef00e8e0e4f0e100dc40d620cd90c590bdd0b6a0afa0a8b0a1809a5093408c5085607f2078e072806c2065f05fd0599054004e90492043b03e4038d033602df0288023101e8019c0150010400ba007e003f0000) else (if page < 14 then (0x15541e009e038007aaa83c013807000e55507803800e0060aaa0a804f00a003dabc1c00730304b80fe04f01f00c005e02a00771007e02fba002d0128048014006bc04a010007903380dc060029dc06682f014009f04e822ff41f60f906c82ec133ac438807c03c01c2bf00dc0320170050012aa83f815807e0165602700d406603200b00397401820a100e0062e8030414201e00e5550640260090018aaa0c804f012003d5541500980140062aa838015c06001755507002b00c002c8003fc1fa0f506782f816f920a90450226bf15540259e0af04782122810c08488014005e029010004401c008e204780c205b00f8066e208003c81d80d0030014809afd17441580a8012eaf07001a80cc0640306f02f814009f04d021fb51abc0e4071036819805b2c038813407802d0148046000c205802a814007802000e80323806102d80ec04001d0067101820ae05602a0140090e046af08f01840a803e01d807c03a016fd07c83d81d00c1e060f00387102000ff07e83781afac42c00f804001840bc05a0280083880fd07c83941aa0c1e203c41820a0d621c407f83f41c3c0c0e406a03301938803f00fcb00d803c01680a80480118f017806e02f010007c03200ed5e11e07003500a804f01f008003e0160077e83b41ca0bc05c02c812955022203e01e00dc05e02d01500440156004001840bc05502800823c06102f00f807601f00e805aaa83f813807e00e555056027805801eaaa0f006601c0099740120010ba40c10508078038018aaa0fe04f01f803d5541c009e030007aaa838015006001455504f027003c01c,0x1249120a11cb118c114d111b10b7109410480fe40f8e0f450f060eba0e7b0e250de60da70d680d290cea0cab0c6c0c150be60bc10b920b700b0c0ac20a5e0a1f09d3098a093108da086a081307bc073c070006db0691061e05d405a405650526050304ac044803bb036502e5028e022a01eb01ac016d014800fc00bd007e003f0000) else (0x1c407e83041780ad04e8266fc030416202c01470030416209c03000b005001cd621c407002040f8070d6211e02a013c076037010007c01dc404e8264123c408003fc1fa0fa077033413b0007f83f41cc0cd05d8276000ff07e83941b80bbe806ed0e204b80f2077037019006002fe204b80dc03001780b404d55025011801b80c005202000c805800ffe0fd07a03b01820bbc204f01f00dc06001f00c804401174013c09801b805f8810107e83341820ad04ede010007f03c815406e019d6217807c02000e8071035019006fda8dda0f003876a35783c00e10006102f01540a0038010006402dac438807e03e01c3b587101e207c03c76a3a09abeaa04780bc03b01b808003e00e0025a82aa8240024010eac70309701c40c803b01b80c005e00e8c82ec0dc03b01800bc04001f00b003aaa07102c205001800bc04001f008f1025c11e03b80c005e02000f8046aa047c0dc03e01e00bc05a02a008d5408802100a004901780b4040011e2047c10007f037017806002f01376038016807c03a01900b00440110007903881940a003c01800b405555038811e02d807c0320110025540e204b825002f014804400dc404001fc0e206b02f00bc053ac4aa81c40bf81fc0c201f00cf102e013405a0290100074035c408e81a00600290100064011c403700c005e02000f8064017a00c204901800a40320110077501800b405402000e80680197804001e40ec0740308066000ff07e83901a80cf05f5540e2047803e0190088026e007903881b00c2029008f100ec02f014807c032011c0052026010006402c005e2047803e019008802f5783800f205a02c80663805c01d807c03a019e203d81700a904f821e3803b00e806402200be205fc05e02d01480478812e03881ac05e029e204b80e206701780b78802f016807c03a011e820f007001c00c1cfc1fc0f803f01e3f41f20eb06e0306aa83e01e007803873f07c03c00f0070,0x15fd15a61567150414b81445141513b1135a13101290123911b91170110110c2106b10140fa10f6f0f3d0ecd0e8e0e4f0e2a0db70d780cf80c7a0c070b960b230ab00a3f09d1096108fb0895083107cb0769070506a1063f05dd0586052f04d6047f042803d4038a033e02f402aa0260021601cc0182013800f900ba007e003f0000))) else (if page < 16 then (0x6af0e203c018209f0380180041ac43880c105481c31b17441820b101700b31b17441820b105400b804b2803400dc060029008801ee807101fa0c10578070031da8aaa06a033019004400a0030013880fd06082bc13a099aa811e01f00ec04001f00b0044016004d5e0f803881a80d2066014f5638187102fc07f03881900c201fe826af0e2030415a070d621c404081e40e3c4096013405e02d014de010007903b01840aa038e203c4182091e204001c00c104f02701317e41fc0ae03881bc0c9c407f83f419e0cd060f101820ad048df80e20304058028f807002a00c003901bfe83e41da0dd06af101fe0fd07cf101fe0fd078ff83e81ec0e406a033c17dc407e83e41e374038801e00e00437687101fc0f903f01f00c1c407e83e41c3c404f8274123fe0ef07202bfa81c80b7054829f880ff06f83501700a604df5703976a3a081cbfc1be0d4067ed03581a9d40e607276b0e203f41f60f906c030404155025806c01d80c005a011002ca006e0300148098022005a003c018008003a01a00b804400bc403b00e004c02000f8068022007e203fc1d60bc057826be41d40e9054f10067da0e7f7403880cc0608078039c40608284123c403c81840aa02400f8066aa87101e00e005702000c003000ff101fe0fd060808e5c03e01800bc04601f008f6b0e203040fc0788003f81840ae05001b8080032014e202000fe05b015008003f740afc55408c027813009002c00dc01555022007102680c0040019008803b8803dd621c407c81f00c17481820a10480078038010bf45d106082c4058028e204001fe0fd07a03781a809d,0x126b120511c6117a112110ca10710ffe0fb40f340edb0e680e1c0ddd0d930d3c0d0c0cb50c690c1f0bef0bb00b670b2b0afb0acb0a750a450a0609ad097d094d091e08e2088b0873084e081f07fd07db0775070f06b8064905d8058e055f0549053104e504b5045e03eb03ae0357031802a8025101d1015e0148010900b000640000) else (if page < 17 then (0x10007f83901a80cf06082efb583d01b80c105d81f80f9da8d5e5d22aa8260031ac4ba455504e00735885f82e016007f03c01c0080028011407c0300148082f007903b01c40c2058014f5635781cf8802d009804757871010007f03200e006002f015004f81871018207803901c3f41e80e606683241760a904eca00f206701b80c0052024e821c403e01e00e4070ff067030413004e02675638185e01fe0f707202dc1000790388198071ac43880ff03e0182000ff07d03e01ce0de06b02fbb51cfc1e0070e203041617481820a10480070030010e205e025008003c81c4052017bc02000f206803081540717804001e40e605801c5540e204b825002f014804401f748afe0c1050808803c01ce046af070017c0a801fb001840bc058028013404001dba0555003c6006e02000f8064028008ed60f6077030417c0bb03f01f3b583d81bc0c105f02ec0fc07cbf01c40bc04a012008003c81c4052019e205e025008003c81c40b00290126340e2030405c0289400dc05e0290120064023c40bc04a010007903b01c4052026ed617808083040f206802c00deaa008f8812906081dc05e02000f8047b51554120010e205e023008003c818404a02000cf6b08083040fc07ce061c40bc02000f207203881a8052027ed61c4067833418207e03e74107f03800fc0608003f41f40d505e0276000ff07e83b81bc0be05deb10b003e010006102f0134040011d6217e0bc03f81e00e004001e40c803e01beb1030817c0a801fe2030414007000f0073880c105001c00c0020008f102f20c1bf45d10e203040f807801600a35881e40e206a034f1018209c04800b805001c0087101fa0c105682a6fc07101820280086b10e204041e00c10307101fe0fd06e033c1838d8ba21c406080b80517443880c104880b0051ac438811802a808003e019ba01c4060825003c01c,0x152d14d6147d143113f2133e12e712c21292121211c61163110c10c010770fdd0f9e0f3a0f080ee50e8c0e280dd10d870d210cc80c7c0c180bf30b9c0b360ad00a5009df09a0094908d80872085a07f607c4075307140694063b05fc05b2055b04e8045b041c03d2037b035802f202b3024f021201d30187013d00f100a5004c0000) else (0x2ec16e09d04c8247f41f20e706c0307880fd06082bc15bdac3880810388187880cc060827c13b55413809000e0043880c104f8266000ff07d03b81a80cf05bc700c204d00e8068023c407a03941780a904a6b10bc04a016e08003c81a806e030014d5408f0178076037010007c022004ed61c407081e0041cf8aabcf8b4fd04d5e0f003876a3579748aaa09e00f4b80e204f01f00c005e02600755504c02400300108f01fc0c203b01b807c03a007e046af0bc0470100079038819c0c203b01b808003b3a035816c07c03c01d80b4035da8d5e12c03901c40d406601e00c005a00c9601c40d603b01800b4019abc25c0f007001980c806001f00ec06002f0075d02aa8016aa047823803e01d80dc04001f00e8044015740aaa00bed617807f03e010007403400df8817009d02000e206b03400f806001ad6217809602000f207603881900b003b01c00dc06002dd6217809702dc10007903881840b405601f00ec07003701800bfab1c0caa812e037019007c03001780b403e004ec06002d012008003a019005f6b0e204d81fc0f801f009802d7e81e20c105880b0051c407f83f41c20addc06801f00c005e029013003801174013c0980308086aa833013804c00e5550660260098018b801e40e206e0360140061c406081c00c202100e74107c03800f0060e204a40aa0380120080032008bf41c4060827005801c0086b10bc02000f207103401840b4037014dd00e2030403c018aa811e03f8184076037010007c01c004ec06002d015008003e01d002df810007f03c81c40c2037017807f88061010807f9f84041fc0c103f01f00f174038809100e0063b585e01fc0f804001d00b0037e201d80b00380178080032014003c001fa0fa07a039815b400600290130080032015008803a000fd07c83601ae0b7ba45a707c02780f001eba457f07c02600f0018ba455507002400c0010bc02000fe07903280dc053da8dda023,0x15fe15c215861549150a14cd148e145e140713bd137312f3128012411229121111df1193112f10f0108c0fe50f810ef40e9d0e030dde0d510d2c0cc60c480b940ac60a2c09cb0965091908dc086d082e07ef07b00759070f06d0066c06130593055404d40473040203d20379033a02d40263021901aa0160011400c8007c00250000)))) else (if page < 21 then (if page < 19 then (0x3881a00a004f01b80a403e019008803b58955038807f03881900c205400f8076aa04a006e030014809002200a0026b109703c00c803b01b80c005e00ed6216004001fc0c20500268080033ac42e008003c81c40dc05001800b7a01bb4aa81c409704b005e02d008d5408801c40c2029010007c02200c8003c81840aa05001d808003e01dbc04a00f207103080c005202600cd7e0e2047804001f00c803800c004d005802800c005202000c804401d55022006102480c005a01f008f102f007f03c818404001f00cf1010007f030815c03a019008f02357871023c06102a007c01dc408e82000fe061015807c03bc40d603e01e00dc05e02d014f1010007f030815c0a001f00ce342aa07101e20c105880f8023b80a003e01780b4040011005c001fe0ee072035016e09f9401e40e203701780a4049fe0fd07203841a80c1057ca00e204901c00b40520118c00dc05201f00c805002355038817f00f80740280119601c409a03c0168090023c40b082000f205501000678807f030816c05401d00cdd02aa071013001f00e80463803c0168074034019008c700b804d01d807c03a011e061c408f81fc0f207102f46006e01f00c8050022008e203f41820ad050027c13bc407e83e41ee0c105e02b6fc07f03d01e40c203700fd540e2007c03a0190088012fc07f03c81b80c203700fee02f014807c0320110067100fe05b015008003e019aa81c400f8074032011004f1022208003f81840b601fe201fc0e2067014809002dc407002000e2060017807f3c1920b7057826410f1801b807c032011002cb007602d0148044017c407e830413a0990485fa0e203040580280086360e2030405c02c01470033819807102880478806e03400bc05a029e2038014209e04e0263880fd07c83dc18209de203f41f20e806082763806102680b403a019bc01fc0f206102a80de5007102480b4052019aa81c401780b4052011c105f02ec1520a0048c001820be05e02e0123c407f83f41ca0e1,0x16a6162a15aa153714c4145113de136b12f81288121711a4113510cf106b10070fa10f3d0edb0e770e110daf0d580d010cab0c540bfd0ba40b4d0af60a9f0a4609ef0998093f08e80891083a07e3078a073306df0688062f05d80581052a04e10497044d040303b7036b032202d8028e024401fa01b00166011c00d00087003d0000) else (if page < 20 then (0xe046af2aa07102c011e04001fc0d806102800c005a01f008c001fc0f207103080dc06002f010007c022005e046af2e815503880e004001e40e206101800b403e0190090047811abc2c00e004001e40c204d010007c023d00e046af0e205f82f008003f81e40c202faa804d016803400dac4aa81c40bc04e81f008003f81980c202d012801ae807102f009d03f81e40c20200085540e205fc2f008003c818406002d00c8047819ac438817e0bc03e010007f03c818405f55038812c02800c005a029013008003e011aa8110030813405e02901000475787102fc178072038010007f03c81c40c8060d5e1c40bf05e01c008003f81e40e206403001678187102fc17807f02000fe07903880c005e02d0100074019c0c38817807f03e010007f03c81c80e205001800a75887101fc0f007002000f206102c00c005e02d00f00435887101fc0f804001c40c205001800b4041ac43880fe07c02000e206803081500a00300106b10e203e010007f038818406002f016807803a010e201b00d005e01f00c005a029010007c03a00be046af2aa071010007f038818406002d010007c03a011e2047410007f03c81c40c202900f807757974038808003f81e40e206101800b404001f00e8046bf155038806802f00f8070030014809004001f00e8028009c08d5e5540e20380100079038818407c02d010007c03a011ed46af0b802000f207203881b80a0030016f1023a06e02c00c005e02d0100074033c403c81c40ca02f0168053811abc38817e04001fc0dc06102a6af0e205e010007f03c81c40c2030014808003a011e061c40bc04bc10007f03c81c40dc05001855408c016006e02000c8034014006e204b807c03001780b4022007aa801d008803400dabc25e0e004001fc0f204f01b80bc033c401800bc05a02900e8064023a242c00e006602000f2071010007e000ff06a033c1760b7057c001fe0fa07b03c01ca0be0575d10e204b81fc0f005702b015007003200c25011805b81dc06e0300148080032011a004d01e00c005a02a012008002200ed6055507003380c004eaa812c08801c409a03b01800b4040011aa8110038818406002d010006402200eeac7032aa04b025007103300f007603801800b4052024d5e1c40bf05e023c0e004001fc0f207103000f807002000fdd22aa838013806000e76a2e9155413801caa812808801c40a004901c00c005202000f80465c07102780dc06002f0150047880fd06682b413b55022007102680c005e02000c804401b0007e83d01b60bc04dd540e205e025811804001e40c203001680640232c06482dc1520a604401c40d603b01800b77615503880c101780b40400190088038015d58d621c40bf05e00fe079038808003e01daa81c408f0460220050018007c032011e046af2aa071023c118030807c032011aa8110038818406001f00c8044014004ba01c404f026005a0290110080022005eac7030b802000e2066032014005e02d,0x218c20cb20341f661ed91e4c1e0d1d661cf31c661bd91b4c1ae61a4c19b218f1184a17961709166f15c81530147c13fe134a128911c8113b10bd10660ff30f4c0ebf0e4c0de80da90d290cc50c520bfb0b970b0a0a8c0a1009c4094408c40810074f070306c4062a05c60589050904bf0425039a030d028002000180010000800000) else (0xd621c409683f81f00e103e01c4040019d621c409602000f207103701900c204901800b7ab1c0cbf45d12aa07102f012c09402a010007903880c005b7004001e40e206e03280c005bc403c81c40dc02f01680a7ab1c0c0fe079038813406002d0150047880fd072037019a08003c81c40ce02f016c001fc0ec07103701ac0d003e01d80c005b55038802f01680a404001f00ce102680ec05e02d014808003a014d621c403c81c00c203001780a404001f008d540e204a023c08103c80c005e029010007c02c011aa81c408880c005202000c802b8811804001e40c203001480800320110046b10e203800f807001800bc0530007e83c41aa0cd05e7100ec06801f00c005202400f801eaa07100ec03801800bc05202000f8066aa071023e07601c00c005a02000f80740231c030813407602d010007c03b55038812f02f00c0052026010007c02355038811f036013407c03001780b401d2e01f00dc05e02d01500a401dd00dda5540e2018409a03001780b404001100776b07f03e0102061d6211e02a013c076037010007c023fa0e106082f817009fcbc57f0508088038018fd070830417c0b805065e05882a412002e0087f83f41820b705070033417c0b805702700c001fe006682f817009c03000bc03f0006082f81780b70504001c20c105f02f017009f80030417c0bc05c0283400f807003001780a404601f008de01f00ec06002f016809804001f00d003a3803b016808003e01d002f1026c07902b80f804c019e046af0e205f823c08003f815004001fd621c40bc03f81f008003f81e405e02000f806401dac4aa81c404001fc0f2075010007c03a0110066b10b003e010006102d013c04001f008f6a357955038812e04001e40c203001780a404001f008d540e201d007003001780b404001f0088017811abc38812d04001e40c2030017808003e011aa81c402800c005e02d010006402200e0057101fa0cf050027c13bc08d5e1c404001fc0c205a028008003e019d621c407002000fe07903081780a002000ceb10e2058410007f038814006002faa81c403f81c40a003001780b4040019008f40376955038805e01780b404001f00c8046aa018409203701800b404001f00c8046aa01c40a004f01f00bc05a02a0100064023ac438811104001fc0c2050010007f8808003f81c40c202f016807c023c08d5e1c408882000c2050027807c0230006102a814007802000e8064019abc38817107002000fe079038818004001faa81c4028013407c03001780b404001f008d540e2014007c03001780b40400190088030015c08d5e1c404001fc0e206102a00bc03e011,0x1de01d601cc61c051ba11b4a1aca1a3f19b5194f18e0185317ac174616bb1655160b159a151a148d142913a9132912c5122b11ec1179113010e4109b104f10130fb00f4d0f030eac0e620df30d6a0d130cbc0c3c0b950afb0a7b09c7093a08a0081307c9073c06af063c05af052204a2041503a2033102b1024101b40127008d0000))) else (if page < 23 then (if page < 22 then (0x11101800b405402000e8068019e40e206701f00dc06403001780a802d74038811d038813406002d0100074023c402800c004001f00e805802200e0064b00e204d01d80c005e02d00ef5638195502e207101e00ec06e03001680a6e8155038807102780c005a029010007402355010a07103080ec06e03001680a404001f008d540e204b40bc04f014808003e019aa81c4094817809e029010007c033abc1c007103681980c002de204a41000790340160040019e065540e204a010007903901c405a02900f8066aa071025006802780c005a029010007c03babc1c00b703c81c409a03e01b80c005a029010007c03a01ae065540e204a010007903901c407c03001680a4035b80cd05e028013a09a0437102680ec06002d014808003e01d00cf1025a08003c81c405202401080678807903380f8060029012005b8818409a02d014808003a01ae204001fe0e4057823aaa0710252050018007c032011aa805701f00dc064030014809804001f00c8058023abc1f007103501a405355038811e02f014009e030014808003e011d5e5540e203800a004f01800a404001f00e8046000e206102f01400920300148098040019e205002480dc05e029010004401d5f82c205e028013c07c03b01b80c004001f008eb10b00478100061028013c076037010007c023ac4aa816103080f807601f00e804758858010007903881840b004f010007eaa07100f207103080c005e02900f8067588710100079038818409e03001780a7ab1c0c25c07103200ec06e030017807c023ac43880f0040eb10e205e01fc0f0072038410007901f00c005e02000775638185c010007f03c81c80e204d01800475887101fc0f80720384100071010007c033abcaa811e08e03800a804f01f00ec05a02000f80775887102c00f804001840a001f00eeb10e2047823806100f807402dac438808003c81c40ce06402800c005e02dd621c40bc02000f207103401900b005401800b403bac41f006102d0167701b00d605b01f00ec06002f016809b819a2425e0e006482dc15208804001e40e206b033019007803b01800b404001fd6217807c02000e206403081680a803b01b80c005a02000cf100d606102d80a803e019d621c40bc05841c008003c81c406002d01000678807f03c81c40d602d00d6b10e205e010007f03c81c403e01d00ceb12aa071025c08003f81e40e206401800bc05a01fd621c409783e00fe07101800b403fac438812907c01fc0e2030016807f8808003f81e40e205b01780a803bac43880ff04001e40e206503080b403e011d6216008f03e010006102780f807602000f80475887102e20ff04001e40e206501800b403fac438817e0bc04b01f007f03880c005a01feac7030b802000e206c032018409e030d621c409682000f207103080c005a02900feb10e203e00fe07103280c005a01f,0x20611ffd1f811f011e831e1f1d921d051c6b1bf81b851b2c1ac81a2e19a118e0183917e3176716f61692163015e6158014d9148d1400136612dc126d11d3113910c610460fc60f460eb90e870dd30d460cb90c120b9f0b390aac0a0509c6094a0848078707300696063f05bf051804a5043203c10334029a020d0180010000730000) else (0x18d016202e00876a35787100fe071030814005e0290100064011c4038813c05e0290100064023d00388079038818405e02d0100074032011e806ed0e201e40e2066032014005e02d0067100f207103080bc05202000cf6a357871025c071037019005e00ee203e00f0061017008003a0190086360e200b8058010e203e01300780170060021c404c024005c02800c0042c413002e0160060021ac43880f004f8182e8871013802c0140070021c404c00b00500180085540e204b40d0029012008003e011bf05540e202bc0e206101680a404001f00edd00e201c40ce02d014808003e01d008f6a2aa07101c008003c81c409c02e01680a404001f00e8046aa0710100079038819405202000f807402355038807103580b405202000f807402355038808003f81e40e206001680a404001f00e8060023c407082740e0020008f0231a15503880e003880bc05a02000f80640237e03880a804c02400a002f014808003f8d0aa81c4038818405e02d010007c032011bf05540e2027813005001680a4040011aa81c403f81c40d806b01680a404001f00c8047b51abc38811f03880b405200ced46af0e202000fe07101680a404001f00c80478806c02f00b404802000f8064017da8b4e5540e2033c15e0aa04001fc0d8068032818405a02900f80778807903881940c205b014807fb51abc38807103301900ac05401f00b404801abf05540e2047c1580a80088013880f007080b8050021008e360e200b8050010e046af0e201e40e206102d00a7811abcaa807903881840bc03e01d808003e01d008e5e0e202a014202f0168088038018008eaf2aa071025e0e003c80bc04001f00c80478802f01680a403e019008f1015009c04c00bc05a01c00c0047a01bb4afc5540e204b805e02d010007c0320110025fa0e2024405001c00c76a35787100f2071032018405e02d010007c033c08d5e1c403a81c40d806101780b404001f00cdfa058827805001e008702357955038808003f81840a0029010007c03a0118003881b809203701780a402381c408003f41e80eb05f026b8808003c81d8092030016808003a01900a00478810007f83901bc0afe204001fe0fd06b82f81700a6b703b80f806e03001780a804001f00d004788160092037018008003e019008803b8813407603001780b404001f008dd005d81c409e04d01f00f007603701800b404001f0090046aa01c40c204f02680f806002f010007c02c011c6855405701c409e03e01d80b4040019008f102680ec06002f016808002200e8003081780b005001f008003e01a00b76b07f03e0102071,0x1d891d571cbd1c591bcc1b3f1adb1a6819f719b81961190a18c11882182917df176c16df165f159e1511149113dd139312f9127911ec116c10d2106c0fd20f610e860e220d880d220ccb0c8c0c260b7f0aff0a720a1b09aa090308b7081d078307370690062d062505ce053604ec048803fe03820313025201b8012b00bc003f0000)) else (if page < 24 then (0x76b0e203840fdc403c81c405e01d0085540e200bc03bcfc388100078038015c0ac04f827013009003c01c388071030813405e01de203fc19a09fe2038013809803c0180050010e203800f002f0108074021c403c819407002d0150050019c408e81e40e206101780778802f0160076aa83e01580780167102000f907002a413e09c04c7102000ff056827c13004e02655507c03800f0060ba45550e203840f001ee204001fe0ef06782b72e95543880ad03c0120021d00dda1c403f81e40de06101780a7880e103c0078021c407803840f202f0160078021abc388079030807c03a019bf25540e203c01c207903880bc05202000f80678802f00e8062aa871015002800f00635887101e208003f81a80c202f015007f880f107000bc058010aaa1c40480180030010aaa0f005401c0051b807c03001780b404601d008eb10e203c00f006000f65f0e204001f20a903881840a3c403c01c40c202f016807c03a010aaa1c403f01e0021c0cd621c404001e40e205001780b4019c404001fc0f207101780b404001d008801757955038808003f81e40e206001780b40420110066890e204001fe0a903c81c40c204e01780b403c010d621c403c81c40c204f01780b404dc4078018005001e00c0043880f003c81c40c202f01680a403f5543880e100c004388071017808403fc407801e40e206001780b40535543880f005681e00e0018d606870e203fc0c2051008d540e204a405e029010007c01c004c6c5540e204b813c07102780bc009c407c82b41335543880ff05681e40e206102800bc05201e00c7030e204a00f207103301840a002f014eed0e203fc1f00cf05682040e2060e204001f20ad04cf6b0e2033c15a09003f00a0021c404c02440fc02c00c76b3819a1c38812e03c81c40cc06101780a403fc408003e815a08003c81c40cfbb43880a0038818005e029e203f2aa83e013807800e55505882600e002c00c55507802600e0018bf01c40160043880cd050027c13a08e,0x16af167d16331601155a151014e0147c142513c1136a133a12fb1297123311f411a8115e1105109210550ff10f980efe0ece0e820e020db80d6c0d2d0ccb0c7f0c190ba80b690ae90a5e09b70910089d084607d50796075906f5069c064305d0055d052d0493041303a0036302fd02b3021901b5015c0146010700bb007c004a0000) else (0x3a007100e406e02d01600a803001780b4054029010007403200a0035550e203800e00600087101c2079017807402155413c09000f0042aa82a012002800855507802400e0010,0x22e0153010700bd007e003f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1542 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6964 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000044000051000000001a60122000440
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6965 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6965 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6965 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6965 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6965 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6965 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6965 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6965 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6965 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6965 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6965 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6965 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6965 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6965 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6965 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6965 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6965 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6965 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6965 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6965 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6965 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6965 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6965 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6965 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 6, refAt (1536+i.val)<6965 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1542) : refAt i<6965 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := seedPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6965, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1542) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6965, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1542
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ef808f80fbe0c2e03ef824d80fbe162e03ef84b180fbe10a603ef839480fbe08a203ef804380fbe0c5e03ee8270c2c6c09c30bfb0270c239409c301870270c217409c30bd10270c216c09c30beb0270c066409c3004b0270c26dc09c30b8b0270c11bc09c304270270c0f4409c3070b0270c113c09c30a4b0270c12c409c300af0270c012409c301b70270c10ac09c306030270c20b409c30bf50270c1a3409c3009b0270c243409c300c10270c272409c3084b0270c06b409c3019f0411412c6163604b1837d812c602a206828227c2c6c089f06ff0227c05440df10187858d8061e17d6018780258061e001a018784388061e17a2018780248061e032a018781cc8061e084a018781d98061e030a018780c48061e0de60187842d8061e03320187840b8061e0f12018782148061e035e018782278061e0342018780578061e0246018785f68061e0d6e018780528061e16f2018784298061e0d72018783898061e1282018782588061e0f72018780c381386033a04e181f381386020204e180718138612c604e185dc81386112204e185e28114a07cf0b1b01f3c2e2c07cf01b701f3c10ac07cf03d301f3c11bc07cf048301f3c109c07cf042301f3c20b407cf087d01f3c05c407cf076f01f3c1f7c07cf03ed01f3c056407cf049101f3c2fd407cf095501f3c0f9c0929044f858d8113e17f6044f85f58113e0096044f84388113e0d9e044f82068113e001a044f85e88113e0092044f82148113e00ba044f81cc8113e0de6044f842d8113e0332044f840b8113e084a044f82278138609c204e3833c8138e01c604e3808e8138e178a04e383af8138e151e04e383398138e081e04e382098138e082e04e3820d8138e083e04e3822d8138e0ace04e3838c8138e088a04e383088138e021609e28270c2c6c09c30bfb0270c2fac09c3004b0270c1c2c09c3044f0270c1a1409c305870270c109409c30bd10270c0ecc09c303990270c10a409c3005d0270c003409c30bef0270c21c409c306cf0270c103409c30b8b0270c216c09c301990270c1e5c09c30bf50270c19cc09c3040f0270c104c09c304170270c106c09c3041f0270c10dc09c3045b0270c1bdc09c3009d0270c2bdc09c300dd0270c111409c307bb0270c03ec09c3046d04564113e1636044f82128113e17a2044f81d98113e0732044f85f58113e0852044f802e8113e0096044f80068113e17de044f80da8113e17f6044f84388113e0d9e044f82068113e0e16044f80248113e0de6044f85c58113e036e044f842d8113e0332044f82158113e07a6044f82138113e07a2044f840b8113e08de044f80bd8113e1476044f821c8113e0372044f80808113e01c6044f808e8113e178a044f85478113e0cda044f82088113e082a044f820c8113e083a044f82108113e14fe044f832d8230a08730b1b021cc2e2c0873017b021cc109c087303d1021cc10ac087303d3021cc11bc08730a3b021cc19dc0873040f021cc104c08730417021cc106c0873041f021cc06dc08730bff021cc1a1c087308df021cc218408730411021cc108408730415021cc10740831004b858d8012e17f6004b85c58012e036e004b8025810e60872044f821d8113e0fc2044f83a9820c2087708e5021dc1c04087705af0600410e61636043985fd810e60096043980ae810e617d6043980ca810e617a2043980c2810e60312043980cb810e61716043980db810e610b6043980d7810e60872043b85df810ee0876044f84188113e0952044f86028113e085a044f823882f9a08770b1b021dc2fec0877004b021dc2ef408770197021dc062408770bd1021dc061408770beb021dc0654087701af021dc10e408770121021dc2efc08770b8b021dc06dc0877085b021dc06640877046f021dc10ac08770429021dc049c08770905021dc1774087705af021dc11c4087709d9021dc10840877041d021dc106408770415021dc10ec089f04470227c0c7c089f023b0227c19cc089f040d0367410ee1636043b85e8810ee17f6043b8025810ee177a043b8214810ee17d6043b802e810ee032e043b80c4810ee030a043b80ca810ee035e043b821c810ee128a043b8090810ee01c6043b80ae810ee17e2043b81cc810ee084a043b81d9810ee0de6043b85c5810ee036e043b842d810ee0332043b83d1810ee0f12043b81d1810ee12ba043b848a810ee0b6e043b823d810ee0b56043b8067810ee01d6043b8064810ee089e043b82f6810ee0f22043b830c8189a08730b1b021cc05740873085b021cc2f8c08730bf3021cc16bc087301910254405761636015d85c5805760856015d81e980576084e015d81e88057608de015d80bd805760f8a015d848180576085a08308025c2c6c00970bfb0025c10a400970beb0025c017400970bd10025c0e64009704250025c0ecc00970b8b0025c06dc0097085b0025c06640097042b0025c0f4c009708170025c06d400970bfd0025c301c00970c090025c012c02bb00af00aec138c02bb07e100aec054402bb015300aec1f3c02bb068b00aec20c402bb0c0300aec108c02bb0a4f00aec224c02bb040f00aec298c02bb0a6d00aec242c02bb094500aec220c02bb01b100aec104c02bb042100aec105c02bb041d00aec106c02bb041900aec107c02bb043700aec105402bb086f00aec298402bb04e100aec104402bb074d00aec10e402bb015d021dc19c4087705df021d4138e163604e385e88138e17f604e385fe8138e180e04e386048138e015e04e380258138e036a04e384728138e085204e385f58138e00ba04e381cc8138e084a04e381d98138e0de604e385c58138e102e04e3842d8138e08de04e382158138e10ba04e386008138e024e04e384828138e0bd204e385e38138e084604e385278138e009e04e380808138e121604e384a28138e10a604e384488138e0f7604e3821a8138e181604e385ed8138e0a8204e38271828c600fe0a308605c2c6c181704290605c2fac1817085b0605c066418170bd10605c0e8c181708bd0605c01741815) (ReplayFast.packedGroup 4 0x930b1b0024c061c00930bfb0024c2fac0093004b0024c21c4009306cf0024c10340093070b0024c003400930bd10024c012407df018101f7c239407df042901f7c017407df019501f7c0e6407df018501f7c062407df019701f7c2e2c07df01b701f7c216c07df078901f7c109407df01af01f7c12a407df03ef02b3c06840acf0bf702b3c02940acf04e102b3c25140acf012102b3c1e440acf0a0902b3c19f40acf042d02b3c11c409c70b1b0271c2f9c0fbd04e1858d81386171604e183c9813860abe04e1823e8138608a204e183ef8138617ce04e18383813860f2e04e185fa813860ce604e1821b81386081e04e1820d81386082e04128228c2c6c08a301b70228c05dc112d03ef858d80fbe171603ef85e180fbe084203ef820e80fbe083203ef820a80fbe082203ef85f080fbe17c603ef834280fbe02f20be680c3c2c6c030f0bd100c3c2fac030f085b00c3c0664030f004b00c3c26dc030f0bfb00c3c2e2c030f018701f7c138407df015101f7c1f3c0bd50187858d8061e17a20187842d8061e17f6018785f58061e0332018780258061e136e018780c380fbe171603ef823780fbe084e03ef81e880fbe0e1603ef822780fbe149603ef825880fbe015e03ef821280fbe076603ef81cc80fbe085203ef802e80fbe001a03ef85f780fbe10e203ef802480fbe102e03ef821580fbe020203ef848580fbe128a))
def a0 : List (Nat × Nat) := [(36,0xe201c405e01d), (37,0xe200bc03a010), (174,0x5550e203840f0010), (195,0xe201e405e01d), (499,0xed61c407803801b80ac04e026813007e), (540,0xaaa1c407081f80c001e), (541,0xaaa1c407801e00e0010), (551,0xaaa0b104f01c005001e), (552,0x73f08083f40fc078), (600,0xaaa0e005881c00c0028), (624,0xe7e5a70e2038015209c04c01f80f004c), (625,0x7102000f907002a4138098)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48780f98121e03ce048780278121e01a6048780148121e0a460487838e8121e0b2a048782428121e1746049c822fc2c6c08bf042b022fc0f4c08bf046f022fc109c08bf03d1022fc0e4408bf0903022fc1a2c08bf0a3d022fc063408bf0b83022fc05b408bf01af022fc012408bf0bd7022fc179408bf0bd305b240e461636039180b680e46035e0391821280e46076a0391802480e460de6039185c580e46036e0391842d80e4603320391840b80e4608560391821480e460376039180ad80e4602f6039180bb80e460722045f84168117e0202045f83148117e09ce045f848d8117e082a045f820c8117e083a045f82108117e08fa045f82c98117e0b0e045f840f8117e0226045f83998117e0e96045f83e48117e02fe045f84028117e16ca045f80f08117e170208f680f0c2c6c03c3058b00f0c103403c30b8b00f0c17bc03c3080f00f040e461636039185c580e4602f6039180dd80e4617060391820980e46082e0391820d80e46083e0391822d80e46084a039181da80e4610b6039180cc80e46102e039182af80e460ea20391823e80e46088a0391821080e46015e0391820e80e4608320391820a80e4612360391802780e4601a60391843a80e4612da0391826480e4600e6039181e180e46090e076c80b6c2c6c02db01af00b6c20d402db004900b6c2e2c02db042b00b6c0f4c02db042700b6c0f4402db046f00b6c012c02db016d01c8c159c07230a3d01c8c240c0723018d01c8c162c07230a4901c8c10740723042101c8c11f407230ab701c8c161c0723055f01c8c045c0723042301c8c05c407230391022fc149c08bf043d022fc04c408bf0825022fc19bc08bf05ed022fc117c0a9301ad02a4c03940a9308f1029a4117e1636045f80d78117e0842045f855b8117e0b0e045f808b8117e08fa045f82af8117e0b26045f83798117e1716045f80db8117e10b6045f80cc8117e0852045f82e08117e0b36045f806c8117e01f6045f82dd8117e074e045f845f8117e01fa045f80648117e150a045f84da8117e1052053481c8c2c6c0723004901c8c10ac072303d301c8c109c0723046f01c8c159c07230a3d01c8c20d4072303d101c8c240c0723058b01c8c29240723041d01c8c10840723047d01c8c157c0723016d01c8c06bc07230ab701c8c012c0723058701c8c045c0723042301c8c0e4408bf0593022fc109408bf03b5022fc2e2c08bf01b7022fc205c08bf08f3022fc152408bf01cd022fc17b408bf0611022fc06b408bf045f030bc218c10890611858d8184600920611802581846106a061180b6818460ace061182158184607a6061182138184608de0611851e8184607a206118481818460b160611852481846083a061182108184608fa061182af81846035e0611855b818460b0e0611808b81846084606118479818460a92061180e6818460bda061182c981846032a061180cb8184610b60611825481846031a06118379818460332061183c4818460852061182e0818460b360611806c8184601f60611853e818460b76061180ea81846074e0611809281846154208be807dc2c6c01f70421007dc11f401f7055f007dc161c01f701af007dc2adc01f70593007dc2e2c01f701b7007dc216c01f70199007dc03ec0c2300c70308c2a140c2309b50308c20a40a6905ed858d817b6035e05ed8210817b6156e05ed8215817b607a605ed8213817b608de05ed851e817b6031a05ed85c5817b6102e05ed8212817b60e1a05ed8245817b6019205ed80d8817b609ee09b482b3c2c6c0acf083502b3c05b40acf004902b3c2e2c0acf042b02b3c10a40acf042502b3c06ec0acf017702b3c16ac0acf062902b3c20340acf041302b3c105c0acf041b02b3c107c0acf045b02b3c061c0acf011702b3c10840acf041d02b3c10640acf041502b3c10440acf056702f6c17ec0bdb091d02ff4045e1636011782128045e102e011784858045e076a011780808045e09ce011780718045e08520117802e8045e036a0117842d8045e03320117823e8045e13da011782ab8045e02260117808b817b60c7e05ed83b5817b60b3605ed8029817b613e6063082d5c2c6c0b570b8b02d5c05dc0b57004902d5c06dc0b57082d02d5c157c0b57047d02d5c10840b57041d02d5c10640b57041502d5c10440b57056702d5c17ec0b57091d00ef4159e0092056780cb8159e0852056782128159e164e0567844a8159e07460567853b8159e081e056784a98159e0fba056780358117202db0b1b00b6c012402db004b00b6c06bc02db019700b6c2e2c02db01b700b6c216c02db019900b6c10ac02db03d300b6c109c02db03d100b6c11bc02db042900b6c109402db05ab00b6c064402db062900b6c159c02db0a3d00b6c240c02db058b00b6c12a402db0a4900b6c107402db042100b6c11f402db0ab700b6c161c02db0abb00b6c157c02db053500b6c108c02db06d300b6c2f7c02db017100b6c223c02db016d0422416ae163605ab85c5816ae16c605ab82d5817b60d1605ed848e82d920b570b1b02d5c201411290567858d8159e1716056780db8159e105a056782af8159e08fa056782108159e083a0567820c8159e082a056782088159e114a056782b3816ae123a05fa82b3c10ac0acf042702b3c23fc17250187858d8061e10b6018780ad8061e0376018780248061e0096018780d78061e171a0187849282ec200970b1b0025c2e2c0097042b0025c0f4c009704270025c0f440097046f0025c05ec009705e70025c240c009705e50025c149c0b150049858d80126032e004985c580126036e0049842d801260332004980c48012617a2004980c28012617d6004980ca8012617f600498472801260096004980c080126136e00498438801260e160049836780126081a004980c3801260092056783748159e089e056782108159e083a0567820c8159e082a056781f78159e02a2056783e58159e063e05678223819ca07df0b1b01f7c2e2c07df046f01f7c109c07df03d101f7c292c07df070101f7c05e417f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa3d00f0c240c03c3018d00f0c1a2c03c3045f00f0c121c03c30b7500f0c2d9403c3013100f0c078403fb0965004cc2c6c01330817004cc1094013303b5004cc02bc01330123004cc12240133042b004cc0f4c01330427004cc11bc01330a3d004cc063401330b75004cc246c01330415004cc10640133041d004cc1084013301fb004cc0384013303d1004cc240c01330049004cc1a2c01330b65004cc04c4013301e1004cc2e2c01330549004cc203c013101fb82cd807ee102601fb81e18132201330b1b004cc10ac01330b8b004cc10840133047d004cc157c01330423004cc05c401330123004cc0f4c01330427004cc11bc01330a3d004cc0634013303d1004cc240c013306f3004cc06dc0133085b004cc066401330429004cc109401330063004cc026403f7082900fdc13dc03f7016300fdc07f403f701b100fdc124403f7009300fdc102c03f701ab025e402660246009980fd80266136a0099804c8159e01ae0567807f812f20a930b1b02a4c246c0a93041502a4c10640a93041d02a4c10840a93047d02a4c157c0a93004902a4c1a2c0a930b6502a4c2e2c0a93042902a4c10940a93052502a4c265c0a930b9502a4c26d40a9301f102a4c030c0a93094702a4c008c0eed0487858d8121e08be048782158121e07a6048782138121e08de048781c88121e147a048780c68121e07a2048784818121e02da048780248121e10b6048780cc8121e084a048780ff8121e03ae048780a48121e0262) (ReplayFast.packedGroup 1 0x3c30b1b00f0c05b403c3004900f0c10ac03c303d300f0c109c03c303d100f0c205c03c3046f00f0c0e4403c3))))
def a1 : List (Nat × Nat) := [(36,0x71005e01d), (37,0x1c40708070030010), (76,0x7102000e003f01e40e206101780b0032010), (125,0x1a2438812d07001f80f2071036019004001f), (139,0xd625540e202000fe079038818405e02d), (182,0x155038807903880bc030010), (195,0x376871020207103000bc030010), (240,0x155038807903880bc058010), (253,0x6b10bc02000f207103501980b0038), (503,0x1cfc3880f005702b013e09c04c02400f0070), (725,0x1c408081f80f207101780b4030010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f80578063e10a6018f83dd8063e0912018f82138063e08de018f851e8063e031a018f82148063e00ba018f842d8063e0332018f82338063e01b2018f854e8063e031e01e780f38087e075e021f81d68087e0c26021f8033816ea03cf0b1b00f3c10ac03cf0b8b00f3c05c403cf042500f3c0ed403cf081700f3c048c03cf00af00f3c214c03cf07bb00f3c06bc03cf06f300f3c065c03cf085b00f3c066403cf046f00f3c109c03cf072700f3c102c03cf01b300f3c2a1403cf09b100f3c1f340881018f858d8063e0246018f82128063e076a018f80da8063e0de6018f842d8063e0332018f840b8063e0852018f82138063e153e018f81db8063e1006018f803782302015b0b1b0056c10ac015b03d30056c11bc015b04270056c0f44015b017d0056c240c015b068b0056c103c015b04130056c105c015b041b0056c107c015b0a3d0056c0634015b04290056c0784015b005d0056c05b4015b04250056c0ed4015b00490056c1bcc015b0b8b0056c216c015b01990056c1e8c015b07890056c07f4015b01310056c04d4015b01e70056c089c015b00290056c2494015b01710056c2bf4015b00d50056c2094015b0aeb0056c02b4031f01a300c7c0f0c031f09c700c7c1174031f064700c7c21fc031f039d00c7c01a4031f048500c7c1a6c043100ad858d802b6085600ad81e9802b6084e00ad8237802b6147a00ad8024802b607a200ad8481802b603fa00ad809a802b60d1600ad8207802b6082600ad820b802b6083600ad820f802b6085200ad802e802b610b600ad80cc802b6084a00ad8379802b60f4600ad8098802b603ce00ad8014802b615fa00ad8575802b6171600ad8113802b602e200ad8412802b6124a00ad806a802b6044600ad83dd802b608b600ad8222802b60a5600ad80c6802b6035e00ad8236802b60d8200ad810f802b6045a00ad80568063e0156018f838c8063e0886018f85518063e031e0b128116c2c6c045b04250116c0ed4045b085b0116c0664045b08170116c10a4045b04cb0116c0ebc045b03ad0116c184c045b006702dd4087e1636021f82158087e07a6021f80248087e08de021f82138087e07a2021f84818087e03fa021f85c58087e147a021f809a8087e044e021f80b88087e104a021f83458087e081e021f82098087e082e021f820d8087e083e021f822d8087e088a021f82af8087e0262021f80f38087e031a021f83798087e032e021f80db8087e10b6021f80cc8087e084a021f80d98087e00f2021f84218087e1362021f83e68087e033e021f810c8087e0046064280fec2e2c03fb01b700fec17fc03fb01df00fec104403fb086100fec105403fb042100fec10740831017d858d805f60852017d80f0805f600ba017d80b6805f6084a017d81da805f60de6017d85c5805f610b6017d80cc805f6102e017d83c4805f60856017d8213805f60376017d80ad805f602f6017d80be807f6020201fd8071807f60c5201fd83af807f609ce01fd8406807f6082601fd820b807f6083601fd820f807f603fa021f810f808b6015e022d8393808b60912022d8429808b6075e022d81d6808b60c62022d8351808b6138a022d8085808b60222022d8089808b609a2022d83b5808b60976022d81ca808b60b1a022d803b8137a043f0b1b010fc1094043f0429010fc10ac043f0629010fc2034043f0413010fc105c043f041b010fc107c043f0049010fc1bcc043f0b8b010fc216c043f0199010fc075c043f0925010fc079c043f0a1f010fc23dc043f0219010fc2e04043f09b9010fc05fc0de901fd858d807f6084a01fd8214807f6085601fd80be807f60c5201fd8406807f6082601fd820b807f6083601fd820f807f6037601fd81da807f6102e01fd8080807f609ce01fd80b6807f60ebe01fd8071807f6171601fd80bd807f610b601fd80ad807f603c201fd8024807f608de01fd8482807f603fa021f80578087e022e021f83938087e0912021f84298087e0842021f81d68087e083a021f83188087e0832021f83518087e082a021f84e28087e088e021f82e281f2203fb004900fec249403fb02b500fec1f0c05f5017d858d805f61716017d80bb805f602f6017d842d805f602b6017d80dd805f60852017d80f0805f600ba017d80ca805f602da017d80d7805f60092017d80cb805f6036e017d80cc805f60856017d81e9805f6102e017d83c4805f6084a017d8416805f60abe017d823e805f60842017d820e805f60832017d820a805f603fa017d8345805f60952017d8113805f603be017d8116805f6081e017d80c8805f6015e017d83dc805f60826017d8244805f6082e017d820d805f6083e017d822d805f60d7a017d81c8805f61642017d850f805f611ee017d8095805f6043e017d80b1805f608e6017d8049805f602fa03f9839d82dda07230b1b01c8c02bc0723055f01c8c1094072303b501c8c205c07230bab01c8c2c9407230b2301c8c0334099101fd858d807f6171601fd80db807f6105a01fd82af807f608fa01fd8210807f6083a01fd820c807f6082a01fd842d807f602b601fd80dd807f603c201fd80b6807f6030a01fd8212807f6076a01fd840b807f608de01fd8215807f6120a01fd80fe80e46015e0391824480e4610a6039181c880fe60f8603f981fc8117e101a045f82238117e1642045f82098117e1166045f820b8117e0836045f820f8117e0d7a045f85928117e1646045f80668132207f30b1b01fcc2e2c07f3017701fcc06ec07f301e101fcc05b407f3004901fcc065c07f3085b01fcc066407f3042901fcc0e8c07f30abd01fcc29dc07f30b7501fcc2b6c07f307c901fcc117407f307dd020740e461636039180fe80e461716039180db80e46105a039182af80e4608fa0391821080e46083a0391820c80e46082a039180bb80e460376039180ca80e460092039180cb80e4608520391833a80e4605760391820780e460d860391853b80e4616ea0391856d80e4608ba07dc80fec2c6c03fb01af00fec2e2c03fb01b700fec2ea407f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18f80d08063e030a018f80c58063e0fbe018f85c58063e084e018f82378063e147a018f80c68063e083e018f85928063e0846018f80b88063e104a018f80578063e102e018f82128063e031e01b3823e806ce036601e7828c8079e164601e780d58196203670b1b00d9c10ac03670b8b00d9c108c0367017100d9c0f4c0367042700d9c11bc03670a3d00d9c0634036701af00d9c065c036701b700d9c216c0367019900d9c1094036701b300f3c01e403cf084300f3c26c403cf07cd00f3c1dac03cf019f00f3c110403cf00c900f3c024c07e9018f858d8063e0856018f81e98063e0342018f80c28063e0316018f83ef8063e1716018f80b88063e104a018f82128063e076a018f840b8063e0246) (ReplayFast.packedGroup 2 0x70c2c6c01c301a10070c061401c3018b0070c1f7c01c304250070c048c01c308170070c02bc01c304890070c107c01c3042b0070c0f4c01c304270070c11bc01c30a3d0070c063401c30b8b0070c2c9401c304230070c05c401c308250070c063c01c301ad0070c039401c300e100d9c23c40367059b02204063e1636018f82158063e07a6))))
def a2 : List (Nat × Nat) := [(86,0x2aa07100fc079038818005e010), (112,0x343871020007e03c81c40c806101780b403e019), (190,0x155038810103c81c405e010), (254,0x71013809003f0180038010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115821480456084e0115821280456022a015f83148057e0db2015f85938057e0a76015f847f8057e082a015f843c8057e0832015f821081072022b0b1b008ac2e2c022b0177008ac02b4022b05ab03724037e163600df85c58037e02ee00df80bd8037e10b600df80a98037e015a00df82158037e085200df82128037e101600df833c8037e084200df83148037e083a00df83418037e083200df80a78037e082a00df820882212015b0b1b0056c0124015b0b8b0056c06dc015b085b0056c0664015b042b0056c0f4c015b04270056c0f44015b08170056c11bc015b08350056c02b401bf0115006fc28f401bf0903006fc063401bf016d006fc068401bf00df00afc03a402bf096500afc1e1402bf041100afc105402bf041900afc107402bf042100afc1ff402bf0a63029d403a6163600e982c5803a6009200e985c5803a6036e00e9842d803a6033200e98524803a610b200e9820e803a6084200e983fe803a614c6053a806fc2c6c01bf016d006fc10ac01bf03d3006fc11bc01bf0427006fc0f4401bf0115006fc240c01bf068b006fc103c01bf0413006fc105c01bf041b006fc107c01bf045b006fc162c01bf0a3d006fc063401bf00ad006fc20d401bf0049006fc1bcc01bf0197006fc2e2c01bf01b7006fc216c01bf0199006fc10a401bf0425006fc1d5401bf0421006fc107401bf0419006fc292401bf0415006fc104401bf0785006fc17fc01bf0029006fc06cc01bf0195006fc017401bf0a6f006fc111c01bf0151006fc180401bf0229006fc05c401bf0825006fc04b401bf03db006fc0f7401bf01a9006fc1c9401bf0771006fc086c01bf0215006fc03a401bf00b7006fc008c01bf047f006fc1a7401bf00df052a403a6163600e98379803a610b600e980cc803a60f4600e98212803a601d205d68096c2c6c025b042b0096c0f4c025b0b8b0096c05c4025b08250096c216c025b01510096c109c025b03d10096c11bc025b012d00afc1ed402bf0b1300afc05bc02bf09b103df404b61636012d85c5804b60856012d81e9804b608de012d8241804b6025a015f828f8057e02be01d980ac80766079e01d9825580766079204ec80e7c2c6c039f042500e7c00a4039f00af00e7c0ed4039f0b8b00e7c205c039f042b00e7c1f8c039f04db00e7c1014039f060900e7c06c4039f04d700e7c06740cbd01b3858d806ce034201b3842d806ce033201b3848d806ce179601b383578191202db0b1b00b6c10ac02db03d300b6c11bc02db042700b6c0f4402db011500b6c240c02db058b00b6c28f402db018d00b6c02b402db083500b6c109402db03b500b6c012402db0b8b00b6c06dc02db085b00b6c066402db016d00d9c04040367017d00d9c063c03670a5d00d9c1e140367041100d9c10540367041900d9c10740367042100d9c298c03670a3b00d9c17940399018f858d8063e031e01b3809a806ce044201b380a8807ca031f0b1b00c7c0764031f015100e7405f60096017d8524805f60b0e017d82108107202db0b1b00b6c2e2c02db01fd00b6c04d402db022100b6c1f3c044d0115858d80456015a011580248045617160115840b8045610b601158212804560376011580ad8045602a6011580bb804561036011582ce8045608420115820e8045608320115820a8045608220115803e8045611560115808a805b612ca016d8485805b602da017d80ca805f602fa018f82fd8063e123a01d880bec2c6c02fb059d00bec108402fb041d00bec106402fb041500bec1abc02fb004900bec206c02fb019700bec216c02fb019900bec205c02fb046f00bec10ac02fb042500bec241402fb0b2700bec225402fb088300bec103c02fb09af00bec104c02fb007100bec044c02fb041700bec28bc02fb041f020d405b61636016d8208805b61716016d8215805b607a6016d840b805b6114a016d84f8805b60892016d83ec805b60efe05fa808ac2c6c022b0049008ac206c022b085b008ac11bc022b042b008ac08a4022b0603008ac0bbc022b014b008ac2414022b08e3008ac1dd4022b036b008ac0d2c022b0a6f023b401f61636007d842d801f602a6007d8357801f60092007d80ad801f61036007d85c5801f602ee007d80bd801f60376007d8212801f6076a007d8379801f6102e007d8237801f60f46007d8215801f605c6007d8110801f60e12007d81c5801f6088a007d83ba801f6120a007d8080801f60512007d81a0801f60052007d83af801f6009e007d8441801f60c9e007d803e804560b6a0115808a81312015b0b1b0056c0124015b042b0056c0f4c015b04270056c0f44015b08170056c11bc015b016d0056c0784015b017d0056c28f4015b09030056c0634015b00ad00c7c0474031f018f00d9c045c0367096500d9c10840367078500d9c10740367041100d9c10640829018f858d8063e0856018f81e98063e08de018f82138063e07a2018f80be8063e1206018f851e8063e035e018f80248063e031e01b383c2806ce082201b3820a806ce083201b3820e806ce084201b382c3806ce16ce01b382f280732031f0b1b00c7c02b4031f011d00c7c1094031f03b500c7c205c031f010100c7c139c031f042b00c7c0f4c031f046f00c7c109c031f03d100c7c05f4031f090300c7c0784031f01b500c7c0124031f085b00c7c0664031f092500c7c1794031f05ff00c7c1044031f041500c7c1064031f041d00c7c1084031f0a93054a402b6163600ad8215802b607a600ad8237802b6084e00ad81e8802b602fa00ad8481802b60d1600ad8207802b6082600ad820b802b6083600ad80d7802b603c200ad80ca802b6032e00ad842d802b6095200ad851e802b6031a00ad80b6802b6084a00ad81da802b6009200ad80cc802b6102e00ad80568063e0342018f80578063e0246018f80668063e01c2018f83c28063e0822018f820a8063e0832018f820e8063e0842018f854d8063e13be018f85da8063e0126018f85d98063e0cca018f81fa8063e00f2018f8272816ca019b03c30066c03340991) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15f82b28057e15be015f81e68057e078e015f809b8129a022b0b1b008ac037c022b0b8b008ac05dc022b017b008ac216c022b0153008ac056c022b01bb008ac02b4022b0049008ac0664022b046f008ac10ac022b0429008ac1094022b0905008ac045402bf00af00afc057c02df062900b7c05b402df07c900b7c111c02df080500b7c105402df09df00b7c106402df0421020e405b61636016d840b805b61756096480afc2c6c02bf042b00afc11bc02bf085b00afc056c02bf090500afc052c02bf0b8b00afc05dc02bf015300afc012402bf069100afc1b9402bf05eb00afc1f0c02bf0baf0343404561636011582158045608de0115842d8045602b60115848280456029601158056804560092) (ReplayFast.packedGroup 2 0xdf858d8037e10b600df80ad8037e015a00df80248037e171600df80db8037e085600df81e98037e084e00df81e88037e102e00df82148037e084a00df806f80456022a015f84188057e11ea015f84168057e123a015f83148057e11b6015f86018057e015e015f80b68057e106e015f86028057e034e015f847b8057e0256015f85c08057e02c6))))
def a3 : List (Nat × Nat) := [(62,0x710202079038018005e010), (86,0x5540e201e405e010), (102,0x5e010007903881940b0038), (111,0x38810103c81c405e010), (116,0x1c407002841200700178088030010), (150,0xe204001fe0ea05702b015209d), (190,0x2bf87101420600110070030010), (199,0x58828412007003000a0038010), (231,0x1c08d5e1c407f82000f2076030808003e019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x421008ac1074022b0419008ac1054022b007d008ac0094022b00a5008ac05dc022b01bb008ac0604022b0425008ac0ed4022b085b008ac0664022b0817008ac006c022b0bab008ac04540257091d0095c04ac02bf00af00afc2af402bf00cd00afc04dc02bf0a2100afc269402bf003f038d404de163601378212804de0052013785d5804de03160137841a804de032e0137842d804de033201378215804de0852013783c1804de0fae01378339804de0fba01378206804de0e5a013783a481e3202570b1b0095c01f4025701810095c2e2c025701150095c247402570bab0095c06dc0257082d0095c157c0257047d0095c10840257041d0095c1064025704150095c0094025700a50095c05dc025701bb0095c065c0257085b0095c0664025707890095c10a40257067f0095c0a640257040f0095c1ee4025704130095c105c0257041b0095c107c0257045b0095c288c025700990095c1e0c0257005d0095c1cec025709730095c1f74025700fd04e5404561636011585d5804561716011580db80456105a011582af8045608fa0115821080456083a0115820c80456082a0115803e80456004a011580528045602ee011580dd804560092011580cb8045610b6011580cc804560f1201158214804560cea0115817980456081e011583dc8045608260115820b8045608360115820f8045608b601158511804560132011583c18045600ba0115839d8045612e6011583ee8045601fa09ca804cc2c6c01330bab004cc01f40133001b004cc157c013306f3004cc216c01330199004cc10a401330b35004cc289c0133007102aa400961636002585c58009602f60025842d8009602b6002580dd8009600fa002580c080096084a002581da80096036a0025837980096032e002580cc80096102e002583c48009608560025821480096124a0025804c80096020200258071800960c520025827380096022a002582848009602be002580b680096032a0025802e800960d6a002580138009606060025833b80096004a012b8207804ae142e012b8209804ae013a012b820b804ae060a012b820d804ae0c0a012b820f804ae13ce012b8088804ae0226012b8283804ae0ad204ba8013c2c6c004f0b8b0013c05dc004f085b0013c056c004f042b0013c0f4c004f04270013c0f44004f046f0013c23dc004f012b0013c2e04004f05650013c058c004f0adf0013c0f34004f06bf0013c0f1c004f07150013c04dc004f03d90013c1164004f03e302534009616360025803e800960302002580dd800961716002580bd80096124a00258212800960852002582158009601320025831480096102e0025808a800960a12002580af8009602da002581da800960202002582738009601c60025842d80096033200258189800960cee002583dd80096081e0025820980096082e0025820d80096083e0025822d80096176e0025822280096004a00278013805be1382074a80b6c2c6c02db085b00b6c054c02db080b00b6c108402db041d00b6c106402db041500b6c2e2c02db017b00b6c056c02db004900b6c065c02db042b00b6c0f4c02db042700b6c1e0c02db080100b6c1e7c02db067700b6c0f3402db03cf00b6c265c02db016300b6c1ad402db035700b6c1bb402db086b00b6c1b4409f1015f858d8057e0376015f85c58057e02f6015f84928057e0132015f82128057e102e015f808a8057e0a12015f81da8057e0202015f82738057e0852015f82158057e0c52015f842d8057e02a6015f84058057e00fa015f80248057e0332015f83c48057e0cea015f83bd8057e05ca015f815a8057e05a2015f82078057e00ba015f83dd8057e0826015f820b8057e0836015f820f8057e08b6015f82228057e14ea015f821b8057e0c0a015f84f38057e0222015f80898057e0a0e015f82b481d2a022b0b1b008ac1094022b0429008ac10ac022b01bb008ac2e2c022b017b008ac2494022b0099008ac18a4022b085b008ac054c022b080b008ac1084022b041d008ac1064022b0415008ac1044022b0177008ac056c022b007d008ac0604022b01b5008ac0124022b0199008ac0f4c022b0427008ac0f44022b046f008ac2284022b040f008ac111c022b0783008ac104c022b005d008ac105c022b041b008ac107c022b045b008ac1bdc022b0445008ac1eec022b0a75008ac10dc022b00ad008ac2474022b0163008ac17dc022b06ed008ac04ac022b0b81008ac198c022b0565008ac1b2c022b03cd008ac1afc022b03c7008ac1c54022b0137008ac0f64022b0459008ac0f8c094d00ad858d802b60be200ad8479817ca01330b1b004cc2e2c01330177004cc05ec0133085b004cc056c0133007d004cc0604013301b5004cc012401330197004cc06dc0133042b004cc0f4c01330427004cc0f440133046f004cc0ba401330401004cc23dc0133012b004cc24e401330b81004cc058c01330565004cc2b7c013306b5004cc0f34013306bf004cc0f1c01330715004cc04dc013303d9004cc1164013303e30253401f61636007d8024801f61716007d8215801f607a6007d8213801f607a2007d840b801f608de007d8056801f600fa0099851e802661206009980c68026610620099847a8026602620099809a802660266009986028026611b60099806f8026612ca00998211802660132011583e78300201330b1b004cc02b40133042b004cc0f4c0133046f004cc109c013303d1004cc01f401330903004cc28f401330049004cc23d401330133004cc236c01330135004cc037c013300af004cc04c401330c05004cc063401330817004cc25940133068b004cc103c01330413004cc105c0133041b004cc1094013303b5004cc048c01330099008ac033401c100df82c38037e110a00df82108037e082200df820e8037e08320414803ec2c6c00fb00ad003ec239400fb0049003ec2e2c00fb0817003ec216c00fb015b003ec054c00fb0177003ec037c00fb0c01003ec01f4022b081b008ac1bf4022b0603008ac22ac022b0775008ac25941709) (ReplayFast.packedGroup 3 0x11580ad804560376011580c080456084a011581da80456036a0115802480456032e011580db80456102e01158416804560abe0115823e8045608420115820e8045608320115820a8045608220115808a805b60256016d8026805b6015e016d85ba805b6019a016d80af805b60cea016d83cf805b60cee016d84cb805b6004e06b480afc2c6c02bf06f300afc065c02bf085b00afc066402bf040f00afc1e0c02bf07dd00afc255c02bf0a2100afc280c02bf000b02b4404ae1636012b842d804ae02b6012b803e804ae0302012b80da804ae0092012b80cb804ae1716012b8056804ae123a012b82fb804ae1272012b801381ad2022b0b1b008ac2e2c022b01b7008ac20b4022b055f008ac11f4022b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11782128045e0852011782158045e0c52011785c58045e08220117829d8045e082a011784078045e08320117829e8045e083a0117808b8108202db0b1b00b6c01f402db085b00b6c066402db042900b6c109402db001b00b6c2eac02db09fd00b6c226c02db010d044f4045616360115803e80456004a01158052804561716011580bb8045610b6) (ReplayFast.packedGroup 0 0x45e1636))))
def a4 : List (Nat × Nat) := [(18,0x155038810103c81c40c002f), (19,0x38810107c02a413e09d), (62,0xe201e405e010), (76,0x1da8d5e5540e202000f207103080bc05201f), (86,0xba41c404e0078038018), (111,0x55507002400c0010), (138,0x155038810103f01e40e202f), (139,0x5d32aa071010007f03c81c40c202f), (149,0x174838810103c80bc03c018), (155,0x17e8aa81c407f0260120071032016005e02c014007c03200e), (175,0x5fa2e895503880fe03881900a002f0140080032011), (182,0x5540e202000fe079038818405e01f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b8213804ae08de012b800a804ae147a012b80c6804ae00fa012b8212804ae076a012b85c5804ae10b6012b80cc804ae0f12012b8214804ae0256015382f38054e17fe015380128054e0abe015383a88054e0052015385e98054e08fa015382108054e083a0153820c8054e082a015382088054e0f06015383388054e00ba0153832b8054e087e015385948054e00de015380388054e0a8a0153838d8054e0e46015382a7818aa02570b1b0095c0124025706750095c103c025704130095c105c0257041b0095c107c0257045b0095c01f40257001b0095c10ac025703d30095c109c0257046f0095c005402570a3d0095c0634025701b50095c1bcc0257085b0095c0664025703d10095c10a4025704250095c2494025702e90095c161c02570a3f0095c10dc0257009d0095c2c34025702bf0095c1dec02570b990095c013c0257056b0095c0b740257006d046e400961716002580db800960496002582f88009610c2002582088009608420025820a80096083a0418800ac2c6c002b007d000ac0604002b0049000ac2e2c002b0817000ac216c002b015b000ac054c002b017b000ac05dc002b00150012c2394004b00250095c206c025706fd0095c1bec025706030095c22640257091d0095c259417090025858d80096002a002580dd8009600fa002580c080096084a002581da80096036a002585c580096102e0025842d8009608560025821480096004a012b8052804ae0256016d80b6805be0202016f8071805be0c52016f8485805be09ce016f80ec805be123a016f80f0805be009a016f8057805be02de01e783938079e091201e784298079e084201e781d68079e083a01e7820c8079e082a01e780f380856081e021583c18085608260215831880856082e021583518085608360215820f808560afe021584e280856023204d880f3c2c6c03cf01d900f3c04ac03cf085b00f3c056c03cf007d00f3c060403cf01b500f3c012403cf019700f3c2e2c03cf079f00f3c19dc03cf099700f3c009c0d6901e185e780786004e05f880ecc2c6c03b301bb00ecc109403b303b500ecc205c03b3012b00ecc05b403b3010100ecc139c03b3002500ecc242c03b3042900ecc10ac03b3062900ecc038c03b3007d00ecc029403b3001500ecc012403b3085b00ecc19d403b3068100ecc103c03b308f300ecc104c03b3041700ecc106c03b3041f00ecc06cc03b3004d00ecc02bc03b3016f00ecc1c9c03b3048900ecc214c03b3042100ecc0eb403b3041d00ecc106403b3041500ecc1e0c03b3063100ecc1a8c03b3057f00ecc271403b30119026c406ce0a4e01b3811881b3a02db0b1b00b6c005402db0b8b00b6c05dc02db085b00b6c056c02db007d00b6c060402db01b500b6c012402db019700b6c1a4402db068700b6c24e402db0027035a404ae1636012b8012804ae0376012b803e804ae0de6012b842d804ae0332012b8215804ae0852012b8212804ae0036012b85d5804ae0256016d8071805b60172016d844d805b60b52016d8086805b60106054a8095c2c6c02570bab0095c01f40257001b0095c0094025700150095c2e2c025701770095c06ec025701810095c1094025703b50095c0124025706f30095c06dc0257085b0095c0664025708170095c1a440257082d0095c24740257067b0095c02bc02570b750095c0334025708530095c17ac025707b90095c203c025706e50095c21c402570b250095c1b3c0257041f0095c10340257041b0095c105c025704130095c103c025708490095c2324025706730095c1bc40257056f0095c1e540257079b0095c193402570071034e4009616360025800a800961716002580bb8009602f60025842d8009602a6002580dd80096036a002580248009608560025821480096084a0025840580096124a0025833c80096084200258342800960c520025820e800960d060025820c80096004e0025820a800960822099e800ac2c6c002b085b000ac054c002b015b000ac06ec002b007d000ac0604002b0049000ac2e2c002b0817000ac1094002b0025000ac206c002b06af000ac006c002b0115000ac22ac002b00150095c242c025709650095c04ac02db091d00b6c0a4402db067f00b6c1eec02db040f00b6c10d402db041300b6c105c02db041b00b6c107c02db096100b6c043413ed012b858d804ae0092012b803e804ae004a012b808a804ae084a012b840b804ae002a012b8485804ae10b6012b80ad804ae1036012b800d804ae02a6012b8357804ae0376012b833a804ae05d6012b8207804ae0f76012b8209804ae086a012b820b804ae0836012b820f804ae12c2012b8086827da002b0b1b000ac0094002b0049000ac01f4002b0115000ac22ac002b085b000ac056c002b081b000ac006c002b0b8b000ac05dc002b0153000ac06ec002b0181000ac06dc002b0199000ac205c002b082d000ac0bbc002b075b000ac2474002b0295000ac00540257098d0095c1c6c025700410095c01a413210015858d8005610b6001580a9800561716001580db80056105a001583ac80056083e0015820d80056082e001582098005602ee001580c08005600920015817780056123a0015814a80056022a001584558005602b60015840d80056084a001581b5800560fae001580a4800560ec20015849780056169e0015800a80e12022b0b1b008ac216c022b015b008ac206c022b0b8b008ac05ec022b0153008ac0604022b0819008ac0b8c022b0047008ac247405110025858d8009610b6002580ad8009603760025803e80096009200258379800961716002580cc8009608560025821480096084a0025801280456014a0115808a804ae0202012b8314804ae02da012b808b804ae025601b38026806ce015e01b3850b806ce0b7e01b383eb806ce082601b3820b806ce083601b380b7806ce084201b38220806ce083a01b3820c806ce082a01b383c1806ce0cea01b3850f819da02df0b1b00b7c109402df081700b7c242c02df0b8b00b7c05ec02df01bb00b7c155c1435) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x910047c0eec011d0099858d8026602560099809180266034200998024802660cea009982078026608260099820b8026608360099820f8026600fa0099800d80266035e009982158026607a6009982138026608de0099800a80266147a009980c68026603020099821280266076a009980cb8026617160099842d8026603320099840b802660322009980278026601a60099804c8054e09520153842a8054e0846015380b88054e171e015380398054e109a015384b08054e14ae0153802d8054e0fee07368039c01f400e700a50039c2e6c00e7007305c8404ae1636012b8024804ae0cea012b8207804ae0826012b820b804ae0836012b820f804ae08b6012b841a804ae035e012b8215804ae07a6) (ReplayFast.packedGroup 2 0x11f0b1b0047c01f4011f00a50047c048c011f01a10047c006c011f042b0047c0f4c011f04270047c11bc011f00150047c28f4011f018d0047c06d4011f0b8b0047c10a4011f04250047c1084011f09b50047c1f6c011f05350047c0394011f00b70047c2b0c011f0a290047c1644011f))))
def a5 : List (Nat × Nat) := [(10,0xe204040f202f), (18,0x71013809803f0180038018), (57,0x1dace066870e201e40e206603080bc05201f), (71,0x6890e205801fe079038818405e01f), (76,0x5540e202700fc07903880bc05201f), (138,0x3881010380180038011), (149,0x5540e202700fc079038818005e01f), (217,0x55504e0260038018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x691009bc1f7c026f040f009bc1e5c026f0171009bc0614026f0413009bc105c026f041b009bc107c026f00d5009bc04dc02df016d00b7c203c02df016f00ecc108403b3041d00ecc106403b30a4900ecc105403b306cf00ecc21c40f05016f8024805be10f2016f8048814f202db053b00b6c08d402db067100b6c10fc0d9d0137858d804de0246013780d7804de002a0137803e804de0302013780cb804de10b6013780c8804de00e6013785c7812a201ab047d006ac158401ab0421006ac1b3c01ab041d0524401ce00e6055e804cc2c6c01330061004cc01f40133001b004cc06bc0133042b004cc0f4c01330427004cc11bc01330015004cc28f40133018d004cc0124013306f3004cc065c01330b8b004cc216c01330199004cc1e8c01330429004cc10940133008f004cc04d401330133004cc1e6401330679004cc161c013305f5004cc035401330171004cc00a401330825004cc0264026f0683009bc203c026f012d009bc1b54026f03db009bc0f74026f01a9009bc0174026f0b0d009bc1c94026f0771009bc2bf4026f09a9009bc194408d50099858d802660856009981e980266084e0099823780266002a0099851e80266031a0099803e8026610b6009980cc80266084a009980278026600020099838f802661066049c8047c2e2c011f01b70047c1a44011f08610047c1084011f041d0047c1064011f04150047c1044011f099f0047c2ffc13390061858d8018600fa0061800d801860856006181e980186084e0061823780186002a0061851e80186031a006180c080186084a006181da80186036a0061842d8018603320061840b801860132006180998018602da0061809180186014a006183a38018600c2008f8047804de015e01378066804de07ea0137826a804de033e013780ce804de01fa01378211804de0abe0137823e804de08420137820e804de08320137820a804de026e016f8070805be169a016f820d8105a01fb0b1b007ec2e2c01fb046f007ec10ac01fb0171007ec13d401fb06ad007ec1dbc01fb0491007ec217c01fb03e503d94023e1636008f80b68023e00c2008f803e8023e014a008f80918023e0856008f81e98023e084e008f82378023e002a008f851e8023e0132008f80998023e0036008f80248023e032e008f85c58023e10b6008f80cc8023e0f12008f82148023e0dc2008f82078023e011e00fd8209803f6084600fd8131803f6053200fd820b803f6101e00fd820d803f604da00fd820f803f600ba00fd839d803f60fba00fd85b9803f601fa09ca8030c2c6c00c3007d0030c029400c301230030c006c00c3042b0030c0f4c00c304270030c11bc00c300150030c28f400c3018d0030c1bcc00c3085b0030c066400c308170030c10a400c304250030c013c00c300d30030c04ac00c305cf0030c158c00c305850030c2e8c00c300330030c018402df0b11041c405b61636016d8215805b607a6016d8213805b608de016d800a805b6147a016d804c805b6026a016d80c6805b600fa016d80da805b61716016d8492805b602da016f80b78076603b201e1858080786068e01e182af80786101e01e182228078606ce01e1822d8078616a201e1820f807860836041680ecc2c6c03b3016d00ecc10ac03b303d300ecc109c03b3046f00ecc005403b30a3d00ecc04cc03b3013500ecc063403b3007d00ecc1bcc03b3019700ecc2e2c03b3085b00ecc066403b3042900ecc05c403b3082500ecc076403c3041b00f0c105c03c3041300f0c1df403c3052f00f0c065403c30b0d00f0c2c1c03c3012d00f0c219403c303db043f40766163601d9821280766005201d982c380766084201d9820e80766083201d9803e80766003601d980c580766085601d981e980766084e01d9823780766002a01d9851e80766031a01d985c58076610b601d980cc80766085201d9820f8076608b601d9837b80766165e01d98222807660f7601d983a580766034601d9839280766088201d9807280766174201d983a48248202df0b1b00b7c10ac02df03d300b7c109c02df046f00b7c005402df0a3d00b7c04d402df058700b7c108402df041d00b7c106402df041500b7c04cc02df018d00b7c01f402df004900b7c065c02df0b8b00b7c216c02df019900b7c10a402df06e100b7c0a3c02df025d00b7c1e0c02df080f00b7c04b402df0b0d00b7c0f7402df0771013f405b61636016d8215805b607a6016d8213805b608de016d800a805b6147a016d809a805b6124a016d806a805b60266016d80d7805b6031a016d803e805b60302016d8212805b6076a016d80cb805b61716016d842d805b60332016d80c8805b6009e016d8254805b6132e016d8095805b602a6016d813f805b60002016d852e805b61066049c80a9c02740ad5012b858d804ae10b6012b80cc804ae084a012b802a804ae00da012b83fb81cda01330b1b004cc10ac013303d3004cc109c0133046f004cc005401330a3d004cc06340133007d004cc012401330197004cc2e2c0133085b004cc066401330429004cc19d40133040f004cc104c01330417004cc106c0133041f004cc116c0133012b004cc048c013300a5004cc026402a7008f00a9c108c02a702f300a9c0aec02a7055f00a9c1d4402a7080f00a9c288c02a702c500a9c25cc02a7045d00a9c03f402a707dd04e54023e1636008f842d8023e0332008f82158023e07a6008f82138023e08de008f800a8023e147a008f80c68023e00fa008f80528023e0e8e008f82078023e0826008f820b8023e0836008f800d8023e084a008f81da8023e0de6008f85c58023e0f12008f82148023e011e0153820e8054e08320153820a8054e0f060153802e8054e161a015380488054e086e015383ed8054e09ee015382208054e0362015380728054e016e015385128054e0e8608e88048c2c6c0123007d0048c0294012301230048c216c012301990048c1e24012304290048c01740123073b0048c06bc012304250048c11f4012305930048c2aa4012309790048c03f41301) (ReplayFast.packedGroup 4 0xb5858d802d6084a00b581da802d6102e00b58091802d6015e00b58429802d60f7600b58066802d6091200b5803e802d6003600b58215802d607a600b58213802d608de00b5800a802d6147a00b580c6802d610b600b580cc802d6085200b58233802d6157200b58236802d600c600b5854e802d600de00b58038802d60e5a00b58303802d6124200b582b8802d609fe00b5834e802d6016a045280b7c2c6c02df0b8b00b7c1e5c02df007300b7c10ac02df03d300b7c109c02df046f00b7c005402df0a3d00b7c04dc02df013300b7c018402df018d00b7c01f402df019700b7c216c02df019900b7c10a402df06d900b7c203c02df012d00b7c0f7402df077100b7c22bc02df0b0d00b7c14f402df023300b7c19c402df043d0367401ce163600738215801ce07a600738213801ce08de0073800a801ce147a0073809b801ce02660073803e801ce013200738052801ce024600738030801ce035e007380c6801ce030200738212801ce076a00738024801ce0de6007380cb801ce17160073842d801ce0332007380c8801ce01a6007385ba801ce0952007385a7801ce146e0073833d801ce0826007380b8801ce082e007385c7801ce083600738039805be01aa041e809bc2c6c026f0099009bc0684026f0061009bc01f4026f001b009bc062c026f042b009bc0f4c026f0427009bc11bc026f0015009bc28f4026f0049009bc2e2c026f085b009bc19d4026f))
def a6 : List (Nat × Nat) := [(48,0x155038807e03c81c405e01f), (57,0x7100fc07903880bc05201f), (71,0xaaa1c404e01f80c001c), (72,0x35887100f207103080bc05a00e), (76,0x7100fc079038818005e01f), (90,0x7030e201e40e2061017808803e019), (106,0x1c08d5e5550508088038018), (126,0x38810007f83e01bc0dc), (149,0x155038811103400bc052011), (155,0x71013807e03c81c405e01f), (169,0x2aa04400e204d01780a4040011), (182,0xaaa0a804e00a004401c), (183,0xe203fc0fc07903880bc03e018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e3005ac058c016b09e7005ac29cc016b0111005ac044c016b08cf005ac141c0ad10099858d8026600c2009980d7802660092009985c580266084e009981e88026608de0099804c802d60d0200b58525802d616ce00b584cf802d6084200b58208802d6083a00b5820c8105201330b1b004cc01cc0133011d004cc1094013303b5004cc205c01330101004cc139c01330061004cc01240133042b004cc0f4c01330427004cc11bc01330015004cc28f4013304f3004cc142401330429004cc18a4013300e3004cc1b7c0133040f004cc104c01330417004cc106c0133041f004cc116c0133007d004cc1bcc01330b8b004cc216c01330199004cc1e2401330099005ac1bdc016b0445005ac0ad4016b077b005ac0b44016b07bb005ac0174016b0a75005ac0b5c016b0605005ac279c016b0111005ac044c016b0507005ac15a409750099858d8026600c200998024802660856009981e980266084e0099823780266002a0099851e8026609e60099821280266102e00998039802660a1200998214802660c520099808e802660372009980d780266031a0099803e80266036a00998379802661716009980db8026610b6009980cc8026607a2009983c48026614760099814d802660be60099814f80266101e0099820880266053a0099820a8026600ba0099850b8026608320099804e80266083a00998150802660842009983028026614fe0099855a802660a0e05688039c2c6c00e700610039c10ac00e703d30039c109c00e7046f0039c005400e70a3d0039c063400e7007d0039c065c00e70b8b0039c216c00e701990039c10a400e70073004cc0264016b0131005ac04d4016b02fb005ac0c5c016b080f005ac04b4016b0171005ac0bfc016b03db005ac0f74016b0825005ac1dc4016b0725005ac0c14016b030b005ac007c16090099858d8026600e600998030802660092009985c580266084e009981e88026608de0099804780266013200b58153802d6149602e8804cc2c6c01330061004cc01240133042b004cc0f4c01330427004cc11bc01330015004cc28f4013304f3004cc1b7c0133018d004cc01f4013306f3004cc2e2c013301b7004cc216c01330199004cc0f4401330429004cc218401330421004cc107401330419004cc105401330411004cc1e0c013305f3004cc292c01330bf5004cc0b5c0133009d004cc2c1401330011004cc005c14050073858d801ce00c200738024801ce0856007381e9801ce084e00738237801ce002a0073851e801ce09e6007380d7801ce031a0073803e801ce0302007380cb801ce17160073842d801ce033200738212801ce032200738027801ce01a600738000801ce09520073824e801ce00aa007380398026602620099809a80266132e009983428026602a603048039c2c6c00e7085b0039c066400e704250039c013c00e700610039c012400e7042b0039c0f4c00e704270039c11bc00e700150039c28f400e704f30039c01f400e700010039c034c00e7049d0039c015400e701af0039c060400e701970039c064400e704a90039c063400e70b7b0039c2e2c00e703d10039c023c00e701530039c01cc013302a7004cc292c05d10073858d801ce0856007381e9801ce084e00738237801ce147a00738279801ce030a007385c5801ce116e007385f280a8a00c30b1b0030c10ac00c303d30030c109c00c3046f0030c005400c30a3d0030c063400c3007d0030c1bcc00c3085b0030c066400c304290030c109400c3001b0030c018400e700e30039c047400e70073004cc2494013300b9004cc226c013305a9004cc04340133008302a5401ce163600738212801ce085200738215801ce00c200738314801ce023a00738071801ce0202007380dc801ce00fa0073800d801ce07a600738213801ce08de0073800a801ce147a007380c6801ce076a007380da801ce0092007385c5801ce10b6007380cc801ce102e007382f3801ce0bca0073833a801ce00e60099801480266145a00998396802660bb6009983a4802660842009980298026612420099820e8026608ea009981cf8026608320099820a802660822009983c1802660ce20099843880266087e06ce8039c2c6c00e700e30039c012400e706f30039c2e2c00e7085b0039c066400e704290039c17c400e7023f0039c104400e7080f0039c105400e702410039c106400e7005d0039c107400e704bb0039c2a4c08410061858d8018600fa0061800d801860856006181e980186084e0061823780186002a0061851e80186031a0061821280186076a006183798018617160061842d8018603320061840b8018600c20073804c801ce02460073809b801ce026600738039802d6016a00e18211803860cf600e182f580386015e00e1840780386019a00e18429803860dca00e183dc8038610e200e18070805be0d9e016f820d805be081a016f820b805be0826016f8207805be1092016f8464805be0ce6016f8378805be0ade016f83ca805be0f36016f8326805be00e2069c805ac2c6c016b0073005ac04dc016b0099005ac048c016b0061005ac06bc016b042b005ac0f4c016b0427005ac11bc016b0015005ac28f4016b018d005ac01f4016b0181005ac1094016b03b5005ac1bcc016b0197005ac2e2c016b0817005ac216c016b0797005ac05c4016b0825005ac05bc016b0029005ac02bc016b0489005ac0334016b0853005ac02d4039f01cf00f0c12a403c3012d00f0c0f6c03c303dd00f0c06a403c3072500f0c1dc403c301d900f0c106c03c3041700f0c104c03c3040f00f0c1df403c3084900f0c232403c308cd00f0c21c408a901d9823e80766034201d9820f80766086e01d982208076613f201d9806181852039f0b1b00e7c11f4039f01a100e7c10ac039f03d300e7c109c039f046f00e7c0054039f0a3d00e7c0634039f007d00e7c2e2c039f085b00e7c0664039f019500e7c265c039f07d700e7c104c039f041700e7c106c039f041f00e7c073c03b3043700ecc27e403b300c300ecc03240e89) (ReplayFast.packedGroup 3 0x9980c88026601a6009985ba8026609520099842a802660d120099820880266082a0099820c80266083a00998210802661576009984ed802660a6a009985ce802660fb6009980958026613d205328039c2c6c00e7042b0039c0f4c00e704270039c11bc00e700150039c28f400e700490039c018400e706df0039c103c00e704130039c105c00e7041b0039c107c00e7045b0039c06bc00e7007d0039c109400e703b50039c1bcc00e70b8b0039c216c00e701990039c205c00e707890039c10a400e70073004cc04040133011d004cc18a4013304e7004cc0264016b0131005ac04d4016b02fb005ac0c4c016b0445005ac1a14016b080f005ac1eec016b02ff005ac0174016b0a75005ac0c14016b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9981e980266084e0099823780266002a0099851e80266031a009980c080266084a009981da80266036a0099802480266032e009985c58026610b6009980cc80266102e) (ReplayFast.packedGroup 0 0x99858d8026600fa0099803980266014a009980918026600c2009980d7802660856))))
def a7 : List (Nat × Nat) := [(48,0x1c403c81c405e01f), (57,0x1c403c81c40c002f), (76,0x1c403c81c405e029), (236,0x3811a1c19c0cc04001e40c203e010007c02c011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b00b1c043412c100b1858d802c6085600b181e9802c6084e00b18237802c6002a00b1851e802c6009200b1804c802c60dc200b18207802c6082600b1820b802c6083600b1820f802c610b600b185c5802c6036e00b18030802c6033200b18070802c6034200b18531802c6084200b1820e802c6083200b1820a802c600fa00b18483802c6089200b180a6802c6031a00b18212802c6174a00b183a3802c602c600b18058805a602d2016f816c805be13d2016f801f805be00aa016f8036805be14d2016f801581cda02d30b1b00b4c10ac02d30b8b00b4c05c402d3085b00b4c053402d303d300b4c109c02d3046f00b4c28f402d3018d00b4c1f6c02d3016900b7c0b7c02df049100b7c02dc02df019d01fb4058e1636016382158058e1716016380b88058e10b6016380a68058e0d5e016380d08058e07a6016382138058e08de0163851e8058e031a016384fc8058e05b2016383ed8058e02d20163816f8058e09220163805b8058e033a03fa8070c2c6c01c3007d0070c241c01c300610070c10ac01c303d30070c109c01c3046f0070c005401c30a3d0070c063401c300490070c216c01c300e100b1c058c02df013100b7c2d4c02df02ff00b7c053406210163858d8058e0856016381e98058e084e016382378058e147a0163836f8058e081e016382098058e082e0163820d8058e083e016380c68058e07a20163842d8058e02be016380a68058e057e0163851d80a7202bf0b1b00afc1ffc054900e1858d8038600fa00e184838038600c200e182158038607a600e182138038608de00e1800a80386147a00e180c68038610b600e180398038616a600e1809980386013200e1814480386029a0266804cc2c6c0133042b004cc0f4c01330427004cc11bc01330015004cc28f40133018d004cc01f401330425004cc0ed40133085b004cc066401330a5d004cc20cc013309ad004cc01040133006f03a2401ce163600738030801ce00fa00738024801ce17160073842d801ce084a007380398026602020099838f802660122009980a680266057e009982f38090201230b1b0048c2e2c012302e30048c179c048d0073858d801ce0cea007385c5801ce036e0073842d801ce0eaa00738210801ce083a0073820c801ce082a00738224801ce029a00738177801ce116e02e28030c2c6c00c3042b0030c0f4c00c304270030c11bc00c300150030c28f400c3018d0030c01f400c304250030c0ed400c300490030c2e2c00c308170030c018400e706df0039c103c00e704130039c105c00e7041b0039c107c00e700730048c048c012300a50048c0264012300910070c040401c300e30070c242c01c304e70070c038402bf015f00b1c04c402c7013300b1c1be402c705f900b1c203c02c700af00b1c1c9c02c7068f00b1c122402c7085300b1c0eb402c7063100b1c1a8c02c709c500b1c15fc02c70119026c4057e1636015f80708057e00e6015f80918057e084a015f81da8057e102e015f80488057e0202015f82738057e1216015f80718057e0132015f803e8057e014a015f82158057e07a6015f82138057e08de015f800a8057e147a015f80248057e00c2015f836f8057e081e015f82098057e082e015f820d8057e083e015f80c68057e1716015f83408057e11e6015f80d98057e015e015f83938057e0912015f84298057e075a015f808b8057e101e015f809b8057e0c62015f83518057e138a015f82bf8057e023204d8809bc2c6c026f0237009bc14f4026f02ab009bc213c0d9d01178154805b201c30b1b0070c01cc01c301230070c109401c303b50070c205c01c300910070c040401c304e70070c242c01c301b90070c026401c3007d0070c029401c301a10070c10ac01c303d30070c109c01c3046f0070c005401c30a3d0070c012401c300610070c1b7c01c3018d0070c045c01c306890070c057c01c304150070c106401c3041d0070c108401c30557050d4024616360091804c8024600fa0091803980246014a00918091802460342009182158024607a6009182138024608de0091800a80246147a009180248024600c20091836f80246081e0091820980246082e0091820d80246031a009180cb8024617160091842d8024603320091840b8024608520091821280246012200e18070804de026201378099804de0d0e0137837c804de0bf2013780b8804de101e01378096804de015e01378412804de0d1e013781ed804de016a0137802e804de15360137843f804de0192013784cc8110201c30b1b0070c029401c301230070c10ac01c303d30070c109c01c3046f0070c28f401c3018d0070c109401c303b50070c2e2c01c308170070c1e2401c306910070c1a0401c307970070c23cc01c30bf50070c05b401c301b30070c22c401c3080f0070c02bc01c300b50070c02fc01c300c70070c20bc01c305710070c252401c306cf0070c14f4109d0091858d8024600fa0091803980246014a009180918024600c2009182158024607a6009182138024608de0091800a80246147a009180c6802460092009183798024610b6009180cc80246102e0091821480246084a00918048803860d1200e180578038601c20137805a804de017e01378064804de0c6e013782bd804de0b960137803b804de00f204048070c2c6c01c308170070c109401c303b50070c01cc01c301230070c018401c3042b0070c0f4c01c304270070c11bc01c300150070c28f401c300490070c024401c306890070c02bc01c300cd0070c026401c3007d0070c029401c306df0070c063401c304230070c057c01c3055f0070c105401c3047d0070c106401c30421020e402d6163600b58091802d6085600b581e9802d6084e00b58237802d6147a00b580c6802d6036a00b581fa802d609aa00b580cf802d6033a00fc8048c2c6c012300990048c01f4012300730048c0294012301230048c2e2c012304110048c14ec012304150048c203c012304190048c14f40123041d0048c10840123047d0048c0244016b0bbb005ac002c0ad1) (ReplayFast.packedGroup 3 0x8510058c1b9c016306c90058c2e9411750099858d802661716009980db8026600c20099842d80266033200998070802660342009985318026608420099820e8026608320099820a8026600fa00998483802660856009981e980266084e0099823780266002a0099851e80266031a0099802480266084a0099804c802c60dc200b18207802c6089200b18209802c6029a00b1820b802c60d5e00b1820d802c6083e00b183f4802c60eb200b180b1802c6174a00b18058805a60e8e01698099805a6132e01698140805a613d2016984fc805a6007e0169802a805a600da01698534805a60056073680b1c2c6c02c7007d00b1c006c02c701b500b1c205c02c7042500b1c293c02c7042300b1c27dc02c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x425003fc013c00ff0907003fc038400ff01a1003fc298c00ff0421003fc107400ff0419003fc105400ff0411003fc026400ff06df003fc1a2400ff084f003fc103c00ff0449003fc02bc00ff0001003fc104c00ff014d003fc189400ff0417003fc172c00ff041b003fc299c00ff062b003fc107c00ff0057003fc01fc016307590058c1eb40163) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x42b003fc0f4c00ff0427003fc11bc00ff0015003fc28f400ff018d003fc01f400ff01b5003fc012400ff06f3003fc2e2c00ff01b7003fc216c00ff0199003fc10a400ff) (ReplayFast.packedGroup 0 0x3fc2c6c00ff0835003fc018400ff))))))
def a8 : List (Nat × Nat) := [(48,0xe201e40e202f), (57,0xe202700f206001780b005201f), (63,0x5540e201e405e029), (72,0x7101e009c0380180038018), (90,0x1c40b004001fe07903881840b0050), (139,0x555054027005001c), (155,0x15541580a104e00b003c01c), (175,0x6af0e203c0138070030008003c01c), (177,0xed67403811abc3880fe03c818405e01f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d004ac0604012b0197004ac216c012b042b004ac0f4c012b0427004ac11bc012b0015004ac28f4012b018d004ac0184012b007f004ac014c012b001b004ac01c4012b0133004ac0264012b04a9004ac1bcc012b0b8b004ac0664012b0171004ac04b4012b0825004ac0f6c012b03dd004ac21fc012b0771004ac0424012b052d004ac14c4012b00950502404261636010985c580426002a010982158042600e2010980cb8042600fa010981e980426084e0109823780426147a010980c68042600c20109803f8042600a60109800d8042602660109804c8042603020109842d804260952010980968042607ba010983b88042602e2010984128042607b60109843f80426020e010980588042603320109822d8042611c20109850a8042614a20109805b80e02020f0b1b0083c02c4020f007d0083c0604020f01970083c216c020f042b0083c0f4c020f04270083c11bc020f00150083c28f4020f018d0083c0184020f007f0083c014c020f001b0083c01c4020f01330083c0264020f04a90083c1abc020f00490083c2e2c020f01990083c1b84020f04770083c0a44020f040f0083c238c020f07bb0083c104c020f085d0083c10d4020f04170083c106c020f041f0083c116c020f01630083c2944020f012d0083c0a04020f03dd03b8402c6163600b1803e802c6030200b180cb802c610b600b18215802c607a600b18213802c608de00b1800a802c6147a00b180c6802c600c200b1803f802c600a600b1800d802c600e200b18099802c6013200b18254802c60b3a00b18210802c6083a00b1820c802c6082a00b180c5802c60de600b185c5802c6033200b1840b802c6084a00b183c1802c604d200b183b1802c612ca00b181b5802c602e200b18096802c6104a00b181ed802c607ba00b1843f802c60ee200b181af802c606b200b182b9802c6007e0614804cc2c6c0133059d004cc10840133041d004cc106401330415004cc062c01330181004cc2e2c0133085b004cc066401330425004cc065401330149004cc265c01330783004cc097c0133060b004cc0ce4013300af004cc10340133009b004cc15d40133002f004cc00fc0133071b03c6401c616360071803e801c60036007180c5801c600a6007180d0801c600fe0071841a801c600c200718215801c607a600718213801c608de0071800a801c6147a00718024801c617160071842d801c6033200718214801c60cea0071804c801c60fbe007180c2801c600e200b180a8802c60f9e00b18292802c6057600b1802e802c6166200b1808f802c6017200b1820e802c60b5200b18210802c601ce0bcc8038c2c6c00e300490038c19d400e3040f0038c104c00e304170038c106c00e3041f0038c116c00e3085b0038c018400e3007f0038c026400e3007d0038c006c00e300530038c10ac00e303d30038c109c00e3046f0038c005400e30a3d0038c063400e304250038c0ed400e30b8b0038c066400e304290038c1abc00e3059d0038c0b0400e308e10038c1d6400e30a510038c058c00e304370038c1f6c00e304f70038c0b7c00e301b10038c02dc00e30a250038c1d3c00e300690038c01c412e50053858d8014e00fe005380308014e0856005381e98014e084e005382378014e002a0053851e8014e031a0053803e8014e00920053842d8014e00a600b1836f802c6081e00b18209802c6082e00b1820d802c6083e00b180588041e0262010785a98041e0622010780a880bea01630b1b0058c2e2c016304270058c0f440163085b0058c11bc0163015f0058c05440163029b0058c292c05690053858d8014e00fe0053841a8014e00c2005382158014e07a6005382138014e08de0053800a8014e147a005380c68014e00fa005382128014e076a005383798014e17160053842d8014e0332005383c48014e0852005380c58014e0036005380588014e16a6005380998014e0b0e005382108014e083a0053820c8014e082a005380838014e02a2005383e78014e12b20053845c8014e088e0053812e8014e068e0053820b8014e00ba005383b18014e0ce6005380808014e0b4e0053820d8014e0cae005382068014e0bb60053820f8014e00a6010985978042612d60109823a804260a26010980348042600120109836080426075204d08083c2c6c020f085b0083c0184020f007f0083c10ac020f03d30083c109c020f046f0083c0054020f0a3d0083c0634020f007d0083c02c4020f0b530083c0384020f01330083c006c020f04250083c0ed4020f06f30083c0664020f07a30083c1e24020f04290083c1abc020f07090083c0a24020f03630083c1114020f00290083c0174020f098d0083c1c6c020f072d0083c0024020f00330083c1404020f00690083c0204020f04630083c0efc020f04d10083c0ea40a7d00e1858d80386029a00e180a480d0201630b1b0058c01f40163001b0058c01fc016308350058c01840163042b0058c0f4c016304270058c11bc016300150058c28f40163018d0058c1094016303b50058c06d4016300490058c1bcc01630b8b0058c216c016301990058c205c016307890058c10a4016306750058c0264016300b10070c054401c307cf0070c14ec01c304470070c0ad401c305250070c0aec01c306710070c105401c305e70070c017401c30b2b0070c040401c3043f0070c106401c300290070c176c01c3041d0070c195c01c300530070c108401c3096b0070c11d401c30a2d0070c022c01c307430070c00cc01c301070204402c6163600b1842d802c6009200b18030802c600fe00b1804c802c60cea00b18207802c6082600b1820b802c6083600b1820f802c608b600b1823c802c611c600b1803e802c6003600b18215802c607a600b18213802c608de00b1800a802c6147a00b180c6802c6033200b1840b802c6085200b18212802c60d5e00b18160802c605c600b18048802c610ba00b18470802c6142a00b18014802c617fe00b182c0802c60ebe00b18329802c602120748804cc2c6c0133014d004cc0524056d) (ReplayFast.packedGroup 4 0xe30b1b0038c014c00e301a10038c01fc00e3042b0038c0f4c00e304270038c11bc00e300150038c28f400e3018d0038c01f400e304250038c0ed400e306f30038c2e2c00e3085b0038c066400e308170038c1e2400e304290038c01c4012b0133004ac02540133014d004cc0544013307cf004cc256401330417004cc106c0133041f004cc116c013300990058c0174016300b10073c00a401cf09650073c2cbc01cf06570073c108c01cf09bd0073c1d4401cf04750073c25cc01cf0069038d402c6163600b18214802c6085600b181e9802c6084e00b18237802c6002a00b1851e802c6031a00b1803f802c600a600b18038802c6026600b1842d802c6012a00b180a6802c602a200b185c5802c60f9e00b1804c802c600ba00b1803e802c6003600b1841a802c6009200b180cc802c604c600b18598802c6023e00b1805c802c6083a00b182d4802c6084200b1807382f3201330b1b004cc205c01330255004cc2594064d0095858d8025600fa0095800d8025600a600958030802560856009581e980256084e0095823780256002a0095851e80256031a0095842d8025603320095840b802560f120095821480256084a009580588025600ba009580838025612ca0095805780256012a00998301802660ada009984c6802660e360099800480266008200998034802660c26009981d581342012b0b1b004ac02c4012b))
def a9 : List (Nat × Nat) := [(41,0x5540e201e40c002f), (56,0x5540e201e405e01f), (112,0x1c00b105681c00c0028)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x687003fc1a3c00ff05f9003fc000400ff011f003fc187400ff00570532401d61636007585c5801d6009200758215801d607a600758213801d608de0075800a801d6147a00758030801d6003e00758016801d600e6007583e7801d610b6007580a8801d6029a00758029801d6031a0075803e801d6033200758212801d60d020075809b801d6022e00758348801d611e6007581d1801d6165600758000801d6023e0075841d801d600ae0a648039c2c6c00e706fd0039c04c40dfd002d858d800b600a6002d800f800b60856002d81e9800b6084e002d8237800b6002a002d851e800b6031a002d85c5800b6102e002d842d800b600ea002d80a8800b60f9e002d8016801ce12ca00738039817aa005b0b1b0016c2e2c005b00750016c1f3c005b085b0016c0544005b042b0016c0f4c005b04270016c11bc005b00150016c28f4005b002d003fc04cc00ff007d003fc006c00ff0053003fc007c00ff0061003fc063400ff06f3003fc066400ff0429003fc109400ff067b003fc1b6400ff0b87003fc02e400ff004f003fc1c4400ff0a35003fc021c12690075858d801d60856007581e9801d6084e00758237801d6002a0075851e801d6005a00758099801d600fa0075800d801d600a60075800f801d611ca00758030801d6031a007580cb801d617160075842d801d603320075840b801d60f1200758214801d6084a007585c2801d612ca00758057801d60c06007583cb801d600e6007585e3801d6101e00758096801d607ba0075803a801fe0ee2007f802e801fe0d1a007f804d801fe0cce007f84d5801fe005e007f81d58184a00eb0b1b003ac167400eb0421003ac107400eb0419003ac105400eb0783003ac19cc00eb023d003ac10340d9d0073858d801ce00a600738057801ce084a00738014801ce0856007381e9801ce084e00738237801ce002a0073851e801ce031a0073803e801ce10b6007380cc801ce009e00738000801ce0e3e0073828e801ce0c4a0073802081d12005b0b1b0016c01f4005b001b0016c062c005b00530016c0684005b001f0016c0184005b042b0016c0f4c005b04270016c11bc005b00150016c28f4005b018d0016c1094005b03b50016c0124005b0b8b0016c216c005b01990016c205c005b06750016c1bf4005b07df0016c103c005b01510016c1f3c005b01850016c104c005b01170016c1a44005b04170016c013c005b0a6b0016c0404005b011f0016c242c005b041b0016c176c005b04210016c107c005b03970016c00b400e7041d0039c1b3c00e70a490039c0e8400e705df0039c1e3c0a350053858d8014e003e005380308014e0856005381e98014e084e005382378014e002a0053851e8014e031a0053803e8014e009200538029801ce00e200738098801ce16a606848038c2c6c00e30b8b0038c109c00e303d10038c11bc00e306810038c292c00e305870038c267c00e304210038c104400e3041d0038c106408290053858d8014e10b6005380248014e00fa005382158014e07a6005382138014e08de0053800a8014e147a005380c68014e00c20053800f8014e00a6007180a6801c600e2007385a9801ce026600738258801ce0daa00738596817d200e30b1b0038c01f400e3001b0038c216c00e300490038c10ac00e303d30038c109c00e3046f0038c005400e30a3d0038c063400e300610038c007c00e300530038c054400e306f30038c2e2c00e303d10038c10a400e304250038c045c00e300730038c017400e30b2d0038c294c00e301b30038c01d400e305e70038c1f9400e30a3f016b4014e0dfa005385a981bea003f0b1b000fc0184003f042b000fc0f4c003f0427000fc11bc003f0015000fc28f4003f007d000fc06d4003f0049000fc2e2c003f01b7000fc216c003f0199000fc205c003f007f000fc014c003f01a1000fc01c4003f06df000fc007c012b014d004ac0544012b053b004ac111c012b0525004ac1a24012b0415004ac1064012b041d004ac1084012b047d004ac1d54012b0779004ac27bc13d9001f858d8007e0856001f81e98007e084e001f82378007e002a001f851e8007e0092001f80388007e0dbe001f82078007e0826001f820b8007e0836001f820f8007e00a6001f803f8007e00c2001f803e8007e036a001f842d8007e0332001f840b8007e0d5e001f82ce8007e11c2001f83ac8007e0842001f820e8007e0832001f820a8007e0822001f83c18007e0d12001f804a8007e0262001f800f802660636009985278026613de09f6800fc2c6c003f042b000fc0f4c003f0427000fc11bc003f0015000fc28f4003f0095000fc04c4003f0b8b000fc0124003f0071000fc1b7c003f007f000fc0184003f059d000fc1084003f041d000fc1064003f0415000fc111c003f080f000fc216c003f0783000fc103c003f0413000fc105c003f041b000fc107c003f08e1000fc116c003f0053000fc0634003f007d000fc065c003f0199000fc05c4003f012d000fc2094003f03db000fc0f74003f087f000fc1dc4003f030d000fc0c1c003f001f052840256163600958038802560856009581e980256084e0095823780256002a0095851e80256009200958030802560b3a0095821080256083a0095820c80256082a00958208802560d120095803f802560dbe0095842d802560f06009582078025608260095820b8025608360095820f802560eb200958470802560d5e009580298025600fa009580da8025603320095840b80256012a0099817780266149e009984f7827da012b0b1b004ac01c4012b042b004ac0f4c012b0427004ac11bc012b0015004ac28f4012b0049004ac0184012b059d004ac1084012b041d004ac1064012b0415004ac1044012b0689004ac0614012b0053004ac0684012b07df004ac01fc012b06df004ac216c012b0783004ac103c012b0413004ac105c012b041b004ac107c012b08e1004ac116c012b018d004ac01f4012b06f3004ac0664012b0bf5004ac2e94012b02d9004ac2944012b0011004ac005c1405) (ReplayFast.packedGroup 3 0x1f82378007e0cea001f82078007e0826001f820b8007e0836001f820f8007e08b6001f800f8014e030a005380168014e148e005385c682fca005b0b1b0016c0054005b00490016c2e2c005b079d0016c244c005b07c500ee4007e1636001f80248007e0cea001f82078007e0826001f820b8007e0836001f820f8007e08b6001f82158007e07a6001f82138007e07a2001f82378007e0096001f80c38007e120601d6800ac2c6c002b0049000ac2e2c002b085b000ac0664002b042b000ac0f4c002b046f000ac109c002b0425000ac01f4002b0015000fc28f4003f018d000fc0184003f001f0016c014c005b002d003ac01cc00eb014d003ac1f3c00eb0075003fc04c400ff0133003fc113c00ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61842d80186033200618027801860a460061838e8018608ea00618242801861746006183b480186008200618037801860caa04808029c2c6c00a700490029c10ac00a703d30029c109c00a703d10029c11bc00a7004b0029c249400a701bb0029c28f400a709030029c05f40b15001f858d8007e002a001f80248007e1716001f82138007e07a2) (ReplayFast.packedGroup 0 0x61858d80186084a00618014801860de6))))
def a10 : List (Nat × Nat) := [(10,0x7100f202f), (15,0x71013c09c038818005e010), (22,0x71014209e04e026005e010), (41,0xe201c40c002f011007c030010), (48,0x155038802f014808003e019), (56,0xaaa1c404e018003c01c), (57,0xaaa0f005081c003c01c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d3004dc109c013703d1004dc216c0137046f004dc28e4013701bb004dc05e401370471004dc1144013701c9004dc1d44013700e3004dc02e40137014b004dc24140137026b004dc098401370915004dc033c0b450095858d8025617160095821580256084e0095847f8247200eb0b1b003ac06bc00eb0899003ac062c00eb0015003ac012400eb0197003ac2e2c00eb085b003ac066400eb0429003ac01bc00eb079d003ac056c00eb002d003ac162c00eb01dd003ac2e7c00eb0a49003ac1f4400eb01d1003ac12a400eb041d003ac2f0400eb01df003ac017400eb0579003ac108400eb0121003ac02e400eb078f003ac075400eb0a19003ac1a5400eb04d9003ac029c0ab1006f858d801be0092006f833a801be081e006f8209801be082e006f820d801be083e006f823c801be11c6006f800a801be0de6006f85c5801be10b6006f80cc801be0856006f81e9801be084e006f81e8801be08de006f83c4801be0852006f8212801be1472006f80dd801be02f2006f8228801be03ba006f8071801be0172006f80a5801be120a006f8161801be0572006f802e801be12ba006f848a801be0c7e07ec800fc2c6c003f0015000fc0124003f0b8b000fc10ac003f03d3000fc216c003f046f000fc109c003f001f0037c01bc00eb0115003ac28f400eb018d003ac01d4012b0061004ac02540137009b0058c0544016307cb01a24026e1636009b842d8026e00de009b800a8026e1716009b80db8026e0dd2009b82108026e083a009b820c8026e082a009b82158026e07a6009b82138026e08de009b80248026e003e009b808a8026e147a009b80c68026e00ea009b80308026e012a009b804c8026e0316009b80c28026e0302009b824b8026e0036009b80cc8026e0d5e009b81c48026e0682009b82228026e121e009b84c68026e02ce009b838d8026e0012009b81bf8026e007e0502804cc2c6c013300e1004cc22e406c50095858d80256002a009580248025617160095842d802560f8a009585a9802560572009580a880bb200eb0b1b003ac10ac00eb03d3003ac109c00eb046f003ac012400eb0115003ac28f400eb018d003ac005400eb06e1003ac103c00eb0413003ac105c00eb041b003ac107c00eb045b003ac01d4012b06f7004ac21b40889007585a9801d200df0b1b0037c007c00df001b0037c005400df0b8b0037c216c00df01990037c109c00df03d10037c10ac00df04290037c109400df0bab0037c01bc012b015b004ac025401330029004cc02640137007f004dc026c0163048d0058c157c016308a90058c1e4c016303e90058c2444016300e30058c12940163072d0058c1d240163019b0058c15ec0c55009b804d802c6003e00b18037802c6012a00b1804c802c600fe00b185d5802c6088a00b185a8802c608b600b1820b802c6083e041a804dc2c6c0137001f004dc01bc01370095004dc02640137007f004dc161c01370421004dc107401370419004dc105401370bab004dc018401370425004dc00a401370185004dc216c0137015b004dc006c01370181004dc062c01370835004dc005401370b8b004dc066401370427004dc0f440137042b004dc10a401370783004dc1f5c01370673004dc104c0137040d004dc105c0137041b004dc107c0137045b004dc11140137048d004dc157c013708a9004dc1e4c013703e9004dc2444013700e3004dc12940137072d004dc1d240137019b03c6402661636009985d58026600c200998212802660052009980c28026610b6009980ad802660036009980c580266002a00998024802661716009980cc80266085600998214802660cea0099823c802661226009982078026611c6009983e28026611ce0099820980266057200998178802660abe009983dc80266082e009984078026608fa0099820d8026605860099820f80266161a0099822d80266086e0099850a8026602c2009980cf8026601fa009983838026601c6009982c0802660e5a009983a480266073a009982bd824ea012b0b1b004ac216c012b006f004ac056c012b0bab004ac007c012b001b004ac0604012b0015004ac0124012b06f3004ac2e2c012b01b7004ac0664012b0427004ac0f44012b0789004ac10a4012b0425004ac1b84012b040f004ac104c012b0417004ac106c012b041f004ac116c012b007d004ac01fc012b091d004ac161c012b028d004ac1084012b03e9004ac1f44012b07c7004ac2444012b041d004ac038c012b04ad004ac1064012b0279004ac1054012b00a3004ac2b1c012b0815004ac0174012b0957004ac1a5c0b05007d858d801f600de007d85d5801f60302007d80c5801f6002a007d8024801f610b6007d80cc801f6084e007d81e8801f608de007d8214801f600ea007d8173801f6147e007d824b801f605ae007d85cf801f6161a02be803ac2c6c00eb0015003ac012400eb0b8b003ac179c00eb07c501244007e1636001f841a8007e002a001f80248007e1716001f80db8007e10b6001f800f801d60dd200758210801d6083a0075820c801d6082a00758208801d600fa00758029801d600fe0075803a80256031a009583ce8025600c2018e803fc2c6c00ff0b8b003fc05ec0bc90053858d8014e1716005382158014e0852005382ff8014e00a6007f80bd8177200fb0b1b003ec005400fb0049003ec012c00fb0075003ec1e7401d10075858d801d6171600758215801d607a600758213801d607a200758237801d6147200758353801d602f203888029c2c6c00a702e30029c1f840bfd001f858d8007e0316001f841a8007e002a001f85c58007e084e001f81e88007e10b6001f82378007e0906001f85d58007e003e00538029801d6030a00758030801d600de007583ce801d602b60075809a801d6044a007580f9801d607d200758487801d6122200758252801d6095a0075809c801d602760075828b801d6093e007581eb8055a00df0b1b0037c2e2c00df042b0037c0f4c00df04270037c0f4400df046f0037c28e400df0a470037c06ec1249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f8210801be083a006f820c801be082a006f848d801be00ba006f8496801be0c7e006f82d4801be0d7a006f8242801be1646006f81d3801be0736006f8226818e2005b018b0016c00b400dd0075858d801d611320075800a801d60092007585c5801d610b6007580cc801d6084e007581e8801d600ea00a7804a8029e013600a783ce8029e02b600a782c58029e039200a785248029e07d200a783e88029e122200a7820e8029e039600a782528029e095a00a782108029e024200a7805c8029e033600a780e18029e013e00a7850c8136201370b1b004dc19fc0137040f004dc104c01370417004dc106c0137041f004dc116c01370477004dc238c01370015004dc2e2c013701b7004dc10ac0137) (ReplayFast.packedGroup 2 0x6f858d801be003e006f844c801be106a006f803a801be00c2006f8406801be0826006f820b801be0836006f820f801be08b6006f82b6801be084a006f81d9801be002a006f85c5801be036e006f842d801be0332006f83d1801be0f12006f8214801be0376006f8238801be08a2006f81c9801be0abe006f8071801be0172006f8439801be08fa))))
def a11 : List (Nat × Nat) := [(15,0x5540e2018005e01f), (22,0xe2027013007103080bc03e010), (41,0x174838809c0380180038010), (55,0x155038810103880bc03e010), (58,0xe201c40c202f011007c030010), (62,0xe202700e2060017807c030011), (63,0x7101c209d), (74,0x71013a099), (76,0x17e81c00b10380180058028), (77,0x1c405002600e2061017807c030010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1101c14021606c20085858480d6a00eb0b1b003ac005400eb042d003ac157c00eb001f003ac226400eb0063003ac018400eb002d003ac008c00eb001b003ac060400eb01af003ac065c00eb0b8b003ac216c00eb0199003ac14bc00eb04a9003ac104c00eb0997003ac105c00eb033b003ac106c00eb078b003ac107c00eb002f003ac00fc130d006f858d801be003e006f844c801be00c6006f8030801be0046006f800a801be1716006f80bb801be08a2006f81a7801be0ada006f8407801be08b6006f81b6801be083e006f85a6801be083604168031c2c6c00c7002d0031c025400c7085b0031c066400c7001f0031c226400c700230031c029400c707470031c006c00c70b8b0031c109c00c703d10031c109400c700630037c05e400df03e90037c1f4400df090f0037c244400df04a50037c12b400df019b0037c019400df07a50037c01bc00eb0121003ac02e409b1006f813e801be158e02628032c2c6c00cb042b0032c0f4c00cb04270032c11bc00cb0b8b0032c05e400cb0a3d0032c0fa400cb07050032c04bc16310063858d8018e005a0063804a8018e0cfe0063800f8018e0046006380528018e00360063844c8018e002a0063842d8018e085a006382af8018e08fa006382108018e083a0063820c8018e082a006380328018e0f0600638031801be02420a0c8032c2c6c00cb00950032c19fc00cb040f0032c104c00cb04170032c106c00cb041f0032c060400cb01af0032c005400cb01970032c2e2c00cb085b0032c064400cb006f0032c12a400cb006d0032c265c00cb015301414018e16360063804a8018e08ee006384718018e002a006383838018e1716006382288018e085a006382af8018e08fa006382108018e083a0063820c8018e082a0063833f8018e032e0063842d8018e0332006382158018e0852006381308018e0f06006384078018e025a006385868018e07ba006383b880a0a005b0b1b0016c216c005b01990016c007c005b08990016c008c005b00a50016c1d1c005b001b0016c0604005b01af0016c0684005b018b0016c0124005b06f30016c065c005b0b8b0016c10ac005b04290016c00b400c707df0031c01d400c707d10031c2e7c00c704a90031c15e400c700650031c038c00c701210031c283400c700b90031c16a400c705d50031c018c010b00850053c1b8c014f04c30053c046c0cd10065858d8019600920065833a80196081e0065820980196082e0065820d80196083e0065822d80196003e0065800a8019610b6006580cc801960f26006581628019605aa006583a88019612ce006580328029e00da0972803ac2c6c00eb0049003ac19d400eb040f003ac104c00eb0417003ac106c00eb041f003ac216c00eb0199003ac007c00eb0899003ac008c00eb00a5003ac1d1c00eb0015003ac10b400eb055f003ac01d4014f02f50053c0484014f00b90053c1a5414010075858d801d6002a00758216801d60abe0075823e801d608420075820e801d608320075820a801d600920075833a801d6081e00758209801d6082e0075820d801d6003e00758011801d6014a0075800d801d6113200758379801d617160075842d801d60332007583c4801d6085200758212801d600ea00a783c18029e00ba00a785868029e086e00a783ed8029e05c200a780728029e016e00a784cc8029e0e8600a780368029e0ac608e8803ac2c6c00eb0015003ac10b400eb055f003ac11f400eb0049003ac19d400eb040f003ac104c00eb0417003ac106c00eb041f003ac007c00eb0023003ac029400eb001b003ac226400eb0b8b003ac216c00eb0199003ac109400eb004f003ac01bc00eb006d003ac295c00eb0153003ac02dc00eb0437003ac1f6c05c1006f858d801be084a006f8027801be0de6006f842d801be0332006f8214801be0e1e006f82e5801be159e006f82c2801be025604b88016c2c6c005b00490016c19d4005b040f0016c104c005b04170016c106c005b041f0016c11e4005b08e30016c0294005b08990016c0054005b0b8b0016c06dc005b01bb0016c11c4005b04510016c157c005b00b90016c1a5414010023858d8008e003e0023844c8008e106a002385c58008e0856002381e98008e084e002381e88008e08de0023803a8008e030a002380308008e005a002380378008e147a002384818008e0d16002380538008e08320023820a8008e088e00238011802c607d200b18487802c60f4a00b18382802c6025e0b188011c2c6c004704290011c007c004708990011c20d4004700750011c0184004700a70011c1064004704150011c246c0047005d0011c10ac004703d30011c11bc004704270011c0f440047006f0011c240c0047080d0011c104c004704170011c106c0047041f0011c116c0047056d0011c1094004700290011c0ecc004700150011c216c004701990011c1e8c004707890011c10b40047022b0011c157c004700230058c1c1c016300e30058c0484016300b90058c24b4016305a70058c16a4016306bd0058c121401630b230058c0e9c0163039b0058c11340c710023858d8008e003e0023844c8008e106a0023803a8008e00c2002380538008e08320023820a8008e1236002380ca8008e0856002381e98008e08de002382138008e07a2002380378008e1206002383458008e088e002380c28008e005a0023800a8008e0de6002380cb8008e17160023842d8008e0332002382128008e02e2002380968008e104a002381ed8008e07ba0023843f8008e0ee20023810e8008e042e0023805b8008e004600b1806e802c614aa069c8053c2c6c014f006f0053c007c014f08350053c01d4014f01850053c00b4014f04250053c00a4014f01af0053c2264014f00150053c1bcc014f0b8b0053c109c014f03d10053c10ac014f04290053c1074014f04210053c11f4014f0ab70053c157c014f042d0053c1e4c014f03e90053c2444014f00e30053c02e4014f07330053c1294014f04ad0053c130c014f019b0053c14dc014f00870053c027c1605) (ReplayFast.packedGroup 3 0x6f8212801be0052006f81d9801be0046006f8052801be002a006f8216801be0abe006f8037801d602420075805c801d60eae0a008037c2c6c00df0b8b0037c01d400df080f0037c029c00df00150037c01bc010b008501b64029e163600a780318029e003e00a780118029e014a00a7800d8029e113200a7842d8029e033200a784d28029e144200a7801f81c6a010b0b1b0042c2e2c010b00750042c203c010b04250042c018c010b00290042c00b4010b001f0042c008c010b00a50042c2264010b00150042c1bcc010b01970042c216c010b01990042c10ac010b03d30042c10a4010b01710042c04b4010b08250042c0f6c010b03dd0042c21fc010b07710042c0214014f005d0053c2c34014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4170037c01bc00eb0179003ac0fa400eb07d1003ac243c00eb0911003ac019400eb04a5003ac12b400eb07a5003ac066c00eb04a9003ac2c3c00eb0997003ac0cbc00eb0335003ac10c400eb078b003ac048400eb0a0f0210401be1636006f800f801be1132006f8031801be00c2006f8053801be0fae006f8209801be082e006f820d801be083e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x85b0011c0664004704270011c0f44004704250011c06bc004700230016c0604005b001b0016c0294005b002d0031c018c00df00610037c029c00df07d70037c104c00df) (ReplayFast.packedGroup 0 0x11c2c6c0047001f0011c2264004701970011c2e2c0047))))))
def a12 : List (Nat × Nat) := [(17,0x5540e201c405e01f), (50,0xe203e41d609d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa02800fc2c6c003f0049000fc19d4003f040f000fc104c003f0417000fc106c003f041f000fc0054003f0b8b000fc11bc003f0427000fc0f44003f0a4b000fc0b9c003f004d000fc0294003f0479000fc238c003f042d000fc0604003f01af000fc065c003f085b000fc10ac003f02b9000fc12a4003f0001000fc2dec003f0b7d000fc0b84003f0707000fc1144003f0bdf000fc059410450009858d80026035e0009800a800260092000980cb8002617160009842d800260332000982158002607a6000982138002607a2000982378002617b2000980048007e02f2001f82d78007e07d2001f851e8007e031a001f83c28007e0822001f820a8007e0832001f820e8007e0842001f823e8007e156e001f82c38007e0abe001f83c98007e003e0023804a8008e121e002384888008e00ca002380988008e037e002382568008e0f4a002380f18008e09520023804f8008e132e0023850c8008e12ee01e4800fc2c6c003f0015000fc0024003f05af000fc0124003f042b000fc0f4c003f0427000fc11bc003f0b8b000fc05e4003f0a3d000fc1e14003f0411000fc1054003f0419000fc1074003f0421000fc11f4003f055f000fc1e4c003f00e3000fc2f64003f0587000fc06bc003f0ab7000fc0fa4003f0197000fc216c003f0199000fc0f44003f0425000fc0734003f08f3000fc06f4003f04e3000fc14ec003f04a9000fc013c003f0937000fc1ac4003f04ad000fc069c003f01d5000fc027c003f0007000fc12fc003f00f9024e4002616360009800a80026009200098216800260abe0009823e8002608420009820e8002608320009820a800260822000980048007e0f3a07848004c2c6c001300490004c1f2400130009000fc0054003f042d000fc157c003f047d000fc1084003f041d000fc1064003f0415000fc1044003f040f000fc104c003f0417000fc106c003f041f000fc116c003f056d000fc2e2c003f042b000fc0f4c003f0427000fc0f44003f085b000fc11bc003f0a39000fc1144003f00e3000fc007c004704490011c008c005b0b210016c009c088d002383798008e0f12002382128008e12ba0023856782452003f0b1b000fc2e2c003f07d9000fc24e40bf90009858d80026002a00098216800260abe0009823e8002608420009820e8002608320009820a800260822000982078002608260009820b8002608360009820f8002608b6000982b6800260092000985c58002610b60009823780026085600098214800260bfe000984528002602960009809380026120a000982f4800260bba0009836180026057200098383800260376000983188002601c60009856782452000b0b1b0002c1bcc000b0b8b0002c109c000b03d10002c1094000b018b0002c007c000b01a10002c2264000b00230002c00b4000b001b0002c0024000b01790002c1f2c000b03e90002c1f44000b00050030c061400c300290030c018400c707df0031c243c00c709110031c019400c704a50031c12b400c707a50031c066c00c703330031c0d2c00c700030031c02e40c650005858d800161716000580048001607d2000583e58001602f2000580168001600360005801180016003e0005844c8001610b6000580cc80016084e000581e88001600c60005804a80016121e000584888001600ca000580d380016095a000583d28001604f60005812f80016014200058002801be025604b88031c2c6c00c700230031c2e2c00c700090031c1f2c00c7042b0031c0f4c00c704270031c11bc00c701790031c28f400c700490031c1b8400c7040f0031c104c00c704170031c106c00c7041f0031c238400c707590031c116c00c7002d0031c006c00c700150031c06dc00c706e90031c108400c7041d0031c106400c704150031c104400c7001f0031c226400c7085b0031c066400c705f10031c2e7c00c702c10031c294400c702d90031c13ec00c706eb03d8400261636000980168002600360009801180026003e0009844c80026106a0009800a800260de6000985c58002610b6000980cc800260f46000983c48002608520009821280026085a00098031800260766000980148002600de000980a880026101e00098380800260eb6000981b480026131a0009802e800260e360009839680026001200758019801d60a0200758034801d6010200758231801d609a2007581df801d6075206608037c2c6c00df001f0037c226400df08350037c008c00df002d0037c018c00df00610037c005400df0b8b0037c06dc00df06e90037c108400df041d0037c106400df04150037c1bcc00df085b0037c0d2400df034d0037c1f3c00df09590037c22e400df08670037c0d3c00df04170037c02e400df041b0037c285400df045b020f4018e16360063800a8018e1716006380db8018e0dd2006382108018e083a006380248018e10b600638031801be012a006f8149801be0d4e006f80a6801be02a2006f8598809aa00c70b1b0031c005400c70b8b0031c06dc00c706e90031c108400c7041d0031c012400c7085b0031c0bb400c706a70031c053400c701510031c2cc40585002d858d800b6002a002d85c5800b6036e002d8011800b60dd2002d8210800b6083a002d820c800b6082a002d8208800b6003e002d844c800b60342002d841a800b60092002d8215800b607a6002d8237800b6084e002d80168018e02f2006382d78018e0f960063851e8018e0b16006382ff8018e01d2006382068018e121e006380328018e00c2006383d28182a005b0b1b0016c008c005b001f0016c2264005b00150016c216c005b042d0016c00b400c700950031c018c00df00610037c203400df04130037c105c00df041b0037c107c00df07590037c1f8400df015100fa4018e1636006385c58018e036e006383748018e08420063820e8018e08320063820a8018e0822006381498018e0fc205fa8016c2c6c005b00150016c2e2c005b01b70016c1ba4005b04210016c1074005b04190016c1054005b04110016c0124005b02ed0016c1f840bfd) (ReplayFast.packedGroup 3 0x42d000fc157c003f047d000fc1084003f041d000fc1064003f0415000fc1044003f0009000fc0604003f01af000fc0124003f0197000fc2e2c003f042b000fc0f4c003f0427000fc0f44003f085b000fc11bc003f0689000fc0944003f0a39000fc24e4003f002702544004616360011800a80046085a001182af8004608fa0011821080046083a0011820c80046082a0011820880046000a00118004800460092001183798004617160011842d800460332001182138004607a2001182378004608520011833a8004608f2001182f980046015a001184718004611e6001185258004605ce0011805280046009a0011800f800460322001183c180046142e0011827080046160a001180088008e002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23823e8008e08420023820e8008e08320023820a8008e0012002380c08008e035e002380248008e0de6002380cb8008e17160023842d8008e0332002382148008e084a002382548008e132e002383cf8008e11ee002382238008e0b1e0023818a8008e0612002380268008e13d2002380368008e0b960a66800fc2c6c003f0095000fc0054003f) (ReplayFast.packedGroup 0 0x23858d8008e000a002380088008e003e0023803f8008e002a002382168008e0abe))))
def a13 : List (Nat × Nat) := [(2,0x2aa071005e01f), (4,0x1c403880bc03c010), (8,0xaa81c407c02700e202f), (15,0x7101f009d03880bc03c018), (17,0xaa81c407c02a00e202f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15000cc2e2c003301b7000cc1ba400330421000cc107400330419000cc105400330411000cc1e14003306df000cc216c0033014d000cc054400330449000cc241c088d0017858d8005e000a001780248005e00220017840d8005e0dbe001782078005e08260017820b8005e08360017820f8005e08b6001782b68005e002a001785c58005e036e001783748005e08420017820e8005e08320017820a8005e0822001783448005e030a001783ce8005e0f0a0017842d8005e02b6001780c68005e0de6001780cb8005e0332001782158005e07a6001782138005e07a2001782378005e0852001782128005e0be6001785258005e002e001983e58006607d200198271800660ffe001981f780066056e001982c780066126e00198000800660d620019825280066095a001980d3800660336001981698006602560019824e800660c4a00198050800660e56001982578006600ae001982e580066003209be800bc2c6c002f0005000bc0124002f0011000bc206c002f06df000bc103c002f0413000bc105c002f041b000bc107c002f045b000bc15b4002f079d000bc0054002f0b8b000bc06dc002f06e9000bc1084002f041d000bc1064002f0415000bc1044002f0785000bc216c002f0701000bc0534002f0151000bc0b0c002f0907015c40046163600118002800460092001180cb8004617160011842d800460332001182158004607a6001182138004607a20011823780046084a001180d7800460012001180c0800460022001780bc8005e07d2001783e88005e147a001780c68005e003e0017804a8005e121e001784888005e00ca001780988005e034e001782568005e0f4a001782548005e132e001780118005e005a001780528005e002e0061817b8018605fa0061817c80186000600618071801860242006182348018601e2006184ca812ba002f0b1b000bc0014002f0009000bc00b4002f00a5000bc1094002f0049000bc2e2c002f0011000bc1f44002f042b000bc0f4c002f0427000bc11bc002f0179000bc28f4002f001f000bc0254002f0131000bc0fa4002f03d1000bc2444002f04ad000bc243c002f0065000bc1e94002f0023000bc1294002f019b000bc069c002f018d000bc216c002f0199000bc013c002f0001000bc04ac002f0969000bc1274002f04af000bc005c00c300190030c015c137d002d858d800b6003e002d85c5800b6035e002d8002800b60012002d80c0800b6032e002d842d800b60022002d8487800b600ca002d83d2800b60952002d84cb800b607d2002d80bc800b6084e002d81e8800b61222002d8256800b6034e002d8215800b607a6002d8237800b6147a002d8098800b6031a002d83e2800b605f6002d8181800b6060a002d8095800b60146056a8011c2c6c004704f30011c094c0047024f0011c0934004700e30011c04841639001f858d8007e000a001f80248007e0856001f81e98007e084e001f82378007e1716001f80088007e02f2001f851e8007e0dbe001f80c68007e0fa2001f81f48007e0f8a001f80048007e0302001f80d78007e032e001f842d8007e0332001f81e88007e084a001f800f8008e030a002381d98008e09c6002382548008e126e002383588008e094a002382568008e034e002380cd8008e0046002d8052800b6005a006182238018605760061815880186082a00618071801860242006180018018608320061825f80186083a006180798018601fe00618210801860b62006182ab81362005b0b1b0016c0014005b00090016c008c005b00a50016c2e2c005b00110016c05e4005b04270016c0f44005b03e90016c10ac005b03d30016c06bc005b01810016c065c005b085b0016c1f14005b001f0016c0614005b04e30016c12a4005b09370016c1294005b019b0016c1ac4005b01a70016c11bc005b0a3d0016c0634005b01990016c1094005b004f0016c0004005b012b0016c25a4005b049d0016c12bc005b00170016c0064005b005704df4008e1636002385c58008e0022002380bc8008e084e002381e88008e07d2002382158008e07a6002380d78008e000a002380048008e0302002380cb8008e10b6002383e28008e003e002380c28008e09c6002382548008e126e002382528008e0336002383588008e034e002382568008e08de0023851e8008e031a002380248008e0332002382128008e056a002381688008e0002002380958008e0146002385638008e0c36002382578008e002e0023800c8008e00ae09be800fc2c6c003f042b000fc0f4c003f0427000fc11bc003f0b8b000fc0044003f0179000fc28f4003f018d000fc0fa4003f07c5000fc0014003f0009000fc0054003f0049000fc1bcc003f0789000fc120c003f0429000fc1094003f0689000fc13cc003f0411000fc0294003f0415000fc1064003f041d000fc1084003f047d000fc157c003f0793000fc038c003f001f0011c203c004704e30011c15e40047060f0011c14f4004708f30011c0a7c0047005d0011c255c0047069703a04007e1636001f800a8007e0822001f820a8007e0832001f820e8007e0842001f823e8007e0abe001f83c98007e01c6001f80d78007e156e001f85c58007e07d2001f80bc8007e0302001f80248007e032e001f82158007e07a6001f82138007e07a2001f842d8007e084a001f829d8007e0952001f858e8007e172e001f849b8007e095a02448008c2c6c002300050008c0024002300150008c1bcc002301970008c2e2c0023085b0008c06640023046f0008c10a4002304270008c0044003f007f000fc007c004700230016c203c005b002d0030c013400c303150030c0c0400c300a50030c017400c30a170030c284400c3031d0030c0c3c00c301770030c290c00c3012d0030c202400c306d30030c04bc1631004d858d801360856004d81e980136084e004d81e88013608de004d809880136004e0a388016c2c6c005b007f0016c10ac005b03d30016c109c005b03d10016c11bc005b018d0016c0134005b0a390016c009c0629) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x950008c049c0023009b0008c24b40023072d0008c00a4002306f30008c013c002309150008c1cd4002305b70008c11ec0023073f0008c1c74002300cf0008c1fcc002300eb0008c044c002300c90008c1484002308810008c1a540a810005858d80016002a0005802480016032e000585c580016036e0005842d80016000a001180088005e0dd20017840d8005e0842001780c68005e0f3a0017836f8005e083a0017820c8005e082a001782088005e0f0a0017800b8006600fe00198098800660032001f818c8007e0622001f84878007e00ca001f80d38007e0f4a001f82548007e088e001f84cb8007e0256001f84f480c1a00330b1b000cc012400330005000cc00440033081b000cc1e740033) (ReplayFast.packedGroup 2 0x8c2c6c002300090008c0054002300050008c2ef4002300e30008c057400230be30008c0484002300b90008c216c002301990008c10a40023042d0008c20c40023014b0008c2fa40023005d0008c16a4002300210008c10940023063f0008c2eac002300490008c2e240023))))
def a14 : List (Nat × Nat) := [(2,0x155038802f), (8,0x3880f803880bc052010), (17,0xfe06402a014209e04c01c406e02f00f0070030011), (38,0x1c407c02a413e09d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1b000dc002400370005000dc005400370049000dc216c00370151000dc1c0c0037002d037e40066163600198008800660036001980c0800660012001980028006611ca0019800a8006600920019837980066032e001985c580066084e001981e88006610b600198212800660032002180bc800860f96002183e28008607d2002183e8800860dfa002185e38008609520021837d800860c060021848880086174e0021805c80086094a002180cd818d200330b1b000cc004400330015000cc2e2c003301b7000cc0024003306e9000cc10840033041d000cc106400330415000cc104400330005000cc01240033085b000cc2e2400330703000cc005c00330095000cc053400330be9000cc21c400330b2d000cc221c0d9d0011858d8004600120011800280046002a001185c580046036e0011821d800460fc2001183a9820c200130b1b0004c0014001300490004c2e2c001300110004c05e4001307c50004c0064001300090010c00b4004306810010c23cc09c50009858d800260032000982158002607a6000982138002608de000985c5800260022000980bc80026147a000983e88002607d2000983e2800260012002180c080086035e0021800280086032e002181e88008610b6002182128008609520021849b80086095a002180108008e0262002383428008e0d0e0023837c8008e0db6002380718008e02420b1c8010c2c6c004304250010c0124004300050010c002400430b8b0010c0044004307d10010c10ac004303d30010c109c0043046f0010c05e400430a3d0010c0064004301af0010c0604004301970010c216c004304a90010c2e5c004303e90010c0f44004309370010c12b4004300210011c1ac4004701a70011c0664004700710011c1a44004701170011c0294004700e30011c04840047004f0011c0004004704bf0011c03e409390021858d80086004600218098806ca00330b1b000cc2e2c00330011000cc1f1400330179000cc00240033018b000cc00640043002d0010c1f7c004300210026c061400f9002d858d800b61716002d8487800b600ca07a48010c2c6c00430b8b0010c00640043080f0010c0044004307d10010c0024004300050010c0124004306910010c0084005b02ab0016c08dc005b053d0016c19c4005b043f036740066163600198004800660036001982158006607a6001982138006608de001985c5800660022001980bc80066147a001980c6800660fa2001981f4800660302001980d780066000a0019837980066032e0019842d800660332001981e880066085200198212800660952001985cb80066126e001982528006603360019800c800b6014a002d8016801360db2004d82f5801360052004d8071801360242004d805c801361606004d8041816a2005b0b1b0016c0024005b00190016c0294005b0b8b0016c0044005b01790016c109c005b03d10016c0fa4005b042b0016c0f4c005b01af0016c0604005b01970016c216c005b04a90016c24dc005b04a50016c066c005b06b10016c069c005b04ad0016c2e5c005b046f0016c28f4005b018d0016c0014005b01990016c1094005b0ac70016c25a40db90019858d80066171600198008800660856001981e980066035e00198004800660302001980cb8006610b60019825480066126e0019835880066034e001980bc80066172e001983e8800660f8a00198002800660de6001980cc80066084a00198341800660cf2001982fa80066009e0019807180066000208b48008c2c6c002300090008c0014002308e50008c0054002300490008c065c00230b8b0008c216c002301990008c10a40023042d0008c2e240023055f0008c01fc002300950008c11f400230be30008c10840023041d0008c1064002304150008c104400230011000cc203c0033004d000cc2fa400330871000cc1b3c0033040d000cc221c00330889000cc011c00330b0d000cc0064005b001f0016c1c1c0043012105064007e1636001f85c58007e101e001f82158007e0f2e001f80968007e0ce6001f81ee8007e081e001f83b88007e0826001f821b8007e08360416800cc2c6c00330015000cc10b40033055f000cc11f400330421000cc107400330419000cc105400330411000cc012400330005000cc2e2400330011000cc013400330009000cc2e2c0033080f000cc2fa400330871000cc1b3c0033040d000cc22240033007f000cc2f8c003308e5000cc06ec00330a0d02284004616360011800a80046085a001182af8004608fa0011821080046083a0011820c80046082a001182088004600920011800280046171200118004800460302001180d780046032e001185c58004610b60011825480046132e0011847b800460022001984448006604720019820681b3a002300150008c0014002300170008c0024002300490008c2e240023007f0008c2f8c002300a50008c02540023042d0008c2eac0021001782168005e0abe0017823e8005e08420017820e8005e08320017820a8005e063e0017811d8005e088e001783678005e0ce6040c8008c2c6c0023001b0008c157c0023047d0008c10840023041d0008c1064002304150008c1044002301810008c00140023085b0008c0664002304250008c013c00230b4f0008c104c002304170008c106c0023041f0008c21ec002300010008c22340c790009858d80026035e0009800280026002a0009802480026032e000985c58002610b6000980cc80026084a000985de8002602ba00098004800461756001180088005e0b5e001783458005e10620017847a8005e01be001782078005e11f20017804a8005e121e001780328005e0172001782098005e11b6001783d28005e082e001786018005e0952001780278005e17ba0017804f82b2200230b1b0008c0014002300150008c216c0023046f0008c10ac0023042d0008c157c002308310008c11f4002301270008c2414002304210008c1074002304190008c105400230011000bc0c7c002f023b000bc111c002f06cf000bc19cc0819) (ReplayFast.packedGroup 3 0x219000ac2b54002b0b15000ac2b94002b017f000ac067c002b005b02e14004616360011822d80046088a001182af800460dee00118069800461716001180db8004610b6001180cc80046102e001182128004603760011841680046106e001184418004615c2001180878279200130b1b0004c001400130b8b0004c216c001301950004c050c001307d90004c2da4001305e70102400161636000585c580016036e0005842d8001600920005800a80016000a00098004800460dd20011821080046083a0011820c80046082a001182088004600220019800d8006600320021840d8008600e60021836f80086029a002183e5800860892002185c48008610e200218098800860d9e00218444810320037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb1b000ac0014002b042b000ac0f4c002b046f000ac109c002b03d1000ac240c002b0205000ac28f4002b018d000ac161c002b0421000ac1074002b0419000ac2dbc002b085b000ac2dfc002b0417000ac106c002b041f000ac116c002b0445000ac157c002b06a1000ac2e2c002b01b7000ac0664002b0429000ac089c002b0829000ac1784002b) (ReplayFast.packedGroup 0 0x2b))))
def a15 : List (Nat × Nat) := [(2,0x38802f), (4,0x1c40568180030010), (8,0x357955038810107001e40e206001f00b405201a), (10,0x2aa07102000e006681f80d0060014807c03a010), (11,0x55507c02a00f0028), (15,0x6b02d387102000ff05702a413a04c), (22,0xe203e415209d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x427002ec0f4400bb046f002ec120c00bb022f002ec114400bb0171002ec13dc00bb05e1002ec0fb400bb0ad5002ec2c5400bb013f002ec050400bb07bd00ac4013e1636004f82128013e0762004f81d18013e085a004f82af8013e08fa004f82108013e083a004f820c8013e1132004f841a8013e0d42004f80028013e1716004f842d8013e0332004f82158013e0852004f80a38013e0bd2004f82ee8013e0896004f81be8013e0376004f82078013e0172004f82d18013e0ce6004f806d8013e019e004f82068013e13ae004f84e78013e113a004f84af828ca00270b1b0009c001400270b8b0009c216c002701990009c205c002704250009c013c00270b370009c10640027041d0009c10840027005d0009c07ac002708fb0009c07a4002700130036c242c00db0a8104be4004e1636001385c58004e000a001380f58004e11f6001380f48004e166e0013820c8004e083a001382108004e08fa001382af8004e0b26001380918004e084a001381da8004e1132001380d08004e036e0013842d8004e03320013840b8004e08de001382158004e0852001382138004e105a001380fb8004e00da001380318004e0196001384098004e01b20013807d8004e11a200138009801be03de006f82f0801be0f82006f84318211200db0b1b0036c157c00db04250036c0ed400db0b8b0036c06dc00db08170036c11bc00db042b0036c109c00db01a30036c0ef400db07c10036c218c10890063858d8018e084a006381da8018e102e006380918018e10aa006382108018e0852006380188018e0d420063842d8018e0332006383c48018e084e006385538018e154a006380598018e00c6006d83ae801b6098e006d846a801b60092006d803d801b601120aaa8031c048c00c704290031c00c400c708990031c068400c70b8b0031c1e2400c7042b0031c0ebc00c701b10031c12cc00c704f70031c030413690061858d8018610b6006180cc801860852006180828169200bb0b1b002ec001400bb0b8b002ec216c00bb0199002ec205c00bb0425002ec052c00bb0147002ec17a400bb0321002ec0cb400bb090b002ec2a0412f9004f858d8013e10b6004f80028013e16fe004f820b8013e0836004f820f8013e0856004f81e98013e084e004f81e88013e08de004f80108013e1206004f83458013e009a004f82108013e083a004f820c8013e16de004f83fc8013e009e005d80dc8008a009f0b1b0027c10a4009f00310027c2264009f0ad70027c10dc009f04250027c0ed4009f08170027c048c009f00d30027c2154009f01a10027c107c009f06a10027c2e2c009f01b70027c216c009f01990027c013c00bb0059002ec016c00bb006b002ec28cc00bb0aaf002ec167c00bb0441002ec11d400bb0829002ec00ac00bb055f03594013e1636004f82148013e0062004f844c8013e15ae004f821b8013e084a004f81da8013e102e004f80918013e01a6004f842a8013e083e004f83508013e1716004f80db8013e10b6004f80cc8013e084e004f82e88013e15ca004f84348013e107e004f82208013e0152004f841482cf2009b0b1b0026c1094009b03b50026c205c009b01230026c034c009b08550026c2264009b085b0026c0664009b04290026c109c009b08a30026c2074009b0b3f0026c012c009b08eb0026c1d74009b00590026c0ebc0b79004b858d8012e01a6004b80918012e0852004b80188012e0d42004b842d8012e0332004b840b8012e084e004b82128012e0092004b83498012e00ee004b803d8012e10ae004b83628012e011a08c48024c2c6c0093085b0024c06640093008b0024c03dc11890021858d80086084a002181da80086102e002180918008601a60021842a800860852002180188008611320021842d80086000a002185bf80086082e0021820d80086083e00218350800861716002180db800860332002180bb80086004600218416800860042004982af8012604160049859a8012611f6004981dc80126167e004981008012607460049859e801260dde0049802c8235a00470b1b0011c205c004704250011c0ed4004701230011c034c004704fd0011c10a4004700310011c22640047085b0011c0664004707890011c0404004705b90011c274c004708750011c0ebc004704b30011c16f4004700bb0011c278416690021858d8008610b6002180a3800860296002185c58008602ee0021821280086076a0021840b800860246002180698008610aa002182148008600620021844c800860d420021800280086036e002180cc8008606aa00218416800860746002182af80086166a002181dc80086167e0021859e800860dde0021802c8235a00330b1b000cc06bc00330005000cc216c0033001b000cc0084003300190011c012c004702c90011c051c03ad0021858d8008610b6002180028008616fe0021820b8008608360021820f8008608b6002185c58008616da00218216800860bce002182af8111200370b1b000dc001400370b8b000dc10ac003703d3000dc109c003703d1000dc11bc00370b37000dc10640037041d000dc108400370587000dc202c003705e7000dc240c16d50019858d80066085200198018800660d42001980d780066000a001985c58006610b6001980cc800660856001981e980066084e001981e88006608de0019800a8006602f6001982f3800661206001980e38006616d2001982fd8006608220019820a8006608320019820e8006608420019823e80066156e00198352800660abe001985708006615220422800ac2c6c002b00d3000ac1094002b03b5000ac10a4002b0031000ac216c002b0005000ac2dfc002b0417000ac106c002b041f000ac116c002b06a1000ac0664002b042b000ac0f4c002b0427000ac0f44002b0817000ac11bc002b0587000ac1bdc002b0445000ac1084002b041d000ac1064002b0b6f000ac0044002b0a3d000ac240c002b018d000ac2b8c002b0213000ac005400330101000cc0474003304e7000cc126c00330ae1000cc043c13c9) (ReplayFast.packedGroup 3 0x1385bf8004e082e0013820d8004e083e0013822d8004e0d42001380cc8004e0f12001382158004e0852001382138004e084a001380188004e0026004f85b68013e085a004f82af8013e0ea2004f823e8013e0842004f820e8013e0832004f85b78013e166e004f856b8013e0762004f821b8013e009e006d8104801b60b16006d8206801b600ba006d8090801b60172006d82d1801b601b6006d8067801b60c76006d84eb801b60126006d804f801b6043a006d8107801b61246006d85a0801b60326006d809e801b608ca006d8219801b600d208d8802ec2c6c00bb0005002ec082400bb085b002ec2dfc00bb0417002ec106c00bb041f002ec116c00bb056d002ec2e2c00bb042b002ec0f4c00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd30027c048c009f06750027c103c009f06a10027c0014009f0b8b0027c216c009f01990027c205c009f04290027c109c009f04250027c052c009f01470027c17a4009f02bd0027c0b3c009f044b0027c0404009f08830027c1064009f07dd0027c1074009f09310027c29c4009f04210027c043c11d50013858d8004e11320013842d8004e000a) (ReplayFast.packedGroup 0 0x27c2c6c009f))))
def a16 : List (Nat × Nat) := [(9,0xaa81c407c02a00e206100f8074030010), (10,0xaa81c407001e40e2060014807c03a010), (12,0x5540e203e0138071030007c030010), (13,0x3880f003000a0030010), (16,0x38810107c01e40e2061014807c03a010), (17,0x1abc3880fe07c01fc0f207103080a403e01d), (36,0xe2047c10007103581a007c01a), (37,0x1c403c81c40d606102f00a403e01d), (38,0x6b10e203e00f207103080a403e01d), (39,0x1c404e02440f207103080a403e01c), (46,0x7101f00cd04801f80f0010), (48,0xe201c40d605b01f00b404801a), (49,0x6890e204001fe0f803c81c40d006403080b403e01d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb430037c165400df04cf0037c229c00df005b0037c043c145d005d858d80176000a005d844c8017600ce005d842d8017616fe005d820b801760836005d820f80176085a005d82af8017608fa005d821080176083a005d820c8017616de005d8037801760412005d81d18017608b6005d82b6801761716005d80cc801760856005d81e9801760f12005d821380176084a005d81178017608a2005d802e801ce02e20073810b801ce104a0073806e801ce13660073810e801ce016e00738577801ce15da00738266801ce0c4209f48037c2c6c00df03a30037c226400df00670037c10b400df03930037c21cc00df07510037c157c00df04250037c00a400df03b30037c116c00df00050037c2e2c00df085b0037c066400df042b0037c10a400df01470037c17a400df05dd0037c0df400df01bb0037c02e400df09270037c168c00df06bd0037c033c00df0b430037c165400df04cf0037c229c00df005b0037c043c145d0067858d8019e10b6006780cc8019e102e006782138019e084a006780918019e015e006780698019e0936006785748019e00f2096c8030c2c6c00c300430030c004c00c300950030c001400c3085b0030c018400cf0b6b0033c051c04ad0061858d80186000a0061804a8018616da0061809180186084a006181da8018610b6006185b48018611320061803f801860d42006180d7801861716006180db8018603320061840b801860856006182148018601a6006181d18018609fa006180308019e0bf6006782088019e082a0067820c8019e083a006782108019e08fa006784518019e1506006782af8019e006a0067859f8019e0b76006785708019e0b36006780878019e018a006785488019e034a0067840f8019e136a0067841681dc200c30b1b0030c034c00c3067f0030c103c00c301230030c1a8400c300050030c2e2c00c3085b0030c066400c308170030c10a400c304270030c109400c301470030c17a400c302770030c112c00c301010030c220c00c300b90030c106400c307dd0030c171c00c3041d0030c29c400c3010f0030c23ac08410043858d8010e00260043803f8010e10b6004380028010e16fe0043820b8010e08360043820f8010e08b6004383508010e03320043840b8010e0f12004382148010e084a004382c38010e0faa0043837b8010e088a004382108010e0f76004382468010e0abe0043820e8010e11520043820c8010e16de0043859b8010e07460043857a8010e01a60043800a8010e00520043856c8010e15d6004380218018616020061841380186098200618441815f200870b1b0021c00140087007f0021c10ac008703d30021c11bc008704270021c0f440087085b0021c2dfc008704170021c106c0087041f0021c161c008704210021c1074008704190021c2dbc00870b370021c0054008700430030c240c00c302050030c28f400c3018d0030c0e8c00c306a10030c066400c304250030c00a400c30ad90030c2bac00c306f70030c1eec00c3045b0030c111400c30b8b0030c1e2400c304290030c05c400c308250030c26cc00c302190030c00f400c309a30030c134c00c3005b0030c020c080d003d8212800f60052003d8350800f600ce003d8034800f615de003d8329800f6080e003d801e81a6a00870b1b0021c034c0087045b0021c11140087055f0021c1a84008708170021c10a4008704250021c0044008708370021c00d40e310015858d80056012a0015803f80056000a0015842d80056038a001580a3809ca00270b1b0009c00140027085b0009c004c002b00150021c010c00c3006d0030c018400df02cd0037c051c03b90043858d8010e11320043842d8010e000a004385bf8010e082e0043820d8010e083e004385ea82dc2002b0b1b000ac004c002b0005000ac2e2c002b085b000ac0664002b00150021c01b4008700390021c17fc008701db0021c074c008701fd0021c1044008708fb0021c1054008701d10021c10640087041d0021c10840087047d0021c2a44008701dd0021c047415cd0039858d800e6000a003985c5800e6084e003981e8800e610b600398237800e6028e00398093800e6148e02c8800ac2c6c002b0425000ac0ecc002b085b000ac0014002b0b7f000ac105c002b041b000ac107c002b045b000ac2e2c002b01b7000ac0664002b042b000ac0f4c002b0427000ac0f44002b046f000ac1e8c002b0789000ac10a4002b0043000ac0e64002b0015001cc10b40073055f001cc11f400730445001cc10840073017b001cc107400730903001cc10640073068b001cc07d400730b6f001cc1fe400730add001cc22f400730437001cc16540073005d001cc211c007300390037c010400df00570037c113400df07170037c150c00df054701f940056000a0015800a801be166e006f820c801be083a006f8210801be00320586800ac2c6c002b0399000ac010c002b0425000ac0ecc002b0005000ac2e2c002b085b000ac0664002b042b000ac0f4c002b0427000ac0f44002b046f000ac10a4002b00150037c034c00df017b0037c240c00df068b0037c006400df04210037c107400df04190037c2dbc00df07f90037c22f400df05950037c133c00df00570423400661636001980d78006617160019840b8006608fa0019855b800660d4a001982af80066152e04228009c2c6c002700050009c216c002700190009c004c00df006d0037c018400df02cd0037c051c03b9006d858d801b6000a006d842d801b61022006d80a380aba00c30b1b0030c048c00c304250030c0ed400c308990030c068400c306a10030c06bc00c300050030c2e2c00c301b70030c216c00c301990030c205c00c3042b0030c10a400c300d30030c13f400c3004f0030c17fc00c301d30030c104400c308fb0030c105400c301d10030c106400c303a30030c107400c304210030c11f400c308a30030c157c00c300350030c2cfc00c300610036c2b8400db075d0036c043c00db00c50036c2a4400db01b10036c207c00db09b50036c20b409ed) (ReplayFast.packedGroup 4 0x10e1636004385c58010e036e004383c38010e08420043820e8010e08320043820a8010e0822004383e28010e0b5e004380028010e040a0043847d8010e03fe0043842d8010e16fe0043820b8010e08360043820f8010e08b6004382228010e0abe004382158010e07a6004382138010e08de004380bc8010e147a004380c68010e0852004380e28010e10b2004380188010e0086005d82498017609f6005d80ce801760e6202128021c2c6c0087042b0021c0f4c008704270021c11bc00870b8b0021c05e400870a3d0021c0634008706eb03d84004e1636001380d78004e000a001385c58004e036e0013842d8004e0332001382158004e07a6001382138004e07a20013840b8004e08de001380098010e00fe00438021801761132005d80308017600ba006f859b801be0832006f820e801be0842006f823e801be156e006f82af801be085a006f84b2801be015e006f8416801be0846006f8481801be02e2006f80f5801be104a006f847d801be1366006f80f4801be03e2006f854d82afa00bb0b1b002ec109400bb0029002ec0ecc00bb0899002ec216c00bb0005002ec2dfc00bb0417002ec106c00bb041f002ec116c00bb0199002ec019c00bb042d002ec0e4c00bb055f002ec1d4400bb0873002ec11f400bb0421002ec107400bb0419002ec2dbc00bb03a3002ec017400df01210037c02e400df09270037c168c00df06bd0037c033c00df))
def a17 : List (Nat × Nat) := [(9,0x15503880f805401c403e010), (10,0x1c404e8180030010), (12,0x35887101c2079038807c03a019), (28,0x1c404e02440c001c), (30,0x357955038812d07003500f204f014808003e019), (33,0xe203e40e2060014807c030010), (51,0x7100f207103080a4040019), (54,0x3880a804e00a0038010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6181f8801860a2a0061807a801861012006180ce8197200870b1b0021c001400870b8b0021c216c008705e70021c2ffc0087067f0021c157c008707fb0021c11f4008704190021c10840839001b858d8006e000e001b80028006e1716001b842d8006e0332001b80bd8006e0026001b80228006e00360043820f8010e08360043820b8010e0826004382c48010e081e004385798010e0746004385ab8010e16ba00438021801860a1a0061806d80186019e006185b08187a00870b1b0021c001c008700450021c2e2c0087017b0021c06ec008700050021c06dc00870b550021c20b416b5001b858d8006e000e001b80228006e1716001b80bb8006e02f6001b80dd8006e102e001b82128006e08b6001b82228006e091a001b82af8006e1152001b84138006e01a6001b85ac8006e0b72001b841b8006e075e001b84a58279200270b1b0009c06bc0027080b0009c10840027041d0009c1064002704150009c2e2c002701770009c05ec002701bb0009c00140027085b0009c0664002708170009c1094002706750009c0b9c002702e50009c0ba40027040f0009c1fec002700d30009c1eec002701010009c220c002704130009c126c002704170009c106c0027041f0009c116c002709e50009c11140027010f0009c044414f5000780c58001e035e000780038004e0026001b80168017200270b1b0009c00140027085b0009c001c0027014f0009c29140027041d0009c10840027047d0009c157c002701af0009c2adc002701450009c14e4002704110009c2e2c0027080f0009c064400270b7f0009c105c0027041b0009c107c002701b70009c205c002704250009c0824002703b50009c004c0037001b0021c226400870bd50021c2594008700af0021c17fc0087082d0021c108c008704890021c07ec008701a900964006e1636001b80d78006e000a001b82c38006e1016001b82f28006e003208108009c2c6c002700050009c216c002700070009c05140027014f0009c082400270a450009c1074002704210009c11f40027055f0009c081c002707bb0009c2e2c0027080f0009c07e4002701910009c06bc002701b70009c06640027046f0009c10ac002704290009c109c002704250009c006c00270b6b0009c0684002708990009c2474002708110009c004c0087082d0021c108c008701710021c00d4008700630021c0344008708130021c080c008701a90021c0364008701250021c03ec0087098f0021c0554008709b103df400d6163600358215800d617160035823e800d60abe00358211800d602e2003580db800d6105a00358212800d6076a003580d7800d6156e0035842d800d603320035840b800d608de00358213800d60346003581de800d615120035853c800d610c6003580d68128a00270b1b0009c001c002701910009c216c0027014f0009c001400270b8b0009c2dac0027091d0009c2044002701af0009c006c002708990009c29140027041d0009c1084002701450009c081c002707bb0009c203c002701f90009c205c0027064104c54001e1636000783508001e0316000780d78001e000a000785c58001e0856000781e98001e084e000781e88001e08de000782148001e084a000780098001e02f2000782d78001e07d2000783e88001e147a000780c68001e00860007802e8001e1222000782528001e095a000780cd8001e00c2000781d98001e005200078003800d6166e003580fb800d603da0035820c800d602420035805c800d6013e0035820e800d612b6003583ab800d6160600358210800d6006a05588003c2c6c000f04250003c0184000f00290003c0ecc000f0b8b0003c004c000f01790003c109c000f03d10003c0fa4000f01af0003c062c000f005d0003c2444000f04a50003c066c000f04ad0003c243c000f01a70003c010c000f042b0003c0f4c000f046f0003c28f4000f018d0003c16bc000f068b0003c1f44000f07c50003c216c000f00050003c2dfc000f04170003c1a84000f01990003c1e24000f04290003c01bc000f04190003c2dbc000f07f90003c01cc000f00070034c165400d304310034c084400d3020d0034c00cc00d304210034c02e400d309270034c1eec00d306230034c13a400d3047d0034c01a413450073858d801ce084a007381d9801ce10b6007380cc801ce0a160073802b8133a00df0b1b0037c1a8400df01af0037c216c00df01990037c109400df041d0037c14dc00df04210037c027c00df00070037c2adc00df050b0037c172400df04dd0037c02fc00df00f30037c042c10ed0061858d801861716006180098018602f2006182138018607a2006181f480186035e006180c58018600ba0061848880186094a006180cd80186095a0061804a80186031200618021801860856006181e98018608de0061851e80186031a006182d7801860b16006183e880186106a006180028018610b6006183c480186084a006185248018616d2006180e080186038e006180e580186083a006181d8801860f7600618090801860172006180e18018608420061804f8018608fa0061831d8018609b20061808c81faa00bb0b1b002ec10ac00bb03d3002ec109c00bb046f002ec2e2c00bb0179002ec28f400bb03e9002ec1f1400bb03d1002ec120c00bb07df002ec2e7c00bb005d0030c124c00c304fb0030c128400c307d30030c126400c309930030c2c6400c304950030c0f7c00c306990030c04a409e1005d858d801761716005d80bc801760856005d82138017602ea005d80b9801760dd6005d847e801761116005d83d9801760d5207b48021c2c6c0087042b0021c0f4c008704270021c11bc00870b8b0021c05e400870a3d0021c0634008703e90021c1f14008705af0021c216c008700050021c2dfc008704170021c062c008701b70021c0f44008704250021c1e1c008701f30021c0814008704210021c23ec008701ff0021c010c00bb0185002ec1f7c00bb0911002ec129400bb04ad002ec066c00bb0431002ec001c00bb0909002ec015c0a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x48b0031c1ea400c700590031c0ebc00c709bb025a4012616360049821480126006200498069801260d420049842d8012603320049840b80126084e0049821280126009200638031801a600ee0069803d801a610ae00698362801a6011a08c48031c2c6c00c704290031c00c400c706a10031c2e2c00c7042b0031c153400c704070031c067c00c704410031c05ac09e90061858d80186000e006182158018607a6006182138018608de0061851e80186031a006185ac801861716006180b8801860b0e0061821480186006200618069801860302006180d780186000a0061842d801860332006181e88018609520061852080186171e006181b7801860d820061804e80186001e0061806b801861596) (ReplayFast.packedGroup 2 0x930b1b0024c107c0093045b0024c1114009306f70024c161c009304290024c00c40093042b0024c0f4c009304270024c11bc00930a3d0024c0634009304250024c0ec4009300070024c216c009301990024c205c009307890024c2d64009300610024c012400c7082b0031c1a8c00c701030031c1bbc00c7))))
def a18 : List (Nat × Nat) := [(3,0x5540e201c403e010), (9,0xaa81c408083e015009c038818005201c), (13,0x155038810107c02a013807103000a403e018), (26,0x75635887100fc079038819405a01f), (33,0x1c407081f8058018), (36,0x1a1caa81c408003fc1c00a804e02000f207103000a403e01d), (46,0x1c407c83c013c09c), (55,0x65f0e203f81c00c803881a00c2058014808003e019), (57,0x1c40340160052024010007c032008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2584da800960ece0025807f80096035607208007c2c6c001f041f0007c116c001f056d0007c2264001f00070007c0294001f01a10007c2e2c001f04290007c00c4001f00690007c003c004b00250019c10b40067055f0019c11f4006704410019c10dc006707db0019c1c1c00670121058f40096163600258003800961132002582148009600620025800780096083e002580d08009600d200258052800960d42002585c580096036e0025842d8009603320025840b80096024600258026800961386002584b78009608820025821b800961052002582af80096109a0b328007c003c004b08ef0012c00dc12e1001b800d80096004a0033803f800ce012a025c8012c2c6c004b00050012c006c004b083d0012c105c004b041b0012c107c004b045b0012c001c004b06a10012c2e2c004b085b0012c0664004b08170012c10a4004b04250012c0094006707d50019c0d14006703290019c0ad4006704450019c23ec006700310019c01140067055f0019c0c8c0067002b0019c0cf400670033001dc0d1c00770b01001dc040400770a99001dc139c00770a5b001dc1b04007709a1001dc122c007703af04a5400ae1636002b8003800ae001a002b8022800ae0852002b8018800ae10b6002b80cc800ae0f12002b8212800ae003a002b804b800ae15f2002b83d5800ae096e002b8015800ee08ea003b802f82bfa00670b1b0019c0014006705870019c10840067041d0019c1064006708070019c2e2c006703290019c23ec006703230019c01140067085b0019c0664006704290019c1f6c006708090019c0cdc0067019d0019c2bec127d0025858d8009600360025829d80096000e002580d780096000a002585c580096036e0025842d8009603320025840b80096085200258212800960bce0025859c8009604c20025812b800960cfe002582f88009611f600258403800960062002582928009608320025800680096083a0025821080096156e002584308009604c6002585408009615320025851581d7200370b1b000dc001c003706a1000dc001400370b8b000dc06dc0037085b000dc066400370817000dc1e2400370429000dc1094003703b1000dc006c004b007f0012c0254004b05870012c0a34004b067f0012c09cc004b028b0012c034c004b040f0012c23ec004b07bb0012c104c004b02670012c105c004b03a30012c106c004b041f0012c116c004b04450012c157c004b00250019c2d84006706bb0019c247c006704370019c1614006704cf0019c016c0067010f0019c0154006700490019c0a14006707db0019c20a400670b0104d04009616360025822d80096088a002582af8009607460025806980096084a002581d880096000e00258350800961716002580db8009610b6002580cc800960856002581e980096084e002581e880096102e00258237800960852002580c6800961472002580dd800960022002584168009600660025801d800961106002582c2800960b42002580878133a00370b1b000dc001c00370005000dc2e2c0037085b000dc06640037042b000dc0f4c0037046f000dc109c0037001b0012c28f4004b018d0012c00940087042d0021c157c00870043002cc179c00b30445002cc22a400b30379002cc0b9c00b3045b002cc23ec00b3041f002cc0d9400b3041b002cc0e8c00b30b57002cc105c00b30413002cc103c00b30b5d002cc14fc00b300db002cc033c00b30b61030f4010e1636004382168010e0abe0043823e8010e08420043820e8010e08320043820a8010e0822004380038010e0d42004380028010e10b6004380cc8010e0f12004382148010e084a0043814b8010e0cfe004382f88010e081e004383fd8010e0ff2004380068010e16ae004382098010e082e0043820d8010e083e004385a38010e159e004385b08010e123e004384698010e11960043802c8143a004b0b1b0012c10ac004b03d30012c109c004b046f0012c006c004b0a3d0012c0634004b04250012c0ec4004b00070012c1a84004b0b8b0012c06dc004b085b0012c0664004b08170012c1e24004b04290012c034c004b00430012c0e8c004b0b610012c1aec004b091f0012c1614004b04cf0012c0164004b005b0012c043c004b00550012c232c004b06750012c103c004b04130012c105c004b041b0012c107c004b045b0012c009400c305e70030c111400c302d70030c157c00c300490030c0b7400c307db0030c20a400c30b0104d040126012e062c8012c2c6c004b085b0012c0664004b05f10012c0094009304110024c2a44009304150024c10840093041d020c4010e1636004380028010e17160043842d8010e00860049833a801260ff60049820c80126083a00498210801260b0e004982f38012604860049847d8090200870b1b0021c00140087085b0021c1624008704170021c106c0087041f0021c034c0087042b0021c0f4c008704270021c11bc0087001b0021c28f40087018d0021c1094008703b10021c001c00870b8b0021c205c008700430024c04040093011d0024c220c009305b90024c126c009304fd0024c0ebc009307bb0024c252c0093098b0024c2794009304210024c179c0093041d0024c19fc0093041903fd4010e1636004380028010e10b6004382c48010e082e0043820d8010e083e0043822d8010e0856004381e98010e084e004382378010e00360043851e8010e031a004380c58010e035e004385c58010e0086004982c380126088a0049824680126104e004980248018600c200758034801d60882007580b5801d600c600758411801d607b6007583d3801d615aa007581e5813ba00d30b1b0034c001c00d3085b0034c066400d3009705654018e1636006385c58018e11f6006382378018e0856006382138018e0fb6006383698018e1366006383b38018e0aa6006381f08125200c30b1b0030c116c00c300070030c060400c301af0030c001400c3085b0030c066400c304270030c0f4400c3046f0030c12a400c30a410030c2e6400c303730030c245c1595) (ReplayFast.packedGroup 3 0x4270019c048c006700d30019c13f400670b610019c247c006705bb0019c27ac006705850019c01dc0067082b0019c133c00670b350019c016c0aa1000f858d8003e1132000f80028003e10b6000f8007800ce08360033820b800ce0826003382c4800ce16be05288012c2c6c004b04250012c0ec4004b08990012c0294004b01af0012c216c004b01990012c205c004b04290012c1084004b047d0012c164c004b0ab70012c157c004b042d0012c034c004b08550012c228c004b09db0012c2cfc004b00250019c14d400670a4d0019c1184006700f701fe400961636002585c58009602ee002580d78009608420025855b800961132002580d08009608de0025821580096084e002583ed800960da6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8578800ee0762003b8052800ee035e003b83c4800ee0c76003b801d8010e08820043801b8010e0e0e0043805c8168a00770899001dc282c0c590037858d800de1716003780bb800de0d9a00378031800de07b60ad48019c2c6c006704250019c0ec4006708990019c001c006700a50019c1a840067085b0019c0664006708170019c10a40067) (ReplayFast.packedGroup 1 0xee1636003b8216800ee0abe003b823e800ee083e003b83a8800ee08b6003b8003800ee084a003b8214800ee10b6003b80cc800ee1132))))
def a19 : List (Nat × Nat) := [(7,0x2aa07101f007103080a403e01d), (13,0x2aa07101f00a8038818003e018), (18,0x34487101f007103080a403e011), (21,0x155038807102780b403e01d), (25,0xd5e5540e201e40e206101680a404801f), (27,0x3880ff078033c15e084), (29,0x73f34395503880f805782000f007103080b405201f), (49,0x7102000ff07803a819e0af)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a3002fc000400bf0047002fc109400bf0029002fc0ecc00bf0835002fc1a8400bf018b002fc066400bf07a3002fc1e2400bf042b002fc10a400bf005f0035c01fc00d704450035c0e3400d7045b0035c107c00d7041b0035c105c00d704130035c103c00d70b4b0035c19cc00d709830035c025c00d7040d0035c2cec00d7048f0035c1fbc00d7096b0035c0e1c00d705110035c1ce400d7097b0035c014400d700690035c020c00d700870035c01ac00eb08a7003ac2b4400eb038f003ac119400eb0597003ac16ec0ab9005f858d8017e084a005f80148017e0002005f82148017e0766005f839e8017e008e005f83c48017e0c92005f82168017e1716005f82158017e05ce005f833a8017e08f2005f816d8017e081e005f84718017e02c2005f82098017e082e005f820d8017e083e005f85a28017e0e0e005f84808017e0cd6005f81f68254200930b1b0024c11f4009304210024c1074009304190024c00140093085b0024c1624009307fb0024c105c009309430024c19d40093041b0024c01fc0093041f0024c111408b50033858d800ce003600338003800ce000200338023800ce084a00338014800ce07660033841a800ce0aee00338350800ce10b6003380cc800ce0f1200338215800ce085200338069800ce0066004981d18012600e60049856c80126099e004984538012616c2004982dd8012601560049802b8012600b60049848f80126124200498288801260e720049823a8012601060049852f8012608ca004981e08115a00670b1b0019c1094006700070019c006c006700d30019c0184006700010019c216c006701990019c011c0067072f0019c00cc009301810024c06bc009300050024c1624009304170024c106c0093041f0024c116c00930049002fc1f9c00bf011d002fc108400bf0441002fc107400bf0419002fc1fec00bf0675002fc01fc00bf0445002fc123400bf0827002fc01a400bf0b990254401261636004980028012610b6004982c480126082e0049820d80126083e0049822d80126084a00498003801260036004980698012600c20049800080126033200498023801260e5e00498019801260766004985c580126102e0049827e801260f76004980248017e0842005f820e8017e0832005f83fd8017e0cea005f803f8017e088a005f82468017e00be0075847d801d606ba00758034801d6104e00758080801d60ebe00758306801d61106007582e9801d6021e05a08034c2c6c00d30b8b0034c10ac00d303d30034c109c00d301770034c05c400d3082504d940186003a0061804b825fa00bf0b1b002fc108400bf041d002fc106400bf0007002fc060400bf01af002fc001400bf0b8b002fc216c00bf0199002fc205c00bf04a9002fc112c00bf0997002fc210400bf0437002fc027415a50049858d801260002004985c580126036e0049842d8012603320049840b80126084a0049823e8012610c2004982af80126084600498463801260202004981d7801260ba60049802b82532006700470019c1e24006704290019c00c40067050504994006e1636001b80038006e0316001b80d78006e000a001b85c58006e10b6001b80cc8006e00360033844c800ce00660049841e80126082e0049820d80126083e0049822d801260ada004980248017e085a005f81308017e0656005f82af8017e0fe2005f847d8017e08fa005f815c8017e064a005f80158017e0882005f801b8017e0e0e005f80908275200930b1b0024c20d4009300330024c14ec009306710024c006c009308990024c001c009300a50024c0604009306a10024c06bc009300050024c2e2c0093085b0024c06640093042b0024c0f4c009304290024c109c009304250024c048c00930049002fc065400bf04a9002fc016400bf07f5002fc201c00bf0419002fc107400bf0421002fc11f400bf0593002fc277400bf0177002fc05c400bf0a8d002fc017c00c300950030c209400c3043d0030c26cc00c3025b0030c02dc00c3001d0030c2b1400c304610030c1aac00c305550030c03dc12e9005f858d8017e0246005f842d8017e0332005f80528017e1132005f84ee8017e151a005f82c98017e08fa005f80d78017e0302005f80ca8017e0952005f83508017e0316005f82148017e084a005f821f8017e006e005f81598017e016e005f800e8017e158a005f82308017e0d56005f82aa8017e01ee0974801bc2c6c006f0b8b001bc05dc006f042b001bc0f4c006f0427001bc00dc00bf09b3002fc018c00bf03c5002fc0f5400bf04eb03d34016616360059809180166000a0059841e80166082e0059820d80166083e0059844c80166000e0059805280166034200598350801661716005980db8016610b6005980cc801660852005984e680166007600598015801660abe005982108016608820059820e801660832005984038016613a20059841480166086e0059857d8296200930b1b0024c001400930b8b0024c2464009304190024c1074009304210024c00ec009300430024c0254009302570024c23ec04a90043858d8010e000a0043842d8010e055a004380a180aba007706a1001dc10a400770ac10556400ce16360033800d800ce113200338003800ce014a003380d7800ce000a0033842d800ce033200338214800ce084a00338012800ce083a0033820c800ce001e0033804a800ce0cfe0033823b800ce081e003383fd800ce0ff200338471800ce082600338225800ce15e20033820b800ce08360033820f800ce0066003b801d8010e0242004383838010e006e004381438010e016e004383168010e007e0acc8007c2c6c001f000f0021c001c008700250021c1074008704190021c2264008700a50021c06bc008700050021c216c008701990021c10a4008704250021c19d4008704790021c103c008707fb0021c1fe4008708e30021c104c0087044b0021c2bc4008704170021c106c0087041f0021c00cc0087003b0021c0484008707070021c00dc008702e10021c02dc0087062d0021c00fc1599) (ReplayFast.packedGroup 3 0xb1b002dc109400b70029002dc001c00b70001002dc10a400b703b3002dc061400b7042d002dc157c00b70049002dc1cf400b70047002dc1e2400b70649002dc0e8c00b706a1002dc2e2c00b7085b002dc066400b7042b002dc0b9c00b702f1002dc19d400b702db002dc103c00b70161002dc104c00b70417002dc106c00b7041f002dc01ac00b702f5002dc249c00b706bd002dc2d2400b70acf002dc156c00b704cf002dc2d8400b70465002dc016c00eb07af003ac020c0a21006b858d801ae1716006b8215801ae1202006b8335801ae07da0950802fc2c6c00bf01af002fc001c00bf0181002fc216c00bf001b002fc061400bf0033002fc10b400bf055f002fc012400bf0195002fc12a400bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3380d7800ce10b6003383c4800ce085600338214800ce084a003380198016e085a005b82af8016e0092005b80ca8016e0746005b82548016e00be005b802d801ae00fe006b8222801ae08b6006b820f801ae0836006b820b801ae0826006b8207801ae1696006b84c1801ae01de006b8076801ae1676006b85b0801ae0a22006b804181a7a00b7) (ReplayFast.packedGroup 1 0xce163600338003800ce003600338023800ce030a003380c0800ce106a00338350800ce0316))))
def a20 : List (Nat × Nat) := [(7,0x5540e203e015009c038818405201f), (13,0x15503880f805401c403e018), (25,0x2aa07101f00a8038818005201f), (27,0x7101fe0f006782bc13c09c), (29,0xd625540e203e0100061028007c03a011), (33,0x3880a804e00b005001c), (36,0x381155038809803000b003e011), (44,0xaa81c407c01e40e206101680a003e01d), (48,0x3881a009e037014807c032011), (52,0x1c407f833c15e09d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80528002e0016001b80008006e00d2001b800d800be0832002f848c800be1426002f819a800be0242002f805c813620037041d000dc14dc00370421000dc11f400370ab7000dc157c003705cd02114002e1636000b80018002e1716000b80078002e02f2000b82138002e07a2000b81f48002e035e000b80c58002e00ba000b84888002e094a000b80cd8002e095a000b804a8002e0312000b82158002e07a6000b82378002e147a000b83e88002e000e000b80028002e10b6000b80cc8002e0dc2000b80058006e04ae001b81318006e04b2001b847d8006e0242001b82e68006e0a4a001b805e8259a00170b1b0005c001c001700030005c02940017000f0005c2e2c001701af0005c062c0017005d0005c243c001701a70005c10ac001703d30005c109c0017046f0005c05e400170a3d0005c0634001700050005c216c001701990005c10a4001704250005c0ec40017001b0005c1064001707fb0005c1fe400170b610005c247c001709eb0005c1614001700510005c133c001704750005c01540017000b04b84006e1636001b82128006e0762001b80038006e0006001b80528006e1716001b80078006e02f2001b82138006e07a2001b81f48006e035e001b80c58006e00ba001b84888006e094a001b80cd8006e095a001b82158006e07a6001b82378006e147a001b80c68006e0fa2001b842d8006e0332001b820e8006e0a6e001b82108006e08fa001b855b8006e0abe001b82118006e141e001b82e68006e018a099a8001c2c6c00070b8b0001c003c000701790001c109c000703d10001c0fa4000701af0001c062c0007005d0001c2444000704a50001c066c000704ad0001c243c000701a70001c10ac000703d30001c11bc00070a3d0001c0634000707c50001c001c000700050001c06dc0007085b0001c0664000704250001c1e1c000704210001c1074000704190001c006c000700010001c2464000703310001c028c000700030017c160c005f002f0285400061636000182128000600520001842d80006033200018000800ce0a3a00338039800ce00820033802b800ce074a0033838d800ce0fee0474800dc2c6c00370b8b000dc06dc0037000f000dc1e1c00370421000dc107400370419000dc0fa400370179000dc109c003703d1000dc06bc0037018b000dc017400370911000dc12b40037042b000dc0f4c0037046f000dc28f40037018d000dc025400370189000dc1f1400370007000dc00140037085b000dc066400370425000dc0974003706e1000dc09e4003703b1000dc1fec003700a3000dc160c0037005504a74003e1636000f80038003e0d42000f80028003e10b6000f80cc8003e084a000f800d8003e030a000f80148003e008e000f80198003e014a000f80348003e00ee000f82168003e0abe000f823e8003e0842000f820e8003e0832000f8007800fe107a003f8403800fe1232003f820b800fe1286003f833a800fe0836003f820f800fe003a003f819f800fe00f6003f803c800fe01b6003f81d4800fe069e003f8090800fe0172003f850e800fe13fe003f85a1800fe1252003f8020800fe12420984800ec011c003b001d001fc1854007f003f04d24003e1636000f800d8003e0066000f803b8003e000e000f80528003e00d2000f842d8003e0332000f85698003e008e000f82128003e0766000f80c28003e0d42000f80c58003e000a000f80008003e001e007d83b2801f60a8e007d803d801f60836007d820b801f60826007d85a58162200f7042d003dc157c00f7047d003dc1a8400f7041f003dc110400f7045b003dc15b400f70079003dc1c1c00f70121003dc02e400f70a1d003dc192c00f70695003dc16b400f7010d0363401e61636007985c5801e60856007981e9801e608de00798213801e602ee007980b8801e60da600798412801e60f6e0780803bc2c6c00ef0007003bc029400ef0069003bc068400ef0047003bc15dc00ef0005003bc2e2c00ef01b7003bc216c00ef0199003bc205c00ef0123003bc019c00ef0965003bc02bc00ef083d003bc105c00ef041b003bc107c00ef04d9003bc02dc00ef006b003bc107400ef0419003bc201c00ef0919003bc27ec00ef055f003bc20b400ef00b50211401ae1636006b85c5801ae036e006b8210801ae136a006b829a801ae08fa006b84148157a00d30b1b0034c216c00d301990034c02fc00d300c30034c02f413110033858d800ce0036003380c2800ce000e003385c5800ce036e00338019801a600d2006b8216801ae07fe006b81a2801ae0abe006b82f2801ae0092006b802f80ae200d30b1b0034c001400d300330034c20f400d304170034c106c00d3041f0034c116c00d300070034c006c00d300470034c016c00d3005f0034c01ac00d3007f0034c111400d303430034c157c00d307bb0034c01a400ef0347003bc2c0400eb0b1b003ac109400eb0101003ac001c00eb0047003ac0ecc00eb0817003ac10a400eb075f003ac183400eb04e7003ac168400eb093d003ac23a400eb010b0490401a6163600698002801a600fe006982c3801a608420069820e801a6083200698403801a6035e00698003801a603020069842d801a6032a00698254801a60aee00698350801a61716006980cc801a60f1200698215801a6085200698212801a602ee006980b8801a600d20075819e801d616160075819b801d60bc6007583e081dca00d70b1b0035c016c00d704250035c00a400d703b30035c1a8400d701af0035c001400d70b8b0035c06dc00d7085b0035c066400d708170035c10a400d702b50035c19d400d708070035c106400d7041d0035c108400d7047d0035c2adc00d708610035c29fc00d70ab10035c157c00d704230035c068c00d701010035c1d7c00d70a870035c230c00d705990035c043400d70403032d4017e084a005f80148017e0766005f82148017e1256073c802dc2c6c00b701af002dc001400b70919002dc106400b7041d002dc108400b70587002dc202c00b705e5002dc00640085) (ReplayFast.packedGroup 3 0x1b7000dc066400370427000dc0f440037046f000dc10a400370861000dc290c00370421000dc107400370419000dc201c0037067f000dc1b84003705e7000dc00ac00370a41000dc0dcc00370437000dc202400370afb000dc0674127d000f80028003e1672000f80228003e0592000f804a809ca00170b1b0005c2e2c0017080f0005c216c001701450005c0014001703510005c179c04c90003858d8000e000e000380c58000e035e000380028000e17160003842d8000e0332000382158000e07a6000382138000e07a2000382378000e084a000380078000e02f2000381f48000e0fa20003802e8000e147a000384878000e1222000380c68000e034e000382528000e095a000380cd8000e0006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f842d800be0006002f80a2800be0322002f8002800be102e002f833f800be04ee002f8403800be0202002f808e800be1532002f820c800be09ce002f820e800be0842002f851581d7200370b1b000dc06bc00370007000dc000c00370191000dc216c00370145000dc003c0037000b000dc00140037083d000dc105c0037041b000dc2e2c0037) (ReplayFast.packedGroup 0 0xbe1636002f8003800be001a002f8214800be0062002f8212800be076a))))
def a21 : List (Nat × Nat) := [(0,0x5540e201a00b0029010007c032011), (1,0x5540e202a00e201f), (5,0x1c40548180058018), (7,0x1c407802b80c0028010807c030011), (13,0x2aa07101fe09c038818003e018), (14,0x15500e206102780f806002d00f806402c011), (23,0x2aa07101fc0f804c01e40e202d010007c03a018), (45,0x1c405401e40e206001600a003e019), (47,0x155038802d00f8074032011), (52,0x1550388161028007c032011), (53,0x1a2438816007002000fc079038813804001f), (58,0x3ab1c0cd5e5540e2038010007f03c81c403e019), (59,0x1550388079038818403e019), (60,0xe203fc19e09d), (61,0xd0e1c40b003e013a07803881900c2050027008003e019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x18b001fc000c007f0033001fc002c007f0899001fc001c007f00a5001fc20d4007f0005001fc216c007f0145001fc14e4007f0411001fc19c4007f0191001fc1a84007f0199001fc10a4007f0425001fc048c007f0059001fc0b2c007f0675001fc10fc007f07bb001fc201c007f0419001fc1074007f0421001fc11f4007f09dd001fc2a34007f003f0022c02dc008b04610022c2b14008b09750022c03dc1515003f858d800fe10b6003f80cc800fe000e003f80d7800fe0316003f8001800fe0066003f8005800fe014a003f844c800fe0246003f801d800fe0322003f8002800fe00b2003f833a800fe100e003f820c800fe083a003f8210800fe13ba003f80dc800fe0342003f80a2800fe1716003f8214800fe058e003f8035800fe0fb6003f805e800fe018e003f84d3814ca00770b1b001dc001c007701af001dc062c00770003001dc00cc0077000b001dc029400770b8b001dc203c0077085b001dc051400770191001dc001400770919001dc0d4c007702bd001dc106400770123001dc10740077003b0210400ce005a005c8005c2c6c0017000b0019c0014006700030019c06440067083d0019c105c0067041b0019c107c0067045b0019c216c006701450019c00cc007f007f001fc0ddc007f0445001fc0de4007f07bb001fc157c007f003f0022c0dec008b0b01003a400fe1636003f8001800fe0322003f8002800fe00fe003f82c3800fe0842003f820e800fe0832003f8403800fe1716003f8407800fe10b6003f80a2800fe06a2003f8003800fe0016003f8023800fe107a003f820b800fe0836003f82bb800fe0d42003f80cc800fe0f12003f8215800fe0852003f8212800fe02ee003f803c800fe025a003f8220800fe07ba003f8585800fe0ee2036e8019c2c6c006700070019c002c006700470019c061400670b8b0019c000c0067080f0019c216c006701450019c0644006701af0019c0014006701b70019c06640067042b0019c0f4c006708170019c10940067002f0019c017c006702c90019c19d4006708070019c10640067041d0019c108400670ab70019c218400670ab10019c29fc006702cf0019c0fac006708ed0019c2a1c006701830019c042c0067010d0019c1c8c1275002f8002800be0a72002f8224800be128602bc8005c2c6c0017085b0005c000c001701450005c062c001701af0005c006c0017005d0005c002c001d001b80028006e00fe001b804a809ca001f0b1b0007c0014001f0b8b0007c0de4001f05e7013a4002e1636000b800d8002e035e000b80038002e0006000b80c88002e10b6000b80a28002e001e000b8005800be000a002f85c5800be0066002f82f3800be005e02428019c2c6c006700050019c000c006701910019c20f4006704170019c106c0067041f0019c116c0067085b0019c0514006700070019c0664006704270019c0f440067046f0019c0ddc006705870019c111400670a410019c0dec006707bb0019c10dc0067011d0019c281c1565) (ReplayFast.packedGroup 4 0x45b0005c15b4001707a10005c00cc0017000b0006c0294001b08990006c00340057002b001dc00a400770077001dc01a40077042d001dc0d4c0077055f001dc007400770375001dc01ec00770079001dc036c007703a9001dc10bc00770121001dc02e400770a1d001dc27fc00770b43001dc24a400770041001dc24841309002b858d800ae001a002b804a800ae035e002b80c5800ae0006002b8019800ae0016002b844c800ae000e002b8052800ae106a002b8002800ae10b6002b80a2800ae0a72002b8208800ae0ce2002b85c5800ae101e002b80c8800ae0d42002b80cc800ae0856002b8214800ae084a002b8132800ae0cfe002b821e800ae04ea002b8403800ae0246002b820c800ae083a002b8210800ae13ba002b80bb800ae00f2002b8096800ae04e2002b81ee800ae016e002b83b8800ae158a002b8410809ba001b0b1b0006c06bc001b018b0006c000c001b00330006c002c001b08990006c0014001b01910006c20f4001b04170006c106c001b041f0006c116c001b056d0006c1e84001b085b0006c0514001b00070006c0664001b04290006c00ec001b003f0006c10b4001b02cd0006c157c001b00310006c00ac001b047d0006c0dd4001b04210006c1074001b04190006c201c001b000d0022c10bc008b012104ea400361636000d800680116000a004585c58011610b6004580cc801161012004583ed80116033a004581b88011615f6065c801fc2c6c007f003b001fc06bc007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f50015c037c0057042d0015c2ffc005700310015c034c005701010015c047400570a990015c1764005704fd0015c20ac0057039f0015c15840057067103a6400361636000d8002800361716000d842d800360856000d8214800360952000d836b8003602f605dc8005c2c6c001700050005c216c00170bad0005c2f2400170147036b4001e1636000780018001e035e000782158001e07a6000782138001e07a2000782378001e0b0e000784058001e175a000780ae8001e003200078481823d200070b1b0001c1a840007018b0001c06bc000700050001c2e2c0007085b0001c0664000704250001c001c000700030005c0644001701450005c203c0017083d0005c105c0017041b0005c107c0017) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b0003c0174000f00030003c1a84000f00050003c216c000f01990003c205c000f07a30003c10a4000f04250003c2dfc000f04170003c106c000f041f0003c001c001704210005c1074001704190005c105400170b6f0005c2cdc001704110005c0654001703a30005c0644001703b10005c002c005300290015c0034005701470015c20c40057) (ReplayFast.packedGroup 0 0xb802b82532000f0b1b0003c06bc000f))))))
def a22 : List (Nat × Nat) := [(1,0x2aa07100e201f), (3,0x38809c038818003e010), (5,0x4a406e02900f8064028011), (6,0x15543880f005702b0150060), (7,0x3880f805701e00c0018), (13,0x1c405702740c0018), (23,0x5540e202b815809c04c00b003e011), (25,0x1c407c83c015209e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1542 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1542 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1542 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1542 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1542 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1542 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1542 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1542 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1542 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1542 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1542 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1542 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1542 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1542 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1542 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1542 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1542 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1542 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1542 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1542 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1542 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1542 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1542 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1542 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1542 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1542 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1542 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1542 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1542 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1542 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1542 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1542 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1542 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1542 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1542 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1542 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1542 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1542 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1542 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1542 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1542 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1542 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1542 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1542 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1542 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1542 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1542 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1542 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1542 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1542 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1542 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1542 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1542 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1542 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1542 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1542 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1542 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1542 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1542 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1542 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1542 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1542 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1542 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1542 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1542 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1542 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1542 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1542 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1542 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1542 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1542 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1542 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1542 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1542 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1542 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1542 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1542 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1542 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1542 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1542 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1542 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1542 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1542 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1542 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1542 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1542 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1542 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1542 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1542 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1542 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1542 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1542 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1542 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1542 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1542 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1542 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1542 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1542 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1542 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1542 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1542 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1542 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 28, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1542 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6556) : outRef i%2≠0 → outRef i/2<1542 ∧ newAt (outRef i/2)=i := by
  by_cases he0_51 : i<3264
  · by_cases he0_25 : i<1600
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
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
    · by_cases he25_38 : i<2432
      · by_cases he25_31 : i<1984
        · by_cases he25_28 : i<1792
          · by_cases he25_26 : i<1664
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
        · by_cases he31_34 : i<2176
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
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
      · by_cases he38_44 : i<2816
        · by_cases he38_41 : i<2624
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
        · by_cases he44_47 : i<3008
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
          · by_cases he47_49 : i<3136
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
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
  · by_cases he51_77 : i<4928
    · by_cases he51_64 : i<4096
      · by_cases he51_57 : i<3648
        · by_cases he51_54 : i<3456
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
          · by_cases he54_55 : i<3520
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
        · by_cases he57_60 : i<3840
          · by_cases he57_58 : i<3712
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
          · by_cases he60_62 : i<3968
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
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
      · by_cases he64_70 : i<4480
        · by_cases he64_67 : i<4288
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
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
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
    · by_cases he77_90 : i<5760
      · by_cases he77_83 : i<5312
        · by_cases he77_80 : i<5120
          · by_cases he77_78 : i<4992
            · have h := routePg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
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
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
        · by_cases he83_86 : i<5504
          · by_cases he83_84 : i<5376
            · have h := routePg83 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
      · by_cases he90_96 : i<6144
        · by_cases he90_93 : i<5952
          · by_cases he90_91 : i<5824
            · have h := routePg90 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_94 : i<6016
            · have h := routePg93 ⟨i-5952,by omega⟩
              rw [show 5952+(i-5952)=i by omega] at h
              exact h
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
        · by_cases he96_99 : i<6336
          · by_cases he96_97 : i<6208
            · have h := routePg96 ⟨i-6144,by omega⟩
              rw [show 6144+(i-6144)=i by omega] at h
              exact h
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6556 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6556 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6556 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6556 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6556 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6556 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6556 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6556 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6556 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6556 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6556 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6556 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6556 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6556 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6556 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6556 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6556 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6556 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6556 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6556 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6556 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6556 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6556 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6556 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 6, newAt (1536+i.val)<6556 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1542) : newAt i<6556 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := newPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
