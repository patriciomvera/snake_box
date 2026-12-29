import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x18a49b5327864c192c9e327885d72e18b85186c99f8dc235b8d08481227447e8d6a3412edc3920e588220e44ab50ba42e80b98aad8d0081c228017c225017a224489005e46d10948483057815d0b1846c11ac38f0e5c0d403440d00e343870e180cd03302b80acc2b2098c25d09680c2 else 0x417a3b08e5a3818d7c85f2180ef521d48ac3c948a53c908a9490c6cc1a850051a806b443b06b33f806bc462c6ba3fbc6983fb86ad8e563808dce35e8d1518e122448c3c623948dfe3728d10ec6415d0530be10510bdd0508dfa3718d0d00609e827509dcf1f0628f17062067128745f9) else (if page < 3 then 0x1b886e158946e51b9167f588161f1ba16ea588d62259ed67a8e1a34b119c46512723a959f43060c15643590019557a0191577d5c757055c004155b856ce3b28e9e3988e0e3768d863483428d0b34e8dd34928dad36bcdb636e123d32fd308464a3b18e0a3758d80a8440e4ac0417cabb else (if page < 4 then 0x5a310ff4435692440968b609d0fe5a4510a5a4102858d9023408982458d102460fe3f68f3e3c58efa3ab8e1e3798d9234c37a0dec5cd973a5cdd7963354ce33390cd45c04cdf338a3e22f54bda2f80bd45a20bd95db96812f4d6842f797aa5a0d7992940a6158b0a5a5daca5c5e0c6ee else 0x8ebe39f8e2e37d8da241b906640f8fd63d28f223b88eba39e8e2a37c8d3d420508942f50854335ece418903a3e88f463c08ede39d8e2637b8d9979e4cf93494cfd3484d2d84690363d08efe3b68eb239c8dea34d497d2604991740499526761298725c3971046d91cb5c4d843616d100))) else (if page < 7 then (if page < 6 then 0x6b35d896b2da427649a3e7629a3d68f1d867105c3568b9a2a709dc227085b1e6f15bbc6f119a966a1bba6ecd9a666959a46c51b136c41b0f6b7dad76b1dad56b25ac46b0d99c66699996661a1768595565585801555d5626009806625d804601d898626641d907241a90423d38f263c2 else 0x4f7d3dc50e943d50dd43f50e543c50f943b75dd2f54ba53534d593504d653524d5535482edfde80edcfc7f01d0681b5d0580c5c407e25c398049bc86f19b508051b4e8041b4c8031adb6955f8b694df846945f7f77e1c8e7289ca17b05cb0778de6a70bdbbd7911b3a7929e456cd1e41) else (if page < 8 then 0x7bca2638a722608aede9d7a9a2477ab5e9c8931ea58a25ea98929ea87889e2b788621c7879e2678a5e288861d2e749a21574a9d297491d2b8969d2588456c15b096c95b1572a8935bcf6f55b548851ae16965a58695e1f357415d757561da54e60e37b360eb7b4e07185160e278d53db else (if page < 9 then 0x2b14a6422cc8351bdc4a10ea43070a1419687061c2871a1c7872a30a87121c88b5a1cc8b5e3048c161808af22be8b023008af62ff85661648562163859a2fc8bd60f283d20fa83ce0f983f62a08c0a089821e08f814a05a894e0518be1ff37fc1ff9887dff17fee27389c62a689c9eeb else 0x14bc52d14ac5271494519144850913e04f513cc4f213bc4ea13984e513904e313844df13744dc134c4ca13204c713184b312ba1d156b18d663518d063158c162c18ac626987c61a985f615184760bd80b5f597c25ed17a15dd174757c529849e11d2443d06640a4f2f3b4cdf93398be1)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2cf8b372c4cb102c38b0b2c18b042c00afb2bc8aee259c959256095525509522544950253c930249c9192458907240890123e48c61e707931da07641d847571d58599164c58c162c588160c57d15e457715d857315c456e159c566159056215785431508541150053d14ec53914d4531 else 0x53613c04b25170458515d44d513444c913144bd0ba42c50ae42a90a0427d09e427509b426909841d107241b4fba3ebcfae3eb0faa3ea4f893e18f843e0cf613d78f433d00f3c39f8e70399ce3138b0e293860e17311cc3b30c4c243080c103034bfa2fdcbf52d78b5a2d44b4d2d2cb46) else (if page < 13 then 0x59317a922c48b05e117825dbd5c51e697b25e1576d51c50f543c0a45403130628ed0084c10833209cecd3b3000103f0ec83b100f93b08e273858e15208c0e720740e6206c2fe0b242c70ae418d052c14703540c703100be02d24585fcd7f25fc57ed5f9d69d5a7166453b54ec53a94de else (if page < 14 then 0x75a5f657576183758e12c7d820c86755f5d674df586749f5666fd9bd755d9bc7551b286c89b176c55b126c35a4368bda286879a1c6865a1467519be66b59a7666d99768859a1664d82b5dc982a62a5296628989e4195064418d85a3cb583e3b38ed139ece77617584560a4ac12b0d7ae else 0x363116202fc32f2420d86362149e4881412718e28d8b962e48c4201d8bee01c8be62f77e522028bb9f9388062e97d8a1ef8b8df6387b62e08b7a2ec8b862dd796222f795e2b1767dd6887aa1e98a1629a8a2228466295a785fde90811613f7a2e04084f9e13784a0df782dfe08379d48))) else (if page < 17 then (if page < 16 then 0x5e997675d9967762018966158053049161b62f58be627189b627553f538d6d584ed3ed8371301634d8cc917645b915644d913244b9126448911e4469116444910e44190f6439909403976e5f0c5175c0f6c101f708b61042a21c1049ba25967c084921108563255a7575240c00c9c84b else 0x6d7833a6e30d4662d619e50a5f8377ed1bf516932940b0dfc5c251cd518587447390d76e15849668a44f61f8cd646e485e2a1ca8200093623671a2c7ad9b056bdda0b8b24e023804e0020048021fd87f75ee17943c457cc4bed1784334fbd3680da354f13e922397ff5d456e22dc498e) else (if page < 18 then 0x866219b6fc5be56f998da683da917ce22087e89fa188ddb927d120216a2e01b6c021c05f4200101b46f008353fe26a833b916534705c534200f0168013535a68a5d30774c073523e0cf51013856e24ffc409d4bf60464527594b72263dac8705dc0d63f4d9e00ccb966df56c47db8123 else (if page < 19 then 0x6a39a826a0dd3d6dbe0637605f1e07d1c4b86a9b736db60648b39c4c67c99946a4da9f6a6df7a7d49b077169c5c6aadaac04e211c84617b578ea1978b0a179867217c76d5a7c5e45e5d7979be9697dc0b7031f6f7ae5aad6acda7d6a19a6d6d7da5d6991f187c720b282c21196365a80 else 0x1838baa28493824dd87cc36101652f302da3a955336fa149c07a0116091137f52894a0519432a2d204340114d893648d870888e893a8835f08942210d9937a4ded3840df437e52643ef0fdc40c10b921f5cc1222488c3ed11081c8068c31107b47af6f603291f5433006b99dc8589f1f))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x85588384dac07a67015a15c80a533a694542dfd7d70cb0a3e50b550d3a180dc4dc0eb93ae0889204ceba2aa080d4120f0d33090fb5231a87693e15055d1b2b6ca8e354e0ddcc8b0d9c56a6a1536925c136ca61527251bf77679af567e9a056bda2af6bd19fd760d94d8a0972c8578998 else 0x91685b5523574919a974d5d5e10910616f40ddd79583d841935c4858335df19103419d7771f1b5275d4408e09e067ad8325d397555f68fc0333d0ce3ef917954f561c5b8d67859e50cf3efd6e45da17fe5ea153e45e961d5d488d63d20f495f797a2081cc9829d89d85d317547d0d45e) else (if page < 23 then 0x1f2145f366944d7cf8d9850590f26a5c22e3ca0f27091c13268cc59d0cd907b53ada475ff424952186447d099c95d59204606131b092160051919c13d19bf42850680049c02a2864e84915d4607e95b2c67411a2505de7101bc32e603d9d77b1cbb219bc02f01b97487a64e821ea18a4 else (if page < 24 then 0x74c81ca2f094034ca030a10447e54d345aa35447e40fd42b5402c0e13aa4a414d2992c8b1d1bc5be992e6de5c695bd5ba175ed9c8528c8090369d2f273ddaf3fa17c42199893034c0c9719a2626040bb52195f7d33748691fd0b80092e4533a0c7a96e80d7d21bd423213583a366d455 else 0x289934427dc5b6507541f1f2968a671c5046931a486d01dde83c0cd827c15513b811042f709a729b422f6a55b9d68d1aa1623c59672404ec7270568140c4d57dacadc2361d71453d88d7871e968945c96831ce85102085b10383410c25451067c2030bd023c3fd8ccb0da40d60b6d48b))) else (if page < 27 then (if page < 26 then 0x6e2dfaa7e9d7dd3a7436e3d2d1bb6058f30337981746f5707561557661fd8152e3041b500031408388621110a0a2e450203f8dc09020c3543a300d72a24ab7190cea86e187b63f050e0197c65b21a9bfb183cb7d009cd7650d4d757281b827760b8427cc631583de6c272c34e330cba4 else 0x1f35e73633d92d6294362847567c07d552a0f69f061f5177d353418435e4cd0102a0971b48bd629613630f9c6ed8a45b487c04dcb739209f5de18301bb22e806f85a1043e1054bc006b67a537c8279aa40d2d77672201752981d4a02649d9419cf4760b84282029b3274dc1118a3ccd1) else (if page < 28 then 0x363dedd5d4e1a85188f6246cdd3583d40e206a54b48170b707b0dd0d7411d03740859e6ea5cdf31c4f8b2641f493214b738bc06fc661d9508291fdc882608c822df797d9dfc57f1204f89a0e133850be52f9e2da7fde26982158e66a2a2d985698197d3dee26a65931819499e7190674 else (if page < 29 then 0x4c80df56fea0371a50e877ff9ceb7018ac636514571f19dd536643537159ef808005386d4c8502e2c9944c99895858562e7544d8a042c46886e9f5c6a49f008b6180d2c7206f17d194f54b595c332812683dc67c7a0040285b9d3b81ee2e6365dd4f6fad98f7ea1b272e7c6fb13d0d82 else 0x7869ee789f58dd7ed0f336ac1b1d6a219096e7d72f86315a281f56ca65e597a65a5f020e0e17488321936461dba4db1ef3548597882541c12f5d01f1f8e1555b946f627d0a4007b20027448ed41fadcfa10bdcf1215d35c1f617d9493d6944959984375db7210946205399e38751d324)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x7305cf76e0dd382364ade23c62d48c2113877a1e2a7c51df280cd6bc79c99287995c015b41de776f98e7647dde9256de788a058f965a9f0f81e5f1778599f464959f3647591b7505983657595f7bb20ea89720e68395a686f661866add9f5649c7278975eed682611e8a4e2a364ad926 else 0x7851fbf65b95a085cd6b35ad555b72058895ac21726561e007ef96d171dc0708a4988580e218b5b2d8e464859497711df065d0c874bbc6f96ad99435b1d9226481c1b64799767a5196778616b27c22067650996066016b45fda30713697f46491971603a2d34331be07245b818921ea7) else (if page < 33 then 0x369d1ab046cca81b51fa649c0ca1494cff87f29a636e40a1c1b2807c07008421418df237dd9ae02adcbc64d190c6711c97892cddc83fdbf04974dd0573194a2d91bda2c64dcc376e14175c20a67c4554d8c24d5a85bdc163d3cbb14c7ddac654d93763798d765ad96d55405a84bea241 else (if page < 34 then 0x29b1b753269d1586e5d4505a4a8e786dfc24ce533777a9de23a599173f15f0d72a468b6d0cda45571eba7d186fa34652717751553441da0a5651b457f605d22714ff437c533d437861d8c361c962f12585329888777dcf82da54f879d17f08b6dea301655d16e8c40969bc4406c2c843 else 0x66158b335d100a1ab063027e1dec0f1144b82620ed27fa0e7176468f4c01c1529a87b007c8cbd4c4861f4c3d81e65f0618361623d829463872ade24049614d0ff5dce4d320e486299777b81f0e65fa0785fec2cc326c35804ac34f7000ee5793034329ccd81329596406c5c8c03b09ab))) else (if page < 37 then (if page < 36 then 0x768d40428fd34653260305e9189253e981c37da23861ad95907a47bd2e785c385b5d4e65fc3b9185988b20a84b94905aa07fd9b98245527549641f891417df65951f48c393ee17104a74614703027d71902718ed4620097026d7fa26ecb9a282441f111948141fd6bf21ea0fe6386058 else 0x49a927928b19552c6c9c766a99027139e7e2c686192368b792e08b8149d1a0276a1afb6f6d24807b918f14c06bb283c53772e181a638cc903ce4bc41f88bb91c09a224b69a3007662a255dd5907d0557355bdef422b435d65bd2454940efe18686d92d89c6c1295a354fe8bc918f867e) else (if page < 38 then 0x5b5fd9289d3753561e7d714d54e097025b00e947e3ce1fb67299b2f7ffdafc613d1965fddfd57141dcb7744f5175b9dca32ddd4d78b195a738605314604de10698052095c326545fcd0fc03f107c508c11dc58f158e0918c1854b1291c7e7881dc719cd42884f0a218508a07022527a else (if page < 39 then 0x6649b42272054641f8c9220f18902e71f3934c4bae2e0c61726fa02c323e02f327063a80adf707ef1d5e75706a95f24b7a2b8218e36e9b6c1ea8d958110bc373289e532d0c832998caa39fc6f516e58bb600cc8a192503f6604de601706fe34f864d4d960e81414dda4e015555141038 else 0x245f12d926d41f44d6146df4a1fa4807264c9c960ec548))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x38e60cc384469b1a70640689a26338ddd2875d8509617e37e4a45b6194219df0d4891d150cd936eaca1d6ac5dff0b34d9268f43301874d8f4ad0ddb7c585de5dac1631068d8272248797230d2c01d85d801ac6078cd112b36c053044745e5198112a17590c944dc5d917690c80c640e3 else 0x670c38d00f017518496d668d9e534b2cbe01ab58816208c056b2050f667c3322784701665d6064a98dae2a444aa4af0d1b4ad5c7350dc82f3454ab117a92eb5ed99785ee000019b59cd7455e524bdc5d587d1f9e8638f7c19301e77e820cf372e0cd64012f801e85521ae199a365dd8a) else (if page < 3 then 0x71c82972c717d114bcddf2aba197763cd8d810df9d5b8df0335599d18b9e3056daa38534acd0d6da1a494cc13c765b1b90832d3c46d00cc303f4b87171d72867055b97b22097776da5616e21f177fa50b4a8e50b942e50b942d98c0dc9523549838e02213ca38f459f0dd012078c1ec3 else (if page < 4 then 0x942e50b942c9e0942dd1203b250b942e50b7c4250b942c5dd942d920942d359942c0ef35600e832e650b942e50b038250b942ce220274ded7aacdea4d84a47859c8f2895c64437ae0f28168a4989721012efd71d3b352442ec0ece6bb54b43308ed62c2d43a68ecf9e786429680f99aa else 0x942e50b942e50b1c22092942e50b8c4da81870633e942e34e942e50b942e50b761650b82de50b942e125942dd117a9df7a3c7a50b942e50b942cef8942e50b3bde50b942e50b6c16327816650b942e50b176e50b4d70de82b1cf997fa4351942dd05942e50b942e50b56ca50b942e50b))) else (if page < 7 then (if page < 6 then 0x8ac9fad7a8dc23942e50b942e50b942e50b942e50b84b212b661d9858041c7d942ddc8942e50b67d99ce6741f7f720a18b942e3067ffa50b78a650b942e01a818250b6b8a05f88ad8e53791edd70ca0ee942e3126411903639e50b8e1a50b88be50b8c1e50b942e50b942df80942e50b else 0x942e50b942e50b942deb87ea9e808349720942e50b942e50b942e50b942df047bd9c83942e50b942e50b5cd650b942e50b942e50b942de75942de4a00bd989942e50b8e71e7785a250b7c2a50b942e50b76e650b67ea50b66fe50b942e32b942e50b6771fa5846614481de50b942e50b) else (if page < 8 then 0x137250b700de66888650b942dd1f942e50b3764dd8942e50b517a50b942dc2070a650b758ddbf942e50b942e50b942e50b942e50b8e0a50b942e3b6137e50b942d63281ce50b942e50b7c1650b79b250b7bf402a7f7de76942e50b942e50b942e50b942e50b942e50b942e50b942e50b else (if page < 9 then 0x942e50b942e50b942e50b942d9e4942e50b942e50b942e50b942e50b942e50b942e50b7d5a50b708650b61d650b942dc98942d501942e50b8e0250b147650b74b5d13765250b700650b942e50b942e50b8bc9d23942df3a942e50b942dc021361c06942dd897515d88761deca75f250b else 0x942d98867aa50b67a5f27942d3567dcd9d97a957157e6e50b7e91843841dfa3942d86167cd717942e50b275d9f1846250b83ee50b942e50b942e50b942e50b8ed04f1942e50b942de05942d85a942e50b942e50b847650b618a50b8c3250b942e50b942e50b942e50b942e50b942e50b)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x942cdd55dfd9b8798a50b942e50b794250b79f9e78797250b942e50b942e50b942e50b942e50b942de707c1a50b679e230942e50b942e50b942ccb44d1472879b650b942e50b942e50b942dbc8942d5d7639a50b942e50b415972c663650b662a50b942dc9e942e50b810a50b942e50b else 0x898650b942e50b942e50b88ca1a1942d7185cbe50b863d7136c3621765560d6815df1265259cc5cda50b74be50b942e50b942e50b73dc0718cf5eb283de50b7aa19f8791a0d7942e50b942e50b67ae0408176206843e50b942e50b646a18887c072988c5730653250b7fcdd6f662cdd7) else (if page < 13 then 0x67de50b942e50b942e50b67b650b942d9ec6cae2b5942e50b942e50b942e50b942e50b7e5650b84e250b942e50b63c250b942e50b942e50b942e50b942e50b8b99f86942e50b7672145942e50b942db9d84d5d7e942e50b1c9650b942e50b942e50b942e50b942e50b942e50b942e04d else (if page < 14 then 0x72659e064fe50b78dcb497e9e50b87923bf8ee1d1a743650b868a50b851a2eb942d9723dfe50b942d723660a50b676d716942e50b5802274942e50b942e218942e50b740650b942e50b942e50b942e50b942e50b942e50b942e50b942e50b88649c9942e50b81615bb6fd5f4d942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b669650b942d9dd58b650b942de7a942e50b2e49d40942d946671250b942e50b942d9b9942e50b942e50b942e50b942e50b668a50b942e50b942e50b942e50b942d0cb942e50b942e50b4d419ef942e50b))) else (if page < 17 then (if page < 16 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b) else (if page < 18 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else (if page < 19 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b688e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b) else (if page < 23 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else (if page < 24 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b))) else (if page < 27 then (if page < 26 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b) else (if page < 28 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else (if page < 29 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b) else (if page < 33 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942dc5c942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else (if page < 34 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b))) else (if page < 37 then (if page < 36 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b) else (if page < 38 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else (if page < 39 then 0x942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b942e50b else 0x250b942e50b942e50b942e50b942e50b942e50b942e50b))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x30808403a011c202100e80670810404201fc202100f80460808403e011c202100f80660808403e0198403e019008e1010807c03b0404201f00ec201f00e8046100f80740331f08ec7c2331f088df010807c01f7c04201f00bc201f00d803e3a1198e84470817404201dba01d00a8036e808403a00dba02100e8056100e805401b6c07601f00ddb00f806c017d807c03600bec03a01b005f601f00e806e32111b202100c8056b80dc03e017dc03e017003d701b806402fb806402e007ae01f00c805f700f806402ff00c805c00fc40a2031008e20110078026780bc03e00f9e01f007801ef00f803c00f3c03e00f005cf00f804401f7807c02200fa204d0088036680b403a00d9a02d00680166807401a005b403a00d002cd016804401b3403a011006da01d0088036d008803400bd008803400b3403a00d005da011006802fa011006802e480a4022009920190088026900c804401348044012005,0xad60aa80a7a0a4c0a1e09f009c2099409670939090b08de08b1089b0885086f0841081307e607d007ba078c075e0730070206d506a70679064c061f05f205dc05ae05800553052504f804ca049d04710443041603e803ba038d035f0331030402d602a8027a024c021f01f101c301960169013d010f00e200b60088005a002d0000) else (0x5d80fc07602b9b84be6e1299b847e6e1199b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016b703b80dc02f6e07701b809edc06e02700bdb80fc06e027b701c80dc02f0207102080c788104062011e2031014804788104062029820310148047880c405a011e204101880b6080c405a0118203101680a7880c405e011e204101880be080c405e011e203101780a7101780a40230406202f014e202f01680465e12997847e5e11d9784665e111e206f01880bf1017809c01f880bc05600fc405e02b013cb42532d08fcb423b2d088ed01680ac04bac07602f015eb01d80b4057d80b405600bd602f01680aef01680ac017d80bc05a02b94847e5211d948447881a4062029d2031014802710148094013880a404e009ce037017809f7017809c00f9c06e029013ee029013801f08104042011c2041010806708084032011,0xad30aa40a8e0a780a620a4c09e80984092008bc088d085e082f080007d107a207740746071806ea06bc068e06600632060405d605a8057a054d051f04f204dc04c604b0049a04840456042903fc03cf03b903a3038d03770349031b02ed02c00292026502380222020c01f601c8019a016d0140011200e500b7008a005c002e0000)) else (if page < 3 then (0xe2051024804708144092011e206102881278814409a011c20510268047881840a204de205102681270814409a049c20510278047881840a204fe205102781270814409e049e205102781370814409e04da7847e9e111a703380dc05e028013c09400ea703380dc05e028013c08c00ecf028813c01f4d096e102e814409bac09e04b005db027812c017ac0b604d025eb02781340979c09e047003e702b813c08f3c092047003e7027812408f8a06502a8117140aa04d022e502a813408b8a0490228017140aa049022e5026812408b41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f8078038010608204082021c1040810406382041018808704082039010e0810407a021c102080fc0438204101f80c7f80fc07601ffe03f01d80dff01d80dc05f3b097cec23f3b08ecec2333a05d00f807803b01900a80353a05d01e807c03c01d80c80557607b01d806eec0f603b015dd80ec05601b,0xbb80b8a0b5c0b2e0b000ad20aa40a760a480a1a09ec09be099009620934091e090808a40840081107fb07cd079f07710743071506e706b9068b065d062e05ff05d105a205730545052f0519050304ed04d704c104ab044703e3037f0350032102f202c3029402650236020801da01ad01970181016b015500f1008d005e002f0000) else (if page < 4 then (0x3e81b40ca04de206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065da06b02680b7e81b40d604de206d03580b7881b40d604df207103480a7c81c40d2049f206903280a7881a40ca029f20710348197c81a40ce049e206903380a7c81c40d2067b0853ec2141b084eec2137b084b6c211fb08476c2119b08447081640a2021c205d02c8087081740b205181030817c0a3840be059028e102f81740b3fc0be04f00fff02f816c03ffc0c205f00fe102f813c03ffc0c205f027e102f815c03f840be05b00fd7428ff40ba04d00efd02e815403bf40c205d00ee102e813403bf40c205d026e102e815403bf40c205d02ae102e815409b740b604d00efd02e816c09b840ba05b00efd03081740b7840ba05b026c081e40c2059f20590248067c81840b2019f206102c8127c81640aa019f206102c8157c81640ae019f206102c815f881840a2011,0xa920a640a360a0809da09ac097e0950092208f408c60898086a083c080e07e007b2078407560728071206fc06e606d006ba06a4068e067806620634060605d805a9057b054d051f04f104c3049504670439040b03f503c70399036b033d030f02e102b302850257022901fb01cd019f01700142011400e600b8008a005c002e0000) else (0x17f096dfc2537f08fdfc23b7f08cdf42f37d0b8df42c37d0a6df42837d09ddf425f7d096df42537d08fdf423b7d088fb035816c077fc0f605b01dff03d81ac077f40f605b01dff03e81ec077fc0fa07b02dde42e3790b0de4293790a0de426f79097de42537908fde423b7908cf903b81d40b3dc0ce05701bff03b819c06fe40ee05701bf903b819c06ffc0f207701bff03c81dc0cf710b0dc42837109bdc425f71096dc42537108edc4223c40d2051018f10368144063c40da069018f103681a40a3c40de069018f103781b4063c40de06d034c081fc0e206ffe06f033813ff81bc0d604fe206f02780bff81c40de02ffe071037813ff81c40de067fe07103781afe81b409a02d,0x8390823080d07f707e107cb07b5079f07890773075d07470731071b070506ef06d906c3069506670639060b05dd05af05990583056d05570541052b051504ff04e904d304a504770449041b03ed03bf0391037b0365034f03390323030d02f702e102b302850257022901fb01cd019f01700142011400e600b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x1b209904a82276414209904bcc825c12a089d705b825c10fae0b704f825edc13e097043eb82dc132097d704c825c10f6e09904b821edc13e09904bf7833c15e08fcf057827c11f9e0af047821ebc13e08f043e782bc12208fcf04f824411f5e09f048823e7c12208f045ee833413a08dd1066824411b9a0ad04e82373413a08d042d6827411a085cd056824411b5a09d04882373412208d042d6824411a0859d048823410b9a09d046822eb413a08d045d6824411a08b9d0488234117d20c9054822764192099044d882a4122089c90548264113920a9048822724132091044d48264122089a904c822410b920910448216a4122089042cc8244112085a9048822410f32091044821e040f2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40c30207d03c81c6040fe071030c081fc0f20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe141bf84eefe137,0xb110ae20ab30a840a550a2609f709c80999096a093b090c08dd08ae087f0850082107f207c3079407650736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a035b032c02fd02ce029f02700241021201e301b401850156012700f800c9009a0084006e00580042002c00160000) else (0xfa05f02f01760b204d00ebe81780bb05902a813403afb05d826c077f60bb05580eeec15609b01dfd82fc17603bbf05d826c0777e0bb05580efec17a0bb01dde82ec15603bf605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0b204b00dbdc16e09701bfb82dc14e037b7053825c06fee0bf05b80defc16e09701bdf82dc14e037b905b829c06f010788304163e20c105882a7c41820b1056e082c415a091c105882b4153e20b10578247c41820b1057e082c415e091c105882bc15bde0b1057823fbc1620af053d882bc14e08fef05882bc157da0ad0528236b41560a5046f582ec15608beb05d82bc157760af055822fac1760ad055dd82b415608bbb05782b4157620a905382279c16e0a7043f382dc15e0a7b7057829c10fce0b7054829edc1520a7043db82bc1520a7e10608284133c20a104c82478414209d048e0828413a091e1060828413fc20a104f82470414209f04cf0828413e09da104f826c11f3a09b04a82377414209d04ded82ec13608bdb05d827c137b60bb04e826eec13a09b045dd827c13a09b,0xc840c2e0bd80ba90b7a0b4b0b1c0aed0abe0a8f0a600a0a09b4095e092f090008d108a208730844081507e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 8 then (0x7f83841be09fff070837c19ffe0e106f835f841be0db067c041fa0e106efe837419a09dfd06e835413bfa0dd06a8337f41c20dd04ef0837419a09dfd070837419bc20dd06a8277f41c20dd06afe83741b609dfd06e836c19bc20dd06d8277e41b20c904cfc83841b2099e106c8324133f20e106c8327641aa0c904cf083641aa099f906c835c133c20d906b8267841b20d7064f883841a2091e10688324123e20e10688327c41a20cd048f0834419a091d10668324123c20d10678247c41c20d1067e8833c192091e1068833c193bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0d1067813ff41da0dd066ee833418a08ded068833411b9e0cd065822f841b20d1064e8832418a089e7064831c10fae0c9063821f3c1920c7043f3833c1920c7e5062821408baa0cd0628117541920c5022f283341920c580030417c0bc05c02c0081fe0bf05d82df0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760b7fa05f02f01760b2055026af81780bb05902a813403a,0xcd30ca40c750c460c170be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b309840955092608f708c80899086a083b080c07dd07ae077f0750072106f206c306940665060f05b90563050d04de04af04800451042203f303c4039503660337030802d902aa027b024c01f501c6019701680139010a00db00ac00560000) else (if page < 9 then (0x9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e020f10708306020f90708306020f90788306020fd0788306020fd07c8306020fd07c83c6020ff0708306020ff0788306020ff07c8386020ff07e8306020ff07e8386020ff07b83be020ff07d83bff41da0dd05efe83d41da0dd8083f41da0dd8083f41ea0dd8083f41ea0edfd07d83b41bbfa0fb07a83b7fc1f60db05dff83ec1d60bbfd07d836c177fa0fb07582effc1fa0fb05dff83f41f60eb8083e41ea0e9f7073835c16ffe0f706b82dffc1ee0e705bfc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bc041fe0f1077ff83bc19e0afef075833c15ffe0ef07582bff41da0cd056fe83b41ca0adfd076839419be20ed06682b7f41e20ed075fc83a41920a9e90728324153f20e907282a7e41d20e5064f4839c1920a9f9074839c1530107083641a3c20dd06c8346020e106f8367841be0d9068ff837c19e09f,0xad00abb0aa60a910a7c0a670a520a3d0a280a1309fe09ce099e096e093e090e08de08ae087e084e081e07ee07be078e075f0730070006d006a006710642061305e405b505860557052804f804c9049a046b043c040d03de03af037f0350032102f202c3029402650236020701d801a9017a014b011c00ed00bd008e005e002f0000) else (0x38015809003000b0021980ac0480130058010c0056024008002c0087f02a012007e0140043e015009003c00a0021580a804800b0050010f004801c0046010ae04800b8046010c004f024008001e00857027812002e00f0042b013c09001600780215009e04800a003c0109e048008c03c010fe04e02400fc01c00878027012007000e00438013809003000700219c09c0480138038010cc04e024009801c00860027012004000e0042b813809001700700215809c04800b0038010a804e024005001c0087f026012007e00c00430013009002000600215c09804800b8030010ac04c024005801800854026012002800c0043c012007000980430012004000980438a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec8167540aba2051c7023d980cec40635e02fad016d580aea40534e027a5012d080867c03f3a01d,0xae60a9d0a540a0b09c20979093008f408b8086f082607dd07940758070f06c6067d063405eb05a20559051004c7047e043503ec03a3035a031e02e202cc02b602a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xcc064027009804800e7803001380700200073c015c09c03800b8039980ae04e013005c01cc0057027008002e00e7f02b013807e0160073c015809c03800b0039c00ac04e018005801cc0056027008002c00e7f02a013807e01400730015009c02000a0039580a804e00b005001ce006602600c004c00c7f030013007e0200063f018009803e0100031800980398100031e00c004c01c0080018e006002600c004000c67030013004e0200063301800980260100031900c004c0120080018fe05702600fc02e00c6002b813004001700630015809802000b00315c0ac04c00b8058018c0054026008002800c5702a013002e0140062b015009801600a003180098020008c0318009c04c0100038018f807001e00c0013fc06601f0098013f005601c0058013c00560100058013ae05600b8058013ae05400b8050013ac05400b0050013fe04801f80e6010fc07802400f80700087f038012007e0300043f01c009003e0180021e00e004801c00c0010fe06702400fc04e0087f033012007e0260043c01980900380130021c00cc0480180098010ce066024009c04c0087c03201200780240043c01900900380120021980c80480130090010fe06002400fc0400087e030012007c0200043001200730200043c01800900380100021980c00480130080010fe05702400fc02e0087e02b812007c0170043e015c09003c00b80215c09003980b8021c00ae048018005c010cc057024009802e0086002b81200400170043f815809003f00b0021e00ac04801c0058010,0x11a4115b111210c9108010370fee0fa50f5c0f130eca0e810e380def0da60d5d0d210cd80c8f0c460bfd0bb40b6b0b220ad90a900a4709fe09b50979093008f408b8087c0840080407c8078c0750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352031602cd0284023b01f201a9016d012400db009200490000) else (0x1e00cc06001c0098040f807002e80f006001d7c038016c07803000dbf815c07e03980bbe01c00ae03c018005de00e005701c00c002efc06002b80f80400177c030015c07802000bbc01800ae038010005dc00c0057018008002ecc06002b809804001778038015807003000b3f81980ac03f0130059e00cc05601c009802ce006602b00c004c0167f030015807e02000b3f01800ac03e0100059f00c005601e008002cc005601cc08002ce006002b00c004001667030015804e02000b3201800ac0240100059f00ae05601e005c02cf005702b00e002e0166002b815804001700b3f81f80a803f01f0051fc0e005401f80c0028fc07002a00f80600147c038015007803000a38015007303000a3c01c00a80380180051fc0c005401f8080028f806002a00f004001478030015007002000a3801800a80300100051fc0ae05401f805c028f805702a00f002e0147c02b015007801600a3801580a803000b0051800ac0540100058028fe07e01f80f8023f807001e00c0023fc06601f0098023f005601c0058023c00560100058023ae05600b8058023ae05400b8050023ac05400b0050023f006002780e004000f7002e813c06001d007b8016c09e03000d803dc00ae04f018005c01ec0057027808002e00f6002b013c040016007ab815809e01700b003d800a804f010005001eae054027805c02800f5602a013c02c014007bf81c009c03f0180039e00e004e01c00c001cfe06602700fc04c00e78033013807002600738019809c03001300399c0cc04e013809801c,0x11b11168111f10d6109a105110080fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce50c9c0c600c170bce0b850b3c0af30aaa0a610a1809cf0986094a090108b8086f082607dd0794074b070206b90670063405f805bc05800544050804cc0490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 13 then (0x2e816c0977c0ba05bbe05700bd902b805fb81640af7c0b2057ea05d02ad902a8116d804f9816ed815ed8157e810407b0407a02df407602d8203900cc101c80a7c80e406fc80dc033c80dc05304072037ea0159402be80979012f6037019e50128017280b404b94052025a404a005b4052025ac0473808e5011d500e8057a015002d500c80572015002f40320159602b005cb007802eb007802eb006802e3809c00f7004801fc0120078a00d002ca009002d4012005d004801780178b1c0ff81f80e003f01f00c1fc0f807001f80f0060fc07c03800f80780307c03800f00730307c03c01c00780380183f01c00ce03e018009df00e006701e00c004ef807003300f00600267c03801800780300103801800730300103c01c00c00380180081e00ce06001c009c040,0x93e091d08fc08db08ba08990878085708360822080e07fa07e607c507a40784076307420721070106e106c006ac06990686067306530632061105f005d005b0059d058a057705560537051604f704d804b70496047604560435041603f803d703b70398037a036a0352030902c00277023b01f201a90160011700ce009200490000) else (if page < 14 then (0x7a8257d414b4a095f505ede8257d4173720a5bb05b82cf9414a085e50568296b414a085e50548296a414a085ad05482975412a0859d04a8217541320959904a821674132095cb047822e6c11e08bcb046822eac11a08b9b046822e3c11a08bc704b821f1c11e08797047821f1c112087a7044821e5c1120878f044821f1414a085c504a82171411a085950468216541120858d04482162c10f1608587042fd03a8197c81d40abe40ea065fa07903af3019fb039f5039fb03580af781ac057b40d602bf606d035ef033809f781a40cf9408a025da065012f3011eb011f3035f3033f3032db025806ef816c037ec0be05b,0x77f076a07550740072b0716070106ec06ca06a8068606640642062005fe05dc05ba0598057605540532051004ee04cc04aa0488046604440422040003de03bc039a037803560334031202f002ce02b902a4028f026e024d022c020b01f701e301cf01ae018d016c014b012a010900e800c700b3009f008b00770063004200210000) else (0x2c008003081780b80500104041820ae03f01f00c002eb804401e009002c001840b805802800f004001d00a0032e416e0400140062c006102f01700b00500105800f207103081780b00500105f810007f03d01d80bc03eb802000e206c0340140061820bb02080eea414009904b0250123fa0f506afe83d41cbf20f5072fe83e41ebde0eb055fd83bc1d7da0eb055fd83b41d7de0ed075f7839c14fde0e7063fb83bc1cfd20e7053f4839c18fde0e9073f2831414bea0e5062fa83b41cbd20e5052f4839418bea0e9072f683a41cbd60e7eb072f383977c1b609bdf06d832f741b609bdf06e836f641ae097dd06a8257741aa0c5d906a8317741b20d5db06bed83575c1abc80d4066032018a084e4066032018a0840227e830417b820bd04ee082f415bfa0bd05dde82ec13b7a0bb056e082f4177f20b904ce082e4133f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094,0xab20a5b0a0409cb094e091208bb0857080007a9077a0731070f06ed06cb06a9068706650643062105ff05dd05bb0599057705550533051104ef04cd04ab0489046704450430041b040603e403c203a0037e035c033a031802f602d402bf02aa0295024c020301e101bf019d017b01590137011500f300d100af008d006b00490000)))) else (if page < 17 then (if page < 16 then (0x6ec36183680b5b68d620d402a6d835783500a9ac0d0e0cc02676a39f83c81e00720387563a083c00e1d00e2e0ea0355540450210014004aa808a043002800da20cba0c802476907f03e00fc078ed60f803c76a3a083c80e5da0e7e0f203975707901cb8a0ce02071409c040e2830009dc405d710075c405b71006ddac1fc07eed60fc03e7683a0f3e38bf0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfc9a22fc5c21ae98325aa80860420018009b80c104e82681330007f83841b80cf0668282f807f03e81e80f205c01e7702ec1600af053023ba819c0cc065822a3005502480e00320160044a00ca04901c00a404c0088003e41ca0d806282e27407a01f00f007602a00d7702f81600af053023b0417c0bc05c0204063fc0f007783a81cc0cece04f024011e08a04347809e03e010007c034016b082000f207602c00800320168f01780b603e01d808003e016b002000c205c027813404001fe106682c013a0910447a03041760b705202530402200f0048016f00f807602000f807402c0140064780bc03e010007c034016,0xcef0cbd0c8b0c590c270bdb0ba90b770b380af90ac70a880a630a3109ff09da09b709940971095b0945092f091908f408cf08b7089f0887086f0857083f0827080f07f707df07c707af0797077f0767074f073806f906bd0666060f05c6058a053304dc0492043b03f203a90360031702c0025c01f80194014b010200c600570000) else (0x3241600a004882381197807603700f807403200cbc05802b41540a40464001e40ec07403081780b805801c0083b5840418207c03c7101820bfbe02000fa07a0388194077e40ea07202dc1520a7fd06a82f01700b20520267ab1c0c0e206f03200bef808003e81d00d805c01e5f810007f03d01c40ce03e01bcb00e206501e00c005a02afc07203781a80cc06402700b8045d58e06071037819009fd58e2e0e503881bc05f7c04001f40f407103280f3ab1c5c1ca07f03881bfab1c5c1d40e603881bc05f2c038819407602f016ea83341780a004e8233ab1c0c1c807903881a80d39a0c90520264118085dd86afe8210107903040fc0720386ec361817c09e01fe80717037813c05f0007f03d01d80dc03e01c00dc06402600b4001fc0f407603700f807803b015006bd01b807c03c01d80c005e02a013006a1004800c00400120060027d03d01e40ec0710360160078038e0068030016009e04e024411c08c0105c02c01520a4047821f801be0da06b033813dd40da066032c115b40ba04f026c115ac0ce064031c10df80fb077837e1e07203501980c80228681c80d4066032008a1207203501980c8022bc81d007803801900900297d03a00f007003201200523207401e00e006402400a4740e803c01c00c80480148bc43506e01722f10d41b0058d306460a601349a22e83780bd8d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051920bec140020c88140020cbc63506001032f18d417403abe812c016e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018,0x123611ed1198114f10d21093107010190fd00f7a0f2e0ed70e730e1c0dad0d610d150cbe0c720c190bcf0b860b2d0ae40acc0a730a3409f5096b08ee0872081b07ac072f06e6069d0661062505e905ba0570052604dc0485042e03d70380034e031c02eb02b902870255022301f101c0019c016a0138011400e20096006400320000)) else (if page < 18 then (0x4001fe0f6077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0a004f826812c08ec8054024011208604263029812c08e044021ee01600a90530290111d00b805802a414c0a4f807803a41cc0e40647c03c01d20e406402a3e01d20e60720320151f80f007683a81c80ccec05e02c015a0a40467602f01600ad0550293c01da0ea0720330159b00c104e8264111e40ef0748390157d40ba05602ac115fa0fa07c8370183ac41aa07f030817f9c19e0be05b82c015e0aaaa801f008803c009e00cc06401840a20118c01840ae03701000640117e04001fc0ec06102d80f8077c4030815403e01d00cc7007601f00e8064019d00e077804001e40e807103380de5c03e01b80c005e02a008801ef008003c81c40ce05801bca00e406a03200dc06002d014804801400800247807c037010007c034011003f2035019006e0290138048014004e282dc06f700a004e826411e087d805c028013209604a4001820be058027413355005e01f0078012000fe07a03881b80d806802f014007dc4059f1417603bbc02000fa07903b01a0071ea0dc0500274119d58e0617004001c40c804f02680c0053d58e060e403c81a80d2029e2010407fd00dda06a0330193811ac7901980c80628256d30270039698130018e406a033018a0a90488227b817c0b005782a811ddc0be05782a814c08ecc04e024011a08a0427003781800be04f827013409804b0082aa002800c0048e01840aa03b00f8077701780a004e8268119dc0de067833418c08e0276782f81600af055029aaa0214014006,0x122711dd1193114a110110b8106f10260fdd0f940f4b0f020eb90e700e270dde0d950d590d1d0ce10ca50c660c100bd10b880b310acd0a830a390a2109ca0966090f0877081307a40781073806ef06a5066605e905d305b00559051d049d0444042103e203ca038e0369034402ee02a5025c021301960164011a00d1007b00320000) else (if page < 19 then (0x6c030416e09f04c8222dc14009d04c8258111700a004e826412c088dc05e028013a09a04a6e02f013a09a04a0233c01de0ea073033815dec0de06c035c18c0968003841bc0dc068028230058010006402c008e006002841380980484041f80f80780380181b80bc050027412808cbc05002741340940467f03bc1d40e606702ba020fe07e03e01e00e0e0060028413c0980486702b813c08f045021b10148094046022010bd00b80548298148088e805c02c01520a60447402e01600a90520223d81dc0e8073831814de80ec07403941880a4ca055026811c08c045f803001620ac0540243c01800b105702b0121b00d00648318188088e8068032418c0c40445180cc04e024011c00d0007c83d81e80d805c7c83d81e80e806c02e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0defd07d03d01d80dc05e4001fe0fa07b03b817d0007e83e81e80ec05e7c03801b20d606a0262e014009904b02501117804001e40ec06802c7003741b40d40660273f01ba0da06a0330139bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023bb81600af055029811ddc0be05802bc1540a6fe070037c1b40d604f7403601920c60620223a01b00d00648318111b00b804c8258128088d805c02801320960446802c01400910470223401600a00488238119600a00488238118088d0058028012208c0447083781b80d80680282000e106f03601a00a08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3201300900448218109b00b80500264128088,0x124f120611bd1174112b10e21099105010060fbc0f730f290ee00e970e4e0e040dbb0d720d290ce00c970c4e0c050bbc0b730b2a0ae10a980a4f0a0509bb0972092808df0896084c080307b9076f072606dd0693064a060105b8056f052604dd0494044b040203b90370032702de0295024c020301ba0170012600dc009200490000) else (0x8f01fc09e03e010007c034011b002000e206102f013404001db002000c205e0278124040019bc02000f207603881940717804001e40ec05d02a80e23006102b80dc04001900a58010006102e015c0a00208c00dc04001900a004400f7c04001f40e805b01d80763805c01e008003a014005cb00e206c01d80bc05a024e106082f81700af0568103fc19e0be04f826812c08ebf01fc0f4076038817807d1802c00e003201600a00221c04e017004001e00a0035200d0058028012408c008bc02000f207603a01600717e04001fc0f407603700fafc08003f81e80d206701f5f010007d03d01d00d803c8e017007801d00d00500195c03e01740b405402600725c06e01f00c005e02600743009801c0080034014004b002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801480980480089401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f007903b01d00d005801c5e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d02200329806c02e014009a04a0065f810007f03b01b80bc03e8f017807c01f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03e01780a804c00eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a6783241600a004c824411d1c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800c88014006002000880300118a0bc05802b41540858003f41e80f107582ee000fb070836c1b00a0,0x15bc155814f41490143913e2138b133412dd1286122f11d81182112c10d5107e10270fd00f790f220ecb0e740e1d0dc60d6f0d180cc10c6a0c130bbc0b650b0e0ab70a600a0909b2095b090408ad085607ff07a8075106fa06a3064c05f5059e054704f00499044203eb0394033d02e6028f023901e2018b013400dd0094004a0000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x10007e83d01c20db05dc600b00370100074032016bc02000f207602a811407155023c03e01b807c0340190088013141700a004c825810bc40608106000e106e036019e0a0027de010007903a01c40920199401c40ce03701800a40497c04001f40d806102a80f23807d02a80ec04001f00efc03800f006a03301900c11c02e00f003e01d00a0032f007f03c81c409203700cdf010007d03a01c40d603bc105f02ec1520a004881025004901c00c005202601247007802000e8068022005bc02000f207603a01240717903a01b00d00650220092e207403601a00ca0440125e40ec05e02c015c08c016bc81d00b805802a81100297d03a01b00d00650220092fa07a02f01700b604a00d4740e805c02c0154088014b081e80dc06c03581280556103b01b80d0067023009afc07f03e81c409e03b00fdf010007d03a018409a02dbf01fc0ec071030813c07db00c1050026412c088e805c02c01520a4043fe83d01e20e106682eff81f80f80700204083760b0056829012208bd00580280136091045cb00d803c01800b40477804001e40e606801c6c03241820a904e8267880ff07d03e41dc0ded806282e0140099042f382e01600a90520222000fd07d03e419a0bbb705802a4148099043f702f815e0aa054823aec14009d04a02441170007f83f41e80cd05df0833417809d04d0247781820b704f826411de40df06e835012fbe09e04e026c1156c09e04c025c10dcc0ae054029c10db40ba04e026c115fc0fc07d83a81b5b409e04e026c115ac0b604f025c10dac0b604f026012fa809c04c0254109f80f807a83901a9c4067813e000ff07e83d01b80bb8f017807c037010007c034019,0x132912df1288123111be1175115210fb10a4104d0ff60f9f0f490ef20e9b0e440dee0d970d400ce90c920c3b0be40b8d0b360adf0a880a3109da0983092c08d5088c084307fa07b10768071f06d5068b064205f805af0566051c04d3048a044103f703ae0365032902ed02b10275023901fd01c101850149010d00d100ae00640000) else (0x76a381c780bc04f01f008003e016008df810007f039813c07dda80e406a03301900b405602a58010006102e0154092020008eb102d01580a9ac40fe06102f8153e41ec0e806a83241711e02d813c07c03b010007c01dc08d5e06102f815009f7e8ba212c05602a00fa04d01e00c0019c08d5e07903081680b3fe0fd07c836016f1e030816c07c03b010007c01d6004001f40c205502801240411e030816c07c03b010007c02dc08d5e0e002f81680a801fff07083701b00d00504780fe06101f008003e01a0077803001000740340140088038018008e2040018209d04cfe83841bc0d80680282fc08003f81cc0bc03ee106d82ec14009d04a4a00e206501c00c0052008e204780fe05b010007c033ab838a085d5c1c5032eec02d01580a9ac41ae05a02a74007001a80cc0640305f8074039c1700b705802b4051abc1c00d402f815009e01fba60ac0165d305400a2fd82b805d8dc180040cbe0c8024689067013b448330099ab819804cbf00ac0165f805400a357033809db081a8054db60e00306db06d016b2e03000818d015c02ed0c0c80246b106b03500ac054afe09c04c00700317441580a801600a2fd02b015002c01471607203800c8060db20e006d01800b5c409404600b00300148080032008e205f823c08003f815c04001f8f01840ae03e01b808003e01a8c01600aa037010007c033c08d5e05a02b0153811abc1ae05a02a7e03c01d40e405e02c015a0aa0525f010007d03d01e40b803c,0x10f310db1077102d0fc70f630f310ef20ea90e450df90d790d2d0cf10c8d0c290bc50b6c0b230abf0a440a0709be0974092b08d4087d08580833080107cf0783071d06c4069f067a06550630060b05e605c1059c05770552052d050804e304be04990474044f041003d103920353031402d502640200019c0145010600c700570000)) else (if page < 23 then (0x8003081780ae05001b8080032014be01f40f40740360184079c407c83c81c207d0105f010007d036015409a03cf907382dc1600a90527100fe07d0105f010007d038816c09a03bbe01fc0fa06102680ec05bf20c905b82bc1520a40445fa2e884a01580a801b80c004c008c680ae05400dc04f8d8ba20ae05400dc04f55004e00d0050026aa047007602d015808003a01a0036c02dc140099048821ebf0240021d007803801900c005a02a01200500198d01820b101700b31a87101600730300103880f90608274132087d620e00305540148044014009bf02000fe06702b813c07d55022005002480c005a02000f8047341780b005682a81499a0c9056826410bc08d5e07f030817c0a97004001f40e20650280124061d58e0607f03881bc0c9ac42fc08003f81f40f406e02a013c07c037aa80190088028013ab838a04c0245f010007d03981b0079b00c905c026412c085bf40f405e02e016409904280b0051bc0bb05b827c13409904758010006102a814009a02000ccb00d804d01e00c005a024008d54026804401a006f207801c80e005a02b015002400a0030012c008003e81840aa0500100067a01bb4047cf8ddb7c04001f40f406903280f3b01760b005682a8153760ad050027412808bbb056828013e09d042df810007f03e81b80bc03b017df00fe07d036018409a03b8003841b00d0067827c13b55009e01100780123806102680f004001d00a0033b51abc0d40660327403141700b005682a410bc4077033c1600af055027ec008003f81840b60580100076c008003e81840b004d01000475783c80e406a033019004400a0030012aa00bc02200f0026af07001800b405602a7c835419a0c904ef6a357808f811abc027c08d5e073,0x13e01370131912cf1278122f11ff11a8115110fb108810490ffd0fbe0f4b0f020edd0e610e220dd60d8c0d670d280cd10c5e0c150bd90b8d0b290add0a500a1109df0995094c08d90883081f07bb077c06f2068e0669065105fa05b10568051f04bb0464040d03ce036a032b02d5027e021a01b6013600f700ab006f004a00250000) else (if page < 24 then (0x1e40df06a02e014009b04c82522007103080c00400110070022000fa07402d80f807602a00edf810007f03b01b80d603e01ddf80fe07903881b80bc03e01bc400e2061018007c02200e0064780bc03e01d808003e01d0074001f40e805b01d808003a014e805b82c01520a004c822006f0006102c013407801d00a0047e81d00e206102f01340780208e01840b603b01000740291e02f00ec04001f00b003a3c03e010007c02c00d005de010007d03c819c06e0299400e0060029013004400b2c03881ac0760300168092f008003e81e40ae03700cde010007f03c81d00d0037d806402e01500a004c8250120084fe07e03ec1d40dfe800e003f81bc0c8060017eec03f817c0a804fdc06602f01580a004e8250120084dc05e028013a09904670833417809d04a02475881840be054027f101fa0f207302c015a08ce203e41e40ea07202f8152096f405e02e01640ad04c8217ab9a1c2fc0f206702000fe03ea081a40ca03c01c00c80291801c00800320160088017880f9048d540e2017806202f014809404001f00cc001f20f607a03801be0d405c0263a01bb438808003f81c40c805e01680a7ab1c0c38817e04001fc0e206402f71026c07f03380f807002900b6b107801c25003801800a404c00d002cb007803001680a8012005dc05e0274134094048f101fe0f907903981c80de067eb103501980c9800a804f026008002801080778807f03d01d80dc05e01f00e004c016c705702a014fac40fe05f02a007f8808003f81e80e206701f00a402df40f4074036017007803801900900291f04001f40d805c01d808003e01daa802900c8028013d5cd63ac4047ac4027c407903b01cc0b00568232c008003881840b805b027808388136033815c07002f00b75638185f010007d03881980b803bd621c408f01840a802000f806802dd58e0607d03881b40cdc407f03e41e407d0105f010007d03d01840aa03c,0x15dd157a151614b3144f13eb1387132312c0125d11fa1198114110ea1093103c0fe50f8e0f370ee00e700e340ddb0d9c0d2c0ce30c9a0c5b0c040ba00b4a0ae40a8d0a360a130993092208a2082f07cb07a6074f06f806af064b061905b60538050904ca045903dd036c032d031502fd02e5028e022a01d3016000ed00a100570000) else (0x14103c81540780320120066f008003f81e40e805801bc600b003101480940400198f018409e03e00f80580237c04001f40d806102d80eef808003e81d00c205b01dc600b005701b8080032014be01f40f40710308137d01780b2054826410b7403880f204e8078021c405802bc14009f043ec032416e0a004c821eec1600ad0520274117c407903841a809d04cfc83d01ce0d806482df811abc0c205f02a007e3006102a80dc03e019bc01f40f207602c01065007903280c0052026be02000fa07a03280b6f808003e81e80aa01d8c016006e01f00e80663807d02a808003a01a9400dc05e02d0148023e41920a90530290111d60cd05d82c015a08ce106682c013a091043fc83941520a604473f07f03c00fc070e820f004801c0021c406082b4132091ba409c0480070021c4079027c13a091cbc0c0048010002174813c09000f0042e902601200180087c83941600a90535d204f027003c01cba409c04c0070031f20d5050026412d69c1980ae02600bb9f83f01e007c0387101f20e1060826788100070830413bfa0fa078838419bfa0d504e8268123e40ba05b02cf81808e5c11e05b81b806e030017808003e01a0077603400f806e03201800a404c02400b7a01f00f007603001780a804c01a0077a01f00ec06002d015008003a01a0065001e00c004001d00d005002200e0064001f40f407403881b80d806802800f3801800a404c024010004401c00c0044a02300b703400dc06002901000640113a09601e807c03b01800b404800bbc04a010007903b01a00600290045e02500b704001e40ca03701800a78019a0be05c02b8138060020007f400f007003001680a80520260065001e00c004001d00d004401c005ba01e00ec06402f010007c02c00bbf02000fe07d035817809e03e,0x1469141213bb1364130d12b6125f120811be1175112910df1096104d10030fba0f6e0f240eda0e900e460dfc0db20d680d1e0cd50c8c0c430c070bc80b890b4c0b0d0ad00a910a520a1309d709980959091d08de089f0862082507e907ad077e076606db065f05e3056704eb046e03f3037503040293022201b2014300d400640000)))) else (if page < 27 then (if page < 26 then (0x2ec1600ad0550290119e40ef07203041700b605702b41560a9ec06082b41540a9f2070033815c07103781900c128037819c07003001480925806c01e00c005a0290065fa2e883b01820aa01600a3a003800e206f032018005fa1c19c07f03881bc0c98d016c0ae054009f7601fc0be05400ff6a35781fc0e206f0326af07f01c40de064017eaf07f01c40de064027fe03e41c20cc0648304132041e7e0fe07e03c81e0081020f6838a83c81e007203875638183981c806603275638187100fe071030815405201f00ef02357871023c06102d015004001f0077030bf05f01e407f03e81c40bc03e01dde02e00f807802000f807403400e0065e02300b704001e40b003701000640110007903b01d00d003e01b80c804c0168003e81c40dc05001f00ec05e02d0075e02300b704001e40d005801b8080033c08d5e5540e204bc0c202f00f80778817f04001fc0f4071033815c053550100071032814007803801680a7c819e0be05d82c015e0ad052823aaa04b807c03701780a805201100258417608003e818407602000e8032000f207603a01a00600290130093801800a404c02000e804401c0058003e81e80e806c01f00ec05401ad621c40bf02000fe05400f806e2004f02480c005202000f80478808003f81c40d602f0168093c81be0dc06b02f014009d0466102b80f806e01f00d00640297e01f20e705c02dc1600ad0145f025808003e81ac076030016d54088013c092030016808002355022005002780b4052020008f1010007903a019c07c02900b79035019e0be050027c13408ec205c02c013c07c01f00d0046000fa06c02a80ec04001f00ee401600a004a0120050018009f40e206e03401840bc04d0107603701760b0056827411803bb001f40e206102b8134041e40d606682ec14009d048f903701ac0bb0500274119c407c83c819a0c104e82678811e03f815c04001f00ed8010006102e015c03e0199601b006002d0120074023e00c803801a80cc0640247101e40cf06082b413e09db002000c205502800740331c02e00ec04001f00e8032fc07f03b01c40b603b00fc7c10007d02d80ec04001d,0x1856180d1790175416f1169a164315ea15911545150614c7147b142f13e31380132712db128f120f118f110f109310150f980f1b0e9d0e2a0db90d460cd60c630bf20b820b140aa40a3e09da0976091308b1084b07e70781071b06b7065405f2058f052d04cb0468041103bb0365030e02b70260020901b3015c010500ae00570000) else (0x2000fa07902b80dc04001900a7101e40e104f82775887101fc0f807801f7601900c1054028013209404802135881ce000e206e028013407803001680900190007e83e41ec0d805c5c010007103701b00d004f026c600f2061010006402c008ff07e830416e0a00204400c204d01800b40400110074001c20de06a83141410006102f01700a003c0100074034014dd81c502d015a800c003c818408203e01e00825c06e01f00c005e02900f801ec008003081700b004f010702357817c0a804f00fc780c204f01f008003e01a0077f83c41d80d006783041617e81580a803880c40237c04001f40e806c0268076c008003081780b805000cc001f40f407903b01b00d003c01c47807c02000f804c01dab838a05102780475707141abe40e406782c015e0ad053022f881000608282e902601200610208087941920b00548246000f1072834018a0b0d5c1c502aeb032e87140cbac0cba1c5028813c023ab838a0e588014006001d0088038011fc0f207102480dc04001900a004758197438a005f907b03941c20c505c7f835c17c0b805b82c8132036d625540a703380dc05e02a014009e04d007001358197438a085bc02000fa0790340160071e20ee072834018a0b0e805c02c015a0a90444700b802000e8068019ac0cba1c502afa83601920a004c82463005801c0080032014003eb103c81680b2019f405e02dc1640ad0548252aa071023c02f015808003e0048c01e40aa037010007c0339701740ae05600aefd029410a02c0144f824411e065d003e01b80c005e02a014809001d4103681940780380190053880fa05e02bc13408bd706482e016e0a004c825357071400bac0cba1c506aeb102f815009e01f,0x1376131312d6128a121a12021185113b10d7108010370fd30f890f0c0eda0e760e120dbb0d6f0d0b0cb50c690c120bbb0b4b0b010ac20a9d0a3a0a0a09be09820938091308e108950870081907aa0778072f06cc0632060005a90560051704cd049b045203fb03bc0366030002a9026a022b01fc018d013600ec00960071003f0000)) else (if page < 28 then (0x5801fa0fa07c83d81d80e805e02e01000610280083880bf04feb107c01840b405902a7101fe0bfeac7030be02000fa07a03a01c40cc03cc6c5d1077033c17c0aa04f80b8051d58e0606f032013c05fb00c105b827c1320948003fc1f20f406c02de5803c01780b4054011002c400e2061018007402200c004634057027808203ffd07903b41cc0adaaa0fe04e01f8039e40e406782f815e0aa053027fe41e40f1070833415e0918003e41e40f1077034015a0918003e41e40f106782b4123f20f2078838419e0ad048dd00480043c81d80e606e033c19a0c904679039819a0bc05682a41235541c009e030007aaa83001500400145d004c0063c81cc0e406682ec1600ad0525d004f007ae80270039f20f207883a81d3fc0fc07c83000230007903c41d00d40678314160084f206e035019a09f04e826412e0848003e41e40f107703901a00cd0584001e40f107703901a00cd05802a7fc1f00f207783a41c80c8ff07903bc1c80aff207883bc1c80afeac72d07b03c81dc0ea074039018c0a6f207883b41700ad054829bc81e20e406783341760ad054f903981c80cd06082ec15a0a9f2076839819a0adf207883bc1c80cfba05a70115d22d4808ae9169c13c02200f5d004f008803dfe0f207883bc1c90007c83d81e40ea06c02a7fc1e40ef072033fc81de0e406782beec13e09b0430213c81d40be05b82c81600a90530258111e40ea0730393fc1fa0f40708370177fc0ce05701c40de064d906a82f01700b205270835418209ff807803901900b805802a4148088e806402e01600ad0548260120084fe07803bc19c0aeba009c048020008203e0168068033b00b80548280132094048dd004e0260042011,0x136f12ca12a7125b123811b8114510f910b01066100f0fab0f6c0f300ef10e8e0e380dd40d7d0d270d020c9f0c490c0a0bcb0ba60b430b1e0af90abd0a810a1009a0092f08be0868082c07f00770071a06b70654061805dc05b705920553052104e5048e0452041603da035d032e02e5029c0253022401b4014401080095003f0000) else (if page < 29 then (0xbf02000fe07a03c813c07c037ba409e04e0260120021de05b828013e09a0474001e40f107603901a00af056cb00e204d01e00b40520118003881b80d004d01c00c00520260127283141780b005682abc81cc0cd05e02c015a0aa048f703041600af055027c11d97038804001700a003c01cd621c403e81e00c0020be02000fa07103281700797d05b82000f207402c00f006e0320100064029fa0db06082ec13a099e204041fc0f207803800fa0208e01840b603b0100074019c406082b81580a80500243880c105802823007902480dc04001f00c80232f02c415209002000b8021c407f83ac1b60bc059022f811abc23c06102a00f807601f00e805b811abc38811f03c81840b402600f80763804d01d808003a01a00cc001fc0f207403701a00bc03e01bf0307801c2000fd07d03d01e40f107302ef5883581a807902c8127f41e80d806a8334192094d6216007c02000c205e02d0140041c5026801758853819c06e03201780a8050027813401dc407e83e41ca0d5060c001fa0f407903981760ad052f903a81920b805b82a414c0a40447101e20c10506b10e203fc1fa0e1e0607203501980c95c0a804e01c408203100e4001f20f207883bc1d00c505c02d815fab8aa81c5088013c06002000c8047901a80c5060827413409904b0213f41c20c105f02e0140040f206a033c17c0a004f8264109c401f807eaa011403a011006801a000ff07d03b81bc0b79601b007802d0150090023e40e6066830415a0a904ec780bc037017808003e0190074001fa0f4075832c179ee0d70608280132094e202fc15fac0cba1c5072f6b0e204041e40c103c0083f41da0e505e02e0164094e2037813e09a04b023b880e406a033018a084f207882f816e0af05502a7880fa05f02f011e08be2050410007903081540780380100077f81f20f50600047880ae04f01e005c01e00858010006102f01540a0020,0x15b41550150414bb145714001383133a12d71281122811dc118510ed10a410400fe90f920f620efe0ea50e4e0dce0d4e0cf70c870c620bfe0bb20b5c0ae90ac60a3909ef098b091b08eb08ac086d08170799072606b6066005fd05da058e054404ed0497043303e903a0037d034b02f2029c0252020801b2016800ea00ae00570000) else (0x8003c81c20d40678334182099f206f835019e09ff206d03581a9140860427e83e41e40e405782b41538d8ba20f2072033c17c08e04200b8058028fd07c83c81d00e106a033c1920c50447c83c81c80de068033c19a0b005682a411c08bd8050026412c088f207203781a00cf065032415e0aa04d0230109fa0fa07603701600ad0464001f40f407103701b00d005c0287f83f41f20f2072035019e0becbe0c1020ff83e41e40e406f03501820aff207703901bc0d4068033c19a08e0274001e40f1072035019e0c506082a41090007903c41dc0d406803141820a904279035019e0be05d828013e0848003f41e40e106a033c1920c50505702b013809002680b802000d8003f41ee0f4079037c1a80bc8003f01e40e106f03681a80d00660326000ff07b03b81ac0d405f7903781a80be05d828013e08e0427e838413a09a04cde0100079032816008a038e284001e40f1070836019a0b005782830417c0b805782b41400408003c81e20ee06a034018a0b00548213e41e40f107703901a00cd06082c22005001780a40400110070022c008003081780b005000edc010007103701b00a00298003081780b605001d808003a014ff07c83d81dc0e106782ef8a0ff07c813bf41f20f207883901a80cf0628300160084008f1023c06102d807c0337804001e40e806102b80dc033c404001e40d0058014808003201400474839c17c0b705802bc155c406082c01237e8ba20ac0540097811abc38811d04001f40f207203681a80c205c02d015804a0220100053880f2076039819a0b005682465c07101f00bc0540260077f833c17c0b005782a81230007d03a01840b603e01d808003e016eac70308f81f40f207603880ec0711c02680ec04001f00e80535783800d40660320183c015c0ac0480104063e00e006703201200510276362e882b8150041018c001f20f2078835019e0c906282c010974813c0980480104043b60bc050027412808c9700f806002f011803b811abcaa811e08e018407c03b00f80740239c0c004f01fc0c205f0207101f40af056826bf41f20bb05c02c8148094bf01fc0f4079030817807c037,0x185817f417b81789176717111684160715701534149d144713d71374134f12ec126f11f111731110109f103c0fd80f5a0f030e930e570e000d820d2c0cae0c3e0bda0b830b2c0abc0a660a36099f095508f10873081d07ed07ae06c60662060b05b5053804c5046e042203d90383033702b9026d022401da014d00f700ba00640000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x2000f907903841b80cf0500247880f205782b4123e40e106b02ec14009d0467c83c81b40d405b8280132094ba00c105080700317401820a100f0072e8030414201e00c7101fe0f90790387880ff07c83c81e35541800ae02000bbe41e40e105d82dc13e099f907903681b20998003e41e40e106e034019e0a08003e41e40e106803341700a004cf903c419a0bb05b82bc15be40ee06a033c19a0c904f823809de40e106e03601a80d004f8276bc13e08f0427101e40cd057828013e09df2070835017c0bb04f827411de40ee06a033c19a0c9057827c09de40e106c02ec16e09f04cfc83c81760b704f8274133c405802bc14c09f0430213c81e20e405f02bc15208e0427903841b00be05b827c1335541800980200062000f207083781a80d0064828013bfe0f2070837c1a9bc0be050027c12c0890427e03c81ba0d4067833017c0a004f8212000f907903841bc0d00668282000ff07c83c81dc0de06a02ec15fc507903c41c20dc06c03501a00a0ff07e83e41e40ee07203781a80cd05f8266b412208d0434f824411e084ec05d82c015a08c0437903b81c80be05802bc15208e0427903b81c80be05782a414e08e0427903901ac0d406403141780a004f8274129e40e406f034019e0ca06302bc109e40d406782f814009f04e8213c81a80cf06082f813e09d0427903841be0d404fff83e81f20f207082f816fe40e106f835019f0007f83f41ea0cf05f02de000ff072035019e0be05bf903b01d00d0066832418809904602234019a0b0050026412208eff07c83c81c80d4067830417d920a904502273415a08d04367824411e084afc5550097f83c81be0d4067ff83c81be0d404ff141e40e606682bc156086ff07c83d81e40e106f82e3f41e40e106e835be41e40e106d03673c15e08f04257824411e084,0x14aa1446140913b31350131112d212931256121911da1184114810e41073101d0fad0f4a0f1b0ec40e610df10d9b0d450cee0c8b0c350bf60b850b490af30a760a1209a1093008a60877084807ff078f071f0695062505c2055f052304cd0491043a03e30366031002ad027e024f022001fb01bf0183012c00d6009a005e002f0000) else (0x3f41f60f906c82ec133ac0cba0fd07c83d01e40e405802b4153c407702c015e09f0427f83e41e40f107203841a80cd0608106000fd07a03c81be0d906a02f3fc1e40e406a033c192091042013aaa03c81c80de06a034019e0c5057821009d7e02500f2077030417c0af05502381080680328107880f2060027c132091e7e1c407f03e41e40c003f01f00e15501e40ee07203781a80d0067831411c0840274001fa0f4079037c1ac0d405e6e02ec16e0a90500274132084e203b01d00b005682a4133c407903b01c80b005682a758197438a0f2078833c13e04ef206a02ec16e09d04c8246e815501e40d406782f81760a0042004401e004ed45550e283c81b40d6d621c403e01e00e1c407903c415e0adff07d03d81e40e406a033c17dac0cba1c507903b81bc0d0067823809de40d605c028013e09b04c825810c084f2077039017c0b705802bc11c084f2078839019e0be05b82bc122084e203c813e09d04cf101e40e104f8267c81c80b705782ac14e084ba00ff079037c1a801e8003e41ec0f206f03681a80b805b82b815009901b7101f20f207083000239209104502273c19a0b00568280122084f207703901bc0d4068033c19208e0277903b81c80be05d82c015e08e0427903b81c80c105f02bc15a08e0427141e40ee06682f816e0b0057823bc81dc0e406082f815e0a90470213c81c80cf06082f815e0a90424001e40e106f03601ac0c104ef9035019e0be05b828013e0848003c81c20d40678324182099f207703901bc0d406783241220840274001e40e106c035019e0c90507141e40cf06682f816e0b0057e783241600ad0500244109f20c905d82e01600ad0548274109e40e406782f81760b00578213c81c80de068033c19a0be05802bc10804eaaa0fc07001f00c1c407e83e41e40f1ba01c40790078038010dda1c407f03e41e407e03e0183880ee05802bc11c084f2072033c17c0af0550298109c0cba055507901a80cc064e203f41f20f2070d5507f02b00fc02cd006482c015a0a0048823a000f9079038419a0b804c8247c81ac0cd05d828013a08cf207083741ac0cdf207083741ac09d,0x184e18051785173b16be165a15ea155d14b6146c13f9135f12fb1298124111ea1184112e1094104810090fcc0f690ee90e6c0dfc0d8c0d4f0d120cbc0c700bcb0b810b520afc0a7f0a0f099f092e08be085b07f70794073006b3064f05eb0595052504c2043803f903bc0370030a02c0025d020401c70188013200ce0078003c0000)) else (if page < 33 then (0x76b0e203f81f8020e200fc05f74005a025009002800d3a035816c07c03c01d80a803f8d015c0a80188047341780b005682a81537e01580a804800c65c06e02780f805e02a013007f1a02b8120041018de025008003c819c06e030014f101e20ad054f0832416009f0488230111760b005782b414808ce205e023008003c81a00c202000cdc010007103601a00c2030008d540e200f003e01d00c80440094007c03701780a805202000880380110007903401840bc050010006402d74813c0980480184042010ba009e048018404374013c0980480087401600a0048823810bd58e0655409702b810806e032013c07c03b01800bc009ac0cba1c507903c417c0af0500247f81f20f206f030017e0b7054828013e09c04c82441099809c04b824411e08d0426b03141700b605002781320858003f41f20f207803981c80e006082f81700b605402701230007e83ac1b60cdf904e02400820218003f41f20f206f83501780b8db05f028013e0960475d307e03c0170041018fc82700c2041010f9033c18a0bb05802bc14009f04c821008be40e406f035019e0ca064031818a0af04882138a0fe07903c019c0c804e01bc039e20cd058028013209104765e0e283fc1f20f206a830414009f04e026412203e01c00c0039748138090030810404374813c09c04801040430007f83d81e40e106b035017c0bbd806a82dc14009904b4001fe0f207883a01a00cd0587f83c81e20e106c0334141ac438814107f838410007102a0107880ff07e83c81e397c0bc0540278104041fa0fa072837019a0bcff079039017c0b005782a811d7e8ba21c407e83c81c80cd05800b0051ac42c00f804001840bc0500100076fc07f03c81c40bc04f01f00df8a0f907903641ac0d4068033c19a0a004c7b83c81c80cf05b82bc1540970427141fc0f907903901bc0d706803341800a004f8270122084f207203601a80d006783181600af054028413e08e0458218109f20f207203781a00cf06683201600ad04c02381120860427903b81a80d006782f814009f04279039019e0bb05802bc13e084bc01fc0fa079030815c0830007d03a01b009a02000e80500230007c83c81e20ea07202f816e0af01b7e83e41e40f107703a819e0cd,0x19731934191118c51861182217d9179a173616f716931663160d15c4155314ef1489140d139d1344130512c6127d11c9115610a5104f0fec0f2d0ef00eb40e500e070dbb0d7f0cf50c5e0bed0b970ac90a7d0a3109c00977091308bd084a080d07c1077807150695062205be053304c304040339027b020b01a8015100e100630000) else (if page < 34 then (0x8e01840aa03c0100074035e40e106b030413a09404671023a08003f816c04001fff07c83c81e20cd0580247f41f20f2070837c1a80c1ff07d836c1780a004e82538811e010007c03a011003ce80fe06b01e00ec05e01af907903841a00cd0608267c81e20e405d82dc15a0a9bc02000fe079030815406f7804001fc0f205802a80dfe41e40e105f02dc13e099f206002f816e0a004f82665007903380c005e0290126f02ec16e0a004f82381092c03e81c407802d01500a6000f9079038419e0cd0504001e40e106682ec13a091aa81c401800bc05a029008f101f40bc057827c117dac3880f106082b40417803c81d80e2065020ff83c81be0dd06c827bb01760b005782b4149c407c83c81e20c0008f1028004101e00c0041e00c005702a0120031e203c81c20b804e8266f807d03c81b00b8041d5e0fc03881b40cc02df106682ec1600ad0437d03041760b70550107341760b00568290117c408003c81e20af054c700fa04d00e80640231c030816c07601d00cf1025c07103580bc0538009e04c02400c2021bc01f40f206102b80df8812e038819c05e02de200bc05a01f00e8047880ff07e83e41e5c407f83e41e40c1e7e0fe07c01f80f18d03880a802080c7880fe06002b807fcfc1f00f003c01c3880f20708274133c407902bc15a091aaa0f004e01c00395541e00c00380103880f2070827c13babc1c00730307d83dc1de0e48003841bc0d806802765c072037019007c03701800bc05a0120070013c81c20de06b033c1920c504e826408b0007903c41c80d0066830415a08c8f017806e02000f806801d800b704f027013209604a02401112e03f813c07c03001780a801d820bb04e826411808b8003c81d80c205e0280080032016,0x13dc1385132f12d81282122c11d6117f112810d2107c10250fce0f780f220ecb0e750e1e0dc70d700d170ccd0c810c370bee0ba50b5b0b110ac80a7e0a3409e8099f0956090d08c30879082f07e5079c0752070806be06810644060505c60589054a050d04d004910452041503e303b4036a02d2025501e4018d011d00b900700000) else (0x1fa0f907903c41a80d00678314160084ed210007f83c81e20cf05682440f8078d6216004001e40e206102f014009a020e8213607903c016c0ae03800f806e0298003e81c409e03e01d80c005e02d008d5403e81b00c205001800b404801d008de02300b704001e40b00370128080033c507f03f41f20f2064830413e099c205e02680f807601f00e804401df40f407903881b80d805002480f3ec1e40f107603901c20d006082c38a0ff07c83c81c80de06a030416f2808c014409204501800a4040019ff07e83e81e40f1072035017c0b794046006e030014809803e019008c001c40d004d01e00c005a029008ff83e41e40e406f03501820b701b4001fe0f207203781820af054823aec10007d02a810407602000e806a000f207603a016004001900b0053e81e40e204901c00800320160045f810007f03c81b80c203700fdf810007f03c81780b603b01bd540b0817807c03b00f80740237e04001fc0f205b02780ec06fac438817c0bc01f40f207103279039019e0be05802bc15a0848f01fc09e03b010007c03a011b001e40e206102d81600a0020fd07c83c81c20de06d033c19bfe0f907903c41c80d006682c2aa04740d806102680c003a011f907903841ac0d40678274123fa0f907903841a80cf0668266aa04b00d803b01800b4018006ff07e83e41ee0f20788314177780b803e01d807c03a0190077101e40dc06d030415209d04cf082ec16e0af053827c108037d6210007f83b81c80de05d82dffc1f20f207203841a80cf05f79039019e0c105f02bc152084f907903841a80d0066830413ffe0f907903841a80d00668283c81c80cf06082f815e0ad0424001fe0f9079035019e0bb057fc83c81c20de0668304122060a003c018007c03a014008802f8817e08f02000fe05b010007e000fa07a02a80f004001d00655408e00ec03a01a00c804400d0006102d814007801f00e8033880ff07e83c814009f04e823afe08003c81d80e2030014809b880ff079037c1a80b8053026fa80c005a02a010007403400c8003f81d809e02f010007c035fc0f407603881840b804f01071026c07902b80e004c01fe203841600af050027c109f40f207101680a4018008fd07c83c81c20a004c824630037014808003e019002f100fa07902a807c03a019,0x1a09198c190c188c180c178f170f1691162015b1154214d2146113f01380130f129f122f11be114e10de106f100b0fa70f410edd0e770e140db00d4c0ce90c860c200bbd0b5a0af40a910a2f09cb09680902089f083c07d90776071306af064c05ea0586052304bd045a03f60392032e02cc0269020701b00159010400ae00570000)))) else (if page < 37 then (if page < 36 then (0x3880e0060828413c09c04c5f810007f03b01c40d603e01dde010007f03c815406e019d6217807c02000e8071035019006fc407f030013c03fe203d41de0b005782b77601cc0b5da8d5e0f003876a07803000e0040d621c40a081f40f207103265e0600278130090010fe03c01de0ed0720333ab1c0c38817107201fc0f207403881bb880af056828013a099042460070037010007c03201400471010007d03c81940b002000f8064029c08d5e1780b002000fe07903081600ac0370100076aa02000c205502800f006e02000e80640230007e83e81ca0c505e7283141780b805902539019e0be05b82c015e084d5c1c5088013c06002f01680800320110074700b804d01d808003e01d008eb10e201f80f8070c005702701300400170056e9027013009000a8043c01c00ae0560180082031e805802a414c088f907b03d01d00d8054f602c015a0aa04678030015c09802000c4052018f006002b81580a8018e362e882b8158041018dd008c02701300380100058011da8e826afcba1c507001a80cc060d406782ec16e0a004f8213881400600200082030f3be02000fa07902f816c07803b8e017009a03b0100074032011b505550480048021d58e066b032e87142e008003c81c40dc05001800befc08003f81f40dc06002d015009c03b01b8078025ac4aa814e06702100dc054028013c09a01f00279033c17c0b005782a8150098048823010c04fd6255408f02100a804f01f00dc04001f0027903681a80cf053027c13a0990470220109ac438817e09702dc10007f038819006002faa8111037017807c030017808003e019002702357955023c06102a00dc05e02000f8013e41e40e106683041600a004f0274122060e046af2aa071023811803080f005201d00ceb12aa071010007f03881900c205400f80770010007902b810407c03c01b808003374023c0c105082780bc03b01b807c01dc503e81b80d603c01d80dc06002f0074001fc0f407103581a00bc05002680fbc81c80cf05f02c015e08401d00d8059e40f107683a41c80cf064831411c04ebc04d816c08003c81d80d003e01b805bfc1fa0f907903bc1c80cd06282f0171e40da06a033c13e09d04c823810c084ed610007f83f41f40f907903b81bc0ad,0x1996193f18db1884181117d4178a1765173316f4169b164f16061586152f14cb144d13a6131912cf1286123011a3113f110010aa105e10080fcc0f830f470ee40e9b0e4f0de90dc40d780d220cd80cd00c6c0c080bc90b220a7d09e3094c08bf083507a8071b068e0604057704ea046d03ed036f02f2027501f8017a00fd00800000) else (0x18d8ba20ae05401c4063c407f83bc19e0c0018fe03e01e00cc064030015006e036010007002800cff83f41cc0e505d82e01640ad04e0260109e00c005702a01380400188072300f007003201800a8038010003a019e505e02e01640b0054829011a085de06782f816e09f04d0228109da0e506402f016e0b205802b41520980487101fe0fd07303941600ad05482770015c09c04801c408003100e5540e2021810806c02e014009a049010007c03a011e203981ca0c005682a412007103701000780310178074031c08d5e5540e202000f206102e014007802f010007c03bac43880f804001e40d006102d01500a004d010007c03bdac3880e605802b40f2071030816c09a03c010007c03bc407803941800ae0568274132031e203a41cc0e505c02c015a0990437101f20e505802b415209d04c7283241700b005682a4115c20cf05802b413209104763605702b00e2041018f902c015c07c03701900980320140047101e00c005601e00e0031017f101e00ac03c01c0058010f006002b00e00310178047880b0054829010007902c0104040019e2030015c07802000b8021a00cf06682c01520a0048eb10e204640fa07903881934019e0b005002741220860426b10e205840f2071030812407c02000ff101fe0e506002f01700ac052027012208603881b809204001780b0051fa0fa07283001780ac030817408002c00ef903881840b605802800ec04001d00a5d006002f816e09c030808403bac438807d03c81c40dc06402480f005e02c0140074025600a70500244118087d005f02e016e0b2058028012208701b6802c0140097048821e2005001800b404001d0088022000f907b03a01b1cfc1f80f80780204083820ad0548107dc1ce0b805802a4149da8dda0f00700204083f00f007002040fe041ff07083041780bb05c02c014174013c09801b805ee802e813809801f00f0076032015007c019c80cc06403141780b805902901098d815c09003881040638d815c0ac04801040637e8ba212806082c415e07103280e004dc08d5e5540e202000fe079030817004001f00e80471a1550388100078830417c03e008f101f20c004e02040e206100e708324132096048d5506002400800120085c02dc1600a9052024410f7e04001fc0fa07602780f8077ac42f00fd07d03b017808003c81840be05d02a00e003b7483880dc060828013c09d04601e40d0061014807802300071037014009a03c01800b4048011,0x1bf51ba91b5f1abb1a3119ce195018e0187d17f31782171f167815b915051451139d132c12bb1257120111ab115f10e3107f10280fd20f540efd0ea70e4e0deb0d6b0c850bfb0b7f0b190a650a1c099f095608f208b50869083a07f107a5075c06f906ba062d05bd0571052504a503fe038b032702eb029f024901e50131007d0000)) else (if page < 38 then (0x88014009a0300168080022007e203c415e0a9e205840f20550120066f008003c81d80b005501c6b10e205040fa0710268104041c407e03901600af056829013bc407f839019c0bc05802bc15409e04e82435887102820f003e81e40a8041e203f01800ad04f0100032011004f101800ad054029013c07d0200064022009aa81c406482c015a0a904e822811000600271007b8d038802e01600a3880af05682a7880fd07082f015a09d048ee02f01760ad04e8250117fa0ea07302f01600ad0557101fa0c905802b415208acbe0b805802a414808a03c81c40d37e04001fc0f407903880f806e02fd621c407c81f00c1c406082bc153c407f03f41820ac054029413a0990487101fa0c105e02a413a099e203f41820bc05682741337e01820b101600a36018209d04c825b880fd07202c015a0a904e8266fc07f03d01e40c203e01b807fe41ca0bc05c02c815a094e204001fe0f90770267b587101fa0c005e02bc15a09d04c8213880ad0548247880ff07e83d41a80cf056f101800b005781000580280087101800ae04c810005c01c00876b0e203fc10006102f01540a002000f803bb587101fe081038818758974038809903f817c03e015e203f81fa0f707a03ac1d20be05e02a813c09c047f101e80b8052027813809b04b8213880b005782a6000fe07a037013c07c03b010007c03a01600747807c03b010007c03a0160077d03c81c4092037010006402c008fc06703301800ac03c81d80e206e034010007002cd5c0ce04f004401ffc0f804801e00e206f0320043880fe07c038019c0c004e02601200790388100021c4080030417c0bc05c02c35887101fc0fc07c03c3f81f00c004801dc0800370086b12e807102820c004c82000e206101f00f007002c0110080024010e20274132091da06c8324133c4066832414009d04cdd006482dc12006101080478181f40f606603200effc1fa0f407603701780bbba01c40308084033fe0fd07b03841bc0be05deb10e205041800ae0540278100079038818408202e0100066aa04b80e406e032013c07c03701800bc05a0120027f83bc19e031,0x181417b01780173616df16791615158a152414b31428139b13851346131612bf1269121311bc114910d8109910690feb0f940f3d0efe0ec20e5e0dfa0da40d5a0cda0caa0c530bef0b8b0afe0ab20a4c09a709360906086f080b079c06f806b9065605b1055a050e04ab03d003a00371032702ce0282022c01ed019700d6002f0000) else (if page < 39 then (0x7101fe0fc07803781700b005682a411a086042f101bc0b0056829014009f045eb10e2038418008003e81e40e204100e8067880e006002b40e20600188043880c101880b35887102f208003e81d00d806101f008003fc404001f40f20720308154058028010006402dc0c3880c105801c2000fa07903881840b003c01c00c404001dff07d039c1bc0be05c02dc1600ab0548292000fe07903881840bc05801f00dc062020d621c404001fc0f207103081600a002000eeb10e202000fa079030814004001f00ec001f40e806c02680ec04001f00e8047811abcaa81c40b0818405201d00cf101e00d806683041600af056eb104001f40f2071034018409e03b01c008003fc407e83041600af056f0235787102f811e04001f40e806c030808003fc08d5e5d02aa07101820a104001fc0c204d00e8047880ff073839017c0b005782b7b817c0bb05802bc15a0a6bf01c406082c015a0a9e203f01ca0c105802b4152095e203b41cc0e406082c015a0a404ae340e201c406202c008f030e2047c10007f03c81c40bd0007903b01840bc05c02c00ec07002000f8076e807101980c100f0072000ff07d03b81a80cf05f6002701300900308100043c407f83b81bc0d4060828013a09904a023376004fa087101fc0fc07001f00c0020fd07d03d01b80cd05e02b78813a03f816c05401de20304142091e201e40c2055012007c0335543880f007002b8100060018007ee807101fe0c1050027403d1e030815c07c03700f80740353a03e816c07c03b015007f880ff06082bc04774038817c0b004701820a104001f40e206102a80463803c016808003a01a00c8047b5871018207e03c76b0e202040fc071030f1010007f02d80a804001f8f016c09e03e01d808003e011e204e80ba05b01f00ab880ee06782c015e084ba01c4060010404355038811e07082f013a094048822804001f00c805801c004e204bc0f60720300158070024010007c03a0140096b10e2050018004101f00e00417403880e104f024004201f008f102f207603701a00ce05e02c015c07c0388003fc1f40e106b82f816fac4ba41c405f02400820210086b12e9071017809e04d0240082021d6217804001f40f206802e8168071ac438814104001f40f20740308106f808003e81e80f204d01e5fa2e884b01580a802680f006002a,0x1a7719df197b18ee188a185a17cd173516f6166c15e2155814cb144b13ce135b12f7125d1213117910d2106e10180fcc0f680ef70eab0e450dae0d620d0b0cb50c2a0c120bac0b560b0c0adc0a850a1209b9095508fe08c1081a07b60777072b06d40670062605dc059d04dc043703d1036b02e00289022301b0013d00ca00730000) else (0x7563819ac4cbe5540e203841700b0054828013e09104001fc0f207603881b80c803e01d80e006e02f00cf101c20af056027c10007f03c81c40800310160064028010cbc6350e20300158071018f101fa0ac04081e40e206001880b3880ad03c81c40c0031016007803a0190087101800ae056810005c0280087e83981c80bb05802b4149ac438817e08e03f41600ad04001fc0ec0710320074029c404001e40ec07103280a4029ac438817902d0160070031014808003a01a00ceb10e2030010007f03c81c408201d00ceb10e205c41fa0b005782b410007f03c81c40cd9783880c005681c4062010,0x74305f3053404db046a03df037b03250271020d017300f300590000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2509 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9311 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000200000000000000000000800000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000200000000010102018002000182424010000000004980800002000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9312 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9312 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9312 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9312 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9312 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9312 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9312 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9312 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9312 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9312 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9312 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9312 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9312 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9312 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9312 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9312 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9312 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9312 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9312 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9312 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9312 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9312 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9312 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9312 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9312 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9312 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9312 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9312 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9312 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9312 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9312 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9312 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9312 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9312 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9312 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9312 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9312 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9312 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9312 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 13, refAt (2496+i.val)<9312 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2509) : refAt i<9312 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases he3_4 : i<256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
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
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9312, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2509) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9312, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2509
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cf88d98133e26ee04cf82498133e257604cf89c78133e270204cf83e28133e0f9204cf844e8133e15fe04cf855b8133e0f7a04cf83dc8133e090604cf82408133e097204cf82598133e0fb204cf83ea8133e257e04cf826781a460fa20691894d81a46052e0691835381a460bb206918348827de1fc609f782d9827de095e09f78268827de239a09f78650827de1afe09f785f882bd20d2306a70348c0a5c0d2312bf0348c02e40d2312e90348c1f640d2307d50348c1ce40d2304a70348c499c0d2312450348c18cc0d230c550348c2fc41a3505d9895f81766017205d9855b817660f7a05d983dc81766090605d9824081766096605d982498176625d205d98034817661cfa05d982d9817660e72126682d9c46cc0b6707d702d9c1b940b670a2702d9c37e40b67070502d9c1f6c0b67071102d9c22b40b670fe302d9c163c0b670d9502d9c1d740b67075b02d9c21ec0b67038302d9c1b440b670ef902d9c286426fd058f83728163e0e22058f839e8163e1456058f85418163e0562058f819883be2099f11b30267c4afc099f0dd90267c1b94099f07d70267c1c14099f13770267c124c099f12bb0267c4e3c099f00b90267c4e04099f07c50267c1f24099f0ab70267c1ef4099f07b90267c389c099f04830267c1204099f07d50267c1974099f04b90267c1f64099f0e370267c146c099f12990267c0a44099f04cf02c7c01a40b1f0e7d02c7c16340b1f073902c7c12a40b1f032502c7c28ac0b1f0fe302c7c406c0b1f08ef02c7c0ae40b1f04af02c7c2ac40b1f04ab02c7c2ad40b1f017302c7c268c0b1f028902c7c09440b1f0bf902c7c27e4174d058d837281636257e058d805c816360926058d8974816360fb6058d893384e32099f02910267c1f24099f089d0267c1f64099f00450267c389c099f04930267c133c0b1b0b9f02c6c4d2c0b1b0c9102c6c26a40b1b0af502c6c02d4264104cf88d98133e052204cf83e48133e0fb204cf80228133e1c4e04cf831d8133e099604cf81208133e051604cf874d8133e271604cf85588133e094e101a8265c1aac0997063b0265c0a44099707d50265c1974099704b90265c4ba4099707d90265c27e4099709f70265c47e40997098b0265c09e423f9031589bb80c5626f205d88036c0b7400db04b30036c4ddc00db04930036c033c00db00dd0036c4b9c00db006d018ac4de4062b11cb018ac4ab40b65006d8071801b61c4e006d8974801b60faa006d832e801b600da0315809380c56050a0315812580c560266031583ec80c56008a0315825c80c5609660315818a8132e272a04cb83e28132e0f9204cb844e8132e15fe04cb82658133e0fa204cf871b8133e0fa604cf81198133e192204cf888f8133e21a604cf88fe8133e15ea04cf8355847e2099707db0265c1f640997115b097840c5601c60315871380c5625d2031583ea80c560cba0315803680c56024e0315814280c5604960315809980c560262031583ec80c56008a0315825980c560926031583ed80c562702031583e280c560f920315844e80c5615fe0315818a8132e0fa204cb88ad84bc2062b089d018ac2bfc062b006d018ac1f54062b0e37018ac1f4c062b0233018ac3244062b111f018ac434c062b0af5018ac18ec271502dd88d980b7626ee02dd824980b7605ba0315816f80c5626f20315818a8132e019e04cb806e8132e082604cb884e8132e257e04cb82c78132e1fde054a8209c46cc082703ff0209c3f24082704e90209c4ab409d903ff826780ffe255a04ca818ac46cc062b0ab7018ac1ef4062b07b9018ac0b84062b04ef018ac3f24187102e188d980b86213a02e1895f80b8624fe02e186e580b861fde0dce816fc46cc05bf1377016fc0b7c05c304fb0170c165405c30fef02a840b7e236602df825980b7e26ee02df824980b7e019e02df806e80b7e05be02e1895680b861d2e02e182c980b861fde054e816fc46cc05bf04f5016fc163405bf0fef02a440b76097202dd825980b7626ee02dd89c880b76155a02dd83dd80b760f7e02dd83e180b760f8e02dd842880b76165602dd89ca80b760f8a02dd83e480b76113a02dd857f80b7616ae02dd834880b7605ba02df891580b7e26f607d0816ec12cc05bb04b9016ec4ddc05bb0aad016ec1eec05bb1395016ec1f1405bb07c9016ec4a6c05bb0493016ec1f6c05bb07d9016ec1f5c05bb07d5016ec13ec05bb0595016ec37f405bb0315016ec0ffc05bb02dd016fc0b7c05c30e7b0170c23ec05c303770170c0d84124902dd825980b76097202dd89bb80b76155a02dd83dd80b76272a02dd83e280b760f9202dd894d80b7607fe02dd82ef80b76062a02dd85ca80b76172202dd844e80b760faa02dd832e80b76092602dd897480b760fae02dd88e080b760b9e02dd824580b760e0a02dd805c80b7620aa02dd879b80b7605ba02e1868780b8605c2041381568104e0dce0413896d8104e246e041385158104e12ae0413855a8104e0826106988348479e19ba11e781668479e046a12a4882ac1f5c20ab0705082ac37f420ab07db082ac1f5420ab10e1082ac23ec20ab02ad082ac1b9c20ab0361047841a4626ee069189c881a46155a069183dd81a46272a069183e281a460f92069185ab81a462726069189bb81a46155a069183dd81a46272a069183e281a460f920691844e81a4615fe069185ca81a461726069185c881a460c66069183ea81a460cba0691825981a460926069183ec81a460c9a0691897481a460fb6069183eb81a461c6e069183e981a46022a0691811981a46270a0691855b81a4609f6069182ca81a460f7a0691818a81a46102e069186d481a460f6a0691878881a46272e069188e081a460b9e0691805c81a4627320691825381a460d52069184fc81a4603c20691868781a4623ce0691841581a461c9e06918348841560946105584d18415621c21055824c84152273307d709ccc1c142733031509ccc1f542733023309ccc1f642733011509ccc1f14273307c909ccc2e542733089d09ccc19742731) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf9831d82fe60d560bf9826582fe604820bf9841582fe61d360bf984c682fe6090e0bf9855882fe608e60bf9820f8239214d702910535c389c14d701b90535c4c8414d7134b0535c02d413510a1986e8828660f920a1983ec82866008a0a19871382866052e0a198353828660d220a1982a68286613ee0a1980f98286615ea0a1986408286617e20a1985fd828660c720d1680f9c0a5c03e707d900f9c29ac03e70ca100f9c090403e7026100f9c07cc229909f783e4827de172a09f7844e827de1c4e09f783ea827de0cba09f783ec827de046e09f7801f827de1d3a09f783c8827de133a09f78559827de08ea12568348c1a9c0d2307d90348c1f540d2306330348c44040d230d7f0348c2fc415e9) (ReplayFast.packedGroup 2 0x50cc1f241433089d050cc2bfc143307d9050cc011414330493050cc2864187307d1061cc38dc187305c1061cc0a4418730a6b061cc2fe418730b9f061cc2bd41873134b064842fe60faa0bf9811982fe60f920bf983ed82fe60e220bf983ec82fe6008a0bf9871382fe60cba0bf9832682fe625d2))))
def a0 : List (Nat × Nat) := [(54,0x1c403c81c40c004101880b003a010), (249,0x6b10e201f40f207102a808003e01d), (366,0x1c403c81c40c0031016007803a010), (367,0xe202b00e20310160078030010), (368,0x6360e2030015a09103880c403c018), (394,0xe203800e206002000c4058010), (511,0xe202c013009001700a0030010), (521,0x1c407082c012002e0140078030010), (613,0x35887102f007f03c81d80e205501f008003a01a), (615,0x1c407082b4152079038810006202c014007c03a010), (710,0xe203f41cc0c005682a40e204001880bc03a018), (711,0x3f01e00e707202ec1700b005682a4132086), (729,0x7101fe0fc07803901600ad0548278138099), (748,0x1c407f83f01800ad05481c4080031017808403e01d), (840,0x6b10e202000fa079010007c03a019), (1275,0xd121c407082c015a09904881f40f207102b808003e01a), (1292,0x34487101c20c005682a0122079038810006202f014008003e01d), (1333,0x1c0c38807f03c81c40b6031017808003e01a), (1532,0x34487101fa0b005681fc0f207102a808003e01d), (2090,0xe203781600a9050027c12208e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab0201c07e408070d550201c0984080702650201c09d408070d290201c22a40807049d0201c03ac080702150201c11cc0807001b0201c0034080710670201c4714080706ed0201c1bac080708e70201c4074080707f10201c1d6c1c11021586918085614ce02158242808560ca60215823c80856138e0215823782402028f11b300a3c1f6c028f032f00a3c37e4028f071100a3c1f5c028f0b4f00a3c1bb4028f0db900a3c4d5c028f135500a3c3654028f032700a3c3c541899005183e2801460f920051844e8014615fe005183e880146052e005182678014609660051825c801462536005186fc801460d4e0051804a8014601960051824580146172a005183ed801460e220051855b80146090600518240801460faa0051832e80146092600518974801460fb2005183eb8014621920051893f801461b9e0051838380146063a00518126801461566005180a380146156a0051802880856042a040384318100e0c8e040382e08100e0bd6040381e28100e1e36040384af8100e05a2040384878100e080606d9823781b661c1206d9825d81b661aa206d9843981b6601d606d9813281e7a0b830d5502e0c04ec14a1014788d98051e063a014783eb8051e0e0e014783ed8051e0e22014784568051e0796014781ed8051e056a014789068051e1a3e014787c48051e15ba014784878051e05e6014785e28051e1f06104c8028c46cc00a304930028c093400a30ab30028c1f5c00a307070028c12cc00a304b90028c1f2400a3129b0028c37e400a3089d0028c2bfc00a307d10028c025400a3048b0028c389c00a308ad0028c05ac00a306d90028c3d1c00a3005100a3c0f44028f02f300a3c10cc028f097300a3c2e8406d500518249801461c4e005183e480146012a00518126801461566005180b5801460db20051814b80146172a0051844e801460faa0051832e801460fb2005182e0801461c920051869480146028e005181248014604ea0051831d8014600a207a3854d81e8e171207a380448442a0db3031d036cc1a9c0db30297036cc2e540db3089d036cc1f540db3065d036cc4ba40db307db036cc1f640db307d7036cc0f540db3102b036cc2d8c0db3047b036cc3ce40db30f35036cc329c0db304af036cc3af40db3116d036cc09440db30273036cc095c0db3130705c441706049a05c1855981706063a05c1814b817060f9205c183ec81706008a05c18713817060fae05c180f98170613ee05c186808170615ea05c1854d81706190205c183c68170607aa05c1823d840aa099f0069034840936063a0d0e80a3c05ac028f06a700a3c0a5c028f009500a3c1f54028f065d00a3c1f64028f064d00a3c4ba4028f0d2900a3c0944028f024d00a3c20ac028f0ebd00a3c0244028f0b8500a3c051c13bd040988d98102626ee040989c0810260f8a040983e481026113a0409857f810261722040983ec81026008a04098241810260faa0409832e810260966040982498102625d2040983eb810262576040989c7810260172040982678102621920409850c81026090a0409803481026174a040983bb810261a1e0409855981026081205c18168817061e7205c185588170616c605c1817781706054e05c1824e8170607aa05c181ed8170607a205c18498817061df605c1855a817060dfe05c180f3817060b8206d983e881b66052e06d9891b81b66035606d9869481b6604ea0e6882e0c127c0b8300b902e0c389c0b8307db02e0c1f540b830e3702e0c29fc0b8305c1036cc13040db30c39036cc06ec0db306ab072741026236604098687810260f8a040983e481026113a0409857f810260fb60409838881026097204098259810260fae040983ea810260dae040984888102612260409843f81026054e04098155810260932040981e281026156a0409879a810261df20409855881026095e0409851c810260df60409837e81026090e040983768102611d60409820481b66116a06d981b081b6606ca06d9817981b66106a06d9836c81e8e0fa207a3871b81e8e179207a386c3825520db301e7036cc2e440db312e9036cc0a5c0db306a7036cc48dc0db309a3036cc04ec14ad040988d981026115a040983ed8102607aa040981e881026081206d9877d81b6614fe06d9894d81b661cae08e6836bc46cc0daf07c5036bc343c0daf0ab3036bc1f240daf089d036bc2bfc0daf07db036bc1c440daf07d5036bc19740daf04b9036bc12cc0daf095f036bc100c0daf06b3036bc28e40daf06d9036bc1b5c0f470f3503d1c1bec0f4706fd03d1c1bb40f4704af03d1c101c0f4702b503d1c2ad40f4708eb03d1c079c0f47016b03d1c1e8c1a2f08b5068bc12741a2f03d5068bc0f441a2f0efb068bc10141a2f07d1068bc0a5c1a2f0d29068bc09441345040588d9810161e0e0405821f8101614fe04058202824fa0f4711b303d1c12bc0f4706b303d1c22740f470aff03d1c12cc0f4712e903d1c1f5c0f4707d503d1c0d740f47036103d1c0d940f4702f303d1c38240f47083503d1c12ec0f47075b03d1c45b40f470d9503d1c1f440f47095503d1c38dc1b0d040788d98101e0dfa0407837d8101e0fb6040783eb8101e0faa040784878101e1202040784988101e0812040781ea8101e07a2040781ae8101e06ca0407877d8101e205a0407853f84a6a080711b30201c343c080707db0201c1f64080707d70201c3be408070b630201c0bbc080706c10201c0f54080703d10201c24c40807090f0201c3bec080706fb0201c0f14080704070201c100c0f470cff03d1c0ccc0f47037703d1c0de40f4707a3049f4257e0d5e095f83588257a1a1f03c10687c495c1a1f0f130687c0b2c1a1f02ab04874328605220ca1825c8328625d20ca183ec832860faa0ca185fb832861c9e0ca181418328605160ca180f08328621e211f8861cc0a44187307d5061cc08cc187300b9061cc227418730e27061cc1974187307d9061cc193418730b9f061cc2bd418730bf7061cc4d2c1873003f061cc0a04187300f5061cc02dc1359) (ReplayFast.packedGroup 3 0x70702e0c0c740b83024d02e0c2acc0b83020702e0c06ec0b8306d702e0c2fdc0b83091102e0c0a240b8302a702e0c35c40b8304af079a4100e2366040385e48100e0952040381488100e0f92040383ed8100e0fae0403870b8100e065e040381948100e11aa040389c18100e238a040384908100e1566040382578100e09620d708028c46cc00a300950028c4e0400a307c50028c1f2400a3089d0028c2bfc00a30b910028c1f6c00a307110028c1f6400a300450028c1f5400a3065d0028c12e400a304b30028c124c00a312e90028c1f5c00a307d10028c4a6c00a302970028c1a9c00a30df90028c133c00a300510201c3df40807032f0201c482c080704d10201c1c1c080701470201c2ac40807))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c183ea81706046605c1804a81706019605c1824581706172a05c1855b817060fb205c1802281706090205c1825981706092605c1820181706219205c1893f817060b8205eb86e7817ae239e05eb8034817ae1ca205eb89c4817ae17f205eb813c817ae173e0bb482e0c0a440b8307c502e0c389c0b83048302e0c1f6c0b8307d702e0c1f540b83) (ReplayFast.packedGroup 0 0x17060f8a05c183e481706113a05c1857f817061c6e05c183e9817060522))))
def a1 : List (Nat × Nat) := [(40,0x1c407e03841800ad03c81c4080031014807c03a010), (163,0x3880ff06682c015e0ad), (266,0x4a02380d805c02640d005c01e00e005202600f807403400c), (294,0x1c20cf05802b4132091), (513,0x34487101fa0b005782b411807f03c81c40d004d), (514,0xfd07a03841b60d906b032817609a), (515,0x6b10e203e01e00e105c02c014a0a004c8244118088), (516,0xe2038415a079038810006202c014007c03a010), (615,0x358871010007d03c807c03a019), (736,0x197c3880fd070830015a08c03c81c409a04001880a403e01d), (1199,0xce057027811e085), (1564,0x1ac438807f03c81c40b405401880bc03e01a), (1616,0x1ac438807f03c81d00e206e02f00f805e01a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b83e2804ee0fb2013b8022804ee0faa013b832e804ee0926013b8974804ee0fae013b8383804ee03ea013b8558804ee0276022b82ef808ae052e022b8353808ae0356022b80fc808ae10d6022b8130808ae04ca022b813a808ae1a52022b8454808ae093a022b807580852027711b3009dc4ddc02770aad009dc1eec0277080f009dc1f1402770493009dc12cc0277048b009dc4704027701f5009dc2ac402770095009dc1f24027705db009dc1f8c02770ab7009dc1ef402770817009dc4e4c02770e37009dc17840277013b00f5407d6063a01f58153807d203d707d900f5c1f5403d701eb0115c09e40457028b0115c3a6c0457065505ed407ae0faa01eb8119807ae0fb201eb8641807ae033601eb8120807ae048601eb874d807ae192201eb831d82bd2033707d500cdc08cc0337089d00cdc1f640337004500cdc389c0337065d00cdc27e4033704cb00cdc2e7c1769013b83ea804ee0466013b818e804ee1c2e013b83e2804ee0f92013b8713804ee0cba013b83ec804ee03d6013b80fa804ee1562013b80cd804ee23fa013b816c804ee0276022b81f5808ae04560251812880dd613f2037480cdc1f1403370ab100cdc1f540337023300cdc0c7403370e1700cdc1f2403370e2700cdc1974033712e900cdc09e40337028900cdc0a2c03370bdb00cdc27e40337065500cdc1aac03370a6700cdc2e7c033703eb00cdc04ec033501f5818e807d6078a01f5878d807d6121e01f5815583c02033707c500cdc1f240337016700cdc066c03eb118d00fac2bd403eb0cc905d3407ae063a01eb870b807ae0f8a01eb83e4807ae1c4e01eb83ea807ae075601eb8153807ae156201eb809d807ae05b201eb813c807aa027707db009dc1c540277031d009dc1f14027707c9009dc1f540277065d009dc1f64027704bb009dc0964027703f7009dc12d402770bdb009dc0a2c02770249009dc0dd402770647009dc07d402770a59009dc04ec07b70ab501edc0f6c1a3d0375844e80dd61c4e037585da80dd6174e0375802f82eca03d707c500f5c0a9c03d70ab100f5c1f5403d7023300f5c1f2403d70e2700f5c197403d712e900f5c0b6403d7028b00f5c2f6c03d709f900f5c0dd403d7065500f5c1aac03d701eb01fcc299c07f30ba701fcc066c07f30cc9057a40b660faa02d9811980b66113a02d9871380b6613b602d983b880b66168e02d9895984e22054f02d9015340eae095e03ab81ba80eae04a203ab81f580eae075602a681f5c12bc07d707c501f5c1f2407d7089d01f5c186407d704b301f5c2ac407d7016701f5c3af407d704b101f5c081c07d7085d01f5c2acc07d708e101f5c0b8c07d7075d04494059e0f8a016780b380fae02e603eb855980fae156a03eb81718263a06eb023301bac1f1406eb07c901bac227406eb065d01bac2f6c06eb09f901bac1aac06eb0b4701bac2e7c06eb0bf701bac0a2406eb0ebd01bac126406eb02a701bac2ac406eb0d7101bac05cc06eb0ab301bac2ad406eb02e304c740a9e059a02a7878083c6a00a311b30028c389c00a313770028c124c00a312e90028c22b400a307db0028c1f6400a307d70028c1f5400a307110028c4e0400a307c50028c1f2400a3089d0028c2e5400a30aff0028c102400a300cb0028c025400a300510153c38dc054f07d30153c08cc054f02910153c1704054f04730153c0fac054f0ab10153c0a9c06eb04af01bac0cf406eb0de701bac12a406eb037501fcc0fe4086b03bb021ac1c1c086b086f021ac1c04086b0479021ac4e24086b0b47021ac2e9c086b11fd021ac09e4086b0289021ac0a2c086b0e9b021ac299c086b0d71021ac3af4086b092f021ac1214086b04a1021ac2acc086b0499021ac1274086b0f23048640fe60f9203f983ec80fe60faa03f9803480fe610fa03f985fc82e7a077711b301ddc154c07770f7d026840dd6095e037583e280dd60f920375844e80dd615fe0375871b80dd60fa60375814880dd60faa0375811980dd61c4e037583ec80dd6096a037583b480dd608920375822780dd617b60375812180dd605160375864180dd623fa037585d380dd60c8e037589c480dd614b20375831d80dd60276037585cf80dd60ffa0375857a80dd6156a0375880b80dd615460375864880dd61566037581fc80dd6090a037581dd825c2054f13810153c0144054f05c10153c11cc054f07c50153c1f24054f089d0153c2bfc054f0e370153c1f4c054f02910153c0254054f048b0153c1f6c054f07110153c12cc054f07d90153c0dd4054f032f0153c0de4054f033b0153c4324054f0f390153c0fdc054f06f50153c1bfc054d03f7849a80fde07ee09388153c122c054f10c90153c22b4054f07d90153c1f5c054f07d50153c1c04054f04b50153c2f6c054f02410153c2324054f11c30153c0bbc054f02a7021ac0c741261037583ed80dd60e220375824980dd611c60375837980dd60df60375837e80dd60dda0375837580dd606ea0435849a810d607ee093881bac46cc06eb049301bac032c06eb03eb01bac11cc06eb138101bac1f1406eb07c901bac227406eb0aff01bac38dc06eb07d301bac122c06eb0ab701bac120406eb04b301bac22b406eb07db01bac1f6406eb07d701bac1f5406eb0375021ac10fc086b043d021ac3654086b05eb021ac4274086b0f39021ac49fc086b032b021ac1b24086b036b021ac10d40daf0efb036bc126c0daf0b9f036bc21f40daf11c3036bc0a9c0daf031d049841b26236606c983ec81b260fae06c983ea81b2605de06c9817c81b261b9e06c9877d81b2610fa06c9824d82e7a0bd7050502f5c223c0bd7032902f5c1b3c124903eb83ed80fae0e2203eb845680fae0fae03eb81f5817ae083e05eb8168817ae1e2a05eb8282817ae1c2e05eb8197817ae219e05eb8193817ae0de605eb837e817ae0dda05eb8490817ae124a05eb899d817ae212605eb836480daa0b8307c502e0c124c0b8307db02e0c1f640b8305c102f5c2ac40bd703eb02f5c107c0bd711c502f5c0de41dd5) (ReplayFast.packedGroup 3 0x251871b809460bc2025181198094604a202d985cb80b66011e02d985f280b6601f200f48128c1f5404a3065d0128c478c04a30eaf0128c019404a30acd068d408ae052e022b89c981f4202771377009dc2ab4027707bb009dc203c027707c5009dc1f240277053d009dc169c02770ab7009dc1ef402770817009dc36a4027707b5009dc3c44027707d9009dc011402770e27009dc120c027707d5009dc1974027712e9009dc04ec045705510115c487c045706330115c01a40457087d0115c23240457005b0115c019c0457010d0115c3154045711e30115c267404570d1b0115c2e5c045706810115c18b40f35013b8259804ee26ee013b8245804ee2382013b804a804ee155a013b83dd804ee101e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x251829e809460b4e0251855b809460f7a0251840b809461b52025183da809461e2202518713809460faa0251832e809460fb20251832680946006a02518267809460fa2) (ReplayFast.packedGroup 0 0x25189bb80946155a025183dd80946101e025183e2809460f920251844e8094615fe))))
def a2 : List (Nat × Nat) := [(40,0x7101c20ad03c81c4080031016007c03a010), (157,0x3880e105602440f2071030010006202c014807c03a00c), (179,0x65f05802bc14009904881c40a204d), (205,0x3ab1ac438817e0bc02000fe079038808003e01d), (245,0x3ab1ac438808003f81e40e2068026808003e01d), (250,0x1c20cd05802bc132091), (277,0x76b0e202b0102079038818006202c), (296,0xe2038415808003c81a008003101600a404001f00e806402800d), (339,0x3341600af050026412208d), (477,0xe2030015a09802000b8030010), (507,0x1fa0fa07a03b01c20bc), (757,0x1ce0cc06002f816e0b0055027012008d042010005c010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9910034c47842489005f83ed8017e0e26005f818d8017e0faa005f823c8017e0c6e005f831a8017e1446005f857a8017e1162005f898b8017e04860bdc8028c1f6c00a307130028c0c6c00a3089d0028c1f5400a302330028c006c00a30d1b0028c456400a30c7d0028c11e400a306350028c090c00a30a230028c22c4262d001b83ec8006e009a0a6a8006c4ddc001b04930006c1f64001b07d50006c0b74001b04830006c0114001b006d0006c2adc001b07bd0006c0c54001b00510006c2ab4001b04fb0006c205c001b07bb0006c203c001b07c50006c1f24001b089d0006c2bfc001b022b0006c0034003712bb000dc2064003700b9000dc006c00bf005f0034c154400d3121f0034c18cc00d304cf0034c1f4400d30e370034c178400d302330034c013c00d30a6b0034c2e7c00d30d1b0034c1aac22b1005f88d98017e0fae005f82d88017e0e0a005f85568017e0f76005f84078017e0f8a005f83e48017e113a005f857f8017e0a7a005f82d38017e156e005f83de8017e102e005f86d48017e0f6a005f87888017e1c4e005f82408017e0972005f82598017e0fb6005f83ec8017e0faa005f81598017e063a005f85f78017e0956005f802f801a60df600698373801a6080e0069802a801a60ed6006986c1801a608e60069832a801a60d4e0069823d801a605de00698179801a607aa006983c1801a60fa20069877c801a61df600698251801a61e0e0069821f801a606120069836a824fa00bf11b3002fc16c400bf07d7002fc1f5400bf031d002fc0acc00bf0bef002fc1c1400bf0aad002fc1eec00bf080f002fc1f1400bf07c9002fc12cc00bf07db002fc482400bf08f1002fc0d8400bf076b002fc483400bf0917002fc1bdc00bf06ff002fc1b7c00bf05d5002fc362c00bf03d1002fc48fc00bf073f002fc3bec00bf129b002fc10fc07ed005583eb801560e0a005583ec80156008a00558713801560faa0055832e801560df60055802a8017e0ed6005f86c18017e0c72005f823d8017e093a005f84588017e136e005f812182672003707d7000dc4ddc003705b1000dc1c1400370aad000dc1eec0037080f000dc1f14003707c9000dc14f4003705a7000dc2adc003707bd000dc205c00370da9000dc1ed400370f11000dc1f6400370045000dc1204003707d5000dc197400370493000dc121400370069000dc1544003702b3000dc2fbc003704ab000dc006c00bf0655002fc11e400bf063b002fc18e400bf076b002fc360c00bf0361002fc0bbc00bf02f3002fc127400bf03d5002fc23c400bf09b7002fc2a6c00bf06e7002fc092400bf07ad002fc022c2215001b82498006e26ee001b82d88006e0fae001b83ea8006e090a001b81598006e17de001b82558006e0172001b83828006e155a001b83dd8006e101e001b83e28006e0f92001b844e8006e15fe001b825c8006e0966001b800d8017e0fa6005f871b8017e0bbe005f83538017e00aa005f89048017e11e2005f81b08017e0ed6005f89068017e0dee005f82ea8017e247e0d8a802ac1f5c00ab0705002ac1f5400ab065d002ac1f6400ab064d002ac4ba400ab06fb002ac121c00ab0d83002ac20ac00ab049d04db4014e0d4e005383eb8014e0e0a005383ea8014e0cba005383ec8014e0c9a005389748014e0912005380758014e11e2005384548014e090e082a800dc124c003707d7000dc1f5400370485000dc0acc00370bef000dc12ac003700b9000dc1c140037089d000dc389c0037065d000dc1f640037064d000dc4ba400370233000dc006c00a7004f0029c2e7c00a706ab0029c334400a70bdb0029c122400a7082b0029c121c11e1004f83ea8013e0466004f805c8013e1c4e004f832e8013e0fb2004f83268013e2696004f85fb8013e135a004f81408013e016e00f4800dc0acc00370485000dc1f5c00370705000dc389c003707d5000dc11ec0037003f000dc017c0037076b000dc245c00370ca1000dc1b7c003703d1000dc1aac1535000d88d98003626ee000d8556800360f76000d8407800360f8a000d83e480036113a000d857f800360456000d829e800360b4e000d855b800360f7a000d840b800361b52000d83da800361e22000d82ed800360fc6000d83ec80036008a000d8713800360faa000d832e800360966000d8249800360c9a000d8245800360196000d804a800362382000d809d8003600aa000d82428003600d2000d80278003600a6000d82a88003603ea000d85588003602ce000d800d80036001a0251844580946007a025180438094604a202d9811980b66271202d9807a80b6619a202d985a380b66050202d9835580b66173e0bf68128c46cc04a30aad0128c1eec04a3080f0128c1f1404a307c90128c227404a30aff0128c176c04a307e30128c169c04a307d50128c197404a307d90128c193404a312e90128c1f4c04a30e370128c177c04a306a70128c07e404a3086b0128c329c04a302730128c09ac04a308290128c3af404a306470128c4a3404a308630128c219404a3069d03cd401562366005582598015626ee005582458015623820055804a80156155a005583dd80156101e005583e2801560f920055844e8015615fe0055829e801560b4e0055855b801560f7a0055840b801561b52005583da801561e22005582ed801560fc6005583ec80156008a00558713801560faa0055832e801560926005589748015604a200558329801560caa00558319801560c720055802a80b660aa202d980fa80b66156202d980f580b66001a02d983e980b66111602d9871b80b66007a02d9804380b660bbe02d980fc80b6610d602d985cc80b6604ca02d984ce80b660c4a09c68128c46cc04a304b30128c4ddc04a3048b0128c470404a300950128c2ab404a307bb0128c203c04a307c50128c1f2404a3089d0128c2bfc04a305db0128c1f8c04a304930128c1f6404a30251016cc154405b301f5016cc2ac405b301eb016cc3a6c05b307d3016cc098405b30e37016cc177c05b306a7016cc07e41aa9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f877c8017e1c1a005f81d08252a00a311b30028c4ddc00a30aad0028c1eec00a313950028c1f1400a307c90028c2e4400a30b930028c2adc00a307bd0028c205c00a30da90028c1ed400a30f110028c425c00a305950028c389c00a3031b0028c227400a30aff0028c124c00a307d90028c014400bf07d3002fc38dc00bf05df002fc017c00d300690036c063c00db0d1b0036c2ad400db004d0036c0adc00db03cb0036c1e2400db09150036c2ac400db04750036c2dcc00db026304ce4017e0fb6005f83898017e0636005f83e48017e25d2005f83ec8017e08f2005f831a8017e00be006d8511801b6179a006d8458801b604ae006d898b801b61562006d813184c0a00d307d50034c197400d3) (ReplayFast.packedGroup 2 0xd307d90034c095c00d307d50034c197400d304b90034c07e400d30b730034c32ec00d302750034c029c00d309b70034c078423f1005f88d98017e0636005f824e8017e031e005f855a8017e056e005f86a18017e0796005f83c48017e122a005f84878017e15ba005f83678017e0592005f81f48017e1f02))))
def a3 : List (Nat × Nat) := [(6,0xe201e40e206001880b003a010), (13,0xe061c403f81e40e205b01880bc04001f), (39,0x381871010007f03c81c40bc031017807c034016), (40,0x1c407082b015209d04882000f2074038810006202f0160080032016), (41,0x3880b0054822010007d03c81a004e014), (42,0x15503880a9052828013209104001e40e8068017808003e01d), (47,0x197c3880ff07082c015209d04881e40b2019), (52,0x6b10e202000fa07903a01c40b605802680f805e01a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88300dcc25bc037309e300dcc11d403730ab300dcc12140373047900dcc34040373097900dcc11fc1359018f83ea8063e0cba018f83ec8063e0c9a018f89748063e0c6e018f83558063e136e018f811f8063e1056018f80488278a00e711b30039c4e0400e707c50039c1f2400e704930039c033c00e700dd0039c038c00e7007300c7c427c031f013b00c7c1364031f12ad026a404ee2366013b884e804ee257e0e328039c46cc00e70073009dc4274027712bf009dc2ae40277054b009dc20540277005107cb401ce2366007381ff801ce00a200738034801ce212e0073826c801ce255a04d48034c13b400d312ad02744013e2366004f80068013e26ee004f85568013e0f76004f89ca8013e0f8a004f83e48013e113a004f85ab8013e15fe004f81158013e00be004f884b8013e213e004f8027801a609f600698275801a600a204cc802fc4ddc00bf0493002fc372400bf056f002fc205c00bf00cf002fc037400bf0ab9002fc4ab40ad1004f88d98013e26ee004f85568013e0f76004f89ca8013e0f8a004f83e48013e0926004f80278017e019e005f806e8017e00ba005f80288017e1f2e005f840b8017e152e005f895682ae200a308a10028c1f5400a3065d0028c4ba400a300730028c464c00a30051002fc049c00bf0af5002fc346c00bf012f0544401760a9e005d89568152200a306690028c228400a3089d0028c2bfc00a312e90028c01cc00a301270028c04cc00a310250028c2b340fa5004f88d98013e26ee004f85568013e0f76004f89ca8013e0f8a004f83e48013e113a004f857f8013e172a004f83ea8013e0cba004f82598013e0926004f83ec8013e0c9a004f89748013e156e004f82b78013e0aa2004f83de8013e212e004f840b8013e0b2a004f890f8013e1c4e004f80278014609160051804a8014623820051870b8014600a2005d80268017600ba005f83548017e0d4e005f83e88017e1c6e005f82f08017e0466005f812d8017e0372005f85a38017e1092005f89a58017e135a005f84238017e0912005f823a8017e091a0924802ec46cc00bb07c9002ec014400bb1097002ec165400bb07d5002ec017c00bb0e37002ec017400d305e10034c0a2c17b5005f87138017e194e005f83ec8017e009a005f83348017e1c2e005f83e48017e1722005f85c98017e156e005f83de8017e102e005f86d48017e0f6a005f87888017e172a005f844e8017e0faa005f832e8017e0972005f82598017e0c9a005f89748017e0bbe005f894d8017e04ae005f85c28017e1976005f86fb8017e091a005f81318017e04ea005f87508017e136e005f85598017e0f22005f86808017e0082005f84d68017e1052005f80138017e0056005f83228222a00a311b30028c385c00a310970028c165400a30e270028c1f6c00a307130028c0c6c00a30b950028c227400a307d50028c197400a304b90028c12cc00a307d90028c193400a312e90028c346c00a30051002fc329c00bf09b7002fc0a2c00bf0275002fc017400bf05df002fc4a6c00bf0df7002fc2e2400bf128d002fc128400bf04a7002fc191c00bf082b002fc11e400bf0bab002fc25a400bf0377002fc0b2400bf0f01080e401762366005d884b801760b2a005d871380176194e005d870b801760fb6005d8389801760636005d83ea801760fb2005d8326801761c6e005d81f7801760bc2005d81198017623fa005d866880176174e005d8244801762712005d823c801761756005d84b48017606ee005d8164801761e0209248028c389c00a3089d0028c2bfc00a30b950028c1f5400a306a90028c1a9c00a306ab0028c1f4400a30af50028c38dc00a302370028c178400a3092f0028c2e7c00a30b470028c0a2c17ed004f88d98013e26ee004f884b8013e0b2a004f83ed8013e0e26004f818d8013e156e004f85568013e0f76004f89ca8013e0f8a004f83e48013e113a004f857f8013e0926004f83eb8013e0faa004f895d8013e0b62004f840c8013e0e0a004f80288013e0d4e004f83558013e0fa2004f871b8013e07de004f82f08013e0466004f8027801761872005d868d80176158a005d823f801761972005d87bd801761756005d8145801760582005d837d8017625b6092e8028c46cc00a300b90028c1f5c00a307050028c4ddc00a310970028c165400a30e270028c2ab400a307bb0028c4e5400a307c50028c1f2400a3089d0028c2bfc00a307d50028c197400a304930028c1f6400a3064d0028c4ba400a30051002ec017c00bb0d1b002ec017400d307d10034c38dc00d305e10034c08cc00d30c7d0034c0a2c00d302490034c2fdc00d300f50034c2e7c00d304890034c18dc00d3013b0034c20ac00d304870478401760926005d83ed801760e26005d8036801761562005d805c801761c4e005d83ea801760cba005d8974801760fb2005d83eb8017603f2005d8034801760202005d80828017600ba018f89818063e1082018f81348063e01d609a68034c46cc00d304930034c1f6c00d307130034c01b400d30ab10034c07e400d30e270034c0c6c00d307c90034c4ba400d3018f0034c09d400d300690128c2de404a30d010128c2b1404a30ab30128c3dec04a303c10128c0b2404a30f130128c490c04a302a9048a4063e113a018f83ea8063e0cba018f825c8063e0fb2018f84628063e136e018f80f08063e251a018f88fc8063e014e0cba8034c389c00d307d50034c197400d312e90034c090c00d302490034c09d400d309ad0034c2de400d300b70034c442c15e9005f88d98017e26ee005f85568017e0f76005f89ca8017e0f8a005f82498017e0fb6005f83898017e00da005f85588017e212e005f82ca8017e1c4e005f83e48017e113a005f857f8017e0fb2005f80268017e009e005f83e98017e1c6e005f802f801a600d205de8027c1f64009f004d0027c06e4009d013b8237804ee056e013b82ea804ee14e2013b80c7804ee047e09e28036c0c6c00db07890036c287c00db0c4b0036c0f1400db02ad0036c28dc1df1) (ReplayFast.packedGroup 3 0x251844e8094615fe025183ea809460cba0251825c809461a5202518497809460fa20251871b84a62045707d90115c0134045706690115c1f6c0457032f0115c385c04570e270115c1f240457089d0115c2bfc045707d50115c1974045704b90115c1934045702430115c0924045702750115c06e4045704890115c03d4045712990115c38dc045701470115c1f4404570b730558406e60f9201b98492806e6110601b9823a806e6156601b98680826b2011f11b30047c385c011f07d50047c00d4011f0e270047c1f24011f065d0047c124c011f0d1b0047c063c011f0af50047c2b14011f02370047c3e04011f092f0047c08fc011f02430047c0924011f110b0047c1224011f008f00dcc24940373))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x32f0134c385c04d307110134c124c04d307d70134c4c6c04d308d50134c108c04d3127d0134c4b7c2535015183758054605a610668020c1f6400830b730020c098c008301990020c095c0083004d0020c1f54008300350020c389c0083065d0020c12e40083064d0020c4ba40083078d0020c293c0083004100a8c054404d30b9b0134c191c23f1) (ReplayFast.packedGroup 0 0x134c1f6c04d3))))
def a4 : List (Nat × Nat) := [(32,0x35887102f008003e81e40e807103601780b605902680a403e019), (39,0xe202b00f207103000c4058010), (40,0xd621c40708300100079038810403e019), (46,0xe202c015809801700b0050018), (47,0x71015809c03880c405801c), (52,0xe202c013c09001700a003c010), (54,0x38419a0bc05802a413a091), (57,0x3880e106002b40f207102080c4038010), (71,0x1a243880e105e02bc15409d04001e40d005a01880a403e019), (157,0xe202b4138091038810406201c), (168,0x1760b005782b413a085), (199,0x38808003c81a00b005501880a4032016), (220,0x344847817c0b005782a814c05401f007c034016), (277,0x6890e205e41c20c005802bc15a09004001e40e205b020007c02c010), (296,0x35887102f00e106002401000790340160080010), (308,0xd621c407c03c019e0c005782b4108031)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4770020c1f540083065d0020c12cc008304930020c1f5c008310970020c427c008300050020c38dc008300410039c1f4400e704850039c01cc037310c900dcc154c0373059700dcc1c14037312ef00dcc00d40373115700dcc2ad40373125900dcc3c5c03730fe300dcc23c40373032300dcc21c403730ef900dcc1d74037306e100dcc0b4c0373098504ae401ce1bf2007383ed801ce02a200738867801ce028e0073877c801ce095e00728002c1f14000b07c90002c2274000b0aff0002c0384000b0ab70002c1ef4000b00df0002c11dc000b04b90002c12cc000b04930002c1f6c000b07d50002c1f4c000b11f70002c0014037312ad00dcc05440373026900dcc20540373059100dcc2acc0373121f00dcc415c037301bb00dcc4d2c15f9000583e2800160f920005844e8001615fe000583e98001609660005825c800162536000580688001601c20005823b800160926000583ea800162192000582a9800160b2e0005896e8001600e20005855a80016000a01b98532806e6047e0e5a8020c46cc0083109f0020c425c008307c50020c1f240083089d0020c2bfc008300d10020c037c008300e10020c11dc008304b30020c124c008307d70020c1f5400830df90020c38dc008307d10020c0104037302d700dcc0b4c03730ab100dcc3be4037301f900dcc01cc037310c900dcc154c0373059700dcc1c140373032300dcc4bbc0373007100dcc00d4037308f100dcc4a9c03730f17055a401ce113a0073857f801ce0fa2007383ed801ce0e220073855b801ce0f7a0073823b801ce0faa0073832e801ce097200738259801ce0fae00738956801ce065e0073897a801ce219e00738193801ce102a007382a6801ce25da00738490801ce094e00738739801ce0e7e00738492801ce243e0073882b801ce096200738922801ce0d8200738365801ce24f6007384b7801ce093a091c8027c22b4009f07d70027c1c14009f032301b5401062366004186fc801060fb600418388801060926004183ec801060fae004188338010610f6004187bd801062192004181998010606f2004182198010607f60041838280106127a004189b68010624fa09748006c46cc001b04b90006c12cc001b13770006c124c001b07db0006c1f64001b07d70006c00340083004f0020c1c44008313790020c4e04008307c50020c1f24008300730020c01040373109d00dcc4afc0373127700dcc0b3c0373031b00dcc4b8c03730f7b00dcc4a6c0373043300dcc0fec03730df900dcc014c0373006100dcc21ec037308e500dcc0ccc0373037700dcc0de403730a1f00dcc24f4037308e700dcc49f40373073904ba40186115a006183eb801860de600618375801861df20061891a8018605f2036a8029c28e400a706fb0511401062366004189bb801062702004183e2801060f92004180478010617260041803980106156e004183de801060f72004186d380106113a0041857f80106172a004183ea801060cba0041825c80106096600418249801060fb6004183ec801060fae0041826d8010616c20041884b80106213e0041840080106187600418713801060082005388648014e0a0a005383828014e0dca0053805c8014e18ce0053896d8014e0372005383e88014e2536005383538014e00a6006186948018614e200618462801861a360061855a80186170a006180268018604ae0061878b8018619760061847880186091a006181918018619fe0061816983be200a711b30029c37e400a706a70029c02e400a707d50029c00d400a70e270029c1f2400a70b950029c227400a7065d0029c1f6400a7064d0029c4ba400a707db0029c090c00a702470029c092400a702750029c298c00a700530030c01840457110b0115c03d4045704b70115c08d404570df70115c2e9c045704bb0115c040c045702570115c129c045710710115c2bd404570ab30115c126c1fa9006187138018625d2006183ed801860fb2006183ea80186016e0061804680186135a00618082837da00a706a70029c1f6400a702750029c298c00a702490029c37e400a700b90029c1f5c00a707050029c1f5400a700350029c1f2400a70b950029c227400a7065d0029c12e400a704b30029c124c00a712e90029c128c00a711b10029c346c00a700530030c2bd400c30d010030c2e2c00c3110b0030c2acc00c30df70030c2e9c00c304890030c4a0400c304bb0030c129c00c308f10030c23bc00c3093d0030c3c5c00c3043104764014e04ea005381248014e048e0053811f8014e0d4e005383ea8014e006a005387138014e0cba005383ec8014e0c9a005389748014e0fb60053831b8014e1a2a005384f18014e00c2005382378014e00a6022b807a808ae134e022b811a808ae02060df680dcc1b94037307d700dcc1c14037307d500dcc00d403730e2700dcc1f14037307c900dcc227403730aff00dcc1974037304b900dcc1f640373064d00dcc38dc037312dd00dcc1f4c0373129900dcc2ad403730a6500dcc08fc0373028b00dcc092403730bf700dcc03d403730b9f00dcc1224037307a100dcc11bc11e1004189bb801062702004183e2801060f92004180478010609260041802084aea011f089d0047c2bfc011f02970047c0a44011f07d10047c38dc0fa5004188d9801062702004183e28010609660041825c801060f92004183ed801060926004180a88010604d20041855980106012a00418197801061c2e004183ea8010617260041855b801060f7a004183dc801061b4e0041884f8010616c20041840080106212e0041861d80106006a0041871380106113a0041857f80106172a00418388801060cba004183ec80106011e0041833480106009a004181158010604a20041868080106008201b9871b806e60fa601b9894c806e604b601b989a5806e613f201b980dc80aa6091202a985a382e8a008307c90020c227400830aff0020c2e54008304b90020c12cc008307d50020c1f440083129b0020c1a9c00830be30020c051c00830b850020c01041561) (ReplayFast.packedGroup 4 0x7388d9801ce0082007383ed801ce0e22007383e2801ce0f920073844e801ce15fe00738047801ce01c20073855b801ce0f7a0073806f801ce08ee00738249801ce115a007383eb801ce0faa007386fc801ce1c6e007383e8801ce0d4e00738039806a6255a01a98867806a620ce01a980a3806a6102a01a982b5806a6095e01a98447806a6156201a9835a806a60d7201a986aa806a604c201a9885c806a60eee01a986e7806a60e0201a987e4806a6210e01a988fa806a606c213548039c46cc00e707c50039c1f2400e7089d0039c2bfc00e70e370039c1f4400e706a70039c010400e7008f0039c038400e70ab70039c034400e704770039c1f5400e7065d0039c12cc00e704930039c1f6400e7064d0039c4ba400e707db0039c1f5c00e710c90039c49ac00e708190039c1c1400e707b70039c4b6c00e7007300d4c3f24035311cf00d4c154c03530d8100d4c35fc03530bf100d4c346c03530af500d4c34a403530e6700d4c06a403730c5700dcc09040373010504c5401ce156e0073840c801ce0f6e007383eb801ce0e0a0073844e801ce15fe007383e8801ce0fb600738388801ce115a007382cb801ce099e007386e7801ce144e007382d9801ce1df20073839c801ce24ba0073836e801ce056200738939801ce162a095c8020c46cc008307db0020c1c44008307c50020c1f240083089d0020c2bfc0083008f0020c0344008300df0020c03840083))
def a5 : List (Nat × Nat) := [(2,0xcbe1c407f030015a09e04e826011408003c81c4062011), (6,0x7100f207103000c4058010), (32,0x32f87101c20c0056829013a08a03c81c4062011), (39,0x3880f605f02a412c087), (41,0x2ec1600ad050027412208b), (48,0x7101ec0d705f02c015a0a5050024411808a), (57,0x32f87101fe0e106002b414808a03c81c4062011), (71,0xd621c407082040f2071)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20783f48081e0e12020787c68081e1ee20207896b8081e16f6020783e98081e090a0207808a8081e051e0207812a8081e03520207855b8081e2576020783de8081e0cb20207804a8081e0f72020780f58081e09b6020780d58081e1282020781308081e051a020781328081e10d202078103808ae0d6a022b835c808ae0e02022b8962808ae096a022b88fa808ae1506022b89aa808ae0e7a022b81b0808ae19ba022b8498808ae0c8e022b88e6820a2040f07d50103c1964040f04850103c1f5c040f07090103c11cc040f0e170103c4ba4040f07d90103c223c040f11090103c1b3c040f0c3b0103c39f4040f09250103c0114040f03dd0103c1224042901eb83ed807ae065e01eb870b807ae0fae01eb8633807ae25ea01eb80a8807ae1df201eb839c807ae0e7601eb8193807ae26aa01eb844181e520353103f0985405ae2366016b89bb805ae000a016b8249805ae255a016b8006805ae1c2e016b855e805ae155a016b83dd805ae272a016b83e2805ae0f92016b844e805ae16ae016b857f805ae0fd2016b85de805ae25ae016b85bd805ae261604fa8020c46cc008306f30020c4ddc008300050020c124c008312ad0020c003400830e170020c12cc00830f7d0020c4de4008313810020c1f14008307c90020c227400830aff0020c1fa400830f8d0020c4b5c00830b7b0020c010402d7103f098540106236600418249801060dd6004185bd80106090a00418884801061c2e004183eb801060dda004188eb8010626ee004189c0801060f8a00418559801060f920041844e8010615fe004187b8801060fa600418103801060fb20041812a80106051e004183ea80106022a004185ca801061efa0041837e801060df60041895680106092200418974801060fb60041855b80106257600418277801060f7a0041804a80106148e004183dc801060512004181468010610be00418020805ae0776016b873e805ae006a016b8568805ae173a016b8782805ae170a016b866e805ae1346016b8631805ae02d60ab48020c46cc008307d50020c1f6400830aff0020c3dc4008307d30020c0454008306fd0020c1bec008306f30020c1f5c008303dd0020c22d400830bd90020c318c0083047b0020c2e7419b9000d88d98003601c2000d806f800360b7e000d87e0816ea000b11b30002c12cc000b13770002c124c000b07db0002c1f64000b04b90002c0034000b04770002c0384000b00df0002c4d34000b0ab70002c2d6c000b080f0002c1ef4000b07e30002c1f14000b07c90002c2274000b0b570002c023c000b0aff0002c01cc000b07110002c0104000b06ed0002c1bac000b06e50002c4324000b08150002c385c000b032f0002c09a4000b000500d4c1f440353129b00d4c1a9c0353101d00d4c051c03530f5d00d4c2ac403530dcb00d4c4c44035312f300d4c07e40353136502b5400162366000583e28001609660005825c800160f9200058020800160dd60005823b800160dca000588648001604d2000585598001601c20005855b800160f7a0005806f80016102a0005837d800160fb60005838880016011e00058249800161c6e000580d4800161b920005884b80016213e000581f78001625c2000480d4c1bac035301a900f5c121403d7006b00f5c44241b9501a988d9806a60f9201a9844e806a615fe01a9871b806a60fa601a98103806a60faa01a98119806a60fb201a9808a806a60fb601a98197806a61c2e01a98375806a60dda01a9837e806a60e2201a98047806a60fae01a980d4807ae07ee01eb825d807ae087a01eb84ed807ae1b2a01eb813d807ae065201eb88a4807ae124a01eb87ae8372a035311b300d4c081c035307d500d4c1f640353011500d4c1f6c0353032f00d4c385c035306eb00d4c1bb4035306f300d4c1f240353089d00d4c22b4035307d700d4c0cf40353041f00d4c379c03530ab100d4c0ca40353040300d4c4d540353092500d4c21540353075300d4c11d403530f5d00d4c09640353036b00d4c372c0353047b0955401062366004183ed801060e22004183e2801060f920041844e8010615fe004180478010601c20041855b8010601a20041806f8010608ee00418259801060926004183eb80106008201a98358806a60d6601a98198806a618ce01a9885e806a619fe01a98471806a6156201a98367806a6095e01a980d4807ae219201eb8935807ae103201eb8382807ae0f6e01eb8115807ae0fa201eb871b807ae1bce01eb83e9807ae145601eb8560807ae057e01eb8255807ae120601eb87e4807ae0b2e01eb8988807aa045711b30115c2adc045708190115c1edc045704770115c1f64045706a70115c3554045702610115c42e404570dcf0115c3f24045705970115c4c4426c901a988d9806a60fb601a98388806a611c601a98257806a6156e01a983de806a608ee01a98456806a60fae01a983ea806a61c2e01a98956806a61f2601a98492806a6102a01a982b5806a623ea01a98899806a6065201a981ac806a60e0201a986e5806a6262201a986f3806a608f201a983e8806a60d4e10048039c4ddc00e700e10039c2adc00e707bd0039c034400e704930039c355c00e712ad02e7401060f8a004183e480106113a0041857f8010601a2004180188010601c20041823b80106097200418259801060926004183eb801060faa00418020801ce00e601a9894d806a60fa601a980d4808ae2192022b896e808ae156a022b81158091e144e0247877c8091e056201b88115c2adc045708190115c1edc045711cf0115c154c04570d81069a406e6236601b983eb806e60e0a01b983ed806e60e2201b98456806e6145601b986c5806e624e60bc880d4c46cc035307db00d4c1c44035307c500d4c1f240353008f00d4c1f5c03530e1700d4c0cbc035310cf00d4c419c03530b4f00d4c12bc03530de700d4c223c035306bb00d4c12a40353032900d4c3ab4035306b500d4c4e0c0353135500d4c12c40353075500d4c268c035301e700d4c2ad40353091d00d4c0e9c1291) (ReplayFast.packedGroup 3 0xef900b5c0c8c186d004188d9801060fae004183728010616ee004183ed801060e220041838480106115a00418020805ae0666016b86ca805ae258a016b8208805ae0d6e0d248020c1f14008306e50020c1c44008310750020c33fc008308e30020c2ac4008306b50020c12bc008301ab0020c3494008304ab0020c105400830ee90020c05cc1569000d88d980036000a000d82598003626ee000d8249800360faa000d83ec800360c9a000d897480036115a000d83ed800360fae000d870b80036255a000d80068010602d6004189bc80106270200418388801061efa00418197801060082020783e28081e19fe020785a78081e11c6020783e48081e1562020782578081e113a020785ca8081e15fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ab8249806ae0dca01ab85bb806ae0fb601ab8388806ae25d201ab8456806ae09b601ab8020806ae02d601ab883a806ae19fe01ab8471806ae111e01ab8367806ae0da201ab81c1806ae0eb601ab85eb806ae150601ab8870806ae24ce01ab823e839f202d711b300b5c1f5c02d706e500b5c2ddc02d707db00b5c0ccc02d7033100b5c365402d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1ab83e2806ae0f9201ab83eb806ae0e1201ab80d4806ae156e01ab83de806ae0f7201ab805c806ae0fb201ab844e806ae15fe01ab83e9806ae04aa01ab8147806ae090a) (ReplayFast.packedGroup 0 0x6ae096601ab85de806ae2702))))))
def a6 : List (Nat × Nat) := [(2,0x388079038818006202c), (6,0x3880af038818006202c), (32,0x65f0e203e41600ad054821410007d03d01c40dc01d), (57,0x3880ac03880c4058011), (181,0x7101f20b005682ac152084), (212,0x1ac43880fc07802f817009002080c4042010), (213,0x7101fc0fc07c830017c0ad05482700fa07101880bc042010), (220,0x7101fa0f807803201600ad0548290110085), (245,0x1c407f03f01e00b005782b414809d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x138d00d4c406c03530a2b00d4c2ac4035302b900d4c05d4035301a500d4c2ad40353018b04e44068e0dca01a383eb8068e0e0a01a382598068e092601a383ed8068e18ce01a3896d8068e20ca01a384008068e24be12c880ccc46cc0333007b00ccc40c403330d4500ccc3f2c00d101418450805060faa0141832b80506097a01418353805061af601418982805061bf2014180d484c4a001b11b30006c0014001b04b30006c4ddc001b04930006c1f5c001b04b90006c2ef4001b10c90006c0034028300cf00a0c0384028300e300a0c3a5c02830ab900a0c4e04028306e500a0c06ac0283022b00a0c1ee4028307c500a0c2ddc0283050f00a0c36b4028307c900a0c2ac40283004100a0c40f40283007b00a0c351402830fcb0701401061142004183ea801060cae004189748010625ee01268006c46cc001b04b30006c4ddc001b0bbd0006c4324001b07d70006c1c24001b04b90006c0014001b04930006c4ba4001b08ad0006c1f6c001b07d50006c0664001b0c3d0006c13ec001b12490006c145c001b07c50006c1c44001b06e50006c02e4001b07e30006c1f24001b0b770006c081c001b0ab10006c05d4001b01ab0006c1464001b029b0006c068c001b016b0006c33fc001b04730006c0104001b000d00a0c1d94028312c500a0c104402830c3700a0c11e402830d2500a0c28fc0283036300a0c3be4028311c700a0c319c0283049d00a0c0bfc028304db00a0c4d0c0ef1000d88d9800360fb6000d83728003602d6000d867f8003608e6000d8115800360356000d844e8003615fe000d83eb8003616ee000d81038003620fa000d8388800360e12000d825980036115a000d83ec800361b2a000d88f4800360eb6000d80a0800360fa6000d86fc80036001a01f981c1807e6147e01f9836883be2028301f900a0c068c0283029b00a0c05d40283089d00a0c095402830b1f00a0c3ba40283028d00a0c09bc028309d900a0c2c84028309b300a0c3374028301410579401060fb6004183728010602d60041867f801060456004185de8010603560041828c801060fae004185bb80106040e0041838880106187a0041838480106096600418456801060fb200418169801060d6a004189398010609b6004186928010623d2004180208091e001a0247812a8146a02d711b300b5c08ac02d707d700b5c1b9402d70b7700b5c1f6c02d7071100b5c1c2402d70bbd00b5c22b402d7033300b5c0cc402d7016b0123c3654048f12590123c1d94048f0c6f0937408ae2366022b8372808ae0fb6022b8388808ae0fae022b8384808ae115a022b8472808ae1fc6022b8593808ae24e6016a80d5c46cc035707d700d5c1b9403570b7700d5c1c24035708ad00d5c1f6c03570e8300d5c379c03570bc900d5c1ae40357016b0593406662366019989bb80666156e0199825980666177a01998864806660916019983eb806660e120199800280666092601998456806660fb60199806880666269a0199803980666103201998407806660dca019983db80666195e019983e2806660f920199844e8066615fe019980cc806ae0fa201ab8741806ae1bce01ab85e4806ae0d7201ab80b582c9a033311b300ccc081c03330ab100ccc1f24033304b300ccc12f403330dc500ccc37e4033301ab00ccc0664045704110115c47a41fc5020788d98081e0dca020783ed8081e0e22020783eb8081e0e12020784568081e20ea020786d68081e1b9a020780b58081e24e608e480d5c46cc03570df900d5c1f2403570ab100d5c06640357041100d5c00341fc5019988d9806660dca019983ed806660e22019983eb806660e1201998456806661a4a0199851f8066602e6019981998066602d6019986ca806660d6e12c480b9c0a6c02e707db00b9c1c4402e712e900b9c22b402e707d900b9c33fc02e7047300b9c1ad402e70ef900b9c319c02e706d100b9c372402e7038300b9c01fc02e704bb00b9c330402e70c7100b9c447402e70c9900b9c098402e70e61057a400362366000d83eb800360856000d86fc800360dca000d83ed800360e22000d85de80036115a000d839f800361b2a000d83ae800360882000d867f800360706000d849b800360da2000d821b800361a32000d8186800360d72088e8002c4ddc000b000d0002c001402e70bbd00b9c05cc03330b5700ccc1f24033307c500ccc1f040333121900ccc0c54033300d102f640016001a000580028066626ee019983f48066615fe0199844e806660f92019983e280666033201ab89c0806ae01c201ab840784d32033307e900ccc2bfc0333089d00ccc1f24033307c500ccc1f040333125502ee405ce236601738006805ce000a01738259805ce26ee017385de805ce1f82017380b9806661d2e04fa80b9c46cc02e70f7100b9c428c02e704b300b9c2ef402e710c900b9c3e3402e70fc100b9c1f5c02e7070900b9c124c02e707db00b9c1f6402e707d500b9c1c4402e7138100b9c1b9402e707c500b9c1f2402e7089d00b9c4b5c02e70aff00b9c39ac02e707d300b9c06ac02e70dfd00b9c0d6c02e7037100b9c0dcc02e708ef00b9c41d402e708e300b9c12ac02e7041500b9c2ac402e704af00b9c2ad402e7017300ccc0664040f02090103c1414040f103f0984406660fb20199812a80666051e019985c88066625d2019983ea80666182a0199877480666115e019984d1806660ce6019980cc8081e0512020785cf8081e168a11a880d5c46cc035707d900d5c3dc403570fc100d5c4e04035707c500d5c1f240357089d00d5c2bfc035707d300d5c09540357028f00d5c12cc03570bbd00d5c4324035707d700d5c124c035706e500d5c2ddc035707db00d5c1c4403570f8d00d5c1c24035712e900d5c22b4035701a900d5c4924035700b900d5c06ac040f109f0103c496c040f0fe30103c3654040f0dcd0103c12bc040f075d0103c1d6c040f0ab10103c33fc040f03830103c0b4c040f030d0103c3e84040f0d190103c2ad4040f0d890103c12d4040f01730103c12ac1829) (ReplayFast.packedGroup 3 0x1a3802e8068e0f8a01a387038068e0c6601a384fa8068e216e01a3857a81f22028300cf00a0c2ae4028307b900a0c038c028300dd00a0c2284028307d500a0c195c0283000d00a0c0014028304b300a0c4ddc0283049300a0c4ba4028307d700a0c432402830dd900a0c2d840283050d00a0c3a5c028304f100a0c1c140283138100a0c1b9402830da700a0c1f14028307c900a0c227402830aff00a0c0504034707d100d1c06640347012700d1c04bc034701d700d1c092c034701a300d4c3104035301a900fcc0ffc03f3018d0925406a60dca01a983eb806a60e0a01a98513806a6035201f9839c807e6083a01f9892e83f92035311b300d4c1f14035306e500d4c1f5c0353070500d4c1f6c0353))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d9009dc068c02771381009dc4afc0277013b00d4c1f14035305b700d4c152c03530e0700d4c1f240353063300d4c27d4035310b7057a4068e01c601a384508068e25d201a383ea8068e0cae01a389bb8068e024e01a380978068e026201a380678068e153e01a3806e8068e001a01a380028068e092601a383ec8068e0ba601a389ca8068e00be) (ReplayFast.packedGroup 1 0x27700e3009dc2284027712e9009dc1f5402770657009dc4ddc02770127009dc04bc02770131009dc0504027700dd009dc033c0277000d009dc00140277))))
def a7 : List (Nat × Nat) := [(2,0x1c4038818006202c), (6,0x3880f905701c406202c), (32,0x6b10e2030010007d0388134082020), (157,0x3880ae04e02600e204101880b0040010), (160,0xe202b812007102080c4058010), (181,0x3880f905802b41560a9), (185,0x1ac4ba01c405f02c015a0aa052022410c07d038818409a011), (204,0xba41c405802400c204101700a0042010), (213,0x3880fd07c82c015a0a9), (277,0x3880f907602c015a0a9)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b300c7c1204031f049b00c7c11f4031f07c500c7c1f24031f089d00c7c2bfc031f07e900c7c1294031f07db00c7c1f5c031f12bf00c7c1b94031f04ef00c7c25b4031f018f00dcc1ac40373137d00dcc46dc03730f0d094f4063e0dca018f83eb8063e0e0a018f83558063e031a018f81508063e0faa018f832e8063e25b6018f896e8063e136e018f855a8063e049e018f80bd8321a028311b300a0c1f14028307c900a0c227402830aff00a0c1fa4028306ab00a0c18dc0283010b00a0c0634028302a100a0c1f540283065d00a0c2e4402830ab700a0c1ef4028304b300a0c1f640283064d00a0c4ba4028307db00a0c1f5c02830f9700a0c20540283070500a0c4afc028306e500a0c482c028304db00a0c319c028312db00a0c26dc0283023f00a0c093c0283082b00a0c264c02830d1d00a0c11bc0283062100a0c23c4028312eb00a0c0c8c02830ab500a0c1eb40283017b00a0c2b8c028301b903e84042e156e010b83de8042e0fb6010b83eb8042e090a010b89448042e00fa010b840a8042e0e0a010b895f8042e0dca010b82778042e09b6010b86338042e1bfa010b81808042e1646010b877c8042e107a010b817a823e2010711b30041c0634010702a10041c4e04010707c50041c1f240107089d0041c2bfc010707db0041c1c44010700b90041c032c0107107d0041c1f64010707d70041c1f54010700830085c23040217010b00a0c087c0283021b00a0c078402830ba700a0c029c0283014100c7c2bd4031f023700c7c00ec031f0eb100c7c42c4031f108100c7c1e3c031f04b500c7c1f44031f04a300c7c2bcc031f0bcb00c7c2724031f07d300c7c2acc031f04a100c7c37e4031f043b00c7c4a04031f093900c7c24f4031f043106f34050625d2014183ec80506228e0141812e8050603aa01418525805060d0a079a8085c0634021707d50085c19740217107d0085c4ba4021707d90085c26dc0217092f0085c4194021706a90085c08dc0217010b00a0c072c02830ba700a0c2bd4028300a700a0c09740283131d00a0c1e6c0283068304e54020e2366008380c68020e0faa0083832e8020e2702008383e28020e0f920083855b8020e0926008383ec8020e0c9a008383eb8020e047e008381248020e01060141857a80506046e0141801d80506119e0141853e8050601ea01418237805061f2e014182448050616d201418382805060dca08f08041c46cc010702750041c093c010702410041c0634010702a10041c4e0401070ab70041c1ef4010704930041c1f6c010707d90041c42dc010711470041c3e5c0107017b0041c0874010708150041c2ad401070c770041c4afc010706e50041c1464010704db0041c319c25b9004788d98011e26ee0047802e8011e156e004780068011e000a004783ec8011e0faa0047854f8011e0b9e004787b68011e2492004789c78011e1032004784078011e0cba004781508011e012a004783db8011e0f8a004783e48011e0106004780a08011e031a004780248011e1f2e004783198011e1d5e004785cb8011e008e018f80c78081e03f2020781208081e216e138680fcc063403f307d900fcc1f5403f3092f00fcc419403f3023700fcc016c03f310b7057a4063e0faa018f832e8063e0cd2018f83558063e270e09b68024c06a40093018d0024c1f54009300350024c063c009101a98032806a6048610648024c1f54009300350024c389c0093018d0024c1f6400930b870024c2b840093004900d4c2bd403530b9700d4c08dc03530d6f00d4c08fc125d01a383ea8068e006a01a383ec8068e18aa01a380228068e00ca0b8680a0c020c0283138f00a0c02540283124900a0c0a84028307d500a0c197402830a9f00a0c203c0283050500a0c2adc0283049300a0c1f64028303bb00a0c0b84028312b900a0c05040347018700d1c1aac0347088900d1c0904136d014188d9805060fb201418022805061c4e0141894a805061fde014183e2805060f920141815080506094a014183ea80506019e014180cb80506035e0141809d80506093a014180c580506156a0141815a80506028201a380338068e039e01a387308068e171a01a383bf8068e13fa01a382398068e156601a3824c8068e156201a3841f8068e169a0f1280a0c46cc028301af00a0c065c028307d900a0c011402830e2700a0c4a5402830fef00a0c1f5c0283070700a0c1f24028304a500a0c4ba402830b8700a0c2b940283047b00a0c11d40283091900a0c11e402830d6700a0c12640283017500a0c20fc028302d10558404ee0fb2013b8022804ee0faa013b832e804ee0fae013b84e5804ee2692013b80e7804ee01da0b868067c2bd4019f0dfb0067c08dc019f132f0067c090c125d0083855b8020e1032008383db8020e0a0a008389448020e0776008381708020e00de12b8802ec001400bb1377002ec033c00bb00dd002ec2ae400bb0141002ec017401070083009dc01ec02771319009dc0b7c027712bf040a401762366005d80a08017601c6005d806e80176019e005d8450801760faa005d832b80176001a005d80028017626ee005d897480176024e005d80d1801760276005d861f8017600ba01a989c0806a6257e01a983e2806a60b6e01a982a5806a6250a07c8802ec038c00bb08a1002ec4ba400bb07d5002ec195c00bb1377002ec049c00bb0133002ec04bc00bb00cf002ec2a7c00bb00dd002ec003400bb0005002ec124c00bb05d3002ec4e5400bb005d00d4c164c035307c500d4c063403530a8900d4c464c03530eb300d4c2bd40f9101a380718068e114201a389748068e0faa01a3832b8068e26ee01a380938068e028201a380678068e153e01a3855c8068e000a01a380d1806a6257e01a982d2806a60a7601a9840b806a6272a01a9894b806a60f9207c480d1c038c034708a100d1c4ba4034707d500d1c195c0347137700d1c049c034700cf00d1c2ae4034700dd00d1c0014034704b300d1c47040347081500d1c14e4034705a300d1c4e040347129700d1c1f240f89) (ReplayFast.packedGroup 3 0x10b831b8042e0d56010b862f8042e0372010b89b98042e22b2010b811f8042e0fa2010b825b8042e0466010b84db8042e0fa6010b810f8042e1bf2010b821d8042e1c02010b82518042e036a010b849e8042e24fa0ab28041c4e04010707c50041c1f240107089d0041c2bfc010707e90041c0634010702a10041c1f540107065d0041c1f6c010707110041c032c010704b30041c124c010707d90041c1934010712e90041c042c0107008300a0c18dc028306ab00a0c0504031f136f00c7c1f44031f018f0103c4324040f01b90103c321c040f01750103c087c040f0ab10103c26dc040f02d10103c107c040f082b0103c121c11c901b983eb806e60faa01b980e5806e6049e01b988b984bea031f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298759800a6170e0029857a800a6020a0029811b800a6036200298647800a6125e00298420800a617ce0029852a800a6261e002984e9800a60052018f80d68251a0283077300a0c451c028301b1057a4042e0faa010b801a8042e000a010b803a8042e031a010b81508042e0cba010b83e48042e113a010b857f8042e1aee010b89bb8042e0fb6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2983ea800a6006a00298150800a60cba0029805c800a620fa00298974800a60fb6002983ec800a60282002980bd800a602ea002980b6800a6043e0029810e800a60352) (ReplayFast.packedGroup 0 0xa600ea002980c6800a60346))))))
def a8 : List (Nat × Nat) := [(20,0x1ac438816003c81c40c205401880bc03e019), (35,0x71015c07101880b8058010), (36,0x358955038808003c81a00c2031014808003e019), (46,0x71015c07102080c4058010), (65,0x1c407c030015c0ad03881840800310178078032010), (103,0x6b107c02000f206803081680a803e01b807c03a01a), (133,0xd121c403c81c40aa03101600a003e019), (157,0x358871010007903081780b805802a008003e01d), (160,0xd6216003c81c40c205802a014004001f), (212,0xe2047c1000790340184040019), (220,0xe2058410007902c0154040019), (252,0x1ac438817804001e40d006102a008003a019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d82c6808f609de023d86fe80132043b0493010ec497c2591020783eb8081e0dca020785138081e257e0207855b8081e0f7a020783dc8081e0fb6020783ea8081e06c2020781768081e11e20207861d8081e0562020780378081e1df2020786338136a03a707d700e9c4afc03a704d100e9c124c03a706e500e9c289c03a700cb00e9c1ddc03a7138100e9c1f1403a707c900e9c2adc03a707bd00e9c1ee403a704b300e9c1f6c03a707d500e9c4a6c03a701d30103c0d84040f02ed0103c23c4040f0c3b0103c0ac4040f05d90103c3be4040f0c67026d40756156e01d583de80756096601d5886480756102a01d582a68075605c201d586d480756252a01d580378226203a711b300e9c37e403a7048500e9c2adc03a707bd00e9c1ee403a7049300e9c1f6c03a707d700e9c4afc03a706e500e9c134403a70a2700e9c439403a70c3b00e9c176403a704db00e9c25f403a70c6700e9c0ac41df1001b88d98006e0196001b83eb8006e0eee001b89c08006e0f8a001b83e48006e113a001b857f8006e0fd2001b805c8006e156e001b82528006e0966001b82498006e25d2001b83ed8006e003601d381708074e219201d382778074e09a201d383728074e1bfa01d381768074e1f9601d3826d8074e009a01d389338074e0b1a01d387f18074e1b9a01d3894d8074e12d601d383e88074e156201d388f48074e226201d383538074e09460bea8026c22b4009b07d70026c489c009b032501b54006e2366001b83e48006e113a001b857f8006e0fd2001b81508006e0faa001b832e8006e20fa001b82528006e0966001b83ed8006e0036004d824d80136030e004d835580136007e004d855980136009a01d389b58074e0fa601d386fc8074e250201d387878074e03a601d5843c80756096e01d5849e8075611fe01d5821d825aa009b06ab0026c061c009b049b0026c0a84009b07d50026c1974009b07c90026c2274009b0aff0026c2e54009b07db0026c1f64009b04a30026c06dc009b07d30026c37e4009b12810026c013403ab01d300eac272403ab024f00eac09c403ab08c100eac4be403ab0b8900eac12dc03ab07d100eac10ec127901d383e48074e113a01d3857f8074e0fb601d383888074e094201d380cf8074e033a01d383e88074e156201d3821d8074e035a133a8026c46cc009b07c90026c2274009b0aff0026c06dc009b07d30026c4a04009b0df90026c128c009b02a10026c1f54009b065d0026c1f6c009b07110026c1f5c009b01750026c087c009b021d0026c2ac4009b09b70026c4dd4009b07d10026c10ec009b01ad0026c24f4009b133b0026c10cc009b03e3077d400fe030e003f8150800fe20fa003f83ea800fe005a003f80b6800fe036a003f895b800fe26d607d2800dc1f240037089d000dc2bfc003707e9000dc0a84003700b9000dc41f4003707d9000dc00fc00370dfb000dc06bc0037001b0026c2acc009b002d0026c05b4009b0ae50026c058c009b01cf0026c057c009b067f05c64006e2366001b83e48006e113a001b857f8006e0036004d83e980136035e004d801f801360306004d824e801360542004d83ea801360cba004d83ed801360e22004d805c8013620fa004d8259801360926004d897480136115a004d83ec801360fae004d80268074e156201d380ba8074e22f601d380e78074e03aa01d381278074e04e201d385708074e15ca01d385b98074e08f601d380748074e01da01d3805a8074e0fa201d384fc8074e20f201d3821d8074e035a01d385d38074e095201d380ed8074e149201d389308074e1bce01d3824b8074e127201d3805b8074e0e5a01d381f98074e1a321276805bc46cc016f0a9b005bc3c3c016f043304b940136113a004d857f801360036004d83e9801362502004d80c1801360542004d83ea801360cba004d85ca8013620fa004d83ec801360fae004d8026802de01da00b78059802de0fa200b78353802de1d3a00b7863a802de15ca00b78135802de016a132c8059c46cc01670df90059c1f6c016707110059c1f5c0167043b0059c06b40167133b0059c0fc401670a9b0059c3c3c01670433049e40136113a004d857f801360036004d83e9801360542004d83ea801360cba004d883e801360fb2004d83268013625d2004d8570801360182004d807c80136021e004d81218013604c6004d8026802ce016e00b384fc802ce01ea00b380598074e011a01d3883c82e9a016f02a1005bc1f6c016f0711005bc41f4016f04b3005bc124c016f07d9005bc1f5c016f07d5005bc03ac016f023d005bc3a8c016f0c75005bc1234016f07d1005bc41d4016f041f005bc4324016f02d108e2401362366004d8940801361bf2004d83ec80136009a00b783ed802de0e2200b7883e802de0faa00b78326802de25d200b7805a802de016e01d389968074e0f3601d3807a8074e0fa201d3825d8074e096e01d380d68074e127a01d3899d8074e07e20f0e801fc0a84007f07d5001fc1974007f07c9001fc2274007f07d9001fc068c007f0141001fc05d4007f016d001fc087c007f0ab1001fc2acc007f01d3001fc2bd4007f0237001fc00fc040f01b10103c24bc040f02430103c0924040f0be70103c02dc221501d381508074e15fe01d383ed8074e0e2201d380d78074e003601d384e58074e0fa601d382508074e032a01d383e88074e083e01d38945806b60ed212bc80d1c0a84034707d500d1c19740347107d00d1c4ba4034707d900d1c1f5c034701cf00d1c07540347024f00d1c23040347018f00d1c2bd403470ae100d1c2b94034700ed00d1c02d4034709f900d1c41e4174d018f80e98063e039e018f83ea8063e0cba018f83ec8063e007e018f80d88063e2216018f805b82f9a010700050041c0034010713770041c4e04010707c50041c1f240107089d0041c2bfc010707e90041c0a84010700470041c032c0107005d0041c1f540107018d0041c020c031f007500c7c00d4031f010b00c7c00a4031f01cf00c7c1e3c031f0eb300c7c08dc15e9) (ReplayFast.packedGroup 3 0x8384448033a007f11b3001fc0014007f006f001fc4ddc007f0fef001fc1204007f0aad001fc1eec007f080f001fc1f14007f07c9001fc2274007f0aff001fc1774007f02a1001fc1294007f0493001fc22b4007f07db001fc1f64007f0e09001fc0ce4007f0383001fc1b44007f0309001fc20fc007f1293001fc1264007f03bd001fc0f0c007f0919001fc175c007f0ab1001fc11e4007f01b5001fc00fc01070ebb09314006e008e001b80658006e00ba001b80068006e000a001b82598006e26ee001b82498006e0fae001b89c08006e0f8a001b83e48006e1726001b80418006e0eee001b800d8074e03aa01d3895f8074e0dca01d382688074e03a602078103808f6043a023d826d808f600de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8515800fe144e003f83ed800fe0e2a003f83ec800fe008a003f89bb800fe155a003f83dd800fe101e003f83e2800fe0f92003f8002800fe0bba003f8150800fe0cba003f883e800fe0966003f8456800fe1b2a003f8476800fe087a003f801f8020e1df2008386378020e167a0083825a8020e093a008389498020e136e0083824f8020e0482) (ReplayFast.packedGroup 1 0x3f88d9800fe0faa003f83eb800fe0566003f8382800fe0926003f8478800fe06b6003f84ab800fe0956))))
def a9 : List (Nat × Nat) := [(13,0x71015c0ad03880c4058010), (31,0x1c407e83e01c80ac054829013209604881c408003101780b003e01d), (38,0xe2039c17c0b805802a4148096), (89,0xd621c407f83f41dc0cf06682b40ac054), (91,0xd620ff06c035019e0c605b82580ac054), (199,0x1c40b081e40c205701880bc04001f), (209,0x35887102c207903881840b005401880bc04001f), (214,0x3880ff07e83d419e0ad), (270,0x3880fd078030015c0ad0548274132031)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43b0041c1e3c0107023f0041c48141391005d88d98017601a2005d807080176007e005d82bb8017600fe005d83e2801760f92005d844e8017615fe005d82f8801760542005d82598017608ee005d8864801760dca005d83eb801760e0a005d83ed801760e22005d855b801761032005d87b6801760062005d806f801760926005d845680176144e005d8023801761df2005d819880176217a005d84718017619fe005d855880176095e005d8367801760da2005d80d28017600ba008384378020e1bce008385608020e081a0083855a8020e0316008389348020e26d2008382cb8020e0fa60083878682ce200bb07db002ec1c4400bb0493002ec12cc00bb0477002ec432400bb06e5002ec1f5c00bb0a27002ec011c00bb0ef9002ec0cc400bb08e3002ec12bc00bb007f002ec038400bb0ab7002ec034400bb0819002ec1edc00bb05f1002ec0a8400bb07d5002ec197400bb0705002ec00c400bb12e9002ec4a6c00bb05f3002ec37e400bb06a7002ec4dbc00bb1367002ec05cc00bb1005002ec127400bb0597002ec11e400bb02ed048c4011e0dca004783eb8011e0e0a004783ed8011e0e22004784568011e0faa004786378011e0562004786928011e1456004784788011e0e82004781b08011e271a004786c58011e167a004781eb8281a007f11b3001fc1f14007f04b3001fc11dc007f10c9001fc1b94007f07d7001fc1c14007f07db001fc1c44007f00e1001fc0344007f05f1001fc00c4007f0493001fc319c007f12db001fc00fc008f05530023c289c008f125f0023c0874008f0ef90023c163c008f02d30023c3654008f0333043d400fe0fb6003f8372800fe18ce003f83e4800fe0be2003f8150800fe0e22003f83ec800fe0102003f80c6800fe0052003f88a3800fe1c8a003f84e4800fe0942003f801f8011e165e0047859b8011e0be6004785588011e20ea0047820f8011e05ae004781bc83baa007f02a1001fc2724007f04a1001fc128c007f07c9001fc1f6c007f0711001fc1f5c007f0141001fc165c007f0bcb001fc37f4007f0301001fc2acc007f1271001fc0b4c007f06e104bb400a603960029812784192003711b3000dc003400370005000dc12cc00371377000dc017400370ab7000dc1ef400370047000dc032c0037001b0014c2ab4005311c10014c205c005305dd0014c13ec005307bb0014c203c005307c50014c1f240053003f0014c15bc00530f970014c4a54005305510014c0634005312890014c042c005301a30014400fe26ee003f8556800fe0f76003f8407800fe0f8a003f83e4800fe000a003f82ee800fe0542003f83ea800fe0cba003f829e800fe09f6003f855b800fe0f7a003f840b800fe0196003f883e800fe0926003f83ec800fe0c9a003f8974800fe007e008380c68020e2512008383198020e00aa00838041802d615ea00b58355802d6037200b580d0802d6190e00b5810f802d6136e00b58120802d6047e00b58529802d6105600b584c4802d613da00b5868e802d60c4600b583498327a0107018d0041c0a84010707d50041c1974010707d70041c1c14010707d90041c1934010702370041c00ec010709f50041c03dc0107023f0041c03d40107092f0041c1224010704ab0041c079c010709590041c0adc15690055831980156031a00558150801560fb20055885b8015624760055802d8015604820055810f84192007f1377001fc2ab4007f07bb001fc203c007f07c5001fc1f24007f0005001fc1774007f02a1001fc1f54007f065d001fc13ec007f107d001fc4ba4007f07d9001fc1544007f02df001fc01bc007f003f002ac177c00ab06a7002ac4dbc00ab01f3002ac37ec00ab0bfb002ac320400ab00b50572400fe2366003f83ec800fe008a003f8002800fe00de003f8159800fe26ee003f87f7800fe155a003f83dd800fe101e003f83e2800fe0f92003f829e800fe0b4e003f855b800fe0f7a003f840b800fe1b52003f83da800fe1e22003f82ee800fe0542003f83eb800fe0e0a003f8249800fe0faa003f801f8015608f6005581ae8015606c2005581778015605e6005588e48015611e200558255801560e8a0055837d801560dfa00558373801561df20055802a8020e010600b980c3802e6031600b980c1802e6170e00b986fd802e6156a00b9854d802e6039e00b980d7802e61c8e00b984fe82ac2010711b30041c12ac010707db0041c1c54010707d90041c01140107006f0041c1204010707c50041c1f240107089d0041c2bfc010702a10041c41f4010704a50041c124c010708ad0041c1f5401070083005cc074c01730ab5005cc1f4c0173040d005cc10ec01730d95005cc382401730339005cc395c01730383005cc3bec017306d1005cc126c0173083f005cc033c017301a3005cc1264228d005583ec80156008a00558037801560f8a005583e48015605420055883e801560faa0055824e8015605fa005580418015600aa00b9855a802e60d5600b98949802e6093e00ce801fc1f6c007f0715001fc1f64007f0045001fc0014007f006f001fc0acc007f1377001fc2ab4007f07bb001fc203c007f07c5001fc1f24007f089d001fc2bfc007f05dd001fc0a84007f07d7001fc1c14007f107d001fc124c007f07d5001fc00fc017306fb005cc1ba4017306e7005cc24640173049d005cc020c01730ab5005cc4a4c0173049f005cc074c017307d3005cc37e4017300b900eac3be403ab032300eac013c03ab11c900eac12dc03ab04ab00eac24bc03ab00cf00eac0904111101d381508074e036e136a805cc46cc017308ad005cc1f5c01730df9005cc395c0173087106cb4020e00de008381508020e02f6008389208020e0282008380d082722007f07db001fc1c54007f0005001fc01bc007f0481001fc4ddc007f0aad001fc1eec007f080f001fc1f14007f07c9001fc1774007f02a1001fc1f5c007f0705001fc02e4007f00cb001fc124c007f0a27001fc00fc01070d430041c17540107017b0041c062c0107123f0041c4da40bc1) (ReplayFast.packedGroup 3 0x3f808a800fe0366136a801dc1f6c007707d9001dc107c007702d7001dc0fd41935001b83e48006e113a001b857f8006e031a001b81508006e0102001b89748006e0c66001b89b48006e17da001b83e98006e028e0ab08006c0014001b13770006c4ba4001b07db0006c1f54001b000d000dc006c007700e1001dc00c4007700d1001dc4d3400770073001dc3db4007705f1001dc203c00770711001dc1974007702a1001dc1f14007707c9001dc227400770aff001dc00fc00770577001dc01fc0077005d001dc154c007711cf001dc0634007711dd001dc015400770bed001dc4dbc00771369001dc2bd400770ab1001dc17cc007707d3001dc08dc0077003b0041c2dfc010709f50041c107c0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b81508006e031a001b83e28006e0f92001b844e8006e15fe001b800d800be0ad6002f80a8800be04d2002f8559800be007e002f83e9800be028e002f8558800be00aa002f85e5800be0ee6002f80e5800be03b2002f8127800be0052002f8669800be03c2002f810b800be005e0e40802ac063400ab01b9059b400fe0542003f83ec800fe0faa) (ReplayFast.packedGroup 1 0x1b82498006e001a001b89568006e000a001b82598006e26ee001b83ed8006e0fae001b83ea8006e01be001b80188006e269a001b80398006e0102001b82df8006e101e))))
def a10 : List (Nat × Nat) := [(6,0x1c405701c406202c), (13,0xe203e00e204001880b0032011), (20,0xe205841000790340184040019), (29,0x3880fd06682c015a09d), (35,0xe203e01e00b005682a4132085), (233,0xfe07903881840b003e01b80c404001f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a5000dc4ba4003707db000dc1f5c003707d5000dc11f40037065b000dc006c007f0bbd001fc1c24007f003f002ac037c00ab0031002ac4d3400ab0073002ac020400ab0815002ac374400ab080f002ac1c4400ab032f002ac1f1400ab07c9002ac227400ab0aff002ac015400eb1067003ac1bec00eb06ed003ac1bac00eb11d7003ac017400eb0ab3003ac164400eb121f003ac258400eb0e27003ac06d400eb0c79003ac019400eb01cf003ac2efc00eb007d003ac41840ad500558259801560fae005583848015601020055802a801d60f920075844e801d615fe00758956801d6156e007583de801d6102a0075823e801d60fb2007583ea801d608e60075803a802461562009180a3802461e2a0091816b802460fa6009181738024605ca009182b580246022a00918743802460b220091890f802460c660782803ac12cc00eb07d7003ac1c2400eb0081003ac015400eb06cf003ac1f2400eb089d003ac2bfc00eb07db003ac1c4400eb0bbd003ac2adc00eb07bd003ac4ab400eb0e17003ac22b400eb00750048c4d54012303270048c3be401230d110048c0544012306b90048c433c0123056b0048c3a0c012307010048c12bc012306330048c3714012307d10048c12d4012312b50802401d60d9e007583e4801d60fb600758388801d6156e007583de801d6255a00758456801d60962007588fa801d605d600758559801d600ea009187ae802461a220091835c81c0200eb0dd1003ac2adc00eb07bd003ac205400eb0081003ac1f5400eb065b003ac11f400eb0591003ac487c00eb0793003ac389c00eb06af003ac31e400eb0065003ac058c00eb0c5f003ac2efc234d005583ed80156065e0055838880156255a0055855b801560f7a0055840a801560faa0055832d8015608fa0055870b80156115a005583ec801560fae0055849280156112600558017801560652005581938015623ea005582c880156243e00558041801561e2a005585588015600aa0075877c801d61a220075835c81c0200ab0dd1002ac2adc00ab07bd002ac205400ab047d002ac11c400ab02c5002ac2d0c00ab056b002ac46f400ab0045002ac016c1ca1003f83eb800fe0036003f8384800fe177a003f823e800fe26ee003f855b800fe0f7a003f83dc800fe001a003f870b800fe000a003f8259800fe0926003f83ed800fe0fb2003f83ea800fe2576003f801f8015600920055827d801560f8a00558197801560f920055802a801d600ba0075861d801d6006a0075803a80246124a0091844980246065200918193802461df200918041802461e2a009181628024615620091826d80246008a00918465802461ca20091803382e1a010711b30041c1f6c0107032f0041c419c010711c50041c2f24010706ed0041c1d6401070dad0473401d60faa0075855b801d60f7a007583dc801d618760075801a801d61c4e0075823e801d6094a007584b0801d60f920075844e801d615fe007583ed801d6065e00758388801d60fb20075823a801d61e0600758559801d602da007580da801d617ce00758033801d600ca007580b1801d6039e0075862f801d622060075803a8020e20ce0083837d8020e0dda0083803e8020e09b6008388e68020e008a0083885b8020e19620af4803ec25a400fb12f3003ec128400fb07d3003ec0a541aa500758781801d615660075823a801d60f9200758263801d624160075870b801d60fb6007583ec801d60fae007583ea801d608e600758367801d610fa0075877c801d609b600758193801d605ae007589aa801d6156200758258834b200bb0f5d0017401560f920055844e8015615fe005583ed80156065e00558388801560fae0055838480156177a0055855b801560f7a005583dc8015625d200558456801560dd6005580a880156219e0055883380156169e0055826d80156239a005582578015608e60055835c80156156200558741801560e020055858c801560fa20055825a8015604c20055814d83552005f07db0017c0cbc005f07110017c385c005f08ad0017c1f5c005f09250017c224c005f03270017c47d4005f002f002ac366400ab06eb002ac419c00ab06b90380400be0faa002f83eb800be0fb6002f8197800be1c2e002f8492800be06c2002f8194800be1126002f8388800be1d0a002f8494800be0ebe002f896f820ca0037000d000dc001400371377000dc124c0037001b0017c00fc005f00490017c1f14005f07c90017c00bc00ab089d002ac1fa415fd004989bb80126101e004989c0801260f760aac801fc46cc007f0ab7001fc1ef4007f0e17001fc1f6c007f07d7001fc1f54007f0485001fc4a24007f007d001fc01d4007f0817001fc3df4007f04ef001fc136c007f0c6b001fc0c04007f0151001fc3d74007f0f51001fc0d8411f1002f83e4800be113a002f857f800be000a002f80c6800be0542002f8006800be0926002f89bb800be2576002f804a800be0faa002f832d800be0fb2002f8326800be25d2002f8014800be005e003f8251800fe007e004983e9801260092005585598015617960055831b801560d560055875780156136e00558048820aa00930b930024c2e44009300050024c0a840093000d0024c124c009313770024c4aec009300950024c2adc009307bd0024c1ee4009307db0024c4a04009300550024c2d84009304fb0024c482c009307b50024c0cbc00930049002ec2c4c1b490055870b801560fb6005583ec801560fae005583ea801561d42005581718015606f2005583d28015606c6093c801fc0634007f07d5001fc196c007f07d9001fc1934007f12e9001fc2bcc007f10eb001fc18dc007f06ab001fc08fc007f0c7b0415400be0f92002f844e800be15fe002f8002800be0542002f8006800be0fb2002f83ea800be0ee6002f824c800be02f6002f80ba800be02da002f8558800be1566002f8017800fe0fa6003f808a84daa005f13770017c124c005f01470017c4a04005f04fb0017c1754005f131b0017c0b8c005f02af0017c0b34124d) (ReplayFast.packedGroup 3 0x7bd002ac205400ab0477002ac385c00ab04b3002ac1f6400ab07d7002ac419c00ab11c5002ac1bb400ab06eb002ac475c00ab005d002ac2acc00ab1059002ac164400ab0e27002ac06d400ab0055003ec16fc00fb02a1003ec01d400fb056b003ec4b0400fb12f3094d401d622a21018802ac385c00ab07d7002ac475c00ab0ab3002ac4ab400ab0591002ac06d400ab0e27002ac009400ab07c9002ac227400ab0aff002ac1f6400ab003f002ac15ac00ab116f002ac2ac400ab0147002ac107c1b89003f870b800fe0fae003f88eb800fe0fb6003f8197800fe0e22003f823b800fe2582003f89798371200371377000dc2adc003707bd000dc124c0037000d000dc4ab400370e17000dc00140037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d8956801f60b7e007d83e4801f6113a007d857f801f60fb6007d8388801f60966007d8974801f602a2007d88f2801f62582007d816b801f61f96007d8134801f6090a007d83e8801f61562007d82c8801f61566007d8353801f6036a0bea802ac1f2400ab089d002ac2bfc00ab07db002ac0cbc00ab0711002ac4ab400ab0dd1002ac2adc00ab) (ReplayFast.packedGroup 0 0x7d88d9801f60926))))
def a11 : List (Nat × Nat) := [(13,0x38807102000c4058019), (23,0x7101700b005782b413e08e), (31,0x76b0e203e41c80c005802bc15a09e04e8264108011), (36,0x197838807102000c4058010), (42,0x1a243880c005c02c015e0ad04c82300e20610280100050011), (46,0x7101700b005782b413e084), (58,0x6b12aa03e010006102f014007c03b010007c03a011), (62,0xd121c407c030015e0ad04e826411a0710308100062028), (65,0xe203c01de0e605802bc15a08c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31844b800c6031a003188c9800c620ca003188b9800c6043e0031863f800c6228e0af4800dc46cc0037000d000dc385c00370005000dc4ddc00370493000dc1f5c003707d5000dc2adc003707bd000dc006c00630031001fc4aec007f0049001fc1964007f0095001fc1f14007f07c9001fc2274007f0b91001fc2e4c007f0aff001fc00fc00ab0817002ac13ec00ab0551002ac0b7c00ab0da9002ac2ef400ab1295002ac1ed400ab07e9002ac017c00ab0f11002ac0a8400ab1239002ac01f400ab00550041c3c0401070f930041c12c4010700830048c475c01230db90048c2acc012307d30048c05b4012301b50048c455401230287080c4020e0926008380028020e001a008383ea8020e26ee008380188020e25760083832c8020e012a008380248020e0f8a0083800d8020e007e0083827d8020e0aa20083816f8020e252a0083802f8020e0f92008385c88020e17260083855b8020e0f7a0083840b8020e1b52008383da8020e1e22008383eb8020e1c2e0083891c8020e00fa0083802a8020e1e02008387c98020e113a0083857f8020e177a008383f48020e0542008385ca8020e094e0083804180246156600918940802460fa60091866d846520107073b0041c1ce4010707d90041c01140107089d0041c2bfc010707e90041c0a8401070b910041c2e4c01070ab70041c1ef4010708170041c36a4010707b50041c3c4401070e270041c12cc010712e90041c1f6c010707d50041c28140107016d0041c06d40107135f0041c1e54010710190041c1f440107043b0041c0734010701cf0041c48f4010708890041c468c0107063906b3401560fb200558022801560f920055844e8015615fe005585de801560fd200558150801561c4e005583eb801560e0e00558456801560faa00558357801560d620055836e8015605560055802a8020e0e02008383778020e0102008385598020e02da008380da8020e2032008380e78020e0f02008386ad8020e007a0083801381fba010311b30040c385c010307db0040c1f5c010302e30040c366c010308930040c1e94010303370040c0ca41b29007d83e4801f6113a007d857f801f6177a007d83f4801f60542007d870b801f60fb6007d83ec801f606da007d838a801f60bbe007d883f801f626be007d875082aca00ab07d9002ac011400ab089d002ac2bfc00ab07e9002ac389c00ab07d7002ac1c1c00ab07d5002ac12d400ab0055003ec033c00fb066b003ec06bc00fb0197003ec04ec00fb049d003ec246400fb047b003ec0bcc00fb0e9f003ec2a6c00fb076903e8401ce059a0852802ac061c00ab0889002ac0904136d003f88d9800fe1c2e003f8248800fe0966003f8456800fe0fb6003f83eb800fe0e22003f8197800fe0776003f8383800fe007e0055887280156005e005587ae80156061e005585e2801560dd60055874280156219e005583ad80156088a005583a382a0a007f11b3001fc1f5c007f0707001fc3df4007f07db001fc1c44007f0e17001fc22b4007f07d5001fc00fc00ab0bc5002ac1b7400ab06eb002ac054400ab11f5002ac419c00ab1355002ac1ad400ab03610843400fe2366003f87be800fe156e003f83de800fe0f72003f861d800fe1c4e003f83e4800fe113a003f857f800fe1c2e003f8259800fe0fb6003f83eb800fe007e00558833801560dda005588eb801561566005580da8015600e6005580b68015600aa0ef88039c1f5c00e707070039c385c00e708ad0039c1f6c00e702ef0039c0c9c00e7036b0039c4d5400e707530041401562366005583ed80156065e005588e280156095e00558833801560dda00558388801561c2e005582598015600aa00738041801ce1b2a00738449801ce0eb60e08802ac1f6c00ab032f002ac1c4400ab0e17002ac1f5c00ab0329002ac4d5c00ab1355002ac249400ab07d3002ac12c400ab0e09002ac0a5400ab04bb0457400fe2366003f87be800fe156e003f83de800fe0f72003f861d800fe0fb6003f8197800fe0e22003f83e4800fe113a003f857f800fe1c2e003f8248800fe0fb2003f83eb800fe08e6003f805a800fe007e0055878a801561df200558558801560da200558162801561d0a0055826d801560bd60055825d801560ebe0055803780156034a0055896f80156190a005583e88015604c20c70801fc46cc007f0f7d001fc02d4007f04b1001fc1f6c007f032f001fc1c44007f07c9001fc2274007f0aff001fc385c007f07d7001fc1acc007f02ef001fc0c9c007f0925001fc220c007f06c1001fc2acc007f00cb001fc06d4007f11e5001fc4b04007f02d7001fc1214007f07d1001fc327415610031800d800c626ee0031855b800c60f7a00318249800c6001a00318956800c61c2e00318002800c6096600318456800c60fb6003183eb800c608ee0031806f800c60062003f89a6800fe00e6003f840a800fe0eee003f82a6800fe101e003f8388800fe065e003f83e2800fe0f92003f844e800fe15fe003f802a800fe0102003f882c800fe0b22003f8048800fe016a003f805c800fe124a003f8441800fe0d9e003f83c9800fe05de003f8360800fe0196003f836d800fe00fa003f8962800fa0197088f0065c421c019706fb05a7402e60f9200b9844e802e615fe00b983ed802e6065e00b98388802e6255a00b983ec802e60fae00b98194802e6064e00b9878a802e61df200b98558802e60da200b98162802e61d0a00b982b5802e6097600b983af802e6034a00b9896f802e623a600b983e8802e604c20c70805ac1f6c016b032f005ac385c016b07d7005ac4d54016b0893005ac4c6c016b0327005ac1b3c0f25009183ed802460e220091870b80246115a009183eb802460faa0091859d802460dba009180a8802460d6a009188fa80246210e009181b084d52010311b30040c1f6c0103032f0040c1c4401030e170040c22b4010307d70040c43940103002f0040c3d740103030f0040c344401030b3b0040c3a14010310cf0040c1d6c010304450040c1d1c1505) (ReplayFast.packedGroup 3 0x49002ac2f2c00ab01b3002ac29b400ab07d3002ac42ac0fa10049870084082007f07c9001fc2274007f0aff001fc0a14007f07db001fc0cbc007f0711001fc385c007f07d7001fc1f54007f01e1001fc076c007f11ed001fc2e9c007f07d1001fc12b4007f12df001fc1ce4007f08d5001fc4d5c007f0ab3001fc1f4c007f01b3080b400c6092600318006800c6255a0031800d800c6214a00318071800c601ba00318070800c61142003183ea800c60cae00318002800c626ee003183ec800c60c9a00318974800c60fae0031827a800c6152e003182d0800c60a6e003189ca800c6177a003186d4800c62632003183e2800c60b6a00318093800c60f9200318097800c603ae00318125800c6252e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d5001fc12ac007f021f001fc086c007f003f003ec1fa400fb0709003ec015400fb0ab3003ec220c00fb08d5003ec0d8c00fb005f003ec41fc00fb0de7003ec4b7c00fb043d06ff4017e2366005f83e48017e113a005f857f8017e2156005f80a38017e0fa2005f897b82ac200ab11b3002ac1f1400ab07c9002ac227400ab0aff002ac4ba400ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d7001fc124c007f00e1001fc1244007f00dd001fc4ab4007f0abb001fc3df4007f0199001fc1f6c007f032f001fc1c44007f00e3001fc2284007f0e17001fc1f5c007f) (ReplayFast.packedGroup 0 0x7f11b3001fc1f14007f07c9001fc2274007f0aff001fc09b4007f))))))
def a12 : List (Nat × Nat) := [(13,0x1c4038810006202c), (24,0x1c405601c406202c), (31,0xcbe1c40a082bc15a0710348184082031), (36,0x65f0b002000c205e028013c082020), (42,0x32f87102f816007c82000d8061028013c082020), (47,0x1a2438814107f83e41600af05681c4082020), (57,0x19a0c90520264122085), (64,0x3880e406782c015e091), (90,0x1c407702c015e0ad04f024011a084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd824d8037607e200dd8393803760e5600dd82ff8037601b600dd82cf80376199600dd806e8037e100a00df841d8037e20e200df8258824f201bb07c3006ec1f1c01bb07d7006ec10c401bb0df9006ec4ba401bb127d006ec24dc01bb04c1006ec499401bb0499006ec05c401bb07ed006ec3efc01bb039d04a54036e236600db89bb8036e154200db83e18036e0f8e00db80068036e213200db87268036e1bf200db87f78036e0abe00db80c68036e26c600db80688036e0c0200db893e8036e0802093c8068c2bb401a3016503ba402e6236600b98250802e6097e00b9825e802e623a200b983e4802e60f8a00b98407802e60f7600b983db802e6154200b983e1802e60f8e00b98811802e6012a00b982f7802e6213200b983eb802e6086200b9839c802e61c9a00b983ed802e6087600b986fc802e61faa00b98402802e6017200d186e5803461f8a00d187f78034611fa00d182af80346098200d180c68034626c60d5e805cc46cc017304a1005cc41f4017307d7005cc10c4017307db005cc10ec01730df9005cc4ba4017308ad005cc1f6401730ccb005cc01140173002d005cc06d401731071005cc44dc01730cd5005cc12c401730dcf005cc11cc01730937005cc24f401730707005cc113401730a1b005cc3cd40173032b01b54024e2366009382508024e097e0093825e8024e23a2009383e48024e0f8a009384078024e0f76009383db8024e1542009383e18024e20460093804a8024e0bde009383ed8024e0876009386fc8024e0fb2009383ea8024e187e0093894a8024e18da0093801d8024e07e60093890f8024e0abe009382ff8024e1faa009380c68024e100a009380168024e02ca009380da8024e17ce009380e781dd200bf11b3002fc124c00bf0095002fc408c00bf1377002fc432400bf07d7002fc10c400bf0df9002fc1f6c00bf0711002fc1f6400bf0377002fc1ccc00bf005f0049c0b3c012703030049c0fcc0127030b0049c21ec01270061077d4017e2366005f83998017e08fe005f82508017e0926005f804a8017e2046005f89bb8017e2192005f80068017e0afa005f80498017e08e6005f802f802e600b60d228049c1ccc012707d90049c1f6c012703770049c1f5c012704310049c10ec01270df90049c1c44012704930049c22b40127087b0049c4714012706f30049c1bac0127041f0049c11340127092d0049c23f4012709370049c1c84012712810049c1d5c0127083b0049c0dac012702f506cc4017e2366005f82be8017e0fae005f81658017e1e72005f81618017e0656005f85078017e1fde005f879b8017e05ea005f82af8017e24ea005f87df8017e074608f28014c46cc005304930014c0254005304bf0014c0034005304bd0014c4744005307c90014c1f14005307c10014c1f540053065d0014c408c005307db0014c10ec00530df90014c1c44005313770014c22b4005307d70014c2f2400530de70014c11cc005300b90014c4324005302cf0014c0b0c00530029002fc0e0c00bf08e3002fc11fc00bf06fd002fc38f400bf128b002fc0fdc00bf04c1002fc128400bf0733002fc031c00bf0a0f002fc3fbc00bf005f0049c16f40127057d0049c157c01270d230049c0634012706330049c016c012702410049c264c0127009306664017e25d2005f84508017e1ac6005f87498017e0262005f869183722005311b30014c124c00530bc90014c0254005310230014c4ddc005300b90014c4324005302c30014c3ce4005302cf0014c0b2c005302d10014c11cc00530de70014c12fc0053000d0014c12f4005311d10014c1f2400530e4d0014c1f6c0053043b0014c37e4005307110014c1f64005307d70014c0ccc005303770014c0cec00530d950014c1d9c0053128b0014c24d4005303f70014c1284005304c10014c031c005300d10014c3fbc00530f370014c0bd40053088d0014c279c00530f0d0014c1cac005309530014c12ac00530029002fc429400bf005f006dc1efc01b7080503e1400a60abe00298300800a6005200db80c68357a01a313770068c432401a307c50068c1f0401a3000d0068c393401a312e90068c1f6401a300cb0068c2a8401a305ff0068c426401a305ef0068c15f401a3059f0068c1f0c01a30c850068c1f1c01a301cd0068c499401a3078b0068c126401a301710068c180401a307ed0068c49f401a30f130068c0e7c01a303b70068c0ecc01a30735041c4032e25d200cb83ec8032e114200cb86b18032e1d2600cb80988032e1b9200cb86e58032e008a0d228063c17d4018f06030063c031c0b8500b988d9802e61bce00b985e4802e60fb600b98388802e6115a00b983eb802e60e0a00b98372802e61fc600b98593802e624e600b98936802e6066200b9877c802e6144e1278804ac46cc012b07db004ac1c44012b0f7d004ac0cbc012b0091004ac2f24012b0de7004ac4b7c012b10cf004ac1084012b06f3004ac1bac012b005d005a402461bf20091839c84d5a00bf12e9002fc228400bf10a5002fc1efc00bf07c3002fc1f1c00bf003103fc400fe0c06003f82e1800fe01b6052c8018c358c006302a50018c0594006301d70018c006c00630aed0018c27340063077f0018c064c15d1001b80c38006e033a09c88006c46cc001b13770006c124c001b12e90006c1f54001b00050006c003400370491000dc4ab40037001b0018c195c006308a10018c0384006300dd0018c038c00630abb0018c00c4007f0f7d001fc4e04007f0199001fc1f14007f0127001fc1f24007f01d7001fc092c007f089d001fc2bfc007f003f002fc020c00bf0147002fc017c01230ab10048c13dc012301750048c01040123117b0048c1f440123007d0048c2acc01230bcb0048c061c012306ab04db4020e0f8a008383e48020e113a0083857f8020e20fe008383e98020e00fa008385598020e02da008380d98012200fb11b3003ec1f6c00fb032f003ec1c4400fb0e17003ec1f5c00fb08d5003ec379c00fb12df003ec433c00fb073b003ec1bac23ad) (ReplayFast.packedGroup 4 0x493005cc025401731077005cc16f4017310c9005cc1eec017307b7005cc2a84017307c3005cc1f1c017305ef005cc41f401731099005cc1294017307d7005cc00a401730431005cc393401730df9005cc4ba4017308ad005cc024c01730601005cc49f40173093d005cc128c01730401005cc167c017300b9006dc15f401b71265006dc126401b700db006ec272c01bb018d006ec373c01bb0707006ec21bc01bb0bc5006ec0cf401bb0f13041f4036e0fb200db83ea8036e039a00db80e78036e1d3600db831c8466a017307d5005cc4a5401730c25005cc157c0173047f005cc063401730a01005cc073c1395009388d98024e26ee009385508024e0f86009383e38024e20fa009380068024e1c9a009383ec8024e15da009380b28024e0efe009380e78024e012600b987cb802e6005a00b9857783362012713770049c2a84012707c30049c1f1c0127000d0049c426401270e4d0049c4ba4012712650049c036c1b95005f88d98017e0faa005f89bb8017e097e005f80068017e097a005f88e88017e0f92005f83e28017e101e005f82498017e012a005f85b58017e20ee005f88118017e0b7a005f88648017e1542005f83e18017e0f8e005f82f78017e20fa005f884c8017e094a005f83eb8017e0052005f82188017e0e72005f87268017e0fb6005f821d8017e1bf2005f83888017e115a005f82508017e00be009381c18024e091a009381988024e012600b982be802e6017200dd8390803760e46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x711005cc10ec0173005f005cc1da40173133b005cc17fc01730a03005cc13040173128b005cc126c017304bf005cc12f4017311d1005cc1f24017307c5005cc203c0173) (ReplayFast.packedGroup 0 0x5cc46cc0173000d005cc4ddc01731023005cc1f6c0173))))
def a13 : List (Nat × Nat) := [(6,0xe201c406202c), (13,0xb002000f206102a814009a020), (20,0x1c407f83f41cc0ad03c80c4058020), (24,0x1c08d5e0c003c818409e04d02080f8078020), (31,0x7803801800a804801c00c0031), (47,0xe203fc1fa0dd05682a00f206102000c4058020), (62,0x3880fd06782c015e0ad), (65,0x32f87102c00fe05802bc15a0800388184082020), (72,0x3880ff07382c015e0ad), (73,0x5d00e203fc1f40f6078024410007903081700a804f026810006202f01600a4040010), (74,0x3880ff07e82c015e0ad), (92,0x1c407f83f41aa0ad05401e40c205c02000c4058020), (99,0x7803801800ae05401c00c0031), (101,0xc6c1c406002b815009e04e01e40c205c02080c404000c), (104,0xe046af0b001840b805802a013c09a020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d70097c3be4025f06e30097c3c34025f0efb0097c24f4025f03070097c0cfc0705012783eb8049e0856012783848049e115a012786fc8049e06d6012783ed8049e0fb2012781a18049e0682012785178049e06f609288085c42cc021711eb0085c2d5c021707c903e2403de026a00f78097803de0fae00f78384803de0faa00f78001803de151e00f78608803de093a00f782558250a01c707d70071c013c01c703230071c1b0c11e100e185b0803860f6a00e18273803861b4a00e18274803860f7200e1885a8038603ba00e183de80386174e00e183e0803860f9207c4806fc46cc01bf0df9006fc1f6c01bf0f9f097940376030200dd85fa80376130e00dd80008234a01b70633006dc1f5401b7065d006dc1f5c01b70705006dc02e401b712e9006dc016c01b70241006dc209401b70a7d006dc264c01b70487006dc03b401b7046f006dc255c01b704ab04dc4032e23de00cb88f88032e20de00cb83e38032e0f8607be805cc1f640173064d03ea4017e2366005f83e78017e0fca005f802f802e60d0e00b98345802e60d12089e802fc19b423e5002988d9800a6001a002989bb800a60926002983eb800a6215600298811800a60fd20029804a800a60052005f82188017e00be00b98032802e6018e00b982fa802e6257e00b98296802e6019a06028032c46cc00cb07db0032c10ec00cb0df90032c1f5c00cb04570032c4a1c00cb130d0032c3d1c00cb0f070032c1da41b25005f88d98017e0fae005f80148017e0862005f82498017e012a005f825f8017e001a005f825e8017e23a2005f83e48017e0f8a005f83e08017e0faa005f832e8017e2046005f87268017e0fb6005f821d8017e1bf2005f89bb8017e25d2005f802f801961142006586b180196054a006580eb8019600ca00b98864802e6214a00b98749802e608ee00b983df802e60f8600b983e3802e6017200cb82518032e127a00cb89408032e100a00cb85768032e036a00cb870383e5a017310a5005cc1efc017307c3005cc1f1c017307c9005cc1f14017307c1005cc3a4c017312e9005cc228401730d63005cc075c017302a5005cc124c01730093005cc02e4019709cb0065c1284019701570065c1fe40197041f0065c0b441dd500b988d9802e6093200b98852802e60f7e00b983e1802e60f8e00b98749802e625d200b98450802e61ac600b98099802e6094a00b98249802e60fb200b980c6802e615d200b980e1802e61b9e00b987f7802e6252a00b986e5802e6019600b98572802e608e600b9823a820fa012709cd0049c1dfc0127018d0049c2ba401270dcf0049c065c0127129506e440196236600658152801960fae00658218801960e720065824980196012a006583e4801960fb60065821d801961bf20065838280196257e00658372801961fc6006581928019620de0065820f8019611de006583df80196081a006583a6801960f86006583f680196127a006583fc801960316006580b880196094609cc802fc46cc00bf07d7002fc00a400bf0431002fc1ce400bf04bf002fc003400bf04bd002fc474400bf07c9002fc1f1400bf1023002fc1f6c00bf043b002fc37e400bf0711002fc4ddc00bf0493002fc22b400bf080f002fc1eec00bf07b7002fc017c00cb048b0032c1c1400cb12bf0032c1b9400cb0fe30032c0c9400cb0a2b0032c2b0400cb036b0032c30f400cb041f0032c12ac00cb040d0032c1d3400cb047b0032c234400cb09370032c24f400cb04c10032c112400cb04a30032c417400cb0d190032c0bec1b9d005f88d98017e26ee005f825f8017e001a005f825e8017e23a2005f83e48017e0f8a005f84078017e0f76005f83db8017e1542005f83e18017e0f8e005f88118017e0926005f804a8017e0bde005f883e8017e2132005f82528017e0fae005f80148017e0862005f839c8017e1c9a005f83ed8017e0876005f88558017e1bf2005f83ea8017e0fb2005f83268017e2192005f82de8017e20ee005f85b58017e0172005f87ea8017e100a005f806d8017e00be006586e5801961f8a006587f78019611fa0065849e801960abe00658260801960eaa006583a680196031a006583198019626c6006586af801960342006580cb8019615da0065854280196150e006584e68019613f6006584998019624a60065824c801960fda006582378246a00bf11b3002fc408c00bf0493002fc025400bf1377002fc12fc00bf000d002fc12f400bf11d1002fc1f2400bf07c5002fc203c00bf07bb002fc1edc00bf1077002fc1f5400bf0b6b002fc2a8400bf07c3002fc00a400bf0739002fc1f5c00bf0431002fc1f6c00bf043b002fc37e400bf00b9002fc3f5400bf0805002fc036c00bf005f0032c16f400cb10c90032c1f1c00cb05ef0032c41f400cb10990032c393400cb07cb0032c197400cb12e90032c22b400cb07d90032c06d400cb002d0032c2fcc00cb00670032c0194012700f90049c394c012708890049c465c0127110b0049c065c01270e610049c373c012708070049c11cc012707070049c0bcc01270eeb0049c0dac0127041f0049c1d5c012705ff0049c24dc012704c100494036e236600db80068036e26ee00db82de8036e219200db85508036e0f8600db83e38036e0bde00db884c8036e0faa00db832e8036e1c9a00db82498036e0fb200db87cb8036e24ee00db82418036e036a00db80168036e252a00db801d8036e243e00db82af8036e0bfe00db85f38036e031a00db85dd8036e02ca00db807c8036e039e00db899a8036e221600db83ba8036e03260a86805cc46cc0173005f005cc4ddc017304bf005cc0034017304bd005cc4744017307c9005cc1f140173080f005cc124c01730095005cc41dc017307bb005cc1edc01730aa1005cc1f0c017307c7005cc408c017305ef005cc3934017307db005cc10ec01730711005cc126c01730769005cc280c0173133b005cc1304017305ff005cc02e401b70157006dc064c01b701a5006dc2ba401b70a87006dc3e5c01b701b1006dc063c1399) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaff00b6c21a402db01db00b6c1f4c02db07e900b6c42ac02db042b00b6c1c2402db07d100b6c31d402db019500b6c12d402db09c900b6c12741285016383ec8058e04ba016380ab8058e0d3a0163834d8267a02af12e900abc1f6402af079b00abc4c7402af068303bf404ee045a013b805c804ee25d2013b8685804ee17821062809ac0a7c026b07d10912404ce1bf201338456804ce0fb601338220804ce066e03828098c46cc0263040b0098c10441b29012f88d9804be0faa012f83eb804be06c2012f86fc804be0fb6012f83ec804be05ee012f817a804be025e013181bc804c608a601318221804c611220131877d804c60dc60f5c8097c46cc025f06f70097c37e4025f08ad0097c1f6c025f) (ReplayFast.packedGroup 2 0x2f7000d00bdc06bc02f701bf00bdc267c02f704af00bdc33cc02f70dc900bdc3dd42661011383ec8044e0faa01138089805ee114205f080b9c0274108901718215805c60e12094280b6c46cc02db04ab00b6c1f6402db07d700b6c1f5402db089d00b6c2e9c02db))))
def a14 : List (Nat × Nat) := [(20,0x3b587101fe0fd05680c4058020), (47,0xed073f), (50,0x1c407f83f41ec0e1), (73,0x3811abcba01c40b0024410007903081780a0020), (92,0x388033), (101,0x1da81e00c005702400e0031), (109,0x38811d05802a40f207402c008003a019), (110,0xaa81100388184060029010007c02200c), (111,0x7101fe0e405e02c015e0aa04f0274120084), (112,0x71025c0a804f02400e206903200bc03c010), (113,0xe203d817c0b805802a4148087), (123,0x38814107c83d81e80300148080032011), (133,0x1c00c004f0260120021), (137,0x3880f806002b80f003f), (147,0xe203fc1f20de05882bc13e096), (151,0x1c408083fc1ec0b1057827c12e095), (152,0x7c83a81d20a9), (153,0x3880ff07582f015e09a), (154,0x1bb41f80f007002040c2041), (157,0x38814104001c40ca06101c00c0028011), (171,0x7102c013a04001e80c205b02800f8054020), (177,0x1c40b8058027408003881ac0c205b02800f8060020), (182,0x35887102fc17c0b002000f407103501a40c806102d814007c020), (184,0x1fe0f907a03a01b00b7), (185,0xf406e01f00f007603001780b404c01a), (189,0x2fd07102e00ff06082a810007103701840be05b02c80b005001c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1598482805660956015983ea805661ae6015981b18056606ca015981af8056601ae01598558805660f8a015985de805661bb201598293805660f6e0159812b805660f760159824980566253a1394806bc089c01af00ad006bc2ef401af00d700acc04dc02b3001f00acc005402b3050100acc140c02b304ff00acc003402b3017500acc0a540edd013783eb804de0e12013785de804de25d2013784ea804de1a4601378319804de090a01378822804de045a013786a3804de116a055c806bc089c01af07d7006bc1c2401af0bbd006bc035c026f013700acc162402b3057100acc0364049500d782718035e09ae00d781248035e01ae0159824980566072604da809bc1f5c026f0709009bc04dc02b3049300acc036402b3129d00acc248402b3124d02bd404de02ee01378116804de02b201378055804de026e022f8056808be25d2022f825c808be2196022f8128808be045e026582be8099621360265800b809961ad60265897f80996130e026584d8809960c5e026583c28222a04a301770128c089c04a302510132c418c04cb09a50132c08440ae9025788d98095e044e025783b48095e0fae025783848095e120a025782558095e2156025785de8095e04ae026582c1809960b0e0265826e80996052a1062812bc46cc04af0227012bc04dc04af00ad012bc1da404af0e1b012bc1f5404af07d7012bc1c2404af0d73012bc0d9404af0905012bc12ac04af10ab012bc2ef404af12e9012bc095c04cb022d0132c432c04cb0d230132c262c04cb02650134c004c04d301810134c418c04d305e70134c08441349026588d9809961562026583e2809960f82026583de809960f72026581138099604fe026583ea809960fae026581af8099606ca0265825b8099609560265885580996177a026583ec809960ed202658391809960e420265829480996239a0265828980996022a0265814a80996186202658189809961486026583b780996123e02658958809960a460265824c80ed204af0525012bc178c04af0013012bc275404af0d23012bc18cc04af0485012bc22d40acd02518056809460fae0251838480946177a025189748094604960251800f8094613aa02518691809460c660251824280946208a02518116809461a8e0251845a81572049701590125c089c049700ab0125c2ef4049702490125c005c049701790125c26c40497076f0125c2694049702110125c37940497058b0125c08b40497120f0125c35ac049709870125c4bfc0497062f0125c1e141115024982728092609c20249814a8092602ea076e8123c46cc048f07d50123c1f5c048f035f0123c0d8c048f04b70123c4ba4048f07db0123c1f64048f09c30123c26ec048f009d0123c040c048f023d0123c091c04930b350124c007c04930ed70124c1394049304e10124c22440493110d0124c4ac404930de3026f4091e2366024783ea8091e0fae024781af8091e06c60247825b8091e048e02498009809260b06024982c3809260af202498886809261122024982c0809261bc612b08123c46cc048f07d50123c1f5c048f035f0123c0d8c048f04b70123c141c048f05250123c14a4048f08910123c4434048f12b10123c378c0a45023d84dd808f61762023d83e4808f60f8a023d83e0808f60f7a023d83dc808f6046e023d8293808f600260584811bc26ec046f0b35011bc007c1881022f8927808be0bca022f82b9808be002a0d228116c1f5c045b07090116c2ef4045b04850116c4114045b0d470116c22d42685021f83eb8087e0e12021f85de8087e0972021f896b8087e1fb2021f846b8087e0ede021f81178087e0efe021f82428087e208a021f86a38087e116a1342810ec46cc043b07d7010ec1c24043b04b9010ec1f6c043b043d010ec10fc043b0e13010ec35cc043b042d010ec10bc043b0d95010ec38fc1df5021b89748086e0fb2021b834c8086e0d36079a810cc205c043312e5040a4075e25d201d788658075e03ae0219870084082042f07d7010bc10ac042f0709010bc2514042f0df9010bc22b4042f07db010bc1f64042f12c3010bc23fc042f0937010bc2ee4042f036f06c74081e1012020789128081e1c9a0207814e81f4203e7061b00f9c0044227501e188d980786113a01e1857f807860fa601e183f4807861ede01e187b8807861c9a01e1899182d5a03bb023500eec1a54115101d983ea807660cba01d9805c8076625d201d98325807660d52082480eac196417c101cb852e8072e00b201cb80078072e0c7201cb860b8072e0ef6098680dfc0c7c1a8d01b587a5806d618520a98807cc389c01f300b9007cc1f5401f3003d007cc22f401f300f9007a4036601b2000c8000c1f1c000307c30000c1efc000307bb0000c1f64000300450000c1204000307d70000c1c0c000307db0000c0e140003076d0000c4ba4000306390000c29740003000f0000c0164000300990000c02b4000301b50000c2b6400030c170000c0004037f017900dfc2aac037f0aaf00dfc4b54181101b588d9806d60c3601b583e3806d60f8601b583df806d60f7601b58241806d60fae01b583ed806d6070a01b58387806d60fb201b583ea806d608ea01b58011806d60f0a01b58951806d6153e01b584c3806d625aa01b580bc806d6155601b58557806d60cb201b58322806d6137e01b5810c806d6227601b58556806d616ba01b58197806d6198a0b4e80d8c1f640363004500d8c120c036312e900d8c1f5403630dcf00d8c487c0363065b00d8c418403630bbf00d8c016c14b901a3899b8068e1bb201a382428068e0fb201a3814d8068e034e01a380c08068e033201a380338068e039e01a381318068e190201a389948068e13e60a8680ccc1f640333004500ccc389c033312e900ccc43cc03330e8900ccc0164033301cd00ccc1dfc03330c6100ccc18ec0333112100ccc222c0333000f00ccc30140333078504c34063e1eea133080c1c1f6c0307070f00c1c22b4030707d700c1c34640307034f00c1c1b9403070cfb00c1c4d44269d) (ReplayFast.packedGroup 3 0x15981af8056601ae0159806c80566085a015986ca8056606ca015984828056621560159812380566191a015981168160a01af12e9006bc2ec401af05e5006bc1fe401af023d006bc1f0c01af0493006bc035401af129d0550402b6236600ad83ea802b60fae00ad8384802b61ae600ad81af802b606ca00ad81b1802b60ed200ad8482802b6095600ad8855802b61f3200ad80568035e01ae015980ac808be045e024982f2809260b0a02498009804da045f11b30117c0564045f0f990117c42ac045f07690117c1f5c045f07090117c2414045f04ab0117c1f54045f0d730117c0d8c045f03650117c0d7c045f00d70117c036404ad015988d9805661f3201598855805660ed2015983eb805660e12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ab006bc22b401af07db006bc3a0c01af0487006bc42ac01af0f99006bc2ef401af04bd006bc035c02b300d900acc0564045f0aad0117c178c045f05e70117c1eec045f01810117c0a54045f07bf0117c087c045f07f903e1405662366015985de805661f32015983eb805660e1201598456805660fb60159874180566090e015983ea805661ae6) (ReplayFast.packedGroup 1 0x6bc46cc01af07d5006bc1f5c01af0709006bc35cc01af035f006bc0d9401af0769006bc241401af))))
def a15 : List (Nat × Nat) := [(0,0x6ae2aa07101c00c1038818006002000f8074022005), (86,0x71025a10007e83e41dc0eb07003601aa0cc05e02b015409c04a01b00b801a), (107,0xe204b02000fd07c83b81c80e006c03541980bc05602a81380940360170098011), (108,0xe201c4062011), (124,0x1c403b00e004c02000f8068022007), (155,0x1c408e04001f20e006c027012c09402e007403400c), (193,0xe203f01e80e606082b41540a9), (199,0x17403880ff060827403c01c), (204,0x1c08d5e5540e2047818208003081700a0030010007c03a011), (209,0x7023579740aa81c406082840fa07103080c003e01d), (216,0x2e81550388098010007c03a011), (218,0x57f2aa87102000e104c0100038018), (223,0x1c40800384182099), (229,0x5001e00c004001d00d005c022005), (234,0x4a006e0300148098022005), (235,0xcbe1c404001840bc0500278104060020), (236,0x38811d03c8194028005), (238,0xbc02000fa079037819c070037), (240,0x6b10e202040fc078), (249,0x2aa04b00d803b01800b4022005), (259,0x1bb41f80f007002040c0041), (267,0xe204001fe0f907a03b81c00a4), (268,0xbf45d10e202bc058028), (269,0x38813a03681ac07c01a), (270,0x3b587101fa0fb07c8360182020), (271,0x6b10e204001f20d806a827012c09404001fc0f806c03401700a0030), (278,0x1c408003e41b009c04b02500c2021), (283,0xba412c04e02400d804d01e00c005a024), (286,0x4b01e00cc04e02400e006c01e00c005a024), (291,0xe204b01fc0fd07b83d01e00ee07583a41c80e006602f01580aa04e02400d805c01800b4048020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2230108c1dbc0423021104d2405d602f2017580ba8087e1b92021f82ba8087e102e021f814a8087e0f7a021f810f8091e0f82024783e481f1202eb017900bac005402eb013700bac088c02eb114100bac418c02eb09a500bac08441f15001f806b8007e0faa001f83eb8007e0e12001f86b98007e06ca001f83b48007e120a001f82558007e115a001f83ed8007e1d06001f82438007e0dda001f825b8007e177a001f825e8007e1bb2001f800f805d6102e01758280805d60a060175827f805d60f7a01758006805d6052a017580ba8091e0f820247810f8091e0f9207c4800fc1f5c003f042d000fc0564003f07d5000fc0d7c003f0363000fc1c24003f06ed000fc12dc003f0bbd000fc4ba4003f0505000fc091c003f09bb000fc1214003f1045000fc007c09b70d47026d414160fb20505824981416253a05058490814161d2e0505828a8141613d6050483adc46cc2021075588d98402a0ea711b3081d41d362366117083a3c46cc206d074588d9841420e8311b3080741cfe23661012839ac46cc2071072388d98413a0e2311b308c541c1e236610028382c46cc229506ff88d9840720dfb11b3080441bee2366100c837bc46cc202906f588d9840ca0de711b3081341bbe2366102c8376c46cc215506eb88d98408a0dd311b3082441b9e236611048371c46cc208506df88d9840a20dbb11b3080041b6623660eec836bc46cc1de906d188d9846220d9f11b3076741b2e23660eda8364c46cc1fe906c388d983fe20d8311b3085441ae623660ff68359c46cc1fdd069388d983b520d1711b307fe41a2623660ff08343c46cc21f9068588d9843420cff11b30748419ce23660edc8336c46cc1dbd066b88d983bca0cd311b307694195e23660ed88329c46cc22d5064b88d983fb20c6f11b308a2418d623660ec88317c46cc21f1062d88d98450a0c4b11b307784188e23660ec28310c46cc1d49061b88d983ad20c0311b3077b417fe236610f682f9c46cc1dcd05f188d9846120bdb11b307f9417ae23660ee082f3c46cc22d105e588d983faa0bc711b3071d4178623660fe882efc46cc234105dd88d9839e20bb711b307f14176623660e1e82ebc46cc230505d588d9838a20ba711b307f04173e2366113e82e1c46cc1fbd05c188d983f720b7f11b307ed416f62366113c82ddc46cc230105b788d9843ba0b6b11b308bf416c623660fd682d3c46cc1d8905a588d98382a0b4711b308764168623660e4a82cfc46cc1c61059788d9845f20b2b11b308b24164e2366113882c8c46cc2199058f88d983f520b1b11b307e94162e23660fd082c3c46cc1c79058588d9839c20b0711b307e74160623660e6282bec46cc1c25057b88d9846920af311b307e6415de236610c682b7c46cc1f95056b88d983f220ad311b308734159e2366113482a8c46cc21c9054f88d9835f20a9711b307e3415262366112e829ec46cc1f89053b88d983f0a0a7311b307e0414de2366109e8294c46cc1a91052588d9833820a4711b3066f4146e23661178828cc46cc1f75051788d983ee20a2711b307db4143623660fb48283c46cc19f904fd88d983eca09f711b30896413de23660fb0827ac46cc1f5d04f188d98457a09df11b30895413b623660fac8275c46cc1f5504e988d983ea209cf11b307d34138e236611288270c46cc19f104df88d983e9209bb11b3086e4136623661198826bc46cc1f3d04d588d983e72099b11b308934132e236611248263c46cc1bcd04b788d983e62096b11b307cb412b623660bc68254c46cc1f29049f88d983b8a093711b308914125e23660ba88238c46cc1f21045788d98378a08a711b305e44113e23660f8e8224c46cc22b9044588d982f0a087f11b307c6410ee23660c6c821bc46cc21b5043588d983e1a086711b306f0410be23660f848211c46cc1f05042188d98325a083b11b307c04105623660c948208c46cc1965040d88d98377a081711b307bf4102623660ddc8203c46cc1bb5040388d98427207f711b307bd40fe623660c9281f8c46cc187d03eb88d982e0a07d311b305bd40f8e23660cd681eec46cc171d03db88d98375a07af11b306ea40f5623660f7881e1c46cc1ee103bd88d983dba076b11b3084640ece236610ba81d5c46cc212d03a788d983192074711b3064440e8623660b3081cfc46cc1b99039d88d983daa06eb11b307b440dce23660f6681b8c46cc1ec9036f88d983d8a06db11b307b040d7623660f5e81adc46cc1eb5035988d983d62069f11b307ab40d0623660f54819ec46cc1ea5033b88d982c32067311b307a740cce23660dc68198c46cc1e99032f88d98308a065711b307a440c8e23660bfe818fc46cc1b85031b88d983702062b11b307a340c3e23660f428186c46cc1e81030b88d983cfa061311b306df40c1e23660dbc817fc46cc1b7502fd88d983cf205f711b3079d40be62366108a8173c46cc1b7102e588d9836da05c711b3079940b8623660f30816fc46cc1b6902dd88d98329205b311b3079740b4e23660f2c8168c46cc1e5502cf88d983ca2059b11b3079340b2e236611168164c46cc1e4902c588d983c8a058711b306d940afe23660a1a815cc46cc10e102b788d9836c2056711b3078e40ac623660dae8157c46cc1e3102ad88d98213a055311b3088940a9623660dac8150c46cc1b55029f88d981f8a053b11b303f340a6e236607f6814bc46cc1b41028f88d983c3a050b11b30786409d623660d9e8137c46cc1b39026d88d983c2a04d711b30784409a623660f068132c46cc1e09025788d98237204a311b306cd4092e23660efe8124c46cc1df9022f88d98365a045b11b3077d4056623660d94806bc46cc01af07d7006bc1c2401af0d73006bc10b401af0d95006bc1f5401af035f006bc0d9401af0363006bc22b401af07db006bc3a0c01af0487006bc1da401af0905006bc42ac01af0f99006bc2ef401af07d9006bc035c02b30b6100acc13f402b3052500acc149c02b307b500acc27ac02b3022d00acc30bc02b3024700acc124c1241) (ReplayFast.packedGroup 3 0x1f84828007e1ae6001f87088007e090e001f82558007e06c6001f81b28007e06be001f82168007e098e001f80ac8007e0eb2001f83ae8007e0706001f823f8007e015a001f806b8007e003e00d5809b803561c4200d5859a80356013a00d582498035601b200d5806a805d6253a01758490817ba026f04b9009bc04dc02eb049300bac036402eb137700bac248402eb125102e8404de02ea013785d8804de0ae6013782f4804de0b520137829f804de0f920137800a804de0f8a0137809b805e60f82017988a0805e60f7a01798788805e6102e017986d481ed202eb0aad00bac1eec02eb07bf00bac1f0c02eb07c700bac214402eb017900bac05d4042305710108c12a4042300150108c04dc0423))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f81f98007e0e4e001f83968007e0e56001f82288007e098a001f83ea8007e0fae001f83ec8007e0fb6001f84568007e25d2001f825b8007e0dda001f83848007e1d06) (ReplayFast.packedGroup 0 0x1f82578007e0ed2001f825e8007e0942001f81d78007e089a001f82238007e07ce))))
def a16 : List (Nat × Nat) := [(15,0xfd07c83b41ba0d5), (172,0x3a81cc0e4), (278,0x3681ac0d4), (279,0xea05f02dc1640b0054829812c088), (292,0x6f835019e09f), (293,0x4001c20d40678334182099), (296,0x77839019e0af), (299,0x7783a41c80ab), (306,0x7c83841b40d9), (308,0x7e83841ba0d6), (309,0x1fe0f907b03841be0b8), (310,0x38a0e606682bc156086), (311,0x7f83bc1c80cf), (314,0x2000f907b03a81b00a9), (322,0x7f837c1a809f), (327,0x7f837c1a80cf), (331,0x7f83c41de0e4), (333,0x76a39f83c00e4070), (334,0x1da8e82072), (335,0xeae072), (336,0x7883bc1c80cf), (338,0x76839819a0ad), (340,0x7101fe0df06a02e014c09b), (342,0xe8210106081f80e4070), (343,0x3fc1f20e406a033c1820be), (344,0x3981c80cd06082ec15a0a9), (345,0xec074034019a0c90620264118088), (347,0x3c41c80cf06682ec15a0a9), (348,0xea07202dc1520a7), (351,0x6f83741a8097), (353,0x1e20ed05c02b41520a6), (354,0x70837c1a80cf), (356,0x1fe0fa07c838417c0b7), (357,0x7101fe0fd050027c13a08e), (358,0x70837c1a809f), (359,0x35019e0c105f027c13a084), (360,0x35019e0be050027c13a084), (361,0x7203781a00cf065031815e084), (364,0x1c80d606a032018a0bc050027c13a094), (366,0x35019e0be050027c13408e), (367,0x75639683d81dc0ea074039018c0a6), (368,0x77039017c0af054829c11c084), (369,0x77039017c0b005782a411c084), (370,0x7883bc1c80af), (371,0x7f83bc1c80af), (380,0x8003c41c80d0066830415a08c), (381,0x1fe0fd07c83b81c80de06a033417e099), (382,0xe283c41c20dc06c03501a00a0), (383,0x1fe0f807783a41c80c8), (387,0x8003c41dc0e406803341600a9), (388,0x8003e41e20ee072034019a0b0), (389,0x8003fc1f20ee06f03501760af), (390,0x4001f20e106f034019a0a0), (391,0xfc06e835019e0cc05f028013e084), (394,0x7f83841be0d4), (397,0x6e035019a09f04e826412e084), (399,0x8003c41d00d40678314160084), (401,0x37c1a80b8050026c132094), (405,0x8003841bc0d4068032414009d), (407,0x2e816c0b3), (408,0x1c20d805f02dc13e099), (409,0x7c83c41d40e9), (412,0x3c41c80be05782a411c084), (413,0x6af03901a80cc064011002800c004), (414,0x1f20bb05b827c13a099), (416,0x1c20d805d82dc13e099), (423,0x77035019e0cd06482bc13e04e), (428,0x3841a80be05d827c13a08e), (429,0x3880cd057828013e09d), (430,0x3841b80d806a034013e09d), (438,0x77035019e0cd064827c11c04e), (439,0x1e20cd05d82dc15e0ad), (440,0x8003e41c20d006682e0140099), (441,0x4001f20e106e034019e0a0), (442,0x7c83681b2099), (462,0x1f20e105d82dc13e099), (463,0x3981c80cd05d82c015a0a4), (464,0x1e007203801680ac054009002800c004), (465,0x3880cf06082b413e09d), (467,0x1c4070835013a099), (469,0xe2038413e09d), (473,0x1c408003c415e0a9), (474,0xe106f035819e0c90628274132045), (478,0xe203fc1f20f1), (481,0xe203fc1f20e1), (490,0x3e41b40d405b8280132094), (491,0x1cc0cd05e02b4152091), (493,0x3b01cc0dc067833419208c), (494,0x3880ec07302c015a08c), (497,0x7030bf05f00fe07d038817807c03b), (500,0x1c407c83840fa020), (501,0x1c407f03e40fa020), (504,0xe2027c13a091), (508,0x3880f9066830413a099), (509,0x1c20d605d828013a08c), (513,0xe202bc15a091), (515,0x1f20f1070833c15a091), (516,0x2000f9078833c15a091), (517,0x4001f20e106e033c140091), (518,0x4001f20f1077034015a091), (520,0x37c1b80d605e028013a08c), (522,0x1b80d605d828013a08c), (526,0x7083741ac09d), (528,0x1ac0cd05d828013a091), (529,0x7083741ac0cd), (535,0x1ac0cd05d828013a08c), (537,0x1f20f1070833415e091), (538,0x4001f20e106682e0132091), (539,0x2000e106682ec13a091), (541,0x5d00e2027403c010), (543,0xe203f41f20e1), (546,0x1d5cd0e17e06702000fe03e), (548,0x8003fc1c80de06082bc15208e), (551,0xe065d02aa81a80cc064), (553,0x3880fd07302c015a08c), (555,0x39019e0be05782a814c09f), (568,0x39019e0be05782a814c084), (587,0x7101fe0f907303901bc0cf), (589,0x3e41c20de0668304122060), (591,0x3fc1f20e406f03501820af), (596,0x1bb43880fe07c81f80f8060), (598,0x7101f20ea07202f8152096), (602,0x5d00e20078038010), (603,0xe203f41f20f1), (611,0x7e83b41cc0ad), (613,0x4001fe0f906a033c1760af), (614,0x39019e0c105f02bc15a084), (618,0x1c80de068033c19a0be05802bc10804e), (619,0x39019e0be05d82c015e084), (620,0x1f20e106683041600a004f0274122060), (622,0x2000f9070833c19a0a0), (623,0x71419e0cd05f02dc1600af), (624,0x38019c0ae03881bc0c8060), (625,0x3fc1f20e106a034019a0a0), (627,0x4001c20d806a033c1920a0), (628,0xee07203781a80cf064824410804e), (629,0x4001c20d40678324182099), (630,0x35019e0be05b828013e084), (631,0x3e41c20d4068033418209f), (632,0x7f83e41c80de06a030416e036), (634,0x4001c20de06c035818209d), (635,0x39019e0c105f02bc152084), (637,0x39019e0c105f02bc152084), (638,0x7703901820be05782a411c084), (643,0xef07203041700b605702b41560a9), (646,0xe283b819a0be05b82c015e08e), (649,0x7703901820be05782b411c084), (651,0x77039017c0bb05802bc11c084), (652,0xee07203781a80d0067832411c04e), (653,0x74109b03c016c0ae03800f806e029), (657,0x76838a83c00e4070), (658,0xe7e0fe07e03c0102041), (660,0x39019e0b005782b414c08b), (667,0xe2038413a099), (668,0x1c407c8384180011), (669,0x8003e41ec0de06d03501700b705702a0132036), (670,0x5d007f837c1a801e), (676,0x3fc1f20e4070835019e0be), (677,0x1c80b705782ac14e084), (679,0xe2038413e09d), (680,0x1800be05b828013e099), (691,0x7101b80da06082a413a099), (692,0x1f20e105f02dc13e099), (693,0xe2038413e099), (695,0xe2027c13a099), (699,0x1c407082e013a099), (700,0x78839019e0be05b82bc122084), (701,0x33c17c0b005782a8150098048823010c04f), (702,0xed61c408083040f0020), (704,0x7102020fe07803800fa020), (705,0x77039017c0b705802bc11c084), (706,0x39819a0bc05802b4154091), (707,0x4001fa0f407302ec15a0a5), (709,0xd605c028013e09b04c825810c084), (710,0x6b032e87141dc0de068033c11c04e), (711,0x3fc1f40f6072035019e0be), (712,0x1c407c83c4180011), (713,0x3fc1fa0f907b83c418a0bb), (714,0x7f83f41f40f1072035017c0b7), (715,0x76908003fc1e20cf05682440f8078), (719,0x10007c83c41de0e806282e016c0af), (720,0x4001fa0fa07a03c41cc0bb), (721,0x1e20e405d82dc15a0a9), (722,0x1e20be05b82bc1540a9), (723,0x10007883b81a80d006282c0152084), (728,0xe203c415e0ad), (730,0xfd07c83c41a80d00678314160084), (731,0x1f20e10680334182099), (733,0x76b08003fc1fa0fa07c83b81bc0ad), (734,0x3f41f20e106a033c19a099), (735,0x76a2aa87141b40d6), (736,0x1740aa80d406782f81760a0042004401e004), (737,0x1a80bb05b8274132091), (743,0x3e41c20d606a033c13a091), (745,0x1ac0cba1c5078833c13e04e), (746,0x35019e0be050027c132084), (747,0xda06a033c13e09d04c823810c084), (748,0x1cc0cd06082b415209d), (749,0x3880ec07202c015a0a9), (750,0x4001e20ec072034015e0ad), (751,0x1b40d4067829813e09d04c8238110084), (752,0x4001fa0f406f83581a80bc), (753,0x7503241700b70548298148088), (754,0x15501dc0e406f03501a00cf062823810804e), (755,0xe283fc1f20e406f03501820b7), (757,0xee07203781a80d0067833411c04e), (758,0xaa80e406f03501a00cf06282bc10804e), (760,0xff07e83e41de0e406683141780b8), (761,0x3fc1fa0f9072035019e0be), (767,0x1fa0f9070837c1a80c1), (768,0x1fa0f907202bc15a0a9), (781,0x3f41f20f1072035019e0c506002c0108011), (784,0x7101d80e606682c015a091), (785,0x7c83c41dc0e406803341820b0), (786,0x3e41c80de068033c19a0b005682a411c08b), (790,0x3fc1f20f1072034019a0b0), (791,0x1fe0f90788334160091), (794,0x1c508003c41c20d806682c015e0a0), (795,0x3f41f20e106f036819e0cd), (805,0x39f87101fc0f906001f80f8070), (809,0x7d83c41d80e407083401820b0), (811,0x8003f41c20d4067832418a0a0), (820,0x10007e03841bc0da06a03401980c9), (821,0xfd07c83a01c20d4067832418a088), (822,0x10007883901a80cf0628304152084), (825,0x10007883b81a80d00628304152084), (831,0x10007c83c41a80cf0648314160084), (834,0xff06f83741b209e), (835,0x1c20d6060827412808c), (836,0x2fc04a01dc0c105f02bc15408e04201a00ca041), (837,0x6b032e83f41f20f407202c015a0a9), (841,0x4001fa0f707a037c1a80bc), (857,0x1c4060027c132091), (860,0x4001fa0f406f83641a80bc), (864,0xe203fc1f20c1), (865,0xff07c83c41c80e106a0334182041), (868,0x7f83901a80cf064824410804e), (869,0x35019e0be05d828013e084), (871,0x6f035017c0bb050027c11c084), (872,0xf107683a41c80cf064831411c04e), (875,0xc6c5d1072033c17c08e04200b8058028), (876,0x3901bc0d006783281920af0550268118084), (878,0x3f41f20f107703a819e0cd), (879,0x4001fe0f1074034019a0b0), (881,0x4001fa0f906f83501780b8), (883,0x1fa0f90708280132091), (884,0x2000fd07c83c01cc0e4070030417c0b805b02a0138091), (885,0xe203fc1fa0f1), (886,0xe203fc1fa0f9), (887,0x8003fc1ec0e106b035017c0bb), (889,0x1fe0f1070836019a0a0), (890,0x197838a0ff07c83541820a004f827013209101f00e006001c), (891,0x38a0f906c83581a80d00678334140098), (893,0x1f20e406f034019e0cd06402c015a098047022410c084), (894,0x39019e0bb05802bc13e084), (895,0x3fc1c80be05802bc15408e), (898,0x39019e0be05802bc15a084), (899,0x10007c83c41d40e405f02dc15e036), (904,0xe406782f81600af04200e806c02c), (913,0xfe07c83781800bf05b82a414009f04e0264122084), (922,0x3901bc0d406783281900c606282bc122084), (927,0x7b839019e0b705782a812e084), (928,0x3901b00d4068033c18c0b005782a014209f047022c10c084), (930,0x358197438a0f105f02bc140091), (931,0xe283f81e00ce06402700de01c), (934,0xe283f81fa0f9064830413e099), (937,0x19e0c505d82c015e0a004f8264108045), (938,0x7703501a00cf05f028013e084), (941,0x38a0fe07c83901bc0d706803341800a004f8270122084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f00c2c3084030b0b2d00c2c06140557029f0155c0a7405570a9f0155c435405570d0d0155c1fd4055701e90155c1fa4055713250155c30ac05570adb04044096e1b9e025b86218096e1bb2025b82478096e26ee025b83ed8096e0e1e025b84458096e1102025b85aa8096e197a025b85f08096e0c8a025b86e48096e1eee025b80618096e1826025b829b8096e15ae025b836d8096e2596025b89678096e164a025b88f28096e1c72025b82398096e0fde025b854f8096e179e025b85ac8096e13a2025b83938096e12c6025b825884d0202fb07d500bec389c02fb099d00bec00d402fb0dcf00bec310c02fb0dd900bec123c02fb137700bec00f402fb07d700bec03a402fb00e500bec11ec02fb108900bec128c02fb0d4f00bec1f6c02fb070f00bec1c0c02fb0a7500bec21d402fb08ad00bec214402fb010500bec1f1c02fb0dc900bec3ddc02fb07c300bec14dc02fb0ad700bec1b6c02fb097b00bec4b2c02fb12cf00bec2c9402fb0e3900bec397402fb0ec700bec1efc02fb04c100bec11bc02fb02bd00bec2d7402fb0a9d00bec05f404b7088b012dc1fbc04b70be1012dc191404b70b59012dc22dc04b706c5012dc1b1c04b70097012dc304c04b70963012dc0dac04b70999012dc32dc04b70b33012dc115404b70e95012dc2214155d017d8713805f60faa017d8788805f62666017d83da805f602fa025b86d48096e0c82105e8082c389c020b099d0082c19ec020b08510082c1f1c020b07c30082c1efc020b07bb0082c1edc020b133f0082c4ba4020b07d90082c041404b70aad012dc4ddc04b70189012dc32f404b7088b012dc3c4404b707b5012dc36a404b7063d012dc190404b7068f012dc061404b70a9f012dc3a2c04b70c1b012dc02fc04b70681012dc2b1c04b70889012dc18ec26290189855680626259a018989a982aaa030b0e2700c2c1f6c030b070f00c2c1f5c030b070300c2c29d4030b087500c2c16c4030b034700c2c27a4030b132b00c2c0e4c030b135d00c2c1604030b05af00c2c2b6c1f350105823b804161c4e01058428804160f8e010583e1804160f7e010583dd804160f6e0105899f80416091e0105883d8041600260105885680416153e0105896a8041615560105883980416197a0105802d80416111601058320804161e22010586d481ed200b700b9002dc4ba400b707d9002dc444400b70c19002dc2d7c00b70681002dc18ec158d00398240800e6022a0039813b800e608d600398259800e606ae003989b8800e6101200398428800e61c7200398242800e616ea00398233800e608ca00398309800e604660039825f800e6267a00398260800e60f760039823e800e6020a003980f2800e623fe0039801c8016e00b601858086806160482018583068061623f6018580c4806160d520185815580616030a025b85638096e04b602f5899c80bd613b602f5824680bd6096202f585ea80bd616260a9e8155c47ec055706330155c2dd4055707d70155c31cc05570cd30155c2b1c055700030155c2d0c055713390155c1724055700a30155c41ac15590189832e8062608d60189871c80626090a01898974806260446018981238062204ef08750908406ee022a01bb8119806ee23fa01bb8462806ee03d201bb874c806ee1c6a01bb83e3806ee0d4601bb8302806ee0b8a01bb83e1806ee25b201bb896a806ee0f7e0a9e80c4c12cc0313010500c4c196c031312e900c4c088c031307d700c4c13040313045d00c4c11940313035700c4c4dc40313080900c4c21440313018900ddc185c0377133d00ddc07940377011500dd407960f8e01e583e1807960f7e01e583dd8079625d201e583ed807961ca201e5899380796223601e5855780796155a01e58236843020377023300ddc196c0377010d00ddc0904037709b500ddc2774037711fb00ddc061403770ac700ddc096c0377133900ddc276c037709d900ddc1a741585018983198062617e2018986bf80626158e0189862980626031201bb802d806ee048211728082c18cc020b02790082c09dc020b09f1088d400e60466003981ab800e608d600398232800e609820039857d800e6229e0039873f800e6240e0039812c800e60fa2003987cd800e615fe0039814e800e6101200398428800e60f8e003983e1800e60f7e003983dd800e60f6e003980f2800e6158600398107800e616a6003984d7800e61aca00398563800e60376003983ed800e61c7200398755800e60d56003987ba800e61ee600398082800e6090a00398297800e60c76003980c4800e623f6003988ac800e604820039801c8446a03cb046b00f2c119403cb023300f2c130403cb120700f2c1f4403cb0aff00f2c202403cb085100f2c1f1c03cb07c300f2c1efc03cb07bb00f2c1edc03cb0f9b00f2c39fc03cb065d00f2c0d5c03cb0ac900f2c1aa403cb07db00f2c4ba403cb0e3900f2c3aac03cb010500f2c121403cb052f00f2c079405570f730155c091c0557022307ba4091e0c8e024783248091e15560247883582ab2044706330111c1934044708270111c2094044709f1088d407960d5201e583e88079615fe01e584048079610a201e58564807960f8e01e583e1807960f7e01e584ff80796221e01e5812180796153e01e584da8079625fa01e580f281722043f0659010fc19740b8d006f810f801be00fe006f8037830ea043f0c35010fc01e41881008583858021623b20085890d802160e3e00858372802160e520d78803dc021400f7007b061d40846078e0211815380846206a021184878084605560f0080dec368c037b105900dec01ec037b006f00dec1f84037b129506e4405e60f62017983d9805e6103a01798411805e610420179833e805e6037a0179833a82c2202eb081100bac1f5c02eb07d500bac1ebc02eb081f00bac204c02eb00e90405404de0fb6013783eb804de255e0137817a8366201af0bd1006bc0c0412c100d5820f80356098e00d5863181c72015b08ad0056c1f6c015b03830056c2244015b0e090056c3d74141d) (ReplayFast.packedGroup 3 0xe581208039600b200e5823b80396090600e5882c8039621e600e5802280396094a00e583ed803960e1e00e583eb803960e0600e5843a803960faa00e5857280396232200e589548039615b600e5856f8039601ca01c1807680706264a01c180c3807060c7601c1835580706034201c1897c80706149a01c183cb80706038202bd871282652055704b30155c0d4c055710d50155c4dc405570b050155c2c0c05570da90155c1ed41e21025b81a883aaa030b017d00c2c123c030b137700c2c1f54030b0e2700c2c2674030b003500c2c373c030b003d00c2c1f5c030b00e900c2c0394030b047b00c2c4224030b04a300c2c353c030b025b00c2c3c44030b07b500c2c36a4030b063d00c2c1904030b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d50086c1974021b02610086c0434034f0e2700d3c1f64034f004500d3c4cbc034f0b0100d3c02e4034f12e900d3c1a9c034f135b00d3c069c053309ef014cc20940533021b075340a4e0fb6029383eb80a4e1e420a2080e0c1f6c038307d700e0c13040383029300e0c0a64038307d300e0c1f4403830f210510403960fb200e58713803961d12) (ReplayFast.packedGroup 0 0x21b))))
def a17 : List (Nat × Nat) := [(28,0x6342aa07101e20c103f818007603700e8068032011), (45,0xdd81c402f815807c03801800b4054024010007403400c), (55,0xba409e04e02400c2021), (61,0xba409e0480184082021), (66,0x66032018a0c105e02c815a0a004c8250120084), (86,0x7101f40ee06d02f81780af0550298138084), (106,0x3f41f20f407683901b00c505b82b4108044), (107,0xe006e03301800bc05d82b013a09b04c0250120084), (114,0xed67023579740aa81c408f030414206100f807402200e), (130,0x1bb038811e060817c070026010007c03a01a0088038014006), (134,0xe046af0e2047823a08003e81e40c2022010007c03a014), (155,0xe203d01700a404e026c12e084), (186,0x6981c4053028012c020), (188,0x357926886a0e006f03701b0054), (190,0x376174038811e06082b405202000f806801c00a), (194,0x31a174038811e06082b405202000f806801c00a), (196,0x5f80e20304058028), (221,0x38187102fc17807002000fe07903a01c40d20640300100076037), (222,0x174019c09e04c8184044021), (224,0x3b5871019e0cd05f02040f2061), (242,0x357155038811c07882c007602000e8068032011), (264,0x3c419a0b00578280132091), (271,0x1f00e00540180072037), (273,0x2aa01d007803b01c00dc04802000e8068032011), (291,0x5f80e203c40ca025), (301,0xe2030415a091), (315,0x31a1550388100078830407c011), (329,0x7102000ff07e833c19a0be), (341,0x3579740aaa1c4078830415a020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe50087c311c021f01770087c1f44021f01a703fc4043600fe010d83ea804361c4e010d83ec80436008a010d8545804360f8e010d8428804361c9a010d858080436053e010d83fa80436165a010d85d8804361656010d8974804361112010d80c3804360c76010d80d080436039a010d81208043623be010d80868043e17da010f86af8043e188e010f83e88043e0ff2010f80d38201201370e27004dc01fc013707c7004dc214401370e4d004dc2c040137029f004dc1fd401370b2d004dc2c0c01370bb1004dc1f6401370da9004dc1ed401370f11004dc3a24013701b1004dc073401370241004dc098401370279004dc11f40137000f004dc0094013707f9004dc026c021f01870087c18ec021f01a10087c0a64021f0d5f04024026e0faa009b87138026e0fb2009b80228026e1516009b87268026e10a2009b85958026e14ea009b83eb8026e01ca009b85438026e0fa2009b888f8026e1ada0c468004c1f1c00130e4d0004c2c0c001308510004c2c040013029f0004c1fd400130b2d0004c36a4001307b50004c3c4400130bb10004c373c001300790004c389c00130b2b0004c1f6c0013070f0004c1f5c001307030004c21d4001312e90004c1f64001300670004c018c0013009b0004c1304001307970004c2b5c00130dc90004c0114001310ff0004c297400130c610004c234c0013116f0004c1fe4001301990004c0704001301910004c20140013016f0004c328c00130d370004c2654001301970004c0024021f0b6707294026e0f8e009b87268026e1606009b84288026e1602009b814f8026e0fea009b85968026e1b52009b83da8026e1e22009b85d88026e1b9e009b803c8026e1656009b804d8043e264a010f82be8043e0332010f856b8043e1a8e010f83fc8043e26b20dc8804dc098c01370243004dc073c013707c7004dc2c0c01370851004dc2cb401370da9004dc1ed401370f11004dc373c01370079004dc11dc013707d9004dc1f540137010f004dc372401370f77004dc0674013707d1004dc1a9c013710b1004dc31d401370ae9004dc2a1c01370b0f004dc067c013707f9004dc2bdc0135019d813d806760486019d83ed806760e1e019d83eb806760e06019d853a80676115a019d83ec806760faa019d8968806761cca019d8967806761ada019d8969806760fa6019d843780676036e019d88758067622a6019d8542808b2021f01cf0087c019c021f00790087c1f1c021f12e90087c1f64021f00450087c43fc021f0c610087c043c033b077f00cec3afc033b019705744043e0f8e010f803c8043e25d2010f83ec8043e008a010f80338043e21fe010f86308043e1c4e010f852e8043e11a6010f88b78043e0ff2010f80b78043e021e080480ccc1f6c0333132500ccc42840333057d00ccc12fc0333107f00ccc28a403330fff010e4043e00f2010f89748043e0fb2010f80228043e00ce010f887f8043e18c2010f813d8043e04c6010f81218043e1c4e010f84288043e0faa010f80728043e0fa2010f80d38043e0fa6010f89638043e22aa010f89098043e22a6010f812c8043e0386010f87298043e18fa010f834b8043e0d52089e8072c1f6401cb07d50072c1a9c01cb10b10072c27bc150d009b80e78026e00ce009b85808026e053e009b844e8026e0f92009b85818026e00f2009b87138026e10a2009b85958026e14ea009b89748026e0fb2009b83eb8026e1c72009b86a38026e23e2009b83fa8026e0afa009b85968026e1b52009b83da8026e1e22009b804d803961b9200e580228039621fe00e589098039618c200e5862380396139600e586b68039615d200e5864081f4201370d47004dc15f401370e5d004dc124c01370e39004dc090c0137010f004dc02bc0137009b0072c4ba401cb07db0072c1f5c01cb07d50072c4a4401cb07ed0072c1efc01cb07bb0072c00f401cb04730072c0b5401cb02d70072c0b6c01cb0fe70072c2ab401cb07ab0072c2aac01cb0cf50072c11fc01cb106d0072c302c01cb021b0645400f60db6003d872e800f60fb6003d8387800f60fae003d8381800f610ea003d8456800f60fb2003d84b3800f6179e003d8217800f610ae003d81bd800f60646003d81fa800f605e6003d870c800f620fe003d84bd800f606d6003d849e800f60eae003d8362800f6065a003d81a182852004b0dcf0012c01e4004b0e270012c05dc004b07c70012c2c0c004b08510012c2cb4004b0da90012c1ed4004b0f110012c1f64004b07d50012c003c004b0e5d0012c351c004b04930012c1304004b0025001ec3724007b00e5001ec064c007b01af001ec2b84007b0ae5001ec1dfc007b003d00ccc234c033301c900ccc2ccc0333078504c34064e1a8e019382608064e0faa0193832e8064e10a20193853a8064e0fae019385748064e1392019381278064e04e2019380c980666150e01998874806660d560199897c806660fa60199811a806661ada019983e88066626b6019980ff8066603de089e80c9c093c0327028700c9c351c032704c100c9c29d4032707d700c9c1f54032710b100c9c2a34032707d100c9c35b40fa500e5825080396033a00e580c9803960f5600e585438039608fe0a8a8012c01e4004b01770012c06940331000f823b8003e0906000f882c8003e1b9e000f83e38003e1606000f86d48003e0f6a000f87888003e1c4e000f83ed8003e0e1e000f83eb8003e0e06000f853a8003e10ea000f89748003e0fb2000f87bb8003e1d12000f802c8003e01ca000f80128003e11a6000f84028003e0f0a000f831c8003e001e02bd814c80af60ff202bd80bb80af6130e02bd824980af60f2e02bd81c980af617da02bd888c80af615d2057c814cc1f6c05330299015ec1fa4057b057d015ec1b04057b107f015ec28a4057b0fff010e40a6604f20299812080a660faa0299871380a660fb20299802280a66265e0299843a80a6603820299808680a660fa2029980d380a660fa60299811980a6621d60299846682a1a034f087500d3c11640525) (ReplayFast.packedGroup 3 0xd99047c404360316010d852d80436125e010d83548043603be089e8076c1f6401db07d70076c2c4401db0be90076c127401db047906f84026e00fe009b83ea8026e0cba009b85d88026e0f92009b83e28026e0f82009b83de8026e1c9a009b83e38026e0fb2009b83eb8026e1c4e009b80228026e1516009b804d803b60f6e00ed8086803b61caa00ed8630803b6150e00ed80768043e1352010f80cb8043e263e010f80118043e2692010f84028043e1032010f824e8043e021e016f8730805be23a6016f8009805be0ff2016f840b805be068e13608087c065c021f07c70087c3934021f0c610087c01fc021f0bb10087c2144021f0b2b0087c0734021f02410087c0984021f10fb0087c1dfc021f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3900c3c09fc030f0dd900c3c1edc030f07bb00c3c1efc030f07d900c3c1f54030f07ed00c3c147c030f07c900c3c4854030f0a6f00c3c2f7c174d0177852f805de138a01778290805de03d2051e80b7c0d241d550013803f8004e00260e608087c1f5c021f07030087c21d4021f07db0087c0c4c021f02ed0087c0ba4021f0c690087c2cf4021f) (ReplayFast.packedGroup 0 0x30f027d00c3c3974030f049300c3c297c030f))))
def a18 : List (Nat × Nat) := [(4,0x3b59a1cba01c408f83c0182070030807c030011), (7,0xed67023581a1cba01c408f0304142061011007c030011), (9,0x4700c205b01d80b403a011), (18,0x1dace807023581a1cba01c408f03040f2061026807c030011), (30,0x76b0e203341820a004e8264118020), (77,0x76b343871023c0f006082000f2070030807c03a011), (114,0x1c08d5e1c40be05e010007d03c81840a801d), (118,0xe205802380c104f826410007f030816c04001d), (134,0xe806ed0bc02000f20760350184092038), (135,0xe2036019e0c906082bc13e099), (183,0xe2030415e091), (187,0x4a01f00f006402400700300148098048010), (195,0xbf41c40bf83201820af050024007002d0148098048010), (201,0x3b59d00e046af0e204781820a003c81840b805a028013404001f), (211,0x3880ff07e833c19a0c1)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x865007ac1fac01eb0aff007ac46ec01eb0659007ac190c01eb01e9007ac08d401eb0cf7007ac1a5c01eb089d007ac03ec01eb0245007ac03d4031707c900c5c04340317092f00c5c11ec031707ed00c5c12740317018d00c5c1554031702b507774061e10ea018783eb8061e0e060187853a8061e1c56018786b68061e1a8e018782318061e0fb2018780528061e013a018783ed8061e02060187807f8061e0c82018782468061e091e018782608061e1cba018782498061e0172018783ea8061e1bb2018789508061e0f6e0187832e8061e0f76018783df8061e0f86018783e38061e19ca018780738061e25aa018780758061e0a620187829a8061e09f2018783e98061e10ca018783218061e03d20187857f8061e046a0187867b8061e0d2e0187804c8061e044a0187807d8061e048a0187807a8061e197e018783b78061e125e0187823d8061e0caa0187824e8061e031a018785748061e038e018782698061e17d2018789658139201d712d50075c376401d707b70075c1eec01d707bf0075c1f0c01d707c70075c12c401d708750075c1f5c01d707d50075c08cc01d70cef0075c081401d70ba70075c3a6401d707c90075c1f1401d707c10075c1ef401d707b90075c205401d70ea90075c006401d709e50075c4b1c01d704a30075c30ec01d702e90075c224401d70361047d4039e1cba00e7853a8039e1cbe00e782858039e0a2200e7872c8039e053e00e785a38039e0f8a00e7844e81f220113050b0044c0a7c011301fb0044c07dc0113050f0044c2d1c01130d6d02884007614ea001d83eb80076215e001d8673800761ada10c2800cc376400330817000cc351c003304c1000cc397400330493000cc38e4003307b9000cc0a3400330281000cc09fc0033027d000cc1edc003307bb000cc1efc003307c3000cc1f1c00330851000cc2cac003307db000cc1c3c00330a75000cc02e4003307d9000cc1f5c003307d5000cc122c00330659000cc0064003b0e5f000ec26f4003b001d0044c1a3401130bdf0044c32b401130da70044c47c4011305330044c21dc01130d6d0044c311c011301150044c08cc011301990044c189c01e9001d813e800761cba001d8249800760faa001d832c80076137a001d823780076030e001d86a3800760982001d871c800760f72001d81418007604fe001d86ec800760f6e001d83dd800760f7e001d83e1800760f8e001d8428800761656001d85b0800760172001d83ec80076032e001d825c800760d82001d82348007608c6001d800e8022609920089827980226033a0089862380226185a008986d38022619ee0089811c80226022a0089812a80226235a0089842480226181e008985cb8022608f6008984008022607be0a40800ec1f54003b0659000ec351c003b04c1000ec3974003b0493000ec0a34003b027f000ec09f4003b07b7000ec1eec003b07bf000ec1f0c003b07c7000ec4ba4003b07db000ec1f64003b1215000ec29bc003b10c3000ec2c5c003b0e99000ec28d4003b0cf5000ec270c003b0877000ec15f4003b1325000ec2dc4003b062b000ec2ebc003b0103000ec2504003b0b3f000ec015c003b082f04e74006609160019872f800661bb20019840b800661a8e00198260800661cba00198249800661c72001983dc8006605160019813e800660f6e001983dd800660f7e001983e1800660f8e001983ed800660e1e001983eb800660e060019853a8006610ea001983ea800660c7e001980758006601ce00198043800660112001986d3800660332001980ce80066033e0019800c80076003a018b83e88062e10ee018b80f38062e1c56018b86058062e125e018b80c583a62033f07d500cfc0224033f027f00cfc09f4033f0dd900cfc1edc033f07bb00cfc1efc033f07c300cfc1f1c033f12e900cfc1f64033f0aff00cfc2c5c033f0b0300cfc219c033f0acf00cfc07dc033f11ad00cfc028c033f0b67067a40076033a001d86d3800761a8e001d8260800761cba001d8249800760516001d813f8007604fa001d813c800761bb2001d83db800760f76001d83df800760f86001d83e38007616c2001d83eb800760e06001d853a8007610ea001d8974800760fb6001d83ec800760faa001d800c800760fa2001d843b800761c56001d80f4800761816001d874c800761466001d84da80076125e001d860680076105a001d832a80076093a001d80c68007608de001d8421800761002001d84bf8007611be001d85d6800760c3a001d8037800761006001d8080826320033019d000cc351c003304c1000cc397400330493000cc0a340033027f000cc3764003307b7000cc1eec003307bf000cc1f0c003307c7000cc2144003312e9000cc1f6c003307d9000cc437c003301fb000cc040c003300a3000cc33d4003309d7000cc2cfc00330c59000cc0cec0033001d000cc1a9c00330e35000cc2e9c0033001900cfc1fe4033f07e900cfc15f4033f0c4100cfc11a4033f03f900cfc0d6c033f105b0404406761a8e019d8260806761cba019d8249806761c72019d8146806760516019d813e806761bb2019d83db806760f76019d83df806760f86019d83e38067610a2019d83ec806760fae019d83ea8067623e2019d862280676113e019d86058067610ee019d89928067604aa0c5880ccc37640333081700ccc1ee40333028d00ccc0a0c0333027f00ccc1edc033307bb00ccc1efc033307c300ccc1f1c033312e900ccc1f64033300a500ccc2f7c03330cad00ccc4c04033309c100ccc270c033311f100ccc1324033307d100ccc149c0333047300ccc1a640333021b00ccc46b403330c0f00ccc11fc0333088b00ccc006403330c4100ccc0fd4110d019782498065e05160197813e8065e1bb2019783db8065e0f76019783df8065e0f86019783e38065e10a2019785958065e0322019786228065e21420197862d8065e20da089e80c8c124c032309c500c8c1edc032307bb00c8c1efc032307c300c8c1f1c0323121500c8c29bc032301e900c8c1fa4162d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b5002bc2c0c00af0f11002bc1f5400af0233002bc1f6400af07db002bc040c00af0101002bc03fc00af12e9002bc195400af06ab002bc2d2c00af0e81002bc09e400af027b002bc09f400af028b002bc26b400af0c0d002bc12d400af061d002bc2d9400af005704ea4062e03d2018b865f8062e222a018b83558062e169609e4807ac1f6401eb009d007ac397401eb0349007ac2a7c01eb07bf007ac1f0c01eb07c7007ac214401eb0b2b007ac017c01eb07d7007ac29d401eb0d6d007ac364401eb0a05007ac1f6c01eb0875007ac298401eb0d47007ac118c01eb04bd007ac029401eb00ff007ac190401eb04c1007ac124c01eb00b9007ac1f5401eb05f9007ac1df401eb07d3007ac16e401eb) (ReplayFast.packedGroup 2 0x5780f48015e0c86005783ea8015e04660057832e8015e0fb2005780528015e01460057804e8015e0fb6005780818015e01fe005783208015e0172005789748015e0fae005785818015e1602005784188015e0316005780748015e010e0057845d8015e13c20057802b80406136a010181228040610560101830f826fa00af0641002bc36a400af))))
def a19 : List (Nat × Nat) := [(12,0xbf41c40bf83041580a004800a4048010), (14,0x1abc38812e06082800e206f036819005e02d), (43,0x702357974038808003f81e40e2066032018409c03001680ac052010), (68,0x70306082dc15c0a004801c40de06d02000b805a010), (115,0xe203f81820ae0560280120071037819005c010), (117,0x1c4070030415e0ac055028012007f03d01e40e206f035019007c010), (122,0x7101fa0c105002440fc071037819005a02b), (195,0xe203f41820a004801c40de06c03200b4056010), (200,0xbf45d109403e01820b105781c40d403801b80a404c024)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10184698040608da010182ad804061b4a01018180804060202010f84a78043e1ff6010f83d28043e0dc2010f81b08043e1d06010f84f383712020307db0080c1c4c02030e170080c1244020307d70080c1c24020308ad0080c0404021f0a250087c3814021f03350087c1c04021f06e1077c4040e255a010380c08040e0fb6010383eb8040e067e010381a28040e0206010f82378043e002e0bfc8081c0c8402070f4b0081c2dbc02070c490081c155c020702510081c32ac0ab50017855b8005e0f7a001783dc8005e1e96001782a38005e112e001784c38005e245e001782398005e00160017800b8040e0022010382a28040e0ab2010384458040e1636010384698040e0dc2010382368040e0ab6010386d28040e1df2010381808040e075209508055c1f5c015705530055c0c8401570bbd0055c1344015705910055c157c015705390055c1574015701810055c373c015707b70055c1eec0157080f0055c1f14015707c90055c036401570f4b0055c1f6401570dc50055c158c015701fb0055c02ac020701010081c12c4020704250081c0b9c0207099f0081c156c02070c490081c089c0207046f0081c07cc02070b1b05fe404060fae010182a98040606420101870b80406177a01018268804060a72010182ae804060b22010182af8040601b201018245804060fb6010180808040e0aae010386278040e1e2e010382378040e066a010385fe8040e08ea0a248055c07ec015701810055c0364015712e90055c1f6c015707d90055c02ac020702210081c097c02070cad0081c418c0207099f0081c1a5402070ba70081c219c02070103059440406177a01018268804060b22010182af804060a72010182ae8040603020101855b804060f7a010183dc804060fb6010183eb8040607220101806c804061e96010182a380406112e010186e7804060fb2010185a8804061956010186d2804060ab601018200804061bea010181bc828ba01ff02e7007fc1f6c01ff0305007fc110c01ff0d09007fc04cc01ff0ef9007fc056401ff06cd04aa403ae03fa0b34802cc372c00b30dcf002cc3dcc00b302ed002cc25fc00b30df1002cc1adc1e890015800a80166034a0059800180166235e0059802c837aa015f01b70057c0a54015f01810057c0364015f07d10057c1f54015f07d90057c0454015f12e90057c190c015f00eb0057c03d4015f0e770057c005c015f0d750057c4584015f00af007fc09fc01ff01d1007fc081401ff0203007fc078c01ff111f007fc2a3401ff0ad3007fc380415f100f582d5803d60a8200f586d4803d60f6a0f108075c060401d701b70075c1f5401d706590075c4ba401d70cc70075c03ac01eb0aaf007ac214401eb11bb05db403ae1cee00eb800b803ae015600dc8043c38e4010f12d50043c1734010f05cb0043c021c0b0100a983eb802a60e0600a9853a802a610ea00a98763802a615ae00a9836d802a602de00a9896a802a60fb600a98387802a6115a00a98732802a625a600a98437802a60e0200a98116802a6089600a98453802a605e600a98683802a61c3200a984bd802a606d600a9835a802a60d8a08f4803fc376400ff1289003fc01fc015100e98073803a60f9200e983e2803a60f8200e983dd803a6103200e983df803a619ce00e983e381f0a01cf089d0073c2e5401cf0aff0073c2d1c0fa500a5896a802960f6e00a583dd802960f7e00a583e1802960f8e00a583eb8029614ea00a586b6802960fb200a580528039e0fb600e780818039e01fe00e782468039e1a8e00e782608039e1cba00e782498039e10ea00e789748039e0faa00e785d38039e0f9200e783e28039e0f8200e783de8039e0f7200e7840a8039e22c200e783fc8039e162e00e784028039e0fa600e781198039e01ce00e9861a803a6186600e98174803a6112200e9850e803a6091200e98251803a6222a0e808073c21d401cf07d70073c0fd401cf035b0073c480c01cf02c70073c0b5401cf0ef90073c3c0c01cf03270448402a620b200a986e7802a60ade0dc8803cc01fc00f300790054c11dc01530a750054c1f5c015301e70054c1a54015301e90054c2e9c01530e6d0054c1f24015307ed0054c1f140153128f0054c1f04015307b70054c1ef4015308190054c4b5410290099832180266137e0099804b848ba010f07d30043c2bfc010f089d0043c1f24010f07c50043c1f04010f07bd0043c2054010f04770043c01e4010f007f0043c4164010f13470043c0d6c0ad90057843a8015e0fae005783818015e14ea005787158015e1ada005786a38015e08c6005783ec8015e014a0057804e8015e0fb6005780818015e01fe005783208015e091a005782478015e09820057872e8015e09260057805c8015e0faa0057802b8021e1bb2008785b08021e2542008780738021e030e008783db8021e0cba0087896a8021e01d6008781098021e0152008783dd8021e0a620087829a8021e09f2008783e98021e0f7e0087857f8021e053a008783e18021e113a008783e38021e0f92008784288021e19ca0087858b8021e0f8a008782958021e046a0087867b8021e0d2e008783e08021e0132008781228021e197e0087860e8021e0f7a008780868021e125e0087832a8021e08f6008783dc8021e0fda0087824e8021e031a008785748021e1b4e008782698021e2596008780878021e10060087803782fa200af0875002bc1f5c00af0703002bc29d400af0e2b002bc35b400af04bd002bc1f6400af00a5002bc028c00af009d002bc351c00af04c1002bc397400af0493002bc02e400af12e9002bc1f6c00af07d5002bc298400af0349002bc2a7c00af0d91002bc1efc00af0a05002bc1f0c00af07c7002bc03d400af0ce9002bc081400af0877002bc2e9c00af0e99002bc197400af0233002bc1f2400af07c5002bc1f0400af0819002bc1edc00af0aab002bc190c00af01e9002bc015c010f044f0043c38d4010f06a10043c28cc010f0cbf0043c0914010f082b0043c021c01d309bf0074c187c1115) (ReplayFast.packedGroup 3 0xab70005c1ef4001707b90005c3d2c001705470005c123c001708970005c373c001712e90005c1f6c001707d90005c1f54001708150005c253c001706590005c32a4001700070005c2d540017055b0005c155c0017000b0051c028c021f09950087c0374021f04750087c3694021f07a50087c224c021f04890087c0d84021f03630087c0ddc021f0c070087c383c021f04ab0087c2bc404910101870b804060b22010182af804060a72010182ae804060302010183eb804060e120101823b80406156e010183de804060f72010187a5804060a8e0101824780406112e01018456804060fb6010183ea8040617fa010184c380406245e0101823a80406001601018008804060a8a01018445804061636))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb855b8002e0f7a000b83dc8002e1e96000b82a38002e112e000b86e78002e0fb6000b80808002e08de000b80058028e091600a381908028e16de00a384ad8028e0aae00a380988028e16a200a386558028e066e00a386d28028e1bea055a8005c385c001705910005c157c001705390005c1574001701810005c1f5c001707090005c11dc0017) (ReplayFast.packedGroup 1 0x2e1c2e000b82488002e0b22000b82af8002e0a72000b82ae8002e0302000b83eb8002e0e12))))
def a20 : List (Nat × Nat) := [(5,0x38811007c83b81800af05202600800300168080030011), (10,0xe206102680ec0600290100074032011), (11,0x8803001760aa04c025411c05002000c005a02000c004401e008), (43,0x3880fd06082800e206f03200b4056010), (44,0x2e803781b00c105f02dc03c018), (60,0xe203040f207103781a80d206403080b8042011), (63,0x5d00e202400c2021), (67,0x7102020fe07e03801820af05001f8050011), (76,0xd005001c00c005a0290100074022008), (82,0x2e887101fa0ee06082bc14007903881a00cc064030813805a02b00f0070030011), (84,0xe203f81fa0c1057828013a099), (85,0x1c407e03e41800a9052026010004001700b4040018), (87,0x5d00e203f019807f03e01c40c202d014808003e011), (115,0x6b107f01c40de064), (116,0xbf20fe05701c40de064), (117,0x9601c409a03c01800b4048011), (122,0xba055507e03300f804c), (127,0xe203fc1ec0e8072036c1780af053027412e084), (129,0x38811007c83bc1800af054829013009503881840800300168080030011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x477001ac150c006b05ad001ac1fa4006b0aff001ac2024006b0851001ac1f1c006b07c3001ac1efc006b07bb001ac1edc006b0da9001ac1ed4006b0f11001ac17dc006b0d05001ac22c4006b0d39001ac2b24006b0a93001ac352c006b0d3f001ac1844006b029d001ac0314006b00a1001ac1f7c006b07dd001ac182c006b0661001ac1994006b0035001bc17ec006f009f001bc04e4006f00c1001bc04ac006f04c1001bc00cc006f0ceb001bc1854006f038d078f400ce10a200338682800ce1356003384d4800ce006e003380198012e1aca004b80258222a014308510050c352c01430d3f0050c2a9c01430d050050c212c0143084d0050c46741c5d009f83f48027e15fe009f84048027e10a2009f869c8027e1592009f85498027e1596009f86a58027e1a0a009f82a18027e0b5a009f83e38027e0f86009f83df8027e0f76009f83db8027e1b52009f83da8027e1e22009f83088027e053a009f82fb8027e0fbe009f83058027e013e00a184cd8028617aa00a18678802860c2a00a1830780286071a00a1822e83c7a013f048f004fc1efc013f07bb004fc1edc013f048d004fc344c013f009d004fc0284013f009f00c3c42fc030f070f00c3c0e14030f06f100c3c1fcc030f07f100c3c0e04030f044100c3c10f4030f047f00c3c0c0c030f0a3b06c2400d60a86003582d6800d60fd20035857f800d6101200358428800d60f8e003583e1800d60f7e003583dd800d60f6e003586d4800d60f6a00358788800d61a0a00358458800d61a7200358564800d6152600358565800d61a9600358262800d60c220035814e800d60cb60035801a8061e0116018782fe8061e030e018b88478062e0316018d82588063617aa018d8678806361096018d834e806360c2a018d8307806360c16018d83f980636070e018d822e806360882134480c3c150c030f05ad00c3c1fa4030f0aff00c3c2024030f085100c3c1f1c030f07c300c3c1efc030f07bb00c3c1edc030f0da900c3c1ed4030f0f1100c3c3414030f08b100c3c02ec030f018700c6c4754031b066503ef4062e1526018b82a18062e0b5a018b83f48062e15fe018b84048062e10a2018b83e38062e0f86018b83df8062e0f76018b83db8062e1b52018b83da8062e1e22018b83088062e053a018b88478062e1986018b85ea8062e19e2018b84258062e1556018b830a8062e0c1e018b83058062e08ba066c80c3c150c030f05ad00c3c1fa4030f0aff00c3c2024030f085100c3c1f1c030f07c300c3c1efc030f07bb00c3c1edc030f0da900c3c1ed4030f0f1100c3c3414030f065b00c3c00d4030f008b00c3c17f4030f08b100c3c352c030f0d3f00c3c2a9c030f0d3900c3c04e4030f00c100c3c02ec030f09ab00c3c29e4030f11d500c3c33ac030f068300c3c1f7c030f060b00c3c1854030f07ff00c3c04ac030f026f00c3c0e1c030f044300c3c13042689008b845c8022e0c9a008b84558022e0cc6008b804e8022e1806008b84458022e0116018784618061e01fa00f280c0c0c640303035100c0c3ef403030fa3038f4043e005a010f870e8043e018212828081c47fc1a8d00bf82f4802fe0a5a00bf82fa802fe215a05888035c0b9400d703290035c0d341241006789118019e0c06006781488181a008b07d90022c1f5c008b07d50022c01ac008b00450033c008c00cf0c850033c019c017f00bf060f404060fae010181748040605ee0e0e8055c0c74015703d1056a4028e147a00a386138028e0ece00a3821e80562002307d70008c12ac002301db0008c215400230cdd0008c32d4002303250008c121c11dd000b84d08002e133e000b80ed8002e03da0ba68003c1644000f055f0003c14e4000f055d0003c0604000f00d90003c1f5c000f07090003c11dc000f0dcf0003c1edc000f07bb0003c203c000f07c50003c1f24000f0f4b0003c2adc000f048f0003c001c001708190005c2534001710d90005c153400170b770005c002c002306ed0008c1594002302950008c0824002300170008c2684002304ab0008c255c0023046f0008c2ff4002309870008c00441615001783ec8005e0fae001781448005e044e001781148005e10b2119e8005c1f640017009d0005c41f4001705910005c157c001705390005c1574001701810005c036400170dcf0005c1edc001707bb0005c203c001707c50005c1f240017089d0005c2bfc001706190005c15840017029f0005c3d2c001712e90005c1f6c001707d70005c3714001705630005c0e440017042b0005c4ad40017000b000bc07ec002f1177000bc21b4002f085b000bc2184002f055b000bc219c002f0649000bc1ab4002f0441000bc089c002f0267000bc45d4002f058f000bc2d24002f0a45000bc1514002f0557000bc2c1c0ab1000b83ec8002e013a000b883e8002e0b22000b82af8002e0a72000b82ae8002e0302000b806c8002e1b9e000b83db8002e0f76000b84078002e0f8a000b83e48002e113a000b857f8002e1e96000b89748002e0dda000b895a8002e0ac6000b80fd8002e199e000b84cf8002e1616000b8113837b2000f05910003c157c000f05390003c1574000f01810003c0364000f07d70003c1c24000f0ab70003c1ef4000f0f4b0003c123c000f0dcf0003c4ba4000f08ad0003c1f6c000f000b0003c12c4000f00a30003c2054000f0ea90003c32a4000f055b0003c1094000f02510003c0bac000f0e050003c3714000f05650003c3a0c000f02950003c4804000f05590003c106c000f00170003c001c015705570055c103c0157039504a94005e0fb60017838a8005e0b22001782af8005e0a72001782ae8005e03020017806c8005e0fb2001785fe8005e245e0017800b802ae0a8a00ab81bc802ae07ea101e8051c16440147055f0051c03640147000b0051c1244014705390051c1574014707d70051c1c2401470dcf0051c1edc014707bb0051c203c014707c50051c1f240147089d0051c2bfc014708ad0051c1f6c014701030051c3a0c01470dc50051c4ad40155) (ReplayFast.packedGroup 3 0x4b804b8012e0066004b86758012e0c2a004b802580286013e00a182fd8028619da1162804fc0e341e3d004b82608012e08b2004b80958012e0cce06128010c3b04004309970010c1264004300210025c2d04009706090025c05fc0097060f0025c10640097035306ac400de00e2003782a1800de0b5a003783f4800de15fe00378404800de10a2003783e3800de0f86003783df800de0f76003783db800de1b52003783da800de1e2200378682800de1162003786a5800de1a7e00378553800de09860037805e800de01820037805d800de018600378019800de109a003783ef800de0fba00378914800de019a003782e3800de000600378760800de132e00378010800de22ce0b40801ac01c4006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4383f48010e15fe004384048010e10a2004383e38010e0f86004383df8010e0f76004382488010e0906004386f48010e006a004385568010e2452004382e38010e019a004383308010e1552004382a18010e0b5a004383db8010e1b52004383da8010e1e22004386a58010e1a720043869f8010e0046004380388010e025a004380218012e00c6) (ReplayFast.packedGroup 0 0x10e0fbe))))
def a21 : List (Nat × Nat) := [(3,0x7102200f906002901300400168080030011), (5,0xd6217004001e40e206e032014006002d), (8,0x1d58e061c407202e01600a904001fc0f2071034819005e02d), (11,0x6b10e205c410007f03880c005e02d), (16,0xd5c1c508803fc1f00e0067830415a07803000c005e029010004401c008), (25,0xdd85540e284780bc03e010007c03200e), (26,0x7141f00e005701e00c003e016807c032011), (27,0xe284bc1f00e005681e00c003e017807c032011), (33,0xe284441f00e006081e00c004e017807c032011), (34,0x1c4037017006002f00f807402200c), (51,0x3e01e00e006002040fe060), (53,0x78839c1c80be05b82bc154091), (69,0xaa81c501f00ec07003701800bc05a02000f8058022004), (79,0x4001fe0e406a033c1820b7), (81,0x1fa0f1073038419a0bb), (85,0x3f41c20de06b8340132091), (95,0x3880f007002b815809c04801c00c001f), (128,0x7101bc0d706782bc13e09a), (129,0x7102000e00608278138098), (135,0x2aa01c80dc06402f013c07c03701800bc05a02000f8064024004), (192,0xe406a033c18a0c10568274122084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b30079c0d4c01e703550079c3aa401e710e3040a403c60db600f1838c803c607aa00f182f3803c60e6e00f18398825e2011b07bb0046c1efc011b07c30046c1f1c011b081b0046c1934011b008d0078c03c401e700f300e3c08ec038f023500e3c11ec038f080700e3c1fa4038f03d309654041e16ae0107853a8041e0f76010783df8041e1a7a010783e18041e0f8e010784288041e10120107884a8041e053e010786f98041e1a660107803b8041e1ba6010785858041e09220107857f8041e1a06010786908041e0ff6010786958041e154a0107836d8041e0e32010780908041e023e0107808e8041e0236010782428041e1dca010783e08041e071a010781c38041e1036010784068041e0386010783268041e01fa010780888041e014e010788dc8041e011a010780788041e01e60107811d8041e046a0107823d8041e100e010783f48041e07a612ca8053c1934014f118f0053c029c020f07d10083c02f4020f010700e3c11fc038f025d00e3c25e4038f03e50548407161bb201c5803b8372a0387059d00e1c374c20a5002d855f800b6005a09ac80e0c1664038300770284406de0e3e01b7844d806de0d7e070080d9c1c6c0367046500d9c476c0367093500d9c105c02b10145853d80516028a01b3811882e9a032b07a700cac2e04032b0195057a406be024a01af808f806be023a01af808d806be113a01af857f806be118e01af86bb806be096601af8235806be055a01af8232806be08ce01af85ab806be036601af83e8806be0fd201af8353806be035e01b785d3806de046201b784d7806de051601b78146806de200e01b7853d806de18ba01b7857a806de038a01b7812982a02035f01b300d7c1a6c035f069f00d7c3004035f028d05be406960e7201a5839d806961a4e01a586a080696084e096480d0c23a40343073d00d0c1d3c034303b700d0c1b541071019f84368067e03d20e7480cec29d423690199832f806660782019981e580666078a019981e6806660fda01998558806660f920199855980666113a019985d88066615fe01998105806660fd2019981518066603d20e7480cbc4834032f03cb00cbc48c4032f0f3904874034e0f7a00d380698065e237e0197895f83a4a01a704030069c4ab401a708170069c034c1029018d81be820320287089500a1c0aec248d013f8262804fe0986013f8721804fe027e057e809ec1314027b04c3009ec04f40287014302bf4061e07860187875b8061e07fa0187822d8061e1216018781d88061e14e6018782628061e1ad2018780b48061e09ba018780c3806360e4a018d8214806361d72018d8916806360e86018d844d806360e3e018d8357806360d62018d835d80636106e018d80c580636142e018d8573806361bde018d8495806360df2096680c5c1c3414590187822d8061e0786018782628061e1ad2018781168061e1302018787118061e141a018785058061e0d5e018783868061e0f3a071e80bfc23dc02ff073300bfc08b402ff042904b9405a607b204e68077c19c401df0af50077c19dc01df06790077405960622016581df8059612e20165858e8059607c2026480b0c35a402c3071f00b0c0fb40f51015f81508057e08c2015f882381b7202bb028f00aec10e402bb0429049d404a60ec601298150804a608c2012984c181b72022b07d5008ac1f64022b011508e8403260ca200c98327804a2000700030064c0324132d015b81c48056e124a015b83cc8056e0ec208da80aac227402ab07c700aac128c02ab0d5d009c4054e0716015388208054e142608f880a7c1c0c029f038500a7c1bc424650117838b8045e0e060117838f8045e1412011783a48045e0e96011787398045e23b2011783c38045e091a0117824a8045e101a0117808b84872029b0ecb00a6c34a4029b07d1058b402760f82009d83de802761556009d854a802760f76009d840d80276013a014d81b4805360de2080c80a5c1c2c0297072500a5c1c840297092b00a5c1c7c0297108300a5c0cbc23b1014981d6805260582092a809cc0ee41009012d8262804b60986012d835f804b60d7a012d81cd804b6140e07008015c0e3c005702e50015c241c00570e6f0015c2424005707990015c1d740057075100ac4009e004e002b80158222a02570b910095c2e4c02570da708d64048e242e0123891483a4a023302e502c1404261bb2010983db804260f76010983df80426098a01098261804261a06010981cb804260732010985ab8042602ca010980b481472019b07df0066c056c0fc100c5818b803161b1a00c5816680316071608fa8060c1a84018306a50412402f611560108805dc18cc01770241005dc08fc01770989005dc34741c4900a181e480286079e0ad4804bc0f24012f03d90485401c604d208d88031c048c00c7011904d74012e118e004b84048012e02ba004b80af8012e02a6004b80aa8012e1aca004b80a582b0a008707e90021c2bfc008708090021c214400870ac90021c00dc00870d3f0021c2f4c008705430021c16b4008707c70021c1f0c008707bf0021c1eec008707b70021c36a4008707b50021c3c4400870d050021c18440087029d0021c2c6c00870d4d0021c38bc008701610021c057c0087015d0021c00d40087088b0021c054c008701550021c35940087014b0534400de041a00378107829a2006b0ac9001ac057c006b015d001ac0534006b0149001ac2b0c006b014f05a04008e1096002388428008e02be002384e88008e02ba002383188008e0c52088a8010c150c004305ad0010c1fa400430aff0010c2024004308510010c1f1c004307c30010c1efc004307bb0010c1edc00430da90010c1ed400430f110010c34e400430ac90010c2a4c004307cd0010c3414004306110010c0a74004300230010c1244004300710010c120c004307df0010c2aa400430de90010c0334004300350010c2ab4004300370010c48a4004305c70010c000c004300430010c265c004300210025c429c00970bd50025c266c00970d610025c18ac1115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d8681802361a42008d83fd802361c2a008d869580236154a008d8385802360db6008d838c802360242008d809280236023a008d808d80236090a008d8262802361dca008d8406802360386008d8114802360186008d807e802360222008d80468029e237200a7866e8029e014e00f382cd803ce086200f38078803ce0fd200f388d5803ce1c9a00f38156803ce052e00f3847f803ce1da200f38191803ce05e60e2c8046c12fc011b0aff0046c231c011b029f0046c29d4011b07b70046c1eec011b07bf0046c3854011b0d030046c3484011b01210046c0494011b011f0046c046c011b04850046c3b94011b07c10046c1ef4011b008d0079c03c401e707e90079c46ac01e70e4d0079c0ab401e7) (ReplayFast.packedGroup 2 0x46c1bc4011b06db0046c34bc011b022d0046c43d4011b030501bf401de0f6e00778083801de097e0077853a801de0f76007783df801de16ae0077869d801de1a7a007783e1801de0f8e00778428801de10120077884a801de053e007786f9801de1a660077803b802361ba6008d8585802360922008d857f80236118e))))
def a22 : List (Nat × Nat) := [(1,0x8800bc05202000c804401c00c), (16,0x7141f00e006081e00c004e017807c032011), (17,0x1d00e2e5540a704b819c07f02f014009e03e01800bc01c004), (19,0x554027807c01e004), (21,0x10007883901a00c105802bc13e08e), (22,0x1abc23c0e006a015009e03e017807c034016), (26,0x740357071429c0e006701b80c005e028013c01c007), (27,0x7c03800fe07803781900c004f), (33,0xe283e01c00ce03f81e00c004f0180080032011), (37,0x7400e285381c00ce03701900c005e028013c01c00b), (49,0xbf03040fe0760370178082031), (56,0x1fa0fa07c83841ac0c1), (59,0xba20ff070030417409e04e82640c004f02080bc042011), (70,0x7f835017c0bc05d82e016e0a004e8264074036), (75,0x4001f20f107083781920a0), (78,0x19781ec0be05c02b01500a601b00bc056028), (80,0x3f41e20e106f035c1920a0), (93,0x15502f205c02c01140780380100074032011), (94,0xe284e807c03c01d80c805401a), (96,0x23a07301e00e0048014), (98,0x1c20c105b827c12c08e), (100,0x50018004101f00c004a020), (102,0xe2814408000f), (105,0x18d8ba21c40580244082031), (119,0xd6213605b01680b204501f00e006e032), (120,0x38a0ff07c83901a80c105b828013a099), (132,0x7141c00d5048014409e010), (138,0x6b10e201f00e003f), (139,0xcbc6352e803501980c8062830416e0b0056827013008403f80f003e00c), (140,0x78839017c0b705802bc11c084), (145,0x18d8ba20c10570240082031), (148,0x3f41f20f1072033c19a0bb), (149,0x6b12e91554120010), (150,0xe283f01f00d405e02e0164085), (156,0x3581a1c1bc0d0065031811c04e), (158,0x38a0cc06402700aa01c), (159,0x38a0cc0640270038005), (161,0xe406a034019e0c50548280122089), (162,0xd6217806282000fe079035015408a038), (164,0x7e03741b40d4062824411a08b), (165,0x1f80dd06b83301900c506082f016c09904a0230116084), (166,0x1abc2f00fc04001e40d4068033016008a038), (167,0xd006082ec16e0b0050024410e036), (169,0xc105d02dc14009f04e025811c08a), (170,0x70234383401940c6047017c0a801f), (173,0xc105d02dc1600af056029811c08a), (174,0x10007f83f41f20ee075835c1a80cf), (175,0x3f41f20f1072036c19e0cd), (176,0x4001fe0e4070837819e0c8062828013a084), (178,0x8003e41e20e106f033c13e09d), (180,0x4001f20e106a033c1920a0), (191,0x3fc1f20de06e83601a80c6050027c12c08e), (195,0x7f83e41c20d8067828013c097), (197,0x1f20d80628280132085), (198,0x32f18d41f40bc05902a813403a), (202,0xd6217c04001fc0fa07a03c81840ac03c), (203,0x7083241600ad0500264122088), (204,0x32e83e01c20d1048812008203001780a404c024), (206,0x1c40a00200082030), (207,0x75638182000f2071032013407003001780a404c024), (208,0xf807703a41c80da068033c1980c8054023811a04e), (210,0x3c41ca0d006703141600ae), (215,0x1ac42020f106081b80c804f0228104056021), (217,0x3f41f40f4078839818a0c1), (219,0xf407203501980c806282f01700b2), (224,0x7002b813c090030010405c021), (225,0x75638184b81c00ba057027810806e032018009e03e01800bc03c004), (226,0x5d004f0240082021)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x66f0058c03ec016301f10058c26ec016302270058c02c4023b08a5008ec3144023b0b6d008ec3934023b0819008ec1224023b034b008ec0b94124500fb83e1803ee0f8e00fb884a803ee053e00fb8428803ee101200fb88dc803ee117e00fb8451803ee046a00fb807d80476048a11868088c205c022302010088c2bac0223026708624041e0976010782508041e038a010787728041e0f82010783de8041e0f72010787478041e0e16010788178041e0db60107838c8041e00f6010780908041e024a0107808e8041e090a0107853a8041e098a0107844e8041e16ae0107857f8041e07de010783e88041e01fa0107838f8041e1af20107839d8041e094e010786988041e1422010783f48041e08be010789108041e15020107847f8041e2122010781aa8041e04e6010782588041e0932010780058393201fb089d007ec2bfc01fb07d1007ec237c01fb046f007ec3b9401fb07c1007ec1ef401fb0a75007ec131401fb0a31007ec338c01fb03a5007ec205401fb07e9007ec242c01fb1107007ec11ac176100f38516803ce0e5e104a8061c1c2c018706db0061c1c64018704c50061c22e4018700a70061c1aec01870a770061c3a34018702f301164029e0de200a781c28029e0e1600a7836d8029e014e00c381818030e060a00c3877c8030e045a00c381788030e1c3203668053c1b6c014f070b0053c1c64014f06f10053c4764014f03850053c259c014f03810053c38b4014f06d30053c0bbc1df1) (ReplayFast.packedGroup 1 0x58c046c01630a750058c0444016307d10058c3b34016310950058c202401630a910058c0a7c0163))
def a23 : List (Nat × Nat) := [(83,0x35018a0c105d82dc14009d04c8210074036), (88,0x3b59bb4db26af32e98d8bf45f92e883901b40c105b02b01540a804e826813208e04001e40c806002e013c09a04101e00dc06002d01480900420160060028010004), (97,0x1c506a03041760b7050027413203a), (121,0x6282e016c0a004f026412e085), (125,0x32e87141c80e005b02000f206a032018007c03701800b40520160090028010004), (126,0x1ac4ba20fc07083781b00cc064830414009d04c810405a00c), (131,0x1ac41f60f606f03741b40d806a03301820be05d827812008402080b404200c), (136,0x2fd17441580a803e81e40b804d02080f006000c)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2509 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2509 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2509 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2509 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2509 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2509 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2509 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2509 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2509 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2509 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2509 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2509 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2509 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2509 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2509 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2509 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2509 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2509 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2509 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2509 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2509 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2509 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2509 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2509 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2509 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2509 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2509 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2509 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2509 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2509 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2509 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2509 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2509 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2509 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2509 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2509 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2509 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2509 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2509 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2509 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2509 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2509 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2509 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2509 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2509 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2509 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2509 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2509 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2509 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2509 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2509 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2509 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2509 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2509 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2509 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2509 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2509 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2509 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2509 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2509 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2509 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2509 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2509 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2509 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2509 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2509 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2509 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2509 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2509 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2509 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2509 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2509 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2509 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2509 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2509 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2509 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2509 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2509 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2509 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2509 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2509 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2509 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2509 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2509 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2509 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2509 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2509 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2509 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2509 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2509 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2509 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2509 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2509 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2509 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2509 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2509 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2509 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2509 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2509 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2509 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2509 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2509 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2509 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2509 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2509 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2509 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2509 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2509 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2509 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2509 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2509 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2509 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2509 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2509 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2509 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2509 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2509 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2509 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2509 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2509 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2509 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2509 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2509 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2509 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2509 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2509 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2509 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2509 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2509 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2509 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2509 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2509 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2509 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2509 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2509 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2509 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2509 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2509 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2509 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2509 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2509 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2509 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2509 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2509 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2509 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2509 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2509 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2509 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 11, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2509 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9483) : outRef i%2≠0 → outRef i/2<2509 ∧ newAt (outRef i/2)=i := by
  by_cases he0_74 : i<4736
  · by_cases he0_37 : i<2368
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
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
        · by_cases he27_32 : i<2048
          · by_cases he27_29 : i<1856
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
    · by_cases he37_55 : i<3520
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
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
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · by_cases he44_45 : i<2880
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
        · by_cases he46_50 : i<3200
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · by_cases he53_54 : i<3456
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
      · by_cases he55_64 : i<4096
        · by_cases he55_59 : i<3776
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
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
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
            · by_cases he61_62 : i<3968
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
        · by_cases he64_69 : i<4416
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · by_cases he72_73 : i<4672
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
  · by_cases he74_111 : i<7104
    · by_cases he74_92 : i<5888
      · by_cases he74_83 : i<5312
        · by_cases he74_78 : i<4992
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
        · by_cases he83_87 : i<5568
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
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
      · by_cases he92_101 : i<6464
        · by_cases he92_96 : i<6144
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
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
        · by_cases he101_106 : i<6784
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
    · by_cases he111_130 : i<8320
      · by_cases he111_120 : i<7680
        · by_cases he111_115 : i<7360
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
        · by_cases he120_125 : i<8000
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
          · by_cases he125_127 : i<8128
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
      · by_cases he130_139 : i<8896
        · by_cases he130_134 : i<8576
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
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
        · by_cases he139_144 : i<9216
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9483 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9483 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9483 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9483 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9483 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9483 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9483 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9483 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9483 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9483 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9483 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9483 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9483 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9483 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9483 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9483 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9483 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9483 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9483 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9483 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9483 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9483 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9483 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9483 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9483 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9483 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9483 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9483 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9483 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9483 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9483 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<9483 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<9483 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<9483 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<9483 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<9483 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<9483 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<9483 → wantedMask (newAt (2368+i.val))=get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<9483 → wantedMask (newAt (2432+i.val))=get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 13, newAt (2496+i.val)<9483 → wantedMask (newAt (2496+i.val))=get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2509) : newAt i<9483 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases he3_4 : i<256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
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
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
