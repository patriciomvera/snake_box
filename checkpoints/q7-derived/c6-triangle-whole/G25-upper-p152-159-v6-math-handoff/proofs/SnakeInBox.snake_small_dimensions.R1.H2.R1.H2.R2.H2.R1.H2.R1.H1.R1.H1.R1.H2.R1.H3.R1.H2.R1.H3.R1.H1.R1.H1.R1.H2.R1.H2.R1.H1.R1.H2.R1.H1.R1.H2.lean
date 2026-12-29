import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xb518790b4d87661d4142620013d61e9878a21e880a1da86ba17283ba09e81139355bc5b013544d6d5262e591d02e9c942416c95a2632859a09280ea0de80d47bc3590d5d1e8a08908607401ce41e81cd41e6820a02897c067031b0fec3fa0c4830c0c2c2c80ae42b40acc18d062c18a else (if page < 2 then 0x59b567a59b167e6b4e8d8a256817558956c6aad56155ba894a20e860a0ae8164e393904e4938d4e3d2ac65619566e4d1ad46b11bc63e91b8a24e882a0aa8156a9dacd33e0d0333dd94e33d8d016b259492d60b6b2d5d8f063b87db1f287c91f347cc651041a1065881106187e61f6890 else 0x612185361558578d3e3408d1e34a58822a153c550a53ee1d8853a46384624cc84c250891424c07cfe3fd8cca0d688b62c38cc204d81261cf810a043873a29d7cadf2a8a55f27864e1d67841e0f87261c8783203f813203880ddea6a346897a21a87da1ce82ea065af16ec6896a216818)) else (if page < 5 then (if page < 4 then 0x9a56699949a7bd93de4829eea30c8c7271a9c6226e89d66e79b9271285a66e09ca59a566b59aa9b1e6c99be5fcb9acdfca9ac66b07f266af9aba6f47d2df4a9be9f479bda6f57b0e6aa9aa5ec29a8e6c078bde2e9b2a6c478ae6c1624636b6125854611585661198516161847614985a else 0x189c60d182c60a17e45f817dc5e817805dc176c5da17645c61664582158a69f61b1c277085c0f6fd9bf26f79bb56e65b806d95b3c6be1ae06b51ac1696195963f18af5d216d6525939c4af920046f909640d8e193410bdd2dc099e1f8855410782db07701489a3a68f9a4e6909a52691) else (if page < 6 then 0x31bcc633188c613180c543148c50313cc4e310cc4230e0c343070c18305cc163054a7929c4a6929a0a672998a65298ca592960a552950a3f28f4a31288ca222834a082814a0427d89b7000486b219c846211481b194464b1910642190063c18ec63a18e463718d863418c863018a4628 else 0x4bd52f44b712cd499d25f4975259495d2564951249491523448a520e4499125448d120447911d4465118445d1164455114444d111444110f443510b441d10344050ff43c90f143bd0ed43910e143810cc43290c942b0fba3e6cf903dd4c883208c813200c7e31e0c7731d8c7531ccc71))) else (if page < 10 then (if page < 8 then 0x64ad92a64a592763558d3633d8cd632d8c663158c4630d8c263058bb62dd5ff57dd5ef57b55ec57ad5ea57a55e657955e257855df57754d653514d353354cc532d4ca53214c5530d4c253054be52f54bc52ed49e527549c526d31b4c613144c3d30e4c3530c4c2d3074bfd2fa4be12f7 else (if page < 9 then 0x2f6cbda6b38bd96b31ac8267499c266daa362158846a980dc5b1ccf04a8d6375708b4c466152240d49095b5490f40bc90e40b95ba40b5492523d0213dc0f6f24008fe20888150c8831e0c38309069019e040c0f8a451b166c31b0a65e197565cd97265a5968659d966659593864c992f else 0x8aaa6fc9e061e587861e39da9d3598f62ff93525f2977a25c91b258a86221a68f8619c8f725da95d619e8f6e57395b9f447cbdf2c7c4df077c09e147845dea7795d9275d1d58752ddee7531d3e6fb94946f95be247fd1fe6e591fd6e51b92424109462b98ac6de5030622d88a3f15b97)) else (if page < 12 then (if page < 11 then 0x64f1bd86e4405905858de7009c085d819d37099c1ca45e912a426908a416904a40e902a406900a3fe8fd00f6251776201d9c866ef9b7e1893b85050276d6fc503e1b19a0d8e5928a70192967009f2a6ff9f1e410904e6d1904a6d09efa7b98f7a6be9af66bc9ef27b19eb62ac8aa66fe else 0x560237285e138318166804a966265a315b62e750d494f44db46e99536d0e90e74f513c32559c8715803733c466b7de19a98fae39c7e1dd6b3ae5bff65893844e54f965c05b8229be90b3d51ef20044f5c003c017005401c545132d49c513258c5b2b69959e83250a866d51ac669f9a7d) else (if page < 13 then 0x13a82120dc823b225823407e1fe37621d9c76e61c28e642417da64fe98de3f77bd1fa66b5628d996263a87e61f59b59e558ad22b59c0e2b67fae017955a39d7a55e4378c9e318e5e550996665b7fd2005713ddda908a424907dc2b9b4a07781da7058efdc6b92bde669e25daa099e915 else 0x53956800d3424f898daf922e427d2d14fd8567437094e5e62439d67179e824e8001e549611dcf8fe64907bb5d1297ba77f7721cde9d461dc393039a33a08b21e8c89489e8ed906dccde0d508ce776c39b054014e5c096ba5ac44d83b78edc3fe83cc09e82760f555b55bdd6f95045412)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1ea23bd69b07a76d2829e62fc7ad10e07ab09d41643f4e91308cc06f1cb59556d0596c95208411de8082696488f6f9e9161d787401cfda5e69b44166ad56705bec32676c5a6a4b599e964f593e49cd13467a9b2a6b1d633545932f6381a6642e5aff87e9a5d5acc3a24c40ba976b6491 else (if page < 16 then 0x47347753f9cfe6596895e559cb270f3876075397da2471f982a39c196f3c64c168620416289c86f291314c8cfd438b52bd22e029319b4e34593c334446d1a209ee37b400956d728d9ac1ce53e17dd8be28bc474209853890cedbd46d084e38fe82a2a43cfd22241b7242346556ca429f else 0x59455aa8f225eb3a2d15a10d03b76a48ce72da938748045034e20e695f49b628e114851a64296836547f3fc96474f953e83b0026b39d8ebd5cb11896d2103c425c1335704ebe765c4374e0a02c1abddcb6d1c27f4d7c44d39dc7811cf40a64a28752251517607207001b207760cc81e3)) else (if page < 19 then (if page < 18 then 0x7650a8c6f59554050db3e8a491d64ff04512e38cc11c0c0749ed80700c4da683978c393981bcd6ae85a3324865626951242a21b1d3258f6d3db9c3b5b4236d584197e6fa65d221391878a3873778d4cf92d89e6a89ed5299b4d04541723792519b669ee0668052961e76bd72b5c9569d else 0x718dcc9834cbfe27b0a7c65fdc9d8225c517261dbb7279dbe204dfde70c1542798d8605bd23f25bc5a6f99cd6f55bbd6295658cfa46c1ec867b50376bed9d565696ce0ae8e5c676ca6d31e525a75ba1f6131d37240404f165f445d05113694aca1871e247dc800d1a892120103e98045) else (if page < 20 then 0x2c04bac231091e468caf30c754ea4694b7799ecba4556c4527e0d3504e287c333cd38b0e097c522bc7835ff2155452d7dd2aee156613c69b0cadb0f70195fa6f156cc322db0e6c4e7ab01887f202743d702a14eb1d44156796517d7fe09637cc5c1b592dbac716df7b0934bff015ce73 else 0x4fd19e708464b66a4056913559e6051a568991dc044c84b607e4c2942d3824782f93e75b4d840869db780a29b6fa431b0186a192d9eb24196da5cc88d4868c69385593ae0baa3b894805bcd3645218e3c38b04301118a8d39e8afc2cf4cc738bd1790288e3538ec73019cc2904d31590))) else (if page < 24 then (if page < 22 then 0x73da7376f827aa8d8a7389d8e5228d7274c9ea4112a46467d2d69f8e583c6811bec6f23ded50908f51cf06506bd2c75192096d3531ad458d4108b2b38d8229667199f669113e61306024b08e7453e20067fdc7cf657093b3881a9905a54fa4ed8b4655a51854ff67068c0a18e4cd5585 else (if page < 23 then 0x67721d18031fe1607e3717f55cdb7f51d5971b9cda54dd35a8b61f3081b93982eb657953ce3587fea67893e0fd651f03697685c917fd8b978e1659d6d345cc88da5b272166db94c59ae6615cef67099b070e519466adc8e72319898e027165929c8d88ce56d74c5d057e7a52994a217f else 0x99d267d631ce4966f47ae6ff077b66759b85531543389dcc473664926575cfc4f7d39d3899e4094c152d85414627669d3c80865ff55121ff69ac32fa3f28fb279d1b60cd44202e2424b77706fe3ced60675fa0394e4cfe47205c734e683d47405d04033514a4e0139e4191c727ff1c7d)) else (if page < 26 then (if page < 25 then 0x5b5dcec6f5d57058109c040322fb8b662da8af550b53d92052c1538c42a0bde11c41dd396d50401ca2884da806c47217db92193525495cc12aa46c5502857659a9c186c7968d6d91d0a6f3985d248067f0bb1a4c2e28e5f67b0b754f110534f243ca0e51d9e6604da8936237a79699a0 else 0x4f313f14b60d3c6c70b522c5171a60c60dc75a99b36585bad5f7a12866ed6cd460925b56fdc9b114d91a02a4b5e6ee969b646d69a4d8d8e15f4d3c567ad9bc99597c21f10708066843d195d7c75f382e21421ffd276982e1a0d607663dee052e8bf54f18a6b13661b219f04a68a2a00a) else (if page < 27 then 0x87476872a5ce725922b36089c8308b442e10b444f0da84503521c242794da049bd743464067b7575f6779dd8885c6259670525f549c1e585c489e84b142dd721dd0e537482d528da956a5958b1fe57cd4f4c65c3969c7e60a59c0351c6f35a658356641ee502786915b1044b27991af else 0x291c29a91ae65a917e66006971b346d01afd11a663116a658d3752cd467e1c3475d4d840ce4d8996d028d1682cc42035cd0c0058214ef727173166359c32334ac508855c609c09522e859b45a5d9927fb58347b846951969cab)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa462918a460e1ca46134d2546918a462918a462918a4629182be83bba462918a461c9d97c47e9394a9189081c583541346860291873600a95c2a9181ee9be64cdd8477131cb75ac53bb1bac6b14f9dd62a461d82026e91866adca42c529183855706a461cfe39a40005b3536066b19a9 else (if page < 2 then 0xa462918a462918a462918a462918a462918a462918a46291897ae91865ee918a462918a462918a46291865ea91865c40d5255e918717e918a4616c7a462918a46193372da9187cc5821a462918a462918181516ca462918a462918a462918a462918662c0a260412c4a461812a460eb0 else 0xa462918a462918a462918a462918a462918a4621ada4629182bbe918a462918a460470a460e1aa462918a462918a462918a462918a4600c9a462918a462918a462918a462918612e918a462918a462918a462918a462918a462918a462918a462918a46092da46115ea462918a462918)) else (if page < 5 then (if page < 4 then 0xa46291855ac0a5a462918a462918a46115ca4613458978e3d7e4937758e69184e6a918a460a81a462918a462918a462918a462918738e918a46291839d2918876a918a462918a4622a4a462918a461cfa5b81ce63954b29a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a46291872c6918a462918a462918a462918a462918a46291856a837fa461130a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918386e918a462419a462918a462918) else (if page < 6 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a460a60a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918))) else (if page < 10 then (if page < 8 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a46194ea462918a462918a462918a462918 else (if page < 9 then 0xa462918a462918a46291826d2918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a4629181a9e918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918)) else (if page < 12 then (if page < 11 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918) else (if page < 13 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa462918a462918a462918a462918a462918a4606c2a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else (if page < 16 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a461534a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918)) else (if page < 19 then (if page < 18 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918) else (if page < 20 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918))) else (if page < 24 then (if page < 22 then 0xa462918a462918a462918a462918a462918a462918a4606b7a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a460a79a462918a462918a462918a462918a462918a462918a462918a462918 else (if page < 23 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a461c86a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a461823a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918)) else (if page < 26 then (if page < 25 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a46028fa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918) else (if page < 27 then 0xa462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918 else 0x2918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918a462918)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x590248114013a40b2049022d10248114013a40a2049022d9028812408b8a0650228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847682119a084468008002080f807803801800830408203f01ce0810407e03d8203f01b80be080fc07602f8203f01d80de740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a6c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005bb80dc04e0179784a65e1199784465a11d968447580ec05e02bec05e02b005f602d015802fb01780b40572908ce701b80bc04fb80bc04e007dc052027003e701780a404f780a404e007dc05e029013c742331d088d701b806402f7804401e007bc02200f005cd00e804401b6807402200d9a02d006802e6804401a00bb402200d005c9014806401324052011004c900c804401348064022009a4032009003c9008802400f48044012007,0xb730b450b170ae90abb0a8d0a5e0a2f0a0009d109a2098c09760960094a0934091e090808f2088e085f0830080207d407a6074206de067a061605b2054e0520050a04f404de04c804b204840457042a03fd03e703b9038c035f0331030402d702c102ab027d0250022301f501c8019a016c013f011100e300b50088005b002d0000) else (if page < 2 then (0xfe07b02d80eff81ec0d603bfa07b02d80eff81f40f603bfe07d03d816ef2171bc8506f2111fe07702b80dff81dc0ce037fe077033815fc81dc0ae037fe07903b80dee2141b884dee2129b88466e2111fe06f03380bff81bc0d602ffe07103780bf881bc0ce02fe206f03580bf881b409a02dfa0710368137881b40d604dfa07103681afc81a4092029e206902480a7c81c40d2029f20710348127c81a40ce029b08506c2137b08466c2111fe06102f815ff81840be05bfa05d0268077e81840ba01dc205d0268077e81840ba04dba05b0268077081740b601dfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049c205902b8127881840a2011e2051024804708144092011e205102680470814409a011e206102881376813408a00dba04d02280376817409a045a204d02280376814409a045ba051026811692141,0xa480a1a09ec09be09900962094c0936092008f208c408960868083a0824080e07f807e207cc079e07700742071406e606b8068a065c062e060005d205a4057605480532051c050604f004c2049404660438040a03dc03ae03800352032402f602c8029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000) else (0xc105f8284083820bf05881070417e0b9020e082fc17a041ff06082fc13f820bf057827f0417e0b704fe082fc17609ffa05f02f01760b204d00eaec1660ab04ddf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806d6e0b3053825fc41820b1048f883041620a9c105882a4123e20c105882b7041620ad048f883041620afc105882bc153820b105782b6ec15a0ab045db82bc1520a7e1060828413f820a104f82470414209f04ce0828413e09dc105f828413fbe0bf04f823f7c13e09b047df827c1360979f04d825c11f4209f04b823e8413e09b04bed82ec13e09bdb04f826c1177609f04d822f6c13e09d04dcf827413608bd904c825c12bae0b704f825f5c13e097043db827c12e087d704f826412f6e09f04c825e7c132097043e882c412208fcf057827c11f9e09f048823ebc13e091047d48264122089bf8586fe141bf84defe12fbf84b6fe119bf8447f81dc0de05ffe07b03b81befa141be84defa111,0xb600b310b020ad30aa40a750a460a1709e809920963090d08b708610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b504860457042803f903ca039b036c033d030e02df02b002810252022301f401c50196016701380122010c00f600e000ca00b4009e00700042002c00160000))) else (if page < 5 then (if page < 4 then (0x8083fc1e20c18083fc1fa0c1ff077833c15ffe0f1077839ff41e20ed056fc83c41d20a9f907883a41cffa0dd0668277f41c20dd04efe83841ba0cdfd06e836c19bc20d90648267841b20d704cf083641ae0c9f10708344193e20e10688337c41a20cf048f0834419e0c9f1077834419fbc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777833c1960c7ef068833c18fde0d1067832f7419a0c5046f6837419a0c5d1066831411bda0d10668317741a20cd062e6832c18a08ded066832c18bba0cd06583174419e0cd065f5833c19608bdb067832c117d60db067832f3c19a0cb045f5833c19a0cbdb0678334197a20c90628227a41a20c9062ec83441920c5c90638314113b20c906383174419e0c9063f3833c18e087d7067831c10fce0d7067831f9c1ae0c9063e7832418e087d7067832418fca0c50428116000c105f02f01700b00504041820a1020c041820b1020e082c4142041808304172041c105c8284083820b90588106020c105e81070417a0a1020e082f416204180830417e041,0xc640c340c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09d009a109720943091408e5088f083907e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf02900261023201db01ab017b014c011c00ed00be008e005f00300000) else (0x3381900900270120021e00ba04801c0074010ce05d024009c03a0086602e812004c01d0043c015c09003800b8021c00ae048018005c010ce057024009c02e0086702b012004e0160043f815009003f00a0021e00a804801c0050010e005402400c00280086702a012004e01400433015009002600a00219c090027008c0219c09c0480138038010ce04c024009c01800867024009c013008714189c50227f81fff40fbf607bf703bfa81d7c40e3de06feb035f3819f940cbc2061df02fee81776c0b7b2059d1028e68137240938e047bf01fde80f6cc0675e02fad016d580aea40534e027a5012cf807e7403b3601b9900ccb805e440231e00f8d006c480261c00f0a0058083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083fc1c20c1,0x93e08f508ac0863081a07d10788073f06f606ad0664061b05d20589054d050404bb047f04690453043e0429041403ff03ea03d503c003ab03960381036c03570342032d0318030302ee02d902c402af029a02850270025b02460231021c020701f201dd01c801b3019e01890174015f014a0135012000f000c00090006000300000)) else (if page < 6 then (0xf006602700e004c00e78032013807002400738019009c03001200399c0c804e013809001ccc064027009804800e7f02e813807e01d0073e017409c03c00e8039e00ba04e01c007401ce005d02700c003a00e6702e813804e01d00738016c09c03000d80399c0b604e013806c01cfe05702700fc02e00e7802b81380700170073f815009c03f00a0039e00a804e01c005001ce005402700c002800e6702a013804e01400733015009c02600a0039f00f004c01e00e0018f007002600e006000c7f033813007e0270063f019c09803e0138031f00ce04c01e009c018f006702600e004e00c7003381300600270063f819809803f0130031e00c804c01c0090018e006402600c004800c67032013004e0240063301900980260120031e00ba04c01c0074018ce05d026009c03a00c6702d813004e01b00633815c09802700b8031980ae04c013005c018fe05402600fc02800c7802a013007001400633815009802700a0031980a804c0130050018ce04c0138046018ce04e026009c01c00c7003380c004e009e702e809c03a009e702d809c036009e702a009c028009e602a0098028009e7026009c018009ff03e012007e03c0043f81e009003f01c0021fc0e004801f80c0010f807002400f00600087803801200700300043f819c09003f0138021f80ce04801f009c010f806702400f004e0086702400e604e0087003381200600270043f819809003f0130021f00cc04801e0098010f006602400e004c0087003301200600260043c01900900380120021c00c80480180090010,0x11d8118f114610fd10b4106b10220fd90f900f470efe0eb50e6c0e230dda0d910d480cff0cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670063405eb05af0573053704fb04bf0483043a03f103a8035f031602cd0284023b01ff01b6016d012400db009200490000) else (0xce06402b809c04801766032015c04c02400bb381740ae02700e805d9c0b6057013806c02efe07802b00fc0700167c038015807803000b3c01c00ac0380180059fc0ce05601f809c02cf806702b00f004e0166702b00e604e01670033815806002700b3e01900ac03c01200599c0c8056013809002cce05d02b009c03a0166702d815804e01b00b33815c0ac02700b8059f80f005401f00e0028f807802a00f00700147f038015007e03000a3e01c00a803c0180051c00a80398180051e00e005401c00c0028fe06702a00fc04e0147e033815007c02700a3e019c0a803c01380519c0a80398138051e00ce05401c009c028e006702a00c004e0147f033015007e02600a3e01980a803c0130051980a80398130051e00cc05401c0098028e006602a00c004c0147f032015007e02400a3c01900a80380120051c00c80540180090028ce06402a009c04801466032015004c02400a3f81740a803f00e8051f80ba05401f0074028f005d02a00e003a0146702e815004e01d00a3e016c0a803c00d80519c0b6054013806c028cc05b02a00980360147002b815006001700a33815c0a802700b8051980ae054013005c028e005602a00c002c0147003380c004e011e702d809c036011e702b809c02e011e702a009c028011fc03c01380780380073f81c009c03f0180039f80e004e01f00c001cf807002700f006000e7803801380700300073f819c09c03f0138039f80ce04e01f009c01cf806702700f004e00e7803381380700270073f819809c03f0130039f00cc04e01e009801c,0x11d8118f114610fd10b4106b10220fd90f900f470f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310bf50bac0b630b1a0ad10a950a4c0a0309ba0971093508ec08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a5045c041303d7039b035f032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0x7f038019807e0300133f01c00cc03e0180099f00e006601e00c004cf007003300e00600267f03c019007e0380123e01e00c803c01c0091fc0e006401f80c0048f807003200f00600247803801900700300123f819c0c803f0138091f80ce06401f009c048f806703200f004e0246703200e604e02478033819007002701238019c0c80300138091fc0cc06401f8098048cc06401cc098048fe07802e80fc07001d7e038017407c03000ebf819c0ba03f0138075f00ce05d01e009c03ace05d01cc09c03af006702e80e004e01d70033817406002700ebf81980ba03f0130075e00cc05d01c009803ae006602e80c004c01d7c032017407802400ebc01900ba03801200759c0c805d013809003acc06402e809804801d7f038016c07e03000dbe01c00b603c018006de00e005b01c00c0036fe06702d80fc04e01b7e033816c07c02700dbe019c0b603c013806d9c0b6039813806dc00ce05b018009c036fe06602d80fc04c01b7c033016c07802600dbc01980b6038013006dc00cc05b0180098036f006402d80e004801b70032016c06002400db381900b6027012006d980c805b0130090036f005d02d80e003a01b7002e816c06001d00db381740b602700e806d980ba05b0130074036fe07002b80fc0600177c038015c07803000bbc01c00ae038018005dfc0ce05701f809c02efc06702b80f804e0177c033815c07802700bb3815c07302700bbc019c0ae038013805dc00ce057018009c02ef006602b80e004c0177c032015c07802400bbc01900ae038012005dc00c8057018009002e,0x11ff11b6116d112410db1092104910000fb70f6e0f250edc0e930e570e0e0dc50d7c0d400cf70cae0c650c1c0be00b970b4e0b050abc0a730a2a09e10998094f090608bd0874082b07e20799075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201b6016d012400db009200490000) else (if page < 9 then (0x7b02d806ef816c037ec0be05bba05b00dfb02e816ef81740b7dc0ae017be05700bd902b805ef81640af740aa045b2055022db02bd100c8054026012008a004fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e405304072037ea0259402bd407be8057d012f2015e404be80e73012fa033ec06e033b40520259c0472808ea806402bd00c80576013b804eb007802f600f005ec01a00bf006802e7007801ee00f003c500680162802400bc58e07fc0fc07001f80f8060fe07803800fc0700307c03c01c00780380183f819c07e039813bf81e00ce03f01c009df80f006701f00e004ef807803380f00700277f038019c07e030013bf01c00ce03e018009df00e006701e00c004ee006701cc0c004ef007003380e00600277f03e019807e03c0133f81e00cc03f01c0099f00f006601e00e004c,0x9cb09aa0989096809470926090508e408c308a208810860083f082b07d407b3079207710750072f070e06ed06cc06b806a50691067e066b065806450632061f060c05ec05cc05b905a605850566055405420522050304e404c604a6048704660445042d03e4039b0352031602cd0284023b01f201a90160012400db009200490000) else (0xdd06d826f741b60cbdf06e836fdc1ae097d7063825f641ae097db06bf203501980c80628213f41820bdc105e82770417a0adc105e82efe41820b9c105c8267041720a9c105c82dfd01780b80590290129ea095f5052d28256e414b7a0b9f5059d98256cc14b7a0b3bb05b82cf2c15608bcb04d822eac13608b9b047822f2c11a08b9b046822f1c12e087a704b821f1c11208797044821f1414a085c504a82171411a085c504482162c10f1608587042fd03c81d7980cfd81cfb81cfd81ac057bc0d602bf606f035ed03580afd81b40d7bc0da06bce047013f7033809fb819c08fa40ce047ee069033e502280976819408ba40ca045d6023e606b,0x7d007ae078c076a07480726070406ef06a6068406620640061e05fc05da05b80596054d05380523050e04f904e404cf04ba04a50490046e044c042a040803e603c403a20380035e033c031a02f802d602b40292027d026802530232021e020a01f601d501b40193017201510130010f00ee00cd00ac008b006a0049002800140000))) else (if page < 12 then (if page < 11 then (0xd606870660133ab1d041e0070eac72d07501aaaa022810800a0025540450218014006d1065d0640123b483f01f007c03c76b07c01e38a04e02071418004eed60fe03f76b07e01f39f1c5f8a1bb7581a27571a1f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060024001c20c105f02f0160099e606b032018e086ee05f02c015e0a60477141ca0cde28394193c50668327d01820bb05b82901296004001840bc05c02800825c06e01f00c005e02a0137803201820a1038012003c018bf02000fe07a03b017807d7004001c40d806802800c37817c0a004f826812dc20de06e03601a00c1e28134093d60cb055fd83ac197de0eb055f783ac197f60ef075f683ac197de0ed075f3831c14fee0e7053fb839c18fde0e7053f7839c18fee0ef073f783a41cfca0c5052fa839418bda0e5062f4839418bd60e7eb072f38397ec1b609bdb065826fec1b60cb,0xaa40a720a400a0e09cf0990095e091f08fa08d708b4088f086a0852083a0822080a07f207da07c207aa0792077a0762074a070b06b40678062f060c05e905c6057d052604cf046c041503be0375032c030902e702c502a30281025f023d021b01f901d701b501930171014f012d010b00e900c700a50090007b0066004400220000) else (0x71416e037fd07083781b80d006082835c18e0b80500264129d00dda071037819005f6c09001b0043f41f40f106e0334183d58e0617007202000e206e028012408202d8003f41f40f40668314179c505d80eef008003e81e40ec06801c4e817407a01f00ec05401ae283301900ae05400b80510007883b81ca0c50584b807c03701800bc05402900775638183900f206a03480a78a065026f4037681a80cc064e046b1f107203501a20cf06282125c06e01f00dc06002f01500a6d30270039820bd050813b3013809004682281095500140060024e01e80763006102480e0032014008ee02f014009d04d0233b81bc0cf066831811c04ecf05f02c015e0aa0537883841bc0dc06c0282f01600ad0550290119a00c50580280122085b002000c205e02e012408a020ed610106081f00f1c00ce03501980c806002775638181c40de064017f5638b83940e206f017cb80dc03e01800bc0477e04001fc0e606e01f75638183900f207103501a7901c009803501980c806000c6ec357f803901a80d20660320120050022ea06d033019608ae406a033019004401200500180090f03901a80cc0640117202d01580a8022009002800c0048d808802400a00300121e022009002800c004a2808802400a00300131b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e587030720193811b641b405adb46b106a01536c1abc1a8054,0x1157113410de10951049101a0fd10f440eed0eca0e730e1c0dc50d7b0d170cbe0c9b0c5c0c440bee0b8a0b650b360aed0abb0a9a0a4309fa09a4095b091208c90880081c07dd0787073b06ef06a5065b0602059f0587051804dc046d042303b4036a032002d602a402720240020e01dc01aa015e012c00fa00c80096006400320000)) else (if page < 13 then (0x4b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111002800c00400110060023b419a0c5058028012208ec505e028013a09a042e282f01600ad05502173815c090047822810dec0de06c035c18c0968003841bc0dc068028230058010006402c008dc05e028013a0940467f03c01de0ea07302ba000fd07a03b01b80bcf607703a01ce0c60536502a813408e046022fb01b80d006683281197c04001f40f406c02e7d03781b80db065026bfc1f40f6077037817d0007e83e81e80ec05e7c03801b20d606a0263e01b20d606a0320131f00e006c83581a80c8b8050026412c0940447003741b40d40660273f01ba0da06a0330139f80e006e83681a80ccfc07003741a80cc04e6f02f813e09a04b023af81600af055029811d0007883b81d80e80584001c20de06e0360141d00d8068032418c088d0058028012208e04468028012208e0460222c014009104702301110007083781b00d00504001e20ee07403401610007f83d81dc0de05f4001fe0fa077037817dbc0be050027c12c08ede05f028013e09a0476402a013009004482131814c096047022010ff00f007483901900a8f807803a41cc0e40547803a41cc0e406402a2a01300900448218109e00e006883381980c8f007003441980c804878034419c0cc0640243f01e00ed0750390199d80bc05802b41540a4cc056027012008d0427803b41d40e406602b36018209d04c8222000fd07d03b01b9c506482163007502c0080032008e80703,0x124b11f4119d114610ef109810410fea0f940f4b0f020eb90e700e260ddc0d930d4a0d000cb70c6e0c250bdb0b920b490aff0ab60a6d0a2409db09920949090008b7086e082507db0791074806ff06b6066d062305d9058f054504fc04b3046a042103d8038f034602fd02b4026b022201d90190014700fe00c20085006200180000) else (0x5f02e01640ae054029c12c08601b76b06f036c19a0ca04d01fc0f603ba080ec06002d01000740171803c818408201d00c8022000e106f03401920c104cfc03800f006a03301900c11c02680f004001d00d00525003701800b40520260045e00fe079038812406e01994012407003001480980497804001e40ec07402480e220049018008002200e0064001e20e50678314161b00c1050026412c088cc06402d81500360145f00fe07d03c8170077ce0b805802a41480888c016008201d00c8023781820b704f826411d8209f04c8258128088fe07c03dc1ac0b6b605702a014e086e605b02b81500a7ea05d02b81580abea05d02b815608ae405602a014a084fe07e03ec1d40bafe07e03ec1d40dad605b026012e086d404e026012a084fc07c03d41c80d4c8063829c12f0007f03d01b80bc04101f00f00700300104001f40c205e028008003a0140064e817407f02d80f807603200ec600d204902280e004001900a5000fe06102080f006e030008c60092038010006402c014cd06583141780a004e826ac008003081700ae0500104b808203701780a802200796013407602f01680a403b2e03700f806002f013002e3807b02d80f004001d00a67832414c096047022010f1c03e818404001d00a00321c04e017007801e00a00343809c01e008003c014006bf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840b805802800825806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065e010007903b01d00d0038bf02000fe076037017807d7e04001fc0f406e02f00fae008003881b80d00500185c010007103701b00a0030,0x14a7143713c4136d131612bf1269121211bb1164110d10b6105f10150fcc0f830f390ef00ea60e5d0e140dd80d9c0d600d240ce80cac0c700c340bf80bbc0b800b510ac70a5709f3098f092b08d4087e082707d00779072206cb0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x5c0100071037019c092030008e682f01600ad0550293811abc0fe06102f8153ab1c0c2e008003e81c40dc06402480c0023d58e0607f03881bc0c9550032011005002758197438a04c0245c010007d03881b809a030008d54088014009a030010006402200eb802000fe07103581340600119400e00600290118022aa013402200d003740376808f9f1bb6300380100064026008eac7032aa04b80dc06401f00c005e0290070012aa04400a004d01780a4040011eac70303e81b40cc04ded46af03501980c9f80ce03e01a80cc0640277c83c41dc0e8070833c1613605b00f8070037013004e500770338124060029008d54017804401e004d5e0e003001680ac054e046af009f0235781cfb51c0e5006802480c0052026008d8010007f030815c092020008d8010006102f015c092020008eb102d01580a9ac40fe06102f8152f808003e81d009a04501e0037811abc0f206102d0166f808003f81f40d805c01ddf810007f039817807d1c01e008003a01a00a0044017ab838a085d620d702d01531b02d815c036017689067013b448330099ab819804cbf00ac0165f805400a357033809db6c1c0060db60da02d65c05d00eb1a02d806d8d015c02ed0c0c80246b106b03500ac054bf40ac05400b0051c581c80e00320183e01c00db06c8263811abc0b405602a5f010007d03d01e40b803c8e00f004001d00d0064019ac019c0ae02700bb8a13a03d00f807803b01b806b8a0cd042e582b81580ab,0x10df107b10320fe60f590f0d0ece0e8f0e2b0db80d540d0a0ccb0ca60c8e0c440baa0b440af80ab90a630a0d09b6095f092008d408af088a0872081b07b70753072106e2067e063205db0591052d050804d604970472044d0428040303de03b90394036f034a0325030002db029c025d021e01e201a3014c00f500b60052002f0000) else (if page < 16 then (0x12e03f819c06e03001780aa5006802480dc05e029008ca00d003701800bc05202494012406e03001780a40497e03f81f40dc05e02080ef8a13603b010407603700b5e010007f03c81d00b003794019c09203001480900332c036010405e02d0120032000e206e02480a404c011bb050027c13a08c042de00fa07903b01600831802c010403a01900b7583341760b005682323805c0208074034019e7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204e0240038010c905b827c13a099ba4098048006002174813809800e00639f83f01e007c03855507f02a00fc028e820f005701c005dc0c047e40e206c030814008203e01e00a4041d58e5a17c07f83ec17608003e81d005b0007f02e010406e0300100074034014bc04a010007903b01a006002900440010407c0380168074034014008dd02000f404101d80dc06002a0105f810007f03e81d80dc03e01dcb807c03b01800bc04c011005f2038015006a03301900c0028b802000e206e02801240820299401e409203001480900110007083781b00cd06282825807103580ec06002d0125e010007f03c81d00d0037d806402e01500a004c8250120084e706f034019e0ca047013a8007d038810407c0380100046e008003881b80d804902280c37018209d04c8233381820bf04e013805c01e00e4001c20c105f02e016009db002000c205e02c01240400118c01840aa0380100064011d00dda07f037819005f1c01d80b404001d00c802f5883c00e1ac40d40660324b80e206e01f00dc05e0290076382b81500a7aa802900c8028013d5cd63ac4047ac4027d58e0607d03881b40cd8d8ba20ae05400dc04f5f8120010d620e00305540148044014009,0x1389133212db1284122d11d6117f112810d1107a10240fdb0f910f470efe0eb40e750e360df70db80d7c0d3d0cfe0cbf0c800c410c290bad0b2d0ab00a3f09cf095f08fb0897083407d00779072206cb0674060405ae054a04e604aa044703f0038c033502e90292026d023b01d701a8016901510139012100d500890064003f0000) else (0x31b02d815c04101f80eef008003e81e40d005801c68833418a0bc05802b4149fc0fb07783681757e02800f106082c410004101f00e00412c028813408a03c01800b405310038814005202000c804401d1c02e008003a01a0066b032e87140ab40040018408203e01c00c003bac40f205a02c80674383380fe06f03200bf2e02e815c0ac015eb109701ec0ee06e03200f806002f0076b103f81bc0c802fb882000f206802c010407c0300106360b8030415c08c04001c40dc068028010758071410a065d621c507f83c41c20d80648282740ba03781ac07c03c01d80ca30058024810403a019008c001c40dc06802c01400920460180022000c105f02e015a09f048cd816c06f03380f80700370194a00de06701c00c0052024e8070235785f810007f03701900bc05401f00eee008003881940a00450185c0100071037019408a030b002000c205e02a81140410006802080f80780300148098040008bf82000e206e03081780920450180082c008003081540a004501063405b02b808203feac7030b802000fa0710370140060029d0e0ce03f81c40de06494019408a03801800a404d8d016c0ae054009e5004501c00c0052026002f802d815007002080e7811abc2c008003f81840b00500228083141700b605802b81520858801c4092030010006402200ed5e0fe03881bc0c802fee075830417c0af056823b8813407802d0148080032011de06d82f81760b6050027c130086eac70307303900cc0649b04a016c07601f00dc0600290130023ab1c0c2fc08003f81d80c805e01d80beaa044010805002480c004001d008803a8208003881b80c205e0268114060020ed46af0b802000fe07102680a4023ac42c007f03e81840a80490100046aa04b807c03701780a80520110025f025808003e81ac076030016ca00e204901c00a40480119b02d808203b01b809802d7004001c40ce05001780a65003701800a4048019003cb00d8030016809003a0119400dc05e02d014806402328038812406e02f01480465803c01780b4048011005c4005e02d0100044016008,0x17ba176e171716c11685160515a1153d14f314c1145d141e13d21393131312d4126311d611a4113e10da108310060faf0f4b0ef40e5a0e030dac0d550cd80c5a0c030bc40b440af80aa10a620a0b09c2094208ec0888083c07e60784071406c8064a05ca054a04cc045903e60373030f02b80261020a01b3015c010500ae00570000))) else (if page < 19 then (if page < 18 then (0x18a0b805802a414c0858e013407602000e8068033c0c1e0070d6214103e81e40c205a02080df8a04d002f0303901a80cc064cb05d02701379702740ba03980f807802aeac7030e285c010007f03881a009a03088012408202d00e804401d3a05d00f807803b011806be81e40e206102480e004001d96010405a02a0148074023d58e0655409701b80c803e01b80c005e00e0026b032e87141cbd58e0655409701b80c804101f00bc05200e0024e817403e01e00ec06400d005eb107c01840b405902a7903081780b005002080f807803001063406f033c17c09f04b00b80394003c818408203e01e00c0041ac42020c103f01c2e8030414009404401e40c2059ba010006082f81700ad00e0042aa83f813807e00e5d00480042e9030414201e00e0062aa83801500600145d004c0062aa83f81c007e0305d004e0072e8169c045748b52022bb04f826c10c084e283f01980c804e010407bf20e106082f81780b00507f03f01b40be05e02ec16409a04580eb8a0fe067033019007e0276b1039c001fa0f907b03601713a05d00f807803b015004ee008003c81c40dc05001800a7f41f40de06d833c19a09aa001fc0e204101f00f0070020008e8030412208e0460222f808003e81d00d804d00ed8010006102f01700a0019d706482e014009f04c82234419a0c505e028013a09ae284d80be05702080ec06fac0cba1c50660322f012804001e40ec06701800a404d3605b01d807c03b01c00dc04d0007083781b80c906282826c0b603b00f806e02600b6b032e87140cbab838a0e5fe079038812406e02000c8050023ac0cba1c5002fd02f81760aa04d00eb58197438a085c6c5f905b02b808203fba05b02b808203fbe02000fa07a03c813408a03c,0x13e113981341131c12b612931254122511cc114c10f5109e103c0fe50f4b0f190e7f0e1b0dcf0d530ced0c890c4a0be40b7e0b3f0b1a0ace0a8f0a6a0a2b0a0609e109bc0980092908d3085607ff07e7079d074606e2068c061b05d2057b052404ce0478042103e20371030d02b6025f022d020801990167011e00ec00a000640000) else (0x1a00cf058028012208c0426783241600ad0500244109e20cd054828013e091ba00c105080780397401820a100f0062e915541e009803800635815541fc0ce03f013abc13e08f0426a033c1820be04f8258123bc0be050027c12c0890424f824411e084ec05d82c015a08c04367827c11e084cd056823410d5f8aaa012d006682c01520a0048823a2810c084d6217e04001fc0dc06402f015007c037d8050026412c088cbe0c1020eb10e285f82020c103c01900c205401f7141ec0be05c02dc1640a6d6217e04001fc0fa06e03201780a803ed621c507c81840be054fd07c83441920c5060df810007f03d01b80ae03ed6217e06a02000fe07903701900bc05401f7e836c17c0bb059027c0757804001e40ca05802280e2c008003081780b005000edc010007103701b00a0029bc05d02c015c0ad0520230115c507f83e409d7e8ba20ac05400975783800d40660320183fc1f20c102778038019c0c8048014409df80ba04e010407b9c0c804c0138052011004e3405d02d815c0ac04001e808203b01800832e871419c0cc064013b8a0ce066032013004e00c71419c0cc064027009c01ce283381980c805601380598a0c105d02b815a091042f0037c1b20d406402625c03e01800bc04600ee0617007f03c00d806802080bf2e18d02580ba05702b00d804101e00931a04b81820bb04d025807c03a01b00c005e00ee283f819c0a103f013a200500248104052020008803b8a0fe06701f809c005cb80b302080fc05fda8d5e07203881b40cc02dfd07c82ec1700b20520253c01c00c80560144058011fe06703200fc06102880477816e0a004f826811dac40e206a0348114053ca0c505e02c015a0aaee06082c015e0aa04f823a740ba03d00f807803b011d54088014006002000b8044010004,0x1471141b13c5137c133d12fe12b21266123711e1118b115c111310e410b51090103a10180f980f5c0f370eb70e600de00d940d4b0cf40c670c110bba0b630b0c0aa90a790a3a09ee09bf0969092d08d7084a07fe07a7075006f906a3065a061005aa052a0490044603e203980359030002aa025401fe01b50169012000ca00730000)) else (if page < 20 then (0x5402000f204901800a4040019e281fc0fa07903700ec06e01afa079026810405a02000e80528206802480c005202000c805ae00f003881b80c204902080a6000f204901800a404802000cc7007602000e805001e00bbe05b82c815209904380dae007903881b80a0041014c700c205501e008003a01a8003f41f20ef07203241833a03f81ac07803b017806af008003f81e40c205501bc400a0041016807402200e8003f41d80dc0500274119c509d01f40d603b01b80bf8a83f81e00ce037819005f6003c81840bc0490208046f807d03a01c409a04100ef3f07f03c019c06f03200be2005002080a40320110065f00fa074038817009a0418c017c0ae03701000640297003c81c40d80610148047f419a0c105682740f8041f907083781920c1048ca009203701780b40537c03e81e40d805c020c600c20490148074033fa0e106f0324182091fa06082ec16e0aa020c700fa04d00e80640231c01d8074032011005f4107803800e0060e7e0fe07c01f80f1980c805d0194075cfc1f00f003c01c3f015809c02080f6aa83c013807000e55507803800e0060d5e0e00398183ec1ee0ef0724b80e406e03200f806e03001780b402400e0025f810007f03e81b80c805e02a00f806e02200955408802100a004901800bc04001d0088013ab1c0c10007d03d01a80cc0300168090019d58e0655409701b80c803e01780a4022004f605f02dc14c09f04380da5007902480c0052024008dd0016809402400a0036082dc13e09904a0222f012804001e40ce03701800a78419e0c105f027c12c08ecb813605d02d815c0a801f00e002db80cd05e028013e09d045f6b07c830417c0b005001f35885f82f80f004001fc0fa06601f00ef2e87141fc0cc06402100e206fde06b828013e09c0470228109b60cd050027c13a08c8c018409204100e80640117402000c105f02e016001e00e5d004c00dc0440170050013f01f20f00608104060020,0x161f15bc155814f61492142e13cb1374131e12c71270121911c2116b111410bd1066100d0fb60f5f0f060eaf0e580e010daa0d540d0b0cc10c770c2d0be40b9b0b510b070ac80a890a4d0a0e09d209930954092208f3085b07c3073606a9061c05c6056f052304da0476042003ad035702fe027e021801b5016c011500af00560000) else (0x5c00f20710370184092030d601c5072833809d1007803801980c802280c00400110070023b01ca0bc05d02c015c0adcba1c50728156e9027013009000a8042d80ec06e01f00e006e03201800bc04c00ecba1c5072833809d97438a0ce02700178a0e706382f81700b70594001fe0ee07203781a80cf06382fbb584001dc0e406f035017c07e03c4601e00e006402b815009c04c01c005d97438a0d606a01840b204c00cf602c015a0aa0465200f2061028012408c0290047803801900ba0380164074019ba011804e026007002000b00233413e09d048dc01fc0ce05702000e206f02801140619781740ac02080f7f81f20f407403981820bf05c027c083fc0fc07c03c01cc0e006b832018c0c105e02e01600a004f826c130096f806402a00e2069033f142500f803881a80d204c01c00bc052008e7c1c5035019bb51d04d5f97438a0e003501980c1f00f6078039c1c80e006b83501900c605702a014c09f04c025b2e87141f007103501a40cc04ce2c6b032e87141c9fa0f907b03c01de0c506082e015197438a0f003801a80cdc80d4068033c18a0b005682801220848003841b80cf064831418209f8e017009a03b0100074032011d601c504801c40c2051b505550480048021ac42c00f906082000fa061028012408a0209d03b81d80eb06502e807c03c01d80dc035c08d5e16004001ec0ee06102f01400417809b02d810007d03c819c07c03701974035785f80fe07d03701900c205401f74035785f80fe07d03201840a803e017e3409d02e815c0ac03f81f407c03b0194001c40dc050026810407c0380168082000e206e030812408203e01e00a4041b80a003e01b80bc05202000c804401db80a003e01d80bc05a02000e804401d0005c02080f807803000e8068033e40e206e03081780a0049018008250118028812408a0300148080033e40ec074030810407c03c0180066f811c04001f40a204d022808003bf40f2071026811408203e0148082820b603f81c40ce03e01b80c005355022005002480bc0520200088012e80fe07d02080ec06e0300150082e810007a02080ec06e02f0168082aa044010805002480bc05a020008ca0230030014809804001900b00468208003c816009203001480226c0b603f819c07003701900bf5885040fa0790308154082038,0x1a4319ec19ad192218cc189a184e17c41785174616ef167e160b158d152714eb1487142413be138f131112d2125511701127109c106a10450ff90f2e0ec80e890e190dcd0d500cec0c880c3c0bfd0b700ae50a6509e7096708e7086707ea076d06f1067506050596052504b6044503d6036502f202820212019f012e00ca00660000)))) else (if page < 24 then (if page < 22 then (0x6a033c1820be04f8274109e20ef072033fab81cbfc1e20ef0727f837c1a809fff077839019ffa0e106e835bbc1c80cf057ef835019e09fda06b0353a81cc0e49400dc060029013004400bda0e7fac42c008003081600a8049010005c023dac2000f407402e00b204900cf603041600ad0520232f81780bb055028013a08c04580ea3803c016808003a01a00c80465803c01800b404601d008c001840bc05b02800ec05a02000e80465004901c00c0052023e2835c17c0b805b82c814c0369400dc06002f01480540117e8ba212c05602a009a03c01800aa20030010005c02200c003eb108c01680920370100064023ac42c008003f81840bc05a02800800337803f81e40e203d01b80a7f81e40c203d01b8080032008bf02000fe07a03c81c407c037017f6a34383c01c00cc04001fc05202000c8046e9030414209000f00700210007903b01c407a030014809af012803c81c40c203801800a404c019cbc6362fc82e816c08003d010406002a0104400a0030016808003a0110047e03801ba0d4068033c1940c8050027c13808e0274001c20dd067833418a0a0047013bb81c80dd06a033c19a0c5047013b1b17e425c0ef072033c07c03701800a8053820ad05481072f02e816c09001980432f02e816c0ae01980ba020f907803040820300107b03a81c80be05b82a412c036ff06a030414009f04d023bd81bc0d806a031817c0bb04f825811de00e006703300a204e008e87078038019c0cc028813b2f17e41740b6040010407c0380180098040016b604001e40ec06802080f80780370180098041c08cba1c502d015aaa04700b604501e008003a01900a004400dce0be05c02dc16409601b4001f40e8071034018409a03c0185e010007f03c815406e019d6217807c02000e8071035019006fabc2e00f804001c40dc06d02680c00537006702a012007d03c81c40dc04d0187e03c01de0ed0720333f41f40f1066830413bca0c505e02e0164094cbc5d105d02d81580a803c81c40dc03e01800bef817808003fc1dc0de066032017c08003e81e40d40660320114078038,0x17d3177d174e1736170716d816a9167a164b161c15fa15d81581156914e91483143a13ca1366130f1292124811e4118d111a10c3105d0fdd0f860f240eb30e260dcd0d6a0cec0c5f0bfb0b570ae60a7609e909ba096e092208cb086808120795073f06e6064c05b5057604e90493042303cc035902d9025b021201c9018000e60000) else (if page < 23 then (0xd601c5067033019004e8003fc1dc0de06a02f8136097de06e83641a80be050027c11d0007203841bc0d406803141820b0050024411dca0de06a033c1820b1050027c12808e0420107fc1c20dc06a03401820a0e406a034018a0b0050026412208ef107203501a20c50488213901a80d106283041600a004e826412208ec5058028012208e042e803141600a004d826012e0910470213901c20d40688314122084ed61c508003f81c20de06682f014009f04e82000dc03b01be362fc84d816c07f03380ec07002ff107083781a80c9060828013bc20de05f02f016e0a004f8274117fa0e106f035819c0cc064030417c0b8057828012197438a0ce03f81bc05fdac38a0fe07e03e010006e01d80dc035fe0fa07c03841bc0d606082f816d8d8bf20be05c02c814c09601b70837c18209fd906b828013e09a04c823bf41f40f4078839818a0c1f1072834019c0c505802bbab1c0c100079038819009a03801800bc0520260126b109b02d80b405902280f807003701944005e029010006402200e0067141f80f806a02f01700b2042f8839017c0b705802bc11c084e106082dc13e09604771427403e01e00ec06402a00d4001f20f107083781920a08003fc1c80d4067830416fac41fc0710378192500f8078032012003801800a404c0240087141fc0fd07c832418209f04cc001fa0f906f83501780b8de06a02f81760a004f82381090007e03841bc0da06a03401980c9f907883b81c80d00668304161dc0e406f03501a00cf066823809d5501dc0e406f03501a00cf062823810804ed406782f814009f04c821358197438a0f1067827c09dac0cba1c507703781a00cf047013b581700a004f826c1320960430213a084d81e00b605701c007c037014f703901bc0d4068033c19208e0277703901820be05782b411c084ee072030417c0af0548238109dc0e406f035019e0c9048821009d0007083601a80cf0648283841ba0d6066f030bf05f00fe07d038817807c03bf107202f815e0a90470213841b00be05b827c133740b6059c001e20e806a033c18a0b00427e03741a80cf06602f814009f0424001e20e406803341820ad0467f83bc1c80aff1077839015fc80d606a032018a0bc050027c13a094,0x1960191418b0184d17b5171e16c8165816021578152f14b2145c139b132812c5125511b1116510e51075100f0fe00f8a0f340ede0e370db70d530cef0c8c0c430bdf0b880b310af20a670a0309ac094908d8087508050778072206c9065605e60573050304a0043d03cd0376034702d4027e0235021301af013f00db00ac007d0000) else (0x10007e83e41de0e40668314183c508003f41e20e10670334183c5067033019009903f8138091ac416c07f03c81900bc05402080f006e0300107141f20ce066032013204eeac7030b803bc1c80c906082000e204d0180047b583bc1c80c906081f00f170067032418208003881b80c804e02680c0052011ee06a033c1940c604f823809dc5057824409dac42fc17807f03c01c008003c819007c037d6265d0e285f81fc0cc064021010007103201840a803e01beb00660320100071037018408a04101f00e006002d01480835019e0c105b827c122084e406a034419e0c504882132c1740ac055f1419c0cc064015409ddc0de06082c015e0a004f8213e41e00e806c0304082030e406082ec16e0af04202000fe06e02f010407c03c01c00d806100071037013408a04101f00f007003001680a40419a0c5058028013e0910470223e41e20ee06803241820b0d6214103e81e40c204101d80dfc41c20cc0640314182091e281380638a0b805b82c015e0a9042f203841a80d10678314109c507783901820b705802bc15208ee283fc1fa0de06082ef5885f810007f03d01e40c205401f00df7817c0b7050027c134099e040ce03f81840be05488014006002f016808002200bd625d02aaf6a3579740aab7401820b704a022003c018d5e0f803881a80d2066014cb007603001680a402200bc204901c00c0032014008803ae802e813809001f00ec06002f0168080035e40c204101f00f006002000e8064011c80c105782a413e08e044021e5806b02080c005a02400e804704082021c105e02ec1640aa04f821810803ad706282e0140099042e783141600a0048823fb584001a80be050027c13608e03881bc05fd58e0608003881b80a004501f00ec06002f01680a4049bc0d405f028013e09d0470213c41c80d4062830414009d048823810997438a0fe06701bc05f0007103701b00d003c01800b404800cd4067830416e0a004f82135019e0c105d828013e084aa80b604001c40dc06702800f807003701800bc0520260027103701ac07c03c01b80bc05a029f007001fc0de06403000bf9f99701fc0f007003501820b605702a014009f04c823810007f03c81a80c806001f00e006e030cb813606f030416c0a004f82380fe07901f00dc04de20e406a03141820a004c824411c084e283801a80c105b828013e0990477f83501820a004f826411c084,0x1b291ac51a6119fd1963190c187218191774171116e11654159314d2147c142613f713ad134a12f412291185112210cc106610100fed0f970f410ed00e860e060db00d640d000cdb0ca90c500bf70ba00b3e0ab10a3509d2096e094c08dc0893084a07bd070906a6062905dd0560050a04b403f30384032e01f8015100d400630000))) else (if page < 26 then (if page < 25 then (0xce01ef2037c1a80c5060828013a09904276a39f83c00e1dac1fa0f007783141820b805401fc0ee037ed61c506a030417c0bb04e01f80f803aba00d7062830417008500e00631b174416c0ae05402000fe07903a01c40600248003f41c20de06a033018a0c105e0276000fd07083781920c50500276000fd06e034419a0c505002778a0de06082f01760a004f82771b17e438a0d706082f81760a601b6362fc83041760a604b00db1b17441c80c105d82b411c03a01700b28008002080f807803001000675887141f206f03200befc030408202c0145d22bf830414202200f00732e17e025c0ba05702b00dc03e017804401d740aaa007c6810007f83901bc0d405f02e81600af040010407c03b01800835c1a80be05d82e016e0ae054029c14009f01b55409701b80ce03e01800bc05a00e0027141f40be05e02ec16409afe066032017404101f80bf2f18d4ba00f0066032017408002080f8070030017808001c004ed6756396974419e0c1056823810a04e02080b8055dac2f00e106082f81780b805802800ec058020e8833418a0b005682ab58997438a17e07f0338100064030815007c037017f030bf02000fe07203701900bc03e01d80df3c19a0c1056827c122084e046af0bc02000fe07903701840a803e01b808003a0199400dc05e0290120064023c0c2e008003f81e40e407103501900a0030ba40c1050824003c0180085f010007d03c81840b603bed610106081f80f9d041fc0e003f01835883f01f00f0072030415c080028011408203e01e65d0e28330190065ee07202f81760b0057827c109c507f03c01980c803f01c38a0fc07c83c019e0c1020c600aa04501c0080032016f006602600c205100c0046aa04a023003701800a404c02000c802b3019009003881840a39701740a804001e808203e01e00c806002000d5f8054027013009003c818408203e01e00c0041c507f83f41c204eba411c067033013809804802000b804e02080f807803001000740357482820ce04e026012008003881b80d004e0248114082030cbc5f909702e815c06e01f00c005a026d6217006603201820ae056023010007903881b80c805002080c2e8027013008002e010407c0300100032000b804101f00e006002000e80500198a0bc05d02c015c0ad042f1410204eba010007f83f41dc0e406a030403d0007e83c41dc0c9062830415b0007e83c41c20de0648314141f00e006a03201700a004c82501110007e83d01dc0e406f035019e0cd06282f011c04e,0x1c7c1c671bf71bc51b381ab81a5219b8193a18d61872180e179b174216c2165e161215d3157a14ed14c813fa136312e3128c1236116810c110270fde0f370eaa0e540da00d490cbc0c630c0c0bcd0b8e0ae70aa80a4509ee0997094008ea086a0821078706ed06b005d50514049403c6034602c90273025001dd0179011500a50000) else (0x76b07803b01b80c103c0104061d58e06170076037018208003881b80a004901870309d04d81740b603901c40de06402700f807803b01c00dc05d97019e0c5060813808203d017007b8a0fe070033019007e0305d006f830413e08503f813808203e00ceb10b002000fe06102a014009a02000ce5e31a87141fc0ba042810407f8d41e20e5060827c12208d020ff83c41a80c9060827c123c507883901bc0cc064030413e091042f703781a00cf062830416009f048813b8a0fe07003381980c802f813b5787141fc0cc06402b80e206fd6265e0bf02e815c07f03e81bc0d406402f0107501980c806283041740ae05682478a0e1067824409d7e815809c02080f68208003c814409204501800a6aa833815804e0167c033815004e02080e70417809d04c823c1091006703041580840280138092041018007402200eff067030413004e0265fa2e895502200c104201400920410178044009fe0ce06082600fa04e02600678183fc1f40f6072030417c0720385f010007d03c81ac0b804101e67033018204e0266b10be05e010007f03e81e40c205402080f35885f81a808003f81e40c805e02a00f805f9c0cc0608138098049d6214104001f40f205f02c0150083d58d6214107e03c01c808003e81e40e205002281040610007e83e41d60e106b013b8a0fd07c83381980c104f826409d0007f83e81f00e706f035817dd58d625f80a083040fe0790388124083c00c906082e816e09f03f8138082011c6812c06082b808203b01c80c003a011bf0141060814009a041018006402200f003df82aa04b02200c1026810407603000c804401d8d0aa812e096044018209f047821009a04101f00ec0600190090047241820ba05b828413e07f0270106000fe07c83c019e0c90608138083740aa80de05f027c13809804702000c204101f00f006002f010007403201100575632e97e025c0ce06081fc0c804e02080bc01dc506082dc14009f04c823ae807141900c105f02bc10a07f027012003c018db06082f81760b705702b013e08a020e1026810405201d00d0064023820bb05902b413e08604200eb8a0d406783201820be057827c136097042813ba81980cb04d822b5817e41a80cf060828013e04101b5d006a033c1820be0420078039ac42e00f007203801a80c80628304130080037019009204101871419c098042813803197438a12e07f033807c030017809801dfe0d4060828013e09a04b6342e804a02200c105b02600820300160098036017008e5c2e803381820b604c013808203e01b809803600ee283e81820bb05b826ae807141a80c105d827c13a08e,0x1dc31d5d1cc31bf51b821b2b1aab1a2b19c5195f1909188b180e17aa174416aa163a15fd15be155a151b14d2148913e4139b1301129e122b11c7118b10fe107110280fb50f010eaa0e390dd50d550cd80c580bcb0b310a5609e60975087307d9078206e8066b060905a6050e04d2045f03f9032b02e10261020b015700b000660000)) else (if page < 27 then (0x2fd1744b500ac0540270100050022810407c0300100048022008ba00de05f027c138098047014006002d0148047941900c506082c01520980480213a81a80cf05f02c015e0ac054028013e09c04c02132e04d81740b605702a0070016e283fc1fa0e5070035018209cff07c03c01ca0e106a03141820a804f8238108041ff06a030413e09d0470212e807141f00f0066032015c08003c01240600290100044011f00f006603201740ae04c020009004101f80c0052024010006402200ea083e01e00cc06401140700300148090040019008803bf81c20cc064030415c07e02080fc05201d008803ae8037817c0a004f826007803801800a404001d00880380197e01fc0e0066032018207e02080a403a0110076340a00304128088040010407c03c018007aaa87141fc0cc06401fae803601900c1054025012008400f0062e807141900c105b82bc152090042007b1a03941980c506082bc13809004200b30415e08501feb1072030417c0b705781f00e206902280d805374023009c04c00e0052016008ea033c18a0c105f02ec17009f04c823810bf80e006a03301820bc050027412808cf807803901900c105782a4148088cba0cc06403140aa045c1057821408203f8003fc1dc0e406f035017c0b7ed60ff07703901bc0d406082f80fc07c8003fc1dc0e406f035017c0bbc680c105d82bc14808c0167f83e01a80c806082f81760b6050027c13209704a0223040fe04101fdd00e2830416e08e00f0063381820be05802b815809f04b023c08203a01b00ba3811a01e00e804001e00e805001800ae006c835019e0c805f028013e08e0427e83901c20d406783141820a00424201fc0fa07b03c81dc06d1c02e00f004001d009e5c07d03d818208401d00db81071410a06a03301900b4056d6065d0e281c80d406602d015a820ce03f81f40f205e02c013807c038e0614107201fc0fa07903901900bc05402080f8025fe0f107203841a80ce066832018204e020fc83901c20de06a033418a0c105002100820308e00f005a02000e804c023f00cc06402e815009804001300740300106f03501820be04f826411c084ff07703501820be057828013e084020f141fe0d406703341820be057827c09dc5077037819c0cc064030415e08003e81e409c04101d00c003dc507f83bc1bc0ce06082bc10004e01d00c004001d008e340e283fc1a80ce06082f816e0af04f823809c04101e7f83b81a80c105f02dc15e09f047010758071419c0850277141d40b7057829c1158208003201840a804e026812008203e0180074022004c204902080c005a01d00c8046fc0314182091042013808203d80028013408203e01c00c004001d008803ae8035019e0c105f021003c018e285c01c00c105401c40dc06d034818009c029,0x1f8a1ebc1e221db21d0e1ca81c441ba01b4a1a8919a418f2184e178d16f31666161a159a151a149a146b13d1136b12e1126411f411a8116c1108108810240fcb0f1a0eeb0e920dee0d700cf30c830c2d0be30b8a0b240abe0a400999090f087808210797073406b70639056d04bb0407038a034b0301025001ee018800fe00980000) else (0x1c50a0838019c0c8057818009c0370148064022008e2837c16c0a804f821009c018e285041c00ce06402bc0c005102700a78a0df054027c1080610277032fd1744258128072030417c0af0540238108072037819007803801800a78a0e506702640fe04ed625d008e04600c204101d8074032011e285801900c104801fc0c204d02080f8060019008e5d0e2858019c07f030815009c04800c8046c0080030817809202000c80478a0df054027c10804e0147141be0ae054027c10804eeac70332e155018208404001fc0dc06402f011408203e01e00d806002f014f141c00ce032818009dc507803380fe06f02700bf8a11c08c03f81e20d4067028012208e04201f80c204e0148066e807141c00b705702a013e08403f8138030011ba01c509704a01820b701f00e006002f014808c03c011d5e68606a030416c09f04001fc0c205e022810407c03c01800bc052026008f141fc0e006702d815006002700f805f55026c12e09402d80dc03e01c00dc06002f0148098009ac4cba1c50a083f81be0d4067018409c03e017e5d0e283380ca04eaa8160094044010006102f012408a03701800a404001100271419c0c9057028012208e03f81840bc05402700f806e02e014c601c80d4067032018a0ae04f824410806102700b8052019cba1c508803380c204e00c804401c008e282a013e08402700fee807141bc0c105e02ec03c01cc105d82dc15a09f04302100757c0b805b82c815c0a804b023c06dc507f83781820be05b82b81500a004f826411e084e2833815c09f047021009c03fe2839019e0af054027c10804ee2835413e04e8e01840a204d02280f004001d00a4600c2051024811408201d00ce1028013407803001000740280110045fa0540260082039bf0110056027012005001800800118d8ba213605b02a007c03801900bc02d740138098048020008203e016806b8a0f1077037819e09f048813b5883f81f80f807803901820ae040014008a04101e6f03581a00cf065032011c0860276f030413e09a04b023a020de060827c12c08e020f7833019609b04565d066032010006102f00f007001d00c8046fd1744b500c805602a0138098040014008a04101f0080024011e506603141820af0568270120084,0x199518f0188c180e17b716c2167815f8155314c61462140b13b412bf1275121e115210b810040f0f0e910ddd0d430d040c430b770ab80a3809ee0988092508b5081007ac0748071806a7064305c7058805150495042203be031702a7025e020701cb013e00700000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1779 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10524 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000200000000000000000000000100004100000080000000000000000001000040000080020002020100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10525 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10525 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10525 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10525 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10525 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10525 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10525 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10525 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10525 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10525 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10525 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10525 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10525 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10525 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10525 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10525 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10525 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10525 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10525 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10525 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10525 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10525 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10525 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10525 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10525 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10525 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10525 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 51, refAt (1728+i.val)<10525 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1779) : refAt i<10525 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10525, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1779) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10525, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1779
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d9811081f660ada07d982b781f66174e07d9860581f66179a07d9812d81f660fb20caf8383832be0b1a0caf82af832be0ab60caf82ab832be0aa60caf8392832be08ae0caf802d832be00ba0caf802f832be00c60caf8033832be1b860caf8460832be0aa20caf8550832be000e0caf83b1832be12c60caf8211832be012a0caf8048832be0e2e0caf82a18331a154301730550c1384154305ff0550c0884154308c70550c25dc15430d3d0550c04941543096d0550c1b64154304d106d441f660b5607d9863f81f661b5e07d982b681f660ade07d984ac81f660aba07d982ac81f66174e07d9860581f66179a07d982ee81f660e9207d983ec82a8618c60aa1802d82a8615420caf822b816520fb30daf03ecc16ac0fb3075303ecc15bc0fb30cb303ecc1f64195f0caf0667c150c199f0457019b432ce00ba0cb382b6832ce0ade0cb384ac832ce0aba0cb382ac832ce0aaa0cb383c6832ce117e0cb382ee832ce0e920cb383c5832ce02e60cb382dd832ce1b420cb385d3832ce18160cb3812e832ce04b60cb38036832ce00e20cb3804a832ce15ca0cb38550832ce0aa60cb382ca832ce0b320cb3848c832ce199e0cb3810a832ce12c60cb3868e8162215cb00bf0572c017c15cb00090572c027c15cb0ae50332432be00c60caf802f832be0bba0caf83a4832be0f1e0caf86d7832be0b560caf83a9832be0bfe0caf8396832be18fe0caf82b6832be0ade0caf85d3832be18160caf85e6832be04b60caf83ec832be04720caf82a1832be06fe0caf819b832be0aea0caf838b832be0ab60caf82ab832be0aa60caf85dd832be15420caf810d832be000e0caf8668832be0ad60caf83cf832be0e7e0caf862e832be10d20dcc862ec122418bb048503474108e000e042384eb8108e0cfa0423821181d421543056d0550c05cc154305bb0550c0884154308c70550c25dc15430d3d0550c371415430da702b541f6600ba07d982dd81f661b5e07d986d081f660ada07d982b781f6612b207d982ae81f660ab207d985d381f66181607d985e681f6604ba07d9812d81f6609e207d9866381f6611ee07d982f081f6600e607d9804881f661a1607d9855081f660ab607d9862e81f660b2a07d9819181f6605ba07d985dd81f660ea207d983ec832be0ede08c6862ec024418bb005d062ec15b418bb056f062ec256418bb055d062ec156418bb0555062ec1e3418bb08bf062ec1e2c18bb0173062ec368418bb0221062ec2e9c18bb0bcd062ec32bc18bb0599062ec1d7c18bb0963062ec162c18bb0c5d0659c1f6419670b9b0659c1624196702150659c001c1b610caf82a9832be17760caf8461832be0ed20caf83ec8231a154305570550c1c64154305530550c1c9415430bbb03af41d4e18fe075382b681d4e0ade075385d381d4e1816075385e681d4e0a8e075382a281d4e14e20753853e81d4e198e075382ad81d4e0f060753829881d4e0122075382ab81d4e0e320753819b81d4e0aa60753822b81d4e17760753802d81d4e00ba075e82d5c15b40b57017302d5c085c0b570c7f02d5c16ec0b570daf02d5c36840b57056f02d5c25640b57055d02d5c15640b570ba702d5c302c0b570bcd02d5c25c40b570d1d02d5c36640b57005b02d5c02fc0b5705ab03a9c151c0ea7054503a9c29c40ea70a7d03a9c331c0ea7092d03a9c156c0ea7078303a9c14c40ea70dd703a9c344c07d905ab863f816ae0ada05ab82b7816ae174e05ab85e6816ae181605ab86d7816ae12b205ab82ae816ae0ab205ab82dd816ae02e605ab86d0816ae12e205ab868e816ae1b3205ab802d816ae022a05ab8072816ae017e05ab82ff816ae04b605ab85a2816ae0ea605ab82c6816ae0bba05ab83c6816ae116605ab83c1816ae0f3205ab83a4816ae013205ab8420816ae109605ab85ec816ae0ad605ab859d816ae154205ab839f816ae129605ab8341816ae0d0205ab8159816ae0d0e05ab8342816ae1ba605ab8245816ae092e05aa85ecc05cc17b30b05068842a8610960aa182ee82a860e920aa182b582a8616760aa1839f82a8612a60aa186ab81a0a0ea7006303a9c017c0ea7005d03a9c15b40ea7017303a9c085c0ea70c7f03a9c36840ea7022103a9c15bc0ea70ba703a9c2f340ea7025d03a9c096c0ea7055f03a9c156c0ea7055703a9c344c0ea7055303a9c1c940ea70d3d03a9c001c0ea7076b03a9c1d8c0ea708c103a9c15440ea7096303a9c1d4c154307770550c150c154307170550c24dc154300710550c027c15430901033241dde179a077782b781dde0ada0777866381dde1542076883a9c03940ea7072303a9c16b40ea70c0b03a9c2f340ea7056d03a9c103c0ea7059103a9c26bc0ea70dcb03a9c101c0ea70afb03a9c1ddc0ea7075305ecc150c17b30bf1066341d4e01ca0753860581d4e0ade075381f181d4e1bc207b882ddc36bc0b770da102ddc15b40b77056f02ddc2e9c0b770c0b02ddc2f340b77024302ddc2d540b770af702ddc2bbc0b770c7f02ddc1c8c0b7705ad02ddc373c0b77017502ddc25c40b770bed02ddc37440b77045702ddc016c0b77006302ddc04540b770ddf02ddc103c0b77078302ddc16440b7709af02ddc372c0b77028d02ddc29f40b770afb02ddc32bc0b7705ff02ddc2d140b77040702ddc1ddc0b77068702ddc1a140b770bd902ddc0f440b770cb302ddc03f40b7703e302ddc1d4c0b750b4580ac82d12195f056d0657c2d54195f0da10657c2bbc195f0ddf0657c0aac195f031d0657c1e0c195f058d0657c157c195f055b0657c155c195f05530657c2304195f05510657c258c195f0a7d0657c373c195f0bed0657c0a34195f0c7f0657c15bc195f0ba70657c2f34195f0c0b0657c36bc195f0dd10657c115c195f005b0657c0194195f09710657c05d4195f025b0657c1c6c195f0de30657c3794195f05430657c331c195f07690657c21d4195f0aa10657c1c9c195f0b03058e41da600ba076985d381da60ede076984eb81da6195e076886f2c2fb41bcb028d06f2c001c1bc9) (ReplayFast.packedGroup 3 0x9103b441f660ada07d982b781f66174e07d985e681f6604b607d9838381f660b1a07d9821181f660abe07d9850c81f660ab607d9838b81f66106e07d9838d81f660a8607d9857481f66184607d9866381f660ea207d9800882d220b570c7f02d5c16ec0b570daf02d5c15b40b57056f02d5c2e9c0b570c0b02d5c2f340b57025b02d5c16ac0fb307d90657c0d24195f03890657c1e0c195f02ab0657c0c74195f04570657c1634195f005b0657c157c195f005d0657c017c195f00630657c156c195f05570657c154c195f0aa10657c2304195f05510657c258c195f04230657c2864195f03e30657c150c195f0cc70657c23dc195f00870657c1d44169107d982d581f6618fe07d982dd81f661b5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d9808a81f6600c607d9802f81f6600ba07d9822c81f66043607d9812d81f660e4a07d9800381f660ed607d983b181f6618ba07d9846081f660aa207d984b181f660fb20caf82ee832be0f060caf83a4832be0f3e0caf8572832be18460caf8663832be19a20caf82a1832be0ad60caf81d2832be06fe0caf838b832be0e7e0caf8434825721847) (ReplayFast.packedGroup 0 0x1f66179a07d982b781f66181607d9863f81f660ada07d985d381f6618c6))))
def a0 : List (Nat × Nat) := [(529,0x1550220050022810406002f0148080032011), (725,0x1c5070033816e0a804f821009c011), (733,0x38a0df054027c10804e), (937,0x1c5072838019c0ae054013807c011), (948,0x17e0aa8141060814009a04101800a4032011), (955,0x2fc155038a141078038019c0cc02700a4032011), (1004,0x2fc174038a0e006702d815c0a802700f8032011), (1360,0xba01c506f030416e0ae054027c108018), (1394,0x6b10a082000c20540248080032011), (1442,0x7883901820be05b82bc11c084), (1516,0xff07203501820b7057827c11c041), (1553,0x17e0aa8141060818409a04101800a4032011), (1582,0x4a00ca04501c00c0052008), (1778,0x7142820e0067032015e06002700dc052019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10982b780426174e0109860580426179a0109812d804260ea6010980ce8042608e6010982a9804260e4a010984638042612ee0109822b8042600b6010980318042600ce010980348042601e6010980fc804260e0e010982c6804260abe010982ad80426106e0109838d804260eaa0109857480426107201098084812960b2204a584d781296063a04a586df8129615f604a5846081296127e04a585c0812960aa204a5820581296042a04a584b181296133204a58472812960bca04a5824e823d20213058d0084c0e440213056f0084c115c0213025b0084c31fc0213056d0084c2e9c02130bcd0084c302c0213005b0084c018c021308390084c157c0213055b0084c1c6c02130ae90084c01a4021307550084c0174021307230084c3684021301090252c12940d730ad7035cc02540d7308c1035cc283c0d73055104b1412960b1a04a581c88129618fe04a582b6812960ade04a585d381296179a04a586058129608ae04a5802d8129600ba04a586d0812960e2e04a582a181296198e04a58048812961a1604a583af81296118604a584b98129609da04a5866a835c2021304570084c31fc02130ba70084c016c021300630084c20e40213055f0084c156c0213071b0084c2ba4021300690084c019c02130dc10084c0424177d039182b680e4604ba0391812d80e4600da0391803980e460e2e039182a18331a021307550084c1f34021308c10084c1544021309630084c36f4021300d90084c036c0213010901c8c23d4072304a50023407e618fe01f982b6807e60ade01f985d3807e6179a01f98605807e608ae01f9802d807e6017e01f98031807e600ba01f982a9807e612b201f982ae807e604ba01f9812d807e60bba01f983c1807e6177601f983a4807e60d7201f9838c807e60e5e01f982ad807e614de01f980fc80e46071e0391849c80e460ad6039183fe80e4607220817859b8205e06fe081780368205e0e7e0db683fec1cb40ffb056d03fec15bc0ffb0ba703fec302c0ffb025d03fec096c0ffb07fd040bc15d4102f0543040bc331c102f0073040bc0244102f00ad040bc1cfc0a7d07fd80368205a0edf056d03b7c09740edf0bff065c407e60e3201f982ad807e61b7201f982b6807e60ade01f984ac807e60aba01f98397807e60bba01f983a4807e60c0201f983c7807e618fe01f985d3807e6179a01f98605807e608ae01f9802d807e601e601f98072807e600d201f98031807e61b4201f984cc807e60f2e01f98411807e60ede01f983ec807e60ad601f980bb807e6014e01f986a3807e603f207fd859081ff6013209ee8053c0414014f08f90053c029c199107d9808a81f6601e607d984f381f660e7e095c83b7c1c640edf055b03b7c36e40edf0c7f03b7c15b40edf056f03b7c2e9c0edf0bcd03b7c302c0edf045703b7c016c0edf006303b7c03cc0edf099903b7c1e5c0edf05dd03b7c1d240edf011503b7c03940edf0da103b7c08840edf024d03b7c126c0edf049503b7c27440edf038b03b7c1dbc0fb3039103ecc080c0fb30c0903ecc15ac0fb309e705e141dbe020a076f847c81dbe014e070a835cc17740d730749035cc154c0d730bbb035cc1e3c0d730c7f035cc15b40d73056f035cc2e9c0d730bcd035cc302c0d730457035cc016c0d730105035cc03cc0d730069035cc019c0d730063035cc36840d730959035cc122c0d73071b035cc156c0d730a6f035cc36e40d730751035cc268c0d730ca3035cc09340d730b97035cc16e40d730c61035cc23540d730177035cc0edc0d730d45035cc18ac0d730d47035cc164c0d730253035cc28040d730c37035cc23740fd1048b82ee8122e0e92048b812d8122e0046048b85748122e1072048b86de8122e102a048b86308122e093a048b82b88122e133207968239c368408e70daf0239c16ec08e705ab0239c067408e707530239c31fc08e7056d0239c15bc08e709590239c157408e705590239c2e9c08e70c0b0239c2f3408e705570239c166408e7059b0239c156c08e704550239c157c08e70a6f0239c36e408e7005b0239c163408e700670239c177408e7078f0239c1e0c08e707490239c11cc091705950245c2eec091707510245c23940917024d0245c2d7409170b970245c16e409170c610245c2354091701770245c0d3c09170d450245c351c09170bd102c9411ce0abe047382c6811ce0bba047383a4811ce18fe047382b6811ce0ade047385d3811ce179a04738605811ce08aa0473802d811ce022a04738031811ce1b720473812e811ce04b6047382398122e00da048b83fe8122e188a048b80648122e127e05708239c15b408e7056f0239c256408e7055d0239c156408e705550239c157c08e7058d0239c1e3408e708bf0239c1e2c08e70c7f0239c2e9c08e70bcd0239c302c08e704550239c016c08e701150239c017408e70db90239c29bc08e7072d0239c368408e702210239c097408e7025b0239c15d408e705430239c331c08e700730239c024408e70d0b0239c311408e7075f0239c232c08e709630239c162408e7058b0239c2e0408e704ed066a406760ea6019d83968067618fe019d82b6806760ade019d84ac806760aba019d82ac80676174e019d860580676179a019d812d8067608b2019d86318067600be019d80318067600d2019d83b7806760aa6019d82ca806760aae019d82cc806760b36019d8003806760046019d8569806760ab6019d862e80676140e019d8422806761042019d833c806760abe019d810c8067608e6019d8245806760d72019d82508067604a6019d811e8067608d2019d82c6806760e2a019d82ba8067615f6019d8334806760bba019d80ce8208a0edf0bcd03b7c15bc0edf0c0b03b7c31fc0edf056d03b7c2e9c0edf0c6303b7c019c0edf005d03b7c086c0edf095903b7c15740edf07d903b7c155c0edf059903b7c166c0edf055b03b7c157c0edf0a6f03b7c36e40edf058d03b7c17740edf078f03b7c1e0c0edf0bbb03b7c1d440edf08e503b7c2e5c0edf0cd103b7c02440edd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb1d00acc1e6402b3072700acc056403f306f100fcc08940a91019d80318067600be019d802e806760ade019d82b68067612b2019d82ae806760ab2019d86cc80676174e019d85e68067604ba019d812d8067614fa019d82c6806760abe019d82ad806760aae019d838d806760aa6019d839280676118e019d8003806760ed6019d83b1806761182019d82a88067612c6019d80ce807e60a8601f986f2807e60e2e01f98038807e6012a01f9804f807e61202066480cec0194033b0c7f00cec2f34033b056f00cec15b4033b025b00cec331c033b077700cec1da4033b0b0300cec21d4033b0b1d0393404260b5601098391804260b5a0109863f804260b76010986d7804261b4201098110804260ada) (ReplayFast.packedGroup 2 0x2b30c0b00acc15b402b3056f00acc2e9c02b308c700acc2b9402b3000700acc2eec02b305dd00acc1d2402b3011500acc018c02b30bcd00acc308c02b30cc700acc334402b3054300acc151c02b3056b00acc0e9402b3073f00acc257402b3024d00acc2cec02b3))))
def a1 : List (Nat × Nat) := [(83,0xd6214104001f40f206b0308104078037), (132,0x1c5070033815c0a804f821009c011), (172,0x1ac4bf05d00e2850419c0be05b02bc13008e04201900c205402700f8052011), (206,0xd601c50a0838019c0be05b02bc150098047021009c011), (456,0x6860e283380aa04e), (581,0x358955038a17809b04b82500b604000f807003701800bc052011), (951,0x38a10007e83e41de0e4067027c13204e), (1004,0xd6214104001fc0f206e032018407c037), (1022,0xd6265d0e2858019c07f03e818409c011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e100cec1c8c033b05ad00cec1594033b0ba700cec302c033b025d00cec067403cf002300f3c1d5403cf069900f3c078403cf06f700f3c08ec03cf01af00f3c1d7c03cf0d0500f3c182403cf058b04b140786040201e181058277a033b056d00cec150c033b0cc700cec1784033b08f700cec15bc033b095900cec1574033b071b00cec166c033b03b500cec156c033b055300cec2bec033b055f00cec328c033b058d00cec0eec033b05dd00cec216c033b0bbb00cec2384033b05b903cc4032601e600c980348032600ce00c980318032600f200c98396803260b7600c986d780326181600c985e6803260ade00c982b680326066e00c982ba803260e2e00c981628032608ae00c982ad803260b1a00c982ab803260aa600c985dd803260192019d84b88067606fe019d855080676091603a48064c1c5c0193058d0064c1cb4019305750064c156c019305570064c154c01930bbb0064c15bc019304570064c03cc019300690064c019c019300630064c368401930c0b0064c2f340193056d0064c3474019306db0064c05d4019303a50064c122c06fd007982b6801e60212007980a7801e618fe007982dd801e61b5e007986d0801e60ade007985d3801e61816007985e6801e604ba00798298801e61982007982a3801e61a460079866b801e600b600798031801e601ca00798064801e600f2019d868e806760db6019d85c08067602ea019d80c0806760f6a019d811e8067603ce019d858a806760cce019d811d8067603c2019d80e480676033a0411800581046140a041181c781046076e041184028104203f308c300fcc2ee4134d019d812d8067604ba019d8037806760e46019d82d6806760eca019d82b6806760ade019d84ac806760aba019d8605806760646019d81a7806760696019d84ec806760186085e803cc31fc00f3056d003cc15bc00f30ba7003cc2f3400f30c0b003cc36bc00f305bb003cc097400f30531003cc330400f30109003cc053c00f30da1003cc151c00f30d23003cc335c00f3005b003cc019c00f3025b003cc01c400f3006f003cc08dc00f30723003cc16b400f30765003cc085400f30971003cc056400f30aa1003cc01e4033b031700cec0c8c033b072500cec0a94033b034d00cec0ca4033b08c100cec155c033b0afb00cec1544033b055b00cec258c033b055f00cec1634033b05dd00cec2394033b0b9700cec16e4033b0d2501a5401e600ba0079863f801e60ada007982b7801e6174e00798605801e6179a0079812d801e600160079848c801e600f2019d866d80676108a019d81c780676004603b680acc2e9c02b3005d00acc1ba402b3021300acc018c02b3095900acc157402b3055900acc165402b3000b00acc246402b3023b00acc01e402b3009700acc336c02b3068f00acc26dc02b3093d00acc082c160d00c9863f803260ada00c982b780326174e00c985e680326181600c986d7803260b7600c9812e803260a6200c9866080326021200c980a7803261b4200c982a3803261a4600c9866b8032600b600c980798032600c600c9802e8032604b600c9803880326046e00c984ac803260aba00c982ac803260aaa00c9846380326056600c9815080326055e00c984998032619a200c98168803260aa600c9845f8032605aa00c983db80326140a00c980648056619b6015982c48056608a60159811e80566108a015983e2805661232015984b1805660f62015983da80566044a015982138056604a6015982cd805660302015984d08153a02130c7f0084c16ec02130daf0084c36840213056d0084c15bc021309590084c1574021305590084c155402130ba70084c302c02130bcd0084c09740213025b0084c16ac0213010900acc05d402b3097100acc347402b30d9900acc016c02b3006300acc019402b300e500acc067402b305dd00acc1e2c02b3078d00acc22cc02b3078300acc22fc02b3015900fcc154c03f3059500fcc155c03f3055b00fcc29bc03f30a7100fcc36e403f30ddd00fcc07e4094b04730252c087c094b04a502f2c08dc0bcb009502f2c323c0bcb0d8302f2c2c0c163904a5860581296179a04a582b7812960ada04a5812e8129604b604a58162812960a8604a586638129600e60d0a8239c347408e702210239c232c08e70b9b03ea407e602b201f982a9807e60aae01f982ad807e614e201f982b6807e60ade01f984ac807e60aba01f982ac807e60b2a01f982aa807e60b5601f98084807e602ea01f984b8807e60b7601f986d0807e61a3a01f9863f807e6174e01f985e6807e6181601f986d7807e61b3201f9802d807e6033a01f983c6807e6117e01f982ee807e60e9201f983c1807e60f1601f9805f807e600be01f9812d807e6000e01f983cf807e615ca01f986ea807e60ad601f98582807e619a201f986b8807e6163a01f98048835fa02b305ab00acc042402b3056d00acc05d402b3097100acc16ec02b30da100acc347402b30c7f00acc15bc02b30ba700acc2f3402b30c0b00acc36bc02b3095900acc157402b3055900acc366402b3005b00acc067402b3078300acc097402b3025b00acc231c02b3015900fcc01b415c9015986d7805660b5601598084805660b76015982b68056602ea015986d08056612e20159868e805660ade015984ac805660aba015982ac805661b320159863f80566174e015985e68056618160159802d80566033a015983c18056602b201f98392807e60aae01f982ad807e61b7201f98537807e6118e01f9805f807e604ba01f9812d807e6066e01f982a1807e6198e01f98039807e6012201f98685807e619e601f98461807e61ae2035280acc231c02b305dd00acc1d2402b30c7f00acc15b402b3056f00acc2e9c02b30bcd00acc302c02b3005b00acc02fc02b3006300acc017c02b3097100acc05d402b30da100acc088402b3025b00acc001c02b30c5d00acc1e7c02b30ae500acc056403f3055700fcc156c03f30a6f00fcc29c403f30dd500fcc15ac03f30b0500fcc334403f30d1b00fcc342c12f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e781598079e054201e782c48079e12c601e783af8079e012601e781678079e16c601e781058079e180a01e781568079e142a02d280cec2f34033b0daf00cec248c033b056d00cec150c033b0cc700cec1784033b08f700cec0424033b014f00cec16ec033b056f00cec2564033b055d00cec1564033b01e900cec079c033b019d0208c1654082307250208c0a940823034d0208c0ca4082308c10208c155c08230afb0208c15440823055b0208c258c0823055f0208c1634082305dd0208c2394082305b90208c2e5c0823085b01a54079e02e60b0e80cec15bc033b045700cec07a4033b056d00cec2564033b055d00cec1564033b055500cec2f34033b092300cec22fc033b054300cec331c033b) (ReplayFast.packedGroup 2 0x6760ada019d8064806760a86019d866380676020a019d80348067600ce019d802e8067600c2019d808480676029e019d82dd806761b5e019d86d0806760ade019d84ac806760aba019d82ac806760aaa019d85d3806761816019d85e68067604ba019d812d806761246019d845f80676033a))))
def a2 : List (Nat × Nat) := [(60,0x1c506702a013e0840270124030011), (100,0x38a141067032015009f0420138030011), (132,0xe2838019c0a804f821009c011), (172,0x73f2e885041f00e407083341820a8040012408a04101c00c002200e), (206,0x7142820ce054027c10804e017806002200e), (240,0x38a84041c20ce06081bc0c802f), (252,0x76a357974022009c04201400920300178080022004), (569,0xba40de06a030417c09f0470210038018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa386688028e04b600a385e68028e0ade00a386058028e18fe00a385d38028e18c600a380318028e08b200a3862e8028e00be00a383b18028e020a00a384ff8028e0e2e00a381f38028e07da00a382c68028e0bba00a38051802ce08d200b38435802ce1a4e00b3807b802ce08ea070a8051c2f340147056f0051c302c01470c7f0051c15b401470ba70051c318c0147005f0051c1164014706790051c34a401470437065f4022e179a008b82b78022e1816008b863f8022e0ada008b85d38022e18c6008b810d8022e04ba008b812d8022e0e4a008b81528022e069a008b819b8022e06a2008b82ab8022e0a62008b80378022e00da008b86608022e199a008b82ad8022e0a8e008b81a98022e0abe008b86918022e0b1a008b81a78022e0bba008b80518022e197e0d268021c2f340087056f0021c302c00870daf0021c31fc0087056d0021c2e9c008700110021c318c0087005d0021c0184008701090021c053c008705bb0021c3684008709590021c1574008705590021c096c008705430021c331c008700430045c06040117020b0045c0814011700b30045c020c0117008b0064c275c0193067b0064c1654019303170064c0d44019302150064c2304019309c10064c2e6c0bad004382b68010e0a86004386638010e179a004382b78010e1816004386d78010e18fe004385d38010e0022004386318010e01ca0043802e8010e0436004380848010e029e004382dd8010e04ba0043812d8010e112a004381208010e008600c9863780326180a00c985798032603ca00c9831780326047600c984a7803260192015584eb80556002e0155804680556060e0155818280556018a05368064c15b40193056f0064c25640193055d0064c156401930ba70064c302c01930bcd0064c1654019302dd0064c005c18210043812e8010e0212004382dd8010e0ada004380a78010e112a004381208010e0a86004386638010e179a004382b78010e1816004386d78010e18fe004385d38010e0022004386318010e020a004380798010e00c60043802f8010e00c2004386d08010e0166004385b18010e03c60043859f8010e0c8a004383178010e09fe0043811e8010e008600c981a880326138202dc8021c15bc008704590021c31fc00870da10021c15b400870ba70021c302c00870bcd0021c001c008706790021c1994008706030021c1b74008704510021c0864008703090021c0c1c0087068d0021c3224008707e90021c1a6c008700430064c34cc061500b382b6802ce0a8600b38663802ce179a00b382b7802ce181600b386d7802ce18fe00b385d3802ce002200b38631802ce020a00b38072802ce00ba00b38084802ce029e00b38391802ce0b5a00b383b2802ce0b7600b3812d802ce130200b3803c802ce016600c980648055602aa019d84db80676094e019d84e4806760e7a019d80428275a02ab0bcd00aac15bc02ab0c0b00aac31fc02ab056d00aac2e9c02ab0c6300aac018402ab09c100aac017402ab0da100aac096c02ab009300aac284c02ab087300aac0c1c02ab021506b8403260ada00c982b780326174e00c985e680326130200c98391803260b5a00c983b28032615ce00c986058032604b600c982b980326082600c9806280326012600c9829b80326011a09d68059c15b40167056f0059c2e9c01670bcd0059c2604016705430059c331c01670c0b0059c31fc01670c630059c0394016707230059c16b4016707650059c02cc019305690064c1f84019308190209402ce0ada00b382a1802ce198e00b385e6802ce0ade00b38605802ce18fe00b385d3802ce18c600b38082802ce00c200b38391802ce0b5a00b383b2802ce138200b38059803260f3200c984db80326060a00c9820a803260b1a00c983708032609da00c98635803260abe071c8059c15b4016705430059c331c016705e10059c2f340167056f0059c302c01670c7f0059c2e9c01670c630059c03940167025b0059c209c016700930059c2fc401670a130059c0dbc0167024d0059c29640167015505ee401e6069e007981a8801e6069600798253827520023056d0008c04240023014f0008c31fc002305bb0008c36bc0023056f0008c25640023055d0008c156400230ba70008c302c00230bcd0008c01e4002300110059c016c016704570059c335c01670d990059c0cdc016709390059c2cdc016702090059c2cfc1301001182b6800460212001180a78004618fe001182dd800461b42001182b78004612b2001182ae800460ab2001182aa800461816001185e68004604ba0011812d8004600d200118064800460a86001182a280046198e0011847b80046002200b3805980676045a019d80ce807a60ea201e98150807a609ca01e980f480ab603ce02ad868e80ab60db602ad85c080ab602e202ad80c080ab6112a02ad837b80ab6047602ad80d780ab6035a02ad845080ab60dca02ad85ed80ab615e602ad810c80ab619ae02ad86c780ab61aee02ad82c68157a054302a10156c0abc055b09630156c22fc0b1100b38008802ce0ada00b38064802ce0a8600b38663802ce01ca00b38030802ce021200b380a7802ce042e00b3863f802ce0b7600b386d7802ce1b4200b382b7802ce12b200b382ae802ce0ab200b382aa802ce174e00b38605802ce179a00b3812e802ce055a00b3815d802ce02ea00b385cd802ce0c4a00b38239802ce043a00b3860c802ce048200b3805980b4e112a02d3810280b4a055b056d0156c150c055b0cc70156c1784055b01090156c053c055b05bb0156c3684055b0c0b0156c2f34055b01e70156c3474055b0b810156c05d4055b07070156c0c8c055b038b0156c2cec17e1001182b6800460192001182a180046198e0011802e800460212001182dd800460ade001184ac800460aba001185d380046179a0011810a8004612e2001180ce800460b32001183838004606460011815d800460aa6001185dd8004603ce001183cc8004601260011833d800460cfa0011800881e0203cf01e300f3c082c0ded) (ReplayFast.packedGroup 3 0x9c10042c155c010b092b0042c154c010b04ed0042c31ac010b0bbb0042c0f14010b07690042c32ac010b00830042c021401930d710064c1ce4116900a380458028e000e00a385e68028e0ade00a386058028e18fe00a382b68028e174e00a386318028e00c600a3802f8028e00ba00a3812e8028e198e00a382a38028e1a4600a380598028e13fe00a3805180faa016700070059c1c8c0167056d0059c15bc01670ba70059c2f340167025d0059c096c016703e90059c15c4016700710059c2864016707490059c2464016706730059c1774016704290059c16340167055f0059c156c016705570059c154c01670bb90059c2404016705d10059c109c140d00a382b68028e198e00a382a38028e0436))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x430042c2f34010b056f0042c302c010b0daf0042c31fc010b056d0042c2e9c010b00110042c318c010b01050042c019c010b00650042c017c010b005d0042c0184010b04590042c0424010b014f0042c16ec010b0da10042c096c010b008b0042c001c010b07630042c028c010b02390042c14c4010b0b7f0042c24bc010b03eb0042c156c010b) (ReplayFast.packedGroup 0 0x10b))))
def a3 : List (Nat × Nat) := [(8,0xe2833815009f0420138030011), (33,0xe283381920a804f821009c011), (60,0x5f01f80f8078033815005c0270134082028), (66,0xe283f019c0a804f821009c011), (69,0x38a0fc07083781a80ce06402a014008402700f8050019), (89,0xe284a023011007c033819007802700a4032011), (243,0x1e20e106f0324182099), (336,0xba4555067026009c018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5450056c29c4015b0a7d0056c2f7c015b0ce70056c22d4015b055b0056c1c64015b071b0056c218c12b9008582b680216029a008584b5802160086008582dd802161b5e008586d080216015a008585c080216010a010982a3804260a8a010986ed822d2010b056d0042c0534010b0da10042c25ac010b0daf0042c16ec010b00430042c02b4010b0b810042c15bc010b025d0042c0214011500c9812d80326172e00c984ef803260ab600c9841b820e2018705e705c2402b60ada00ad86d0802b6016600ad85f6802b6029a00ad84b5802b618fe00ad82b7802b6174e00ad85e6802b6181600ad822b802b600b600ad8034802b600ce00ad8031802b612b200ad82ae802b60ab200ad82aa802b604b600ad8463802b6054200ad815d802b6057a00ad82a9802b6004600ad82ab802b6106a00ad82ad802b6015a00c385cb8030e02ee00c383138030e166600c3810c82a720167014d0059c25ac016701730059c242c016706270059c04b4016701290059c2bb40167013704af402b6057a00ad8011836f20117014d0045c25ac01170d1d0045c05f416e5008585f6802160ada008580a68021612d60085863f802160ade008585d380216179a00858605802161b5e008580218021608ae0085802d80216022a0085807280216017e008580358021600d2008580338021600c600858391802160b5a008582b2802160b76008586d08021604420085812e8021604b60085811d8021616e20085803c802160b1a00858383802160abe008581c8802160ab6008582ab802160aa600858463802161a7a0085868e802160e360085841b8021602e2008580be802160eaa0085841c80216106a0085838e8021616de008584ef802161b7a0085821f80216112e00858461802160b6a008583558021618b2008584b9802160d76008582508021601de05a2803cc177400f30783003cc1e6400f30749003cc210400f3084b003cc2cec00f30943003cc1a0c00f3056b003cc1cfc00f30909003cc125c0d09004380088010e18fe004382dd8010e1b5e004386d08010e0442004382b68010e0ade004384ac8010e0aba004382ac8010e174e004386058010e179a0043812e8010e04b6004382ca8010e0e4a004381348010e0aae004384b58010e029a004385f68010e0ab6004382cc8010e0abe004385388010e1b72004382c68010e008600798159801e61a7a0079868e801e6170200798194801e602fa0079822a801e616e60079802d801e60476007985b4801e6017e0079808a801e606920079842083112008707250021c155c0087055b0021c157c0087058d0021c177400870db90021c29c40087056d0021c0044008702690021c05340087034d0021c0a9400870c7f0021c16ec00870daf0021c36840087056f0021c2e9c00870c0b0021c2f340087025d0021c096c00870c630021c041400870043003cc0d4400f30085003cc2da400f3008b003cc150c00f309cd003cc331c00f3034f003cc01cc00f30881003cc01e4015b03530056c349c015b00f70056c21ac197d007982b6801e60a8600798663801e6029a007986d0801e60ade00798676801e616ea00798120801e2010b00430042c0d44010b0bcd0042c15bc010b0c0b0042c36bc010b0c7f0042c15b4010b0ba70042c318c010b01050042c02fc010b005f0042c086c010b07250042c155c010b055b0042c157c010b058d0042c29c4010b00110042c09a4010b014d0042c25ac010b09590042c1574010b05590042c1654010b0da10042c0974010b025b0042c0d24010b00850056c13c4015b0cc70056c028c015b00730056c02b401670cf30059c14fc016703530059c254401670ced003c4010e179a004382b78010e1816004386d78010e18fe004382b68010e174e004386318010e017e0043802f8010e00c20043810d8010e0e4a004382ab8010e0ab6004382af8010e0b1a004385388010e0022004381348010e029a004384b58010e12b2004382ae8010e0ab2004382ca8010e0b76004386d08010e04ba0043812d8010e008600b381a4802ce010a00b38663802ce00e600b38051802ce19e600b381a9802ce154a00b386b8802ce178a00b3810e802ce05ba00b3847e80cb20147056d0051c331c0147056f0051c2e9c01470c0b0051c2f340147025d0051c096c01470a9f0051c021c014700830051c2e6418210085810d802160e4a008582ab802160ab6008582af802160b1a00858605802160ade008582b68021604ba0085812d802160472008582a18021614b60085866880216066e0085816e8021606a600858036802161b3a0085804f802160e7e09448021c29c40087056d0021c0974008709c50021c2da40087092f0021c07b40bf90011863f800460b76001186d7800461b42001182b6800460ade001184ac800460aba001182ac800460aaa001185d3800461816001185e68004604ba0011812d80046042e0011808480046029e001180088010e0436004386318010e0086008580428028e040a00a3860d8028e014600b38392802ce066e00b381a9802ce0aae00b38298802ce00de00b38660802ce0ab600b382a3802ce03da00b385fe802ce0abe00b38691802ce0cce00b381a5802ce069e00b38636802ce018600b3841d8305a01470bcd0051c15bc01470c0b0051c31fc0147056d0051c2e9c01470c630051c018c0147005f0051c01740147025d0051c028c016705310059c3304016709ff0059c151c01670d2300594028e04b600a385e68028e0ade00a386058028e18fe00a382b68028e174e00a386318028e00c600a3822c8028e000e00a3862e8028e183600a381028028e01ca00a3802f8028e00ba00a383968028e04ba00a382ba8028e0e2e00a381f68028e0ab600a382c68028e0aae00a382a98028e177600a3805180326198e00c982a38032603da00c985fe803261a4600c983338032607ca00c9805980326047600c9841d822b2014705530051c0814014704ef0051c086c01470ba70051c08e4014707690051c31c4014700870051c020c1821) (ReplayFast.packedGroup 3 0x6300aac017c02ab072300aac097402ab025b00aac13c402ab019d00aac055403c7024d00f1c036c03c700d900f1c2e5c03c70dc900f1c156c03c7016300f1c2dc403c70b2f00f1c1c6c03c7083700f1c20e403c70b8700f1c15c40eb5019d86d980e2202ab0c7f00aac15b402ab056f00aac2e9c02ab0bcd00aac302c02ab045700aac016c02ab00bf00aac01a402ab006700aac018c02ab005f00aac1cb402ab025d00aac096c02ab0dbf00aac042402ab055b00aac157c02ab057500aac163402ab006d00aac286402ab009f00aac1cfc0d2d010982da804260aae0109838d80426106e010982a9804260eaa0109841a804261182010986de804260aa209628056c302c015b02470056c151c015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19d806c80676172e019d86e4806760eb6019d82ad8067602c6019d85b88067617a6019d82b8806760e36019d841b82e1a02ab0daf00aac31fc02ab056d00aac15bc02ab0ba700aac2f3402ab0c0b00aac010c02ab045700aac016c02ab011500aac2fb402ab0da100aac16ec02ab00b300aac02b402ab008500aac053402ab096b00aac01a402ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19d85f680676029a019d84b58067618fe019d82b780676174e019d85e6806761816019d86d7806760086019d822b8067600b6019d8034806760e46019d812e8067601b6) (ReplayFast.packedGroup 0 0x19d8126806760ada019d82a180676198e019d82f0806761b42019d82dd806760166))))))
def a4 : List (Nat × Nat) := [(8,0x71419c0a804f821009c011), (33,0x71419c0a804f821009c028), (60,0xd6217e0b805801fc0f007002000a004501f00c0052020), (66,0x1c5070033815009f048821009c018), (69,0x3901bc0d4068031418209f04c8244108041), (81,0x343974038a0e4070035019c0cc050026012208e042014409c03e), (86,0x38a17e07f03941c00ce05b02b809c03e), (89,0x3781a80c105b827c122084), (97,0x8003c41dc0d406283041600a004c824411c084), (100,0xe2a1c509403f81e00ce05b02b815006f01c00c005e029), (132,0xc6813609704a016c0ae05401b808a03e01c00c005e029), (170,0x7141fc0e0067032015009f04882100fe04e), (206,0x1c507f039019c0c9054027c12208403f81bc09c02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f0019c2e9c00670bcd0019c302c00670daf0019c010c006704570019c016c006700670019c0044006705bb0019c3684006709590019c1574006705590019c1554006700850019c2334006702650019c0a3c0067025f0019c154c006708bf0019c2bec00670a350019c155c0067055b0019c157c00670a6f0019c29c400670db90019c1634006705dd0019c00cc014701730051c028c015b02730056c02b4019302150064c1d840193024d0064c2e5c01930b5d0064c16e4019308d506a4402b6051a00ad863f802b60ada00ad82b7802b6174e00ad85e6802b6181600ad822b802b600b600ad805f802b600c200ad86d0802b612b200ad82ae802b60ab200ad82aa802b604b600ad868e802b604c200ad805680326127e00c986b88032619a200c98148803260fb600c9853a80326014200c98057803261b3e06948056c2334015b05530056c155c015b055b0056c157c015b058d0056c0a34015b0c7f0056c15b4015b056f0056c2e9c015b0bcd0056c302c015b04570056c016c015b00bf0056c018c015b005f0056c0974015b025b0056c0a54015b0b970056c02b4019300c900aac09fc02ab006d00aac286402ab009f00aac1cfc0d2d00c98466803260aa600c982ab803260ab600c982af803260b1a00c982ee803260e9200c986dc8032614e200c9863f803260ada00c982b780326174e00c985e680326181600c9822b8032600b600c9808a80326017e00c980328032604ba00c9812d803260a8600c986638032600e600c98679803260e7e00c9843a80326129600c984a98032604e200c984ab803260ad200c985f98301a015b058d0056c31fc015b056d0056c15bc015b0ba70056c2f34015b0c0b0056c115c015b005b0056c0454015b00e50056c02fc015b025b0056c01e4015b09370056c150c153d00a382b68028e02e600a382c68028e18fe00a382b78028e174e00a385e68028e181600a3822b8028e00b600a3808a8028e01ca00a3805f8028e1b4200a3812d8028e12e200a385a28028e17b200a3803c8028e126e00a382a182a7a006700110019c0214006708cd0019c154c006705570019c156c0067055f0019c1634006705dd0019c36e400670a710019c0a3c0067028d0019c31fc0067056d0019c15bc00670ba70019c2f3400670c0b0019c36bc006700430019c115c0067005b0019c0454006701050019c03cc006700e50019c02fc006700650019c018c006705bb0019c25640067055d0019c15640067025b0019c17dc006700a30019c05d4006709710019c3774006700ad0019c0a54006707d90019c0a44006700330064c2c0c019300790064c260401930aa90064c27ac126d00338008800ce0b76003382b6800ce02ea003386d0800ce12e20033868e800ce04c2003382fb800ce119a003382a9800ce0aae003382ad800ce14e200338537800ce0ade003384ac800ce0aba003382ac800ce0aaa00338132800ce117e0033812f800ce146a0033863f800ce174e003385e6800ce1816003386d7800ce00860033822b800ce00b600338035800ce00ca00338031800ce163a003382cb800ce127a00338405800ce0ba20033801980326166600c980c7830b200670c7f0019c15b40067056f0019c256400670bcd0019c09ec00670aad0019c00cc019308df0348402b60ada00ad80ba802b61b4200ad84b8802b61a3a00ad8466802b60aa600ad82ab802b60ab600ad82af802b60b1a00ad82ee802b60e9200ad8538802b6051e00ad857d802b60ade00ad84ac802b60aba00ad82ac802b60aaa00ad8605802b6179a00ad812c802b6127e00ad8582802b61ae200ad8668802b6052200ad86a3802b60fb600ad8253802b6133200ad83ae82292014700850051c0044014705f70051c2334014705530051c155c0147055b0051c157c0147058d0051c1774014707490051c36e401470a710051c29bc0147056d0051c15bc014709590051c1574014705590051c1554014702650051c22fc0147025f0051c28d40147028f0051c2bec0147028d0051c31fc01470ba70051c2f3401470c0b0051c36bc014700430051c115c0147005b0051c01a4014700670051c018c014705bb0051c3684014702730051c1e1c01470dbd0051c093401470b970051c2d74014705b90051c3184014701770051c2354014702910051c351401470d470051c2f4404f50085863f802160ada008582b780216174e008585e6802161816008586d78021600860085822b8021600b60085805f8021600d200858396802160b76008586d08021604b6008584b580216029a008585f6802160166008580428028e043600a38051802b602ee00ad849f802b619a200ad8313802b6166600ad811c802b60a6200ad810c802b61aee00ad82af802b60aea00ad82c6802b619da00ad82ee802b60f0600ad83cc802b6153e00ad83a4802b60ae200ad8050802b60f9600ad804481a52014700850051c15b401470da10051c16ec014700b30051c2fb40147014d0051c25ac01470c7f0051c15bc01470ba70051c2f3401470c0b0051c36bc014700430051c115c0147005b0051c01a4014700670051c018c0147005f0051c0184014707230051c16b4014705650051c028c015b040f0056c245c015b03930056c0eec015b056b0056c371c015b00230056c1d24015b00c90056c36f4015b05dd04b94028e1b5e00a3863f8028e0ada00a382b78028e174e00a385e68028e181600a380218028e08ae00a3802d8028e022a00a385f68028e1b4200a382dd8028e016600a380568028e010a00a3810d8028e029a00a384b58028e017e00a380348028e00ce00a380318028e12b200a382ae8028e04ba00a3812d8028e02aa00a382a18028e198e00a382f08028e00e600a380f18028e1b7e00a380ce8028e021200a382ad8028e0abe00a382c68028e19e600a386228028e014601e582cd8154a03c7025b00f1c097403c7056d00f1c150c03c70cc700f1c01cc03c70bed00f1c15bc03c7095900f1c157403c7038900f1c1c1c03c7072f00f1c1cfc1b69) (ReplayFast.packedGroup 3 0x5b0042c01a4010b05bb0042c3684010b00850051c352401470d450051c18ac014705f70051c09ec014702530051c008c112d008580088021600660085860d8021605260085849f802160522008582b68021602ee00858466802160aa6008582ab802160ab6008582af802160b1a008582ee802160c02008586dc8021614e200858537802160ade008584ac802160aba008582ac802160aaa0085813280216117e0085812f80216146a008581478021615f60085863f80216174e008585e6802161816008586d78021600860085822b8021600b6008580728021600ce008582dd802161b42008581268021615f2008583b0802160fba0085810a8021615160085868e8334200670c7f0019c15b40067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8582ad8021614e2008582b6802160066008580a7802161b42008582b78021612b2008582ae8021602ee008580428028e0b3200a385828346a010b00330042c15b4010b02010042c05dc010b00110042c2334010b05530042c155c010b055b0042c29c4010b0c7f0042c15bc010b0ba70042c2f34010b0c0b0042c36bc010b00430042c115c010b) (ReplayFast.packedGroup 0 0x85800880216119a008582a9802160aae))))
def a5 : List (Nat × Nat) := [(25,0x7141c00ce054027c10804e), (66,0xe283fc19c0a804f824010804e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e985e6807a604ba01e980f2807a60b2601e98197807a6074201e982ab807a60aa601e98683807a6118201e9802d807a60aa201e98031807a600ce01e98034807a612c600c880f2c117403cb01df00f2c045400b501e385928078e1b22079880efc157c03bf056100efc16b403bf076500efc2bf403bf0af500efc1e6403bf08fb00efc1f7c03bf086f00efc224403bf074b00efc164403bf077b00efc2bec03bf057d0426402b60ade00ad82b6802b612b200ad82ae802b60ab200ad812e802b61b4200ad82dd802b6008600ad8008802b617c600ad8045802b61b3200ad8019802b60abe00ad82b0802b60b5a00ad83b2802b6029a00ad85c8802b619be00ad85f2802b617da00ad84b3802b61b5e00ad85d3802b6181600ad85e6802b60b3200ad838c802b60aa600ad8683802b60e4a00ad82c9802b6118e00ad802d802b6022a00ad80568077e164a01df84378077e164e01df84488077e049a01df857a8077e033a01df847d8077e0f9e01df81ca8077e0fbe01df83bd82132033b056300cec2e9c033b005b00cec0394033b006300cec017c033b025b00cec058c033b077300cec15d4033b0bd700cec1c9c033b015b04be4058e143207b88056c0454015b01050056c0394015b056d0056c15bc015b09590056c1574015b05990056c154c015b072f0056c2e9c015b0c0b0056c2f34015b025d0056c096c015b05dd0056c1e0c015b0bbb0056c1d24015b0b2b0056c0934015b0afd0056c2bd4015b08fb0056c15ac015b08490056c2844015b0a230056c263c015b07d90056c15a4015b05bd0056c2fcc015b03850056c2ffc09e1004380198010e1b42004380088010e0ada004380a68010e17220043866f8010e17ca004385f68010e1b5e004382b78010e12b2004382ae8010e174e004386058010e179a0043812e8010e048e004382a38010e0a8a004384718010e14ee004386708010e0bba004384598010e0f060043852b8010e008600ad838c802b60bd200ad8397802b60b2600ad822b802b600b600ad8034802b600d600ad80568058e11f60163867d80552015b014d0056c077c015b01630056c33bc12fd004382b68010e0ade004384ac8010e1b42004380088010e029a004385c88010e04ba004385f68010e0a8a004382a38010e19c20043852b8010e0066004384718010e0f16004381238010e17ca004382dd8010e1b5e004382ae8010e0ab2004385d38010e1816004385e68010e015a00438021806760b2a019d8392806760dc6019d8389806760aae019d822a806760b26019d802d80676087e019d8018806761416019d80328067600ce019d8035806760cfe019d829e80676009e019d801580676005a019d821680676133a019d83cb80676092e06928021c16ec008700110021c00cc008708e30021c02b40087056d0021c15bc008709590021c36840087014d0021c2e440087025d0021c2fb4008705450021c151c00870ce10021c295c00870cdf0021c1e0c00870a770021c36bc00870ba70021c302c00870bcd0021c010c033b015500cec1e64033b01df00cec058c033b0cef04bf4055608ae0155802d8055601ca0155812d805561446015582ba805560e5601558047805561036015585eb80556115a015584a880da2015b05dd0056c107c015b078f0056c0934015b05b70056c36440f31004382b68010e0ade004384ac8010e1b42004380088010e029a004385c88010e04ba004385f68010e0a8a004382a38010e19c20043852b8010e174e004385e68010e1816004386d78010e08ae0043802d8010e00d2004380338010e00c6004380198010e11c6004382ee8010e083e004383c78010e17ca004382dd8010e04b6004380568010e0212004383cc8010e049a0d908019c3684006700110019c15b40067014d0019c2e4400670be50019c2fb4006709670019c16ec00670daf0019c15bc00670ba70019c302c00670bcd0019c09740067025b0019c156c0067071d0019c155c006707190019c1c6c006708370019c1174006707250019c11540067043f0019c016c006700630019c019c006700690019c01ac006701090019c203c0067024d0019c086400670d8b0019c189c0067021d0019c05e40067017d0019c013c00670ce90019c08a4006708670019c241c17c5001182dd800461b5e001186d0800460ada001182b780046174e0011860580046179a0011812e8004604b60011863f8004600860011822b8004600b6001180318004600ce00118034800460066001180088055617da0155805980556010a015582a3805560a8a015585388055614fa0155866380556179e015582ad805560bba015583c7805560a620155847d80556083e015581bf802b60b6e01088042c25ac010b014f0042c2da4010b008b0042c0214015b06250056c189c015b0b6b0056c0644015b06670056c2dec0c5d008580c08021602fa0b788008c15b4002300330008c053c00230c7f0008c15bc00230ba70008c2f3400230c0b0008c36bc002300430008c115c0023005b0008c01a4002300670008c018c0023005f0008c0184002300110042c16ec010b09590042c1574010b05590042c1554010b08cd0042c0994010b028f0042c097c010b05530042c22fc010b0afb0042c28d4010b05570042c156c010b055f0042c29bc010b0db90042c1634010b05dd0042c0214015b00a30056c09cc015b0b970056c1d84015b00ad00aac05cc02ab05f70064c008c1b7900ad810a802b60ada00ad82b7802b612b200ad82ae802b60ab200ad82aa802b604ca00ad845f802b604be00ad851a802b608ae00ad86d0802b6174e00ad868e802b6173600ad8313802b6166600ad8130802b60fb600ad853a802b6043200ad813d802b60cea00ad84f981e4201470c7f0051c36840147056d0051c15bc014709590051c1574014705590051c155401470ba70051c05d4014709710051c347401470b9b0051c1894014706270051c0984014707db0051c29d40147021d0051c0864014706f30051c1ad401470cc70051c150c04fd) (ReplayFast.packedGroup 3 0x81f011ec252c047b0569011ec094c047b05710104c139c148101ed8011807b6106a00c880f4c2fb403d3056d00f4c15bc03d30ba700f4c302c03d30bcd00f4c097403d3025b00f4c155c03d30d0700f4c1c9403d3005b00f4c018c03d3006700f4c01a4021101e380568078e0ade01e382b68078e12b201e382ae8078e0ab201e3812e8078e1b4201e382dd8078e008601e380088078e17c601e380458078e1b3201e380198078e029a01e385c88078e17ca01e384b38078e1b5e01e380f1807a6049a01e982af807a60ac201e982d6807a615fa01e9847d807a60e9601e9857d807a60afa01e983b3807a60e9a01e983cc807a6111601e9866f807a60ada01e982b7807a612b201e985d3807a61816))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23d822e808f600b6023d8072808f61092023d808a808f6020a023d802f808f6029a023d84b3808f604ba023d82a9808f6118e023d80ce808f60bba023d83c1808f60e92023d82b5808f6047a025f83cf8097e184e025f81088097e0432025f831a8097e02fa0626811ec1774047b0749011ec1e3c047b024d011ec093c047b073f011ec2c4c047b) (ReplayFast.packedGroup 0 0x8f6049a023d812d808f612b2023d82ae808f60ab2023d86cc808f6174e))))
def a6 : List (Nat × Nat) := [(8,0x38a0ce054027c10804e), (25,0x197038a0a804f824410804e), (33,0x7141ca0a804f824410804e), (66,0x1c80e106f035018a0c104f8244108041), (81,0x1c508e04601bc0ce057828013e0900420138070010), (86,0x71415009f048821009c02e), (100,0x55409b04b82500b603700f807003701800bc052004), (170,0x6b132e87141980c805602000e206e030815008203e01e00c0052020), (177,0x1700940460100071037012408a04101800a4040019), (206,0x1ac0cba5f80e2833c1820a00488210100071037010407c03c01c00c0052019), (239,0x32e87142fc0ef072038019e08003801b807c03b), (241,0x71415009f04882100e004e), (242,0x197438a0ef072038019e08003801b808203e01d80e0060020), (244,0x18d038a0b6054024410806e02700f807002f), (246,0x55409b04b82500b6037011407c03801b80c005e029), (260,0x7e83e41ec0f007783141820a8), (286,0x32e97e038a0fe07783801bc0d4068033c1820a804f826012208404001c408203e01d80c005e029)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1838c800060aa600018393800061b2e000182c980006119a00018461800060842000180008068e11d601a385d98068e13ca01a386908068e0b3e06a2801ac259c006b0d8b001ac0684006b021d001ac115c006b0ba7001ac2564006b0a57001ac016c006b0115001ac0394006b00bf001ac0174006b025b001ac085c006b0147001ac05dc006b0173001ac05ec006b0079001ac00d4033d01a1809880686026601a184af8068603420aec80cfc154c033f08cd00cfc1c9c033f0d9700cfc2ebc033f000b00cfc1dcc0e390035810e800d608ae0035852b800d600b600358035800d600c6003582ae800d60ab2003582ab800d60b36003582ad800d60b2600358011800d6087e00358518800d61116003583b9800d611d60035854e800d60dda00358027800d615d60035849e800d6006a019f80cf8068e0346026585918260a042f0967010bc362c042f021d010bc115c042f0ba7010bc2564042f0a57010bc016c042f0115010bc0394042f00bf010bc01ac042f0063010bc0174042f0d89010bc0884042f055d010bc1564042f025b010bc3474042f0627010bc2bfc042f0a6b010bc062c042f0265010bc01e4042f0557010bc156c042f0593010bc157c042f088b010bc1dcc042f0561010bc085c04d305970134c272c04d300310134c2d5c04d3022f0027408f608ae023d83c9808f604ba023d8278808f60472023d84b3808f60442023d84ac808f60aba023d82ac808f6174e023d812d808f602e2023d85c8808f61a3a023d857f808f60326023d80c5808f619ba023d86a2808f600b6023d802e808f600c6023d805f808f601ca023d808a808f600f2023d8132808f6047a05988132c154c04cb07270132c35f41199023d84ac808f60aba023d82ac808f60aae023d82ad808f60abe023d8445808f60ee6023d82b0808f6042e023d82cb808f61396023d82cd808f618ce023d8634808f60996023d825e808f614da054a810bc2e9c042f08cd010bc340c042f01f9010bc27fc19fd0043812e8010e1b42004382788010e0b76004380088010e12ce004385968010e038e004380e48010e0476004382e48010e1b46004380158010e1b5e004381108010e0ada004382b78010e12b2004382ae8010e0ab2004385d38010e1816004385e68010e04b6004382ca8010e0e4a004384668010e0b32004380218085e09d2021782f78085e02e2021786d68085e1722021786818085e0b9e0217821a8085e031e021786318085e00c20217802e8085e00ca021780f18085e0e26021784f28085e1572021786908085e15b60217800a8085e177a0217800d8085e0842021782d0834e203c7096900f1c1f9403c701a305754010e0022004386d18010e0ada004382b78010e12b2004382ae8010e0e4a004382cc8010e0aae004382dd8010e12ce0043812e8010e1b42004382788010e0b92004383c98010e165a004380e38010e0392004380de8010e1566004380158010e1b5e004382ac8010e174e004386058010e179a004382c98010e008601e380f18085e097a0217827b8085e12be021782a58085e15da0217828e8085e026e0217832a8085e0cb60217812a8085e04520217855d8085e09c2021780b98085e1216021784aa8085e031e0217826782b8203c7056d00f1c2f3403c7056f00f1c2e9c03c7095900f1c157403c7055900f1c368403c70daf00f1c16ec03c7001100f1c00ac03c70da300f1c259c03c7025d00f1c13c403c705c900f1c2cb403c701bd00f1c072403c7072500f1c166403c7055700f1c164c03c7004300f1c13ac03c7045d00f1c156c03c7055f00f1c158403c7059500f1c233403c701c700f1c2f2403c705db00f1c08ec03c7023900f1c088403c70c0b00f1c096c03c70d8900f1c362c03c700ad00f1c2b8403c70c4700f1c135c03c704d900f1c136c03c704c500f1c300403c7095f00f1c30a403c70c3100f1c068403c7061f00f1c192c03c7088b00f1c1dcc03c70aed00f1c357c03c7013300f1c318c03c708c300f1c017403c7005f00f1c215c03c70ae300fc402b6031e00ad80be8189a008705950021c259c008707130021c00cc00870d8b0021c087400870baf0021c04c4008701330021c257c008701a10576400ce097a0033827b800ce12be003382a5800ce15da00338285800ce026e003383688196a005700110015c259c005705bb0015c36840057025d0015c010c00570be30015c00ac00670b190019c2cb409e1002b812e800ae0ada002b86d0800ae0022002b85f6800ae04be002b80f1800ae015a002b82b7800ae12b2002b82ae800ae0ab2002b82dd800ae0086002b85f1800ae0116002b86cc800ae029a002b85c8800ae17ca002b810b800ae1b5e002b8110800ae174e002b8605800ae179a002b812d800ae049a002b80f4800ae0b26002b822e800ae00b6002b8032800ae00ce002b8034800ae00d6002b8072800ae0b6a002b8424800ae0066002b82ca800ae0e4a002b82cd800ae087e002b811e800ae0432002b83fa800ae101e002b8250800ae005602658016809960e2602658018809960cfe0265845780996009e02658216809960d42026584ce809960f6605a4812fc053404bf0b91012fc056c04bf0c41012fc25f419c1023d85f2808f612b2023d82ae808f60e4a023d82cd808f6087e023d822e808f617c6023d80a6808f61722023d84b3808f60ab2023d86c5808f60c4e023d810e808f602fa023d8027808f6147a023d801881c4a006700ad0019c36bc0067024d0019c2f340067056f0019c15b4006709590019c1574006705590019c097400670da10019c16ec006700430019c004400670be30019c022c00670d990019c2e9c00670c0b0019c053400670b910019c2f94006701e90019c164c0067045d0019c016c006700670019c16d4006700690019c018c00670af50019c078c00670033011ec337c047b0217011ec0884047b025b011ec08f404bf059b012fc2ac404bf0023012fc1e5404bf042f012fc2a7404bf0835012fc1d5404bf0425012fc167c0d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a380b9805a2006b0959001ac1c64006b0593001ac1174006b01c7001ac0724006b0d8b001ac02b4006b021d001ac2b84006b0c47001ac133c006b04d7001ac08a4006b004f001ac10fc006b0aab001ac05cc02d5000182b78000600860001822b800060022000186d1800060b76000184b38000604ba000186d08000609e2000182e4800060f260001859680006038e000180e4800061792000182ed800060476000180de8000615660001811c800060056000186d7800060442000182b68000612b2000182ae80006174e0001860580006179a0001812d80006047a0001852b8000600660001802d800061b16000180308000600ba000180328000600d60001810e8000603420001801a800060b32) (ReplayFast.packedGroup 2 0xd60392003584ac800d6174e0035838c800d60b260035822e800d600b600358035800d6006a004d825e8013609ee004d84af801360a96004d8576801360a3a004d809b801360caa004d832d8013604aa004d811480136009a01a383e08068e045e01a385558068e09c2))))
def a7 : List (Nat × Nat) := [(0,0x1c507703901900ac054027c10804e), (21,0x38a0a804f824410804e), (25,0x6a03281900c705d02b815809f04b8238118084), (26,0x3781b80d406883341940c806383141820ba05702b414c09f047021010004101f00e006002e), (33,0x1c507703901900a804f821009c028), (86,0x3781820b104f825811c041), (207,0x35817e038a11005d02b0138090028013007c03001780a404001a), (208,0x35019e0c704f8274136084), (241,0xec072033c19a0c705d82c015a08c), (303,0xd406783141820ae056827c122084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79880eac155c03ab0d5b00eac154c1b2501bd82ca806f61b26071280b2c2c3402cb01b700b2c0594037b01d900dec2f840b8d01bb857f806ee12ce01bb868e806ee0d8a01bb8284806ee16ee0d7880d1c15140347054700d1c14240347050700d1c00040347002b00d1c00440347096700d1c16ec03470da100d1c15bc0347056d00d1c0974034701db00d1c068c0377012f00ddc347403770aff00ddc1b1403770b7700ddc06ec037b066100dec36041af101bb8015806ee0a8a01bb82a3806ee002201bb8000806ee03b601bb830a806ee12ce01bb86d0806ee0ade01bb82b6806ee04ba01bb849f835ca025f05090097c141c025f01770097c05d40cc100018015800060022000184b3800060b76000186d7800061b42000182b6800060ade000184ac80006174e0001860580006179a0001812e800060002012f8283804be0a12012f82a3804be0a8a012f8288804be0a1e012f8286804be025e01bb80db806ee1b1201bb86c5806ee015a01bb810e806ee034201bb80d6806ee0bce01bb80eb806ee0c2a01bb811d806ee034601bb84cb806ee168601bb85c8806ee17ba01bb80bb806ee02f201bb80bd806ee14aa01bb853c806ee14ae01bb8306806ee037601bd802d806f608ae01bd822a81b8a0377095900ddc295c0377006b00ddc0394037701bb00dec156c037b071d00dec219c037b071b00dec10fc009d01bb82a2806ee0a8e01bb8123806ee11c601bb82ee806ee0f3201bb83a4806ee131a01bb8609815c2036f04bd00dbc13dc0a95012f812e804be0002012f8286804be0a1e012f8289804be0a22012f82a2804be0a8e012f8284804be0a0e012f8015804be0022012f84b3804be0b76012f86d7804be1b42012f82b6804be0ade012f84ac804be1816012f85e6804be17de012f80ea804be0476012f80d1804be1722012f85c9804be161a012f80d2804be02ee012f80bc804be02f6012f80c0804be02fa012f852a804be006a012f826f804be0c2a012f80d6804be02ea012f853c804be1b16012f852b804ba035b04c7064a404be0a8a012f82a3804be12b2012f82ae804be0ab2012f85d3804be04ba012f810c804be025e01ad86cc806b60d8a01ad802d806b618e201ad8034806b601ca01ad86bb806b611c601ad82ee806b60f1e01ad83cc806b60e9201ad84c6806b60d0201ad8341806b614a201ad83c4815a2025f01270097c04bc035b0aed00d6c13f40c7101a585c88069612ce01a5857f8069611e6062480d1c063c0347014f00d1c064c034706e7030a400d60302003580be81b9a0003002b0000c0044000309670000c16ec00030da10000c2f340003056f0000c15b40003025d0000c368c00030001001ac150c006b0b1f001ac176c006b0bc9001ac0694006b01af001ac06b4006b01ab001ac2fbc006b0bdb001ac00d4034701a300dbc06f4036f01b700ddc257c037701b900ddc06ec041f0aed0107c2bac041f04f9032e406de025201b78095806de15da01b78281806de0a0201b780db8083e15d6020f832e8083e0dae020f80bb8083e154a020f80c9832da037b096700dec362c037b06a700dec131c12bd01a384b38068e008601a386c58068e098e01a384798068e192a01a3857f8068e0a1601a380b981b4a008704bb0021c257c008706d50021c06e40087012d0576400d612ce003582f7800d602e2003585c8800d615fe003580c7800d60326003586a2800d6009a0035801a8010e008601a382928068e15d601a383058068e0a3e01a385518068e097601a386d581b5200870b910021c063c008709670021c010c0347070100d1c14bc0347015300d1c25a403470c9500d1c12ec1b15004385c88010e0326004380b88010e12ce004380d18010e12be0043825d8010e1b16004385518010e192a0043828f8010e0a5a004384e181b4a006b0171001ac3514006b0b91001ac17bc006b0967001ac010c006b003500dec1c04037b01a300dec257c037b062100dec04ec037b012b00dec2224037b050105764068e02e201a3857f8068e09d201a382568068e026a01a380dc8068e037601a385d28068e111201a383238068e09a601a3832f81b22009b04c102e94010e02e2004382928010e15d6004383088010e0cba004380218013609e6004d827c801360b52004d809a8362a00870aed0021c1b5c008704cb04a4400d602e200358274800d612d200358570800d614c600358256800d60c4200358267800d60a5e0035809d800d618a200358280816a2000300110000c368c0003002b0000c259c000305bb0000c36bc00030da10000c15bc0003056d0000c0974000304f10000c2cb4000305c90000c0724000301c70000c1e4c000300430000c0004006b00350026c2e44009b018f00f1400d60ada00358275800d60ade0035822b800d604ba003586d0800d609e2003584b3800d6165a003580e3800d60392003582ed800d60476003580de800d61566003582e4800d60472003584ac800d6174e00358605800d6179a0035812d800d6006a004d80268068e1b1201a386c58068e015a01a3810e8068e034201a385708068e188e01a382678068e09ae01a3826c8068e09b601a381118068e045201a382628068e180201a384af8068e0d9e01a3849a8068e185201a386188068e041e01a3825c8068e049601a3802d8068e0db201a380308068e00c601a380358068e02d201a380d18085e1462021783fc8085e0ee6071c80d1c15740347059b00d1c1c6c034705f700d1c154c0347055b00d1c164c034708c700d1c230c0347089100d1c1dcc0347088b00d1c23ac034705eb00d1c22bc034709bf00d1c1fc4034704a302d3405a60bfe016980b9805aa009b09670026c12f4009b04f70026c257c009b054b0026c2bb4009b050b0026c1474009b01370026c1954009b01690026c1b1c009b04e10026c242c009b05ff0026c01340347018f00d1c133c15c101698275805a612ce016980a5805a61652016985c0805a60302016980be805a60d9601698570805a609b6065e8026c05cc02d1) (ReplayFast.packedGroup 3 0x16586cc8059603460165812e805960a2601658288805960a8a016582a3805960a0e01658126805960056016586d780596174e0165860580596179a016580fd805961b020165866e8059600b60165802f80596022a016580dd80596031e016580a7805960baa016580c580596150a016580ea80596043a016586c5805960432016580b28075e0a8201d780eb8076e0ab601db82ab8076e0aa601db83928076e1aaa08cc80ebc151403af054700ebc091c03af08e300ebc29dc03af078300ebc1e6403af0be900ebc05540dc501d584ac807560aba01d582ac8075604ba01d582a3807561b0201d5866e807560a8a01d585d380756037a01d580ea8075e0ab601d784718075e14ee01d783c18075e02aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8cd000cc231c003308c3000cc230400330d55000cc001c00330435000cc154400330431000cc1b7400330a7b000cc258c00330469000cc11bc0033001b000cc006403770ca500ddc2a5c0e9d016586d0805960ada01658008805960002016580978059615fe016582dd8059612ce0165868e805960d8a016582b78059612b2016582ae805960ab2) (ReplayFast.packedGroup 1 0x33005b000cc019c0033005f000cc017400330061000cc155c00330719000cc154c00330725000cc16d40033))))
def a8 : List (Nat × Nat) := [(0,0x38a0ee054027c10804e), (12,0x35798d01e00e006f03301900be05702a013e09c04c024011c080037011408203e01e00e0060020), (26,0x3c41ca0cf062830417e041), (33,0xd4067832c15c0a8053827c12e084), (38,0x1980cb04e024011a084), (151,0x1e00ef072830417e09f), (178,0xe283c01ca0af054027c10804e), (180,0xe283041700b7059029813e096), (209,0x7141ca0d1054027c10804e), (210,0xde06a033c1960c105f028013e084), (214,0x75033019609b), (219,0x73032018e097), (222,0x17e81580a804e026012008002080f805001a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x773010bc0cf4042f0a65010bc31a4042f073f04ae4083e022a020f80728083e017e020f81228083e04b6020f803c8083e13ee077280fdc017c03f7006100fdc233403f708c700fdc230c03f70dd900fdc10d403f705cd03b94031e0aa600c783928031e1aaa08cc8005c15bc0017056d0005c25640017055d0005c1564001705bb0005c0044001709670005c368400170d1d0005c366400170aff0005c0004001700190005c2bd400170afd0005c368c0017024d0005c00ac00170daf0005c088400170ba70005c302c00170bcd0005c09740017025b0005c2bac0017061b0005c092c0017000b0063c2e44018f0b930063c189c018f00cf0063c0864018f023b0063c2f24018f0d370063c2f6c018f01fb0063c0204018f00c70107c0304041f05dd0107c22cc041f005b0107c1d24041f00e50107c15ac041f05710107c2124187501fb800c807ee000201fb8008807ee15fa01fb830d807ee179a01fb82b7807ee0ada01fb86d0807ee12ce01fb8005807ee04ba01fb82dd807ee019e01fb85e4807ee1a6e01fb85ed807ee047601fb85c9807ee172201fb8575807ee049601fb84ac807ee0aba01fb82ac807ee1a3a01fb86cc807ee15fe01fb857a807ee1b4601fb8126807ee1b5e01fb8110807ee174e01fb8605807ee037601fb80b2807ee018201fb80728016a018f09590063c1574018f05590063c3664018f025d0063c13c4018f02390063c2bd4018f024d0063c2e9c018f00810063c0304018f005b0063c018c018f00e500d14030612b200c182ae80306089600c182278030608c200c1822e80306192200c1817a8030618e602f28040c2bf4010300810060c016c0183086d0060c117405e10081857e8020611f60081857a80206049a0081812d8020600d20081805f80206022a008186bb802060abe008180ef802060ac2008181ee8020605820081852f820c2001700010005c006400170aeb0005c14ac001705230005c149c0017024b0005c15bc0017056d0005c25640017055d0005c1564001705bb0005c0044001709670005c368400170d1d0005c366400170aff0005c0974001704f10005c08e400170afd0005c368c0017024d0005c00ac00170daf0005c0884001705550005c2e9c00170c0b0005c2f340017025b0005c063c0017014f0005c064c0017012f0005c031c0017023b0005c071400170c470005c181c00170cdd0005c30c40017005b0005c017c001700630005c0204001700e50005c03cc001701650005c068c00170a670005c075c0017000b0060c0b84018302fd0060c0c54018300c100fdc2b0403f7002703a34002e12b2000b82ae8002e0ab2000b86cc8002e0346000b8005807ee03b601fb816c807ee07ea01fb84e380d7203b7048f00edc123403b7049300edc226403b705ed01af4075e147e01d785268075e0ab601d784db8075e0aae0c1c80b2c15b402cb056f00b2c2e9c02cb0c0b00b2c2f3402cb025b00b2c06ec02cb084900b2c1a0c02cb068100b2c294402cb0d0103dd4031e0ada00c782b78031e002200c780008031e003200c7812e8031e1b4200c782788031e032600c780978031e029e00c785758031e0a4600c780d98031e049600c784ac8031e0aba00c782ac8031e0b7600c784b38031e1a3a00c786cc8031e15fe00c7811c8031e15fa00c786d18031e049a00c780158031e1b5e00c781108031e0aaa00c785d38031e181600c785e68031e04b600c780ec8031e046a00c780db8031e1b1600c7810e8031e02ca00c780638075e0b9e01d7802d8075e00c201d7802f8075e00c601d780408075e01ca01d780058075e037601d784248075e03aa01d7861c8075e058e01d783bf816ba03ab07e300eac1c2403ab024100eac084c0cb101bb820c806ee07de01bb81aa806ee13fe02d68005c25640017055d0005c156400170d990005c1554001701a30005c07540017000b00ddc0254037702c900ddc06ec067501d5813680756187201d584e380a0a0017000b00eac0cec03ab02b500eac0024130d000b80dd8002e0a76000b816c8002e00160a6080ddc001c037709c700ddc1be407e901a3851b8068e0d0601a385288068e148a01a382ad8068e0aae01a3838c8068e0aa601a383928068e119a01a384638068e000e0a4e8063c158c018f05550063c3244018f0ac10063c232c018f05530063c1654018f00070063c155c018f055b0063c15d4018f0a430063c27fc018f05670063c26dc018f030f0063c0264018f00c700d1c027c10a9016582b680596029e016582b78059612b2016582ae805960ab2016582dd805960022016584b3805961b420165868e805961b32016580008059600320165857a8059615fa01658126805960056016586d7805960442016582aa80596174e0165860580596179a016582ee805960f1e016583cc805960f06016583a4805960ad6016582b8805960b62016580b28068e192201a385608068e119601a382ca8068e013201a380508068e10c208ac80b2c15b402cb056f00b2c2e9c02cb0c0b00b2c2f3402cb025b00b2c173c02cb086d00b2c018402cb00e500b2c045402cb09ed00b2c212402cb073f04a5404be15fa012f812e804be17fe0c28800cc0044003305bb000cc36840033056f000cc15b40033025d000cc141c00330545000cc1434003301a3000cc0064025f00350097c033c025f018f0097c064c161500cf84b38033e034a00cf83138033e036e01d8800cc09740033050f000cc151400330547000cc223c00330509000cc141c00330001000cc09340033002b000cc004400330967000cc16ec00330daf000cc36840033056d000cc15bc00330959000cc157400330559000cc2e9c00330c0b000cc2f340033025b000cc04bc00330d1d000cc2bfc00330d99000cc059400330661000cc24fc00330d73000cc35d400330641000cc22ec0033005b000cc0394003300190067c156c019f08e30067c1774019f078f0067c1e0c019f07990067c1d24019f0c210067c15a4019f0cfd0067c1a04019f083d0067c033c0669) (ReplayFast.packedGroup 4 0x2f82b6800be0ade002f86d0800be0b76002f8008800be0002002f800c800be1b46002f84b3800be1a3a002f8015800be0c46002f8005800be048a002f811a800be0432002f828c800be0a36002f84ac800be0aba002f82ac800be1b32002f857f800be04ba002f8278800be0472002f857a800be15fa002f8126800be1b5e002f8110800be0aaa002f85d3800be1816002f85e6800be04b6002f810b800be00b6002f8436800be0896002f8226800be1922002f83ed800be0faa002f82a9800be0b2a002f804c800be000e002f82ab800be0cea002f82ad800be005e00df805d8037e01be010d8086808f61022023d803c81dca042f0239010bc15b4042f056f010bc2564042f055d010bc1564042f0555010bc302c042f0bcd010bc0974042f005f010bc085c047b023b011ec0264047b0a37011ec0764047b07d7011ec1f6c047b05dd011ec0704047b01bf011ec1f9c047b0749011ec028419fd0235828c808d60a2e0235828d808d604ba02358278808d615fa023584b3808d61b12023586c5808d60c4202358097808d612be02358523808d6026e0aec810bc2e9c042f00bf010bc096c042f0841010bc0394042f0849010bc0454042f005f010bc2564042f055d010bc1564042f0d99010bc031c042f0557010bc156c042f020f010bc1654042f08cd010bc231c042f08c3010bc07ec042f0435010bc1734042f07e7010bc164c042f))
def a9 : List (Nat × Nat) := [(5,0xe283981900be054027c10804e), (12,0x38a0e5054027c10804e), (23,0x1c506402f815009f04201c40c204e), (64,0x38a0ef072038019e0c805d02d815c0a804e0260100070030814008203e01c00c0040016), (96,0x1fc0f806a033c1820be05d02d815c0a804e021010007102080f406001e), (99,0x2fc046015009c04c0240070016), (103,0x7303781a80d006783201820be050027c10804e), (151,0x1c508003e41de0e40678334182041), (178,0x38a17007c03c01c80e006402a013006e03501800a004e), (209,0xd601c50b804a01f00c805702a013009004001c40dc06a0308130070030), (221,0x3e01e00e006402a01300800380180060020), (234,0x4701d80d0066832808203c0100074034019), (235,0xe283e01e00a804e026012007003501980c204101f00f0060020), (237,0xbc04a01f80f005402000f2070033811c070030), (253,0x32e974038a14104e02601200610260104076038), (263,0x32e87142820fe07802000e206e030814009804101f00c0052020), (282,0x38a0ef07383901c00de06a033c1900c105702a013e09804b0220108041)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3d00b2c039c02cb0453050b4032e179200cb855a8199a012f056d004bc15bc012f0011004bc0004012f0019004bc0974012f0da1004bc13c4012f000b004bc0604012f012f004bc05cc012f0171004bc051c012f0239004bc2bd4012f0afd004bc368c012f024d004bc00ac012f0967004bc16ec012f0daf004bc2564012f055d004bc1564012f0ba7004bc302c012f0bcd004bc00bc012f0247004bc016c012f005d004bc018c012f00e5004bc032c012f0519004bc06dc012f0aeb004bc362c012f024b004bc0874012f01a1004bc0594012f0245004bc09a4012f0265004bc243c012f0271004bc025c04eb03ef013ac0e5404eb0355013ac272c0779009783c18025e04b6009784248025e012e02758388809d607e6027583b9809d6074e027585c48159a04e3090f0138c06ec04e301bd0138c10f404e10165800080596003201658065805960a3201658575805960a560165829180596036e016582b6805960ade0165812e805961b4201658278805960016016580b880596005e016585d380596179a01658605805961b5e016580088059603020165809780596048e0165802d8059601ca016580798059600c6016580be8059602f2016580b98059615ea0165857e805961b4601658126805960056016584ac805960aba016582ac805960aaa01658531805960efa016584b28059609b2016581118059609720165836c805960376016580b2809d604e20275814d809d60fae02758140809d6053202758377817da04e300970138c0e0404e302c70138c0ce404e30c3d01d34032e0ada00cb82b78032e04ba00cb800c8032e1b4200cb82788032e001600cb80b88032e005e00cb85d38032e179a00cb86058032e1b5e00cb80088032e000200cb80c08032e025e00cb81238032e00b600cb80728032e00c600cb802e8032e02fa00cb80bd8032e02e600cb80a38032e15fa00cb86d18032e049a00cb80158032e12ce00cb82dd8032e12b200cb8065809c60386027180ec809c60476027180e4809c6038e02718134809c615c202718531809c609b202718295809c60d9e027183d7809c6098a027185a98192a04d302450134c099404d302690138c0c9404e303390138c232404e30a09018f409a60482026984f7809a6087a026984cf80fba04cb03970132c0d6404cb03f10132c0efc04cb0805020c4091e08ae0247822d80d62048b08cd0122c0a5c048b02750122c2a0c0531024181b980906115a037480e1c259c038701b500e1c06c4038701c30120c06fc04830aed0120c1e9c131500cb82b68032e0ade00cb812e8032e003200cb86d08032e09e200cb80058032e02e200cb80178032e002200cb80008032e030200cb80978032e02e600cb80a38032e15fa00cb81268032e12ce00cb82dd8032e1b5e00cb84ac8032e0aba00cb82ac8032e174e00cb86058032e179a00cb86cc8032e00b600cb80728032e0196024180b2809060476024180ec80906036a024180d88090613160aec80b2c2f3402cb0c0b00b2c15b402cb056f00b2c2e9c02cb01bb00b2c256402cb055d00b2c1a0c02cb068100b2c0594048304970120c126404830d010120c2aec0e4900cb82b78032e0ada00cb84ac8032e0aba00cb82ac8032e1b3200cb85d38032e179a00cb86058032e1b5e00cb812e8032e003200cb86d08032e09e200cb80058032e02e200cb80178032e00b600cb80728032e00d600cb80008032e002200cb857e8032e030200cb80978032e037600cb80158032e0c4600cb80bc8032e028e00cb86d18032e049a00cb84b38032e0b7600cb810b8032e047a00cb80ec8032e047600cb844f8032e0d0600cb83408032e02ca00cb810e8032e01960241824b80906093202418680809060bd60330811ec05e4047b0147011ec0974047b04f1011ec06cc047b06b3011ec2bac047b0141011a4085e03e2021786368085e03b2021780e08085e038609e28017c2564005f04610017c118c005f045d0017c295c005f03db0017c273c05dd000b812e8002e0032000b86d08002e09e2000b811c8002e0022000b80008002e15ea000b857e8002e1b46000b80158002e12ce000b82dd8002e1b5e000b82b68002e0ade000b84ac8002e0aba000b82ac8002e0aaa000b85d38002e1816000b85e68002e1a3a000b857f8002e1b32000b83118002e0016002f8124800be0a2e002f828c800be005e0217806f8085e046a0217810b808f600b6023d8230808f608c6023d83ea808f60622023d816f808f605f6023d8104808f613fe030e810bc1c84042f0783010bc0864042f024d010bc0974042f025b010bc017c042f00e5010bc0454042f010d010bc031c042f0557010bc1664042f055b010bc157c042f0a49010bc1dcc042f086f010bc1584042f07a9010bc16b4042f00cb010bc125c042f0591010bc1804042f0749010bc30cc042f0569010bc2534042f0209010bc163c042f0571010bc04b4042f0ac502cd40436061a010d816b80436086a010d835a80fba01bf0967006fc368401bf056d006fc097401bf014f006fc2f2401bf01a500ec400be0016002f8124800be0056002f82dd800be0022002f84b3800be0ada002f86d0800be1a3a002f8311800be0ade002f84ac800be0aba002f82ac800be1b32002f857f800be04ba002f800c800be09e2002f811c800be0002002f857a800be15fa002f86d1800be049a002f86d7800be0aaa002f85d3800be1816002f85e6800be04b6002f8122800be046a002f810c800be005e00df83cc8037e11f600df806f8043600be010d805f80436022a010d853380436018e010d82ab804360ab6010d82af8043603be010d851f804360ee6010d8521804361122010d8437804360ac2010d82c9804360902010d82b3804360b02010d85c88043615f6010d83ef804360276010d82be804360ef6010d8514804360b7e010d8342804360fa6010d812a8043608ee010d84558161201bf005b006fc21b401bf044d006fc1f6c01bf07d5006fc0bf401bf02e5006fc26cc01bf0071006fc1d441761) (ReplayFast.packedGroup 4 0x367056d00d9c15bc03670bcd00d9c302c03670daf00d9c16ec0367001100d9c259c0367002b00d9c00040367001900d9c368c03670afd00d9c2bd40367025d00d9c3684036704f100d9c002c0367017100d9c05cc0367017900d9c05f40367018100d9c04bc0367014700d9c032c0367009700d9c088c0367016500d9c25640367055d00d9c156403670d9900d9c08e40367024d00d9c155403670ba700d9c096c0367050b00d9c092c0367052700d9c06cc04cb05230132c181c04cb01d90132c196404cb01b70132c084c04cb0d8b0132c087404cb01a10132c24d404cb0c310132c016c04cb00610132c017404cb005f0132c039404cb01a30132c299c04cb02450132c19cc04cb067b0132c108404cb07510132c26cc04cb01d504ba409160fae0245838481f6a0447025d0111c3684044704f10111c259c0447056d0111c070c044701d90111c1eb4044701b70111c2bac04470d8b0111c148c044701a10111c1964044704bf0111c257c0447098b0111c12e40447064b04ad4059612b2016582ae805960ab2016585d3805961b32016580b28088e119a022382fb8088e0aa6022382ca8088e0f0e0223859c8088e153a0223811180916127a0245810c809160efa024586c5809160a560245826281b3a02cb009900b2c025402cb02c900b2c0e0c02cb033b00b2c0fdc02cb03f500b2c0f1c02cb03a900b2c117402cb))
def a10 : List (Nat × Nat) := [(5,0x7141900be054027c10804e), (23,0x38019a0c105d018008203d), (75,0xe283801900a804f82100c004e), (101,0x8003901c20de06a033c19a0c5050023810804e), (111,0x38a0e4070837819e0c605f027c10804e), (134,0x4601e00e0064027013007003000e0040016), (178,0x12807f03e01e00ef06f03341900c105e02e816c0b005702a013e0980480238100061028810407c030), (217,0x38a12807583701a00c8054027c10804e), (225,0x3781a80cf066832c18a0c1050027c132084), (267,0x4001fa0de067833418c0c5050027411c04e), (273,0x7141f00ef07203801bc0dc068033c1900a004f826410804e), (286,0x7141de0e407003781a80cf06583201820bf05702a013e09d04c0220108041), (288,0xb803e01e00e005602000dc06002800c0058029), (290,0xba411c04e026012003c010006802000c), (291,0x1f00e00540180082039)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x898126802260b76008986d7802260ada008982b780226174e0089860580226179a0089812d802260aae0089838c80226106e008982a9802260e4a0089804480236011a009780cf8025e00c60097803380422011b056f0046c1104011b04610046c011c11850089812d8022600d2008980898022601c60089805e80226033e0089803c8022608ba008983b981c720093000b0024c0044009300010024c006400930af50024c2bf400930da30024c09340093002b0024c16ec00930daf0024c15b40093056f0024c256400930ba70024c302c00930bcd0024c09740093025b0024c01cc009300890024c067c009304410024c1114009304610024c1174009305930024c1c74009305570024c1c6c009308370024c157c009305530024c1c94009305610024c230c009300470024c038c009300bd0024c020400930a8d03404011e0a86004784b38011e1b42004782b68011e04ba004780248011e008e008d810c8023604a6008d86c5802360342008d8098802360266008d86c38023615da008d80ec80236035606688044c096c011300630044c019c011300690044c0224011b05610046c157c011b055b0046c155c011b07190046c1c6c011b07250046c115402110089808a8022601ca0089805f8022600d20089802e8022604b60089812e8022600e60089847b802260aba008982ac802260102008983408022610360089806680226151a00898046802260112009782ca8025e0e4a009783588025e119a009782ab8025e0b32009782cd8025e0cf6009783a88025e0ab6009782c98025e08aa009785dd8025e0fa2009785b28025e0b660097805a834aa010305ad0040c1d94010308fb0040c1f7c010309b70040c1dec010308310040c14fc010300a5039d4009e0d02002785468009e01a207128005c0044001700010005c006400170af50005c2bf400170da30005c09340017002b0005c259c001705bb0005c36bc00170da10005c15b40017056f0005c25640017055d0005c156400170c0b0005c2f340017025d0005c13c4001702390005c002c004f01470013c05c4004f01730013c05e4004f017b0013c0604004f017d0013c04bc004f00cb0013c025c004f00270040c08ec010301c90040c0714010301c70040c0204016f07a7005bc0504016f0cdd005bc02dc02cb060700b2c197c02cb087900b2c137402cb04f300b2c192c0f5d00b785d3802de04b600b78618802da02830c4700a0c21ec0283052b00a0c1364028306cf00a0c1ebc028304c500a0c2d4c0c9500b7812d802de033e00b7805f802de108200b7808a802de01ca00b78033802de028200b782af802de112200b783b9802de148600b782b0802de0ace00b780d1802de14fe00b7804e802de11b600b783ef802de016e016480d1c2b9c0347057100d1c15cc034709bb00d1c292c1455019f802d8067e11ae019f822b8067e08aa032a80b2c019c02cb00bf00b2c039402cb069500b2c1a5c02cb047500b2c050402cb077300b2c2a6402cb074900b2c23ec02cb0a7f02b8405060ab601418433805060e320141841b814f2010300110040c0004010300270040c07440103025d0040c006401030da10040c13c4010301c50040c0724010305bb0040c259c0103056d0040c002c010301470040c15bc010301810040c032c010300970040c04bc0103017d0040c05ec010301790040c05cc010301710040c2bd401030afd0040c368c0103002b0040c36bc01030c0b0040c2f34010306230040c02040283021700a0c172c0283098900a0c050402cb0aed00b2c08d414a5008183118020612b2008182ae802060ab2008186cc8020604ba0081827880206038e008180e28020604760081809780206161a0081811c8020615fa0081812680206174e008183628020602ca008185758020604920081811a802060432008180408067e033e01a383038068e0cbe01a3812a8068e09b601a3843d8068e19ba01a3802d8068e00be01a380348068e01ca01a380638068e1aee01a383418068e0d0201a3855d8068e09320a4480cfc1b14033f095900cfc1574033f055900cfc3664033f023b00cfc2c34033f025d00cfc13c4033f023900cfc2e9c033f025b00cfc1b0c033f093500cfc137c033f0c3100cfc016c033f06cd00cfc017c033f006300cfc0394033f0c4700cfc031c033f01a300cfc1a04033f022900cfc125c1575016580e380596038a01658293805960a560165830380596188e01658361805960d9a04de8013c0974004f0da10013c16ec004f00110013c259c004f00190013c13c4004f056d0013c002c004f01470013c15bc004f01810013c032c004f00970013c0004004f012f0013c05f4004f017b0013c05e4004f01730013c05c4004f02390013c2bd4004f0afd0013c368c004f024d0013c00ac004f0daf0013c2564004f055d0013c1564004f0ba70013c302c004f0bcd0013c096c004f01b10013c06fc004f01cd0013c072c004f01d90013c1eb4004f01b70013c2bac004f0d8b0013c092c004f05270013c14ac004f021d0013c0684004f04ff0013c298c004f0ab70013c2bb4004f0cdd0013c1944004f04dd0013c17ec004f0d990013c06f4004f005b0013c0174004f005f0013c018c004f00670013c01a4004f00bf0013c0394004f01150013c0594004f00790013c068c004f01d70013c299c004f002700cfc067c0367010900d9c305403670c9300d9c164c0367037700d9c10fc140501b1812e806c61b4201b182dd806c6002201b184b3806c6003201b18278806c60ada01b18005806c6028e01b182b7806c6030201b18065806c6000201b18097806c602e201b186d1806c6005601b186d7806c612b201b182ae806c60ab201b185d3806c6181601b185e6806c6044601b186cc806c60c4601b180d8806ce03b201b383d6806ce036e01b38575806ce1b1601b38293806ce0a4601b380d9806d6034201b58303806d600c601b5849a8016a0363014700d8c0974036304f100d8c259c036301b500d8c06c4047b023d0132c262c15d9) (ReplayFast.packedGroup 3 0x8980088022600020089800c8022615ea0089857e80226049a00898015802261b5e008982b6802260ade008985d3802261816008985e6802260112008d81cd80236064e008d838d802360bee008d81d880236075a008d822e802360ab6008d8107822a2011300490044c002c011305430044c08dc011300110044c0004011300190044c2bd401130afd0044c093401130daf0044c15b40113056f0044c256401130ba70044c302c01130bcd0044c096c011300890046c156c011b05930046c1dcc011b045d0046c0794011b019f0046c083c011b00e50046c03cc011b01150046c0d14011b084905f54022600920089800580226046e008980088022600020089800c8022615ea0089857e802261b46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56d0046c15bc011b09590046c1574011b05590046c1554011b0ba70046c302c011b0bcd0046c342c011b04730046c0b9c011b08cf021140226068e008982028022605160089816580226079e0089818180226000e0089822e82eb20093000b0024c150c0093056f0024c0124011300890046c115c011b0455019340226009200898005802260a86) (ReplayFast.packedGroup 0 0x11b025b0046c0974011b00730046c1784011b08f70046c3684011b))))
def a11 : List (Nat × Nat) := [(5,0x38a0c8054027c10804e), (19,0x35797e82e00f805602a0100071037014009a030), (35,0xe284d81de0de067832416c09f04e821009c03e01c00dc064026), (36,0x7141f00e005d02d815009f04201840a004e), (64,0x6af0b003f81f00f004001c00c2054028013408a020), (68,0x3f81f00cc05d02a013809804801f80c204c02080f8060020), (70,0x7142200fe06f02f815c09f04e023810807e030814009c04d02400f8052011), (207,0x5001f00b605402000c204101f00f0060020), (209,0x39f9abc2fc0fe07e03e00f006e03201840a803e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b18456806c6101a06f480b2c1d7c02cb075100b2c00f40f290141814b80506072a014181aa805061362014181de805060ea2014183af8050600460141801e81a62026300990098c23dc0263008f0098c002c026300110098c0004026300190098c2bd402630afd0098c368c0263024d0098c00ac02630daf0098c15b40263056f0098c25640263055d0098c2e9c02630c0b0098c2f34026300b50098c0234015d00b5814d802d60126041a8057c091c015f00af005ac0a5c016b0395005ac0d54016b09b1005ac0ef4016b0419005ac1d44016b0023005ac039c016b0699005ac29cc016b0067005ac110400b500af8049802be119a00af8135802be053200af82fb802be0f0e00af8062802be01ce00af855f82a6a0133008f004cc1e0c0133000b004cc150c01330237004cc004401330001004cc006401330af5004cc2bf401330da3004cc36bc0133056d004cc15bc01330ba7004cc302c01330bcd004cc0cfc013303ff004cc0fe4013303fb004cc1dcc013300c5004cc156c0133008d004cc0eac01330837004cc039c01330abf054d402360a86008d86d0802360ade008d82b68023609c2008d80b9802361726008d86548023615fe008c8047c002c011f05430047c0044011f00010047c0064011f0af50047c368c011f002b0047c259c011f05bb0047c36bc011f0da10047c0884011f056d0047c15bc011f09590047c1574011f05590047c2e9c011f0c0b0047c2f34011f025b0047c02bc011f008f004cc138401330173004cc1b6c01330b93004cc2bfc01330d99004cc03340133008d004cc32a40111008f857a8023e15fa008f81268023e12b2008f82ae8023e174e008f812d8023e016a008f804c8023e0122008f8047804c6119a01318419804c604fa013180f2804c60aa6013182ad8155a01330131004cc0264028308cd00a0c099c0283028900a0c17dc0283028b00a0c09e40283078700a0c0314028300e700a0c1174153501318419804c6068201318200804c6075a01318201804c6070e013181e6804c601ce01318011804c608ba0131844b804c600d2019e8089c302c02270bcd0089c15bc022701130098c04c40283009900a0c20cc0283034100a0c1004028303ad00a0c100c028302ff00a0c0e1c028303cd00a0c039c0283086d00a0c008c02830069044b404c60ada013182b7804c612b2013182ae804c60ab2013182aa804c6174e01318605804c6179a01318466804c604ce01318144804c6050e013182fb804c60fb601318145804c60f0e01318062804c601ce013182e782a6a0227056d0089c15bc022709590089c1574022705590089c1554022700910089c023c022705f70089c1f6c022708330089c09dc022700730136402d612ce00b58110802d612b200b582ae802d60ab200b580b8802d6172200b5868e802d615fe00b586cc802d6019a00b5805a8044e00be011380318044e01e601138089804c6013201318612804c6068201318200804c6000e0131837c80bfa022705590089c1554022708cd0089c099c022707d70089c0a24022702870089c17dc02270787055e4033612b200cd82ae803360ab200cd82aa80336174e00cd804880336010600cd804380336158200cd853a8303a015f02570057c002c015f05430057c08dc015f00110057c0004015f00190057c2bd4015f0afd0057c368c015f024d0057c00ac015f09670057c16ec015f0daf0057c3684015f02210057c15b4015f056f0057c2564015f055d0057c1564015f05550057c2e9c015f0c0b0057c2f34015f025d0057c0124015f01710057c2e44015f0d1d0057c2bfc015f018b0057c3664015f008d0057c025c015f00b70057c23dc015f00bd0057c154c015f05950057c1e1c015f05570057c1664015f055b0057c157c015f00730057c11cc015f0ac10057c001c015f0a210057c1d44015f09b30057c233c015f0ac30057c2fcc015f0c790057c0314015f0ac7054d401ce04b60073812e801ce00e600af82f0802be11ee00af82b6802be0ade00af84ac802be0aba00af82ac802be0aaa00af85d3802be181600af85e6802be0b9e00af8436802be015e00cd86858033600c200cd80318033600ce00cd8034803361a6200cd82da80336019200cd845f828d2017b025b005ec0974017b0073005ec1784017b08f7005ec3684017b0221005ec302c017b0bcd005ec15bc017b056d005ec2334017b0d0b0648402de12b200b782ae802de0ab200b786cc802de174e00b7812d802de0e5200b7805a802de017e00b78072802de01e600b7808a802de014a00b78420802de064200b781a3802de068600b781a0802de068a00b78158802de05b600b78562802de187e00b7857d802de0d0600b78340802de092e05b0805ac2564016b055d005ac2e9c016b019f005ac21b4016b044b005ac113c016b0c91005ac0c0c016b0301005ac31cc05fd00a5812d8029600c600a580338029600d200a5805f8029601ca00a5808a8029600f200a583b9802960ab600a5808481c62012f000b004bc150c012f002b004bc0044012f0daf004bc3684012f0221004bc15b4012f056f004bc2564012f055d004bc2e9c012f0bcd004bc166c012f05f7004bc154c012f0725004bc340c012f0c91004bc001c012f05cf004bc10d4012f0bad004bc366c075d008d82f7802360bfe008d8265802361292008d8576802360c8e008d80968023602ce008d854a80236135a008d8575802360a4606068024c002c009305430024c08dc009300110024c0004009300190024c2bd400930afd0024c368c0093024d0024c00ac009309670024c16ec00930daf0024c36840093056d0024c15bc009309590024c1574009305590024c2e9c00930c0b0024c2f34009300490046c05cc011b06db0046c2e4c011b0ca90046c2bfc011b0d990046c0224011b00970046c0184011b008d0052c0b8c014b03330052c09bc014b02b70052c02bc14710097802d8025e10da0097822e80bd2011b056f0046c0174011b00e50046c0234012f029d004bc27bc053d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x557007ac2bec01eb0751007ac156c01eb0d05007ac157c01eb0dad007ac158401eb0593007ac16b401eb045d007ac164401eb005b007ac039417e900e382f08038e049a00e384b38038e1b4200e382b68038e0ade00e384ac8038e0aba00e385d38038e181600e385e68038e01c600f58072803d600b600f58230803d608ba00f58023803d60b3600f581cf803d605d600f582a983202008f056d0023c15bc008f0ba70023c2f34008f0c0b0023c0394008f005b0023c03d4008f004700d8c008c03630ac901cb4038e115a00e380d880e5a008f056d0023c15bc008f0ba70023c302c008f0bcd0023c0394008f00e30023c03d4008f005b0023c1104008f04610023c2b24008f00470187406c60eda) (ReplayFast.packedGroup 2 0x1c70bcd0071c15b401c7056f0071c2e9c01c70daf0071c00ac01c700010071c093401c700110071c006401c70da30071c2bf401c708f70071c050401c702470071c002c01c705bb0071c088401c709590071c157401c705590071c302c01c700e3007ac165401eb0725007ac0c9401eb0357007ac232401eb))))
def a12 : List (Nat × Nat) := [(35,0xe285c41f00ef070037819e0c905b02b813e08403f81c40c004e01f00e006e029), (36,0x38a0f807002e815009f04201840a004e), (57,0x38a0b604801b80c204e026812007c03801b80bc05201d), (70,0x1c508003f41de0e4070033c1920b704f82100fe04e), (71,0x38a10007e83e01c00a804f82100c204e), (75,0x7141f00be05b02a013e084030814009c036), (76,0x38a10007e83e01c00a804f821009c04c), (82,0x38a14107f03c01c00b605702a010006e028013009003e01c00c0052020), (87,0x18d81f00f007002d815c0a804802000fe06e030014409a04101f00c0040004), (90,0x7f03c01c009003f01800a204d), (91,0xe283f81f00f007203801a80cf066030417c0b605702a013809804202000dc061028013009004101f00dc06001e), (94,0x2e8071419e0be04f8240108061027013409003e), (102,0x30414209c04c0240100061028813408a04101f00e006001e), (113,0x38a0f807002f016c0a804f82100fe060028013809a011), (137,0x1c507f03e01e00cc05d02d815c0a804e02400dc061028813809003e), (152,0x38a10007e83e01c00a804f82100a204e), (160,0x3c01c00b605702a012007003701800a004d01f00c0040004), (178,0x2aa01c40dc05002680f806e02f0148080022004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd805e8011a015f01530307402660a82009982658026602520099864c81b320113056d0044c15bc0113002d0044c05fc0113000b0044c150c011300110044c006401130da30044c0004011309670044c16ec01130da10044c09740113021d0044c04ec011300370044c04d4011308bd0044c361c0113019b0044c0764011301af0044c06ac011306210044c2a8c0113051b0044c26b401130aeb0044c1b4c0113052b04e1400de0ade003782b6800de12b2003782ae800de0ab200378016800de0296003786cc800de0292003782dd800de0022003784b3800de001600378046800de011e003782a1800de00020037800c800de15ea0037857e800de049a00378015800de1b5e003785d3800de1816003785e6800de126a0037802d800de01ca0037801b802261952008980248022605360089820d80226083a008983b880ffa0093056f0024c15b4009309590024c1574009305590024c00b40093014b0024c3664009301490024c16ec009300110024c259c0093000b0024c02340093008f0024c150c009300010024c006400930af50024c00ac00930daf0024c088400930ba70024c302c00930bcd0024c096c009300490044c03340111003782b6800de005a003780a4800de0b7600378008800de12ce00378005800de011a00378047800de0a860037811b800de00020037800c800de15ea0037857e800de1b4600378126800de0056003786d7800de006e0099808980122006f056d001bc00b4006f05d5001bc16ec006f0011001bc259c006f000b001bc0234006f008f001bc150c006f0001001bc0064006f0af5001bc2bf4006f0da3001bc0934006f002b001bc36bc006f056f001bc2564006f055d001bc2e9c006f0c0b001bc2f34006f00f5001bc23dc006f0047001bc02bc0169002d82dd800b60022002d84b3800b60016002d8046800b6011e002d86d0800b60032002d8361800b60002002d857e800b60a86002d8544800b615ea002d86d1800b6049a002d8015800b61b5e002d82b6800b60ade002d84ac800b60aba002d82ac800b6174e002d8605800b6179a002d812e800b61722002d85c9800b6005a00378576800de0c86003780cc800de0132003780ec800de0476003780d7800de00920037801b8048e048e0123810e8048e01ea0123847b8048e008e012380a08048e09aa012381188048e09da012382758048e144a012384508048e00b6012380de8048e01ca0240807ac0ffc01eb03fd007ac0fec01eb03cb007ac27f4075500998576802661726009985c880266161a009984b3802660a52009980d2802660b5200998264802660982009980d68026602f2009980bd8026602fa009982e58026614c6009986c5802660d9a00998093802660d8a04de8027c14540c39003782b7800de0ada003784ac800de0aba003782ac800de1b4200378016800de15da00378008800de12ce003782dd800de1b1600378093800de1b3200378312800de02f2003785c9800de172200378005800de011a00378047800de0a860037811b800de00020037800c800de15ea0037857e800de1b4600378126800de0056003786d7800de174e00378605800de179a00378024800de008e0037819f800de050a003781fc800de07fa0037805281eaa005b05bb0016c0044005b09670016c002c005b008d0016c023c005b00190016c0004005b056d0016c00b4006f01cf001bc14a4006f01d3001bc140c006f01b9001bc2bac006f0d8b001bc257c006f0515001bc048c006f04b7001bc1c3c0c6d002d804c800b60002002d8008800b60032002d857a800b6011a002d86d0800b60ada002d85c8800b601c6002d85c9800b60b76002d84b3800b60016002d8047800b61b46002d8015800b61b5e002d82b7800b612b2002d82ae800b6174e002d8605800b6179a002d812e800b60caa002d810e800b60266002d809b800b6126a002d84af800b60336002d80ec800b60476002d80d7800b60092002d8123800b600b6002d802f800b600d2002d8035800b6006e002d8575800b60da6002d8125800b60d4e002d810c800b60246002d8063800b61aee002d82cc800b60b36002d854e800b6005a0a48801bc1574006f0249001bc146c006f06a7001bc0864006f0123001bc031c006f0d77001bc155c006f0599001bc166c006f0a49001bc164c006f00370027c10fc009d00e3829381b2a013304f3004cc15b401330011004cc368401330b93004cc2e44013305bb004cc259c0133000b004cc02340133008f004cc150c01330237004cc000401330019004cc2bd401330afd004cc368c0133024d004cc00ac01330daf004cc15bc01330ba7004cc302c01330bcd004cc097401330b09004cc1904013304fd004cc13fc01330179004cc362c013300990071c076401c7023b0071c012401c700470071c091c01c7033f0071c0a1401c703f90071c0ff401c700a503d5402660336009980d38026603520099830481b1a011f05430047c3684011f056d0047c0974011f01dd0047c053c011f0b170047c28ec011f0b310047c069c011f04fd00ec402360032008d8008802361b42008d82b68023604ba008d80468023e029e0d348046c15b4011b04ef0046c002c011b00110046c0004011b00190046c2bd4011b0da30046c00ac011b0daf0046c3684011b056f0046c2e9c011b0c0b0046c2f34011b008f0046c091c011b00990046c23dc011b01310046c011c011b01730046c023401c70aff0071c0a6c01c703990071c231401c703130071c1d441a090047847b8011e0022004780008011e00320047857a8011e15fa004786d18011e049a004780158011e1b5e004782b68011e0ade004785d38011e179a004780a08011e008e00e3814d8038e078200e381cc8038e06b600e3846280592008f0bcd0023c15b4008f056f0023c2e9c008f0daf0023c00ac008f00010023c0934008f00110023c0064008f0da30023c2bf4008f08f70023c0504008f02470023c002c008f05bb0023c038c008f026b0023c0a64008f05f70023c011c13dd) (ReplayFast.packedGroup 4 0x1eb056d007ac004401eb0967007ac16ec01eb0089007ac362c01eb00cd007ac12dc01eb0001007ac006401eb0afd007ac013c01eb000b007ac066c01eb002d007ac052c01eb0da1007ac023401eb008f007ac04ac01eb064f007ac18dc01eb023b007ac1b0c01eb0149007ac1b1401eb05ef007ac026401eb0219007ac15bc01eb0959007ac157401eb0559007ac366401eb018b007ac175401eb017f007ac08dc01eb0da3007ac00ac01eb0daf007ac2e9c01eb0c0b007ac2f3401eb025b007ac1b3401eb09b5007ac137c01eb005b007ac30c401eb022f007ac017c01eb0069007ac031c01eb0557007ac166401eb055b007ac365401eb0773007ac02f4008d00cd82b680336003200cd86d080336011a00cd836180336005a00cd80a480336029600cd836280336002200cd84b3803360b7600cd8044803361b1600cd82f780336013200cd810c803360ade00cd84ac803360aba00cd82ac803361b3200cd82ea80336031e00cd80bf80336001600cd804780336000200cd857e803360a8600cd854480336009e00cd811b8033615ea00cd86d180336005600cd86d780336174e00cd860580336179a00cd812d8033612be00cd8363803360c3200cd827980336033200cd827a80336116e00cd831b80336099e00cd811780336047600cd805780336136a00cd802d80336186200cd802f8033600d200cd8063803360aae00cd82cc803360ab600cd86ca803360ee6))
def a13 : List (Nat × Nat) := [(22,0xe284001f00a8050027c10804e), (27,0x1c508003e01740a804f821009c01a), (35,0xe283e01c00bc05b02a013e084030014009c04d), (36,0x38a10007c02e815009f04201f80c204e), (39,0x1f00f007783a41c80a8), (68,0xe284001f00a804f826c10804e), (70,0xe284001fa0f8054027c10804e), (71,0x38a10007e03841bc0cf064827c11c04e), (76,0x3d01c80c105d82dc15009f04b825010803a), (87,0x3b01780bb05802b414808b), (102,0x1c508003e01760a804f821810804e), (113,0xfe07e03ec1de0ba), (122,0x1c508003e01760ac054027c10804e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x498395815d2008f0ba70023c002c008f05dd0023c1d24008f05710023c0314008f045b0023c1e3c008f00f30023c0634008f01930023c15ac008f0c350023c0804008f01fd0023c32f4008f0a130023c21f4008f0c030023c1e0c008f0cdb0023c02840585003f8079800fe00d2003f8033800fe00c6003f85d3800fe0016003f80c9800fe0b5a003f812d800fe0aae003f838c800fe0e36003f841b800fe0aa6003f8392800fe08aa003f841c800fe0212003f8672800fe0bf2003f806b800fe01a6003f806a800fe0402003f8525800fe186a003f85da800fe1276003f82b8800fe11a6087c801bc0414006f00f3001bc01a4006f0067001bc018c006f0ba7001bc002c006f0733001bc16b4006f0765001bc096c006f0833001bc1e64006f08fb001bc26dc006f0c7b001bc221c006f085d001bc1d2c006f055b001bc2bec006f0557001bc1c64006f071b001bc15f4006f0725001bc0424006f0999001bc1e74006f05df001bc30d4006f049b001bc1254006f0463001bc129c0d39001985d3800660016001980c880066030e001980c6800660326001980c0800660c0a001983818006604b60019812e80066032e0019825880066096a0019825980066095e001981108006612b2001982ae800660ab2001981278006619d6001981058006603fe00198101800661806001985a3800660d86001986a8800661b32001981178006611760019800c800de0a8200378016800de00b60037802f800de00d200378079800de020a0037808a800de006e003f810c800fe0a6a003f810e800fe02da003f8336800fe007e004782ad8011e0aae004782a98011e1b260726801fc1814007f0703001fc0974007f025b001fc30bc007f089b001fc3534007f05dd001fc1e0c007f0957001fc2354007f0749001fc33140ad10037812e800de04b600378063800de0aae003782cc800de0ab6003786ca800de185e0037844d800de1a9a00378463800de1186003783c1800de12ae0037821a800de014206768016c34fc005b083f0016c2354005b088702ad4006600320b0c8015c15b40057056f0015c064c005701810015c368400570aef0015c18140057011f0015c362400570c970312400660c0a00198381800661176001984ac800660aba001982ac800661b32001980c880066030e0019810680066174e0019812e8006604b6001986068006600220019802d8006600c20019802e8006600be001980318006600ca001980338006601e60019808280066022a0019800c800ae0ab6002b8617800ae1136002b86a6800ae0bba002b83c1800ae12ae002b846a800ae0e92002b8662815a200330557000cc1c6400330553000cc1c9400330727000cc031c003308cd000cc370c003308c1000cc230c0033043d000cc200c00330015000cc348400330acf000cc15440033096302e8400460c0a0011838180046189e0011867881c62001702070554400060ada000182b780006174e000185e6800060022000180008002e0032000b857e8002e15ea000b8005800ae0056002d85548329a0057000b0015c150c005700110015c0004005700190015c2bd400570afd0015c368c0057002b0016c259c005b05bb0016c36bc005b0da10016c0884005b056d0016c15bc005b09590016c1574005b05590016c2e9c005b0c0b0016c2f34005b002d001bc0604006f0193001bc3624006f0d1d001bc2bfc006f0625001bc2e44006f0b93001bc0864006f0d99001bc0874006f0037001fc017c007f005b001fc1184007f045d001fc030405e1003784ac800de0aba003782ac800de1b32003785d3800de018e003782ab800de0b32003782cd800de153a003782c9800de0876003783c3800de00460037822e800de1a0600378648800de00b60037821a800de00c200378379800de054600468016c002c005b00110016c0004005b00190016c2bd4005b0da30016c0934005b002b0016c259c005b05bb0016c36bc005b0da10016c0884005b056d0016c15bc005b09590016c1574005b05590016c2e9c005b0c0b0016c2f34005b008d0016c023c005b002d001bc05fc006f014b001bc0524006f0d99001bc0224006f0d8b001bc0864006f003f001bc24d4006f00370024c016c009304330024c01840093005f0024c019c009300690024c031c009305570024c16640093055b0024c164c009305b50024c157c009305610024c16b4009300470024c01cc0093059b0024c32a40093056b0024c0124012f074902c8401ce0bfe007383c38203a008f08cd0023c2304008f0d030023c3244008f0a5d0023c1544008f09bf0023c258c0ee9003f82b6800fe0022003f84b3800fe0b76003f8044800fe1b16003f810c800fe1b42003f8016800fe0292003f80a5800fe0d8a003f82b7800fe12b2003f82ae800fe0ab2003f86cc800fe031e003f80bf800fe0016003f8046800fe011e003f800c800fe0d86003f8000800fe15fa003f82a1800fe1512003f8027800fe046e003f857a800fe1b46003f8126800fe0056003f86d7800fe0442003f82aa800fe174e003f8605800fe179a003f82f7800fe0132003f8066800fe095a003f80cd800fe0256003f825b800fe0ba6003f8327800fe0c6e003f811d800fe01ea003f8115800fe14c6003f8114800fe008e003f804b800fe016e003f805e800fe0aa6003f82ca800fe0f0e003f8632800fe1562003f8039800fe007e00a5802080296158200a58503811ca008f056d0023c0044008f09670023c16ec008f00890023c362c008f00cd0023c12dc008f00010023c0064008f0afd0023c013c008f000b0023c066c008f002d0023c052c008f0da10023c0234008f008f0023c04ac008f064f0023c18dc008f023b0023c1b0c008f01490023c1b14008f05ef0023c0264008f056f0023c2564008f055d0023c1564008f0d990023c1754008f05430023c08dc008f0af50023c368c008f024d0023c00ac008f0daf0023c2e9c008f0c0b0023c2f34008f00470052c0cfc014b02850052c0fe4014b03fd0052c02940f55) (ReplayFast.packedGroup 3 0x3785d3800de0016003780c8800de030e003780c6800de0326003780c0800de0c0a00378381800de04b60037812e800de032e00378259800de095e00378399800de12b2003782ae800de006e003f801f8011e0ab6004786178011e1136004786a68011e0bba004783a48011e0ae200478023801260b32004982cd801260092008982b580226186a008981008022608c600898253802260f060089805382a3a009305dd0024c1d24009301150024c03cc009302590024c2b1400930cc30024c039c00930beb0024c11ec00930c490024c11b40e81004785d38011e00160047844d8011e0bba004783a48011e0ae2004783c78011e01ca0047812d8011e0e4a004780628011e008e0049865a8012611de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x105001bc00dc007f0d3f001fc0164007f0883001fc20fc007f0885001fc00b4007f07eb001fc156c007f0553001fc1c94007f08c3001fc226c007f05dd001fc1e3c007f0749001fc15c4007f056b001fc30d4007f00c5001fc0804007f01fd001fc32f4007f04a7001fc276c007f087d001fc300c007f0783001fc336c007f00a10161400de01e6) (ReplayFast.packedGroup 1 0x1bc2e9c006f000b001bc0634006f0193001bc1814006f0703001bc096c006f025d001bc065c006f04b1001bc12cc006f04af001bc2564006f055d001bc03cc006f))))
def a14 : List (Nat × Nat) := [(0,0x1c5054027c10804e), (5,0x2020f90608104060020), (8,0x32f07141fc0ba057021408203f), (12,0x1c508083c41bc0d406082b815009f0428200082030), (21,0x7142020cf057827c10a04e), (22,0x1c5080830416c0ae04281c008203f), (27,0x38a14108083c01a80c105b02b815009f0428200082030), (57,0xc6c5d10e284d815c0a802080ec06e016)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7490025c22cc00970aef0025c2e9c0097045d0025c10fc0097005b0025c01a40097006b0025c03cc009701150025c00dc0097056b0025c05dc00970af50025c29a400970d470025c278400970a2d047a400de087e0037822e800de08aa00378459800de0bba00378431800de188600378501800de113a003783cb800de0e820037823e827a2005700010015c1c0c005706050015c155c0057055b0015c30bc0057025b0015c0974005701970015c226c005705dd0015c161c005707490015c35340057056d0015c15bc005709590015c1574005705990015c006400570da10015c2bbc005704b30015c12bc005705590015c2e9c00570c0b0015c2f34005705ff0015c1384005701730015c266c00570b3d0015c36640057056b0015c34fc005708630015c00dc0057002b0025c1334009702310025c13bc009704e90025c06140097005b0025c15a4009705930025c0454009707bf0025c0124009702530025c2bb40097012d00b3400de0ade003782b6800de000200378302800de0e06003782ab800de0ab60037844d800de0bba003783a4800de1b420037800c800de04b60037812e800de032e0037859e800de0ad60037869f800de12b2003782ae800de0ab200378259800de095e003784cd800de1b32003780b9800de09c2003782ff800de185e003782c3800de1a9a003782c1800de0b3200378577800de096a00378255800de0952003785d3800de1816003785e6800de031e0037801b8012e0b26004b822e8012e00b6004b80358012e022a004b80248012e15da004b838f8012e025a004b807f8012e015a004b829a8012e1b52004b810e8012e045e004a8024c218c009305dd0024c1d24009308b30024c1e3c0093023f0024c13cc009307410024c2534009300fd0024c03e4009308f50024c15ec009305690024c03ac0093081f0024c1cfc009307830024c32ec00930af30024c19340c71003780c7800de02e600378270800de12b2003782ae800de099600378023800de006e004984888012615da004986148012602ba0c9c8015c1814005707030015c155c0057055b0015c226c00570c2f0015c25640057055d0015c1664005708630015c34fc005705590015c0974005704b30015c12bc0057099b0015c3664005701730015c13840057025b0015c3534005704a90015c2e9c005701950015c05240057014f0015c1e0c0057073f0015c00ac009305ef0024c132c009300370024c2bb4009301390024c252400930c830024c22ec00930255035f400de0996003780b9800de09c2003782ff800de025a0037837f831a2005708b30015c177400570c0d0015c164c00570a570015c016c005706bf0015c0454005700ff0015c03f4005706870015c1d04005700eb047a400661b42001985778006604b60019812e800660002001980cb80066096a00198259800660ada001982b78006612b2001982ae80066174e0019860580066179a001980c0800660326001980c680066030e001980c88006600160019801580066003200378016800de008e00378024800de0aae003782cc800de006e005780298164a0093025d0024c00040093056d0024c15bc009301930024c0644009300250024c00ac009301870024c3684009304b30024c12d40093025b0024c065c009301810024c063400930bcd0024c2e9c0093000b0024c302c00930aef0024c00b4009300470024c3034009309590024c1574009305590024c12bc0093099b0024c3664009300190024c1814009307030024c12c4009304ab0024c0884009305530024c1c94009307270024c2edc0093043d0024c2334009300070024c012400af0215002bc35ac00af003f002bc35b400af09f506b74012604ba004982b6801260ade004980c98012603220049801280126119a0049825980126095e004984cd80126030e004980c0801261b4200498577801260c0a0049812d80126032e0049825480126179a004986c4801260c4a004980968012615da00498580801260a06004986be8012604760d8c8012c2e8416d90013821e8004e1372001382c98004e0e3a0013868f8004e0e320013844d8004e0a62001382ee8004e0f1e001383cc8004e1776001381e48004e169a001382dc8004e01a2001380628004e004a001385ca8004e002605768023c17fc008f05ef0023c1504008f04cb0023c1b0c008f09490023c2bb4008f0c55056a400de12b2003782ae800de0ab20037812e800de096600378257800de1336003786cc800de0bfe00378302800de0e060037812d800de032e00378258800de096a00378106800de174e003782ab800de0b3200378649800de0ab6003782ee800de0f1e003783cc800de185e003783a4800de0b72003782b8800de006e004786068011e0b260047852b8011e00b6004780728011e008e00498626801261826004985dd80126042a0049811d801260ea20049831982332008f005b0023c1654008f05970023c24f4008f0bd70023c2e74008f072b0023c336c0ae9003782ff800de0bde003782a0800de099600378361800de129200378576800de18aa0c688016c0064005b0ba70016c002c005b01910016c061c005b06050016c1c0c005b025d0016c12c4005b04b50016c12ac005b02210016c2564005b055d0016c00dc005b002d0023c00fc008f05570023c166c008f055b0023c1154008f089b0023c016c008f05dd0023c112c008f044f0023c1184008f04630023c1174008f07490023c164c008f05710023c30d4008f0dad0023c31cc0f31003f85d3800fe0aa6003f8392800fe08ae003f802d800fe08be003f8230800fe0e4e003f86d682502005b0ba70016c002c005b01930016c1814005b07030016c0974005b04b10016c2564005b055d0016c34fc005b00570016c0164005b08830016c20fc005b08850016c00b4007f07eb001fc156c007f0553001fc1c94007f08c3001fc226c007f05dd001fc1d24007f0571001fc15ac007f0c35001fc0314007f0201001fc129c007f0783001fc2a4c007f08e9001fc1cac0ae9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2210015c15b40057056f0015c25640057055d0015c1564005705550015c2e9c00570c0b0015c2f34005705570015c16640057055b0015c30bc0057089b0015c3534005705dd0015c1e2c0057078d0015c1e3c005705830015c1d24005708bf0015c00ac009708850025c166c009704550025c012c011305930044c05c4011300570044c15ac011308630044c0224012f018f004bc0624012f07eb004bc025c0133005b004cc017c01330063004cc019c01330069004cc04540133095d004cc1cfc01330783004cc337c013300990050c1654014308cd0050c2eec0143075104724026602e200998577802660046009980f6802660d320099851a8026612c60099810a802661aa600998313802660b120099810c8281a012f04e9004bc2564012f055d004bc1564012f0555004bc1e34012f08bf004bc1e2c012f0ba7004bc1184012f0cdd004bc36b4012f058b004bc056c012f015d004bc1654012f0787004bc258c012f0785004bc1e64012f07ed004bc0bdc011b009300b24022610c6008982748022608aa008981108022612b2008982ae802260ab2008985d38022600b20089808a8022602220089802d8022608be00898230802261b5a008982ca802260b2e008982ec80226045205c2802cc05c400b304e9002cc177400b30749002cc257400b3073f002cc1e0c00b3014f002cc22e400b3054d002cc15c400b30825002cc039c00b3071f002cc11ec0d3d0057857a83512009704550025c17740097) (ReplayFast.packedGroup 1 0x15c006400570da10015c2bbc005700010015c1814005707030015c096c0057025d0015c065c005704b10015c12d40057020d0015c12a40057))))
def a15 : List (Nat × Nat) := [(9,0x65e2e807141f00f006603201740ae054026011408604000f007403801800b4052020), (12,0x38a10106782a013e04e), (18,0x19e0c50580280122085), (21,0x17e438a0cf05702a013e04e), (22,0x1c508083781a80c105b02b815009f0428200082030), (27,0x1ac438a17e09d04d816c08003f81900a804101f00ec06e02f), (31,0x5f80e285001bc0c105e02c015c0a8052023011408002080f806001e), (35,0x7141f00e406a030417c0bb05c02dc15c0a8052028013e094), (36,0xe5a6b10bf04001bc0db06a032014009804001fc0c805402700f807602f), (43,0x8003fc1c80de06a033c17c0bb), (44,0xdb66b10bf04001bc0c105d82d816009f04302000fe06e032015007c037), (70,0x15500e206e02680f806e02f0148080022004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb010002c221c000b085d0002c04e4000b08c30002c2974000b071d0002c219c000b079b0002c0014001b000d002cc1ab400b308eb002cc22bc00b3059d02324010600ce004180318010600be0041802e8010604ba00418257801060966004185db801061a7e0041822b801060c0a0041838180106041a004185d38010604b6004186e180106000e004184608010618ba004183b1801060aa2004184b1801060ea2004182118010616920041850c80106010e0041838b8010607be004182bf8010615f6004182ee8010610c609a28011c15bc0047056d0011c34fc004702590011c00ac004707250011c115c004705530011c368400470aef0011c0004004707330011c16b4004706050011c1c0c0047025b0011c0974004701970011c12cc004704af0011c0834004702210011c2e9c00470c0b0011c2f34004700230020c221c0083085d0020c156c008307190020c1c6c008308370020c00fc0083005b0020c01840083005d0020c017c008300630020c019c008300690020c01ac008301090020c3394008300db0020c03640083079d0020c2c8400830ceb0020c233400830041002cc026400b304e9002cc01641b590099812e802660966009982578026609ca009980a5802660db2009985d1802660432009985768026611260099811f802660942009980778026611ea0d2c802cc087c00b3071b002cc115c00b30ba7002cc231c00b30d55002cc201c00b30c3d002cc10d400b30c87002cc10e400b3073504c1401060ab60041841b801060e360041838c80106132a0041838e8010604320041844b801060f7a0041836c80106020e004184818260a007f0231001fc1184007f045d001fc36b40e39002382b78008e0ada0023869f8008e04b2002380158008e0e4a0023822b8008e1b42002385778008e0002002383028008e0e060023812e8008e09620023825a8008e0956002381108008e174e002386058008e179a0023812d8008e0bba00238011800fe0bc2003f8244800fe090a003f8243800fe00de003f81d1800fe06fa003f83fd800fe00c6003f8070800fe00b6003f8490800fe0462003f843b800fa0047056f0011c15b400470d3f0011c09640047002b0011c1c94004704570011c154c004700190011c368400470aef0011c0004004706050011c1c0c0047025b0011c0974004701970011c12c4004707330011c12a4004702210011c25640047055d0011c2e9c00470c0b0011c2f34004700230020c1c640083072f0020c012c0083005b0020c018c008300650020c01a40083006b0020c041400830041002cc339400b30799002cc33ac00b308cd002cc016401330089004cc02840133009906d640286109e00a18221821420133024d004cc177401330749004cc1e3c01330797004cc208c0133049b004cc12540133049d004cc239c01330727004cc057401330969004cc07dc01330569004cc1a7401330657004cc129c013300b1004cc15c401330783004cc07cc0ead008982ae802260e5e0089838c802260b26008985558022610a20089842c81e5a00b3055d002cc1cbc00b30719002cc177400b30749002cc1e3c00b30553002cc13bc00b304ed002cc13a400b304eb002cc15a400b308c3002cc164c00b30aab002cc1c9c00b300f9002cc214400b30859002cc10f400b3001504d2401060ade0041822b801060ada004185d380106179a00418605801061a7e00418110801061b4200418577801060aa60041838c8010600960041802d80106022a004180358010600d20041812d8010604ba00418302801060e06004182ad801061a9a004184ac801060aba00418397801060082005984668016612ba0059802c8022609da0089827480226012e08c2802cc096c00b3025d002cc181400b30703002cc1c6400b3055b002cc353400b30d3f002cc256400b3055d002cc1cbc00b30ba7002cc088400b3004b002cc016c00b30115002cc257400b3073f002cc1e0c00b3014f002cc01ac00b30069002cc018400b30583002cc12a400b30089002cc025c00b30171002cc016401330189004cc0264014304670050c11d40143047d0050c1c54014308710050c287401430ba30050c005c05710099838f802660e820099809c8026601de009984a68026608e20099812a80266008a0099811783142012f055d004bc1cbc012f0719004bc164c012f0aab004bc2274012f06bb03a0402260f1a00898460802260bba008983a4802260e060089812e802261b5a008982eb802260b26008983378022618e20089810e802260ad20089807c81c12009709590025c08c4009704610025c117400970dad02c94008e0056002382a98008e1776002383c78008e0bba002382b78008e0ada0023869f8008e0e4a0023822b8008e1b42002385778008e0002002381068008e0442002384ac8008e174e002386058008e179a002384318008e0046004b838d8012e0ab6004b80208012e119a004b84d18012e00ce004b802d8012e0462004b82308012e08ba004b86d68164a0083025b0020c0974008306050020c1c0c00830d4d0020c368400830aef0020c065c008304b10020c12bc0083056d0020c15bc00830ba70020c302c00830bcd0020c33ac0083011d0020c053400830cdf0020c1e64008306310020c1e0c0083015b0020c1c9c0083045f00aa4008e0aa6002385dd8008e0e4a0023822b8008e15de002383028008e0e060023812d8008e04ba002380cb8008e0962002382578008e041a00238011801060082004b84668012e19d6004b808e8012e029a004b84538012e0f32004b83188012e0476004b80ad8012e171e004b83938012e0f2e004b822f82e32008305530020c1e34008308c10020c2eec0083078f0020c1774008307250020c115c008306050020c096c0083025d0020c065c008304b10020c12d4008304b30020c0834008304ab0020c088400830ba70020c268c008300670020c01040097005b0025c08c40097044b0025c11840097003f0025c30f4009705d70025c25e4009701890025c31d41601) (ReplayFast.packedGroup 3 0xd825880036095e000d85d3800361816000d85e68003619d6000d808e8003619be000d845380036047600788002c15bc000b04570002c15b4000b0ba70002c2f34000b0c0b0002c34fc000b005b0002c0454000b00e50002c02fc000b006b0002c0194000b005f0002c0184000b025d0002c12bc000b05530002c12cc000b02210002c2edc000b099b0002c05cc000b04e10002c0964000b0da10002c2bbc000b06050002c1c0c000b025b0002c065c000b04b10002c0834000b00410002c2334000b0ceb0002c0474000b014d0002c337c000b08a70002c214c000b096f0002c18c4000b090b0002c08ec000b07270002c0864000b012d0002c060c000b021d0002c01e4000b0c270002c2bb4000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4570020c2e9c00830d3f0020c016c008300bf0020c0194008300630020c017c0083025b0020c28640083037d0020c375c008300930020c21d4008300830020c021c008307830020c1e64008307270020c30440083015d03d1400360ade000d82b6800361a7e000d812c800361b42000d8577800360c0a000d83818003604b6000d812e80036032e) (ReplayFast.packedGroup 0 0x20c154c008308cd0020c1814008307030020c1c640083055b0020c226c0083))))
def a16 : List (Nat × Nat) := [(2,0x5f80e2840019e0b7057027c10a07f02700f005e029), (6,0x35887142fc1700b0033c13e09104281fc09c029), (17,0xe2833c16c0ae054027c0fe04e), (31,0x32e174038a0de060810407a01e), (32,0x17e038a10006082f81700ae04c024010a08003f814408203c01800b8052019), (37,0x31a974038a0de060810407a01e), (68,0x6b132f04e826c0ba05b02b80de06401f00f007002e), (75,0x1ac4cbc1c509d04d81740b605701fc0be05402080f805c01d), (80,0x26c12805b01bc0ce03e01c00dc060029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780008001e0c0a000783818001e000a000784968001e125e000782ad8001e0aae000782a98001e0ada000786638001e0a620007819b8001e1a1e0007863f8001e0442000782b78001e174e000785e68001e029e000780a68001e12f2000783c18001e04fe0007821a8001e0122000784998366a000b00010002c1814000b07030002c096c000b025d0002c065c000b04ab0002c12a4000b0da10002c15bc000b056d0002c2bbc000b00050003c05d4000f0af10003c047c000f00070006c325c001b06250006c063c001b014b0006c1524001b09050006c1b04001b0bef0006c14bc001b0d0d0006c16a4001b04f303634001e000a0007808f8001e0ada000780008001e0ade000786a58001e04b60007812e8001e032e000785788001e17da000780ba8001e1b42000785778001e0e06000782598001e095e000784ac8001e0aba000782ac8001e18160007836c8001e0c4e000780568001e0c7e000780a48001e0a920007810e8001e000e000d80de800361052000d857580036035a000d829082fba000f056d0003c096c000f025d0003c0004000f01970003c0014000f0af10003c047c000f056f0003c3684000f0aef0003c02b4000f09050003c08a4000f01750003c1524000f02250003c1814000f07030003c0034000f089b0003c265c000f07830003c189c000f01490003c2564000f055d0003c1564000f04b30003c12bc000f06d90003c3664000f0c2f0003c1774000f05870003c1d24000f078f0003c352c000f0bed0003c08b4000f00190003c2e9c000f0c0b0003c2f34000f00070011c312c0047093d0011c33740047005b0011c018c004700650011c1bb400470ad10011c1cac0ae9000783028001e0e060007844d8001e0bba000783a48001e04b60007812e8001e1a9a000780cb8001e1b42000781108001e0ada000782b78001e174e000786058001e179a000784668001e118e000784bc8001e000e002382e78008e175a002386c28008e0e7e0a688006c0014001b011f0006c15b4001b00010006c15bc001b0d4b0006c096c001b025d0006c065c001b0af10006c2fb4001b01750006c08b4001b0da10006c2bbc001b04b10006c12d4001b04b30006c12bc001b02210006c302c001b0bcd0006c156c001b0cf90006c155c001b0d630006c154c001b07250006c017c001b00630006c01ac001b08cd0006c115c001b000d0011c1b64004700ad0011c18fc004708d90011c231c004705490011c24140047021d0011c10d4004707c30011c001c004702250011c08a400470d430011c1a340047071d0011c110c1681000d82b78003608ae000d85f680036119a000d808f800360ada000d80ba800361b42000d8577800360c0a000d810c80036192e000d8312800360296000d80a483552000b00190002c3684000b0aef0002c0004000b06050002c1c0c000b025b0002c0974000b01970002c12c4000b04af0002c12ac000b056d0002c15bc000b0ba70002c302c000b0bcd0002c00ac000b05530002c1c94000b00050006c0034004708870011c156c004707190011c008c00a708cd0029c33ac00a7011d0029c053400a70cdf0029c18c400a700ad0029c05f400a7015b0029c189400a707270029c00fc00a70053002cc2bd416f90053842e8014e08ae005383028014e0e06005383998014e04b6005386158014e19ee0053841582f9a007f055b001fc1c64007f083f001fc014c007f012d001fc1c74007f0c9d05764008e0e4a002380068008e110e002382ad8008e0e32002382a98008e15de002383028008e0e060023812d8008e04ba002380cb8008e041a002381108008e0046003f841f800fe00a6003f859e800fe0e3a003f86b0800fe09d2003f86d6800fe0ea2003f86b4835920047000d0011c221c0047055b0011c1c64004702210011c2bbc0047003f0011c2174004704570011c1814004707030011c096c0047025d0011c065c004704b30011c12bc0047020d0011c2e9c0047005b0011c01740047005f0011c018c00470023002cc2cf400b30bb7002cc358400b30423002cc1d4400b30a19002cc2d2400b3008701f04008e00d2002380338008e00c6002382ad8008e0e32002383998008e041a0023812d8008e0e36002380848008e049a002380508008e0082002382b58008e02ee00228020c2ee40083075b0020c12741029002380828008e01e6002380358008e0c0a002383818008e04b60023812e8008e032e002382b58008e14d2002386a38008e1a8a002385408008e13c2071c8006c115c001b0aef0006c1814001b07030006c096c001b025d0006c065c001b0ba70006c1774001b078f0006c1d24001b056b0006c05dc001b0af50006c2cf4001b00570006c18a4001b062b0006c351c001b0a690006c220c001b02550006c094c001b04630006c129c001b005b0006c01ac001b00f30006c0414001b06890006c1bac001b08810006c178c001b03a30006c0df4001b09e101e140016005600058392800160aa60005800c800161b420005857780016000200058302800160e060005812e8001609660005825780016041a00058110800160ada000582b780016174e000585e68001604b60005869f800160046000582708001602e6000585db80016000a000d81188003608be000d82308003608c6000d802580036007e000d8393800361186000d84c2800360e32000d8617800361136000d84688003602ba000d82ee800360f1e000d85dd8003610c6000d8003800360ea2000d83a4800361346000d82b480036007a000d8638829ea000b056d0002c0974000b04af0002c154c000b04b30002c0884000b0bb70002c266c000b01730002c1384000b056f0002c34fc000b04570002c1814000b07030002c0834000b0ba70002c302c000b0bcd0002c096c000b005b0002c0174000b005f0002c02fc000b00e50002c0454000b00050006c1c64001b055b0006c226c001b0bbb0006c0034008308cd0020c001c00830041002cc1da400b30901002cc0df400b30665002cc01f413f1) (ReplayFast.packedGroup 3 0x198298800661b42001983028006617be001982c180066125e0019863f8006604b60019812e80066032e00198258800660966001982b780066174e0019860580066179a001982768006618d60019809980066160200198331800660e3a0019838f80066025a001980f780066074a001982b48006600a20019821f8006601f60c1e8006c0004001b00050006c343c001b07030006c1814001b092f0006c156c001b05570006c154c001b0bbb0006c15bc001b056d0006c331c001b05310006c0cdc001b04570006c31fc001b025b0006c0974001b01970006c12cc001b0da10006c2e9c001b0c0b0006c2f34001b0c9b0006c308c001b092b0006c016c001b04ed0006c2c04001b0d590006c04b4107d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7030006c0014001b092d0006c0864001b056f0006c15b4001b0cc70006c14c4001b03370006c115c001b092f0006c156c001b05570006c31fc001b0ba70006c09fc001b000d000cc0f8c003300190010c24ac004300c70010c10d400430021037940066043a0019800080066000a00198687800660bba001983a4800660e06001982b680066198e) (ReplayFast.packedGroup 0 0x1b021d0006c001c001b00010006c1814001b))))
def a17 : List (Nat × Nat) := [(2,0x1c506782a013e04e), (3,0x38a0a8050827c13004e), (6,0x1c506f02a013e09b04c025c12004e), (31,0x19701a80c105f02b815809f04b822808203f), (32,0x76a357974025c06f033019007c03701780a4022004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1982b7800660ada0019869f8006618160019807b8006608fe001981f580066150e0d92800bc228c002f0477056540036179a000d82b7800361816000d863f800360ada000d869f80036174e000d863180036017e000d822c80036126e000d86e4800361146000d85658003608ee06be8003c1cb4000f05750003c156c000f05570003c154c000f056f0003c15b4000f0d3f0003c1c5c000f058d0003c0004000f02210003c302c000f0bcd0003c096c000f09710003c2c6c000f0bed0003c3574000f0b110003c0934000f03a50003c1e64000f084904ae400160e5a000582ba800160ab6000582ab800160aa6000582b7800160ada000586d08001615ee000581f6800161a7e0005838b800160b1a000585aa8001607c60005863f800160002000585d3800161816000585e68001604ba000586638001617be000585fd80016125a0005867a8001618c60005827880016017e000586798001604760005854f800160122000580b080016119a000585f682d3a00030da10000c15bc0003056d0000c0004000b07030002c1814000b00050003c343c000f0cc70003c24bc000f05dd0003c14c4000f055b0003c1d24000f05570003c154c000f000d0003c001c002f0af7000bc15ac002f0d3f000bc33d4002f0bfb0646400360002000d8002800361a1e000d82ee800360e92000d8381800360c0a000d8497800360ab6000d82b680036198e000d82f0800360a62000d85ef8003618fe000d812e800360966000d8257800360442000d860580036179a000d82b7800360466000d80bb8003602ea000d80b88003602e6000d86b1800360ad6000d81bf800360e3a000d81d28003600d2000d803580036022a00368003c0004000f00050003c343c000f07030003c1814000f092f0003c156c000f05570003c154c000f0bbb0003c15bc000f056d0003c331c000f05310003c0cdc000f04570003c31fc000f025d0003c12cc000f04af0003c12ac000f04a90003c0884000f0ba70003c302c000f0bcd0003c0034000f06d90003c24b4000f0007000bc189c002f0215000bc0064002f027f000bc19ac002f00170011c352c0047092b0011c358c004704ed0011c31ac0047005d0011c019400470cad038e40066001a0019812e80066000200198259800660ada00198257800660db200198003800660c4e0019810a80066000a00198687800660e060019830280066125e001982ad800660aae001982a980066177600198663800660a620019819b800660bc2001983c7800660bba0019863f8006604b6001980cb80066041a001982548006604420019860580066179a001982b78006619d60019808d800660f32001981bf800660b720019800c8008e1ac600238033823820033055b000cc20fc00330055000cc2454003304e1000cc1bfc02d5000d8000800360e06000d830280036000a000d8497800360ab6000d82ab800360aa6000d82b7800360ada000d8663800360a62000d819b8003608ae000d82f0800361a1e000d83c7800360bba000d863f8003604b6000d812e80036032e000d8255800361b42000d85d3800361816000d85e680036001a0019810a80066027a0019809f800660032002380108008e12560023800b8008e119a002386758008e0236002383cc8008e06fe002382dc8008e00460029830b800a60b82002980ad800a612520029801f82f5a0047000d0011c0004004707030011c1814004700050011c24bc0047055b0011c155c004705530011c2f340047056d0011c15bc00470ba70011c31fc00470cc70011c14c4004703370011c115c004702150011c04f4004700190011c09740047013f0011c00840047092b0011c005c004708cd0011c046c0047025b0011c065c00470ceb0011c24b4004704350011c343c004705dd0011c1d24004704b50011c12cc004704ab0011c12a400470da10011c008c005304e10014c04b4005300290015c15a4005709810015c0fa4005700470015c27ec0057092701b34005e002e0d668014c13bc005302050014c2bcc005301950014c199c005301210014c2d7c0cd5002380008008e0c0a002383818008e000a002384968008e04ba002382b68008e027a0023809f8008e0042002384958008e086a0023810a8008e1a1e002384978008e0ab6002382ab8008e0aa6002385dd8008e0ade002386638008e0a620023819b8008e08ae002382ee8008e0e92002385ef8008e0956002382548008e1b42002385d38008e1816002385e68008e0d8e002381d28008e09e6002383988008e09ea002380558008e004600298322800a61836002982b5800a61a7e002983e3800a6181e00298215800a6190a00298014815da004706050011c1c0c004705c50011c14cc004706390011c184c0047011b00164008609da066e800cc00340033013f000cc04f400330219000cc000400330005000cc343c003305dd000cc1d2400330703000cc15b400330cc7000cc14c400330605000cc2f7c0033092f000cc31fc0033025d000cc12cc003304af000cc368400330c0b000cc15bc0033025b000cc139400330bc1000cc2fec00330bf7000cc2e8c003303a5000cc0fb4003303e9000cc300c00330715000cc350400330c1b000cc2d64003300e9000cc1c7400330569000cc0954003307f5000cc040c1101000d8000800360e06000d82b680036000a000d8663800360a62000d83028003604ba000d825980036095e000d86d080036001a001982728006602960019836d8006617f6001985fb800661746001983128006607da001986018006615da0019828282d62001b056f0006c0014001b00010006c1814001b07030006c15b4001b0cc70006c14c4001b03370006c115c001b0d0f0006c1774001b07490006c24bc001b025b0006c0974001b01970006c12c4001b04af0006c12ac001b0da10006c2e9c001b0c0b0006c001c001b06250006c003400330ceb000cc2fb4003308a7000cc18c400330799000cc0dfc0033023b000cc06440033015b000cc2e7c00330929000cc00fc1449) (ReplayFast.packedGroup 3 0xd82a9800361776000d800080036155e000d81b3800360442000d812e8003604fe000d8006800660032002384348008e00ea002382448008e090e002383498008e0d16002384018008e10120023848f8008e0452002380188008e0426002382bc8008e05f2002384bc8008e09d20ade800cc2f340033056f000cc302c00330c7f000cc15b400330d3f000cc2e9c003302c5000cc318c00330115000cc116400330703000cc1c5c0033058d000cc177400330749000cc1cb400330575000cc090c003306bf000cc1a1c00330255000cc094c003300190011c1c7c004707410011c13ec004700ef0011c17d400470d2f0011c03e40ad10019812a800660e5a001982ba800660ab6001982ab800660aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd86d08003615ee000d81f680036000a000d82a3800360e06000d85e6800360ade000d86058003618fe000d82b6800361a7e000d85d380036058a000d86318003601ca000d808a8003604b6000d85aa8003607c6000d805f80036108e000d80038003606fe000d838b800360b1a000d82c18003600ca000d8396800360aea000d82ad800360aae) (ReplayFast.packedGroup 0 0x360486))))
def a18 : List (Nat × Nat) := [(0,0xe282a013e04e), (2,0xe2837c19c0cc064027c09c048), (3,0x7142fc17007203381900be057827c10807f02f015009c048), (6,0x38a0df067032017c09f04c024009c048), (11,0xd6216004001fc0f606102f0140040019), (16,0x18a0c10500274134085)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f835b8007e003e002b8015800ee19a6003b810a800ee1942003b81bc800ee076e003b858d800ee1622003b8005800ee0ede09808015c090c0057010b0015c02e4005706870015c1a14005705bf0015c28bc005700b10015c00e40e91001f863f8007e0ada001f82b78007e174e001f85e68007e1816001f869f8007e00b6001f82248007e04ba001f82988007e198e001f83818007e0a8e001f86d08007e0442001f81218007e0052001f84bb8007e118e001f863e8007e1186001f804a8007e04b6001f80388007e00de001f857b8007e0002001f85578007e0056001f866c8007e0e4e001f81b68007e134e001f83a88007e0aae001f800f800ee0216003b801e800ee0172003b82ad800ee0d0e003b8342800ee1916003b833f800ee0e86003b8354800ee10ca003b8248800ee093e0d2a8015c31fc0057056d0015c15bc00570ba70015c2f3400570c0b0015c016c005704490015c111c005708d70015c0974005705310015c331c005707030015c151c00570da10015c0884005702430015c00a4005709770015c231c00570c7d0015c230c005700950015c096c005700710015c01bc005707230015c0004005704e30015c0054005706bd0015c00ac00770023001dc00e400770bb9001dc07e400770751001dc00f418a5003982b8800e60ad2003982de800e609de0b348015c120c00570ba90015c23040057003b0015c00e4005705510015c34840057096304d34008e0e46002383ad8008e0eb2002382b88008e0b7a0023827782cd20037056f000dc15b400370d3f000dc14c400370cc7000dc1c0c00370547000dc096c0037025d000dc01c40037006f000dc368400370af7000dc090c00370723000dc16b400370565000dc31fc00370001000dc089c00370221000dc2e9c00370c0b000dc2f3400370023000dc2d74003700db000dc0364003709df000dc156c0037075b000dc058400370557000dc154c00370c5f000dc233400370095000dc00a400370977000dc231c00370c7d000dc230c00370015000dc006c0057005b0015c235c005704490015c15c4005706bd04c84006e00c2001b802e8006e00ca001b808a8006e1a42001b84f28006e177a001b856d8006e0e6e001b800d8169a00530dd30014c02fc18c5002382b68008e0002002382988008e198e002382a38008e0e06002381268008e001a002381398008e0ada002380008008e0a62002386638008e0a8e002383818008e049a002380068008e0e0e002382b78008e12b2002382ae8008e0b32002382a98008e1a7e0023812e8008e04b6002380368008e04860023863f8008e1b42002381108008e174e002386058008e179a00238011800a61186002984bc800a618fa00298463800a615ca0c628011c15bc0047056d0011c000400470aaf0011c14c400470cc70011c151c004707030011c09340047000d0011c0d84004707190011c156c0047055f0011c2f34004700230014c34240575002382b68008e02960023810d8008e012a002382b78008e12b2002382ae8008e0002002382988008e198e002382a38008e0e06002381268008e001a002382cc8008e0aa60023812e8008e04b6002380368008e00de002385578008e0442002385d38008e1816002385e68008e0b1a0023841d8008e0f32002380b08008e177600238011800a60bfe0029869e800a6024a0029869d800a6042a0029856c800a6103a002983a0800a6017207448011c1774004707490011c02540047025d0011c096c0047006d0011c01bc00470c7f0011c15b40047056f0011c2e9c00470c0b0011c2f34004703790011c2fe4004706b70011c0e3c004700bf0011c28cc1321000d84b882c6a000f0da10003c2bdc000f056d0003c2d54000f072d0003c15bc000f00010003c2abc000f025d0003c1c5c000f05750003c0d9c000f03e30003c0fb4000f055b0003c0014000f05470003c1c0c000f000d0003c052c000f0c7d0003c0be4000f00190003c09fc000f00070011c0934004700230014c1c6400530971058d4008e002a002382c68008e0bba002383a48008e0ade002382b68008e1a7e0023863f8008e174e002386058008e179a0023812d8008e10d2002386e48008e0912002382438008e02c2002384048008e0076002380328008e00b60023846b8008e0892002382b88008e0d4a09908003c15bc000f056d0003c0004000f0aaf0003c0d9c000f025d0003c0014000f07030003c151c000f0da10003c0034000f014b0003c31f4000f02f90003c0064000f027f0003c0054000f021b0003c1cb4000f05750003c156c000f05570003c154c000f0af70003c0fb4000f0d3f0003c2d54000f03e30003c090c000f0c7f0003c0884000f0ba70003c302c000f0bcd0003c001c004703a50011c357400470d3d0011c04940047037f0011c0854004701430011c008c005301150014c043c005301110014c016c00530c5b0014c32c41239002381d28008e04fe002382b78008e0ada0023869f8008e155e002381b38008e0e5a002382ba8008e09c6002385d38008e18160023812e8008e0d0e002383428008e04a60023812a8008e1a5e002385538008e02ce0023807c8008e143e002382858008e09a6002381f58008e16a209368003c15bc000f056d0003c34fc000f07170003c1634000f00010003c2abc000f03670003c31fc000f0ba70003c302c000f0bcd0003c096c000f06b70003c0194000f00bf0003c0394000f01150003c211c000f00070011c25740047037f0011c12240047048703f7400660296001984b5800660232001980af82f52001b00050006c1c0c001b05470006c15bc001b056d0006c3684001b0af70006c0fb4001b0d3f0006c1c5c001b058d0006c2d54001b03e30006c090c001b0c7f0006c0004001b0ba70006c302c001b0bcd0006c096c001b02c50006c1164001b0c630006c02fc001b00e50006c0454001b08470006c001c001b037f0006c00340033096b000cc05340033097b000cc057c00330dc9000cc2584003306bf000cc08ec002d) (ReplayFast.packedGroup 3 0x2b803f81e82003f056f000fc2f34003f0c0b000fc15b4003f0ba7000fc31fc003f0243000fc34fc003f0029000fc0254003f0531000fc331c003f0703000fc151c003f0723000fc0004003f04e3000fc3684003f0221000fc0974003f025b000fc25dc003f08c7000fc31f4003f08c3000fc007c005700bf0015c0454005709dd0015c16fc005706870015c1a14005700b10015c28bc0057003903a44007e04ba001f82b68007e0a62001f86638007e0e06001f82a38007e1b42001f81108007e0ade001f85e68007e1816001f85d38007e18fe001f81218007e1a7e001f80148007e12ee001f84638007e18fa001f84618007e012a001f83918007e0002001f85578007e09c6001f812d8007e11ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f86d08007e174e001f85e68007e012a001f800f8014e0aa6005382ab8014e0ab6005382af8014e0b1a005382ee8014e0e920053801d8014e00720053804e8236a0077055f001dc16340077056f001dc15b400770d3f001dc09740077025b001dc01b40077006f001dc302c007707fd001dc045c12a5002b804a800ae00ba002b805f800ae1572) (ReplayFast.packedGroup 0 0x7e0ade001f82b68007e1a7e001f81218007e18fe001f80008007e09c6))))
def a19 : List (Nat × Nat) := [(3,0xe2837c19c0c805f027c09c048), (6,0x7703901820be05782a413e084), (12,0x6683141820a904f8264122084), (13,0x7141be0ce05f027c12007f037818409c049), (15,0x7141be0ce05f027c0fe06e0308138092011), (17,0x37c1a80ce06082e00f807803501980c804e), (20,0x2000c205e024810407c03c0180080032011), (21,0x50410006102f012408a030016808003a011), (28,0x1dac1be0d406082e00f8078), (29,0x197438a0ce03f81f40dc06102f0138092011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f81b0801fe0e5e007f81bd801fe0bba007f85fc801fe08aa007f83a4801fe00b6007f801c801fe00ca007f8082801fe022a007f83fb801fe10260ce2803ec15bc00fb056d003ec000400fb0aaf003ec2d5400fb0da1003ec2bdc00fb025b003ec097400fb006f003ec001c00fb0531003ec331c00fb0243003ec31fc00fb04e3003ec256400fb055d003ec2e9c00fb0c0b003ec2f3400fb007d003fc318c00ff005b003fc235c00ff0455003fc0edc00ff059b003fc1c6c00ff02bd003fc2cd400ff0553003fc156c00ff0019003fc0ee400ff0b97003fc00ec1199007d82b7801f60ada007d8000801f6155e007d85aa801f61b42007d857b801f604b6007d812e801f600de007d8003801f60a62007d8663801f60486007d85d3801f61816007d85e6801f600d2007d8079801f6022a007d839b801f600ea007d82ad801f60e3a007d8498801f601fe007d838d801f608aa0022803ac157c00eb0dbb02c64008e04aa002383918008e0ada002380008008e09c6002386d08008e18160023812e8008e087e0023807e8008e01f2002385018008e0046007583ac801d611ea0075839d801d60be20075812881fca000f07230003c31fc000f056d0003c15bc000f0ba70003c302c000f0bcd0003c0dac000f040f0003c0e24000f03d10003c0ecc000f00310003c1154000f0a0b0003c016c000f00fd0003c019c000f07ff049d4000e1b420003857b8000e0ada000385aa8000e0486000383918000e0b5a0003863f8000e0002000382718000e0ade000385d38000e1816000385e68000e04ba0003812d8000e000e000382988000e00de000386638000e0e0600038001801d612d6007580a6801d617da007584bd801d602be00758338801d614b60075800c801d61b4a007585ea801d612c200758492801d604220075811d801d6038a0075803a801f60812007d82c8801f6081e007d81c4801f61716007d8203801f6059a007d857d801f619fa007d80728318a00eb025b003ac097400eb006f003ac1c8c00eb05ad003ac159400eb0c7f003ac15b400eb056f003ac2e9c00eb0c0b003ac2f3400eb001b003ac018c00eb02bb003ac0b3c00eb09df003ac210c00eb0a1b003ac1a1c00eb02d1003ac094c00eb000b003ac22c413010063804f8018e18c60063805f81a5a00370c7f000dc15b40037056f000dc2e9c00370c0b000dc2f340037030b000dc0b5400370987000dc017c18c5000382b68000e000e000382988000e198e000383818000e0a8e0003812d8000e04ba000380388000e00da000386d08000e15ee000385aa8000e0486000383918000e0ade000380008000e155e000385d38000e1816000385e68000e00360003848d8000e0ad6000382078000e052a000381b88000e0e92000384868000e0bba000382c68000e12e6000382af8000e0ab6000382ab8000e0aa60003800f8000e05aa0003863e8000e1186000380018018e0172006383a18018e0b7e0063805481c32000707490001c17740007058d0001c157c0007055b0001c155c000705530001c230c0007056d0001c14c400070cc70001c1c0c000705470001c096c0007025d0001c01c4000707230001c00040007056f0001c2e9c00070bcd0001c07e400070ab90001c23b4000707070001c0844000700030031c085400c70bab02a74007e1ba6001f80048007e013e001f805d8007e0172001f8480819920037056d000dc001c00370531000dc331c00370703000dc151c0037025b000dc097400370071000dc01b40037006f000dc2d5400370243000dc1c8c003705ad000dc31fc0037056f000dc000400370aaf000dc088400370ba7000dc302c00370bcd000dc34fc0037001b000fc0aac003f031d000fc1024003f036b000fc1e0c003f0591000fc0a34003f058d000fc157c003f055b000fc155c003f0553000fc2304003f0551000fc258c003f001f0031c116c00c7005b0031c017400c700e50031c349c00c7040d0031c13bc00c700590031c23b400c706e90031c230c00c709790031c003c00c701f10031c264c0af10059815580166063a005983c1801660b1a005982af801660ab6005982ab801660aa600598460801660aa2005984b1801660e46005982d6801660b22005983008016608120059857d80166051a005982b7801660ada005985578016606d60059829880166198e00598381801660a8e0059812d8016604ba005980388016618160059810a801660ea2005981c48016616360059858880166049a0059849b801660be609bc800fc15b4003f0b55000fc1e0c003f058d000fc157c003f055b000fc155c003f0553000fc1c8c003f05ad000fc1644003f0749000fc0c74003f02ab000fc15bc003f0d3f000fc14c4003f0cc7000fc1c0c003f025d000fc096c003f006d000fc01bc003f0243000fc0004003f04e3000fc3684003f0221000fc2e9c003f0c0b000fc2f34003f040b000fc00e4003f000b000fc095c003f0981000fc0584003f01f5000fc2614003f001f002cc015400b3024d002cc18b400b301c7031d401561a7e00558343801560d0a005583fb801561352005581298015604aa0d2e800fc1e0c003f058d000fc157c003f055b000fc155c003f0553000fc15bc003f056d000fc0004003f0aaf000fc0dac003f0c7f000fc3684003f0221000fc2e9c003f0c0b000fc2f34003f0115000fc042c003f005b000fc318c003f08ed000fc1154003f02cd000fc25dc003f0215000fc2e0c0765001b82b78006e0ada001b869f8006e0a62001b86638006e0e06001b82a38006e04ba001b812d8006e00da001b80378006e0486001b863f8006e0002001b82718006e1b42001b81108006e12b2001b82ae8006e0ab2001b82aa8006e174e001b86058006e179a001b800d8007e003e00558466801560aa6005582ab801560ab6005582af801560b1a005582ee801560e9200558029801560072005584a980156022a0055808b8015618c6005582df8015604c20055861c8015601620055863e8098a00a7094b0029c045411ad) (ReplayFast.packedGroup 3 0x22803ec15b400fb0001003ec138c00fb025d003ec20bc00fb0da1003ec2bdc00fb0b55003ec090c00fb0723003ec31fc00fb056f003ec2abc00fb0ba7003ec302c00fb0bcd003ec096c00fb0531003ec01bc00fb006d003ec331c00fb0007003ec01f400ff056b003fc0dc400ff0393003fc0f6400ff03bb003fc1d2400ff043f003fc00c400ff0a0b003fc115400ff005b003fc01ac00ff00bf003fc2d0400ff047f003fc1c3400ff009b003fc1d0c00ff0697003fc0a5400ff023b04b0401f604ba007d812d801f600da007d8037801f60486007d863f801f60ade007d82b6801f60002007d8557801f609c6007d86d0801f612b2007d82ae801f6174e007d8605801f6179a007d803e801fe0e0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x580b88001602e6000580bc800160302000580be80016028a0005803e800160e2e000581f3800160aea000581b38001607c6000581f680016000a002381bf8008e078a002381d28008e0b1a002384338008e087e002385058008e08aa002382ee8008e141a0023807f8008e00b6002383a48008e00d2002380798008e0072002385a58008e128e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x382b78000e0ada000380008000e155e000382718000e1b42000385d38000e1816000385e68000e04b6000385aa8000e15ee00038001800160466000580a38001602ea) (ReplayFast.packedGroup 0 0x383968000e18fe))))))
def a20 : List (Nat × Nat) := [(1,0x38a0df067032013e04e), (3,0xe283f81c00ce05d02d815c0ac032018009c03e), (13,0x7141fc0ce04e02600fc061027012407c008), (15,0x155010006102f01400920300100064022004), (41,0x1ac41a808003f81e40dc06403081780a804101f00f0060020), (42,0xcb817e060821010007f03e81b80c805e02a0104044012), (44,0xe285c01c00ce06402f8152090030013809200f), (49,0x2000c205e028012408203e01e00c0040019), (58,0x197438a14107f037c1a80ce030813807c02f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5982cc801660726005981b0801660aa600598668801661a3a0059800c80166042a005981398016611da005984618016609da0cd48018c15b4006305310018c331c006307030018c151c006307230018c15bc006300010018c2abc00630da10018c302c00630bcd0018c096c006309710018c2c6c00630bed0018c346400630b110018c0934006302950018c105c0063056b0018c0dc4006304150018c1ea40063077f04894008e0ada002382988008e198e002383818008e00c20023800d8008e00060023863f8008e0ade002380008008e155e002386d08008e174e00238011800c612e2003185f6800c61a3a0031801e800c6029e00318018801660c4a005985cd8016606c60059815e801660bee0059810e8016615ba02e8801ec006c007b056d001ec14c4007b0cc7001ec151c007b0703001ec25c4007b0001001ec2c6c007b024d001ec000c007b0da1001ec3474007b0b11001ec2fb4007b025b001ec0974007b006f001ec0394007b0227001ec0884007b0c0b001ec2f34007b056f001ec00f400b30c8f002cc163400b3055f002cc156c00b30557002cc154c00b30c5f002cc233400b308c7002cc342400b308c3002cc25e41735003d8072800f600ba003d82b6800f60ade003d85d3800f6179a003d8146800f600b2003d8203800f6105a02cc8018c15bc006304550018c000c0063001b0018c15b4006305310018c331c006307030018c3684006309710018c3474006300010018c151c00630b110018c2fb4006301570018c34fc0063005f0018c018400630c7f0018c2e9c00630bcd0018c09740063014f0018c348c006306270018c1894006300a30018c2e6c006302190018c087400630031001ec0afc007b03d3001ec0f5c007b02ed001ec10d4111900318035800c600d20031821f800c6101e003185a0800c6044a00318114818f20047056f0011c15b400470d3f0011c0964004705310011c331c004707030011c151c0047025d0011c096c0047006d0011c01bc004701150011c01ac004700690011c31fc00470da10011c0884004709590011c157400470c0b0011c2f34004705990011c1c1c0047038d0011c1cbc0047037b0011c154c004705dd0011c1154004707490011c022400470c430011c1cfc004700970011c2274004707830011c230c004709790011c1d0400470d230011c13b400470b670011c11f40047020505ad4006e0006001b863f8006e0442001b82b68006e0ade001b84ac8006e0aba001b85d38006e1816001b85e68006e04ba001b812d8006e0466001b80a38006e02ee001b80ba8006e02e2001b80b98006e02f2001b80c08006e0036002381bf8008e0e0e002381c98008e0e5e002381bd8008e0a62002380378008e00da002382ee8008e08aa002386638008e0e920023802d8008e00d2002380358008e022a002380448008e12ba0023839f8008e012e002383c18008e16ce07a4800dc15b400370001000dc138c00370173000dc097400370175000dc15bc0037017d000dc20bc00370171000dc05dc00370147000dc08cc00370003000dc31fc00370aaf000dc368400370959000dc157400370ba7000dc302c00370bcd000dc096c0037001b0011c318c0047005b0011c11540047045b0011c0e94004703bb0011c166c0047071b0011c0c6c004703630011c0a9c004703b50011c0af4004703b70011c01bc004700710011c154c0047055b0011c2bec00470ddb0011c2fdc00470d230011c2304004700190011c001c004705510011c2334004700950011c258c004707510011c28240047003d06514006e0ada001b80008006e09c6001b80b98006e04ba001b80ba8006e0ade001b80be8006e105e001b80b88006e02ee001b80018006e155e001b85d38006e04b6001b802e8006e00ce001b80028006e0a62001b80378006e00da001b80388006e198e001b80118006e0ad6001b81b88006e07b2001b81dd8006e0e92001b80188006e0bba001b82c68006e12e6001b82af8006e0ab6001b82ab8006e0aa6001b800d80196119a00658504801960d5e0065803d80196100205d0800dc15b400370531000dc331c00370547000dc096c0037025d000dc01bc00370001000dc138c00370173000dc05d40037056f000dc05f40037082f000dc05c400370177000dc051c00370233000dc2abc00370da1000dc25ac00370085000dc296c00370019000dc2f5400370007000dc084400350023808a8008e00d6002380348008e00ce002382b68008e02e6002380b88008e02ee002381198008e0ade002380008008e155e002384ac8008e0aba002385d38008e179a00238011801960b360065838d80196073a0065818d8019606c60065815380196076a006582a9801960ab6006580188019615f60065846080196172e00658651801960a7a006582a880196084e006584b1801960ba2006583a8801960df6006582fb8019614b608c28011c151c00470da10011c1c8c004705810011c15b4004700010011c138c004701730011c0974004701750011c15bc0047017d0011c20bc004701810011c05c4004701770011c08cc00470aaf0011c256400470c0b0011c2f34004700230032c0f5400cb02a90032c0d9400cb071d0032c164c00cb055f0032c2e5c00cb05570032c163400cb09ab0032c154c00cb0c450032c2eec00cb07830032c1d4400cb0085013d4008e0ade0023822a8008e0e460023863f8008e0ada002385d38008e1816002385e68008e04ba0023821f8008e006e002385018008e0b1a002382af8008e0ab6002384338008e1262002385138008e11e2002385a08008e04aa0023807e8008e01fe0023810e8008e0eb2002383ad8008e11ea002382c28008e03d60023837e8008e038206068002c019c000b00650002c1cb4000b0c7f0002c15b4000b056f0002c2e9c000b0c0b0002c2f34000b025b0002c1c5c000b05750002c0d9c000b03ed0002c0f14000b03a50002c1634000b055b0002c219c000b07ff0002c282c000b00fd0002c1e5c000b04890002c121c123d) (ReplayFast.packedGroup 3 0x67807f8019e08fa07048032c15bc00cb00510032c115400cb056d0032c138c00cb025d0032c096c00cb04af0032c12d400cb01970032c1c0c00cb08ff0032c1b7c00cb0cc70032c089400cb05e10032c225c00cb00ed04114018617da00618000801860ada006180ab80186003600618001801861b42006182b780186174e0061860580186179a0061812e8018604b60061849f801861a320061802c80186095e0061825a80186032e006186a78018603fe0c56802cc055c00b30971002cc13c400b30d1d06bd4008e01ca0023802e8008e0036002380018008e0ade002382b68008e0002002385578008e1b42002384ac8008e0aba0023812e8008e0a62002386638008e0e0600238011801660062))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37f0030c0f1400c303a50030c163400c30afb0030c156c00c301570030c2fb400c300510030c177400c307490030c018400cb056b0032c019400cf09710033c016400cf0d1d0033c151c00cf02c50033c003400cf0b110033c093400cf03e50033c212400cf0c430033c227400cf0067003dc1d0400f70a91003dc0fa400f7000b003dc2ffc1301) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30011c1cb400470c7f0011c000400470da10011c15b40047056f0011c2e9c00470c0b0011c2f340047025d0011c096c004700230030c1c5c00c303e70030c15d400c3) (ReplayFast.packedGroup 0 0x4701150011c03cc004700e50011c01ac004700690011c006c0047))))))
def a21 : List (Nat × Nat) := [(2,0xe285041fc0ce06402e816c0ae056013809002f), (13,0x38a0ce06402fc13e04e), (17,0x1c50a083381900ba05b027c09c02e), (24,0x1c50b8033817c0af04f81f809c049), (30,0x1c50a0838019c0c8057827c09c049), (44,0x6f03501980c8062830417c0af054827c120084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x56f000ec2564003b055d000ec0974003b0557000ec1664003b055b000ec055c003b0bcb000ec0544003b0971000ec29c4003b0bc702a440026002a000982b6800260002000982718002604420009812e800260012001d80ab8007617da001d85e583572001300150004c017c0013005d0004c000c0013056f0004c15b4001300010004c2abc00130da10004c088400130ba70004c2f340013025b0004c0dfc001303610004c14c400130cc70004c1c0c001300b30004c2334001308ed0004c085400130d3d0004c0024003b0857000ec01dc15710015800d800560006001586d0800560442001582b6800560ade001584ac800560aba001580118005609d20015800e800560a6200158663800560e060015801880056007a001582cc800560aa60015800a836b2007b056d001ec14c4007b0cc7001ec1c0c007b001b001ec000c007b0da1001ec00f4008b09710022c053c1665003184b5800c6029a0b32800ac15b4002b056f000ac2564002b055d000ac1cbc002b0001000ac2abc002b0361000ac1c1c002b021f000ac00c4002b0d3f000ac0074002b0531000ac331c002b0703000ac017c002b005d000ac006c002b0003000ac3684002b0ba7000ac302c002b0bcd000ac09cc002b00150022c23b4008b02150022c3474008b02bb0022c364c008b0c110022c11e41599003182b6800c6003a00318298800c6198e00318381800c6004600318274800c601ca0031802e800c6003600318001800c60ade00318000800c6155e003186d0800c60442003184ac800c60aba0031812e800c60062004582cc801160726004581b0801160aa600458668801161b5a0045800c801161a3a0045813980116042a08ec800ec008c003b05ef000ec15b4003b04e9000ec006c003b0003000ec1cb4003b0da1000ec0884003b056f000ec2e9c003b0c0b000ec2f34003b0717000ec15d4003b037f000ec1634003b055b000ec2fb4003b05dd000ec155c003b027f000ec1d24003b0553000ec36b4003b021f000ec0074008b03ed0022c31dc008b093f0022c3464008b0d150022c345c07d1001d82b7800760ada001d800080076155e001d81b38007617da001d813f800760442001d80018007609d2001d8396800760aea001d82ad800760aae001d82a9800761b5a001d800a80076043e001d81d28007608aa001d838b800760b1a001d82f780076022a001d80348007600be001d800d80076174e001d860580076179a001d812d800761a7e001d803280076058a001d86c9800761822001d810e8007600c2001d823c8007608d6001d83a08007601de001d800e801160a72004580228019e04aa00678117805ba00c3047d0030401961b4200658110801960ada0065810d8019602960065864f8019612e20b328030c087c00c3072d0030c15d400c3055b0030c155c00c305530030c1c5c00c3058d0030c15b400c3056f0030c2e9c00c30c0b0030c2f3400c3025b0030c0b1400c30c110030c10d400c309d30030c11ac0e81) (ReplayFast.packedGroup 4 0x1d83a48007614e2001d802d800760e06001d80a5800760032001d868e800760b0e001d869f8007610fe001d844180076119a001d810a800760726001d82748007618d6001d849f800761b5a001d863b80076071e001d847680076094e001d806e8007601e2001d8080800760dd6001d83e48007604a6001d8329800761996001d812681de2002b0009000ac006c002b0003000ac15b4002b0001000ac138c002b0da1000ac17fc002b001d000ac154c002b0023000ac0dfc002b0531000ac331c002b0703000ac003c002b014b000ac0494002b0bc1000ac25b4002b0649000ac1344002b09f1000ac3474002b04c304af4003e0e0e000f82ee8003e0e92000f863f8003e0ada000f82b78003e174e000f86058003e179a000f86688003e0576000f82b58003e1a7e0c628004c006c001300030004c0004001302270004c3684001302210004c15b40013056f0004c2e9c00130c0b0004c2f340013025d0004c096c0013005d0004c00540013001d0004c154c00130c5f0004c0024001f08c30007c25e4001f04ed0007c008c001f037f0007c1c1c001f03190007c14c4001f006d0007c01c4001f0bbb0007c2304001f0cc70007c1544001f07030007c296c001f07850007c2e6c001f02150007c3354001f06e90007c0aec001f000f001ec2b94007b0579001ec2d840711002382b68008e0002002382718008e04420023812e8008e02ae002385f68008e17960d5c800ec15b4003b0001000ec138c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2382598008e0e06002386a58008e1ac6002384978156a003b000f000ec2fb4003b0015000ec0024003b001b000ec000c003b0c7f000ec0004003b0da1000ec15b4003b056f000ec2e9c003b0c0b000ec2f34003b025d000ec0164003b0971000ec3464003b0d1d000ec231c003b0c63000ec34fc003b03bb000ec246c003b0051000ec2ccc07b1000f800a8003e0012000f800d8003e0006000f863f8003e0ade000f82b68003e0002000f85578003e1b42000f81108003e12b2000f82ae8003e174e000f86058003e179a000f812e8003e04b6000f81bf8003e0e0e000f838c8003e071a000f81b08003e0e5e000f82988003e00de000f82ee8003e0f1e000f82ad8003e08aa000f86638003e001e) (ReplayFast.packedGroup 2 0x130c0b0004c2f34001300090007c0054001f000f000ec154c003b0557000ec1664003b059b000ec156c003b0455000ec157c003b092f000ec016c003b058d000ec3464003b0d3f000ec1774003b056b03a44003e0012000f863f8003e0442000f86058003e179a000f82b78003e0ada000f812e8003e001e001d800e8008e095e))))
def a22 : List (Nat × Nat) := [(4,0x6360e2835019c0c806082f813e04e02080f005c020), (24,0x6f03501820be05d827c122084), (48,0x1c508c033819009802f813809003e01b807403600c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1779 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1779 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1779 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1779 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1779 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1779 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1779 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1779 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1779 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1779 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1779 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1779 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1779 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1779 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1779 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1779 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1779 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1779 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1779 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1779 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1779 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1779 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1779 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1779 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1779 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1779 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1779 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1779 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1779 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1779 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1779 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1779 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1779 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1779 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1779 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1779 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1779 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1779 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1779 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1779 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1779 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1779 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1779 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1779 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1779 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1779 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1779 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1779 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1779 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1779 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1779 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1779 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1779 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1779 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1779 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1779 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1779 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1779 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1779 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1779 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1779 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1779 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1779 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1779 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1779 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1779 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1779 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1779 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1779 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1779 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1779 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1779 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1779 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1779 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1779 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1779 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1779 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1779 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1779 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1779 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1779 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1779 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1779 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1779 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1779 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1779 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1779 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1779 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1779 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1779 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1779 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1779 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1779 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1779 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1779 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1779 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1779 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1779 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1779 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1779 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1779 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1779 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1779 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1779 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1779 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1779 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1779 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1779 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1779 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1779 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1779 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1779 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1779 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1779 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1779 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1779 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1779 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1779 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1779 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1779 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1779 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1779 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1779 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1779 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1779 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1779 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1779 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1779 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1779 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1779 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1779 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1779 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1779 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1779 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1779 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1779 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1779 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1779 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1779 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1779 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1779 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1779 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1779 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1779 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1779 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1779 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1779 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1779 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1779 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1779 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1779 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1779 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1779 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1779 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1779 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1779 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1779 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1779 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1779 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1779 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1779 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1779 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1779 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1779 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 24, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1779 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10520) : outRef i%2≠0 → outRef i/2<1779 ∧ newAt (outRef i/2)=i := by
  by_cases he0_82 : i<5248
  · by_cases he0_41 : i<2624
    · by_cases he0_20 : i<1280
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
          · by_cases he15_17 : i<1088
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · by_cases he18_19 : i<1216
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
                · have h := routePg19 ⟨i-1216,by omega⟩
                  rw [show 1216+(i-1216)=i by omega] at h
                  exact h
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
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
          · by_cases he25_27 : i<1728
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
        · by_cases he30_35 : i<2240
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · by_cases he33_34 : i<2176
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
          · by_cases he35_38 : i<2432
            · by_cases he35_36 : i<2304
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
    · by_cases he41_61 : i<3904
      · by_cases he41_51 : i<3264
        · by_cases he41_46 : i<2944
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
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
        · by_cases he51_56 : i<3584
          · by_cases he51_53 : i<3392
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · by_cases he54_55 : i<3520
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · by_cases he59_60 : i<3840
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
      · by_cases he61_71 : i<4544
        · by_cases he61_66 : i<4224
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
        · by_cases he71_76 : i<4864
          · by_cases he71_73 : i<4672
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
          · by_cases he76_79 : i<5056
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
            · by_cases he79_80 : i<5120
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
  · by_cases he82_123 : i<7872
    · by_cases he82_102 : i<6528
      · by_cases he82_92 : i<5888
        · by_cases he82_87 : i<5568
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
        · by_cases he92_97 : i<6208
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
      · by_cases he102_112 : i<7168
        · by_cases he102_107 : i<6848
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
        · by_cases he112_117 : i<7488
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
          · by_cases he117_120 : i<7680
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
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · by_cases he121_122 : i<7808
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
    · by_cases he123_144 : i<9216
      · by_cases he123_133 : i<8512
        · by_cases he123_128 : i<8192
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
        · by_cases he133_138 : i<8832
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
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
          · by_cases he138_141 : i<9024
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
      · by_cases he144_154 : i<9856
        · by_cases he144_149 : i<9536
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
          · by_cases he149_151 : i<9664
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
        · by_cases he154_159 : i<10176
          · by_cases he154_156 : i<9984
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · by_cases he157_158 : i<10112
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
          · by_cases he159_162 : i<10368
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · by_cases he160_161 : i<10304
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10520 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10520 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10520 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10520 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10520 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10520 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10520 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10520 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10520 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10520 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10520 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10520 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10520 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10520 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10520 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10520 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10520 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10520 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10520 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10520 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10520 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10520 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10520 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10520 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10520 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10520 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10520 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 51, newAt (1728+i.val)<10520 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1779) : newAt i<10520 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
