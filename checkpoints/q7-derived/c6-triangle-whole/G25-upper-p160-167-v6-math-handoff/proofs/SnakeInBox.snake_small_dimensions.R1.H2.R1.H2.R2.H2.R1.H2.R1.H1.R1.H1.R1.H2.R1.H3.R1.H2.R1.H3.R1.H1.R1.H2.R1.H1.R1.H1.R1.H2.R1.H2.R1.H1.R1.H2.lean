import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xe5d2d10e592cd4b2c3934b2aaa8aa52a7f456c20708151520811150080d14f3f9c7bf358ce55aa9ea933950a07161cc5016289fd1610585aa4897d111c44aaa34c4f0e183853128383311cc460e08a0607d89fa07d41f427dc9f607cc7be16381d30d8035e11384410d3030606fc1bc else (if page < 2 then 0x67159c30e7da5467059bd66d821267a59e8a9a817705d99c805c99c066eeaf7abc6ae7ab76aceaaeaaadaa64ee75250ee93f5cfd93f50fdc3f54fdd3f58e865148e6e39dd77539f9448ab9aab93058c284b6aae5aae09bc44c89d7285115f492135fab6aacbaadea96ab2aaa9aa54451 else 0xac12aebab86ad2aa76a896e99cdf738146751914655199b6f51ed3994e593984e9dab34e6d3974e912914a4129e6935297692528f4a692993a5ce946d58e95ac2aaa43625aa23650d876a96b09ab5cbdb2f9cbd968f08456a79a356cfda33ac0aadf159456616a05a76d759ed6cf99c9)) else (if page < 5 then (if page < 4 then 0x848e0a07fbe3fd7fa632382521b1890e23e822e2418909f0f86d9f0b83ee0fa83e20f683d60a282620938249eff7ee5fb57ed192764a192fad16b29ac1eaa0ad12b42aca2b24ac1aaedab52ac170beb365e96b27ac8eb19ac16aecab8aad37049c107055ce3accea6659d16805a0eb18 else 0x850a972803200ba50e93b676d9e367899e09dea77f9ffa776a1b24d45ce574e5ce97b357dd60f57e16905a4d68d5a3e7f590363408d5e3368d8a6b78cea72b8d3e6969ce27069bfa13e84f613c9c0e13a9c021399bfe0a898ea66e801600499be003999600099923218bae2ff84a6124) else (if page < 6 then 0xa37a884a21a892a806885a246894a80a9f4a902813a05681ea0768219f4ea3b9e4a7919e629b89d46759a8b29a0a90a6e09ba26e19baa9afa79a565a65a56ea7f24c892f6968930e4c58e3e3888e1e38a8e3638ca696386a56e389a61698488d1b7d6e19b8a6e11b8b872e928851a145 else 0x1a38687199c612183860c181c5e7a45d9b47639d8475bdd6b7549d4e74e9d0c73e9cf27399cda7301c947131c3570a5c16700dbe46eb5ab4693d879602d6f056b159252193a94b852a045b5105408cc612fc4a1c263c85c16ac4600e84317085017da866a1aa876a1ba87ea52a886a54))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x419904e4111043052897825d889d22383870d4434e0d2c34607e01d007041ba059014b04bc12408041c405841250436b84adf6b7371b9c677185c5f6a39a7f5c7d71957814024c3d1e546fd0674189054414904638d0e313898e25380cdaa3698da53260c9031ccc6e3198a7629c469f else 0x7c1df0872e5be172e1d4a56a9d4174f9d3d4b79ceb45ad16967559d4424508c73c108b736108a317cc5e6988c5d7085c1d286ca196fe898a673d9cd67308f523d1c016fedbd404257f6360138d5d696e42f3927b58a510426089885bbc98743f55ab43f15a8569d5a543d816305890f0) else (if page < 10 then 0x68daa2fa95a97da5eea43a906937a4da935a8a2a2ba89e4fe93ee4fca7f69e1a4ce932a4c69e4a7469cd7bbd9ae956a740950a862953673a9fde49e9b363b08f4a6498f228b78f3284c9f827de9f6e6417d7263b7d6e6398f1df398f0df388f0212783fa0fc83cdfbc7ee9f137c45f0e else 0x58694144d412045d45c856ee9b36345cb00731dcad706dbd26f45a9574cdcea01a419568c1d6775a28e06c7a85f5d556237629d7fae02b7badeab72adc6b70adbab6dadb2b6badaab69ada2b660104b62055621da5f8c1b9c6e835a67a96c9e4cf112681429a565125544442d53c2280)) else (if page < 13 then (if page < 12 then 0x499a92d764cc1d4a7236e9b91aae617dc9baddd9e47bdd20e3461d5f825df969af221f841a21a072c03a85d96387781f2e854d377523a48969e57de7271b6469d50654d92b746d9546900180aa9b24050a4ea9df004d03d40cc011222487e21ec87a2210880006c019005401e255895e else 0x81020418eee3a296023f297fa9b909da161a39a8ad7e1a054997a0e889da67ba12a4dea8328aca35294f80e1c078046219960841e808a010803e01697e25fc9efe7bd80f9d927eae618a5426849c6a187771aa037de176c0f7eb7e59fd7df9aed0c35a6239f8e4946e9f8d7be5b61392) else (if page < 14 then 0x8b6570c0cc81a46fd432c0cc41ab06a841a9aa1f958335e826e38ee5549576224a54fd24195030e48948820583000119ab5b39a196a045260abd0a343144090ac82ae5b196c75b58430089582d13084cc13a8520544151e544d515130453a09bc26887603ca24d1c5b7c61f689cf2042 else 0x7df9cc36ef93be4d452055055a316cdda966a5d3524819c847071753587141668c9192464dc536ecdbed6ef66255f8a8830f74c2a41edf7a48281e742dc38b44893690f80931584d09f2c3d14231049e830d833c3a065fd8d0a0f2845e115415c15480d9f498185ff6928a2218450282)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x270a66125502e0ade109924089cc8ccd0cb5f8e6208cb615e85711620b6dfdb0f65c836062680035dfe73809a0d68388ff5cf63d74ba02ad860c89b606509aadf026721d42238464087028c02c726408b6eba0ed2405d43adfd8207255bb411604fe00ca81897e4bea97ee012a0fa83c else (if page < 17 then 0x300d6b68cb1ff44a989954878b1f0b023349b4015e7fccb0b6f39bcb7f71d7c74a0615299cd1231eca4691514115049d22427007d218c537524003d0e452555dc44e0133842639a85511419687132978d0acdfb0433a8c605b1b7185ca28a7d3a39074bc12d44a57d33f09c9a3f950c1 else 0x2142a338160180a0a96095cf1f7c3a256c85aa5be716a81ee2fac2804b8856c14f0522848239c060a9d93a4e1842df268158080b0106df19443916f059db62727d0a43c312354dfcb354a0090e928d02b21d8e8009c968826fd250606860007f5a7442c10af54489da24f8915138c153)) else (if page < 20 then (if page < 19 then 0x348e81a3bc04dea78278357eea3184483d568080f851883506ef28df3face8f518c8b3142c4f576b2817614d851344ce3631e8b026ec8afc38f0d1921850414108d9d36726318a0524175148c512fa3f36fc60188cb9b814888e925a9c4b85b129db3b8a94c78ae33e27002497305b48 else 0x7e2a083a00a1d9787888c7895e1d765538745ce3f1811a10c60540b2609581660a94e090b56b39b7c52a14ca8819d551068d2497f713cfe055ca18a7cd8ff440021673f8451564950df8ebd64d3c426f64a326ef0b421418f9d65574c5a4c691817815be073725a64a34f52b72450c10) else (if page < 21 then 0x2ec814d00e15a0648911f98a611e487191164413a17e98d92494936c759a7613f8dd1c38cce2d342dc692189236139de7714e018a8ce12579ac20558624fff40062c03f68ff68b1015700019aa57da1e779adec99205e94773dda9746215aa71e08471c4e35018d34e8c50af25022722 else 0x9a9be57b7d9de747dd609f5402d002d98553657f5819a19155d827c6011ccaadd5c566a0aa263ff54c8082dcc401785b1024137c482c0ea49a4b8b0fa122a30b8d520b150bf243c99f76addea79282a25aba80007453620d6928b53855f034dcd6e053d28948e50c842cd264398520d))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x7c7262c42c9f414134bfd413160e5bad004993dc265af68063fa96cf5f55c9e4ac26c4603669d8ce643f13f4b4b64aaa4f8ac179e50b419b540549b614159025ae30e4a2aa184a1595901159644ead5c89a7a1b33a1c84f2859bef55055408a3838e01028e7865dfde431901c74b9e95 else 0x2ade14305dca53fa22bd7a213057b61d8f97c6a556b868a6a61e8c1814e8a59d5e732217e63f914a8bf917e136659a76c7b85ec895c235185f239da94d9dd00bea3aa72a5f79e51e0e7b969a8999e74ea6d1d3c74eea24a6a69b5a77678fa71aa23a0595adae0aa1c7f9a2ef8b4a2cf) else (if page < 25 then 0x14014daa1a20722660328a4c040565a1969656195ba20a03d65951087849854434df9479ee6625ae556d7d95ef654fd5704da226a4d72b654676b644275298283d8366f1d0057c89f487e262a57c8223d8ead73f82acfe602be2bf0215237771dcbb57e55bb3fe0fc75ac67639009594 else 0x8385f7b6746804614a8660c6a2a96d9d5ea83c289f8461e276de4ff26fad7c324a9d4485c138126e20d89fd1c746131be610804065ff67fb71ccb8997841905d9816e042a7fc3a442df82e924e09acc49495156c4b657cd46c5b1d430950d425d95e71de33d25321719fe417f72fdb52)) else (if page < 28 then (if page < 27 then 0x55722b17d09f1f90f502659ed25c35a595a731a77d689a45c64d0bd5a049c6202ccff53fb63175ebcffa5590af98a4de3e525e34a9a4ddbd5ea1b7891f110b75ee2d764ddd8ca1916c524f1e8c4e142bf6bb1c6c613889a345892024481cf07fe8637cb4b092de42cc5ba1d24993694e else 0x405e2828a0ddae3efc61b68b8fc081260290b0e391093d7ad3efa2bb875a3d98af12408b7a733408247f3ffa10082cc8640541d8781d405f2c4832759f5a9472026b38adddef9c8c17e55ba80153f8ff754514ee53e07bd9259c6d45d80426541e347f26952819c2c20009ba43fa461c) else (if page < 29 then 0x5c91e7e5fe9e426e00ff98e6a44f7905c757921b7f48b935a853109e3fcd93c7c5d00291e64808e6e47e3f8a5e33fec68064e557b3fb0fd83fb8fe4659c4084d6214b8ae62be3fc4fce3fc150855a8fcc4090fcd523c4338b910d43c195535e1579d6c5cfc3019182b3ef5f937f5501f else 0xae14fd08b54d743f295064d5cfc83ff0fd23f24fc45488fcb4d6525f491544450804073f4d36f0ab0fc53f04fd13f3cfc67ca4fbb0348fbc48bd371400d93b366de3f78c993f3fbd941)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xae594bc3a896837b6c06e22cd45d24b22f6083454f604d25603c1b8791da30c8b15365722006030cc9268b88b695cdcb3256a4c8b31d949f185e32530b006b307eb96322ab96ae5ab96ae5ab96ae5ab96495eb965296b96ae5905300054c85298c7724b573f253d906000039e36b0ff4 else (if page < 2 then 0x7b719383c5c076ae5972301b496a8d285fd01aab96ae5833e019008426cab96ae580eeae5ab96ae5ab96ae5ab962ce05fa26e105421e4b442dacb3a2da9945911087b17ec9b3307a8140648b37ae5ab965290196ae5ab96ae5941401841dc21f004b765a2af01b0e870cec33d0cc5689 else 0xae5ab969151421ae5ab96ae5ab96ae5a792ae5ab96ae5ab965b66b9621feb96ae580ef5286b96914c198ae5ab96656645500ec15c8ac9949ae5ab96ae5ab9675eab962cf09dcae5ab966561d2564e6b960838878641182226c62c85ad40e556ec94d49f49b7ae5ab96ae595b3ae59850)) else (if page < 5 then (if page < 4 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab965202b96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae59de3ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae59fb3ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab9642aeb96) else (if page < 6 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae582c4ae5ab96ae5ab96 else 0xae5ab964a1eb96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5921fae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96) else (if page < 10 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae59ddeae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96)) else (if page < 13 then (if page < 12 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96) else (if page < 14 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae59fa9ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else (if page < 17 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96)) else (if page < 20 then (if page < 19 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5a459ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96) else (if page < 21 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab9689b6b96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae59252ae5ab96679eb96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96))) else (if page < 26 then (if page < 24 then (if page < 23 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96) else (if page < 25 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96)) else (if page < 28 then (if page < 27 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96) else (if page < 29 then 0xae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96 else 0x2b96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96ae5ab96)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0xd602f015802f580ec05e02bec05e02b005eb01d80b4057ac05e02d015de02d015802fb01780b40572908eca423329088e701b80bc04fb80bc04e007ce029013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013c08184082021c204101080470810404201dc2041010807e3e11d8f8466080fc04201fbe03f00f805ff00f805c01f7c07e01f00dfe01f00d803ff00f806c02ff00d805c01f0807c02e00f8e8466e808403a015e806c02a00d8403a01b006c6c22f6c07601f00ddb00f806c017d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802eb80dc03e017dc03e017003d701b806402f5c032017003ee01900b801eb807c032017dc03e01900bfc032017003c101880840233c05e01f007cf00f803c00f3c05e00f005cf00f803c0173405a01d006cd016804401b6807401a00b9202900c8026900c802400f48044012007,0xabc0a8e0a600a330a0509d709aa097d09670951093b090d08e008b208840857082907fc07cf07a0077207440716070006ea06bc068e06610633060605d905ad0580056a053c051004e304cd049f04710444041603e903bb038e03620334030702d902ab027e0250022301f701c9019b016d013f011100e300b50088005a002d0000) else (if page < 2 then (0x5d028813408b7409a04b022db027812c0176c09e04d025e902c812408b640a2049022d9024811c08b5c09e047003e7027812408f5c09e049023d1421b8a0650228017140aa045002e2815409a045c5024811400b8a055024811728134092045a084ee82137a084be8212da084a68211fa0847682119a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101e00e00600208102080c40430204101c8086080e40620218102080f40430407a031010c0810407e0218203f0188087f810407e01ffe04101f80be080fc05e01f8203f01b807ff810407e03b8203f01d807e080fc07602f9d84be7611f9d02e807c03c01d80c805401a9d02e80f403e01e00ec06401abb03d80ec05737097cdc23f3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d6e07701b805edc0ee037013c101880bc0530406202f016cbc25b2f094cbc23f2f08ccb42532d08ecb4233880b404a00d,0xb5b0b2d0aff0ad10aa30a750a470a1909eb09bd098f0979094a091b08ec08bd088e0860084a0834081e080807f207dc07c607b0074c06e806840655062605f805c9059b056c053e051004e204b404860458042a03fc03e603d0036c030802d902c302ad024901e501810152012300f500c700b1009b0085006f00590043002d0000) else (0x2e2141b884bee212db884a6e2119b88447881b40d20518103881b40d30207103781a7f81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de04fe206f03580bfe81b409a02dda06502680b7881b409a02dfa07103680b7e81c40da04de206d03280b7681ac09a02de206d03580b7c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029f206903281274819c092029f206903380a7881a40ce029fe05f027807ef815c09e01ffe05f02b813ef816c09e01fae8516ba11bfa05d0268077e81740aa04dfa05d02d8076e816c09a01dfa05d02d8136b2145ac84afc8164092019f205902b8066c815c092019e206102881278814409a011e206102881378814409a049e2061028813e8813c09a049a785069e12da701b80bc050027812808c00ea703380bc050027812808c00ecf037813c01f9e05f027803f3c0de05f027ef027812c08f9e05f028813f6817409a045,0xad20abc0aa60a900a7a0a640a4e0a2009f109c2099409660938090a08dc08ae08800852082407f607c8079a076c073e071006e206b406860658062a05fc05ce05a005720544051604e804d204bc048e04600432040403d603c003aa037c034e032002f202c402960268023a020c01f601e0017c011800e900ba008b005d002e0000))) else (if page < 5 then (if page < 4 then (0x2ec13a09b045ec826412e089d705b825c10fae0b704c825edc132097043f08344142091b10508244113620a1048823744162091047d8828412208fa1048823c113620af048823f3c15e091047d6827411a085cd056824411b3a09104682173413a08d045d6827411a08bcd04882341175a091046822e7412208d045e482a4132089c90548244113920990488226a4132091044cc8244112085c904c822410f52091044821e64122089043c081e40e20418103e81c40830207d03c8106fe179bf853efe141bf8466fa179be85c6fa14fbe8536fa141be84befa129be847fe81d40da05dbd8577f81ec0d603bbc853ef214dbc8526f2141bc84bef212dbc84a6040f206902cf903a81a40b30207903b8167c81dc0ea069bb8566ee109f207702b80dfc81dc0ce037fe07903b80dee2149,0x97a094b091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05fd05ce059f05700541051204e304b404850456042703f803c9039a0384036e03580342032c0316030002ea02d402be02a802920264024e0220020a01f401de01c801b2019c01860157012900fa00cc00b600a00072004400160000) else (0x19e0cd065822f6c19e0cd065f3833c18e087d7067831c10fce0d7067831f5c19e0c9063f2831410a045e506a831408baa0cd0628117541920c5022ff82fc16e0afff05f82ec15ffe0bf05d82defc1760b7057ff83ec17e0bbfa05f02f01760b2055026af81780bb05902a813403afa05f02f01760b205500ebe81780bb05902a813403abb055826c0777c0b805b82c814c09601b7b02f81700b7059029806dec0b805b82c814c09601b7b82dc12e037f705b829c06f6e0a704b80defc16e09701bfb82fc1720b7bf05c82dc12fe20b10548247c41620ad048d882b4152091f105882bc123e20b105782a6c415e0a9048f882c415e0adb105782b4123620af05682a7c41da0b1056df82ec15e0abb105782b4157d60bb055822fac15e0ab045dd82bc15608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b4157d20a90528227a41620a9052df82dc15e0a7e705b829c10fce0af053821f9c16e0af053db82bc14e087e705782a414f5e0a9053821edc15e0a9053f08304142091e10508274123c20a104f82476c17609b045ed827413608b,0xcd10ca20c730c440c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009ba0964090e08b80889083307dd07870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x2020ff07d82ffec1d60db05dff83ec1b60bbff07d83ac177fe0fb075836ff41f60db05dfe83ec1d60bbff07e83ec177fe0fd07d836fe41ee0e906cc041f20f7074fb839c1ae0b7ff07b835c16ffe0f707382dfe41ee0e705bff83e41ee0b78083c41da0b1f107783b41d3fe0ef06782bfc41de0cf057ff83c41de0afff07883bc19ffa0ed06682b7c41da0e5056fe83c41da0e5fd07683ac19bfa0f107683afa41ca0c9054f883a41ca0a9e90738324153e20e907382a7fc1c20df067ff83841be0d7e106e833413bfa0e106e8337841ba0d504efe83841ba0dbf90708364133c20d90648267e41c20d9064f083641aa099e106c835c133e20e10688247c41a20c9048f08344192091e10688334123e20d10678247841a20cf048f883841a20cfd10678324123e20d106783274419e0cd048f8834419e0cde1068833c19bdc0de068033c1940c60476f833c11e04fdf067831c09fde0cf065813f3c1960c7027ef834419e04fdd066831411bda0cd0658317ac19e0cb045ed833c19608b,0xbea0bba0b8b0b5c0b2d0afe0acf0aa00a710a420a1309e309b409850956092708f808c80899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01a701780149011a00eb00bc008d005e002f0000) else (0x7003301200600260043801900900300120021900ba0480120074010f804f02400f001e00870027812006000f00433013c09002600780215c09e04800b803c0109e04e024003c01c008714189c5022404103fa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702bea8157440a39a04dc9024df80fef407b72039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083e41e20e18083f41e20e18083f41f20e18083fc1e20e18083fc1f20e18083fc1f20f18083fc1fa0e18083fc1fa0f1,0x7bb0772072906e00697064e060505bc0573055d05470531051c050704f204dd04c804b3049e04890474045f044a04350420040b03f603e103cc03b703a2038d03780363034e03390324030f02fa02e502d002bb02a60291027c02670252023d0228021301fe01e901d401bf01aa019501800150012000f000c00090006000300000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x33011d60239c0472808fa015002d500c8057a01900aec0277009d601b005cb006802eb006802f600d005f80340173805c00f7007801e7004801fc0120078a025002c500a80162803400b140120058c00f60078c00b6005e005ed4757e2c703d846affe07e03800fc07c0307e03800f80730307f03c01c007e0380183e01e00e003c01c00c1fc0fc06601f80f804cfc07003300f80600267f03f017407e03e00ebf81e00ba03f01c0075fc0f005b01f80e0036f005701cc0e002efe05b02b00fc0360166602a00e604c0147f02d815007e01b00a2e816c03a01b008ff015c07c017008fc0158070016008f20158048016008eb815002e014008ff81f809e03f01f003dfc0f804f01f80f001efe07002780fc06000f7e038013c07c030007b3019009e026012003dfc09e03f008c03d9809e026008c03d9009e024008c03d900a804e012005001cfe04e01f804601cfc04f02700f801e00e70027813806000f0072b813c09c0170078039fc09803f008c03190098024008c031e00e004801c00c0010,0xc0a0bf70be40bd10bbe0b9f0b7e0b5f0b4d0b3b0b1b0afa0ada0abb0a9d0a7d0a5e0a3e0a2009ff09de09bd099c09890978096509540944092c091408fc08b30877082e07e5079c0753070a06c10678063c05f305b7056e053204f604ba047e044203f903b00367031e02d50299025d022101d8019c0153010a00c1008500490000) else (0x62822410b16085fa075032f903a8157c81d40cbf40f2075e6033f6073ee073ea073da06b015ef03681afb819c04fa40ce027ea065022ed03281179808f5808f981af3808f9819f2808fd816c0377c0b601bbe05b025dd02d806fd81740b77c0ba05bee05700bd902b805fb81640af5408a015ea055022dd02a8116c815408b6c0275c027cc0af6c0af5c0ab4403201500980480228013e810407b0407a01d8203d016c101e80efc81040730407201982039014c101c80dfa8096500afa015ea039e402bc8097a80cf3012fa033e4067d80dc0679405a025b404a005a404a005b4052025,0x71b06f906e406c306a206810660064c06380624061005ef05ce05ad058c056b054a05360522050e04fa04e604d204b10490046f044e042d040c03eb03ca03a90388036703460325031102fd02e902d502c1026a02490228020701e601c501a401830162014e013b01280114010100ee00da00c700b400a100810060004000200000)) else (if page < 10 then (0x1c50268127f41ea0e5fd07c83d7ec1d60cbed075832fec1da0ebef07683afd41ca0c5ed0728317a41ca0c5ed0748397ac1cbce0e5fb06d826f6c19609bdd06d826fec1ba0dbdf06c835fd41aa0c5dd06a8317641aa0c5db06bed83575c1abc80d4066032018a084e4066032018a0840227e82f413bfa0bd056de82b413bfa0bd05dde82ec13b7a0bb056fc82e416f720b704cdc82dc153e80bc05c02c8148094f504afa82969412bea0bdbd04ade82e6f4167720b3bb05b82cf9415a0a5ad0528217941520a5a90528216b41520a5d504e82567412a085d504c82566412a0859d04c8256ac13608bcb046822eac11a08b8f046822f1c112087a7044821f1411a085a504682165411a085,0x84d082a080807e607c407a20780075e073c071a06f806d606c106ac068a066806460624060205e005be059c05870572055d051404cb04a9048704650443042103ff03dd03bb03990350033b0326031102fc02e702d202bd02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x18d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c74038a83a81cc06a03372c38183900c9c08db20da02d6da35883500a9b60d5e0d402a6b03438330099d58e820f003875639683a80d55501140840050012aa022810c00a00368832e8320091da41fc0f803f01e3b583e00f1c506703038a0c0027710175c401d71006ddac1fc07eed60fc03e73e38bf14376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c004a004d81800b602080dc06002600f80663804501e008003a01a002f702ec1600af053023a000fc07083781b40d806a03401993a03d00f807803b015006bf01da0e706602b2000f907a039c1c20c905c7141ca0cde283941930007883b01d00d0057d0018008002080f80600208f013c07c02000f806802d7004001c40d806102780c005fc506683265c06e01f00c005e02a0135c010007103601a00a0030a601b00a004d02501100197004001c40dc06c0278134061520a004c8258128091,0xd1d0ceb0cb90c870c550c230bf10ba50b730b410b0f0ac30a910a5f0a2d09fb09c909970965092608e708b508760851082e080b07f507df07c907a4077f0767074f0737071f070706ef06d706bf06a7068f0677065f0647062f05f00572051b04d20461040a03ce03770354033102e70290023901d501b2015b010400ad00490000))) else (if page < 13 then (if page < 12 then (0xeac7030b802000e206402781340600298003fc1c20d5068033c18b900a804c022410c0849d02e80f403e01d80a8035d58e060e403c81a80d20298003c41dc0e807082bc1230007883b81d80d0054f140ca04de2010407fd00dda06a0330193811ac7880c5022f883901a80d106783141092e03700f806e03001780a805369813801ce283f01f00cc06401f00f1c80d40660314152091044eb02781300970437883b416e0af054f683ac1600af053023aec16e0b0057829811c08bee05f02bc1540a60474b807c03701800bc05400e003d540050018009b80bc050027413408cfe07d03c813c09a03b01be602b013808f04682134018a0b0050024410b920c505c02c014009904a02441197004001c40dc04f02680c005b40060020008203e01d80e0061fa0d505e02e01640a404cf003300d406603201800997c04001f40e806c02e00f3ab1c0c0d406603275638181c40de064027d700f806002e81680a804c9701b807c030017808e5807103280ec05e02ddd86afeac70307201fc0de064027f4038b81bc09e02f9802c011004802000d005001800955010804f00f803c009e20ec073834019e0b0054c3009802c0080034014004e606b03381900c7fe07c03dc1cc0d6e406a033019004401200500180096d03901a80cc06401149c0e406a0330190045c80b405602a008802400a0030012ee07202d01580a80129581c80b405602a004a3607202d01580a80128b81c80b405602a004aba07202d01580a8012a281c80b405602a004a4e022009002800c0048d808802400a003001212022009002800c004a2808802400a00300123207401e00e006402400a5040e803c01c00c8048014,0x132812a81251120811b11158110110b7109410711032101a0ff70fa10f3d0f180ec10e6b0e2f0df30daa0d540d0b0ca70c750c2c0bd70b8e0b450ad50a710a0d09b70961090a08cb087f082807de0794077c072306e40675062905d3057c054005040495044b04010392034802fe02b4026a022001d6018c014200f800ae00570000) else (0xb705002741320960445c028013a09904b0223d01b80d806a8310129b80bc0500274134094fe06002fc1740b604f7b03781b00d7063025a000e106f03701a00a08003841bc0dc06c034230058010006402c008bc05002741340940464041fc0fc07c03c01810007e83d01d80dc05e6702b813c08f045021ba01700a90530290111ec0ee074039c18c0a6ca055026811c08c045f803001620ac0540243c01800b105702b01510007c83d81e80e805c7d03781b80db065026a000ff07d03d81dc0defd07d03d01d80dc05e4001fe0fa07b03b817df00e006c83581a80c8b8050026412c0940445e010007903b01a00b1a00b00488238118088ee05802bc1540a60477f037c1b40d6067027a5806c01800b405400cd0058028012208e04468028012208e0460222c01400910470230111a00b00500244118088e106f03701b00d00504001c20de06c03401410007883b81d80d00584001e20ee0740340161b00b80500264128088c8054024011208604263029812c08e044021fa01700b00548298149f00f007483981c80c8f807483981c80c80547e03b41d40e406602b3b01780ad0550290119980ac04e02341140848003f41f40ec06e714192085bf02000fe076030816c07c03b8e00ec03e01d00c8033a01c0ef008003c81d00e206701bdf010007d0398170079e20e505b82bc1532c02680f006002d01500938a0b701beb831c1700a004c8253601700a004c8258129d00dda071037819005fc4059f1417603bbc02000fa07903b01a0071d58e06071036819808a02d,0x11b8116f112610dd1094104b10020fb80f6e0f240edb0e910e470dfe0db50d6c0d230cda0c910c470bfe0bb40b6b0b210ad80a8f0a4509fc09b3096a092008d7088e084507fc07b30769071f06d5068c064305fa05b10568051f04d6048d0444040703e403800336031e02c7027d024101ea01c7017e013500e900d300b000590000)) else (if page < 14 then (0x1c20cd05e0274134091bd01f00f606a02d00ea5406a01d00b805600a8b015806c01e00b801aec07e03c01dc0cc0568d016807401c00d802a5406a01d00b005600a93019806c02e013801a4c06601b00a004e0069600ec05e02d0148033c41ce0b705682a6d813c09804b821b6813c09c04d822b5013809804a8213880cf027c001fc0f406e02f010407c03c01c00c00410007883b81d00d006002b81500900185f80fe076037016c09e03e01dc600d204902280e004001900a5c019e08003881b00be04f018460092038010006402c014b802000e206c034013c0612e03700f806002f013002e3807b02d80f004001d00a7c839c1b00d006783241117e03f81e80ec07102f00fa1004801400400120060025200d0058028012408c044bc02000f207603a01600715803c01800b205602a0122d807c03801b40d40640264b80dc03e01800bc04c00e9401a007002901300900112803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c00520260120022f007903b01d00d005801c5e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d025003220050018004401c00c0045f810007f03b01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03e01780a804c00eb801c40dc06c03401400617004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e03700f806002f015003a3005801c008003201400446007002000c8058028008cf06482c0140099048823a3803c01000740340140064700b803c0100074034014c002040fc07c03c01c00c1a00c5050024411c085c505e02c015a0aa042c001fa0f407582ec15bc20b804e826412c088,0x14e5149c1452140813be1374132a12e01296124c120211c6118a114e111210ef10650fe70f830f1f0ebb0e640e0d0db60d5f0d090cb20c5b0c040bad0b560aff0aa80a5109fa09a3094c08f5089e084707f00799074206eb0694063d05e6058f053804e1048a043303dc0385032e02d70280022a01d3017c012500dc009300490000) else (0x6ae0e282175707140cbac41ae05a02a63605b02b806c02eba60ac0165d305400a2fd82b805d97c190048d120ce02768906601335703300997e015802cbf00a80146db07001836d83680b597017403ac680b601b63405700bb4303200917441580a801600a2fd02b015002c01471607203800c8060e046af02d01580a9c08d860d502d015b811abc1ae05a02a7e03c01d40e405e02c015a0aa0525f010007d03d01e40b803c8003f41e80e106d82ee3803c010007403401900671427407a01f00f007603700d7141e00700260120047c506682165804d01e00bc05a02a014ca00d006701800a40220079401c40ce03701800a40494101d80c005a02000e802e5c04f01f00c005e02a0135c0100071027813405e02d8e017007801f00e80640191c02680f004001d00d0053d81ce0be05b82c815203694012407003001480980491e027810406e01f00d00665207603701a00ce0460135f40f405e02e016c09401a8c81d80bc05802b811802d1d03d01780b805b025006a3a04a015006801c00c005df80fe07d038813c07601ff907083781b80d00504001e20ee06482a4123780af05682a411808bbb05802b4148091045e802c014009b048822e5806c01e00c005a0238e00b404001d00d0016e015a0a90530244111b00c505c0280132085e706482dc1520a40445b82c01520a404c821e000ff07c835416e099ee05f02bc1540a90475d828013a094048822e300580208074032008,0x10ab10861061102f0ff00fcb0fa60f810f5c0f370f120eed0ec80ea30e7e0e590e340e0f0dea0dc50d860d470d080cc90c8a0c4b0bdb0b840b3a0ae30a7f0a350a1209bb0964090d08b6085f080807b1075a070406ad065605ff05a8055104fa04a3044c040303b90370032702de0294024a020101b8016f012600dc0093004a0000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0xe201fc0f4076037017807c038013005b1c15c0a8053fd03d01d00d805c01e00e006402400a5540148064014009eae6b1d62023d62013e204d825c06701c00c005e02a00b7602ec15a0aa05482465807d03880ec05e02d0125f00fa07a03a01b00c203cf907382dc1600a90527883ac1760ad0520246f015a0aa0548244119760af056829012208cc6c5d105702a006e027aa80270068028013b00b70500264122087e803c01c00c806002d015009002800cd620e00305f810007f033815c09e03e8003e41e80f007203601900b80547203201680ac054026012008a0120027c839c17c0b7059025810fc507802780e004c024007b58197438a04c0246ae0e28130091550027f40ec05d82c015e0ad04d00ebe41c209d04c825b2e03b015203a01700b25003801800a4046008ec070833c19a0ca04e82323005801c0080032013bf02000fe07d037016c09e03ee806ed011f3e376c6007002000c804c011e00e406002d01640ac054024004b6014007802d014804401c00c0045d82b414009d04a022fab1c0caa812e037019007c03001780a401c004aa804f008803c009a807402e015804801400600276a35781a80cc064eac7032aa04b80dc06401f00c005e02d00700135783800c005a02b0152ec14009d04a0230117c08d5e013e046af039f6a381df810007f039813c07dda8d5e07203501980c9ac40b405602a5f010007d03a013408a03c006c780b604f01f00ec04001f0075601b008803c0170050018009fe0fd07c836016ffe0e106e03601a00a0e046af03c81680b2019fd07083781b00d00507082c012208e0460223f41f20f60708360171fa0f907403841b00b8,0x13041286125711db119c1184116c115410e3109a10430fec0fa30f5a0f110ec80e7c0e3d0df40d780d530cfc0c8b0c0f0bb90b620b230af10ad90a760a3a09ee09a4094e090408a0087b0863081907aa073b06f20658061905b7057804de04920449042403ff03e7039d0351031f02bb025701f501b90170012400db009200490000) else (if page < 17 then (0x8f01fc09e02f010007c0357803e81e40e205802480e3c419a0bb0568290123b00c905b82801320879601f40ca03001680aa3005802080740320169401a006e02f01680a63005801b807c03a0199400dc05e02d0148023341780ad05502a41230007f83e41ca0b7054cb006002d015007400b6e0a905002741320878e017008201d00d00670207c03c01d40c8054a281f00f007503201538419a0b004e824410fcfc1fc0fc03f01f39f83f81e007e0385d204f024003c010ba409e04c00780315fc1f809c03e0072e9027813801e00e5d204e0260038018e106d82ec13a099aaa0fc05701f005d5541fc0ae03f00bb9f83f01e007c038703011eb12aa04781a805e02a00f804001f00e80380097804001e40e806803001680a804801c006002580080037010407c03c01c00c005e02a0076002000e206e036014008203e01e00e00611808400e005002000e806402c01000300127412c03d00f807603001680900177809402dc10007903280dc060029bf02000fe07603701ac07c03b8f015c09e03e010007c03200e8f01780b604101d807c02c00ea081f40c204d02080c005a00ce2038010007103000c005e01f9701c40d603e01d80c005e00e9701b806e03001780a403e00ee805b82c01520a004c822006f1e02f00ec04001f00b003af808003f81f40e804d01dca00f204901800a4048008ec07582bc15a0a9044021e5807103580ec06002d0127f83e41ec0ee070833c17d2c03601140780300168017ab1c5c1d40e603881bc09fb80bc050027413208ce106682f013a094048fa02f01700b2056826410bc407c82475883c00e12801c00c005202600680165c07103580f8076030017809af807d03d01940b804d01e7802b013c09c0380104058021d6206a0330193f81c009e04e01f80c0041010ca00e206702080dc052024,0x14e4148d143613ed13a4135a131012c6127c123211e9119f1155110c10c21078102e0fe50fa60f670f280ee90eaa0e6b0e2c0df00db10d720d330d1b0c810be90b5f0ad50a4a09d90968090408a0083c07d80774071006ac064905f2059b054404ee0497044103ea0391034802ff02a902860261020a01a6014f00ec00ba00570000) else (0x1ac0cba1c5028813c023ab838a0e5e706482c015e0a9052022358197438a005f907b03941c20c505c7f835c17c0b805b82c8132036fa05f02ec15409a01d6b032e871410b8d816c0ae02080fc03f7804001f40f206802c00e2fc17804001fc0f2074033817807c038d6065d0e281578a0c0028803e3005801c0080032014003eb103c81680b2019c002c010407c03000e80640119701740ae05600af58853819c06e03201780a8050027812401dc40ca04f01f00ec05e02d0074b807c03b01800bc05a0260077101f40bc0578268117ae0c905c02dc14009904a6ae0e2801758197438a0d5d6205f02a013c03f760b005682a814808cd0058028012408c0300148080033c508003e41e00d505c02a3fc1f20be05c02dc16409601b55402780bc01e0049601b007803001680a4019a00c5058024411c08594019408a03801800a404d8d016c0ae054009e5004501c00c0052026002eaf07f01c40de064027f5638183981c80660326002000d004101f00f00600290130093000fe07103381780a004101f00c0041550100071032814007803801680a7ab1c0c38814104001f40cc030016e001d008203e01900c004801d00ce001e40e206e028010407c03c014cf024810406e01f00d0064029c407a03301900c505e02e0133f00f007503501980c80540117c03c01d40c805a02b0150025fc0fa07403881b009e03b00fe0010407c03000e806402c008e806c02dc1520a004c822006f3605b0104076037013005ae0080038819c0a002f014df80fe07d038816c09e03eac054027812002500f00425003701800a4048019003f803300e005a02b01500992803400dc06002f01480925004901b80c005e0290125c00fa07103701a00a0030e284d80ec04101d80dc02d1c03e813405a02000e80523005801b808003e01900a4780bc04101b807c03200ec005a02a0100074034005,0x1569151d14f814a21470142713c4137b134912fd12a6122811f611c6116f113010cd108e10010f9f0f3b0ef10e9b0e760e440e050dbc0d4d0cf60c930c540bfd0bb40b5d0b1e0ac70a7b0a2f09b2093508c2084f07df076f070d06a9064705e50583052004bd0466040f03b80362030b02b5025e020701b00159010200ab00540000))) else (if page < 20 then (if page < 19 then (0x8e015408a03b010007c03b0007f83e81dc0de05bd0018007d03881040700300104780bc037017808003e0190077f03e01ee0e906b71017e0aff605f02dc14c09601b6b032e87141cbc407d02f817808f045c700b8041010007402800ce283c01ca0700260123ab1c0caa812e032013c07c02f01680a4009da8d5e06f032013c05f3a05d00f807803b0190034017ac41f006102d01640a9c407f82fee902781380610208086fc08003f81e80dc04f020807fab1c0c0de06402780bf0009e04101f00f0070030010007c0278004101f00f0070030017808c04000ed6211e02b015009e03e010007c03a00ed006602e01600ab054829812208e0440212000ff07c83d01b00b7c680b604f010407f8d015c09e02080feaa83f813807e00e55507f02780fc01eaaa09e04e0078039740130018ed45a702d01580a95541fc09803f0062e8027803d74013801cfe07e03e4180011ba05a70115d22d4808ad4827804401eba45a704f008803db20d505e02e01640a4d805c02a414009904a02465c07f03580ec06e03001780a75881ce740ba01f00f007602a009de02e00f807602000f807402800ef907b03781ae0cf064825b7607140b4056d006782bc15a0910460223fc19e0bb05782a414c0918003841aa0cf062828009f2c03e81ac05e02d014f02357817c0a804f00fc001f40f407903b01b00d003c01c47807c02000f804c01d7804001f40f206802b80e35707141ab40060010407c03c01b80c0041ac0cba1c506603238a0d505e02b014009d04a0240109ca0c905802a41233605b01d807c037013005a2004f02680c005a011007002358197438a065d6065d0e281c40a204f,0x130412ad126311ff119b115f113c10f310c1107710200fd60f490efd0e990e4d0e2a0dde0d7a0d2e0cb10c340bb40b2a0ae00aa10a620a2309e409a509800941090208dd08b8087c08570832080007c10778072206be06a6064f05e0058a0558050204ac0455040b03bf034f030502ae0289022501e60175013900e2007e004c0000) else (0x2b412208d0436282a412208a044c001fe0e406a033c17c0b7d006682c0140099048823b3c12208f04257e2aa804b3c15e08f04257824411e0848a043021300100071037014009a04101f00e005b8d8ba20ee04c823810803601700b0051fe0e706f03601ae0c604b6c02801320960445e028013a094047822f5885f81a808003f81f40dc06402a013c07dac4ba009e042013c01e004d6217e04001fc0fa06e03201780a803ed6217e072035010007f03c81900a804f01f5f810007f03d01b80ae03eeac7030b802000fa071032013c092030fd0708274134099bc02000f206502c01140710007c83d01c20c9054cb80dc03e01780a805200e97019c09e03e01800bc05200eff07c83d81dc0e106782effc1fa0f9076037015b7e8ba20ac0540097fc19e0be05802bc154091ba409e04e026003c015d5e0e003501980c8060e0067027812004e02080871b174415c0a802080c7c41d60bc05802b414808cc505e02e814009e04e825010b74813c0980480104043c5072838013c09c02080876c1780a004e8250119c00ce04f027009c041010cb807c030017808c01d7804001e40e6068020e5c31a04b01740ae05601b008203c0127e83e41760b805902901297e04001fc0f407902780f806f8008003f81d80dc05e02080f8060020fd07703b01d60ca05d82ab5881c40d406902280a79418a0bc05802b4155c40a082000f204901800a4011c407f83ac1b60bc059022f8a0f605c02dc1640a604b4001fc0f207403701a00bc03e01bf0307801c35881e40d4069024eb106b03500f2059024f1409a005d6214e06701b80c805e02a014009e04d0077883941700b005482238181c80d40660326483141700b005682a414d9702740ba03980f807801f00ee5c09d02e80e603e01e00aa3004901b808003e01900a4e817403e01e00ec04601a,0x14f214c31487143013da13ab13861357132813061289120911b31177112e10a110480fc80f3b0ee40e640e280dd10d870d300ccc0c760c2d0bee0b980b4c0b000aaa0a5e0a0809a50959090208b90863081907cf074f06f90695061805c20576052d04c90472041b03ab0386034702fb02d8024b020201c3016d010700ae00570000)) else (if page < 21 then (0x4a00e204901800b4052019c0052026010006402c005b201d00d806600a0030012c80b405602a00e806c033bc01e40ec0710328106500710328104052026ec05d82c015e0ad0526d833414009d04c822e5004901b80bc05a029be01f40f206c02e0106f807d03c81b00b6041d5e0fc03881b40cc02df106682ec1600ad04368706601f40ba05600ef1025c07103580bc053c409701c40ce02f016f3f07f03e00fc078ff07e83e41d60ade201840aa041010f3f07c03c00f0070e820f804f01e003d5541e009e038007aaa83c013807000e6af07001cc0c10107c83c4023d58e0655409604a00e206a03300f007002d014c780bc037010007c03400ee203fc1e20af04882125c07f02780f806002f015003ae800b404a012005001bf419a0ad0548246f012804001e40ce03701800a7880f105682a7c41700a90530290111760b005782b414808cba009e04c010404374013c09c020808758197438a0cf0580280132091e005d027813806002080e8043f209c04801040430007c83c41920a004c82478a0e504e007000b74813c09c048010404397c38a041f9077039c19e0b705802a414c09e04880dbb81b00d7068033c1940b8050026412808ef1077034017c0af0500244109dc0cf05f02c015e0a60427c83c41c20de0680280133b80bb05b82a414009d04c8213a018a0b705802a412208a0426783341400910460220109ac438807c03c01c34019e0c5058028012208cfb06f83581a9920910450226aa83f01c007c03055507e02780f801eafc03700c805c014004aaa0fe05601f8059c4078833c15e0a0048dd22aa83c013007000c6362aa83c015c07001777033c18a0bb05b82c015e0ad,0x133b12e41290123a11e4119a1150110710be1074102a0fe00f940f4b0eff0eb50e6b0e2c0df00db30d740d350cf60cb70c850c550bbb0b640b1a0ab60a6a0a2e09ca099a0951090808c9088a082407c10785072e06f106a5068005f6056c050904b3045d03fa03970341030202ac027d024e020f01d00184014500fb00af00630000) else (0x460070037010007c03201400465d0e283940abc80cf05f02dc1600af0424001fe0fd078039019e0c505f02f0158045d621c403f01f00e1dac3880f103e01e38a0e706382f81700b70595a02b015006601200500180093a05d01680ac05401f00f007601a009002800c004e283341760af05682440837004001c40ca04f02280c38015809c030010407bd00b00548298111d80b005682a81198d8ba20ae056010406374023009c04c00e004001600465e05d02b008203de7c1c5035019bb51d04d5f97438a0e003501980c197438a0f803881a80d2066026716358197438a0e4ba409e04e0260082021e2050018008002080c25c06e02780f806002f014801f2e87141e0070035019aaa05200d0058028013c0920110050012d415541200120087563819550180080037019008203b01c00c005e00e0027563819ac0cba1c50b802000e206e02780c005b71068028012208e03400f007003001680a8053ac4aa811e042015009e03e01b808003e004eac703358197438a17004001c409e030014e002000f205702080f80780370100066e807c03b01800b405402000e8068019ab838a14104001f40f203801800b40530007f03b01700b604f02680f807601abe047010007d028813408a02000ee002000d004101d80dc05e02900450410007d03c812408a0300148092600b004f02080dc03e01a00c8052300f907b03a0170075010006402da00b704e826412208e04402136c1a00cd04e826412208e0426783341960c50500264122084c004001a008202d0148080011ac428207d03c81700b004101c6b108003fc1dc0e406f02ec16f8004101f00c003a019007801f3c0fe07d038813c07602f016c7007602000e805001e00bba60f106001fc0fa041014dc0100071033813c092030be05b82c815209904380db8a13a03580ec06e01f00ecb00d804d01800b405201d8c00dc05202000f806400b7003c81c40dc05002080a6e007d03c81c409e02d014cb00fa06b01800bc05a0249401e40ce03001780a4049c404001e40ca04101800a65c07102780dc05e02900fcb00fa07101e00b4054029,0x180b17a71775171f16941655161615bf155d14b81461140a13c11385134912fd129712581226120111b5114f111010c4107a10160fca0f4a0f0b0e570dbd0d250c980c0b0b8e0b110a910a1409a3093308c2085207e1077e071b06b8065505ef0589052604c3046c041303bc0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x6702b813c08f042fe83981c80bb05802b4149abc2500fe07c01f80d406401800bc052024bc05b829414009d04c82165007903880e0060029011e3509d02e807c02300e806a5004901c00c0052023e2835c17c0b805b82c814c036c6c5d1057829c082039ba01c40600104043e20e505c02c01520a6d621c403d81c00b7d58d621c40be05e027408003c81d00e005802a00e2000ff07d03841ae0be05bdd204f02600c2041010eb10bc02000fa07903401740b4038be02000fa07a03c8134079ac438807b03801980c97e8ba212c05602a009a03c01800ab880f105782a78803de202bc15a0a9e202b4152091e203f41780af056828013a099d6211e02a013c076037010007c01dcfc1f00f006402780e005900f0067f01f00e004081c4083ac43880fe07e03e01e1c404e8264123c0c0fa07b0330190077d00dda1c409701e40ee06e03200c005fc08d5e55408f03140ac04f024811407c02000f803800dac4cba170066032010007903881b80c804f0186340a082d815c0a804201b809e03e01c00c32f18d81740ae04f010407f97838a0f006603201800ae05600c6000fa07403601600aa04d02480f0029a00cf06682c01520a0048eb10e2830010207102080a78a10007f83f41f20e5070dc0100071037013c092041014eed07c03c01c0081020dd208c027813809801c00dc04402000f0028010004e7e0fc07c03c0102041b803f01f00f006402b810007802780c005dfc0f807802d810207e02080db8a0e505e02e01600ad054dc02dc1600ad054824411b9781740ae04f010407e01fcba1c5078014409e011ba009e04c00dc02fc08cba1c502d015b1b02b812007102080c6fd02b012007102080c78419209904b02463c05b02780dc04001f005d5408f02100b604f01b808003e0060026370e283039418a0bc05802b4119700b705802a4148091043de41b80bc05002740e806c01e00e006402d01500932f071018009e04e0240043da8d5e0f003871015e0ad0500274132084,0x16bb167f1629159c154614ef1496144c13e8139c135d131412d5122e11d7118b111810c1107510020fd20fbc0f8c0f5c0ef80e850e120dc90d7d0d4d0d010c810bcd0b330aa60a4d09da095d090708ae085707f307a7070006b4062905c6056f051904c00474043503f603aa035e032202cb024b022601dd018700e2008900570000) else (0x554027807c01e004f107202f816e0b00578238109c509d00f807803b01900a8035ac41fc0710378192e902781200610208087c419a0b00578280132091e203d01700a404e026c12e084e406782f81600af04200e806c02ce406782f81600af0568213e41c80de068033c19a0c805802b413008e0448218109fe0f1070836019a0a0e203fc1fa0f1ff072035019e0c9048821009d0007e83d01be0d906a02f3f41f20e106f036819e0cdff07e83e41c80d406782fba81920b805b82a414c0a40444001fa0f406f83581a80bced610007f83f41f40f9077037815bc407882bc15bc407c83c41800118003f41e80e605d82b414bc407082e013a099ff07c83901c20d406782fb880e104e82679019e0b005782b414c08be7e0fe07e03c0102041e2833c19a0be05b82c015fc80cf05f02ec1600af04272033c17c0af0550298109c20dd06b0277880af0568247841ac0bb0500274119f20da06a02dc14009904a7101fe0f9078f083781ac0cf064831413a099022f801c80e005a02b015002400a0030013e41e20ea074ff83841be0d4e283c41c20dc06c03501a00a0f1077839015fdc0e405f02c015e0a90470213901bc0d0067832818c0af04270837c1a80cfea07202dc1520a7ed073033415be20ef072033fab81cbb51d040e5fe0f10778393fc1be0d4067ff83bc1c80cffd07083741adde0e406782bf681ac0d4ea0730393fc1f20f4074036016fc4019f6839ff101fe0fd07b0387880f605f02a412c087e106682f01600a904e82478419a0b00578264123c20cf05802b4132091,0x11e711a8114510e110a2105610000f9c0f2c0ed60e250ddc0dac0d490cf20c9c0c460be30b8c0b190ae90aac0a550a1809c20992093c08f00899084307ed07be078e074506ef06bf064f05d205a30574051004e1047e041b03ec03b003810352033a031502e602b702880259022a020801e6019d0187016f013200e8009200490000)) else (if page < 25 then (0x35885f823c08003f81b80b2054027810407c02000f803b5899742e00cc06402000f2071037013c08a0308003fc1fa0ee06f02f8177ca0c505c02c01520888c015408a038010006402d55025011801b80c005202601000640150007883b81ca0d0062dd004e026010005c02080f806002000673f07f03f01f0081020f6b07e03e0102041dda1c507e03e01c00cc0640204083bb41fc0f007002040830007e83e41c20d905dfc03801a80c805c028013209404473f07f03e01e0081020e802680f007003001680a8052026ee05f02ec16e0b0057823810997017409e02080fe5806f03580f006002d0127283141780b0056824410dc80d4068833c18a0910426382d81500a7d6217808003841bc0d4066028013808003e81e40d004901c63605702b0150041018e282e016e0b005782a410bc80e106a034419e0c50425fa05402400e2041018dfa2e882b0150041018eb10e202000fe06402080bc05bc407c83c01920c005702a4132090eac7030b802000e2066032014006002f016eb12e81556fd17443880f101600a3b51abcba0555e7c023d5e0f803881a80d2066014dfa2e887102500b805602a014009904a00c002fc40bf02000fe07903881ac07dac438817c0bc01f40f206102a608104043c506402f01700a004e8264122085d706282e0140099042e2827412208d0436a83141780b80500274132091d406282f01700a004f0274132091042e783141600a0048823f7c1b60bc0500274129978c6a0fa05f02f016409a01d7c03c01d20c50540226d415541c009e04e0180082021e004f018009e02f0078013901a80d006783141600a004c82475784b80e406e03200f806002f01680a404400e0024001f40f207102c013c07002d014e602c01580a004e026412208e04502132e871410a065c6c5f905f02e01640a604b00dbfc1a80be05e02ec1700b7050027413203a01b5d004f0240082021e0057027812006002080b8043ac42f00c504001fc0f206a02a8114071e20e5068033818a0b00577f83e41c20d8067828013c097d6213605b01680b204501f00e006e032,0x17d2171e1684162d15e4158d150d14c3144313f713b8134512f912af123f11f31184112110e2108b10350fdf0fb00eef0ea30e4d0df70dab0d5f0cf90c880bfb0bd60b8a0b580b400ae70a4d09e90983096108f008a7086b0808078b074206f90693064a05e4058e051e04770407038a035802f2025b021c01b9013900e300800000) else (0x1c507c83a81c80be05c02dc1640af0457141aa085cba0cc06403140aa0458003fc1dc0e406f035017c0b7cbc0ba05b027808203f8003fc1dc0e406f035017c0bb8e046807803a010007803a014006002b8a0bb05b8274132091d6207f037819009fc80d406783341960be05b821006d9e0ca05d82bc13408c045c001fa0f4073037018a0bcdc055828013a094045ec032016e0a8050026412809004268033c17c0af05682a012208b027dd00e283f41c80d405b8278108041010eb032e87140e406a03301680ad4104001fc0fa074035817807c03c8c015c08e0380100064029d58d5e073f906a02f016e0a004e8264119d58e061c40a082000fa07903880c005bc40a0819c07c030014809002dc507502dc15e0a70454001fe0f907283141700b7e283f81c00cc06401f80c1978c6a1c507f02e810a04101feb00e283940ab2c03600ec06002f01680332e02e815c0ac04f027007c0300100032fd02b013804101ec001fe0ee06f035017c0bb05beb10e203fc0f8060bf00a804001e40920300100067fc1c20df06c034018a0a0ba00b6040011408203e01e00dc060026010007c03200a0035f810007f035817809e03e01de5d0e285f81fc080037017807c037002f803801a40cc054026012008a0048003fc1dc0e406f02f81760b7d5e0fe02f815009e01faa804500b8028013980c5056024011a08ad5e17007c02000e206e027813405e0298c00dc04001f00c8050011e00e406002c81580a804801d8074037abc2f012807e03e010007c035019006e030014e362e88710122041018dd105702b00d603b015e890e205f01fe0f1070834016008003e81e80f204101e6362e8871016002e0147e82f409dc40bc04a01000790388160052024e0617004001fc0f207203881a80c8050018554011eed0e203c41c0081020f4107f03800fc060e202bc152091ba011c04f027009a03b0100053701760a004e8264119fe0e7072036c1a80cf05f02ec16fac038a0cc06400172e87141980c8032eb103f817c0a804f,0x170d168f166c162015bc1570150c148e144414051395133f12e8129f122f11bf113f10d9106810110fec0f890f090ea50e5b0e040dad0d470d150cbe0c3e0bff0b9b0b5c0af60aa009df097b08fb088c082807dc079d075406d4067d06010567051b04cf041b03cf03ad033c02af0297024b020c01dc0176012d00bd007e003f0000))) else (if page < 28 then (if page < 27 then (0xc6c5d107883901760b70570240082031f8078838019a0b805b82c015c0a90500278132091e203801700a90500274132085e203f01f00b005682801320940488217880f906682a014009d04ce5c0e20300043dac2f00fe07c02000e805801beb132e83e01e00cc06402000fa06e02c013c08a03801800a6000e206e0278134078030016809003bbb41f80f0070020408397438a0cc06401a80cd0007f83b81c80de06a02dc15f740aaa0f006401c00910007c83901c20d4067831413a0998103f81071a04001fa0f907083781a80d004f02700b604f0208066000fd07c83601ae0b7e283c01a20cf04881c00c18d8aa80ae04f013c01e004d601c508003f41f20f104c8240082021e284001fa0e106a03401220780208086000fd078838419a0bb0500246000fd078838417609d04880eee907101c209002080871b17443880f10480104063748afe0f804c01e0031be0d0058028013c09804b8247841a00cc06482c014009c04c8244109740aaa1c5070830015c0ac054028412204f02080f80700308003f41e20e406802f816e0af0550247c41dc0e706803301600ac054e402a014e0a10488224109d58e5a17c07883b415a08003e81e4077f00f007783901b00d00678324150088027c001c20d40678324140099e283000f207102080e006e03001780a404ddac3880f407081f80f90007e83841bc0d004c8247b587102820f107082bc1380990488200083dac388178078838417c0990488214101fe0f607883841ac0d405f02ef5887102f008003c81c00d005801c4b023804d022810406002d015008003a014e406a033c1940c9063030015e0a104f0270130084dda5fa07803901a80cf064830017c0bb05b82c415e0aa047021009a04101d00d805b7e8ba212805602a00700300130022000ee07683a41c20de068033c1980c8050023c11404eba055507c03800f0060c6c0b6057027808203f8c012407002000c804f589748aaa09c00e504100071037014009204501c00c004001900a5540a080f807603801800bc05a02000e80640291801c0080032014007801f8a13602080ec06e02f00c801e000ff07203781a80cf05f02ef3c18a0b0050024410b1c076034019a0ca02080f004001d00d0066e012808c02000e206e024811408203001480800332803281140700300148022fd02a013004101cf3f077833c15e07e0387283141700b0054829b5707141980c8,0x1b681ae81a4419e01962190b18d9187317b2173516e9169d163915ed157c155a14a6145c140513ac132c12ae124a11e6119a114110f5109210150f540ed60e730e1d0d9d0d130cbc0c310be50b8e0b010a810a1e09ab0920087c076d06fa064805fc05b005660527048f03f5039e033a02d6028d0202015d010600c7007b00320000) else (0x1c4070030013c09103c0087880fc07883b01c20cc0568280132094048f083241700a004c8250123c20d006602e01600a004e026412809104402138415a09e04a8244052021cbc1c4078830005c02c01080432f87101f80f007083001780ae054028013209504881f4091fa0e10568278122029010f101fa0d8056828013c09c04c8223880fd070832415a0a004f0264122088e7e1c407c03c0180080024810407c03001780a4011c20da05b828013209604a6e03400f806002f014809801c008fd07c03c41c20bb05682a014009904880eff01c20ad04f02440f8029010f083241600ad0500264123a00b0056828013209104770835416e0a004c825b8810007f83841ae0ad0500264123800bc0568230100071033810407c03c01d80dc06002f014f101e20e1056828013c09d048c001fe0f107403401600ade282b41220218003841bc0d0066828013374838a0e0066032013c0980208087fc1c80de06c03501a00cf063025811c08be2833c19a0a004c824411808ae285040e405a02b013008203700f80640251802280dc04001f00c8017b583f41ec0ee070837817607ee706c034019e0c9054822381197438a14105b01680b205402780f8070037014008003e01d00c805802400a0025540e284782300b602a013c070029010007c03a01b00cf6a357974023005a02a00e005202000f806402800aba011804f027013005801bd5506602bc1520910266af2aa87141c00cc06401839418a0b705802bc1539e0af0548280132091d006782c01520a004e824411c084e283fc1dc0bb05802bc15b97438a0cc0640016fd07141e00cc06402b0150041018ff83f01f40f007703801bc0c005f02df8a17007e034419e0ac04882000c806002780c2e907141ca0e004f0240082021b801e40e206e03601400617003c81c40dc06b02781340617e8ba21c409603b817c0b0057829809a030d5e1c409704a01c007103000c005e02901080478810007f83b81bc0ad04cf4107c03800f0060ba21c407882c005c02c01455404c82441120060026ed0e203e01e00e505b82040839e0c906002f81760b705782b014c09904802133c1920b7057826411c087f807b83c01d20e40647283241700b705482981112803280e006e03001780a40112004401800900400140090030013880f906602400c2051ba41c40480184082021e203301800900308130042010,0x1b191ac21a3719e1194a18f4188e17cd17771706168815e1158b151c1492142f13d91383133a12c9120b11a71150112010c910560fcc0f680edd0e860e200dca0cbb0c070b600b070abb0a620a1909d00960090908ca085707da074206dc06850621059404fa04a30464040b03bf035902c2026c022301cd016900fa00b000640000)) else (if page < 29 then (0xe406a033c1920be05d82bc15a0a004e826410803af1072033c19a0af056828013c09d04a0213b597e8ba20cd050027412804101ef8833c15e09d04c8244109fa0f9070836019e0a004e813ee915541c00900208087841920a90500264129c20cd0568274133f20ee07203501a00cf064031414009d04c8244109c508003c41ca0e0068033c0fc060f106783141520a004c824410900070834019e0c5050027413204fed66b032e87142820fc07c020007803001680a758197438a17004001e40e204f01800bc05be00d006002b81580a00488238119ac4c6a1c506002000f204101f00e006002f01680a404c024e283801380850208087b583e01c20de0678264122081020f8833c18a0a0048823810b3e041010f883841920b00548280133ac0cba1c508003841bc0cf0500267e41920a9050026412900070837819e0cd0500266e903f41e20e1067831412004f0208087c41c20de06a8314141c083880900208087ab1c0cc6c5d10e203c41c00c004802000fe07d0320180082010ed61c40788240102041ba61c40788104063c407802400e0041010f101e009002080c4043c40780240102041010eb10e201fc0c205f0208087b587101f00f10408107880e005702b01220600208084019abc38814107002000da066032018008203001780b7401520a00488238119aa0c50548280132091e283c41a80d006002bc140099048f3f07f03c01380990408104043c407c03c019c0cc06402bc1580a804702000a004101800877683c01c009c04c8204082021eac70332f85c01980c804001e40e204f0185d10e203c0122041018eb02e887101980c005702b015004f01f00c0043ac0ba21c409603301800ae05602a0043978ba21c4097030015c0ac054013c07c030010eaf07f030010007103601900a004f02080f807803801865c09602e815c0ac0540033c419e0a905002741232c03d81ac07803001680935783f01e00c003f81f00d406402a014009e04101f00c0041c5078839415e0a804f0240082031be01f40f206f0358104077c0c2f80fc04001e40e406c033019007774438812c067033015c0ac054013b2f07101800ac0160086bf00dc03e01700500135887102fc08003f81e40e006903201840bc03ece06602b412208003801b4092029010f602ec1600ad048821adc14009904a024410fc083880e00600278122021,0x1ae41a4019b6194318ed188a183e17f517b9171516a4164115d0153614a914391378132e12bb1265124311ed117a113110da105a10110fd20f040eb80e790e2f0de50d9b0d420cf60c850bde0b950b4c0adb0a7509b6095008c3087707dd075d06c3060f05b6056d0516045503e4038d030d029a024e0202016800eb00a200590000) else (0x31b174838a0f0070830015c0ad054828013c0990480200082030010f141e00e10488200082030010ff83f41c20cf04c8246fd17441580a803e81e409a04101800b403b7e02800a80400104078030010eb132e87142e008504001e40e206e02780c35887142820e106f03401800a004001e40e203e01800bc05b97038a12e05702b00dc04101800bc043ac038a0f907082a4132091020808660082030010fc83c41c80e006a033c0c004101f80bc043c0cd621c40bc05c025c12c05b82000f207103080f806002f0168086e987102820b7056824410007903880c358974c3880f1070824008203e0180087819ac438814107c03c410006002080c005e02ded66b10e205041c20b704001e40e203e01800a75887102820b704001e40e203001780a7b585f81c20dc06c034014008003c813c06e02fe066890e205041f00f007083501400800388124082030017e5e2e887102580f106002dc15c0ac048821c06002100665f0e203e01e00e106a8320082030010e362e884b825812806802b81580a8050024407c03b01b80c005ba20ba21c407c03c41900b005602a010004101800b8042008d5e1c407c03c41600a9040013c09a04902080c005e02d010eb12e887101c20ae05602a010007902080c0058021d625d10e203e01e00e106802b015008002080c00437443880f0070835019c0c805702b012208002080c0043ac0bf21c407c03c01c20ce06402b810004101800b4043880a904e824410bac0cba5d20e283f01f00f107203841a80ae040010407c03801800bc05a029010eaf31b174815c08003901b80c804f02080f807003001780b40520220108048009ac4cba1c507883841a80ae048821410004101c00c005e02d014808758871028208003c81c008203e01800b4053ac4388141070834014008003c81c408203e01800b6d8082021ed60e106c833c13209104081073019008003881b80a004101f00e005a029010807be41c80d4067832018a0af05002741320910427e83901bc0d4068033c1980c905782b014009d04c8240109bb41e00e0064831414009904a0204083dac38a0ff07c03c41c80d4066827412808102080877683fc1e00ee07203801bc0d40668264102041,0x192a184f17eb17a2171516af1622156114e1146e143f13b512da125a11da114010a610260f8c0ecb0e170d970cc90c080b470aa009f909450891085507530651057604e90442042003ba0316027f01c10141009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1898 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11141 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000001000200000001000062014201000100000000000000020001000200000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11142 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11142 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11142 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11142 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11142 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11142 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11142 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11142 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11142 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11142 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11142 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11142 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11142 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11142 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11142 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11142 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11142 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11142 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11142 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11142 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11142 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11142 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11142 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11142 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11142 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11142 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11142 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11142 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11142 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 42, refAt (1856+i.val)<11142 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1898) : refAt i<11142 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11142, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1898) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11142, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1898
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175825e805d611e2017584b8805d6121a0175838e805d613e6017585ca805d6189a0175813e805d603ee01758149805d60912068080a5c0dec0297032700a5c3a3c02970ec100a5c0db40297036f00a5c30c40297055100a5c2c340297053100a5c14b402970e5900a5c3b4402970a2b00a5c2a5c02970c0b00a5c14ac0297052f00a5c14cc02970a2900a5c153c029704bd00a5c219c0297071d00a5c17ac0297080f00a5c1e6c0297023500a5c15ec0297042900a5c2cfc0297014b00bac154c02eb02b500bac1f1402eb0e7700bac1c3402eb01f900bac300c02eb054500bac2f0c02eb093b00bac151c02eb015b00bac287402eb085900bac15dc02eb004f00bac228402eb041700654052e064e014b86188052e1cb2014b87478052e1d82014b85148052e1da2014b85868052e0a62014b82968052e1456014b86058052e0a56014b82978052e0aa2014b82998052e06da014b81b78052e152e014b84338052e0e3a014b84078052e167e014b825e8052e06f6014b811a8052e0af6014b82148052e0fea014b83f98052e0416014b82498052e0a9e014b81b28052e084a014b85978052e0196014b80ba8052e0302014b819e8052e009e014b842c8052e1266014b858e8052e0a52014b84fa8052e08fe014b84f78052e062e014b82428052e029604d981388136609b2060b867382f12090b05170242c0af4090b0ce705e24052e06de014b825e8052e1b5a014b82678052e0f56014b82508052e09da014b83328052e062a014b84828052e072e014b80a5812161596048581a4812161326048580fc8182a08ff0493023fc183c08ff036f023fc0db408ff04bd023fc33f408ff0485023fc127c08ff047f0315c09cc0c570c2d0315c2e4c0c5706650315c26d40c57062b0397c36340e5f04ab039742cfe0aa20b3f829982cfe06da0b3f81b782cfe152e0b3f843382cfe0e3a0b3f82f582cfe0f360b3f858682cfe0a620b3f829682cfe0a9e0b3f825e82cfe02fe0b3f80dd82cfe165e0b3f82a982cfe056a0b3f83e282cfe1cee0b3f838682cfe03f20b3f860182cfe0a8a0b3f85e182cfe12760b3f82a382cfe143a0b3f842c82cfe0e3e05768597c1c74165f05eb0597c1fdc165f036d0597c2bac165f05b90597c0dbc165f0c7d0597c3b24165f02950597c09bc165f02bd0597c27bc165f0ba90597c18ec165f0a710597c0ab4172502358105808d6046a0b2f86da82cbe189e0b2f85e6827ba06f7032701bdc3a3c06f70ec101bdc0db406f7036f01bdc30c406f7055101bdc2c3406f7053101bdc14b406f70e5901bdc3b4406f70a2b01bdc2a5c06f70c0b01bdc14ac06f7052f01bdc14cc06f7053701bdc14ec06f7049301bdc28a406f7054f01bdc15f406f7037b0597c15e4165f04210597c2b5c165f04d70597c0ab4165f02b50597c2ea4165f0b930597c213c165f0b3b0597c15dc165f05c30597c0354165f0b2f059fc265c167f080f059fc1e7c167f079d059fc14f4167f0903059fc23e4167f0971059fc2434167f0ba1059fc155c167f0ad5059fc39c4167f055f059fc2dcc167f057b059fc16b41d2d0b2f80bf82cbe064e0b2f874782cbe1d820b2f81b682cbe06de0b2f861882cbe0aa20b2f854b82cbe0a560b2f829782cbe0a660b2f829b82cbe0a760b2f858682cbe0a620b2f82a782cbe02ce0b2f859782cfe19520b3f82ab82cfe0f9a0b3f83b682cfe0bd60b3f814a82cfe1ce20b3f83cd82cfe0af60b3f87638154a15af04bd056bc1c3419c90a9d82ff82a76165e0a9d83b68155a152f0493054bc12f4152f026d054bc2354152f0ba905dc42766092609d981b78276606da09d9825e8276611a209d9848682766175209d9846a82ee206f70e5901bdc3b4406f70c0b01bdc14ac06f7052f01bdc14cc06f70ec101bdc30c406f70b0d01bdc14c406f7052d01bdc28ac06f7049301bdc154406f70e8f01bdc0c9c06f7086701bdc39cc06f70ed301bdc15ec06f7071d01bdc17ac06f7079b01bdc242c06f7080f01bdc0c9c06f70ec101bdc30c406f7055101bdc2c3406f7053101bdc14b406f70e5901bdc28ac06f70c0b01bdc14ac06f7052f01bdc14cc06f70e8f01bdc219c06f7049301bdc39cc06f7071d01bdc17ac06f7079b01bdc10a406f7057d01bdc28a406f7054f01bdc0dbc06f704bd01bdc0dec13b300cb04ecc109413b3055304ecc0ad413b307c504ecc1c3413b30e7704ecc07e413b30c0304ecc151413b30bc304ecc151c13b30a1d04ecc2a740aed090b872c8242e1816090b82958242e1862090b85868242e0afa090b82988242e0a5a090b85158242e0926090b87478242e0c1e090b85148242e097a090b81938242e067a090b859d8242e016e090b80568242e0986090b82a38242e181a090b867e8242a0e3b036f038ec23c40e3b0971038ec23440e3b090d038ec27bc0e3b0c4d038ec2ea40e3b02bd038ec29c40e3b063b038ec0ab41725037b861880dee0a9e037b872c80dee1816037b829580dee161a037b82be80dee02ce037b819380dee1d82037b829880dee0a5a037b851580dee0926037b873980dee0a5e037b829980dee0aa2037b81b780dee06da037b874780dee097a037b80bf80dee15d6037b859f80dee0e3a037b82f580dee0fee037b83cd80dee0aa6037b815a80dee0f8a037b838680dee1cee037b80fc80dee1806037b82a280dee1786037b849d80dee0a8e037b84ec80dee143a037b854e80dea0e3b05c5038ec0dbc0e3b08f1038ec25c40e3b08d1038ec24040e3b090d038ec1f340e3b0c4d038ec2ea40e3b0699038ec1a6c0e3b02bd038ec2a5c0e3b071d056bc054c15ad0b3f81b682cfe18620b3f82a782cfe02fe0b3f857582cfe02ce0b3f819382cfe1d820b3f824982cfe1ce60b3f851482cfe161a0b3f82a882cfe06de0b3f874782cfe1cb20b3f873282cfe167e0ed5876483b56052a0ed5813783b56057a0ed585d483b56143a0ed5859d83b1a1da703270769c3b041da70c310769c2c341da705310769c14b41da70e590769c3b441da5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x181826b80606055a0181815a806061726018185e18060602ea01818407806060a5601818297806060a66018180ba806060bd6018183cd806060aa601818427806061752018181b68060606de0181854b8060609260181825e806060302020182bd80806182a020182a28080613ae020182658080609c60201810080a56102e029584dd80a561956029584f780a5613e60295828b80a56052a041780fb8105e172a041781498105e0912068080c0c17ac0303079b00c0c1fdc0303084f00c0c124c0303036f00c0c0db4030304c700c0c39c40303067900c0c26ec03030c8300c0c133c030304e500c0c16e4030304f100c0c13bc03030d7100c0c19540a89017585d4805d606da017581b7805d6152e) (ReplayFast.packedGroup 2 0x14b86188052e161a014b82988052e0a5a014b82a88052e0a9e014b81b78052e06da014b87608052e1d1e014b872c8052e064e014b87688052e1816014b85158052e0a56014b82498052e0a5e014b82998052e152e014b81bd8052e0296018182bc8060615ae01818210806060692))))
def a0 : List (Nat × Nat) := [(165,0x7141e00e10400104060021), (186,0x358197438a0e106d835019e0b7057828013a099), (282,0x6783141700b705782b4152086), (578,0xe2838419e0cd05f02bc14c0a004e8250116084), (910,0xd6065d0e2838419e0c80500274132086), (1157,0x76b0e282b8158099048010407e021), (1260,0xd6065d0e2838419e0cc05b828013a099), (1355,0xe1067832418a0b70500274132045), (1358,0xeac70332e85c01980c804001c40dc0640278104060029), (1387,0xd8064031416e0a80500264128090)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec10033c3a3c00cf0e590033c0c9c00cf0dd30033c02b400cf04930033c33c400cf0e030033c2b7c00cf0c2b0033c060400cf0067008bc265c022f080f008bc045c02f7065d00bdc079c02f7038900bdc14cc02f7052f00bdc14ac02f7076900bdc1d9c02f70ecb00bdc24fc02f7040100bdc035402f7005500bdc15d402f70d5d00bdc16c402f7064100bdc1a1c02f7053b00bdc23f402f7091100bdc0c5402f701d100bdc1d6c02f70e8900bdc208c0779011784078045e1862011782a88045e06de0117872c8045e064e0117850a8045e146a011786ae8045e0a660117802a8045e0a5e01178295824fa00cf01810033c374c00cf0a290033c3b0400cf0e8f0033c02b400cf0cf10033c2b7c00cf03270033c124c00cf0e030033c052c00cf0c310033c2c3400cf05310033c14b400cf05510033c153c00cf036d0033c396400cf02030033c079c00cf02950033c0e2400cf05eb0033c1fcc00cf07f50033c1fdc00cf07d90033c015400cf01170033c24fc00cf09330033c14ac00cf057b0033c15e400cf09c90033c14a400cf052f0033c108400cf09f50033c15dc00cf08b10033c16e400cf02730033c0ee400cf01790033c05ec00cf081f0033c268c00cf08050033c1adc00cf06bd0033c019c082703d5029340ee60d3203b9834d80ee602a609a28144c0354051300d70144c1adc0513081f04d1409ce08420273872c809ce127e02738295809ce0a5e02738618809ce161a02738298809ce1ba6027382bd809ce0aa2027380f3809ce1d1e02738678809ce092602738514809ce0a9e027381b7809ce06da0273825e809ce064e0273823e809ce0e820273830f809ce19fa027380e6809ce185e0273813980a26185a0289834380a261d160289863280a2609560289826580a26172a028985c980a26051203b9819e80ee6199603b9867f80ee605ee0da881c4c079c0713049301c4c0dbc071304bd01c4c23c40713097101c4c234407130c5701c4c2e540713020101c4c07440713090d01c4c2aa407130aa701c4c2e4c0713060d01c4c2894071304dd05d540a5606de0295819380a561d820295874780a5609260295870180a561856029586e980a5614520295867880a5615be0295861880a560aa2029582a780a5606da0295825e80a561cb20295829980a560ec20295829780a560a56029583b480a560ece0295876580a56127e0295821080a5608020295806a80a5601ae029580bf80a5600aa0295840f80a5615d60295814a80e26071203b980e880ee6053a0aaa81c4c0db40713037b01c4c1adc071306bd01c4c0c54071303df01c4c0f5407130a1901c4c149c07130db7068040dee0282037b80a780dee1386037b829d81d6a052b036f014ac187c052b0c2f014ac1a1c052b04cb06d34080e0302020381b78080e015a020381938080e1d82020387478080e0926020387018080e1856020386e98080e1452020386788080e15be020380a58080e1862020385868080e0a62020382a88080e0a9e0203872c8080e0cba0203859d8080e184a020383478080e142a020381a18080e05320203810180a56146a0295864180a560bd6029583fb80a560fb2029582dc80a5600aa0295849f80a560af6029582bc80a5608420e8a8101c30c40407054f0101c14cc0407052f0101c1d7404070ecb0101c059c040700d907624060606de0181805680606064e01818760806061d1e01818249806061c0601818615806061ba6018185148060619e20181856f8060602960181861880606161a01818298806060aa2018182a7806061cb2018180e7806061b6601818719806060a020181859d8060603f2018185c980606136a01818265806060302020381008080e0bd6020383ec8080e101e020383cd8080e00aa0203808b8080e0a8a0203849f8080e0a56020382bd8080e0a5e020382be8080e02b6020382bb8080e02ce020382868080e107e020380398080e02f60203820981aea0303032700c0c3b0403030c3100c0c154403030db300c0c0dbc030300ad00c0c3a3c0303049300c0c380c03030c2b00c0c374c0303014b00c0c39640303053300c0c14bc0303052b00c0c24fc0303005500c0c0604040709970101c3574040705750101c398c040705b10101c1dfc13ed020181b78080611e2020184b88080613ee0201862b82aaa0303005500c0c02b403030ec100c0c124c0303032700c0c0dbc03030e8f00c0c380c03030c2b00c0c38cc0303050100c0c07e403030b9300c0c26d4030304cb00c0c33c403030e5900c0c28a403030c3100c0c2c340303055100c0c36cc03030b3b00c0c374c03030adf00c0c052c0303054f00c0c14cc0303076100c0c237c0303052f00c0c1d740303076900c0c059c0303001300c0c3b140303084100c0c236c0303017d00c0c023c0303041300c0c1cd403030da700c0c1fb403030e6300c0c0ee40303074104fb402b61ba600ad80a5802b6186200ad8586802b60a6200ad8296802b61d1e00ad8307802b6145200ad82a8802b60a9e00ad81b7802b61d8200ad872c802b6064e00ad84db802b6146e00ad84af802b615d200ad872f802b60a5600ad82bd802b60fb200ad84fb802b60a5e00ad8299802b60a6e00ad851a802b6120600ad847c802b611a200ad829d802b618ae00ad82d8802b614a200ad82ba802b6174200ad8423802b6132e00ad82dc802b6126e00ad8562802b6183a00ad80bf802b602f200ad80be802b6015a0181832e806060af2018184e480606172a018182108060601960181819e80606009e018181c4806061ade018183e680606029e018183968060615860181819580606065e05d48056c14bc015b05330056c14dc015b053b0056c2944015b0ba10056c16c4015b05750056c27dc015b0e8f0056c3b04015b04bd0056c3964015b03270056c36cc015b0e350056c15f4015b0d5b0056c1e94015b033d0056c013c015b0b3b0056c02dc015b00ad00c0c0e6c030304a700c0c23d403030a9500c0c2e4c030309ef00c0c0bec0303020300c0c123411e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x52d008bc3964022f0bf7008bc1f64022f0c0b008bc14ac022f052f008bc14cc022f0903008bc153c022f0537008bc14ec022f0a51008bc2e84022f05b1008bc15d4022f05b9008bc3694022f0569008bc1864022f08f1008bc3b04022f0a2b008bc124c022f0e8f008bc183c022f0a29008bc1544022f0327008bc0cb4022f0867008bc27bc022f011700c0c0ccc03030b9500c0c27cc0303020b00c0c27ac0303042900c0c2b140303017f00c0c06d40303017b00c0c36640303042500c0c032c0303033d00c0c2f140303022900c0c12340303022b00c0c12440303057700c0c2e440303055d00c0c19b40303035500c0c054c030304cb0708405ee11e2017b8433805ee13de017b8468805ee0926017b8729805ee177a017b853882432022f0c31008bc2c34022f0531008bc14b4022f0e59008bc2fdc022f07d9008bc302c022f052b008bc14bc022f0533008bc240c022f054f008bc14dc022f053b008bc2944022f0ba1008bc16c4022f0575008bc16e4022f079b008bc2344022f08f9008bc39d4022f0a2b008bc28a4022f0ec1008bc3024022f0d5b008bc02b4022f057b008bc242c022f0ac5008bc05f40f4900ad8299802b60a6e00ad829d802b60b6200ad82ba802b60c3200ad8528802b6174200ad8760802b6092600ad8747802b6186200ad8193802b6098e00ad83d7802b603ba00ad866b802b60aee00ad86cc802b6084a0ac68033c052c00cf0a290033c30c400cf05510033c0dbc00cf) (ReplayFast.packedGroup 0 0x8bc30c4022f0b0d008bc14c4022f))))
def a1 : List (Nat × Nat) := [(51,0x7141e00910400104060021), (86,0xcbc6352aa03801a80ad04e822c10006e0320180082030017808401c004), (139,0x1c507002a41200800388104060021), (189,0x6b032e87141f20b7054828013a099), (256,0xd6065d0e2835019e0b704e8264122088), (324,0x1ac428207102280ec07003001680a4048008), (445,0x7003200e206a03481900c0029), (452,0xd6065d0e2833c16e0af0500274132091), (476,0xd6217004001c40dc05002280c005a029)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x153825e8054e1cb2015381938054e0a720153829a8054e0a62015383f08054e0afa015382bc8054e10160153853a8054e1bee015387018054e1bf6015384ff8054e0aae015386ec8054e1bd6015380a78054e0f4e0153818a8054e022e015381a4818ca0283006700a0c3b0402830b4700a0c204402830c3100a0c35d40283053700a0c14ec028305b100a0c1edc02830ad100a0c06ec0283019b00a0c0364028300d700a0c2db40283052b00a0c15240283041f00a0c3a3c02830e5900a0c0c9c028301cf00a0c2d4c02830c8d00a0c050402a7099700a9c203c02a7080700a9c2c0c02a70a5900a9c380402a7079d00a9c14f402a70ba100a9c14e402a7055f00a9c14d402a7057d00a9c058c02a7017d00a9c0c6402a701b500a9c15c402a7015300edc3a7403b704af00edc125c03b70b1300edc0acc03b702a700edc07e403b701f700edc092c03b70eb100edc398c03b70b9300edc27bc03b704df04b7406d6054201b584fb8398a02fb054b00bec01cc02fb0b5700bec152402fb06b900bec331c02fb041d00bec101c02fb017900bec1b1c02fb06af00bec0d2402fb0357044e405e60a92017980c2805e6168601798234817b202c701cf00b1c152402c704bd00b1c127c02c7049500b1c24bc02c7050100b1c0d2402c7024d00b1c199402c7035700b1c1ac402c7064d00b1c23b402c7036100b1c060c1a6d0141803380506191a014185a9805061d82014185a380506186201418568805060336014180bf8050601b20141806b805060bde01418747805061cb2014180a08058e1c02016386ff8058e02c60179829c805e60a7a017983ec805e612be0179802b805e600aa017983bb805e61d7a038680b1c396402c7006700b1c30c402c7014100b1c37fc02c70c8d00b1c2d4c02c70ec100b1c2d1c02c70d7500b1c14dc02c7053b00b1c2b4402c7017f00b1c036402c700d700b1c2db402c7052b00b1c17bc02c7054b00b1c0c9c02c7053500b1c383402c7053100b1c15f402c7052d00b1c16cc02c70a6100b1c257c02c709c300b1c38dc02c70e3900b1c058c02f3082d00bcc368c02f3031900bcc0c6c02f3034307314050600ce014186468050616a60141876080506039e014185a3805061862014185b6805060c0e014182a6805060a920141874780506097a014180a0805e602a601798257805e609660179825b805e6092e0179824a805e61d3e01798589805e603f2017980fb805e6049a01798125805e617e6017985c9805e613de017985ef805e6045a0179817e8098202a7006700a9c323402a70b5300a9c30c402a70b6d00a9c3a3c02a70ec100a9c12f402a7032700a9c37ec02a7092f00a9c0abc1d3d01418033805061022014180a08054e0bd6015383cd8054e0aa6015386468054e16a6015387608054e039e015386188054e15a2015385b68054e0bde015382a48054e1d1e0153825e8054e064e015383718054e0542015387488054e1c1a015382bd8054e0ee6015380a58054e1626015381598054e1bf6015381268054e092e0153824a8054e1b16015385d48054e1a76015385f38054e0f0e066a80a5c14e402970c3100a5c019c02970ad100a5c0c9c0297077100a5c3aac1d5d0141803380506191a014185a9805061022014186188050615a2014180cd8050602fe0141806c8050601ae014186ba805060a6e014185b6805060a56014182a480506083e014182f7805060a9601418747805061d820141825e80506064e0141829e805060a720141829a805061c1a014182be8050600e6014182d98050614c2014180a08052e02960153874e8054e0ae2015385898054e054e015380b38054e0e6a015380fb8054e0d2a015382b08054e13de0153818d8054e03b60e3480a5c152c029705b300a5c01cc0297081100a5c14ec02970b5700a5c181c0297054900a5c1b8c029702a100a5c27dc02970e3500a5c0c64029706b900a5c331c0297032900a5c10740297015d00a5c054c02970a6900a5c1584029707a700a5c326402970ecf00a5c1704029702bb00a5c35cc02970ba900a5c0d240c75014180e78050610220141829b805060a76014182d8805060a920141825e80506093e0141824a805061bf601418497805060a02014182ab80506069201418126805060cca014181ab80506022e0141856d805060f4e014183048050602a6069c808bc1524022f0553008bc1ac4022f087d008bc1934022f0361008bc060c1a6d006787478019e1cb2006786188019e0a9e006782a88019e161a006785148019e0c1e006782988019e0a5a006780a58019e00ce011786058045e17ee011786d28045e1cea011782958045e0fb2011782978045e0a660117829b8045e12060117847c8045e11e2011784688045e0a76011782d88045e14a2011782ba8045e1742011784cb8045e0b720117808b805060af20141821080506157e014180bf8050602fa014180c0805060282017982bd805e60cbe01798214805e615f60179819e8032a02830e5900a0c302c0283052b00a0c14bc0283053300a0c23c402830c3100a0c1544028309f300a0c2e540283054f00a0c2afc0283017900a0c05fc0283042100a0c1e6c028308f900a0c240c02830b0d00a0c14c40283052d00a0c28ac02830e8f00a0c06d40283033d00a0c013c02830afb00a0c21640283022f00a0c17540283021100a0c084c0283052700a0c22dc02830141039e406d60a5601b58297806d60a6601b58468806d611e201b58760806d6092601b58618806d6161a01b58298806d6145201b582a8806d61d1e01b58193806d6019601b582e1806d61cf601b582bb806d6121a01b58132839fa0303042100c0c14c40303052d00c0c396403030bf700c0c302c0303052b00c0c14bc0303053300c0c14dc0303053b00c0c16c40303057500c0c186403030a5100c0c2e8403030e7500c0c28ac03030e8f00c0c3b04030304bd00c0c30c40303032700c0c302403030d5b00c0c1eb403030ac700c0c0cf403030b3b00c0c02dc030304c300c0c3034191d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17d82a5805f60a92017d8193805f60a7a017d8711805f60a72017d8152805f60a6a017d87548383202a7014100a9c019c02a7081100a9c30c402a70ad100a9c2db402a705ef00a9c153402a70e8f00a9c3b0402a704bd00a9c396402a7032700a9c130402a7015300bec14f402fb05eb00bec1e6c02fb055300bec3ad402fb057900bec14c402fb077300bec14d402fb014b00bec0cfc02fb01d100bec37ec02fb0ded00bec37cc0a89015380338054e0a9a015382608054e0282015384088054e1862015386ba8054e0a6e0153829d8054e0b62015383db8054e15a2015380cd8054e01b20153806a8054e16da015382958054e0a920153820f8054e0bde015385ab8054e0a96015387478054e1d82) (ReplayFast.packedGroup 2 0x1db82958076e0fb201db829e8076e0a7201db829a8076e0a6201db83f08076e0afa01db82bc8076e101601db853a8076e148209c280a9c050402a7006700a9c204402a70c3100a9c2b4402a700d900a9c035c02a700d500a9c2db402a705ef00a9c054c03b7017d00edc3a8403b702a100edc0a9c03b702a500edc3a7c03b70e0f00edc3aac1c41))))
def a2 : List (Nat × Nat) := [(51,0x38a0f00400104060021), (139,0x1dac38817807c03841000710340160092038), (160,0x3c01520910400104060021), (165,0x381997c1f00f0070832010007102080c005e021), (169,0xf007082b81220800388104060021), (177,0x76b0e205e01c20b7054828013209104282000f2038), (188,0xe806ed0e204b80f2077036819006002f), (190,0x1ac0ba21c409704b02500e106002b81580a804880f8060021), (192,0x65e31b04b81c00d4057024010006e032013c08203601800a4042004), (218,0x1e00e1067830015c0ac0500244118084), (237,0x6af2e885e025c12807002b815008003c81c40c004101f00ec06e030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11982a6804661d1e0119876080466097a0119872c8046618620119819380466023e011984ba8046616aa011980a5804660232011b83ec8046e1b06011b802c8046e00ae011b802a8046e0eee011b81b88046e0926011b86bd8046e0986011b84338046e13de011b83d08046e0452011b84f28046e03be011b83828046e06ea011b81ae8046e023609ec808cc2d540233014b008cc3a3c0233020b008cc25d402330c31008cc2b440233017f008cc35d402330537008cc15240233041f008cc17bc0233054d008cc3b04023304bd008cc396402330327008cc14f402330539008cc14d402330b05008cc383402330531008cc124c02330d7b008cc130c02330867008cc14b4023309ef008cc2fdc023307a1008cc08a4023309e5008cc077c02330705008cc15840233035d008cc27b4023305c5008cc04740233011900a9c270402a70d9101be4052e1c96014b83cd8052e1862014b85688052e0376014b80cd8052e02fe014b82f78052e0a92014b87478052e1d82014b825e8052e1cb2014b81938052e06a2014b85e98052e1aa2014b85188052e160a014b83bb8052e0aa6014b829c8052e0a7a014b83fb8052e1256014b87488052e19aa014b81a18052e197e014b82a38052e0306014b861a8052e14ee0c94808fc019c023f0141008fc392c023f0e43008fc30c4023f0ad1008fc066c023f017f008fc0364023f00d7008fc17bc023f054b008fc3b04023f0e8f008fc3964023f014b008fc054c023f0157008fc14e4023f053d008fc1fdc023f07d9008fc360c023f0059008fc0154023f0777008fc0dcc023f0ebd008fc16cc023f0a61008fc310c023f0379008fc047c03ab0c4503b84055e02a6015786188055e1aea0157829b8055e0a76015785688055e01b20157806b8055e16da015782958055e0a9a015782a58055e1d1e015787608055e097a0157872c8055e064e0157829a8055e160a015787068055e0a62015782be8055e0926015786bd8055e10ce015782968055e0b66015785308055e00e6015784f78055e17ee0157871b8055e0f420157818c8191202a70e4b00a9c1e6c02a70c3100a9c2b4402a7017f00a9c036402a700d700a9c17bc02a7054b00a9c3a3c02a70ec100a9c12f402a70e5900a9c0c9c02a70bd300a9c354402a70a3100a9c2c1402a7052d00a9c1ddc02a7055300a9c14e402a7077300a9c14f402a705b300a9c298402a707f700a9c3a4402a7034306214052e0282014b80338052e1d82014b87478052e1cb2014b86188052e064e014b80a58054e02a6015785828055e0a720157829e8055e0fb20157802c8055e00ae0157802a80dc202a7054d00a9c12f402a7049300a9c35ec02a7086700a9c1ebc13dd014b80338052e0a9a014b82608052e093a014b80a08052e1c96014b87218052e0c0e014b82a48052e1d1e014b87608052e097a014b872c8052e1862014b81938052e17a6014b86a88052e1462014b85828052e0a5a014b829c8052e0ee6014b829e8052e0296015381598054e1ce6015380ea8054e0e160153843c8054e113a015384f38054e1bde0153824b8054e092a015381648054e03f2015385a48054e13de015385c88054e133a0b9280a0c30c40283006700a0c35d40283053700a0c14ec028305b100a0c1edc02830ad100a0c06bc0283019b00a0c0364028300d700a0c035402830b6d00a0c2d5c0283054b00a0c152402830ec100a0c3a3c02830e5900a0c0c9c0283081100a0c2d1c0283014100a9c054c02af099700abc203c02af0a5900abc380402af079d00abc14f402af0ba100abc14e402af055f00abc14d402af053100abc15e402af083900abc290402af05ed00abc055c03d30bc100f4c201c03d309c900f4c01e403d306b900f4c184403d3031900f4c158403d302a500f4c2e0c03d301e900f7c190403df031500f7c074403df099f02ab4055e1862015785b68055e0a7a0157829c8055e0a6a015782988055e0af2015782958055e0bde015782a58055e0a920157872c8055e02fa015782be8055e1be20157803e8055e1bc6015787098179202a7014100a9c019c02a70ec100a9c2d1c02a7081100a9c30c402a70ad100a9c066c02a700d700a9c035402a7054900a9c107c02a70b5700a9c152c02a70e5900a9c054c02af0bc100abc055c03df05eb00f7c1fdc03df079b00f7c154c03df01ef0116c1f64045b095f0116c015c045b00550116c1ddc045b07750116c251c045b04010116c2904045b081f0526407be00ce01ef8408807be028201ef80a9807be02ae01ef82f5807be0f3601ef82a9807be0fee01ef85e0807be066601ef8618807be15a201ef80bf807be16da01ef82f7807be1d1e01ef8750807be068601ef8150807be054e01ef8152807be1c5a01ef875a807be03de022d864d808b60a6a022d829c808b61c52076e80abc2f0402af081100abc30c402af0d7500abc14dc02af053b00abc2b4402af019b00abc05fc02af00d700abc035402af054900abc107c02af0b6d00abc17bc02af0b5700abc152c02af0ec100abc3a3c02af032700abc14f402af053900abc14d402af0e0d00abc14c402af057900abc272402af080100abc207c02af0c3900abc1adc02af08b500abc0c5402af009500abc080c02af055300abc1e9c02af01570116c230c045b05070116c1b54045b03190116c0d0c045b05710116c079c0c810203835b8080e062a020385a38080e1022020382a68080e0a920203825e8080e10720203864b8080e0c06020383578080e0692020386518080e06c2020383ee8080e0c66020384f38080e098a020382598080e092e0203824a8080e03f2020385f98080e13de020385c98080e05ea08d680a9c050402a7006700a9c3b0402a70b4700a9c30c402a70d7500a9c14dc02a7053b00a9c2b4402a7019b00a9c036402a700d500a9c2db402a705ef00a9c152c02a7054900a9c3a3c02a70e5900a9c054c04070dff0101c076c0407095f0101c015c040700550101c3aec040707770101c1dd4040703870101c053410e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe59008ec0c9c023b011d008fc14d4023f0539008fc14f4023f07d9008fc360c023f0059008fc015c023f0055008fc1dd4023f0373008fc0dc4023f005d008fc3acc023f0a63008fc29d4023f0379008fc2014023f0d77008fc36141131011d808d804761862011d86ba804760a6e011d829d8047615a2011d806c8047601aa011d85b6804760a56011d872c804760a62011d82be804760a5a011d82bc8047617ee011d86ce80476105e0376808dc392c0237079b008dc30c402370ad1008dc17bc02370e8f008dc3b04023704bd008dc396402370bd3008dc354402370a31008dc2c1402370775008dc154c02370539008dc3ad40a790119803380466028201198721804660a920119820f804660bde) (ReplayFast.packedGroup 2 0x11f82a68047e043e011f82608047e16ae011f83038047e1602011f85a88047e03ca011f82518047e1026011f82a28047e1912011f83128047e06c2011f81a68047e06b605bc808ec046c023b0c31008ec2b44023b017f008ec0364023b00d5008ec1524023b0ec1008ec3a3c023b))))
def a3 : List (Nat × Nat) := [(140,0x1e00a90400104060021), (141,0x1c407082a01200800388104060021), (142,0x1c405702a01200800388104060021), (143,0xed61c40be02e015e0ad0500274132080), (160,0x1e00910400104060021), (257,0x1abc38817809402dc15e0a004c824410007903b01c40d406801c00c0052024)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14982a8805260a9e014981b780526064e0149848e805260bd6014983cd805261256014983fb805260fea014983f9805260a560149861880526161a014982be805260a5e01498299805260a6e0149829d805260a6201498193805261d82014980338052606de014982a8805260232014982bc805260842014986e9805260af601498151805260a5a014982a78052617520149874a805261a7601498728805261906014986d680526099e014984ad805261d2e0149863980526016e0149816a8151a023b05eb008ec1e6c023b07f3008ec1084023b0351008ec153c023b036f008ec0db4023b0309008ec0c34023b0547008ec1514023b00b7008ec05b4023b0475008ec032c023b0e61008ec035c023b019b008ec06ec023b0ab1008ec0184023b091b008ec301c023b07bb008ec210c023b014904024046e1cb2011b851b8046e0a56011b86188046e161a011b82be8046e0a5e011b82998046e0a6e011b82988046e064e011b87608046e00ce011b81b78046e0aa2011b808c8046e0af2011b82108046e1ba6011b82bd8046e0546011b82968046e1d1e011b83078046e1452011b825e8046e11e2011b84b88046e11a2011b84fb8046e1746011b85d48046e143e011b872a8046e0612011b81868046e1d32011b819e8046e009e011b859d8046e016e011b84298046e073a011b81cf8046e094e011b87668046e0ac2011b85538046e0526011b83fe8046e15e6011b85b88046e0b420254808cc0a8c02330e6b008cc09140b91006787608019e1d1e006786188019e064e006780338046606d60119808c8046e0a92011b82a68046e1aea011b871f8046e0a6e011b84088046e168e011b829d8046e0236011d82d8804760f6e011d86c9804761c5e011d85948047612c2011d85c48047605e2011d81728047605ce011d8128804761722011d85cb804761bba011d8310804761766011d8279833d202330067008cc358c0233036b008cc3b0402330e59008cc30c402330327008cc0dbc0233054f008cc154402330b0d008cc14c40233052d008cc0464023b0c0b008ec28ac023b052b008ec14bc023b0533008ec054c023b091d008ec2ea4023b0e55008ec203c023b01c5008ec070c02390153872c8054e1816015382958054e0a5e015382998054e0a6e0153829d8054e0b62015386188054e161a015382988054e0a5a015385158054e0926015382a88054e06de0153802d8054e06d6015387478054e064e015386d28054e0fb2015386348054e165a015386b68054e1d0a015385cc8054e121a015384688054e09f6015383c68054e0996015385f283a02023b036f008ec2474023b0ba9008ec3954023b05eb008ec1e6c023b0547008ec154c023b0545008ec2cc41ac901198618804660aa2011982a78046606de011980338046600b6011986b18046606d601198760804661d1e01198193804661ba60119808e804660232015384cb8054e1aba0153808f8054e077e015382ba8054e0b620153847e8054e12220153860c8054e13f60153813581972023f036f008fc0dac023f091d008fc2ea4023f0d3b008fc18e4023f0e51008fc3a34023f0b030680404661d820119803380466023a011986e9804661862011982a88046606de0119805e8046600b6011980628046606d60119874780466097a0119872c80466064e011980e28046603860119808c8047e0fb2011f808d8047e0926011f87018047e1856011f808f8054e0712015380f38054e0a66015382978054e0a56015380a08054e0b620153847e8054e1222015383bf8054e172a0153862b8054e19c2015385558054e1696015380e8839ba0283036b00a0c12f402830c6900a0c2cb402830d6d00a0c09ac0283070700a0c333c17c1011f83ec8047e0aa2011f82a78047e06de011f832e8047e146a011f850a8047e184a011f82e38047e0a66011f814c8047e0c7e011f82978047e0eba011f86808047e1b6e011f86428047e062a011f86ca8047e0ed2011f83b38047e02ce011f802f8047e0802011f85678047e011a06b4808cc30c402330551008cc153c0233036f008cc0c9c0233091d008c404761ba6011d8618804760aa2011d81b78047600b6011d874780476064e011d86d980476023a011f84cb8047e1aba011f808f805060236014182ba8050610ce014182d8805061856014183bf8050613ee0e62808fc0474023f080f008fc0c9c023f036f008fc38cc023f0c31008fc1544023f036b008fc34ec023f0ba9008fc3b0c023f0e51008fc3974023f0b03068040476064e011d81b7804761c66011d80e7804761862011d82a88047600b6011d86b18047606d6011d874780476038a011d80e1804760232011d808d804760926011d8433804760cfe011d86158047603f2011d85c980476136a011d8265804761696011d86b6804760786011d8729804760b62011d8435804761732011d83bf8047618ae0e6e808dc396402370a37008dc38ac0237052b008dc16c40237052f008dc14ec023705370299404661862011982a880466064e0119869d804660542011985d4804661aae0119831c804661ca20119815a8178200cf0e8f0033c3b0400cf04bd0033c396400cf0c310033c0c9c00cf0067008cc15240233054b008cc2d5c02330ad1008cc107c023300d5008cc035c023301af008cc050402330e43008cc392c02330847008cc1e6c02330119008dc046c023b011d008fc0ccc023f014b008fc047c02a7065f00a9c054c02af053900abc14f402af07f300abc1fdc02af07d900abc360c02af005900abc015402af077700abc1dd402af093500abc225402af0ac900abc200402af081f05264054e1c96015386188054e1aea0153829b8054e0a76015382a48054e083e015385b68054e16ae015382a58054e1cb20153829a8054e1c1a015382988054e1936015382008054e0a5a015384008054e103e015385fb8054e1cea015385268054e14a20ba080a5c396402970c3100a5c2c140297053900a5c14f4029707d900a5c01640297005700a5c015406e1) (ReplayFast.packedGroup 3 0x421008ec1004023b00d5008ec035c023b00d9008ec004c023b09ad008ec3b14023b09cf008ec291c023b0461008ec05a4023b0add008ec297c023b085d008ec2dec1571011b80338046e1862011b82a88046e0546011b86e98046e06de011b87608046e1d1e011b81938046e0236011d811f8047605b2011d80f3804761706011d850a804761a1e011d8609804761446011d82468047604320648808dc396402370a37008dc14ac0237052f008dc30c402370b0d008dc14c402370327008dc3b0402370067008dc0dbc02370551008dc046402370579008dc374c023709c9008dc15ec02370cc3008dc0c8c0237057d008dc046c023b05eb008ec1e6c023b0149008ec0c3c023b011d02a9405261862))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa29008ec30c4023b0b0d008ec019c023b0551008ec0a8c023b0327008ec0dbc023b0493008ec380c023b0c2b008ec2854023b023f008ec2cec023b054f008ec39a4023b030f008ec0c34023b0309008ec374c023b0adf008ec0464023b036d008ec14cc023b08df008ec14bc023b075d008ec14ac023b0769008ec1d9c023b0ecb008ec24fc023b) (ReplayFast.packedGroup 0 0x8ec3b04023b0e8f008ec046c023b0cf1008ec3964023b))))
def a4 : List (Nat × Nat) := [(51,0x780104060021), (140,0x3c419e0c50548280132091), (141,0xe283841380910400104060021), (142,0x32e07141c20910400104060021), (143,0xe283c01c20d0067828013209104081c009e041), (160,0xdda0f0070033c18a0b70578264102041), (165,0x3880e004e0240082021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad874b802b61cf600ad82bd802b6121a00ad8056805b613de016d80fb805b60396067c808dc396402370061008dc302c0237052b008dc14bc02370533008dc30c402370b0d008dc14c40237052d008dc2fdc023700b1008dc1f6402370903008dc14dc0237053b008dc294402370ba1008dc16c402370575008dc153c02370c09008dc256c023708f9008dc39d402370d5b008dc1e6c02370619008dc2344023708f1008dc28ac02370a29008dc3b0402370e8f008dc0c9c02370867008dc05ec023709ef008dc3664023700ad008dc10940237057b008dc242c02370429008dc032c023700d903d2402c61cb200b18030802c6181600b18295802c60a5e00b18299802c61d8200b18618802c6161a00b18298802c60a5a00b18515802c6092600b18514802c60aa200b182a7802c606de00b181b6802c600ce00b18747802c6064e00b1814f802c61c9e00b18734802c6152e00b18184802c6061e00b1808d802c6029200b182f5802c60f3600b182a2802c60a8e00b182a9802c602a600b1856b802c6069200b18157802c6055a00b185c9802c6109e00b180ab802c60162057680abc109402af042d00abc153c02af036d00abc032c02af019b00abc06ec02af09d500abc2a8c02af0cef00abc10f413c50153816c8054e097a0153811e8054e10ce015383098054e0416015386278054e0bb6015384f78054e13e6015382d38054e0c920153811582e420293036d00a4c0dbc02930a9700a4c124c029308d100a4c1c740293017500a4c07dc1bd1011b80338046e064e011b81b78046e1862011b85868046e0a62011b82968046e1cb2011b80308046e1456011b82a88046e053e011b87608046e0a9e011b87348046e061e011b81848046e1d1e011b81b68046e152e011b87278046e1816011b82958046e0a5e011b82998046e0afa011b808d805260bd6014983cd805260a8a014982a3805260aa60149821680526016e014980b680526084a01498065805260336014980dd80526023a0149828b80526057a01498137805261762014981a48052613aa0149855180526087a09dc808ec0dbc023b036d008ec33ec023b0c83008ec320413bd011b872c8046e00c2011b86058046e0a56011b86188046e161a011b82be8046e00ce011b81938046e06de011b82988046e0a5a011b85158046e0aa2011b814f8046e1d82011b82a78046e1cd2011b81878046e1d1e011b81b68046e152e011b87278046e0a5e011b82998046e0926011b85148046e12e2011b84688046e0e3a011b84ec8046e10ce011b80fb8046e1ce2011b82bc8046e1bd2011b82bd8046e0842011b874c8046e109e0b3a8030c30c400c30b0d0030c14c400c3052d0030c28a400c305510030c153c00c3036f0030c0db400c300670030c3b0400c30e8f0030c396400c303270030c374c00c302a30030c046400c3011b0030c047400c304930030c33c400c30e030030c2b7c00c30c2b0030c285400c3023f0030c2cec00c3006100a4c050c029305eb00a4c1fcc029307f500a4c1fdc029307d900a4c01540293093f00a4c24cc0293052b00a4c15ec029309c900a4c15e40293052900a4c14bc0293057d00a4c1084029309f500a4c15dc029300cb00a4c01cc029300d700a4c0364029306ed00a4c1aec029303d700a4c118412d100618760801861d1e0061808e8018619e20061872c8018614520061861880186161a00618033801860aa20061815180186064e006181b7801860926006187018018618560061850a80186047e0061859d801861ba60061856f8018602360061808c801860a9e006181b6801860a66006183b08018611be00618297801860eba00618295801860ed2006183b3801861d960061849f8018608020061806b8018601b20061806e8018600c20149802a80526002601498544805260c220149870e805260e6e014984c28052612520149843b805261362014984e78052607ae0149802f805260b7e014982cf80526062e0dca80a1c124c028702a300a1c0dbc028704bd00a1c23c40287097100a1c23440287020100a1c27dc02870ba300a1c07440287090d00a1c2a9c02870aa900a1c2e4c0287060d00a1c2894028704dd01494018601ba0061806c8018601ae0061872c8018614520061861880186161a0061859d8018615be006182a78018606da006180338018606be006182998018611be00618297801860eba0061839b80186130a006183b4801860ece006187628018607f6006180308050e0e7e014382008050e02d2014384d68050e08c2014382ce81b0a023b011b008ec0c9c023b0ec1008ec019c023b036f008ec30c4023b0551008ec0464023b02a3008ec374c023b0b0d008ec14c4023b052d008ec3a3c023b060f008ec28a4023b054f008ec12f4023b0e59008ec28dc023b095f008ec26dc023b052b008ec15ec023b09c9008ec15e4023b07d9008ec1d94023b052f008ec1084023b0533008ec14dc023b0903008ec23a4023b08f9008ec2344023b053b008ec38c4023b05b1008ec2944023b057d008ec15d4023b0ba1008ec306c023b0619008ec211c023b095b008ec24dc023b0c1d008ec1f24023b0ac7008ec3a5c023b0577008ec0cf4023b004f008ec02dc023b0ebf008ec129c023b039b008ec295c023b08f5008ec27ec023b0b93008ec15cc023b0301008ec321c023b0399008ec22dc023b0143008ec2a1c023b019504894046e00ce011b86188046e0aa2011b81518046e1ba6011b85148046e161a011b82a78046e06de011b81b68046e1d82011b87478046e1cb2011b81938046e0236011d82498047619e2011d873480476152e011d87018047615be011d818480476061a011d8187804761856011d850a80476047e011d816f804761676011d808e805260e3a014982f5805260f36014982a3805260a8a014982a980526084a01498065805260292015386408054e08760153821e82a8a029301bb00a4c066c0293047500a4c0dbc029308eb00a4c33740293080500a4c35ac02930c1100a4c2a9c0f7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa290056c153c015b0ec10056c12f4015b03270056c3024015b0d5b0056c256c015b011b0056c15e4015b04210056c2b1c015b05770056c130c015b00ad005bc0cf4016f004f005bc02dc02db0c0d01cd402b6186200ad82a7802b6161a00ad8514802b61d1e00ad8307802b6016200ad8030802b61cb200ad8605802b60a5600ad8297802b60a6600ad8298802b60a5a00ad85fb802b60fb200ad8481802b611a200ad829b802b60a7600ad8528802b6174200ad82d8802b60aea00ad8604802b612b600ad847c802b6023600ad82bc802b6030200ad806c802b6084200ad873a802b61ab600ad83cd802b611e200ad8649802b60f9200ad8760802b6145600ad8249802b6097a00ad8193802b60196) (ReplayFast.packedGroup 2 0x15b0e590056c0184015b0c0b0056c14ac015b052f0056c14cc015b05370056c14ec015b0c310056c2c34015b05310056c14b4015b0bf70056c02c4015b0a510056c2e84015b07d90056c2344015b08f90056c240c015b05b10056c15d4015b0e750056c28ac015b0e8f0056c183c015b))))
def a5 : List (Nat × Nat) := [(48,0x38a0910400104060021), (86,0x38a0ae0400104060021), (88,0x38a0e10400104060021), (142,0x358997438a17e066032010007f03e81b809e03e), (161,0xd6065d0e283c419e0b70500274132091), (164,0xd6065d0e2838419e0b7057828013a099), (169,0x1e20d0067831416e0af054828013a099), (171,0x35887141a80c004001fc0fa07902c010407c030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x646802dc019c00b702ab002dc000400b70549002dc3a3c00b70ec1002dc12f400b70327002dc016c00bf01cf002fc091400bf0643002fc18f400bf09f7002fc120c00bf0481002fc28f400bf024d02804016e1d82005b80338016e009e005b81938016e0002005b85038016e1022005b81a88016e1862005b85688016e01b2005b806b8016e01aa005b85b68016e0bde005b81af8016e02fa005b82f58016e0f36005b82a98016e1d46005b87498016e1d6e005b83b9815e2009f024305c04000600ce00018760800061d1e0001872c800061862000181938000606de000182a7800060aa200018586800060a6200018296800060002004f81b58013e1ac6004f802d8013e009e005f82498017e00c2005f83ec8017e00be006d8605801b61b4a006d8295801b61746006d8297801b60a66006d829b801b611e2006d8468801b60a76006d82f3801b60b62006d82ba801b60c32006d8647801b61736006d84be801b61ad2006d80368023602f6008d85de802360dbe008d817b82ed200db00010036c016c00db03270036c3b0400db00670036c0dbc00db0c310036c153c00db05510036c0dac00db004f0036c018400db07d90036c396400db005f0036c302c00db052b0036c14bc00db05330036c234400db0d630036c14dc00db053b0036c16c400db05750036c186400db0c8f0036c2e6c00db0b0d0036c14c400db052d0036c369400db0ba30036c3a3c00db097d0036c1e6c00db04930036c12f400db0c6d0036c3a0c00db02ef0036c243400db08d505c94017e064e005f87608017e00ce005f81b78017e1862005f82a78017e0aa2005f80008017e06d6005f80278017e00c2005f802d8017e1ac6005f81b68017e1d1e005f825e8017e00be006d8488801b604da006d8137801b609ae006d8614801b609b6006d82d8801b6199a006d8265801b612a20c6a802fc0c9c00bf0ec1002fc019c00bf036f002fc30c400bf0551002fc046400bf0e8f002fc000400bf005b002fc153c00bf036b002fc013c00bf0061002fc1f6400bf0143002fc14cc00bf052f002fc1d9c00bf0dd3002fc1da400bf0401002fc0a8c00bf0493002fc380c00bf0c2b002fc285400bf023f002fc1d7400bf052b002fc358c00bf0e6d002fc2e8c00bf00bd002fc031400bf04bd002fc01b400bf008f002fc017c011b0bbd0046c28bc011b0cd70046c39bc011b04b10046c1d04011b0e5b0046c3334011b02910046c25f4011b02e10046c0bdc011b0bb5032d4017e1a42005f82a98017e1b32005f83cd8017e0aea005f82d88017e0efa005f84698017e0efe005f83aa8017e0a4e005f84fb8017e1556005f82d68017e00be008d856780236062a008d804681ad2011f03650047c0704011f0c6d0047c0f04011f0a0f0047c1e6c011f0b9f0047c15d4011f05b10047c1df4011f08d30047c1dfc011f07550047c149c011f09f70047c2aac011f05ad0047c017c011f0acf0047c0c54011f008d035a401b606de006d8747801b6097a006d872c801b6064e006d8265801b6184e0ce08030c0a7c1cd1004f80008013e017a004f802d8013e1ac6004f80628013e0182004f81b58013e1862004f85868013e0a62004f82968013e0aa2004f82a78013e06de004f80338013e1d82004f87478013e1cb2004f81938013e1456004f851b8013e1ba6004f81518013e0232004f82958013e0af6004f84e48013e0af2004f82978013e0a66004f829b8013e0a76004f82d88013e0012004f83ec8013e14a2004f82ba8013e1cda004f84018013e1206004f847c8013e11a2004f85d08013e108e004f85d18013e1736004f84fd8013e12fa004f87188013e126e004f81338013e06ce004f82be8013e183a004f85198013e12d2004f80398013e011a004f80478013e0156004f839f8013e1076004f83e68013e0ba2004f802f81cb2001302a30004c0dac0013036f0004c247400130ba90004c287c00130e550004c39740013079b02f540006186200018586800060a6200018296800060aa2000182a78000606de00018033800061d8200018747800061cb2000181938000600c200018605800061456000185fb800060a5600018249800060a5e00018299800060a6e0001829d800060b6200018058800061b4a0001873a800060fb200018528800060aea0001847c8000611e2000184688000617420001830c800060bce000180568000602a6000182bc8000608420001805b800060af6000184e48000608520001806580006067a000180278000610b20001847f800060f5600018000800261b32000980b680026149e000986ac824ea000308f10000c27cc000308f90000c0d940003011b0000c0cfc00030d8f0000c1f34000305270000c0024000300010036c1aac00db07b10036c01b402eb015500bac17dc0d6d011b84688046e11e2011b83078046e06de011b825e8046e18ca011b84868046e15ae011b83188046e0912011b86768046e0ca2011b826e82eaa01970c310065c2c34019705310065c3964019700610065c302c019703270065c3a3c01970ec10065c019c019705510065c14b401970a2b0065c14ac0197052f0065c14cc019700b10065c369401970bf70065c1f64019700ad0065c02dc0197057b0065c10a40197036f0065c23c4019708d10065c179c019701530065c2724019705790065c1084019705370065c14ec019705b10065c15d40197079b0065c186401970a510065c2e84019708e90065c240c019704930065c153c019700cb008dc035c023701bb008dc046c02eb0d9900bac2ef402eb034b00bac1e8c02eb016d00bac323c02eb05af00bac276c02eb07d700bac386415b1016d8135805b6060a09fa808dc0354023708d1008dc23c40237053d008dc124c023704bd008dc0d9402370e67008dc132c0237011b00b6c142c02db08d500b6c3a1c02db0c2305c94046e06ca011b86328046e0aae011b818a8208a016f08f1005bc27cc016f0493005bc08e4016f0e7d005bc2bec016f090d005bc0864016f0d8f005bc2f3413dd) (ReplayFast.packedGroup 3 0x8f81258193a011b08110046c17ac011b079b0046c154c011b02ab0046c1524011b035f0046c073c011b02450046c058c011b08290046c18f4011b06430046c0d5c011b048b0046c34b4011b09ef0046c0d240fb9006d8155801b61022006d806c801b601ae006d806a801b60a56006d86ba801b60a9a006d82a4801b6064e006d829e801b60a72006d829a801b60a62006d82be801b600da008d80be802360af2008d8121802361be2008d86fb802361bc2008d86bc802361c06008d82ab8023613de008d844680236065207168036c0c9c00db01cf0036c2d4c00db02450036c190c00db063d0036c2dfc00db03190036c122c00db0ead04f74017e09a2005f82698017e055e005f87268017e1976))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad1001ec06bc007b019b001ec1524007b041f001ec2e34007b0b57001ec181c007b054b001ec3a3c007b0ec1001ec12f4007b0327001ec380c007b04b9001ec3814007b0329001ec0d6c007b0d3f001ec1604007b0a6d001ec29ac007b0569001ec00f4015b0b610056c2a14015b014701c74023e0a92008f825e8023e039a008f824a8023e1a62) (ReplayFast.packedGroup 1 0x7b0001001ec2044007b05eb001ec1e6c007b0553001ec11d4007b054d001ec1304007b0067001ec090c007b07f7001ec30c4007b))))
def a6 : List (Nat × Nat) := [(0,0xe28104060021), (4,0x197438a0f1070833c140099048820409e041), (30,0xd620f4072032015a0a804e025012208003e8104060021), (39,0x1e20e106782b4132091), (45,0x38419e0910400104060021), (47,0xf107083541a00ce062828013c099), (48,0x100078838419e0c5050027413204f), (54,0x3581744388141078838419c0c005b82b813c09904880f8060021), (70,0x35887102f00f107082dc1520a004c8244100038), (71,0x1dac388178078838416e0a004c824410a080), (91,0x6b032e87141e20e406782dc15e0ad050027813a099), (182,0x7f83e41e20e406a033c16e0af)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7770056c1bb4015b0a6f0056c21bc015b08d90056c2034015b03dd0056c0f941b0d008d8000802361d82008d801e80236168e008d872c80236179e008d802b802360fb2008d802c8023600aa008d81b9802360a92008d86c18023600da008d83ba8023600ba008d8296802360a62008d829a802360fe6008d872580236108e008d849a802361592008d8249802361862008d856880236035e008d806c8023601aa008d820f802360bde008d85ab802360a9a008d82a58023600ce008d81af802361d1e008d825e80236064e008d83d780236011a00ad84f7802b603ee00ad833e802b6062a00ad80e5802b6156600ad835a802b61b1200ad83b8802b6083a00ad8201802b6133e00ad80a2802b60ab600ad850b802b6100a00ad85ae802b60da600ad823481faa011b04c30046c124c011b0b790046c0794011b066d0046c0964011b06250046c08cc1199006d8000801b61d82006d801e801b6168e006d872c801b6179e006d802b801b60fb2006d802c801b600aa006d81b9801b61b06006d8249801b61862006d8568801b601ae006d82a6801b60a96006d8033801b606be006d8747801b6097a006d8193801b6147e006d8433801b61af6006d83bb801b613de006d83d0801b60632006d80ef801b6198e006d86c0801b602be006d8418801b6188e0af6802bc000400af0ec1002bc00f400af0b47002bc392c00af079b002bc186400af0bcf002bc30c400af0ad1002bc06bc00af019b002bc036c00af00d9002bc035c00af00d5002bc35d400af0537002bc14ec00af0b6d002bc14ac00af0549002bc107c00af05ef002bc152c00af0067002bc3a3c00af0e59002bc0c9c00af053d002bc14e400af0535002bc14c400af057d002bc14b400af0bf7002bc39d400af0a51002bc2e8400af00570036c01f400db0af50036c366400db0bbb0036c2f5c00db0d770036c323c00db037f0036c209400db047b07244015e0a7a0057829c8015e0a6a005782988015e0926005785e78015e16ae005782a68015e0a96005782a48015e097a005781968015e10ce005786bd8015e187e005784f78015e00e6005783d08015e0632005780ef8015e198e0057835c8015e0ac2005780af8015e02aa005782028015e1316005782938015e0fe2005781f08174a007b0001001ec30c4007b0ad1001ec06ec007b01af001ec066c007b0549001ec107c007b05ef001ec152c007b0067001ec0d7c007b0e59001ec00f400af014b002bc204400af0e01002bc37fc00af079b002bc01b400af07d9002bc296c00af00570046c0154011b0c330046c0e2c011b0af70046c2fa4011b0e3d0046c060c011b061d0046c258c011b0d2d0046c35cc011b04770704401b61cb2006d8000801b61862006d801e801b60296006d86ff801b6063a006d8568801b60336006d806b801b601aa006d86ba801b60a6e006d829d801b616da006d85ab801b60a96006d82a4801b600ce006d8760801b61d1e006d8193801b60a7a006d829c801b60a6a006d8298801b60a5a006d84af801b600da008d81998023617b2008d85ac80236047e008d86fa802361936008d85fa802361482008d841c802360ac2008d84e18023600f20b5a8036c396400db053d0036c14e400db05350036c14c400db052d0036c257c00db0c310036c000400db003d0036c052c00db0e010036c1e6c00db06190036c37fc00db08110036c2b4400db01af0036c066c00db00d90036c035400db0d750036c14dc00db053b0036c2db400db052b0036c019c00db0e8f0036c3b0400db04bd0036c0c9c00db057d0036c01f400db032d0036c091400db006d0046c30fc011b0d7d0046c0a8c011b02a90046c1584011b09b30046c3a940aad007d8295801f60afa007d8298801f60bde007d82a5801f60a92007d82bc801f60fc2007d8520801f61072007d84e1801f6125a007d803e80236191e008d82848023617d2008d87098151200db00010036c019c00db0ec10036c0c9c00db01cf0036c2d4c00db02450036c18f400db0319071c400f60002003d82f7800f600ce003d872c800f61862003d801e801b6160a006d86a8801b60a72006d875c814f2007b0001001ec30c4007b0ad1001ec35d4007b0537001ec14ec007b0b6d001ec17bc007b0067001ec3a3c007b0ec1001ec12f4007b0327001ec0c74007b0811001ec0aac007b003d0036c0ccc00db0bd90036c2d6400db023f0036c34cc00db0b830036c1e6c00db05eb0036c14f400db05610036c14e400db05350036c37d400db0c9b0036c016c00db09f10036c352400db06430036c0c541d4d005b82a58016e01ae005b85ab8016e0f36005b82f58016e0a7a005b829c8016e0a6a005b82988016e16b6005b803c8016e1392005b81e48016e19b2005b806a8016e039a005b824a8016e0c7a005b861b8016e0632005b86698016e1186005b80af81e5a007b005b001ec0004007b0811001ec0d44007b0c31001ec2b44007b019b001ec1524007b041f001ec2db4007b05ef001ec019c007b035f001ec3b04007b0e8f001ec3964007b0327001ec01b4007b05eb001ec1e6c007b0553001ec0234007b003d0056c3a8c015b0e930056c3adc015b077302bc400f6064e003d8747800f61d82003d8033800f60002003d8618800f615a2003d80cd800f60bd6003d83cd800f6011e003d82a4800f6083e003d8046800f61022003d82a6800f60a96003d8121800f61bca003d86f0800f60a8a003d8056800f61c06003d84f7800f61c0a003d838b800f605a2003d825a800f2015b00010056c2044015b05eb0056c1e6c015b05530056c152c015b03270056c3a3c015b0ec10056c019c015b05490056c107c015b0c310056c2b44015b019b0056c0234015b054d0056c3794015b05450056c11d4015b02430056c023c015b07f70056c06bc015b00dd0056c2db4015b035f0056c3964015b04b30056c37dc015b07170056c21ec015b05790056c27bc015b05310056c1f74015b05350056c0d24015b05390056c2d9c015b0aa30056c04c40ed9) (ReplayFast.packedGroup 3 0x57806b8015e01aa005786ba8015e0a6e0057829d8015e16da005782f78015e16ae005782a58015e0a92005787478015e097a0057872c8015e064e0057829a8015e1c1a005782988015e0a5a005784e48015e186e005782bc8015e17ee005786698015e14a2005785d08015e115e0057857a8015e0a8a0057841c8015e17d2005784c58015e191e0057862d8015e03060836802ac000400ab0ec1002ac00f400ab0b47002ac392c00ab0847002ac2f3c00ab0c31002ac2b4400ab00d9002ac035c00ab00d5002ac152400ab041f002ac17bc00ab054b002ac0c8c00ab0e59002ac015c00ab07f3002ac1f6400ab0d83002ac016400ab0055002ec0dcc00bb006d002ec1dd400bb005d0046c0234015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55002bc2f6400af0b59002bc015c00b30539002cc14f400b307d9002cc360c00b30777002cc1dd400b30e93002cc285c00b30553002cc2a6400b30bbb02a34015e00ce005780008015e00aa005785ac8015e17b2005787608015e007a005785a38015e1c96005783cd8015e0c32005782498015e179e005786188015e15a2005780dd8015e0336) (ReplayFast.packedGroup 1 0x7b0001001ec17bc007b0067001ec0d7c007b0ec1001ec30c4007b0ad1001ec00f400ab0b47002ac2f3c00ab0e4b002ac1e6c00ab))))
def a7 : List (Nat × Nat) := [(30,0x400104060021), (45,0x1da8d5e5d10e205041a00b805802b01500a004c824410a04d01f00c005a029), (62,0x3b59d04d5e6362e887102f817809704a01e20e005b82b815008003c8180082030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d002ac396400ab003d002ac26e400ab0327002ac28ac00ab0867002ac005400ab0493002ac12f400ab0c0b002ac0dbc00ab0001002ac0cd400ab0ae3002ac131c00ab049d002ac1bac00ab0b23002ac2e4400ab0d7f002ac26f400ab09bb002ac077413dd0015872c80056007a00158605800560a5600158297800560a660015861880056161a00158298800560a5a001585fb800561456001584dc800560aa20015800080056002a0055874780156064e0055802a8015e1896005786248015e101e005781c08015e1ce209d8802ac396400ab003d002ac302c00ab052b002ac14bc00ab0533002ac30c400ab0b0d002ac14c400ab052d002ac2fdc00ab0a2b002ac26e400ab0551002ac0dbc00ab036d002ac000400ab0015002ac3a3c00ab0327002ac219c00ab0055002bc203c00af0381002bc2a5c0e390055874780156186200558586801560a6200558296801561cb20055801e801561372005581938015614560055843380156097a005582a88015606de0055800080156162e0055811a82c52007b0c31001ec2c34007b0531001ec1544007b036f001ec0004007b0335001ec3964007b0327001ec374c007b0d0f001ec3094007b0057001ec0a8c007b0643001ec0154007b003d002ec073c00bb0e79002ec3124146d005786e98015e1862005785868015e0a62005782968015e1452005782a88015e00020057872c8015e064e0057802b801760542005d814e801760532005d86e7801761672005d86d9836aa00af0001002bc0cd400af0327002bc30c400af0551002bc0dbc00af0c25002bc374c00af0b0d002bc14c400af0643002bc015400af068f002bc27e400af01cf06d54015600020055819a80156064e00558618801560aa2005581b780156184a00558687801561ba600558586801560a6200558296801561cb20055851c8015615a6005586d883122007b0001001ec3964007b0ae3001ec3144007b01cf051c4000600ce00018000800f6007a0055802a8015e1c960057872381e6a00ab0001002ac3b0400ab0e8f002ac12f400ab0c31002ac35d400ab0537002ac14ec00ab05b1002ac019c00ab003d002ac324400ab0bd3002ac358c00ab036b002ac1edc00ab0541002ac152400ab041f002ac2db400ab0b57002ac153400ab054b002ac0c9c00ab031d002ac204400ab02ab002ac38ec00ab079b002ac2b6c00ab05eb002ac14f400ab0539002ac14d400ab0531002ac017400ab0561002ac015400af0579002bc015c00db03330036c25d400db0bd90036c281c00db023f0036c37d400db09c90036c15c400db005b0036c31bc00db0a5f0036c023400db05570036c054400db006d003cc021c00f30611003cc0cbc00f300790056c3514015b04e70056c13a4015b02cf0056c15ac015b06370056c0194015b01850056c03bc015b035d0394402361bf6008d824a8352200db054d0036c131400db023f0036c2f6400db09750036c181c00db05490036c12f400db072d0036c208c00db01510036c0cac00db00950036c0c5400db063d0036c190c00db05cb0036c120c00db04950036c12e400db06330036c0d8400db04fd0036c0d2400db06b30036c2ebc00db019706cf4016e047e005b85ec8016e0556005b84088016e17d2005b85248016e05ae005b824a8016e0bea005b831b8016e1bf6005b828d8016e09d60628802cc1e6c00b305eb002cc14f400b30539002cc14d400b30531002cc2f6400b309c9002cc08fc00b30579002cc14dc00b30561002cc0aac00b30811002cc2f4c00b3053b002cc16c400b307b7002cc035400b3005b002cc27c400b30a49002cc352400b30643002cc297c00b30557002cc0c5410450057802a8015e064e005787608015e00ce005780008015e0a9a005786188015e1aea0057829b8015e0a76005782d88015e0f6e0057801e8015e1922005784088015e00ba0057871d8015e0f36005782f58015e16da005782f78015e00ae0059802c801b61c4a0570802ac000400ab0c8d002a401760556005d81b5801761aaa005d86e88017618de005d85d980176055e0bea802cc30c400b30001002cc2db400b30055002cc00f400b30067002cc204400b30e3b002cc1e6c00b305eb002cc14f400b30539002cc14d400b30531002cc015c00b309c9002cc15e400b3052b002cc15f400b30d75002cc14dc00b3053b002cc16c400b30c91002cc0dac00b307b7002cc153400b30549002cc3a3c00b30ec1002cc12f400b30327002cc016400bb0e23002ec021c00bb088d002ec155c00bb0dfb002ec125c1a75005981558016606d6005986aa801661ba200598160831ba00af0001002bc152400af0c31002bc2db400af003d002bc019c00af0811002bc38ec00af079b002bc17ac00af053d002bc14e400af0535002bc015400af07e1002bc14c400af0579002bc14ac00af057d002bc35d400af0537002bc14ec00af05b1002bc324400af02ab002bc0dac00af07b7002bc17bc00af0b57002bc153400af054b002bc3a3c00af0ec1002bc12f400af0e59002bc0c9c00af0243002bc130400af0de5002bc013c00af0df7002bc378c00af0de1002bc377c00af0c6f002bc35e400af0571002bc380c00af031b002bc258400af0dd5002bc376c00af09ef002bc27fc00af0a67002bc0d5c00af0717002bc25bc00af063d002bc158400af04b5002bc0ca400af0367002bc0bec00af0315002bc229c00af088f002bc37a400af0b93002bc379c00af01ab002bc07f400af067b002bc259c00af034d040440156186200558000801561aea0055829b801560a76005582d88015600ce0055801e80156192200558155801560f6e005582a4801561d1e0055876080156097a0055872c80156064e005580e780156048a005584c68015610520055831e801560c860055872b8015609160055802a8015e0cce005787018015e09660708802ac0b0c00ab0b91002ac091400ab02ab002ac204400ab036b002ac1b8c00ab0b35002ac2e8c00ab05f3002ac0b2c00ab0d23002ac0b0418dd) (ReplayFast.packedGroup 3 0x158747800561cb20015861880056064e001581b68005606de001582a880056161a00158298800560a5a0015801e800561816001584dc800561456001585fb800560a5600158249800560a5e0015829980056002a0055802a80176137e005d8624801761c2a005d816c80176098e005d805b801761402005d83ec801761376005d854b801761ce2005d826780176055e0ad6802ac30c400ab0551002ac2c3400ab0531002ac14b400ab0e59002ac00f400ab0bf7002ac302c00ab052b002ac14bc00ab0533002ac005400ab0057002ac28ac00ab09b9002ac0dbc00ab0e8f002ac0c9c00ab0153002a4015e052e0057814f8015e0536005783ec8243200ab0e8f002ac30c400ab0b0d002ac14c400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55817c80156170e0055823a8015602c2005585b28015606c6005585e180156122e005583018015601460b06801ec17a4007b05c9001ec301409990015800080056066a) (ReplayFast.packedGroup 0 0x5582a6801560986005583ec80156171a005582a58015612c20055865f801560612))))
def a8 : List (Nat × Nat) := [(0,0x104060021), (10,0x714082021), (30,0x7101e20d006703301900c505802b8140091), (42,0x35887101fe0f107582dc1520a004e825810e08003c81a00c004d01e00e005a024), (43,0xcba1c5078834419e060), (44,0xed465d2e887102820f107083301700af054028013209103f00f806002d), (45,0xe204001fe0f107083301700af0540280132091), (70,0x1c20d006603241700b00500270132091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3982a4800e6055600398040800e61022003982a6800e61bca003982a2800e6010e003983b7800e60aa6003983b6800e60b9a003982a3800e60612003986ea800e606ae003986ed800e612c2003986f0800e60ee20039808a800e61bbe0039818d800e6098200398063800e601860039805f800e61c06003986fe800e613de003981ad800e605a20039816e800e612de00398658800e606ce00398509800e6069e0039864e800e6122e003981a2800e60352003980d8800e6012e003980c3800e60f2a00398095800e610660039807c800e610a600398356800e6007207268048c0054012300010048c30c401230b6d0048c389c01230ca10048c14d4012305390048c14f401230e450048c3964012300550048c2d1c0123095f0048c1f64012305eb0048c1e6c0123054b0048c0c9c01230e8f0048c0cd4012305490048c0aac012300810048c20440123054d0048c3794012305450048c021c0123076f0048c154c0123076d0048c1734012305470048c0c2401230dd50048c0d5c012309610048c3784012307710048c377c012304c10048c12f40123035f0048c031c012300c30048c02fc01230df70048c381c01230e030048c37e4012309ef0048c0c54012307170048c25bc012303290048c0d9c01230c9d0048c245c012301ab0048c02540d7d008781938021e1d1e008780008021e066a0087800a8021e0a92008786188021e16da008787138021e00aa008786508021e0a6a0087829c8021e0a7a008787228021e1cb2008785a38021e12be008783ec8021e0556008780408021e1702008785038021e18920087803381dca010301cf0040c18f4010306430040c122c010300790040c27bc01030e030040c12cc0e11007980e7801e6097a0079824f801e6092a0079851e801e6049a0500802ac005400ab0c31002ac2db400ab0001002ac328400ab0535002ac14e400ab053d002ac389c00ab0e45002ac153400ab0335002ac3a3c00ab0e59002ac0c9c00ab0b63002ac2b4c00ab07d9002ac130c00ab0dd7002ac015400f30c49003cc019c00f30773003cc01b400f30815003cc217c00f306ff003cc126400f301ff04f7401b6140e006d83b7801b612ea006d829e801b60bd6006d83cd801b600ba006d82a2801b60556006d8408801b60aa6006d82a6801b60a96006d82a4801b60eda006d82e6801b60a8e006d8524801b60612006d816b801b603c2006d82fa801b60c6e006d85df801b609d6006d8313801b609ea0b648033c30c400cf00150033c2db400cf00010033c024c00cf009103ac40156002a005586188015616da005580008015619420055829a801560a720055829e801560bd6005583cd801561c4e0055872c801561c8a005585698015616c6005583ec8015600ba005582a2801560a9a00558261801561022005582a9801560a96005582a480156066a00558193801561c36005585c2801560ede005583b6801560b9a005582a38015606120055802a8019e0e360067848482e7200ab0015002ac30c400ab0b6d002ac000400ab0ca1002ac14d400ab0539002ac14f400ab0e27002ac391400ab0e59002ac2d8c00ab07d9002ac17ac00ab079b002ac153400ab0ad3002ac130c00ab0335002ac2e1400ab076d002ac0c9c00ab0e1b002ac1dbc00ab0811002ac154c00ab054b002ac152400ab005d002ac151400ab05cd002ac151c00ab0309002ac258400ab0e8f002ac12ec00ab0c8d002ac0cb400ab02ab002ac375c00ab07f7002ac031c00ab00bb002ac030c00ab00bf002ac1dc400ab003d002ac3a6c00ab00550033c365c00cf00670036c0d4c00db04a10036c2dac00db095b0036c2c2400db032b0036c27bc00db01d70036c1c0c00db01ff0036c2efc00db05cf0036c38d400db049b0036c135400db02bf0036c2d9400db034d0036c0c6c00db051f0036c0d9c00db074b0036c0d2400db01ad0036c06dc00db06a10036c23b400db0c9f04ca4019e1cb20067800a8019e0002006786188019e16da006787138019e1c8a006785698019e064e0067819a8019e19420067829a8019e0a720067829e8019e16c6006783ec8019e0556006786468019e1c36006782a68019e0986006785c28019e007a0067874d8019e0eda006783b78019e0ee20067808a8019e0bd6006783cd8019e1022006782a98019e0a96006782a48019e00ba006782a28019e0b9a006782a38019e0612006784b08019e1d1e0067825d8019e1bae006781af8019e0c0e006780638019e01860067805f8019e173a006786a18019e15420067831a8019e0be6006785c88019e069e006785d98019e057e006786a58019e06ae006781ad8019e09ea006781a28019e05720067824d8019e0b46006783298019e0f16006783818019e06c6006781278019e0692006784988019e13de0067848b8019e0c060067810e8019e0c5e006785b48019e036e006780d08019e033a0067818d8019e0f2a006785368019e01da006783648019e01fa010c802ac045400ab07d9002ac17ac00ab079b002ac204400ab0553002ac152c00ab0549002ac017400ab0545002ac173400ab0547002ac0c2400ab0961002ac153400ab04c3002ac0cd400ab0b85002ac386c00ab04bb002ac11d400ab02ab002ac2e3400ab0161002ac015400cf03530033c128400cf02c70033c2c2400cf06350033c27bc00cf035d0033c075c00cf07030033c07fc00cf0bbf0033c173c00cf0e350033c0c7c00cf049b0033c135400cf02bf0033c2d9400cf034d0033c0c6c00cf051f0033c0d9c00cf074b0033c0d2400cf07fb0033c06c400cf01b30033c2cdc00cf00810033c1ab400cf08dd0033c113c0ef5005583ec801560612005582a6801560986005585c280156097600558155801561bae00558408801560bd6005583cd801560aa60055830380156173a005586a18015615420055831a801561722005585d9801561a96005581ab8015605720055824d801560f1600558381801561262005584f78015606520054802ec153400bb054b002ec0c341aa5) (ReplayFast.packedGroup 3 0x4c1001cc0cc400730087001cc1dbc00730553001cc181c007300c7001cc02ec007300c3001cc02fc0073076d001cc173400730547001cc258400730309001cc376c00730dd5001cc0d5c00730091001cc365c007300390049c12cc012704970049c1f9c01270d2f0049c2ecc01270b930049c0b9401270d9b0049c314c012706730049c137c01270b910049c0d74012701990049c06dc012704e10049c0984012703530049c2d7c0127032f0049c2d140127006b0350400e6002a00398000800e61862003985b6800e61c4e00398650800e60a6a0039829c800e60a7a00398722800e61cb20039802a800e6168e003984af800e60fb2003982f5800e60f36003982a5800e6064e00398747800e6066a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15001cc000400730c31001cc2db400730e27001cc328400730535001cc14e40073053d001cc391400730e59001cc015400730b47001cc257c007307d9001cc0aac00730327001cc0cd400730ddf001cc0c6c00730de1001cc1dc4007305eb001cc1e6c0073054b001cc3a3c00730549001cc020400730811001cc153400730de5001cc15140073) (ReplayFast.packedGroup 0 0x73))))
def a9 : List (Nat × Nat) := [(28,0x1980ad0488210082021), (42,0x4c0244082021), (46,0x3880fd078838413a091), (51,0xac054010405e021), (54,0x34487101e20e106602dc1600af056028013a091), (60,0x7882dc1520a004c824410a037), (64,0xf106802dc1600a90500264122037), (67,0x678244082021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1001cc10ac007300cd001cc036400730959001cc14bc0073075d001cc1d9c00730013001cc26c400730939001cc14a4007309f5001cc1744007307f9001cc005c113d0015829e80056128a0015849e8005607e6001582158005608460015849f800560aa2001582a78005614520015829a800560002001584778005612b2001580668005601a2001580678005601a60015806c80056002a0039801c801560682005582858015600aa009782bf8025e0ebe009783bc8025e0ece009782998025e0026009784748025e11f2009782ab8025e13620097836b8025e12720097800b8025e0a52009784fa8025e0ba2009786df8025e0d46009783a38025e020e009781f481a5200ab00cf002ac154400ab054f002ac260c00ab0055004bc1f340a65003982a7800e6127a003984a2800e6084600398000800e6085600398514800e60a6a0039849f800e611de00398066800e6019e00398069800e601b20039800a800e601a2003984ac800e60aa200398049800e60e560039802a800e6007200978014815da012703f30049c15fc0127075f0049c1de4012707670049c14cc012700130049c14dc012708e90049c26c4012705610049c24e4012707310049c14a4012709f506df400e60a9e0039849e800e6128a00398211800e6000200398215800e614520039829a800e6127e00398477800e6019a00398067800e601a60039806c800e6002a0039806d800e601a2003984ac800e60a7a003981f9800e60aa20039858d800e61b760039857f800e6130600398395800e6069200398013800e600560039802a800e60a66003984b8800e611a200398486800e60f9a003985d4800e6012e0039801c8024e06d6009386b18024e0ce2009382a38024e069a009385cc8024e1a22009383998024e04c60093832b8024e06c6009384838024e07f6009383ef8024e127200938294827d20073093d001cc251400730423001cc00040073042b001cc28a400730535001cc23bc007300cd001cc034c0073054f001cc1cac0073002b001cc0d24007300cf001cc0db400730c77001cc0fcc00730983001cc06bc007300db001cc256400730551001cc0d44007300390049c024c01290097829b8025e0a76009780678025e06da0097863b8025e1b8e009781f98025e0f36009786de83702012b0545004ac154c012b030b004ac13ec012b06cf004ac1a0c17210093849e8024e0856009384a28024e0846009380998024e00820093830a8024e0822009383d98024e08860098802ac034c00ab0b3d002ac1d7400ab0107002ac042c12f10039849e800e6128a00398211800e6000200398215800e614520039829a800e611de00398066800e601a6003982a7800e60e5600398015800e6004e00398067800e606da0039863b800e607e6003984c1800e61b8e0039857f800e601b60039806a800e612b2003982a8800e606de003981b2800e6157a0039801c801560a2a0055869e8015604da0055802a8024e010e009382a28024e0122009385d48024e06c6009380c183712012309070048c0264012303df05784021e0f36008784a18021e1632008782948021e0a66008784fa8021e0a5e0087845e8021e18ea0766802ac0d9400ab01af002ac066c00ab0945002ac0db400ab0475002ac010400ab0891002ac1dac00ab0dc9002ac185c00ab045b002ac26bc00ab0c3901d640106127a0041821580106000200418099801060f260c70801cc155c00730d01001cc14cc00730753001cc14bc007308bd001cc1d7400730997001cc34e40ecd001584a28005607e60015821180056127e001581b68005600020015830f8005611e200158299800560a5e001583af800560eba001583b3800561636001584c1800560e56001585418005618ee001586b3836fa00030c310000c396400030001000ac005400730b6d001cc00e400830e410020c353c00830e450020c14d400830d510020c2fdc008305390020c1f640a7900398618800e6002a003985b6800e60a9a003982a5800e60a9200398000800e6018e0039805d800e601860039819a800e61d1e0039872c800e6064e00398650800e6102200398713800e60a6a00398722800e60a720039829e800e60bd6003983cd800e60aa60039802a800e6097a003985a3800e612be003983ec800e6055600398043800e60ede0039801c8010612ea004185ec80106170600418046801060eda004183b880106022a004180338010613e200418524801061446004185fe801061826004182a38010606ba004181a9801060e2a004182eb801060306004182e680106065600418126801060a8a004186ee80106061a004182628010609fa00418167801061a6a0041846b801060cd20041828980106069e004185ee8010606ce004181a68010606ae00418354801061332004183ff80106037a0041823c801060ef6004184c780106156e0041802080246005e08528033c045400cf02ab0033c12f400cf08110033c17ac00cf079b0033c154c00cf054d0033c152c00cf05490033c073400cf04950033c34c400cf063d0033c193c00cf06330033c06fc00cf019f0033c067400cf03190033c07e400cf02510033c0d2400cf02af0033c34bc00cf05470033c060c00cf05cd0033c26a400cf05450033c0d9c00cf01a30033c0c3400cf0b970033c265400cf0d350033c188400cf034f0033c0d6c00cf06a90033c33bc00cf00df0033c141400cf01050364400e6064e00398747800e600020039819a800e6002a003982a4800e61862003985b6800e61c4e0039802a800e619420039829a800e60a720039829e800e61c8a0039872c800e6168e003984af800e60fb200398155800e601020039801c8019e18920067803381dca00730087001cc005400730001001cc30c400730b6d001cc389c00730ca1001cc14d400730539001cc14f400730e45001cc396400730055001cc2d1c0073095f001cc1f64007302ab001cc153400730335001cc0c9c00730ddf001cc2dfc007300390048c078c01230a670048c071c0c79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17f0051c0cc4014705510051c0d4401470a290051c14d4014700a30056c15f4015b07670056c36f4015b07f90056c0254015b05530056c280c015b0ab50056c0104015b01590056c0d84015b06d50056c387c015b035705c74028e084600a380008028e019a00a380698028e12b200a380098028e106a00a383528028e0d8a00a383d98028e020e00a380938028e08b600a3837982102012f001b004bc005c012f0b19004bc1744012f0847004bc27d4012f093902944015607e60055821180156127e00558000801560d220055843a801560f1200558423801561272005582948015613ea005582e8801561ab6005583fc8015607be00558352801560ece00558083801560d82057c801cc108c0073) (ReplayFast.packedGroup 2 0x14709450051c108c014700010051c24f40147042b0051c0334014700cf0051c153c014709590051c2644014703f30051c0344014707310051c009c0147002b0051c00e4014705330051c025c014708750051c0d24014706910051c14dc0147053b0051c0dbc0147036d0051c0394014705f10051c13fc014706050051c06bc0147))))
def a10 : List (Nat × Nat) := [(0,0x82021), (10,0x6b02e807141e00e1068030016c0ae05682a013c09c04c0220082030), (28,0xc685d006002b815004f02080f806001f00e8064014004), (32,0x2e805f013809804001f40e804d022810407c030), (42,0xd5e6362e804b823c11806782b815009e03c816809e04101f00c003a01900b0048014004), (51,0x35887101e20e105f02dc1600a004c824410a080027813409203e), (67,0x3b5071425011805b02b815005a02b015006e030010006402400a), (72,0x26c0b603b01680ac05401f00e006e0160090028012004), (73,0x1ac0c6c5d00e284b823c11c08c033016c0ae054013c07c03c01c00d806002000f8074032012), (74,0x3b583901c20d8068033c1920bb05682200f8078), (75,0xcba5d00e2816803e01900b8048014004), (81,0x174038a0f007203841a00c906002ec16e0ae05682a013809804402000f004d02080f806001f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb0065c148c0197068b0065c356c0197043d0065c233c0d4500bb8211802ee000200bb8215802ee019a00bb8069802ee019e00bb849f802ee0a9e00bb8514802ee0a6a00bb81b7802ee06da00bb8013802ee005600bb805d8032e0a6600cb805f8032e07aa00cb80738032e113e00cb800d81e52017f0c41005fc1fcc017f093f005fc0db4017f0d5b005fc030c017f0835005fc31dc12a900bb8211802ee000200bb8215802ee019a00bb8069802ee0a9e00bb81b7802ee06da00bb83ae802ee007200bb8009802ee01ce00bb841a82552002b0331000ac2514002b093d000ac0fcc002b042b000ac108c002b093f000ac1544002b054f000ac0d44002b0a29000ac14d4002b036f000ac0db4002b0001000ac14f4002b0015005dc183c017700bf005dc0d040177050b005dc145c01770741005dc09bc017700c7005dc0cf4017700b9005dc02bc0177094d005dc02d401770b1f005dc33b401770533005dc15f4017704a7005dc23e401770557005dc2b5401770767005dc02ec019705430065c037c019700c90065c32f4019700d10065c033c0197017f0065c032c01df0d0d0077c1b5c01df03170077c0b4c01df0ba50077c0c8401df09ef0077c1f44164d00df81b58037e015a00df86318037e179600df825f8037e18ce00df827d81f52019703f30065c0344019700cf0065c0354019707470065c3474019706d70065c2dcc0197001702d54031e0a7a00c781988031e07e600c782158031e084600c782a88031e0a9e00c781b78031e06da00c780008031e12b200c780668031e01a200c780678031e01a600c7806a8031e01b200c780bf8031e018200c782998031e0a6e00c784748031e11f200c782ab8031e0a7600c7836b8031e0db600c7800d8031e002e00c780618031e0e8e00c783458031e069a00c780628031e127200c782d58031e0a5200c780068031e13ea00c783518031e168200c780838031e020600c786578031e0f3600c784cb8031e0d3e00c7834d8031e111600c781ad8031e038a00c782a28031e139605528062c0fec018b03fd0062c2dcc018b073701d04030e004e00c380158025a018304230060c00040183042b0060c0334018300d90060c034c018300d10060c15440183054f0060c0db40183075d0060c004c018300c10061c148c018707470061c1a8c018700390061c041c018703e9034a40306000200c182a780306084600c1821580306019a00c180678030601a600c18297803060ece00c184ac803060eba00c180098030601b200c184d880306127200c182948030613ea00c1805880306106a00c1806a803060c1e00c181b78030606da00c1801380306005600c1801480306007200c186568030611a600c1847c80306080600c18073803060ec200c1835b803060ea600c1825380306132e00c180a6802f2017f0015005fc2514017f093d005fc0fcc017f042b005fc108c017f093f005fc1544017f0a29005fc0004017f00a3005fc0cf4017f00b9005fc02bc017f094d005fc02d4017f0b1f005fc14cc017f04a7005fc14dc017f08f9005fc23c4017f0971005fc2344017f090d005fc2b54017f0561005fc1b94017f0543005fc02ec017f0731005fc0344017f00c9005fc0dac017f00ad005fc318c017f0bcb005fc12fc017f04fb005fc26ac017f051905ea402ee098200bb8253802ee064a00bb8013802ee184200bb812f802ee044e00bb8112802ee172200bb84f7802ee0ab600bb813d802ee042e00bb8425802ee0c5e00bb817d802ee03f60b928051c24f40147042b0051c2514014704230051c24fc014705510051c153c0147036d0051c0004014700cd0051c0344014700d30051c0364014700a3005dc02ec017f0561005fc14dc017f0533005fc1d84017f075d005fc186c017f0029005fc004c017f03d7005fc1a8c017f0039005fc041c017f03e9034a402ee084600bb8000802ee127a00bb8215802ee019a00bb8068802ee07e600bb849f802ee0a9e00bb8514802ee132200bb8645802ee0e6200bb82bb802ee004e00388051c2514014704230051c00040147093d0051c10ac014700cd0051c0364014700d30051c0344014700150051c183c0147093f0051c15440147054f0051c0d440147036d0051c1814014704a70051c028c01770561005dc14dc01770533005dc1d7401770013005dc02ec017f00bd005fc1a8c017f0747005fc148c017f0107005fc00e4017f03e9034a402f6084600bd8215802f6000200bd82a7802f612b200bd83ae802f6002600bd8066802f601b200bd84d8802f6127200bd8294802f613ea00bd8069802f6106a00bd8297802f60ece00bd8067802f607e600bd81b7802f606da00bd8013802f6005600bd801c802f60ff200bd8201802f601c600bd8073802f60d2600bd853c802f60f6600bd82368160201770423005dc00040177042b005dc0334017700d3005dc153c0177075d005dc004c01770835005dc14bc01770767005dc05fc017700d1005dc0fcc01770551005dc0db4017700bb005ec1a8c017b068b005ec041c017b0103005ec04e4017b043d005ec2a34112100bb8211802ee085600bb8000802ee0a9e00bb84ac802ee0eba00bb8009802ee019a00bb806c802ee136200bb849c802ee0a5200bb84fa802ee01a600bb841a802ee0a5e00bb83b3802ee01aa00bb81b7802ee06da00bb8013802ee005600bb801c802ee0ff200bb8201802ee01ce00bb835b802ee029a08908058c0fcc0163050f0058c1a440163002703fc4028e128a00a382118028e000200a3849e8028e085600a380668028e01b200a380698028e019e00a380688028e127e00a382a78028e12b200a3800a8028e07e600a382a88028e145200a3829a8028e132200a383988028e004e00a380158028e007200a382998028e0a6e00a384b88028e11a200a384868028e15aa00a3829d8028e175200a382a18028e012e00a3843a8028e00aa00a381a48028e014600b181b5802c60ce200b18056802c618c600b185e5802c61abe0b968056c099c13f5) (ReplayFast.packedGroup 3 0x80f006fc310401bf079b006fc02ec01bf033d006fc02e401bf00af006fc347c01bf094d006fc02d401bf0b1f006fc151c01bf04a7006fc15f401bf04c1006fc1d9c01bf0b33006fc032401bf00d1006fc033c01bf00d3006fc035401bf017f006fc2bac01bf05b9006fc17fc01bf0d0b006fc032c01bf0523006fc1d1c01bf068b006fc356c01bf043d006fc233c01bf042f006fc1a9c01bf00eb006fc006c01bf05a5006fc1e5401bf0317006fc0d2c01bf012f006fc1b9c01bf0545006fc0bc4184100cb81f98032e008a00cb80138032e0ff20690805dc3104017703f3005dc10ac01770423005dc24fc0177054f005dc28a401770535005dc0db401770001005dc0334017700d1005dc034c0177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb806c803ae01a600eb84ac803ae002600eb84ab803ae127200eb8294803ae13ea00eb82e8803ae002e00eb844f803ae0d4a00eb81ef803ae020e06c0806fc251401bf093d006fc0fcc01bf042b006fc108c01bf093f006fc153c01bf0a29006fc14d401bf036d006fc0c7401bf0001006fc0cc401bf0241006fc005401bf05eb006fc1fdc01bf) (ReplayFast.packedGroup 0 0xeb8211803ae000200eb8215803ae019a))))
def a11 : List (Nat × Nat) := [(10,0xd605d00e283c01c20d006002b815a0a804f027013008e0440104060010), (81,0xd605d00e283c01c20d0066030015c0ad0540278138098044010407c030), (86,0x4001fe0e406a033c1760b7), (88,0x2aa047823004f01f00e005202000f8074032016), (93,0x358974038a0c005702a013c04101f00c003a019), (94,0xc685d00e283001640ae05401e00c004101f00e806c03000f8074036019), (95,0x6b132e98d8ba01c508f046015c09e02780f807002000e806c032004), (96,0x35818d0ba01c5078030016e0ae054018008203e018007c03a019), (97,0xcba5d00e2807c03a01b00c805c024004), (98,0x25c12805702a009e04901f00e0060023), (99,0x1ac0ba01c507803201800b705702b4150060026010407c03000f8074032010), (101,0xaa811801f80e005202000f8074036019), (111,0x5d00e283c01c20d006002c415c0ad04f02701300910470220082030), (117,0x5d0067830009e04101f00c005e01f00e8064014004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11581b68045602660115829180456022a014584fe80516062e014580828051601d60145829981d72022b0423008ac0004022b042b008ac0334022b00d1008ac04cc022b0747008ac0c64022b00d9008ac034c022b0551008ac153c022b036d008ac192c022b031b008ac27dc022b06a3008ac23c4022b0107008ac14cc022b075d008ac0454028b03e9034a404ce093a01338211804ce085601338000804ce0a9e013384ac804ce06de01338014804ce02660145818a8051613fa0145844f805160e2e014583b08051611f200c28099c00a4026700270099c14f40267049d0099c0cb4026704230099c00040267042b0099c0334026700cf0099c03440267054f0099c2564026703f30099c154402670a290099c0db40267031d0099c0454026705330099c15dc026708f90099c23c4026709710099c030c026707170099c03ac026709f70099c227c026706d70099c21d4026709ef0099c1e14026707cd0099c155c026703490099c0c4c026703190099c370c026706cb0099c1ccc02670b7d0099c161c0267013301d340456093a011582118045600020115821580456019a01158067804560eba01158075804560622011586e38045613ee011583af804560f0a0115825d80456161209fe806fc251401bf0207006fc24f401bf03f3006fc10ac01bf0423006fc081401bf093f006fc082401bf0551006fc153c01bf01f5006fc28a401bf0535006fc0dbc01bf036d006fc000401bf01f1006fc07cc01bf01ed006fc037c022b065d008ac03bc022b033d008ac02e4022b0d1f008ac2534022b00b5008ac02cc022b0b1f008ac14cc022b057d008ac1da4022b011500a2c04c4028b05eb00a2c203c028b0c4100a2c1e6c028b054700a2c049c028b00c900a2c0344028b00d300a2c148c028b074700a2c1a2c028b0d5b00a2c001c028b043d00a2c1744028b08cf00a2c005c0d4d0131829b804c60a76013182d8804c60f6e013181f9804c6085601318211804c60aa2013182a7804c614520131829a804c606da01318000804c611f201318478804c612e201318468804c6025601318064804c601a201318067804c602fe0131808d804c60e62013183a3804c6002e013182b0804c60f9a01318003804c60ba201318676804c60db601318501804c61a1a013181ad81b5202570ba90095c0dac025709fb0095c318c02570bcb0095c319c02570d5f0095c2e5c0ce1011b81f98046e01a2011b80678046e0e62011b836b81f32022b04a7008ac12ec022b093f008ac02cc022b00af008ac02e4022b033d008ac2514022b093d008ac0fcc022b042b008ac108c022b0551008ac0dbc022b036d008ac0004022b0325008ac0114022b0027008ac00ac022b0115008dc17ac0237080f008dc31040237079b008dc151c02370127008dc0324023700cf008dc1a440237011b0095c0f540257031302e84049e06d6012780e28049e0bfa012784fd8049e10d60552808dc17ac0237079b008dc108c02370001008dc31dc02370875008dc1dec023708e3008dc1774023708c702a9404560a6e0115829d804560b62011583db80456094e0115825d80456127a0115821580456128a01158211804560aa2011580008045611e2011584b88045611a20115837280456021a011580648045606d6011580568045618c6011585e58045618ce011583c080456043609aa8086c25c4021b053d0086c14dc021b053b0086c16c4021b07b70086c0fcc021b04230086c0db4021b00010086c0344021b00cf0086c035c021b06d70086c21d4021b07cd0086c155c021b03490086c221c021b0d2b0086c370c021b032f0086c2e44021b025f0086c23cc021b04c50086c0be410b900ef81f9803be085600ef8211803be127e00ef82a7803be145200ef829a803be06da00ef8000803be019a00ef8068803be01a600ef8077804361882010d805f804360a46010d8345804360a1e010d86ad80436087a010d800d82552017f093f005fc0dbc017f036d005fc00ac017f00bf0086c0f54021b00e70086c227c021b001b03ca402fe127e00bf8013802fe084600bf8000802fe085600bf8066802fe01a600bf8067802fe0aa200bf82a7802fe145200bf829a802fe017e010d8075804360a66075c8077c108c01df00010077c10ac01df00cd0077c036401df00d30077c034401df05510077c153c01df03510077c28a401df05350077c0db401df00ef0086c148c021b07470086c03e4021b05330086c0414021b00070086c0034021b03e90086c1da4021b06a30086c15f4021b0107034a404160846010580008041608560105806680416019e010581f98041606da01058068804160e62010583e6804160db6010582a88041611a2010585d4804160a6e010582b0804160a76010582a78041601a60105828780416002e01058345804160a46010580bf8041612b201058514804160a6a0105807580416012e010582e88041606960105822480416025e0105861e80416140601058426804160d46010584808041617c601058085804160aa6010580e281a6a01f3052f007cc1d7401f30769007cc001c01d500ef8211803be000200ef8215803be019a00ef806b803be019e00ef8068803be0a9e00ef84ac803be07e600ef81b7803be06da00ef8015803be005200ef8077803e6132200f9847c803e607ae00f981ed803e61b8e00f981ea803e601ce00f98299803e60ec200f98399803e60ebe00f9844f803e60a5e00f98253803e6003600f983b4803e614f200f9840d803e60b0200f98236803e6034e00f982c7816da01df00270077c0c9401df053d0077c108c01df00010077c10ac01df00cd0077c035c01df00cf0077c034401df054f0077c256401df03f30077c154401df0a290077c14d401df036d0077c03ac01df057d0077c1d7401df07690077c14cc01df08f10077c25c401df00c30077c1b5c01df08750077c1f3401df05570077c0d2401df0d2b0077c370c01df032f0077c0ff401df0b910077c24e401df05290077c27d401df055b0077c0a0c0cc1) (ReplayFast.packedGroup 4 0xa2c00a4028b002b00a2c108c028b000100a2c10ac028b00cd00a2c035c028b00cf00a2c0344028b054f00a2c2564028b03f300a2c0dbc028b036d00a2c234c028b099100a2c23e4028b03d700a2c0f6c028b0dc700a2c0f54028b00e700a2c14cc028b0cc500a2c1ccc028b089f00a2c14bc028b075f00a2c006c028b076900a2c129c028b075300a2c206c028b0a7900a2c265c028b015b00a2c1604028b05b700a2c11b40b1d0133849f804ce005201338015804ce004e0133805f804ce0a7a01338211804ce000201338215804ce019a013380bf804ce01ae01338069804ce019e01338068804ce0a9e013384ac804ce07e6013382a8804ce14520133829a804ce06da01338075804ce0afa013383ae804ce0ed201338299804ce11d201338478804ce12e201338468804ce0186013384fb804ce17520133836b804ce10ea01338077804ce0f9a013382ab804ce06920133818c804ce1a56013386e1804ce0e66013385c8804ce069a01338080804ce06b201338338804ce0f520133837d804ce06d60133868a804ce106a01338352804ce0b2a0133836c80ec2017f0423005fc0004017f042b005fc0334017f00d3005fc0344017f03f3005fc24fc017f054f005fc28a4017f0535005fc0db4017f0c41005fc02fc0267050f0099c148c0267068b0099c006c02670d5b0099c10f412a9011582118045600020115821580456019a01158068804560aa2011582a78045606de))
def a12 : List (Nat × Nat) := [(95,0x1ac4ba01c506002b813c04101f00c003a019), (111,0x174038a0f007082c415c0a104c0244082030), (119,0xba01c507803841a00c005702b015209e047023011004101f00c003a019), (124,0x18d0ba00cf06002b815804f02080f806001f00e806401a004), (130,0x3581974ba01c507803841800ae02080f806001f00e806803200a), (134,0x358197438a141068033c17c0bb05902a413408803f01040740300168074032016), (138,0xd605d00e283c01c20d006002c015c0ad054824408203e018007c03a019), (141,0x1ac0cba1c50a080f007002000e8068032016), (147,0x3b583fc1c20d0067831417c0b705482040e2041), (149,0x39f83c01c80e106a034019e0be05d82dc102041), (152,0x358197438a0f007083401800be05d82dc15c04101b00c005c02d00f8074034019), (153,0x174038a0f007083401800ae05602a413c091044010407c03000e806c032004), (162,0x6b00e283c01800ae056027813806002080f806001f00e806c032005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8211801360002004d821580136019a004d8067801360a9e004d84ac801360aa2004d80f38013607e6004d81b7801360052004d80258013611f2004d84b8801360186004d844f801360dae004d818a801360aae004d84908013611f6004d84ff801361722004d8106801360bb208208025c1274009703310025c08ec009701e70025c0ccc009707610025c1f0c00970a3b0025c13bc009709ff0025c2e540097020d029040056040e0015849e800560856001584a28005608460015810280056127e001580fa80056041200158514800560a6a001581b68005600020015806f80056018e0015868f80056129a0015805a80056163e00158299800560afa00158082800560ece0015800a8012e0ed2004b802580136101e004d8620801361666004d80648013601a2004d8067801360196004d8291801360e8e004d8003801360ba2004d83fc80136002e0ae08025c02cc009700b50025c0cf4009703f30025c10ac009704230025c154400970a290025c14d4009700010025c04c40097014b0025c0114009700c90025c033c009700d70025c032c009706d70025c280c009707cd0025c0574152100158514800560a6a0015849f80056016a001582be80056128a0015849e80056020a001583b380056163e0015868f8005601720015819e8005607e600158215800560846001582a8800560a9e001581b78005606da001580008005609820015800a8012e0bd6004b84078012e1882004b85998012e0f36004b80648012e0a8e004b80688012e019e004b80698012e0582004b80658012e0a46004b83a38012e0d16004b86ad8012e0632004b821e8012e1616004b84678012e1732004b86588012e0d4e004b81818012e0036004b82a28012e025e0794800ac0cc4002b0a29000ac14d4002b093f000ac02d4002b057d000ac1d9c002b094d000ac14cc002b0537000ac2c7c002b00b3000ac347c002b033d000ac2514002b093d000ac0fcc002b042b000ac108c002b0551000ac153c002b036d000ac0c74002b0001000ac23e4002b08f1000ac25c4002b08d1000ac052c002b09f7000ac2ea4002b00c9000ac0054009700d10025c033c009700d50025c044c009703150025c2b84009707010025c1ed4009707c10025c0134009700170025c01140097004b0079c24e401e707310079c1d1c01e705290079c1f3401e705610079c16ac01e709f50079c03d401e700f300a3c33b4028f03eb00a3c149c028f010f00a3c1224028f035d01494041614520105829a80416127e0105805a804160afa010584a6804160a660105858f804161a3e0105805c80416067a010581f980416085601058211804160aa2010582a78041606de010581b680416000201058077804160ed201058093804160192010580688041601a6010580828051e1882014780a3805460a46015183a3805460d16015186ad80546000e0151821e805460ba20151846780546002e06a680a3c108c028f000100a3c10ac028f055100a3c0cf4028f00b900a3c049c028f00c900a3c033c028f00af00a3c0fcc028f032500a3c0114028f002b00a3c1a44028f031500a340416084601058000804160856010582a880416067a0105805c80416024e0105806480416019e0105805980416016a010580578041607e6010580988041612e20105819280416008a0105808280546062a06908093c0dbc024f014b0093c17ac024f080f0093c1e6c024f012702a34052e0a6e014b829d8052e0b62014b83db8052e12e2014b8468804aa028f04bb00a3c10ac028f042300a3c1544028f036f00a3c0004028f0c7900a3c0414028f05eb00a3c203c028f079b00a3c151c028f02c100a3c2e64028f012700a3c32c4028f00c900a3c0c1c028f00cf00a3c154c028f08e3043a404160a6e0105829d804160b62010583db80416094e01058215804160846010582a88041600020105846880416021a010580958032201df04bb0077c127401df04c10077c2c8401df07170077c2c2401df08cd0077c316401df09fd0077c089c01df0ba703874031e01be00c781038031e127a00c782158031e128a00c782118031e040a00c7849f8031e041200c782a88031e0a9e00c780fa8031e06a200c785148031e0a6a00c782988031e06da00c780008031e019a00c780688031e01a600c7806c8031e01de00c780518031e1a8e00c78063804160a1e01058291804160e8e0105800b804161ab6010582e8804160d46010580038041607d201058083804160ed2010583ab8041613a2057c8063c24f4018f00bf0063c108c018f00010063c10ac018f00cd0063c034c018f00cf0063c24fc018f05510063c153c018f0a290063c14d4018f00270063c0514018f00eb0063c0454018f057d0063c02c40ecd00a384a28028e127a00a3805f8028e084600a380008028e085600a380668028e01a600a380678028e01a200a3849f8028e0a9e00a384ac8028e07e600a382a88028e06a200a385148028e0a6a00a3818e8028e014600c7818a8031e113e00c784708031e194e00c781a48031e028e00c782998031e11f200c784688031e018600c785d48031e0e6200c783a38031e0d1600c780828031e0f9a00c781a68031e001a00c781f48031e067e00c783388031e0d4600c780638052e06d6014b80838052e1082077880a3c03040ebd0115801380456084601158215804560002011582a78045612b20115801c80456018605328051c25140147093d0051c02fc014705510051c0c74014700150051c028c022b074104fb403be127a00ef805f803be084600ef8000803be085600ef8066803be01a200ef849f803be0aa200ef82a7803be06de00ef81b6803be022a00ef8099803be0a4600ef83a3803be063200ef807c803be0a6600ef8478803be020a00ef84fb803be062e00ef84fe803ba0267093d0099c02fc026704230099c24fc0267042b0099c00040267054f0099c2564026705510099c0d44026700270099c0514026700eb0099c04cc028f075d00a3c0c54028f053300a3c030c113d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c10026c108c009b00010026c10ac009b00cd0026c0374009b00d30026c0344009b093f0026c153c009b09590026c0db4009b00b50026c00ac009b00290026c013401bf004b006fc031c01bf001b006fc030c01bf00e703ca4031e084600c780008031e085600c780668031e01a600c780678031e127e00c7844f8031e18ee00c781ea8031e119e00c784f081a92016b049d005ac0cc4016b023b005ac079c016b03f3005ac10ac016b036f005ac0db4016b031d005ac0004016b072b005ac143c016b0523005ac1cc4016b0747005ac005c016b0319005ac1f8c016b0785005ac0724016b09fd005ac0c5c016b0719005ac16ac016b04ad005ac2604016b023501d4401360a7a004d824e801360476) (ReplayFast.packedGroup 2 0x37e019e00df80008037e06da00df82118037e18ee00df806d8037e01ae00df81998037e172a00df83248037e065600df81078037e120e00df804e8037e172200df82378037e088600df82078037e06b200df86e48037e0b2a00df837d81842009b036f0026c1544009b01e70026c08ec009b))))
def a13 : List (Nat × Nat) := [(10,0xba01c5078038415c0a104c0244082030), (37,0x32e033c18a0af05682a412203a), (38,0x174038a0e1068030015e0ad054827812204101f00c003a019), (81,0x2e807141e00e1068030015c0ad0540278138098048810407c030), (90,0x38a13a08f04701c20cf05782b4152091027810407c01f00e8068032012), (99,0x6b12e8030013c084027811408203e0180074032016), (111,0xe285041c80cf05b02c015e0aa05482380b405902080f807803a01b80c005a01f00c805802400a), (119,0x3141760b705802b4152091), (138,0xba01c506002b815004101f00c003e01d00d806402e004), (147,0x65d0e283c01c20d006782f81760b705482040fc041), (153,0x5d00e283c01c20d006002b81580a904f027012204101f00c0036019), (165,0x358197438a0f0070834019e0be05d82dc102041)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10100acc042c02b3067100acc0dac0a0501558299805560ec20155810f805560982015584d080556172a01558500805560262075e80a3c0814028f093f00a3c081c028f093d00a3c00a4028f002b00a3c009c028f00f300a3c0824028f094500a3c108c028f000100a3c10ac028f00cd00a3c153c028f095900a3c1544028f001500a3c079c028f03f300a3c07d4028f036f00a3c0db4028f01f100a3c08dc028f014700aac006c02ab001900aac005c02ab015100aac030c02ab08f900aac039c0f290151806b8054601aa015181b78054606da01518299805460ec201518297805460ebe015183b4805460ece0151825380546148a015180a880556079e015584698055607aa015580748055601ce015584348055610360155845d805560ea60155835b8055614f20155823580556132e0155823280556029a015582c08055602b608a480a8c291402a300d700a8c035402a305d100a8c29ec02a309f500a8c160402a3052900a8c11b402a3043f00a8c118c02a3093900a8c163402a30bb700a8c2dcc02a3071300a8c0574085d0147849f8051e0056014784a28051e0846014780008051e0856014780668051e01a6014780678051e0a9e014781b68051e113e0147863b8051e07aa014780a3805461882015183ca8054617fe083480a3c0004028f054f00a3c24fc028f094500a3c108c028f042b00a3c2564028f00cd00a3c033c028f087500a3c0db4028f089f00a3c0f54028f011300a3c14bc028f053300a3c14dc028f053b00a3c16c4028f002900a3c28a4028f057700a3c0d24028f03f300a3c1b5c028f0c7700a3c00ac028f002700a3c0c94028f00db00a3c035c028f00d300a3c0344028f055100a3c14d4028f053100a3c14f4028f08f100a3c25c4028f08d100a3c1f34028f055700a3c2ea4028f014700a8c183c02a3026500a8c052c02a3015100aac34ac02ab032f0693405460002015182a7805460846015182158054612b20151806680546019e0151843a8054606da0151844f8054607aa01518089805460a5e015182998054611a2015184b8805460a6e0151829d8054618ee0151806a8054601a6015182a88054614520151829a805460a62015183ab805460162015184fa805460a520151849c8054607f2015181fd8054608b20151822e8054608be0151842380546074a0151835e8054619be0151848c8054618720151841a805460886015185e8805460216015184d382822028f052f00a3c14cc028f053700a3c14ec028f093f00a3c15fc028f013100a3c24e4028f052900a3c27d4028f05d100a3c156c028f05a900a3c0c4c028f0ceb00a3c1a94028f06e900a3c0a2c028f0dcd0657404c607f6013181ff80272022703f30089c033c022706d70089c0db402270c770089c035c022700d50089c034c022707690089c1d9c022704010089c02c4022709f50089c14a4022709390089c1154022703fb0089c0ff4022703ff0089c1af4022706110089c1604022701910089c10bc022707430089c2a0410c100f38104803ce128a00f38211803ce000200f38103803ce127a00f38215803ce019a00f380bf803ce01ba00f3806b803ce01a600f38067803ce01a200f38102803ce127e00f382a7803ce12b200f382a8803ce002a00f380f3803ce07e600f380fa803ce06de00f381b6803ce047600f38460803ce009a00f380798044e0e56011382878044e0a46011383988044e0e8e011383458044e002e0113818c8044e069a011383c28044e062a011380e98044e0392011384fe8044e11c2011382938044e0692011386208044e13ea011386dc8044e0a52011381378044e04fe0113849c8044e1752011386868044e07f2011381fe8044e07fe011383388044e06b60113835d8044e17f6011381b58044e074a011381d18044e020a011384808044e0db605068079c0dbc01e702090079c154401e701e70079c07d401e7023b0079c230401e702070079c24f401e709450079c081401e7093f0079c153c01e7036d0079c009c01e7002b0079c03cc02270c410089c031c02270cad0089c006c022708e10089c10ec0f2900f38102803ce127e00f38103803ce127a00f38014803ce06de00f38104803ce0aa200f380f3803ce03ea00f3811d803ce118200f384a2803ce084600f38215803ce000200f382a7803ce12b200f380798044e0032011380828044e11f200c28082c14cc020b07610082c1d7c020b0db50082c099415f500f3829e803ce064a00f38104803ce040a00f380fa803ce128a00f38103803ce127a00f38026803ce06de00f382a8803ce03ce00f3811d803ce118200f38211803ce000200f38215803ce019a00f38067803ce01a200f381f9803ce127e00f3844f803ce0dae00f3843a803ce062a00f381a4803ce0c9600f3818c803ce0e6600f381a6803ce01be00f384b8803ce11a200f383e6803ce0aae00f385ca803ce175200f381a0803ce1b8600f385d6803ce0ce200f38311803ce172200f38247803ce091a00f38694803ce0c9200f3813a803ce043200f385c9803ce0cb200f3817f803ce05fa0676806fc108c01bf0001006fc24f401bf042b006fc033401bf00d1006fc0c6401bf0733006fc0d3401bf089f006fc0c5401bf0029006fc0c9401bf0551006fc14cc01bf0761006fc14bc01bf0769006fc03d401bf0265006fc08c401bf0423006fc000401bf042b006fc033401bf00cf006fc21d401bf0349006fc00a401bf002b006fc009c01bf054f006fc256401bf0551006fc0dbc01bf036d006fc1d7c01bf00f3006fc037c020b036b0082c09c4020b0ba90338403d606de00f585e3803d60a2e00f5863c803d60c4600f58256803d6095200f582468097a01e7089f0079c0c5401e704230079c000401e7042b0079c033401e700cf0079c21d401e7036d0079c31dc01e700290079c00ac01e700270079c034c01e7054f0079c256401e705510079c0dbc01e702690079c08c401e700df0079c23f401e704ed0079c32bc01e70ae70079c220c01e7032b0079c2a7c1971) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10184a280406084601018000804060856010180668040602fe0101806d8040601a6010180678040601a2010182a78040612b2010181f9804061452010181b680406113e0101836b8040610ea0101806380406062a010181ea8040606920101829e804060c960101818c804060e66010180808044e022601558297805560a66015582bb8055612e201558468805560f9a015582ab80556172a015585e3805560682015582908055604ca015583118055618aa01558247834a20203034d0080c0dbc020301e70080c23040203036d0080c07640203055b0080c27d4020305290080c24e4020304590080c1174020308470080c055402030b190080c2344020307cd0080c2b34020308350080c2ea40203) (ReplayFast.packedGroup 2 0x30e003600c380158030e06de00c381b68030e01860155847c8055601ce07948089c14cc022707610089c1d7c0227021f0089c130402270a010089c26841729010181b7804060412010182a880406002a010180f38040603ea010180a38040611820101810280406127e0101810380406127a01018014804060056010180138040601e6))))
def a14 : List (Nat × Nat) := [(97,0x65d2e8071403e01d00d806402e012), (111,0x65c2e807141c20d006002c015e0ac054827011c08d042010407c03000f806c032016), (121,0x174038a0f007082a4142098048810407c030), (122,0x38a0cf05f02ec1600af05602a413809a046822010803a), (128,0x2e807141e00e1050826012204101f00c0036016), (130,0x65c06783141600af0548210074036), (137,0x32e033c18a0b005782b4074036), (152,0x4d816c03e01c00dc046016), (163,0x2e807141e00e1058828413009102080f806001b), (168,0x1970ba01c50a083c01580a802d015807803a01c00d806001d00a0048014006)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f50024c0c0c009307f90024c15140093088703ab4011e127a0047849f8011e0056004780228011e07e2004780598011e015e0047805c8011e067a004781998011e128a004781f98011e0856004782118011e0aa2004781b78011e06da004780008011e0a660047862e8011e0a5e004784a78011e0ed2004783b38011e080200478023801260796004981e78012607aa004980748012601ce0049853e8012615c2004980678012600de004980418012601920049835b8012610d20049840d8012601fe004982328012608d60049821a801260b3606f08023c14cc008f052f0023c1d9c008f07690023c253c008f0c5d0023c129c008f093f0023c00ac008f033d0023c10ac008f09450023c108c008f05510023c0dbc008f036d0023c0004008f015f0023c0324008f00470024c0d14009304310024c0384009300e50024c248c009307b70024c04ac00930cc90024c2ccc12d5004784a28011e0846004780008011e0856004780648011e0802004782538011e127e004780158011e004e004780228011e0092004781f88011e064a004780598011e015e0047805c8011e067a004781f98011e0aa2004782a78011e06a2004781b68011e008e00f18037803c6010600f1807f803c601e2010f82e88043e13ea010f82948043e1272010f81fd8043e07fa010f85b98043e0e26010f835e8043e0c22010f80b881d0a01e303470078c020c01e3006f0078c100401e304a70078c0c4c01e300030078c03c4021f05dd0087c1adc021f06b50087c1194021f032b0087c095c021f09730087c12b4021f03630087c097c021f07250087c0cbc021f01210087c064c021f06110087c1aec021f01710659403fe06d600ff8253803fe06de00ff81b6803fe124600ff853c803fe0f6e00ff82c1803fe08c600ff807e803fe114600ff81b2803fe038a00ff8631803fe1a0a00ff8160803fe0bfa0cc0807ec0da401fb01c3007ec2ca401fb0bcb007ec341401fb02e1040e4011e0846004780008011e0856004780648011e0056004780138011e008a00478023803f6009200fd81f8803f6016600fd8057803f6017200fd81f9803f60a9e00fd81b6803f60dae00fd8348803f610ea00fd8065803f6000600fd81a4803f613ea00fd853d803f60a5200fd849c803f608aa00fd81fd803f607fa00fd822f803f602c200fd866d803f6024600fd807e803fe0f9600ff83a1803fe1b7a00ff84bd803fe0a8e00ff82a9803fe0f1a0544807ec100401fb03f3007ec002c01fb0611007ec318401fb07db007ec021401fb0111007ec221c01fb0733007ec218c01fb00ff007ec03f4021f06890087c05bc021d016185db80586038a07b280afc14cc02bf052f00afc1da402bf076700afc100402bf002b00afc009c02bf004500afc0fc402bf00b300afc02bc02bf03f300afc10ac02bf042300afc0db402bf000100afc033c02bf00d500afc035c02bf0c7700afc1b5c02bf069100afc21d402bf00cb00afc000c02bf09f500afc054402bf0a7b00afc14a402bf012300afc160402bf093900afc118c02bf03fb00afc0ff402bf045900afc1af402bf061100afc32cc02bf042f00afc2a0410c1010180f38040606de010181b68040606620101811b804060226010184608040617e20101828b804060a2a010184b88040615fa01018138804061b5a01018620804060ef6010182ad804061726010180ec804060442010181408198201e702090079c154401e700150079c079c01e709450079c081c01e7093d0079c0fcc01e7042b0079c108c01e702050079c24fc01e7054f0079c07d401e7036f0079c0db401e7031d0079c000401e709590079c033401e700d10079c033c01e700d30079c035401e700dd0079c03cc0203010100afc1cac02bf050f00afc148c02bf073100afc1d1c02bf068b00afc0c8402bf001b00afc005c02bf031900afc10f402bf015900afc057c02c3023700b0c248402c308c100b0c0c5402c308e100b0c0d2402c3016100bac14dc02eb097100bac234402eb07cd00bac158402eb0b9500bac2fbc02eb0ba900bac0cfc02eb0aed00bac350402eb05fb00bac192402eb048900bac088c02eb0bab00bac2e4402eb027d00bac2e4c02eb067500bac27a402eb02e9033b405860662016182a7805860a1e0161800b805860036016181f9805860aa2016181b78058606da0161829980586022601618297805860c0a016183b3805861302016184c3805861a12016182d580586001a016184b2805860f2201618207805860fa60161836d81ada02bf000100afc034402bf042b00afc0fcc02bf068b00afc1d1c02bf073100afc0db402bf052300afc05fc02bf00dd00afc035402bf00cf00afc108c02bf0a2900afc14d402bf053100afc051c02bf052f00afc14cc02bf07cd00afc055402bf06db00afc15dc02bf0b7500afc24e402bf052900afc27d402bf05d100afc001c02bf096500afc1d5c02bf040f00afc00140d6d015986208056617fe095480aac28a402ab053500aac15fc02ab026500aac14bc02ab053300aac14dc02ab053b00aac16c402ab07b700aac0db402ab000100aac10ac02ab03f300aac1a2c02ab043d00aac1cc402ab042300aac23c402ab097100aac234402ab07cd00aac158402ab014b00aac2e5402ab0ba900aac1b6c02ab0ced00aac343402ab029300aac0d6c02ab06d500aac265c02ab053f00aac2c6402ab057300aac04bc02ab027700aac212402ab02cd05c84051e06da0147821e8051e01ae0147806a8051e0ed2014783b38051e000e014785228051e0ba2014784fa8051e0a520147849c8051e08aa014781ff8051e16e6014783898051e0e86014782178051e0b02014780d38051e16ee08608080c03cc020302090080c2514020304230080c0004020302070080c24f40203042b0080c0334020302050080c24fc0203054f0080c2564020300150080c0fcc020305510080c0dbc020300270080c00ac020300290080c051c0203010100aac006c02ab001900aac005c02ab00c300aac044c02a1) (ReplayFast.packedGroup 3 0x2db007fc0b84139900f1829b803c60a7600f182d8803c60aa200f18514803c60a6a00f18298803c606da00f18000803c60a7a00f184b8803c611a200f183e6803c611e200f182ab803c61a5600f181978349a01cb00450072c0db401cb0c770072c14dc01cb053b0072c00ac01cb00270072c0cf401cb03f30072c032c01cb0dbd0072c310401cb05470072c154c01cb09710072c234417a10083829b8020e0a76008380158020e004e008381f98020e0afe008383b38020e1b7e008386de8020e1882008382a38020e0aa6008384b88020e11a20bd08024c0fcc00930b190024c1e54009308470024c1e6c009309710024c2344009307cd0024c24e4009305470024c2ea4009305290024c34440093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4230024c0fcc009300010024c1a44009306d70024c0db400930c770024c035c009300d30024c03440093002b0024c009c009303f10024c02cc009300af0024c02e40093033d0024c15440093054f0024c28a4009305350024c14c4009300490041c048c01070083007fc039401ff0757007fc03c401ff05eb007fc1e6c01ff0547007fc154c01ff) (ReplayFast.packedGroup 0 0x24c0114009300cf0024c21d40093))))
def a15 : List (Nat × Nat) := [(35,0x65c2e807141e00e1068030015e0ac054027813809802080fc06001b), (36,0x32e974038a14107803841800bb05882bc1580a8047010407e03000f8074036019), (114,0x32e974038a118070833c0fc07801f80e005202000f8074036019), (120,0x6b032e871425811c078030017c0bb05b82c415e08e024010407403601800b403a014), (121,0xba01c50780384142098048810407c030), (126,0x1cfc1e00e106782f816e0af04081f80fa041), (128,0x5d00e2834019e0be05782b413409102d00e806c00a), (163,0xbf05d00e285041e00ac054017409803c01c00c003a014009003400c004), (170,0x6b02fc87142e011c08c03c01c20d006782ec15e08e02b013c0820360180074034019), (172,0x1ac4ba011e02b015009e03e010007c03a004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f849e801be0856006f84a2801be0846006f82a8801be0a9e006f81b6801be0002006f8037801c601a200718067801c601a6007180bf801c600a600718291801c600e20083809e8020e00360083808d8020e0d4e0083862082ffa00e3036d0038c000400e3042b0038c0fcc00e3068b0038c10f400e3079500aa401be0002006f80418032200a709450029c24f400a703f30029c034400a700cf0029c057c00a707310029c1fcc00a70d1d03e6400fe127e003f8059800fe015e003f805c800fe067a003f84a2800fe127a003f81f9800fe0856003f8211800fe0aa2003f82a7800fe06da003f8000800fe0a66003f862e800fe0a5e003f84a7800fe0ed2003f83b3800fe0802003f8091800fe0872003f809c800fe02be003f8064800fe02ba003f8029800fe0ff2003f8038800fe007e006f8028801be00de00858291802160d6a008585ff802160ba2008581f181a9a00a701390029c0d2c00a704a70029c0f4400a703cd0029c0c5c00a700070029c003400a700fb0029c1b9c00a7068d0029c014c010b07210042c1a9c010b032f0042c0c84010b08f30042c097c010b03670042c12b4010b04c50042c1c8c010b02570042c04b4010b012f0042c0844010b0cd10042c149c010b02f90042c1d040775007181b5801c60802007181f9801c6085600718211801c606da00718000801c60ff200718348801c6002e007182e8801c611a600718388801c607ae007182d8801c600e200858042805860f6e0161835b8058611860161807e8058602e2012880afc1d9c02bf094500afc24f402bf03f300afc0db402bf00d100afc033c02bf052300afc1cc402bf074700afc1a2c02bf014700afc005c02bf000305704048e094e012383b38048e0ed2012381f98048e0856012382118048e0aa2012382a78048e06a2012380008048e0246015f80648057e021e015f80af80586027a0161800d8058602c2016f8003805be001a016f8346805be00a606a680b0c0fcc02c3042b00b0c108c02c3036d00b0c000402c3043700b0c04f402c3001b00b0c057402c307f900b0c1a4402c3003f00b0c014402c3052300b0c2ffc0d4d015d81b58057613ea015d8294805761272015d861d8057601fa015d80ae80586026e0c3c80afc0dac02bf092300afc1edc02bf00fd00afc04dc02bf079b00afc057402bf03c500afc1d4402bf012b00afc33240ea5015d847e805761222012a809bc151c026f0545009bc0b04026f02db063d4002e0e62000b8005804de02ba013780428230a02530d050094c216c025308490094c0b0418f5012383b48048e0ece012382008048e07e6012381b68048e01a2012380678048e01aa012382918048e0e62012383458048e025201238091804de0db60137800281ada0247036d0091c048c0f95012981f9804a601a201298345804a60e8e01298398804a606da01298291804a601a601298067804a6086e0129809e804a60036012980a3804a61a2a06a68091c10f40247017f0091c033c024704010091c29e4024705810091c11b4024704630091c1f4c0247042f0091c1e7c024707bd0091c04a4024701370091c265c024706c50091c2a2c0b6d011182118044600020111836d80446000a0aa48080c24fc020300b30080c02bc020300b90080c0cf4020301e70080c28a40203036f0080c08ec020308c10080c0414020300ff0080c33dc02030bc70080c0444020305170080c0c5c020309fd0080c188c0c950047819e8011e03ce004785148011e06de0047811b8011e0226004784608011e17de004782748011e12e2004782528011e09de004782f58011e14e6004783cd8011e19ee004782a38011e01fe0047816d8011e19c60047866882882008b093f0022c02cc008b00af0022c02e4008b033d0022c1544008b01e70022c2514008b04230022c24f4008b054f0022c28a4008b036f0022c0004008b03250022c009c008b002b0022c0404008b00450023c2304008f00470091c044402470cf70091c15dc02470bc90091c2bec024700ff0091c14bc024704e70091c13a4024703530091c1454024709710091c1d9c024705eb0091c1fdc0247080f0091c31040247010f0091c0f1c024708190091c032c02470177054e40446178e0111828b804460a2a011184b8804461b5a011182f5804461882011183cd804460ab6011182a380446045209c6807fc36d415f50047849f8011e0166004780578011e0aa2004781b78011e020a00468022c1544008b033d0022c24fc008b00af0022c02cc008b03250022c24f4008b00270022c00ac008b01010022c02e4008b01e70022c2514008b03f30022c10ac008b04230022c28a4008b00010022c08ec008b00470022c011401ff00c9007fc020c01ff0cf7007fc15dc01ff052f007fc1da401ff0767007fc043c01ff08e9007f4043e1666080e807fc0dac01ff00ff0087c0d1c021f05370087c14ec021f05b10087c1edc021f00fd0087c108c021f00010087c14f4021f09710087c2344021f0b950087c2ea4021f0cf90087c2e4c021f03b70087c216c021f05470087c318c021f02b70087c36f4021f06710087c01bc021f02b10087c29fc0aad00ff858c803fe0f2a00ff83cd803fe12e200ff8468803fe0a8e00ff85ca803fe17520cf88041c0dac010705510041c0394010708e90041c020c01ff0347002440396000200e582f580396101e00e583cd8039612f600e582a3803960a8a00e581608039605b60c7a8041c0dac010705370041c14ec010705b10041c1edc010709710041c23440107014b0041c2ea401070d110041c2e4c01070b250041c2f2c010704fb03a4401261632004983ca801260f36004984b88012611a2004982a38012617520d108022c14dc008b053b0022c00ac008b00450024c02bc009300b90024c0fcc009304230024c154400930a290024c0004009300cf0024c035c009306d70024c21d4009300490041c15dc0107052f0041c1da4010707670041c032c010700e50041c3104010707890041c1f34010709970041c05741521) (ReplayFast.packedGroup 3 0xd690038c0edc00e303b50038c151c00e30c630038c240400e3000b0038c1e6c00e30d610038c1f3400e30b190038c053c00e301210038c03b41195006f829b801be0a76006f82d8801be0f6e006f84a2801be127a006f81f9801be0856006f8211801be0aa2006f82a7801be0002006f8037801c60696007180388020e0192008381b58020e01ca008384b88020e11a2008380a58020e1752008386888020e164a008381d58020e075e008385e58020e0766008385f18020e001605608038c10cc00e309450038c24f400e303f30038c10ac00e304230038c000400e300d10038c033c00e3017f0038c014c00e3068b0038c055400e3012f0038c17ac00e3079b0038c151c00e305450038c0c0c026d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42b000ac0fcc002b0015001fc079c007f00f3001fc0cf4007f00b9001fc02bc007f00b3001fc0114007f0047001fc0404007f003f0037c14dc00df053b0037c16c400df07b70037c01bc00e30cf70038c15dc00e3052f0038c1da400e307670038c014c00e300c90038c0dac00e300fd0038c043c00e309710038c234400e30b950038c2ea400e3) (ReplayFast.packedGroup 1 0x2b0209000ac1544002b054f000ac07d4002b0205000ac081c002b0a29000ac0004002b093f000ac2514002b093d000ac108c002b))))
def a16 : List (Nat × Nat) := [(5,0xe204d01e00c005a0290100074034014), (10,0x5d00e283c01c20a104c0244082030), (34,0x174038a0f007083401800af04f027013009102080fc06001b), (35,0x1c5068033c15e0ad04f02440fc04f02080fc074036), (36,0x197438a100070833c17c0bb03f01680ac054), (41,0x32e97e0ba01c50a083c01580a804e0260078038018008003e01a), (127,0x67831417c0b705802bc152084), (128,0x2e807141a00cf05782b015209e04e024408203f), (135,0x1ac438a0f00600204082029), (136,0x2300c0040012408a04101680a4032014), (148,0x1cfc2000f0070833c17c0bb05781f80f8070), (155,0x76b080038419e0be05d82bc0fc07c), (175,0x2fc174038a14107802b015009c04c00f0070030010007c034012)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x989004ac0c54012b01eb004ac27f4012b089f004ac2384012b0661004ac0f8c012b0445004ac0a14012b0dad03c740216084600858000802160856008580668021601b600858297802160a6600858514802160a6a008581b6802160afe00858204802161a26008582e88021611f2008581ea80216180208e08037c28a400df05350037c14c400df052d0037c108c00df00010037c10ac00df00cd0037c036400df05b50037c24cc00df05290037c0fc400df09f50037c034400df049d0037c090400df052f0037c14cc00df05370037c154400df054f0037c0dbc00df036d0037c03bc00df07170037c15fc00df09fd0037c01bc010b031b0042c2314010b064b0042c2644010b08f90042c0f5c010b03d50042c038c010b01e30042c17ac010b096d0042c227c010b08e10042c0e5c010b079b0042c0084010b044d0042c2994010b03490042c238c010b0515004a401be06de006f8120801be093a006f838b801be13fa006f8260801be0c0a006f8192801be0d2a006f8360801be00de008581978021607da008581958021600d2008583f78021610da008584d0802160ba2008585738021609ea008586d680216058a0b908041c153c0107052f0041c14cc010700710041c0d4401070a290041c14d4010705310041c14b40107036f0041c0db4010700010041c004c010700830042c2144010b04230042c0324010b0085004cc15dc01330427004cc256401330957004cc033401330937004cc034c013300d9004cc15bc013306a3004cc1a5c01330695004cc1b04013309f5004cc0f8c0133007b004cc1744013308f9004cc039c119d00858211802160a9e0085800980216048200858297802160a66008580388021614520085829a8021606de008581b68021600020085807780216010a009982bf80266081a0099820c802660e560099800c80266155e009984548026601a6009980288026601160099804f8026618ee0099804c803b60a2200ed8360803b6088600ed8233803b6031e00ed86b1803b60d8a00ed80c581bda019304230064c153c019300130064c1274019302410064c14bc019305330064c01c401930a290064c14d4019305310064c14b4019300010064c0fc4019300c90076c15dc01db04270076c00c401db00350076c255c01db00cd0076c24dc01db00cf0076c034c01db00d90076c036c01db017f0076c15bc01db08350076c1a5401db06c10076c27d401db0b190076c0cbc01db032b0076c1e6c01db09970076c039401db057f0076c12ec01db0b210076c18b401db07e50076c2b9401db03570076c132401db035b0076c1b5401db01c302a24039606da00e58000803961a2600e586e381742019303250064c153c019300130064c1274019302410064c0cb40193052f0064c14cc019300710064c28a4019305350064c0dbc0193036d0064c0c74019300010064c1814019300ef0064c1304019307170064c15fc019309fd0064c02a4019305110064c02e4019300b30064c1a540193006f0064c0cbc019302f90064c0bc4019309a103a6402ce084600b38000802ce019a00b3820c802ce081a00b38288802ce1ac600b3800c802ce002600b38044802ce011600b38050802ce1b8e00b3857f802ce130600b38442802ce106a00b38292802ce013200b381ef802ce0d9600b38035802ce031e00b380c481bda015303f10054c004c015300cf0054c034c015300d90054c371c015309790054c26c4015306950054c1b04015301390054c0fb4015300690054c16240de9008382a78020e00260083824e8020e0482008382978020e0a66008380388020e0aa2008385148020e0a6a008381b68020e0002008382158020e010600a98042802a60aee00a98057802a60a2200a98066802a6121e00a9819c802a6081600a9820a802a6084a00a982bf802a6161200a98590802a6017200a98059802a6027200a983c8802a6124e00a9805480326089600a4805cc358c0173036b005cc14dc0173053b005cc16c4017307b7005cc151c01730bcb005cc318c0173079b005cc290c017304fb005cc274c017305eb0486402ce06d600b38120802ce0a6e00b3829d802ce0b6200b383db802ce06de00b38160802ce0bfa00b38059802e60bd600b9858c802e612e200b98478802e6068e00b985cc802e613ee00b985c9802e612fa00b98325802e605de00b980e9802e60bbe00b985f682ca20167036b0059c12740167079b0059c265c016705530059c070c0167086b0059c1fa4016705450059c2974172100af8009802be01a200af8069802be01b200af806e802be0a4600af84bf802be122a00af8351802be0d2e00af83c8802be0d2a00af8360802be027a00af81f1802be00f60aee8042c153c010b00130042c1274010b02410042c14bc010b05330042c01c4010b05510042c28a4010b05350042c0dbc010b00010042c03bc010b07170042c15fc010b09fd0042c243c010b00d30042c0364010b017f0042c1a8c010b06950042c1b04010b01030042c04e4010b013d0042c0cbc010b032b0042c2c64010b07ef0042c2b9c010b09970042c0d6c010b0357034f4020e0856008382a78020e00260083824e8020e0482008382978020e0a66008382a88020e14520083829a8020e0a62008382968020e06de008381b68020e0002008381928020e07e2008380138020e0056008380148020e0aee008380778020e09820083838b8020e0afe008384fe8020e083e008384878020e12ae008380678020e01a60083806c8020e01b60083849b8020e0d2a008380378020e0d820083801f8020e065e008381958020e0ada008383f78020e10da008384d08020e0d0a008385738020e13ea0083827a8020e0ab6008385c88020e058a0dac8038c05a400e3016b0038c059c1599006f8260801be0d2a006f8360801be065e006f8195801be04b6006f825481c3a007f0013001fc20d4007f03f3001fc2214007f0019001fc25e4007f0aff001fc371c007f043b001fc041c007f0091001fc1b04007f046f001fc0f7c0b31) (ReplayFast.packedGroup 3 0x241004cc1c5c013308cd004cc27f40133032f004cc192c0133031b034a4025614520095829a802560a620095829680256040a009581048025608460095800080256040e00958429802560856009580668025601b2009582da8025612660095829480256048200958297802560a66009582a78025603ea009581b78025606da009581928025607e2009584fa8025600de009582bb80256005e0095801680256010a009583078025609760095859080256012a009984628026611f2009981ea8026601ce0099844f8026611c20099822281e52012b0423004ac0004012b042b004ac0334012b00d9004ac16d4012b0241004ac0dbc012b0695004ac1b04012b032f004ac0cac012b0ae5004ac1c3c012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1003dc10ac00f700cd003dc036400f705b5003dc1a5400f706c1003dc01ec01db032b0076c1c3c01db03150076c227c01db08e10076c0f8c01db044503c74032601a200c9800080326085600c983a38032606da00c982918032601ba00c9806d80326084600c98204803261a2600c984b2803260b5600c98505803260fe6011a804cc12740133) (ReplayFast.packedGroup 0 0x3dc108c00f7))))
def a17 : List (Nat × Nat) := [(31,0x13609704782300cf05b016809e04501f00e006e030017808804001f00e806402400a), (55,0x2fc87141c20d006002ec15a0a904f02440dc04101f00c005e01e00e806c032014), (56,0xcba1c507801bc09e02f), (61,0xc005c02b4152091037010407c03b01b00c005e01e00e806401c004), (65,0x2fc87141e00e1068030015a0a904e026012204101f00c005e01f), (66,0xbf25540e2830016c05a02080f8076030017807403200a), (74,0x2fc87141c20ad054828412206e02080f806002f00f006c032014), (76,0x97034018a0bb05682a412208c03700f806002f), (84,0x28206e027811407c03a01b80c005e02000f8070036019), (87,0x2820ba037013c08a03e01e00ec06002f010007c03a01a), (89,0x50025e0c005b013c08a04101f00dc06002f014007c032010), (92,0xcba1c507f03c01c20ad0548244102041), (100,0x65d2bf07142820ba026010407c03b01b80bc05802200e8068032010), (114,0x155038a13608c0104076037017807c03200a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758102801d6040e00758514801d60a6a00758298801d60a5a007581b7801d606da0075818e801d600020075803d801d60af600758661801d601da0075801f801d610a200758429801d6084600758009801d6019a007584ac801d612ae00758069801d601b20075849b801d60d460075834b801d60d2a00758360801d60ade007581f1801d600ea00ab84fa802ae0ba200ab847c802ae01ce08ce801fc03b4007f054f001fc14bc007f0533001fc01c4007f0a29001fc14d4007f0531001fc14b4007f0001001fc00fc015708570055c2714015704230055c0334015700d10055c0364015707110055c1a34015705b50055c001c015709330055c14a4015700730055c27d4015708c50055c17440157006b0360401ce07de007383f98046a007f054f001fc14bc007f0533001fc01c4007f0551001fc0d44007f0a29001fc14d4007f0001001fc004c007f003f0039c144400e700cd0039c243c00e703390039c102c00e704250039c15fc00e700e10039c15dc00e700730055c029c015700ab034a403861ac600e181b5803860a6e00e1829d803860b6200e183db80386171600e181b780386024e00e18133803860aaa00e185e58038618ce00e186af803860f0600e1827d80386098a00e185cb8038605c60ce8801fc153c007f0013001fc0cb4007f052f001fc14cc007f0071001fc28a4007f0001001fc034c007f00d9001fc1a8c007f0915001fc1a54007f0139001fc01cc007f0075001fc00fc01c305770070c12ec01c100ed82a7803b60a5e00ed8299803b600e200ed8514803b60a6a00ed8298803b60a5a00ed8000803b601da00f382bb803ce00e600f38079803ee10a200fb8429803ee084600fb8009803ee019a00fb806c81a5201e703f10079c000401e700290079c215c01e709c50079c108c01e700cd0079c036401e70d170079c16d401e709f50079c24cc0a5100ed81f8803b6064a00ed82a7803b60a5e00ed8299803b600e200ed8514803b60a6a00ed8298803b60a5a00ed81b7803b606da00ed8000803b60c0a00ed8076803ce10a200f38429803ce084600f38009803ce019a00f384ab803ce01a600f3806b803ce01b200f38054803ce126e00f3834a803ce0d8200f382bf803ce0ade00f38197803ce00ee00f3803a803ce094e00f3825d803ce13ea00f38079803ee0ba200fb847c803ee145a00fb8074803ee103600fb82f5803ee0fee00fb8407803ee0ad200fb80ad803ee0f3600fb82ae803ee0a8a00fb8179803ee098a025a8079c005c01e700950079c11440d4900ed8302803b607e200ed82a7803b60a5e00ed8299803b600e200ed81a8803b6145200ed829a803b60a6200ed8296803b606de00ed81b6803b6000200ed8076803ce10ae00f384e2803ce084600f38066803ce01a200f3806b803ce01b200f382da803ce126600f38294803ce13ea00f38079803ee001e00fb8462803ee132200fb847c803ee07ae00fb8073803ee103600fb8407803ee19e600fb84b6803ee02b600fb809a803ee089a05b68079c000401e704230079c033401e700d90079c035c01e700d10079c153c01e700710079c0dbc01e7036d0079c1a5401e706c10079c01d401e7006b0079c174401e709910079c23e401e703d70079c039c01e7081b0079c203c01e70cf30079c25b401e7015b0079c04d401e7044d02db401ae07be006b81f18227a00d3036f0034c0db400d306950034c1b0400d300770034c01d400d300690035c01ac01e705d10079c23e401e700e90402403b607e200ed8196803b60a9e00ed8297803b60a6600ed8038803b60a6e00ed829d803b60b6200ed83db803b60aa200ed81a8803b606de00ed8000803b6004e00ed8015803b6007e00ed825d803b601c200ed8288803b6019a00ed81b5803b61ac600ed8093803b6084a00ed8133803b614be00ed85e5803b618ce00ed86af803b60f0600ed827d803b6098a00ed85cb803b605c60ce88070c153c01c3052f0070c14cc01c300710070c00fc01c304a70070c183c01c300130070c181401c30a290070c14d401c305310070c14b401c3036f0070c0db401c300010070c034401c300d30070c035c01c300d90070c06ec01c305b50070c1a5401c306c10070c24dc01c300770070c0cac01c300830070c15b401c309f50070c025401c305d10070c264401c308f90070c0fdc01c303d70070c03a401c300e70070c206c01c305eb0070c203c01c3096d0070c201401c308cf0070c056c01c3079b0070c119c01c306a50070c16dc01c303210070c069401c302570070c1bf401c302670070c1b340a8d0095819580256094e00958307802560a5e00958299802560626009581f1802560d4a0095809f80256027a0095858c802560f36009582a38025604ce009586078025616e205dc8041c153c0107036f0041c0db4010700010041c20d401070083004ac025401c308f90070c039c12a9009581b78025606da009582c3802560b16009583778025608ae009582cc80256087600958070802560d9608e08041c005c010703df044f400fe0a9e003f8009800fe0a5e003f8299800fe0aa2003f8514800fe0a6a003f8298800fe0a5a003f81b7800fe06da003f8000800fe0afe003f820f800fe121e003f84ab800fe019e003f8069800fe01b2003f806d800fe126e003f834a800fe0d82003f801f8020e0ada0083803b8020e00d2008380358020e13ea008382e88020e11f2008380748201200f70209003dc153c00f70015003dc14ac00f7052f003dc14cc00f70071003dc07d400f70205003dc081c00f70a29003dc14d400f70531003dc14b400f7036f003dc0db400f7031d003dc000400f70331003dc090400f70083003dc215c00f70853003dc271400f70423003dc10ac00f700cd003dc034400f700cf003dc036400f705b5003dc24cc00f70529003dc025400f70523003dc1d1c00f70731003dc0c6400f70099003dc15dc00f700c9003dc15fc00f704bb003dc01ec01db031b0076c2a6c01db0a9f0076c1e1401db05ab0076c0c540f69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x579001dc036400770acf001dc16d4007700d7001dc034c0077042b001dc0c9400770d07001dc14dc0077053b001dc0db400770013001dc009c0077002b001dc00a40077082b001dc2744007709cf001dc15dc0077057f001dc0cbc007704a7001dc02ac007704c5001dc13040077057b001dc272400770077001dc2b3400770a69001dc206c007708c3001dc29ec0077003b0070c160401c3046d0070c118c182d00ab8253802ae000200ab812d802ae04be00ab81b3802ae04ce00ab803d802ae0a8e00ab83cd802ae0bd600ab858c802ae11f200ab841a802ae128205d0803dc000400f70d63003dc04fc0dc100758104801d60a9e0075800a801d60a5600758297801d60a6600758038801d603ea) (ReplayFast.packedGroup 2 0xde0a9e00378295800de14520037829a800de0afa00378298800de0af200378567800de0856003781b6800de0002003784e8800de0d82003781f6800de0fc2003783fc800de0ba20037844f800de11c2003781eb800de088a00378679800de006e06f8801dc14ac0077052f001dc14cc00770071001dc28a400770535001dc14c40077))))
def a18 : List (Nat × Nat) := [(27,0x1744aa81c509704701800ae05401b808203e01d00c003c01d00d806402800e), (29,0xba21c50a083c0150098027810407c030017807c03a01b), (31,0xbf21c507803841a00c0054827813809802080f807803001780b403a010), (52,0x1974aa81c509701b807c03701800bc05a00e), (53,0x60010407c0300138074032007), (57,0xcba1c50a080f007002000e8068032013), (58,0x7141e00e1054828413009102080f806002f), (61,0xfe07a037013c08203e01e00e006001f), (65,0x197438a11e060016808203e01b00c0050027011007c03a019009004001c00a), (74,0x6362fc871423c0bb05c02dc13c09802d013c07c027010007c01c007), (85,0xcba1c508f02f01760b7055026813006e02d013c08203e01e00e807003000f8038014006), (118,0xbf21c507803841a00c0054827813809802080f807803001780b4036010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b829a8022e0a62008b82968022e06de008b82a88022e0476008b803b8022e083e008b806d8022e0112008b849b8022e01a6008b80f38022e0a9e008b81b68022e0002008b803a8022e0ada008b84fa8022e00fe008b847c8022e01ce008b84678022e12aa008b801281a92011304590044c11740113045f0044c1fd4011301310044c009419bd007f82a8801fe0a9e007f82e8801fe0ab6007f8011801fe0452007f8352801fe027e007f809e801fe1632007f83cd801fe0a8e007f81348271a00eb00d3003ac107c00eb054f003ac000400eb0835003ac01d400ff079b058c401de04ca00fe803ac034c00eb00cf003ac154400eb054f003ac0db400eb0001003ac220c00eb0019003ac04fc00eb0c77003ac151c00eb08cf003ac09a400eb02db003ac25c417590013800a8004e0a56001382978004e0a660013829b8004e0a76001381048004e0aa2001382a78004e040a001381038004e14520013829a8004e0a62001382968004e0002001382be8004e00ea001386838004e0af2001380198004e0076001384288004e10a600138009801de00920077819d801de083200778216801de084e007782bb801de00a20077806c801de011600778288801de0e5600778351801de06d600778087801de0afe00778474801de12e200778468801de015a0cae8028c14bc00a30a290028c15dc00a3054f0028c004c00a305330028c01c400a305370028c14ec00a305510028c14d400a300010028c20ac00a309d10028c273c00a3057f0028c0cbc00a300770028c034c00a30051003fc144400ff036b003fc358c00ff010f003fc23e400ff0903003fc25c400ff08d1003fc02b400ff094b003fc151c00ff00e3003fc01fc0f4d00778253801de002600778351801de10fe0077841a801de02720077858c801de0f36007782a3801de0a8a00778133801de05e2025c8024c153c009300130024c14bc009305330024c01c4009305510024c28a4009305350024c0dbc009300010024c0334009300d30024c0364009300dd0024c1cac009306a30024c1a5c0093087f0024c20d4009306c10024c15fc0093034f0024c040c009301390024c0c840093032b0024c2c640093079b0024c265c009305470024c22ac009305530024c12fc009303070024c333c009308c90024c0b8400930b990024c02b4009302530024c25f4009305770024c0cdc009303670052400ee1452003b829a800ee0a62003b8683800ee0a9e003b8297800ee0a66003b8038800ee0a5a003b81b6800ee0002003b8215800ee019a003b8068800ee01b2003b8291800ee0b6a003b8567800ee006e003b842b800ee1266003b8039800ee0e8e003b8294800ee13ea003b8462800ee0ba2003b81f482742006f00d9001bc034c006f042b001bc153c006f052f001bc14cc006f0071001bc1544006f0a29001bc14d4006f036f001bc0db4006f0001001bc004c006f06a3001bc21fc006f082b001bc040c006f0139001bc04f4006f057f001bc2c64006f079b001bc265c006f0547001bc22ac006f0553001bc12fc006f0307001bc333c006f08c9001bc02b4006f00af02bb400ce14520033829a800ce0a62003382bc800ce1a0e003382a7800ce0a5600338297800ce0a66003382be800ce00e2003382a8800ce06a200338296800ce0002003381f8800ce006e00338428800ce0bc600338429800ce00260033801d800ce06760033820c800ce085a00338213800ce1986003382bb800ce00ee00338288800ce06d6003386b1800ce021e00338474800ce11f2003384b8800ce11a2003385d4800ce01c200338044800ce011600338050800ce106a00338079800ce01c600338019801261632004984a180126009200fb84cb803ee0a8a00fb82a3803ee04c600fb80e2803ee173200fb85ed8154a01e705310079c14b401e709f50079c252c01e7056f0079c02b401e709370079c15fc01e703fb02924038e0ff200e382e88038e002e06908070c0fc401c305b50070c2b3c01c309d10070c24dc01c303ed0070c15bc01c309f502e8401de0a5e00778514801de0aee007782a7801de0026007781f8801de064a00778299801de00e20077829a801de0a6200778296801de06de007781b6801de000200778067801de01a60077806c801de037600778054801de0b6a00778567801de13a2007782bf801de126e00778197801de07da00778253801de0ade0077812f801de13ea00778133801de0ff2007782e8801de0d260077847c801de01ce007782f5801de021e007783cd801de18fe0546801dc153c00770013001dc0fc40077052f001dc14cc00770071001dc154400770a29001dc14d400770531001dc14b40077036f001dc0db400770001001dc033400770957001dc033c007700d3001dc0354007700d9001dc06ec00770937001dc2b3c0077082b001dc2744007709cf001dc15bc0077057f001dc0fb4007709f5001dc1fe4007705d1001dc3424007708f9001dc28b4007703db001dc0f64007700e7001dc17ac0077080f001dc043c00770805001dc1adc00770693001dc1e6c00770c7f001dc20b40077014d001dc154c00770547001dc15dc007704bf001dc0c1c007708c9001dc099c17a1003781f8800de14520037829a800de0a62003782bc800de1a0e003782a7800de0a5600378297800de0a66003782be800de00e200378296800de06de003781b6800de000200378215800de019a00378068800de01b2003782da800de159e0037801d800de10ae003784e2800de126600378294800de13ea00378007800de005e00378016800de0ff2003782e8800de113e00378470800de11f200378071800de01ce00378222800de11c60037849583292001f042b0007c0fc4001f0a290007c14d4001f05310007c15e4001f052b0007c15f4001f052f0007c14cc001f054f0007c0dbc001f036d0007c0004001f00370007c003c00ef08c5003bc1fe400ef08f9003bc0f5c00ef00e7003bc227c00ef08e1003bc24ac00ef0cf3003bc25b400ef0445003bc11340b25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x17f0045c036c0117023b0045c1544011701e70045c14bc011705330045c14dc0117053b0045c28a4011705350045c14c40117052d0045c0dbc011700770045c15fc0117041f0045c1cac0117008b006cc239c01b3010b006cc003401b30bff006cc382c01b30a05006cc15b401b30937006cc115401b3045d006cc1fd401b30089006cc23a401b30971006cc2e5401b30bc7006cc148401b30269006cc08c401b3020d006cc083c01b30385006cc27bc01b30b91006cc358c01b30897006cc385c01b30283006cc1a6401b3035b04d24022e0a9e008b80008022e01a6008b82878022e004a008b81f78022e0aa2008b83518022e027e008b809c8022e011600d9858c80366062e00d983cd8036613de00d982a380366041a091e8021c10ac0087023b0021c14bc008705330021c154400870a290021c14d40087036f0021c0004008700290021c15dc008700770021c15fc0087090f0008c107c0023036f0008c15440023023b0008c01dc0023002b0008c009c002303f10008c0cb40023054f0008c28a4002305350008c14c40023052d0008c0db40023031d0008c0004002300cf0008c036c002301bb0008c0224002309370008c022c0023010b0008c0424002300430008c004401b300a1006cc15b401b309f5006cc2ffc01b308f9006cc17ac01b3079b006cc029401b30cb5006cc358c0a8d00a5811d8029604d200a5848f80296138e00a5810680296045205588050c371c01430587041e4022e1452) (ReplayFast.packedGroup 1 0x11700430045c153c011700010045c034c0117050f0045c10ac0117036d0045c0344011705230045c06ec0117))))
def a19 : List (Nat × Nat) := [(7,0xba25540e284b82380c005702a00dc04101f00e806001e00e806c032014), (8,0x32e87142820c005d82bc152098048821008203e01b807c03a01b), (9,0x38a0f007082b8142098048810407c030), (25,0xba21c507803841800ae054027813809802080f806001b), (27,0x17e438a14107803841800a802080f806002f014807c03a01a), (29,0x17e438a0f0070830015009e04c010407c03001780a403a01a), (33,0xbf21c506002bc152098048821008203e018007c03a01b), (36,0x2fc87141e00e106002a008203e01e00e006002f014807c034019), (40,0x2fc871425c0f006002f013807c02080f807403801800bc05201f00e0068032014), (58,0x65d0e285041800bb05802bc15208e042016808203e01b807c03200e), (59,0x6783141760b705802bc152084), (63,0xcba5540e284781800bb05802bc12208402d00f806e02000f8038014004), (68,0xcba1c509b02d80b403e01c00dc04601f), (69,0x2fc87142820f006002ec15e0a904c024410804101f00c003e01d), (80,0x46008a03801b80a004402000f80740320160090040014006), (82,0x55407f833c1760af0548244014006), (112,0x5d209702700dc04f01f00c005e02900e006c01c004), (113,0xaa811801c00a404001f00c8050014004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa580748029601ce00a58052804960bd60125840780496119e012585fc804960372012583cd80496196a012586b18151a0243060f0090c154402430a290090c14d4024305310090c14b4024300010090c346c024309f50090c25c40243056f0090c2f1c024309370090c09a40243038d0090c04c402430d630090c036c0a21008b82118022e0476008b82a88022e03ce008b82a78022e1452008b829a8022e0a62008b80008022e17fe008b82ad8022e00ea008b80668022e1986008b824e81c5a00eb00d3003ac01d40117045104414007e06de001f82a88007e03ce001f811d8007e1182001f82958007e0a5e001f82998007e1452001f829a8007e0a62001f82968007e06da001f80008007e0856001f80458007e10ae001f84e28007e0846001f80668007e01a2001f80678007e01ba001f80908007e00e6001f82918007e0d16001f83988007e0d1a001f818c8007e0f0a001f818a8007e03a6001f84fe8007e113e001f84708007e062e001f82228007e024a001f84998007e1656001f82948007e0afe001f84fa8007e1b6a001f81058007e00ee001f800f804b6172a012d82bb804b60da2012d8324804b6065e051c8092c14dc024b053b0092c16c4024b04590092c1174024b045f0092c1fd4024b0c930092c1ee4024b03930092c0e44024b0cdf0092c2344024b01250096c0d2c025b012f0096c2ea4025b0a570096c2f8c141901218514804860a6a01218298804860a5a012181b7804860aa2012180f380486047601218460804860116012184e28048610ae01218295804860a5e012182998048606da012181f8804860242012d82bb804b6005e012d8016804b60042012d82bf804b60976012d807f804b604d6012d8085804b6003e012d847c804b607aa012d8073804b60f2a012d844f804b6088a08e08085c10ac021700010085c108c021700cd0085c06ec0217017f0085c033c021705370085c14ec021705b10085c153c02170a290085c14d4021705310085c14b402170a550085c27d4021709490085c14a402170d630085c1e64021701650085c24cc021703f90085c0ffc021704590085c1174021707f50085c1ee4021708ad0085c337c021709010085c04ec0217069b0085c269c021703570085c0634021703630085c111c02170aad052b4007e0aa2001f80f38007e1452001f829a8007e0a56001f82bf8007e0416001f811d8007e06de001f86da8007e172a001f83248007e065e001f807f8007e04d6001f82158007e0002001f82118007e019a001f80bf8007e01ae001f80678007e01a2001f82978007e0a66001f829b8007e0a76001f82d88007e0f6e001f82a78007e0a62001f81b68007e0ba2001f82ad8007e11ca001f85e68007e091a001f81158007e0876001f82bd8007e0f0a001f85c88007e1a56001f818a8007e03a6001f85138007e113e001f86318007e169a001f800f8042e15d6010b83ca8042e1172010b84808042e1a3207cc8010c00b40043002f0010c0fc40043042b0010c0004004304230010c0334004300db0010c28a4004305350010c14c40043052d0010c183c0043010b0010c048c004305d10010c27d4004305290010c24cc004304590010c11740043045f0010c1fd4004301310010c008419bd012382158048e0002012382118048e019a0123806d8048e003a012380358226a0243042b0090c000402430a290090c14d4024305310090c14b4024308570090c108c024300cd0090c036c024309c50090c0dbc024305510090c079c0243023b0090c23040243052f0090c14cc0243054f0090c1814024300770090c15fc024301090090c042c024300f30090c0f44024303170090c149c024309fd0090c0834024305210090c2b9c024304ed05ca4042e0856010b80008042e0846010b80668042e01a2010b81b78042e06da010b847c8042e07ae010b81ea8042e01ce010b84b68042e113e010b82268042e004207948084c0fc4021304230084c14dc0213053b0084c28a4021305350084c14c40213052d0084c000402130a550084c27d4021305290084c24cc021304550084c11640213045d0084c117c021307f50084c04c4021309710084c008402130bc70084c337c021302690084c1144021304530084c0e54021308b9007dc358c0dc100f381f8803ce085600f38000803ce145200f3829a803ce0a6200f38296803ce10ae00f38211803ce019a00f3806d803ce019e00f38068803ce138a00f381b6803ce192600f382e8803ce165600f3800e803ce00d600f38472803ce062a00f3863b803ce120e00f38325803ce08de00f38221803ce063200f384b6803ce19e600f382268164a0117042b0045c08ec011705510045c079c0117052b0045c14bc011705330045c14dc0117053b0045c16c4011707b70045c28a4011705350045c14c40117036f0045c0004011700430045c022c01e705110079c033401e7090f0079c358c01e703390079c108c01e70b6f0079c15fc01e70d030079c03fc01e700770079c2e5401e7026b0079c15dc01e706490079c250401e700b90079c318c01e7032f0079c15ec01e70a270079c220401e70abb0079c2e4401e700070079c08ac0ab5008b80218022e0856008b811d8022e0aa2008b80f38022e0a5e008b82a78022e1452008b829a8022e0a62008b82968022e06de008b81b68022e0002008b80688022e01a6008b806e8022e0a46008b82878022e07de008b8045803ce0aee00f385ba803ce12fe00f3849b803ce01b200f38351803ce001a00f381f0803ce17fe00f384fa803ce0ada00f381f9803ce0e5600f3800d803ce0afe00f38577803ce1b6a00f38105803ce0da200f385ca803ce0c9200f381978147201b3052f006cc28a401b30577006cc153c01b30001006cc143c01b303ef006cc14cc01b30537006cc14ec01b30551006cc14d401b308cf006cc32bc01b30971006cc0b6c01b30bad006cc09ac01b3057f006cc102401b3072b006cc008c01b300a7006cc15b401b3032f006cc27d401b30649006cc08340a4d) (ReplayFast.packedGroup 4 0xa5829b802960a7600a582a8802960a9e00a58514802960a6a00a58298802960a5a00a581b780296000200a5868d8029614a600a584fa80296129600a5847480296120600a5846880296120200a586b1802960f3200a580b280296027e00a5865b80296116600a584ae802960e3e00a585d4802960ac600a5834d80296174200a582dd8029606ce00a5842a8029606ae00a583a7802960ace00a585cb80296143600a581408196201170bff0045c1744011700170045c31dc01170caf0413401d607e200758211801d60a660075829b801d60a76007582a8801d60a9e00758514801d60a6a00758298801d60a5a007581b6801d6000200758307801d600320075803a8022e0aee008b82138022e006a008b80668022e019e008b80698022e01b6008b80bf8022e1b8e008b863b8022e1136008b80988022e1112008b849b8022e08de008b82338022e0ade008b84fa8022e17fe008b85608022e104e008b841a8022e020e008b809f8022e1232008b86e48022e19be008b82cb8022e132e008b86d081bda00eb0019003ac0fc400eb0423003ac08ec00eb0551003ac079c00eb054f003ac28a400eb0535003ac14c400eb0001003ac048400eb008b003ac0f4400eb03cd003ac003400eb0527003ac01d4014b020d0052c1444014b00cd0052c247c014b00b906614022e0aa2008b82a78022e06de008b81b68022e0002008b804580296079600a5847c802961b8e))
def a20 : List (Nat × Nat) := [(15,0x2e887141e00e1068030015e0a904f027013009102080f806001d), (16,0xcba1c5060027808203e01d80dc06001e00e806c032014), (58,0xc6a1c507803841800af054827012208402080f806e03000f8070036019), (69,0xd5e55408f04601fc04f02280ec07002000f8064014004), (82,0x32e955438a17e0b803f81e00e106002dc1600a904e026812208402d010407c03b018007c038012), (108,0x5f92d4071427411e06002e81600af054826011c08402f815008203e01e007c034004), (121,0x5540e283401800b60580278138098048823808203e01d00dc06001e00e806c014004), (125,0xfe07a037017808203e01e00e0060020), (132,0x65d2aa871426c0f006782ec16c0b0057827810804f02080f80780370180078036019), (133,0x32e955438a0fe078030017009e02d010407c03000f0074032012), (144,0x65d2aa87141800bb05802bc13808402080f8070037018007002c012), (145,0x1800b602080f80760370180074032007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f9003fc03a400ff00e7003fc22ec00ff05eb003fc1fdc00ff080f003fc043c00ff08cf003fc0cac00ff05b9003fc32d400ff02db0290401960aa2006582a78019604ca0065862f8019615f6006585e48019606ba006581a9801960a2a006584b8801960bd6006583fb80196101e0065808782a72006300db0018c034c0063054f0018c183c006300890018c24dc0063056d0018c27d400630bff003f400660412001980fa80066002a0019800980066040e0019810280066003e00198514800660a6a00198298800661a0e00198001800660a5600198297800660052001982bb8006600560019801380066064a00198215800660002001982a78006612b2001980668006602fe0019806b8006601aa00198069800660af2001982a88006603ce00198199800660a66001982968006606de001981b68006603e20019811b800660af6001984e4800660032003182bf800c600ca003180188027611f2009d81ea8027601d2009d840d802760bd6009d83fb80276101e009d8087802760d6e009d80b9802760b7203b88018c15e40063052b0018c14bc006305330018c14b4006300750018c27d40063056d0018c24dc006303d30018c1fd400630b730018c00c40f99007580318156a00cb02650032c154400cb054f0032c0dbc00cb036d0032c08a400cb0ceb0032c0a0c00cb02810032c0a3400cb07630032c175400cb02130032c2e4400cb09710032c2bf400cb027102b24018e17fe006381b78018e06da006383a08018e0c3e0063867e8018e11e20063867d8018e119e0844800cc036c003300d7000cc03540033036d000cc183c00330089000cc24dc0033056d000cc27d4003300190031c23e400c708bb0031c206c00c705eb0031c1fdc00c7080f0031c01940c01001983078006601b60019806a8006601a600198705800660ba2001985ff8006600c60019835280066120e0019835e80066027e0019809e8006606c60019858c800660f36001984cb800660a8e001980a68006605b6001984e68154a0007052b0001c14bc00070a290001c00a4000705770001c00040007042b0001c03340007017f0001c14d4000705310001c15e4000705510001c079c000705330001c153c0007036f0001c00640007057f0001c099400070003003ac230400eb0c5f003ac2f1c00eb0bc9003ac0d7400eb0353003ac145400eb0971003ac17ac00eb07f7003ac203c00eb010f054e4000e0032000380008000e0856000380668000e02fe0003806b8000e01aa000385148000e0a6a000382988000e0af2000382a88000e03ce000382958000e0a5e000382998000e0a9e000381b78000e06da0003811b8000e0af6000384e48000e00060075847c801d607aa00758074801d61036007582f5801d60fee00758407801d6021e0075835b801d60b72007580b980ee200070a290001c14d4000705310001c27240007057b0001c14ac0007052f0001c00a4000705770001c15fc000704a70001c00ac000700270001c10ac000700010001c153c000709590001c03340007017f0001c035c000700d50001c15e4000703330001c14cc0007036d0001c000c00eb001b003ac005c00eb0b19003ac29ec00eb0031003ac211c00eb0997003ac22b400eb0585003ac29fc00eb043f001a4000e14520003829a8000e0a62000382bd8000e0a56000382978000e0aee000382bf8000e04ca000381f98000e0002000382158000e019a000380bf8000e01ae000380678000e01a2000382bc8000e0666000382998000e06da0003844f8000e18ee0003836b8000e000600758078801d60062007583fa801d60b0a0034800cc0fcc0033052b000cc14bc00330a29000cc00a400330577000cc00ac00330027000cc10ac00330001000cc153c00330959000cc03340033017f000cc036c003300d7000cc033c00330535000cc14c400330579000cc1544003301e7000cc0ccc00330533000cc0dbc0033036d000cc183c00330a8f000cc006400eb0871003ac022400eb0983003ac2bfc00eb0c77003ac000c00eb0585003ac00d400eb0031003ac08dc00eb021f003ac130400eb09a1003ac2e5400eb0521003ac0cac00eb0907003ac027400eb04430578400d60a9e003581b6800d60f9a00358217800d6101e0035808782baa0063057b0018c15e400630b5b0018c2a440063046b03d44007e0aa2001f80f38007e0a56001f82978007e0a66001f829b8007e0a76001f82a78007e1452001f829a8007e0a62001f82968007e06de001f81b68007e0002001f811d8007e1182001f800f800c610a200318429800c6084600318018800d6006a007582bb801d6084e00758066801d612b200758067801d601a60075806e801d6037600758395801d60a1e007584c0801d60afe00758190801d600360075800b801d6126e007586da801d6097600758105801d601fe007582b7801d6172a00758135801d613ea00758324801d6065e00758053801d6066e007584cd801d606c60075803a8027e11f2009f80748027e01ce009f82f58027e101e009f85fc8027e0f2a009f83cd8027e0dba0546803ac12ec00eb036f003ac230400eb036d003ac022c00eb0527003ac0c5c00eb01c9003ac18bc00eb0a1b003ac192c00eb0953003ac0a3c00eb0279003ac25dc00eb02eb003ac0bb400eb02870338400d608460035811d800d60a5e00358299800d60aa2003582a7800d614520035829a800d60a62003581b7800d600020035803b800d60afe00358395800d601a60035804f800d60a2200358066800d60a4a00358661800d606560035848f802e2006304230018c08ec0063052f0018c14cc006305370018c14ec006305510018c153c00630a290018c14d40063036f0018c0db4006300010018c0c94006303f10018c01d40063057f0018c03fc006300770018c09ac006305770018c109c00630031001ac00d4014b00cd0052c033c014b00d30052c05fc014b01bb0052c0294024b008b0092c23e4024b03d50092c0f64024b00e70092c1a4c024b06910092c11140f29) (ReplayFast.packedGroup 3 0x7cc8002c10ac000b00010002c0db4000b00d10002c148c000b00d50002c033c000b03f30002c1d1c000b08650002c005c000b07310002c001c000b043d0002c0064000b07cd0002c0014004f06db035b4006602fe0019806a800660fea00198407800660b0a0019853f800d200070a290001c14d4000705310001c081c000702090001c0814000701f50001c0054000700130001c007c00070d070001c10ac000700010001c153c000709590001c0334000701bb0001c05fc000700d50001c15e4000705510001c079c0007052b0001c14bc000705330001c14b40007036f0001c0db4000700270001c00ac000700290001c15dc00070003000cc0064006308c10018c01940063057f0018c00c400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36f0013c0094004f00230013c382c004f0b0f0013c1ce4004f00070013c292c004f0b190013c15dc004f068d0013c230c004f013f0013c1e6c004f09970013c1104004f015b0013c151c004f0ac10013c1514004f02690013c25c4004f04c50013c0c0c15f1001982bc800660a5600198297800660a66001981fe800660fea001985b98006616b6) (ReplayFast.packedGroup 1 0x13c14cc004f00d30013c0db4004f00d10013c148c004f00630013c2ffc004f050f0013c035c004f))))
def a21 : List (Nat × Nat) := [(1,0xe283c01c20a104c024408203e018007c03a01b), (2,0x65d0e285041e00c002080e006002d014809003e01d00d006402e012), (12,0x17e8ba21c509604a01580a801e00e0060023), (15,0x174438a0f007083401800af0548278138098048810407c030), (19,0xcbc6352bf155038a141078038419e0af056013c07c03c01b80c005a029010007c03a01a), (49,0x1974aa81c508f021409e03e010007c03a004), (50,0xcba1c50b803c01800bb05b82c015e08e0420104060029), (58,0x32e955038a11e045013c07c02000f8074014004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53b0003c153c000f036d0003c2ffc000f00e30003c1744000f03f50003c005c000f08930003c1a94000f066f0003c15fc000f034f0003c041c000f09190003c233c000f0caf0003c03dc000f09970003c2344000f0d690003c1f34000f036b02e24000e14520003829a8000e0a620003800a8000e040e000381048000e040a000380fa8000e00260003800f8000e0af2000386838000e0aa2000380f38000e0a56000382978000e0a66000382968000e06de000381b68000e0002000382158000e019a000380688000e019e0003806a8000e01ba000380bf8000e00060007842b8001e138a000780038006e046e001b84608006e0046001b85ca8006e17de001b800d8007600e6001d8291800760e8e001d8432800760632001d821e800760f0a001d818a80076113e001d8470800760f82001d8222800761266001d82948007613ea001d800e800860afe00218032800860432002182bb800860c92002185e680086065e002182ad80086014e002182fc8008607a200218239800860da2002182c881be2003b0315000ec14d4003b0531000ec14b4003b0857000ec2cac003b001d0010c149c004304870010c1484004305770010c102412c9001b85148006e0a6a001b82988006e0a5a001b84e28006e10ae001b86838006e0002001b82158006e019a001b80688006e0a5e001b82998006e06de001b81b68006e00360021847c8008607ae002181ea8008601ce002184b680086113e0021847080086089a0021822281e52003703f1000dc14bc00370533000dc28a400370535000dc14c400370d07000dc00040037042b000dc03340037017f000dc008c0037036f000dc1544003701e7000dc08dc003708c1000dc14b400370857000dc006c0043057f0010c0194004305770010c00bc0043002d00104008e0a9e002381a98008e0a2e0023828a8008e12e2002382f58008e0fee002384078008e021e002382dc82a72004305510010c0dbc00430b950010c2fbc0043026b0010c0864004306490010c2f34004302230010c156c004309ef0010c2e440043010b0010c09ec004304bf0010c0924004302470010c18bc00430c1f03314006e064a001b81b78006e0aa2001b80f38006e046e001b84608006e1452001b829a8006e0a62001b82968006e138a001b842b8006e1a0e001b80008006e0856001b80668006e02fe001b806d8006e01aa001b82998006e0a9e001b81b68006e0c1e001b80108006e0aee001b810f8006e15da001b82608006e0212001b84d08006e01e6001b85ca8006e07a2001b86d78006e0a42001b82938006e0656001b862a8006e042a001b845f8006e1722001b80068006e1756001b85d48006e11a2001b81368006e0bd6001b83fb8006e101e001b80878006e17f20a9c8006c13e4001b04f703e34001e0002000782158001e019a0007806b8001e01aa000780688001e14520007829a8001e0a62000782bc8001e0a56000782978001e0a66000782968001e06da000782bd8001e0032000784998001e0a52000780068001e00e6000782918001e0e8e000784fa8001e000e001b83fc8006e0ba2001b803583492001b0a290006c14d4001b05310006c14b4001b042b0006c0004001b00cd0006c0354001b00d70006c0064001b09330006c14a4001b09c90006c15ec001b00cf0006c15e4001b052b0006c14bc001b05330006c0db4001b03f10006c27d4001b00050006c1fe4001b0d250006c1adc001b006b0006c1b6c001b05d10006c2644001b08f90006c21a4001b081b0006c1f3c001b046b04d14001607ce000581f681ae2000702090001c28a4000705350001c14c4000702070001c0814000701f50001c0054000700130001c007c00070d070001c00040007042b0001c03340007017f0001c0374000700d30001c0344000705790001c1544000701e70001c14ac0007052f0001c14cc000705370001c14ec0007054f0001c14b40007036f0001c0db4000709590001c000c000b05230002c0014001b03310006c08dc001b08c10006c006c001b000d0011c15fc004700650011c15dc00470b750011c25fc004709370011c15b4004709f50011c2ffc004706a30011c233c00470caf0011c25c40047026b05f74003601a6000d82878003606da000d8068800360a46000d806e8003601aa000d8299800360a6a000d8298800360a5a000d8012800360046000d80068009e1622002785258009e16320027809f8009e0f36002784cb8009e0a8e0027816d8009e1b5e002782bb8009e12fe002785498009e0812002783a28009e169e002784b28009e08e2002784818009e0d1a002784c58009e0836073a8011c008c004f00250013c183c004f03210013c036c004f00d50013c14dc004f053b0013c382c004f05d10013c15b4004f0a050013c24dc004f03fb0013c0ffc004f08470013c1fd4004f0b730013c2ddc004f009b0013c14fc004f08e90013c2344004f03830013c3534004f03630013c15cc004f0ba904924006e0a9e001b80008006e0a1e001b82158006e06da001b82918006e0aa2001b80f38006e0a5e001b82998006e0a6e001b829d8006e1452001b829a8006e063a001b81f98006e0e8e001b84328006e0e56001b800d8009e002e002783988009e06320027821e8009e0afe002783c28009e00ca002785ba8009e0b560027818b8009e001a002785088009e0d46002784aa8009e121a002786578009e04d60bc88002c28a4000b05350002c14c4000b0d070002c0004000b042b0002c0334000b00d30002c153c000b050f0002c0db4000b00d10002c148c000b09590002c035c000b00d50002c15e4000b052b0002c14bc000b05330002c1544000b052d0002c0dbc000b057b0002c2724000b00050013c0064004f09370013c15b4004f09f50013c2ffc004f00270014c1a8c0053057f0014c041c005301030014c04fc005301390014c04f400530b190014c1e6c005309970014c151c005308ab0014c09ac005305530014c12fc005303070014c232400530bd10014c0b8411ed) (ReplayFast.packedGroup 1 0x17847c8005e07ae0017840d8005e101e001784d18005e08d606b88003c1fe4000f06b70003c1544000f0b950003c14bc000f05330003c14dc000f))
def a22 : List (Nat × Nat) := [(1,0x38a0f0070828413009102080f806001d), (2,0x4b0078030016809003600b), (3,0x18d8bf25540e285c025011e08c03c01c80c005780f807003001680a404802000f8064014004), (6,0x75832c1760b005782b413403a), (11,0x32e87142580f0034811407803001680a4048005), (17,0x65d0e285c01e00e50600104060029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1899 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1899 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1899 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1899 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1899 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1899 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1899 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1899 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1899 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1899 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1899 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1899 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1899 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1899 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1899 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1899 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1899 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1899 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1899 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1899 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1899 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1899 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1899 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1899 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1899 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1899 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1899 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1899 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1899 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1899 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1899 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1899 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1899 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1899 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1899 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1899 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1899 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1899 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1899 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1899 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1899 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1899 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1899 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1899 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1899 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1899 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1899 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1899 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1899 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1899 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1899 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1899 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1899 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1899 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1899 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1899 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1899 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1899 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1899 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1899 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1899 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1899 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1899 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1899 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1899 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1899 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1899 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1899 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1899 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1899 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1899 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1899 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1899 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1899 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1899 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1899 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1899 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1899 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1899 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1899 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1899 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1899 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1899 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1899 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1899 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1899 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1899 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1899 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1899 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1899 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1899 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1899 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1899 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1899 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1899 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1899 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1899 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1899 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1899 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1899 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1899 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1899 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1899 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1899 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1899 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1899 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1899 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1899 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1899 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1899 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1899 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1899 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1899 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1899 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1899 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1899 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1899 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1899 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1899 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1899 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1899 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1899 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1899 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1899 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1899 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1899 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1899 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1899 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1899 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1899 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1899 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1899 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1899 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1899 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1899 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1899 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1899 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1899 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1899 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1899 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1899 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1899 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1899 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1899 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1899 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1899 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1899 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1899 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1899 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1899 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1899 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1899 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1899 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1899 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1899 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1899 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1899 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1899 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1899 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1899 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1899 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1899 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1899 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1899 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1899 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1899 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1899 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1899 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1899 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1899 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1899 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1899 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1899 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1899 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 22, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1899 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11158) : outRef i%2≠0 → outRef i/2<1899 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he87_131 : i<8384
    · by_cases he87_109 : i<6976
      · by_cases he87_98 : i<6272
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
          · by_cases he92_95 : i<6080
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
        · by_cases he98_103 : i<6592
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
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
          · by_cases he103_106 : i<6784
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
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
      · by_cases he109_120 : i<7680
        · by_cases he109_114 : i<7296
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
          · by_cases he114_117 : i<7488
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
          · by_cases he125_128 : i<8192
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
    · by_cases he131_153 : i<9792
      · by_cases he131_142 : i<9088
        · by_cases he131_136 : i<8704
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
          · by_cases he136_139 : i<8896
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
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
        · by_cases he142_147 : i<9408
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
          · by_cases he147_150 : i<9600
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
      · by_cases he153_164 : i<10496
        · by_cases he153_158 : i<10112
          · by_cases he153_155 : i<9920
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
          · by_cases he158_161 : i<10304
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
        · by_cases he164_169 : i<10816
          · by_cases he164_166 : i<10624
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
          · by_cases he169_172 : i<11008
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11158 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11158 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11158 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11158 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11158 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11158 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11158 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11158 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11158 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11158 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11158 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11158 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11158 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11158 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11158 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11158 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11158 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11158 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11158 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11158 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11158 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11158 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11158 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11158 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11158 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11158 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11158 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11158 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11158 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 43, newAt (1856+i.val)<11158 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1899) : newAt i<11158 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
