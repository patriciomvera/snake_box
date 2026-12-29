import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xaa06a70a978cc04c90cbaa9b89db28c91aa28a527f4a4d3a4a9faa6d172446b4c6c3b34c5c3b14c52a89469822b4674228466aa7ba9aaa6932d03a032bc39e32b2a4e0870a260864a19085ca15a91aa3e170c1f507d03750dbc469053414a11501450d9c3650d7c14104fc13e07941e3 else 0x5ff2ad5aa19c547145d2076196d75b596e35b9eafaa956a4c52f14b8a92ea454f993e3a9292db6a9d2d96aa6ad33d44f3c3854e176bfce1f3858e246be8c353118c346a84c3230f8c336a7dc39a949a92aa4459a6ae5a2c6ad2a430ee6a7108cda500651a21ab1eac1aadeaadaa7ea8e) else (if page < 3 then 0xa6d6554927e4a5929e3728dae36ea4fe3706d0a14d8069f8c92d981160416f45be232e8d1a35082ce017804e2ad8b6a2f0933e4cc91a63e87fea3db8d7a23488ea23688d5fe2843a1af86c61b07cb1f2b7caa0fd83f20fb82760a48279f1f7f3997d65f998fab5dc84ab597ef5ff57ee else (if page < 4 then 0x748dd1773fdcd3722dc7571a5c56708dbed6c295fa53713f64cad2eb46e11513d60e293320c4b28e89af22285df11e83be0cbc238067e9fda7fa87ba0067b59edea1fa87aa2c9dde77ea672a289cd2746a61a73da6069849b1a6cca53e6cea54a5f897e69d296965489546545951e550 else 0x514d44851194314e153844df93774ce923b47e51f747cd1f147511bf43a10d642dd0a63ab0e9a3a60d7635d4d7435ccd69359cd5f3568d1f3440d0233dccf53328b1c2c40b022c00afe2ac8aa129d0a72248891c23808d323208c72319dd57745dc876b9daa763dd8b75ddd4774d9d2e))) else (if page < 8 then (if page < 6 then 0x761d32974b132874a1d0e73c5cef43890e03315c637178a3828dc9ab7059c142465c67245dc1f383968d26b91502689142061d13e061913c42a90a1428099e05a499905a099723388be0dcc3630d781f707cc1e407841dd052c13d04dc3ad0e3422508341e70512b4dacf1ca95161457 else (if page < 7 then 0x1bda8f7679da7a1217b09f556857741dc3ad0eb3baceab39acdeb36acd6b34acceb32acc6b2f010187f0b68c7e2704c6a274203962423c0a6eaa129bba961a88ea1798aea10a82e92da6c284b94be71e92026b18e4a3b598b23ab989df527d461188455fea7f8df307c91c217081cf7 else 0x98257c70ff2b47082a33a6a0c0430174166444661002c67c75d0853a156a3599b218cb736ab40495e1b635fcb278ff210b414406107b803909441b27851836736d08b37b4c5aacf5ab1000c0b2412df6f83b109b00448b722a08a7005897a260897b51753974935cc56dd8d7e2c99aec)) else (if page < 9 then 0x5ce1895610d8396c79add155c04d00150400b350f6444c4260b402cc10b97325d004e71410551137056b09143ca0a30956a1e41c5a1f238585963d4978a99da32e3f77e8a069868a1a58206082901c2d9711e0229e7e5de821604180c6153809e5dc97827a09e927a2811a1e697ee6fd else (if page < 10 then 0xe5c3b83b8493a3198b956fcdc2d6ff983ba1fc3fa50f54949d566df68423320e9d16e45702a75f8c9530b4d0f30560b355c903c8281c12e264012f2820355075435904c895b4f8633084750b105de34a8464fde8cd1bce094111e3d641ae24a972d25183af25b01a706946b469802f0 else 0x46b5325421dbf76b3dcc30bd9c010acd3ef61089237d5a1f60b2c8cd00bd0db2d8ab450a2db060fc1cd86e9dbee43b51722496b4861f91283d6dcd46fd1c026e445226e3117031122f9272602328adbf53d71398493945e6a41b776bb5aee4e6524f6de145f6a451de477dacd6b382b6)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x88510043fc37e0e58bfd4f2c4fd8c423168030d6b65cd16426d9c3e2cc40df7700a8a2c4cd793388a67516945b43c49b700f05000eb929e5f304f9133050e13942d10d892c48d4d6e589f098d0ae237327a01750530ba90508bc37364f490be6b4143b89eb27bd82a411a33370191ae else (if page < 13 then 0x26ea5976ff68c62394d7a1b9ceb048fcb286fc8b226ba8ec5360109e427ce2a778e614760a1aa57788e72f750283ce0502386a32c9e244108c0821076200f62e5a406532dcfc2530553263a187442d7c60f38bd44f309b50af9464459cb6c102042305f53b91e1c9e7372c2966010da4 else 0x9a5205f2fd1f344d0100080e8a5c019208f3af8062877e2ea8c0144a4e20d646c99de47e95e457e8de4c791c8bd791a1dd776d96c2d217dc45489ff267c95972399863e6d1265add6b29b65867105c2e90a98b2d9e85aaa40de07e73549373d84df69da6753845cdc50fcc11d52d818d)) else (if page < 15 then 0x7fbe03830901590a381b0756e0f23de61940a7ab3e5ecc08a03e0bd3496d039371cbbc3f24b2f24d00f7107858d0b8569f5a741c006d0bc53b914832ca9ebd37c8171255cc542d5d6d04ab49720e649450db4c436e2e16265d8b748c3cb857691ca87a2d05b06ad73a0628ee94a809ce else (if page < 16 then 0xa661d7975e2a07a7025a3a6a2a063258f7092f1611ad2cfe28d39ff78b7a2b67cea0ce3108c36440892737e0ef51e293027bfd0a80a5663271997289fc182d73753494be41e97c6e6a7618e32213863870a422955fd91732efc2122ef803b8d10bda410e2fc7fb00440b14a34105a27f else 0x47c91fd1081c0743b0bbd32199cc7fc5f5070ca23072dcb9b8c9d5d86740971415de693d003e410919d746ade3644815dc57756b42da6b2e47a5c60acb50f20820a2d8d942a157640b38ce114f8a8aa369e5e29a9c56458188219e735d89819322e4954a17f8b3c0349ab277a96a602b))) else (if page < 20 then (if page < 18 then 0x60210509804d8724d43443614b5344927523aecd77798dcc12f315da454dd9d730a6778af134132a5dbf8b14c5574922bf667d7300b70f9443c1cab2c9420e24d81ca235dd811bb48f32401d4927608f144a843b6d3cdc39f7dcb32f4052e5cdcf371434239302d73d4a755db60951bb else (if page < 19 then 0x2f251044bb1fab82358058a821d289f63bc8b211774a5a71780c16df2f49a7255d134a9e58df525908991f14de23d780581f8247921ac78221b085e4700cef1dd004105f0dcd2cec84b0b7c3ec000802d0aa07d13d7e30b4b38a6152a4ffb5b767805d04515665c0b98c0534b544e602 else 0x2900ced3650be05c78bad54dd95b3674f3e0bbcf07317d6aa2e44f36362cb4241922d28ba228b8a713ba54b1dd28ad539f4ed13b54e697df80ddf4249e9f4b918589757916f25a696a47d299d66599968883596b0bb44438b459b445e03515ed006527889ad7a6188902260111f84275)) else (if page < 21 then 0xa6b59a13ebd9ef8b7231c86b10538cae31510f4bd542f94b5019c06c67b8d841141d7f31d406a29a85e507080682ddcb582dfc61a2de0b6e2dd861b2decbcb76c0b808bdcb5c2e40dfe32614702eb0f0151bccec30c211c3bf8bab36e0b4f2e4cb3c3224b4b3624ddf364c1742d00f00 else (if page < 22 then 0x6648d9c0f9a11e13b0d9081ee33f9e3604767b27e113659913fcdc2b5504db0319505a24bcc64666999e6799535666c9bb8ca632a458a341847cd2854d99e73ead7254e7599d54cde9154d0fc73f1854066549b0539c50667acf7a4be952d89ed99c67b5974997568a60f0c9a538d4e6 else 0xad380004dad6f167a19ea55199a01114d8d2bc96c90fe59e9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e2793d4836c8bb89aeab8eae3ab8eae3ab8eae33652ae32d56ae3ab8d01f4b422834b28b512cbeae3ab8eae3ab8e54a89eaae3ab8c00026041e98bc228d8a2e28c205422e0e0cdd637503362df03c00df817f1ded98c088c9ad else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8c33eab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3) else (if page < 3 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8cc47ab8eae3ab8eae3ab8eae38b8a278ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8cbb3ab8eae3ab8eae3ab8eae3ab8d12eab8e25dab8eae3ab8e2e3ab8eae3ab8e2c8ab8eae3ab8eae3ab8eae3 else (if page < 4 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae35a9eae3ab8eae3ab8cbddab8eae3ab8d0d62f7227cab8eae3 else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3))) else (if page < 8 then (if page < 6 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else (if page < 7 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3)) else (if page < 9 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else (if page < 10 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else (if page < 13 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3)) else (if page < 15 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else (if page < 16 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3))) else (if page < 20 then (if page < 18 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else (if page < 19 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3)) else (if page < 21 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else (if page < 22 then 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3 else 0xab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x14108ed0423341088dd81ec07601bbb03d80ec0577603b015806e6e1199b01d807c03801b80c804c016b703b80dc02f6e07701b809edc06e02700bc101880b40530406202f014c101880bc05b2f08ecbc233880bc04e00fc405a025006eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847f380dc05e027dc05e027003e701b80a404fb80a404e007dc05e029013c7c23b1f08cc742336c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806e2e10fae03700b801eb80dc03e017dc03e017003d701b806402fb806402e007dc03e01900bc3c21b0f084cf017807c01f3c03e00f003de01f007801ef00f803c0177804401e00b9a02d00e8036680b401a0059a01d0068016d00e804401bd008803400b3405a00d005cd00e8034017d008803401724052009002c900c802400b4806401200592029004801e48064012007,0xa6d0a570a410a2b09fc09cd099e0988092408f508c608970869083b080d07f707e107b407870759072c06fe06d106a4068e06600633060505d805ab0595057f0569053b050e04e004b3048604700442041403e703b9038c035f03490333030502d702aa027d0250022201f401c60199016d013f011100e500b70089005c002e0000) else (0xfa07b03580eef2141bc8476040f207502cf903b81a40b3e40ee075034c081e40ee075fe07702b80dfc81dc0ae037f207703380dff81e40ee037b78546de10fb78437f81bc09e02fde06702780beda10db68427e81b409a02dda06502680b6d210df206902480a7c81a40ca049d206702480a7c81a40ce049b08507f81840be01fc205f027807ee815409a01dc205d0268077e81840ba04dc205d02a8076e816c09a01dc205d02d8077081740b604df20590248067c81840b2019c20590248067c81840b2049b20550248067081640aa019b20570248067c81640ae049f206102c815ea210fa204f02681269e11fa703380bc050027812808c00ede051027812ee814409a045ba051026812e961099e04d025802e921199e049023801eb813c0920479a0490228016a8134092045a084ee82137a084be8212da084a68211f,0x9f009c209ac099609670939090b08dc08ae088008520824080e07f807e207b407860770075a072c06fe06e806ba068c065e0630061a05ec05be059005620534050604d804aa047c044e042003f203c403960368033a030c02de02c8029a0284022001f201c4019601800152013c010e00e000b20084006e00580042002c00160000)) else (if page < 3 then (0xfd07083741abfa0dd06d8277841b20c904cf083641aa099e106c835c133e20e10688247c41a20c9048f8834419a091f10688334193e20d10678247b81a00cf065031811c04eeb066832c1179e0c9063821f341920c5042fd02f81780bb05902a81357e0bb05580eef41760ab01ddb829c12e037b905b829c06fe20b10548247c41620ad048f882c415e091e90548294113ce0b7053821edc1520a7043f08284132091e10508274123c20a104f82477c14209f04dee828413a09be106c8284133ae0b704f825edc132097043db827c132097f106882c41234209f048823f3c15e091047e7827c12208faf04f824411f9e091047821e7c12208f045d0827412208dcd04e824411b5a09d04882373412208d042d6824411a0859d048823410b9a091046822eb412208d045ce824411a08ba104c8244113920a90488226a4132091044d48244112085a9048822410f020790308106040fa061020c081f40f2041bf8507f81dc0de05fbe8507f81ec0b603bfe07b03580efe81ec0b603b,0xbd80ba90b7a0b4b0b1c0aed0abe0a8f0a600a310a0209ac097d094e091f08c9089a086b083c080d07de07af07800751072206f306c4069506660637060805d905aa057b054c051d04ee04bf049004610432040303d403a503760347031802e902ba028b025c022d01fe01cf01a001710142011300e400ce00a0008a005c002e0000) else (if page < 4 then (0xe9034f3819f940cbc2061df02fee81776c0b7b2059d502ae881473409b62031af017d680b6ac05752029a7013d280967c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107e83c41c30107f83c41c3fe0fb07582effc1ee0d705bc041e20e9058c041e20ed058c041e20ed074f883bc1da0e98083fc1e20eff1077833c15ffe0f107782bffc1e20ef067c041fa0f1076f883b419a0adfd07883b415bfa0f10768337c41da0e5056f883b41ca0cdf107683ac19be20e906482a7c41d20e5054f883a41ca0c9f1074839c153e20e90738326020e106c8286020e106e8286020e106e83677c1b60cf04ffe837419a09dfd06e835413bba0d50668277841ba0cd04ef083741aa09d,0x8a4088f087a08650850083b0826081107fc07e707d207bd07a80793077e07690754073f072a0715070006eb06d606c106ac06970682066d06580643062e061905e905b9058a055b052b04fb04cb049c046c043d040e03df03af03800351032202f302c4029502660237020801d901aa017a014a011a00eb00bc008d005e002f0000) else (0x1f00ae03c01cc05df80e005701f00c002ef807002b80f00600177c033015c07802600bbf01c00ac03e0180059f00e005601e00c002cfc06702b00f804e0167c033015807802600b38015c0ac03000b8059f00e005401e00c0028fe05702a00fc02e0147c02b815007801700a38015c0a803000b80519c0ae054013805c028f805602a00f002c0145702b015002e01600a3f81f007e03c008fe0190078024008f3815c04e017008fe0150078014008fe01c009e03c018003df00cc04f01e009801ee006602780c004c00f7f03e013807e03c0073f01f009c03e01e0039fc09c03f01cc039f009c03c01cc039fc0e004e01f80c001cf807002700f006000e7c03381380780270073e019809c03c01300399c0ae04e013805c01cce056027009c02c00e6702a013804e0140073e01380780118073801380600118072a013c09c0140078039f80f804c01f00f0018f807002600f006000c7f033013007e0260063e019809803c0130031c00cc04c0180098018cc056026009802c00c6602a013004c0140062b813c09801700780315009e04c00a003c018fe07c01f80f0013fe07001f80c0013f804f01e003c013ce04e0138038013fe04c01f8030013fc04c01f0030013f804c01e0030013808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606b,0xf350ef90eb00e670e1e0dd50d8c0d430cfa0cb10c680c1f0bd60b8d0b440afb0ab20a760a3a09fe09c20979093008e7089e0855081907dd0794074b070206b90670062705de05a20566051d04d4048b044203f903b00367031e02d5028c0250021401d8019c0160012400e800d200bd00a80093007e00690054003f002a00150000)))) else (if page < 8 then (if page < 6 then (0x7d03c81d7781ac057ec0de06bda06b015ef03681af781a40cfd40d2065da069032eb011e5011df02d806fd817c0b77c0ba05bbe05700bd902b805ec815402bd40b2055ba05902adb009f302dd5009f302ac101e8076080e406fd402bd404b28057280b404b6809400b94052025a404a005b4052025ac0473808e5011d500e8057a015002d500c80572015002f4032015d804ea013d803c017b006802fc01a00b9c01e007b803c00f3802400f7004801fc0120079401a005a802400ba009002c600b9802e3003cc00f6007b002f6a3abec2357fe03e01c007c03c0183f81f00ae03f01e005df80f805701f00f002e,0x76f074e072d070c06eb06ca06a9068806670653063f061e05fd05dc05bb059a0579055805370523050f04fb04e704c604a50491047d046a04490429040803e803c803b503a2038f036e034f032e030f02f002de02cc02ad028e027002500231021101f201d401b40195017701640152013f012d011c010b00f300db009200490000) else (if page < 7 then (0x15501140840050013441974190048ed20fc07c01f00f1dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f3811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060025f810007f03d01d809e03e94019409203801480980113a03d00f807803b015006a3c04f01f008003e01a00b4780b205701f008003e01a8f01780b603e01d808003e016e106682c013a0910445f810007f03d01d80bc03ede05f028013e09a04b7e83d41abfa0f5072f5832c157de0eb065f783b41d7de0e9073f6839414bea0ed072f683a41cbb20d7063eb8357f417a0bbbd05d8276f41760adb905b8266e416e0a9f405e02e01640a404a7a8257d414b4a095b9052ce825410b32095042e5823c1175608f045e3823c10f2e08f043d2823410b4a089042fd03a8157c81d40abe40ea065,0x9f909ba098809490924090e08f808e208cc08a70882086a0852083a0822080a07f207da07c207aa0792077a0762072306cc0675061e05c70570050c04c3046c0423040103df03bd039b037903570335031302f102cf02ba0298027602540232021001c701b2019d018801730151012f010d00eb00c900a700850063004200210000) else (0x1d80bc05802b41540a4bf02000fe076030816c07c03b8e00ec03e01d00c8033a01c0e5c03e01b80c005e02a008801f880f106782bc154091b401e00e006903301900912803901a80c803701800b40520120050020009c80d406401b80a404e01200500128207d03280f007003200a00165804d01e00c005a02a0127883ac1760b00568292aa00bc03e00f0027101677804001f40f207603400e30008203e01e00e006002f015009804000e9700f806e03001780a805200e8003c41dc0e807082bc1230007883b81d80d0054f1008203fe806ed03501980c9c08d632e03700f806e03001780a8053d40da06582b412208db4c09c00e5a604c0062000f807083701a80d00640280131760b705802bc14c08e045f003781800be04f827013409804b0083901680a8037011006402e00a0024b807c03701800bc05400e003d540050018009c40278104060020008803001155010a00a0036602b013808f0468212f808003e81d00d805c01e75638181a80cc064fc07c03d81a80cc06402d008a8207902a80f007003201200778813608f015c070026010007c035bb0d5f4a035016809c04c025c20090018008002400c004aa8084027807c01e004e0068030016009e04e024411c08c0106e033417809d04d0217a81b40ce065822ade07203501980c8022e405a02b015004401200500180096d03901680ac0540094340e405a02b01500250903901680ac05400943404401200500180091903a00f007003201200528207401e00e006402400a4740e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a3811bb41c0060d60687067013ad415fc13801cb5057f04c0063581a1c19804c,0x133d12f412901246122e11ca11801129109110220fbe0f670f1e0edf0ec90e720de80d840d2d0ce30cc00c810c690c050bbc0b970b720b010aab0a2e09bf095b092908c50893084a07f307b4075206ee067d0665061b05c4057804fb04b20476042c03bd0373032902df0295023e01e70190015e012c00fa00c80096006400320000))) else (if page < 9 then (0x17804001e40ec07402c00e2fc08003f81e80ec06e01f5f010007d03d01d00d803cbe02000fa07a03a01700796e03f01c00de06a033013ad807c03801b40d40640264b80dc03e01800bc04c00e86013003801000680280090802400a00300090030012c008003081780b80580104a00d003801480980480089401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d00388f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc05402600747807c02000f806802c00e9701b807c03001780a801d10018008002200e006002220050018008002200e00646007002000c80580280088e017007802000e80680290007e83d01e20eb05dc580ac01e00c005c00d0007e83e81e80ec05dee02f014009d04d02537017809d04d0250119ec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08083f81f80f80700303801800a104f02701319c0ae04f023c114086e805c02c01520a404476034019a0ca0620233b01b80d00668310119b00d00648318188088e8068032418c0c40447c03801b20d606a02625006801800a404c008bc02000f20760340163401600910470230111e20ee07603a01a00b08003841b80d80680283a01b00d00648310111b00b804c8258128088d0058028012208e0446802c01400910470233401600a00488230111c20de06e03601a00a08003841bc0d80680282000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b0d805c02801320940445f028013e09a04b023ba01700b00548298149f80ed07503901980ac,0x13d5137e132712d01279122211cb1174111d10c6106f10180fc10f6a0f130ebc0e650e0e0db70d600d090cb20c5b0c040bad0b560aff0aa80a510a0709bd0973092a08e10898084e080407ba0771072806df0696064d060405bb0572052804de0495044c040203b90370032702de0295024c020201b8016e012400db009200490000) else (if page < 10 then (0x1c401800bc05202000f80640173a035816c07c03c01d802f8817e08f02000fe057010007f0010005802080f006e01f00c80523c06102b80f806e02000f806a3005802a80dc04001f00cf0235781680ac054e046c306a81680adc08d5e0d702d0152f808003e81e80f205c01e7f03f41f40f807a03801b80c005e47007802000e806803200cd600ce057013805d7e04001fc0ec05e02780dc05f0007883b01a00cf05802bf2c15c0ac055f101820418003c41d60e807082a41234101d80c005a02000e802e5c04f01f00c005e02a0134a00d006501c00c00520268c016006e02000f80640117c04001f40d805b02680ee3804d01e008003a01a00a4a006e03001680a404c00894012407003001480980491c01e008003a01a00880163c04f02080dc03e01a00cde010007903b01d009203888012406002000880380191903b01780b0057023005a320440120050018008002c740e805c02c01540880148e8110048014006002000b1f03b01780b0057023005a3e04a015006801c00c005c7c08c02600b0038010007a0812805401a007003001741022009002800c00400163805c01d808003e01d00a5f010007d03a018409a02d8003c41dc0c90548246ec1600ad05202441172c03600f006002d011c7005a02000e806800b0007883b819a0ad048dd828013a094048822e800bb0400104076020f107282f015a0aa048f1019e04fc0028010407c03c01c00c00400110060022820bb04001f40e806c01d80c005a024c0036010407603801780b4048020e405a02b008803a015005001a3004901c008003201600a5e010007903a017c0ae0388c01840ae03701000640292e03700f806002f013002e3807b02d80f004001d00a43809c02e00f003c01400687013803c010007802800d50038014409c04c0240042a0070030014409c04c0245200b00500248118088008,0x154914e5148e142a13ba135612ff12c01281124211eb117b112410e51081102a0ffb0fd80f810f2a0ed30e7c0e250dce0d770d200cc90c720c1b0bc40b6d0b160abf0a680a1109ba0963090c08b5085e080707b00766071d06d30689063f05f605ac0563054004b6043803c80366030f02b80261020a01b3015c010500ae00570000) else (0x18d8ba20ae05400dc04f8d015c0ac01d80af901c00da06a033019009802c0116da35783841b209902b01534383c41c20d102701335883800c15500520110050027811abc0fe06102f81523005702480dc04001900474037681f40da066016df010007d03981b0079550027b00c905c026412c085de05d82dc13e09a04c823a5003801800a40460088c016007002000c804fa001c80b405602a004801400600276a02d01580a80238e01f40b603b0100074033cf8ddb1801c008003201300475638181f40da066026c700c204d01e008003a01400676a35781a80cc064e806ed03f81bc0c804fd5e0e003001680ac054ed46af011cb809e03e01d80c005e02d013702357804fb51c0efc08003f81cc09e03ea081740aa03c01c00c80494104001840bc05501e00e006402401076a35781c80d40660326b102d01580a9ac40fe06102f8153811abc0fe05f02a013e3c05b02780f807602000f803b811abc0c205f02a013edc12e03f01c00d406601f00c005e02a01370235781e40b405900cff83c41c20d804f82463c05e01f00ec04001f00e805b841600910470230111c40a082000fe06e01800bc02fbb00b405602a63406002b815806c02080ec0700240105d305600b2e982a00517ec15c02ecbe0c8024689067013b448330099ab819804cbf00ac0165f805400a357033809d8d015c02ed0c0c80245d105602a0058028bf40ac05400b0051a1c19c0cc027013358033819804e02670235784600c205a01b8080032008,0x112510d9109a102b0fd20f860f610f220ed60e7f0e330de90dd10d880d320ce80c9e0c2b0bec0b950b7d0b330ae70a830a4409f809ac0987092308fe08e6089c084507c7077b0749070a06be065a060e0583053704ee048a044103dd03ab032b030602e102bc02970272024d0228020301de01b90194016f013000f100b200730000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x4a006e03001480900320079401a006e03001780a40492802480dc06002f01480923803b0100074028011005c7009a03b010007403200ba081e40aa03c0190090033c40a082000fa06501800b63c05e02080dc03e0190077883341760ad0520247c419e0bb0578298123c405802bc14009f043da82aa838013806000e5e00fa07903b01600832803c81940600290134600b004100e806402d7803f81e40d006102bc700b804100e80680330d02a007003001500273f07f03f00fc07cba409e04c00780315541c00980300062bf83f013807c00e5d204f027003c01cba409c04c00700315541f80ae03e00baaa83f815c07e017703011df023008003e81e80aa03c01c00800320168c0420070028010007403201600800180092e08f02dc0dc03701800bc04001f00d003a7412c03d00f807603001680900177809402dc10007903280dc060029bf02000fe07603701ac07c03b8f015c09e03e010007c03200e9701b808203e01780a802200e8f017807c03b010007c03a00e8f017807602000f805801d2803c812406002901200223c03e010007c02c00d005de010007d03c819c06e029f107703b01d00c90578246f008003f81e40e806801bf0833417809d04a02468206903280f007003200a4600c205501c0080032008e203e4123c409b01fc0ce041014805a5011c01e00e0060029013008003a01a002ca0070030014809801a005aa81c402080bc05a01f00ccb007803001680a8012005e204a023006102480c005202000ceb103501980c9ac40fe05f02a007eaa00a403200a004f57358eb1011f1026c12e03380e006002f015005b88136033815c07002f00b5f010007d036015409a03ce201fc0fa020f106682ec15a0aa048f0234383380fe05f02a63405702a006e027,0x143f13e81391133a12e3128c123511de1187113e10f510ab105f10150fcb0f810f370eed0ea30e640e250de60da70d680d290cea0cab0c930c080b7d0af20a810a1009ac094808e40880082907d2077b072406ce0677062e05d70580055d0506047b042403cb0374030302d102920253023b022301b2015b010400d4008b003f0000) else (if page < 13 then (0x4600b005501c0080032016e202fc13fac41f006102d01640a9c407f82ff0010004f02080f8078038010007c0275541fc09c03f0072e802400215541c009e030007aaa83801500600145d004c0063b5169c0b405602a55507f02600fc018aaa0fe06601f809974013c01eba009c00e5d02d3808ae916a4045748b4e09e011007aec13e09b0430213641aa0bc05c02c8149ac40e7fa0ec06d834019e0cd0465f805602a00820318f017807c02000f804ec0080030817009e0490100066c008003081700b004f010702357817c0a804f00fc780c204f01f008003e01a0075f010007d03a01b009a01de506482c0152091f107703941a00c50584700b802000e80680190007083701b00c905002463005801c0080032014003f6b08003e81d80bb03c81d6aa071023c02f015808003e0048c01e40aa037010007c033f00e006c8320131ac40fe06f03200be7c12208f032f102f011803c81d00d004901000640292e01f00ec06002f016809801d4103681940780380190052ec1600ad055029011928037819c0700300148093a01c08d5e17e04001fc0dc06402f015007c03bbc05c01f00f004001f00e806801c00cbc046016e08003c81a00b00370100067ab1c0c38814104001f40cc030016f0235784600c205a01b8074032016e205e023008003c81840400190045b82000fe06b02080ec06e030017de025008003c81d80d0030014809b000e804101f00c806002400e80665811c01800b405402000e80680190004101d80e005e02d0120080019c4096047006002d010007400b7c09602000fa06b01d80c005bc40a082000fa04d0100074023c404001e40e806701f00a402d7c08e02000fa05b01d808003b8004101f00c003a01900b0023b01b80bb05802b413a08c01df10282055020809003e01d,0x147f1428140513b91396131912da12b512761237121211d3119411551130110b10e610c1108210460ffd0fe50f8f0f500f060ea20e4b0dff0d9b0d440d080cbf0c750c1e0bc70b6e0b080ab10a750a360a070989092508ce0885082e07940718069a062705b4054304d3046203f20381031102ad024901e50181011d00ba00570000) else (0x3880f105682a7c41700a90530290111c40bc04601000790340184040019d0058028012208e042dd30e203c412202e0166b10e20204082020d005802b414009f0488222aa83f81780bb05b826812207e00e0062e8026006e02200b8028009920910450226aa83f013c07c00f57e01b806402e00a0026803241600ad050024411de20cd054828013e091e203c419e0af0500246aa838015c06001755507002b00c002ce004e01a80cc06403000735815541fc0ce03f013b880b0057829813e08604256824411a0869f048823c109d80bb05802b4118086cf04f823c1099e0910478212bf15540255e09104782134019a0b0054828012208e8a04302135885040fa07903601a00a8041bc04901d80dc03e01d00cdd008e027813809802e01040777e8ba20ac054009788136034819c07c03800b5d204f027013001e00ac7009a03b010007c03a014d5e0e003501980c8060bc02000f207303401078814002080f0060020c6812805401a00820370178092fc07f03d01e40c205e01f00defc08003f81e80f204f01f00dff41dc0ec07583281760aabf01fc0f407903b01b808203e8e01840b603b0100074019c40a082000f204901800a40111803c812406e02000f80640111c02680ec04001d00d0067f41e20ee0740340161ac40f206a03481275885801f008003081780b40500107883941700b005482238181c80d4066032460092037010007c032014c0036010407602f01680a40412c03e813406002d0150077880bf057fa83c41ca0d006782c015fc407d02f817808f045f1028208003c81840aa03c01c008003b1c02e010404001d00a0033b51abcaa812e039019009e03e01d80c005e004ed46af037819009e02fa081d00aa03c01c00c8052005,0x13e613b6136d12fc12b31267122811d2115210f910ca108b103f0fe90fa00f560f170ed80e820e360ddf0db00d810d380d090cda0cb50c860c300c0e0ba80b530aed0aae0a570a0b09b40968091e08d4086e080a07a6075006ec0695063105cd0576052d04ee047b043203f3039c033902e202bf0269021f01a1014a00b000640000))) else (if page < 15 then (0x5c02dc1600a9052024410fe20cf058028013a0910445e010007f03c815406e0198e00ec04001f00e804400b1801c00dc04001f00c805001155038812808c00e00600290100064014006d621c403f01f00e1b80bc05d827412808c045e001fc0ec061027810407c0300178083b01600ad0550232e8046013809801c008002c008ed4741357df010007d03c817c0b603c01dd5408f0178076037010007c01c004e046af2aa04780c205401b80bc04001f0026002000f205702080f807803701000670010004902080e006e03001780b4053c08d5e16004001ec0ee06102f0140041e40e8068030813409204101c008003b7808c02dc10007902c00dc04a02000ce001fc0f206e02f010407803701040017008203e01e00c003a01a00cd540e2015c05a02000f8074032014aa81c40a080f006002f010007c0097c08e02000fa06c026808003a00ce202b80fe079027810406002f0076002000d004101d80dc05e0290045f810007f03c81780b603b01bdf810007f03c816c09e03b01bd540e204b825002f014804400d55025806c01d80c005a00c0035402000f204901800a4040019e205f823c08003f816c04001fe205f825c08003f819c06002f9e04d02080dc03e01d00d0067880e105802bc14009f0424b00d804d01800b405201d8c00dc05202000f806400b1c03e818404001d00d00523806102a80f004001d00d4700c204d016808003a019bc02000fe079030815406fc404001e40ca04101800a78807f03c819408202000a71023c02f010007c03200b8c017c0ae0370100064029c408f008003e019007002f5783800f205a02c80675783f80c205f02a013ff41e20ad05502441197c03e81e40d805b020c600c20490148074033fa0f105682a81480918e01840b603b00e80679f83f81f007e03c6af07001cc0c1c407f83c415e09104276b0e203f81f8020ba002d0128048014006bc02000f207603681940717e0aa81c4048809400b2e037013c07c02f015009803f7809402000f206701b80c0053740aaa13a08f016c07c03c01d808003e016,0x178f173916e3168c163515d11544150514af143213f61390136b130712941207118a110d108d10110f930f230eb30e400dcd0d5c0ceb0c7b0c170bb30b4d0ae70a840a2009bc095a090308ac085507fe07a7075006f906a2064b05f4059d054604fa04ae0465041b03d10388033e02ff02cd0283024401f801a1015500f1008d0000) else (if page < 16 then (0x3c41de0e4067f5703976a3a081cbfc1e20ef0727e83841ba0d6df06a033c13fb40d606a7503981c9c409d01b40d603e00d7102c013a04001e80c205b02800f8054020e203fc1d60bc057826b88033ed073fe046af06001e40c204f026810407c03c0107101c80cf05802bc123c407b02f8152096043f083341780b00548274123c20cd05802bc132091ce057027811e085e106482c015a0a004f8244115da8b4e06102d0164033dac2000f407402e00b204900ceaf09403f81f007e035019006002f014809376004f8813a03f816c05401d9d01f40b603e01d80a803f2c01e00c005a02300e80478813a02e816c07c02ae203b819e0b005782125004901c00c00520239400dc06002f0148054011e20e505c02c01520a6d621c403d81c00b7d58d621c40be05e027408003c81d00e005802a00e2000ff07d03841ae0be05bdf010007d03d01e409a03cd621c403d81c00cc064c6c5d10e203c405c02cbf45d109602b015004d01e00c005510018008002e011006001fc419a0b00500244110085e203c415e0a9e200f7880ad05482463c03e01d808003e01d00b003be81e80de06e03601ac0ca06202681298008002080f006e01f00c8050011c404e8264123c0c0fa07b0330190077c409701b806002f016809ae8155038812808e046013809801e00e006002b014808003355025011801b80c005202000c805800fc406002000f2058020809c040019afc1c408f00f804001f00c803800c004e2039819a0b00568247880b0054829010007902c0104040019ba01c40bc046015209104482000f206101068033c19a0b00548280123a00b0050025c122087ba411804f027013003801b808804001e005002000974013c09c04c020008203e01c00dc0600200045d004f026006e017e20170082030016808003a00ce1064826412c091,0x14e214b3149b14761447141813e913c713a5135b12d012861270125811cb1181113710e11098105c0ff90fad0f470eba0ea20e580e010daa0d600d160ccc0c750c2c0bed0b460aef0a980a4c0a00098d093608e008b0089a086a08060789071906e9069d0646058505050494041403ca034c02bf02690220017900df00a0003c0000) else (0x7101f00e004881e00c002e0146362e8871016002e014702357871023806102e015804001d00670235787102f817804001f40f206102a554011f102f011804001e40c202501000678813a03f81ac05a01adda1c40788380102041d806482e013209604a021f6c19a0bb04e825010bc08d5e07d03081740adc407703781a00cf063023ba083f81c007e0306b10e204781c20c003c810404001f00cf1015e0a9048e5c0e202b8122041018eed0e203e01c0081020dd008e027813804d01d808002997038810007883401800ae05602a0041bc0cc05f02ec1600ac050027c13809104270236183800be04f00fc7007802000e804c019740138098040017008203e0180080019cfc1fc0fc07c02040838d01d00b805802b8110037013f702f81760b705802bc11c0849601bc0d603c01800b40498d815c0ac05401040637e8ba20ac0540104063ac42fc08003f81e80f206102a00f806fac438817e0be0470100079038016c04001d00ceb12e81556fd17443880f101600a38817e04001fc0f205d02df6a3579740aabcf80472803400dc060029008801efd174438812805c02b01500a004c8250060017e203c4182091f206102080f80780300100074032008c6c5d10e202c0122041018d54027807c01e004f1073839017c0b705782a81237e03880f10328097c419a0b00578280132091e203fc1fa0f18003fc1e20e80680334161c4060027c132091e203c415e0ade2038413e099ba01c400f0070021c407e83981600ad0467032e815540d406603275734385f819c08003f80fae8071013a01e0084001c20cd05d8274123c20dd06b0277841ac0bb0500274119c404f8274123abc0e406a033019004400a0030012000f107703901a00cd05802a7c41de0e4057f0837c1a809fec074034019a0c90620264118088,0x14a3143f13f3137312f312db126a122011d4117e113510e9109210530fd30fa30f570f0b0ea50e250d9b0d4f0d050c850c390bd30b700b190acd0a810a010967094208f6089f086d085507fe0764073406b8065f062005bd057e052804f804a104640434040403c5037b032f02d60297024d021e01d501a5013200ce009f00700000)))) else (if page < 20 then (if page < 18 then (0x2000fd07883981760b0056824407797038810007883401800b10570244041e20ea07202e016e0b005482931b1744aa81c40a083c4070030016008003e01dc6c5d12aa071025c12808e04601e203e01c00c005202000e806402955038812808c00e0060029010006401555038814101c00c005e029010007c03b55038814101800b40540290100074033c409604001fa0f106482bc1220300168092000f107603401920b0057dd22d383e013c07800f5d22aa83e013807800e7083401980c905802801380990488213579740aaa0e00306340e204b825811807882a412204f02680f807003001000672e07101e209102080c71b174438812e078813c07c030014009ae815541f80f803e01e3b51740aaa0e00307883b81ce0d006602c01580a98003f41c20de06782641238d038809101700b38814104001fc0ec06b00d76b0e203d01c207e03e65c0e205001e20c004f0270123c407081e40ea06a03301680ac04c01f008003a01ae0610007e83e81e20bb03c81d40e406a8003f41c20de0680264123dac388141078838415e09c04c8244100041d621c40bc02000f207003401600717e8ba212805602a00700300130023c81840bc04f024810407c03c0180083b51bb4047740aaa0f807001e00c1da8d5e5d22aa82600312e08c00f807003001780a804001900a001eaa050407c03b01c00c005e02d0100074032014aa814101d80c005a02a010007400d1c02e00f004001d009f5635781cf8802d009804757871010007f03200e006002f015004e8207903280f007002d009f410e201f00f007203871028206701f00c005202400b6af0e205040f207001f00b40520138c81740aa03c01c00925806c01d80c005e02d0067703781ba0d906a034019e08e0276b10a082000fa07903401500760380100076000ff07703781a80be05d82df5887101fe07c0305f805402000f20490180080033c08d5e1c408f01840a802000f803af008003c81cc0b0038d5e0fe02f815009e01fd5e11e070015009e03e01d808003e01d0075d02aa801f1a1740aa81c40a082701220410158067b587102f00f807882000fc06f03380e35785e02500fc07c02000f806a03200dc060029c6c5d10e20244082031d121c40be03fc1e20e106802c010007d03d01e408203cc681c40560244056028,0x1a3a19c9194918e6184c177116f1167115f11566150f14c3147713fa13bb12fa12ae122e11e211a3114010e910aa105310070fa10efc0e7c0e250d980d250cb20c360c110bc50b790aee0a5409e109970972094208c2086b081f07bb074806fe06a7063705aa0546050704a1042e03e40398030b02e6026601e6014c0100004c0000) else (if page < 19 then (0x1c404001e409202901000665004902080dc05e0290126ae0e204b819c0ae054024408203e01600abb01760b0056824410d320910450227f41f00f107082ec15a0a8050026412203be106482c015a0a004c8247401600ad050026412208e8003841bc0d805d82dc15a0a004c8258123c20d505b8280132096e203c41c20ad050027813a091d621c40a082000fa079033019007c030017809b5887101c20c003e01e408202f014c001fe0f107403401600adf106782b41400910470222e8046013c09c04c016006f74018009e04c02000c2050027812408203e01c00dc040019aaa0cc06401300917e8ba21c409603b817c0b0057829809a030c681c407880b8059fe0f107603a01a00cd0587102f807d03c818405201de205040fa07903080e004001d00a7102f807d03c81980c806102b015004401d0097101f80e004f82000f806001700b0040011e205f023808003e81b00b802000ef102c013604001840b8057020809804155025003801b80c00520240088028009740aa81c40a0838413204101000478810007f83b81bc0ad04cf1015a0810208046aa071025c11c037013c06002f0100074023abcba01c40788204082011e20104062011ba21c407882c005c02c0146b12e8071023c0e103c810404001caa81c408f04700e4041010007c03a011aa8099048822400c004e205040e8038010007c03a005ba01c408f03840f205902b80f804001dd5e5d02aa8710282079020808003a01b00cf6a35797403880e106001e4082030008ca00ca03801b80c005e02900471023802000f807402800c9002200c004802000a00480180090f03c01c00d206602400480140060026b108c01840b4037010007c032008ba05540e20478238110070827013203e0180080023da8c6c5d10e205f825c0f103f81c809a04101800a0041e20c905c02c01520a4048eb10e205f82f007f03c81c00c205e01f00a6e8071012201c00c7030e205f82f00fe07c01e40b004902080bf2f974838814107f03f41f00e106402701300590208083b585e01fc0f804001d00b0037fd07883841a00cd05d82c3b587102f00fd07082000f207403400e35784781c0054027810407601f00e803a040fe041c6c554057027809e00f0024001fa0f107083341760a0048dfa2aa071015c0ac054027012207802080f806002ced46b02aa07102000fd07883841600ae04881fc0f004101f00c3c41d40e405b82c01520a4,0x1b951b3e1ae71a5a1a1119e21958190218ac182117d8177416da1667161015ba156114a0146113d41395133f12e8127711df115410e310650fe50f720f1b0ede0e510df80dc80d6f0cfc0c7c0c300bcc0b4c0abf0a3f09db0984091508970824077d06c9067305e605a7051a0466040003aa032a02aa0288022f01cb012400560000) else (0xba41c404f024403c01c00c5d00e20384122078024810406002f00f80723c0e106f833c16e0a004c80f807602000f80778814104001e40d00490100066f008003c81a00aa04901c5f82aa071012204101800bc03e019cba5d00e2032013c09c04c0200082030ba01c404f027013004f0248106c0080030813c09a02000f80776183f81c005f027807ee8046013809802c0104011ac42fc0d404001fc0f206402a00f805e01f8f017809e03e017808003e01aed60fe07c03000dc05e02080f006fabc23c0e006a015009e03e01b80bc04001f00ceaf070017c0a804f00feaf08f03800a804f01f00ec05e02000f80763804d01d808003e01d00cc1010e890e203c41c20cc05b82c015e0ac0500274123c407e83c41c209d048f083401980c905c02c014009c04c82478810007f83c41c20cc05c02bc1500a004c8247b51974ba21c40a083c41c20cc05c02bc1500a004c82440fc03e01800b7b59d04d5e6362e887102f817809704a01e20e005b82b815008003c8180082030ed61c40bc03c41c20b7050026412208504078838419e0ad04c8247819ac438814107c03c410006002080c005e02dc6c5d109704b02500f1068032416e0ae056028012203e01e00ec06e030016e362e884b825812806802b81580a8050024407c03b01b80c005bac0d0e12e07883241520a004e824407c03b01800bc05bcfc1f00f1070835017c0bb05b82bc13a0910408104077a00b0057828013a0910446202a413a091042eb10e20504100079038010407c03001680a7c41920b7054824410b00070837819e0cd0500267b59a2438817e07883841aa0a004001f00f203eba61c40788104063fe0f1070834017c0bb05b828013e09a04880df9f83f01f00f1070834017c0bb05b828013e09104081040760378003fc1e20e106802f81760b7050027c12203b01bf883a816e0b0054824410bdac3880f80788204083a2438814107883841a00b0050027c122080032013c083a2438814107883841a00b004001e80f204f020f101c20d4050027c11d97c2820ce04001780a8041c6c5d109402b81580a801b80c00118d8ba212c05702b015003b00678833c1520a004e82479f83f81f00f107403401600ad0408107b587102820fe07c02000dc03e01800bc04dc4078833815009804881e009c00ae0617c07e02000f206c033019007803bba01c406002440440170050013b5871026c0fe07c00f804c016ba01c4070815402bc407f83c41a00cf064827c12c084d621c40bf02000fe07903801a40c806102f00fae8071028203e01800bc04001f0070013880e706b82f81700a6043f102f20410100046e807102300250100070020008,0x1e401de71d5a1cc21c5e1c071b941b141aae1a4a19fe19a5191818b4184117a7175b16ce1677166315c9157f1502146a1382128011f311aa1110101b0f4d0e990de50d8f0d530cc60c7d0c260b8c0b4d0ab609e8094308ed08a107ed0753070906b0063d05d7058e050e048104100390032a02c402850214017a00fa00a300660000))) else (if page < 21 then (0xe204001fe0f107203841a9a20bf21c406402b81580a804f0270130080020f6a35797e038814106002b015009e04e024407c030010714122041f107602b414809d048c001fa0f107703901a00ac0548247c41b00cf05b82c015a09904a024411c08dff07203801a80cf064031c1800be05d82dc13e09c04c0083f81f00f107703801a00c906002c0152091f106482a414c0919603b81a00c905c02a412204101780b4019abcba057e2aa84601c007901c00800332e02780f806002f011eaf07f01bc0c804f017d54094030008203e01c00c005202400e8064014004aa811e02f013c07c037010007c014004f00488106e81550388141060024407c03001680a404001f00ef023578710100079038018409804101800b40520240110074036010006dd02aa81cf8813a09601ac07c0300168090035740aa81c4094047818009101f00c0052024010007c03a00a0027102820e006002b012207801f00b805802000e806388080034010406002e01680a403e01d00900438814103901a80cc06401800b404402000e804800dda8d5e5d00e205041c00c0048807403200a00271023811807002bc12207801700b003a019e204702300f807002b80f002e01000740338d0ba01c404882000b6041018007403374038809e030010406002e0120074032010d5e5d02aa07101c007902080c005a01d00cc701c00ae05401580a803b01700a003a0198e038015c0ac02b015007602e016007403374038809e03001580a804101800b803a0190086342aa071015009c048810406002f00e80671b1744aa81c409704a02300a802780f80700300178080033dac3880e1068028013e07e03e76b0e203841a00a004001f40f20410180074033c4070833c13e091a082dc10007902a80f0070037019008003a019e204b023c11807082b813a09103c016809203e01800b804001f00cf102820e106482b813c09103c010405c01de2050410007d03c81ac07c01abf45d10e2024410007d03c81ac082030017f0235797e83880e1057024410007902080c005e01f00cdf82aa071012204101800bc03fda8d5e1c404001fc0c804101800bf880c804881e009004101800bc03e01ce046af0e2050410007902d0104033fa0d505d827412208be2018409e04101800bc03fc0838809102a013c082030017807c03374038811e070832413c091027810403e01de205040b604100f80740334105e0274122080030815c07c037010007c033abc3881410700244100078030816807c02f010007c0380199d01ac0b603e01e00ec05e01a8c01e40c203700f80740337e8ba25540e2050412203801800bc04001f00ef1028208003e815404001da0838419e0c905b826412203e01d808003e01de20504100074020807c0320058c012406e02000f8074033c08d105d00e2032012204f02080c005e01f,0x20281fd11f371e831e601e171da61d1c1c5e1bd41b981b0d1a8d1a4319f7195018d018ae1807171f16fa168915bb1516147e13d9133f12b4122911a9111c108f10040f790edf0e520d910d2b0c910c540bbc0ae30a5809f4096708b3084d07da075c06e906a0064905c9053c04e5044d038c032802d1023701e0014800e4008d0000) else (if page < 22 then (0xcbe0ef070024410007c020eaf0e205041fc0f807002000f003e010007c03b74038811c04f024404001800a0033b01a00cf066831012208bd5e14107002dc10007902780f807603801b808003e01d00b803b5785041f80f807002000f003e01d80dc04001f00ec041e20ed07203341700b705802a4111c407f83c41dc0d006682e01600ad048f883b81ca0d00668324161b40d406482dc1320940446282b813c091020c001fe0f1072037817c0bb05bdd00e2047813c09101f008003001600765f070033812208003e0107811abcba01c40a0838019209e04c824411003e0106b10e205e01c007903b01680adda8d5e10006802b81580a804f026412204101870232e87101c00c8040010406001f00eeae097047819c0b705702b007c03b01b80c004001f00d76b0e204041e20e10105d00e2047013c09102e0080030014d6012e08f03381980b705702b009803e01d80dc06002000f806b1b03401600ae05602a014009e04e0260122080020eb10a0838015009e04c0244100041d5e0ff07002c415c0a004f0260122041d5e6362e803f01c00ae05602a013c09d04c02441000410185d0058828013c09c04c02441000418c03841b20c905d828013a038010006402d00078839019a0c905b82c01520918003c41c80e106482dc1600a9048f6907e024410007a03281040600290137101e20cd06482c015a091f107583701a00cd048822f1b17442820ae05602a012207c026010406001cba00fe07002b81580a804f027413009104001040610107f03841920b1057028413c0980488107b507102820ce06002b015009e04e024409c03e01800839f85e01fc0fc07c02000fc07602480e35783f81a00b00548244118088040013c08203001780b75797401fc0e004f027413009104001075817401f80e006a033815c0a804f02741300910420200082030e203fc1dc0d4068033c19a0910426b035797401f80e006a033815c09e04e82601220840400104061c08d5e5d00a0838017809e04e826012208001f00ec06e020ba011e04f027013005e01f00ec06e020ba011e04f027013003e01d80dc04000ed6214107002440fc041ba01c408f027812205e01f0080030016c6c5d10a0834015c0ac054028012203e01d80dc06174023c09e04c00f806e02000d003a020e106402c415c0a104f0244083740388141067827812208f01f00c005e020d605d109603301580a801e00c0055dacd5e5d107002b81500910400180082030e106682ec13a094048f6a06402c415c09e04e0260122080020e362e884001a00ae05602a0122041ed617807e03e00ec058020eae0e204b01980ae05602a3b599742f010007f03e01e20ec072034019008003a0138070037ed617c07e03e010007a02e00f2e8047813a098048817808201ad0c12806402b81580a801c00dc0618d8ba212e05702b015004f01f00ec06e030,0x209020371f9d1f2a1ed41e061d5f1ce11c631c0d1bb71b7b1b171a971a3e19971931189718171763171716a415d6152f14bc143c137b1308127d120c119b111b10c4106e0fd40f2d0ea20dee0d6e0cba0c3a0b6c0afb0a2d096c08ec086c082007a006f906860615058805150488043f03bf034c02f3029a01cc01660100008d0000) else (0x3b51b68ba01c40a084701c20d006603001760b805b82c015a0a004f027013209604882100ac04101d808003e01d00bdd00e204701c20d006602c013c0990488220108020d605d107f03f019c0ae054024410004101678834016e0a90500264122037ed4141068033015c0ac054028013c0990488106020e006802b813c09904881071b174438814106602b81580a802080c32f83f41c00d006402c0122080020dd007f03801980ae04f026412c091044020008200cd5e14107f03e01c008003a016007c03b01b808003e01dba00fe070033815c0ac04f024410007802080631b17442500ae05602a00d004101bdd00e2047013c09102e008003000c80834019a0ae04f0264122041,0x83e06c70620059305300496043203b2033f029801e4014a00d700640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1422 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11086 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000002000000001000000000000002000110010981200152420010000000000040000208000001a0800000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11087 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11087 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11087 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11087 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11087 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11087 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11087 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11087 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11087 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11087 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11087 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11087 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11087 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11087 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11087 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11087 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11087 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11087 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11087 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11087 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11087 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11087 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 14, refAt (1408+i.val)<11087 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1422) : refAt i<11087 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11087, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1422) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11087, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1422
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5853c8039606ea00e584ed8039606ee00e5810a80396094200e580408039615d600e582d28039607b200e5852f80396106600e581b88039601ca0169821b805a60422016980d4805a602d2018980f08062602b2018980c280626086a018983c6806260d92018980e6806260fb60189857280626154a018981b080626110a0189843e8062606ba018981c680626050a0189820180626022606c680c2c04ac030b01890216405a614be0169853c805a61066016982d2805a601ca0169821b805a60422016980f5805a61602016981ba805a613b6016981bb805a6042a01698250805a607b2016981b8805a615a2016981b4805a606ca016981b0805a61092016980a9805a6153e0169855e805a603b2043480a9c085402a70a7900a9c0dd402a709db00a9c0ddc02a704a100a9c2c0402a70ad100a9c0da402a7036500a9c0d8402a7084900a9c297c02a7083300a9c2aec02a7043500a9c2b2c162100e5853c8039606ea00e584ed8039606ee00e5810a80396094200e585758039606e200e581688039614be00e584198039606e600e5810980396036200e585518039606d200e581b28039606c200e581ae8039601ca015380f08054e02b2015381908054e030a015381c68054e10fa015381968054e022a015380898054e0d8e015380908054e02a60169820f805a60406016980cf805a6033a0169824b805a603ba08fa80a9c06d402a7015300b4c066402d3042f00b4c05a41201040380908100e14f2040381ba8100e00a6040381b98100e06420403852f8100e02b2040381b88100e05a2040381ec8100e1066040383d58100e13b6040380e68100e0622040381f08100e085e040380ef8100e0406040380da8100e0806042780ee8125a065b00e50196c0784065b0a790196c0dd4065b09db0196c0ddc065b02150196c1284065b02130196c2a8c065b03690196c0d94065b03610196c297c065b01590196c0614065b087d0196c0d74065b038d0196c0dcc065b03210196c19e4065b0b010196c2bac065b08330196c0f94065b06990196c2bcc065b09570196c0654065b07f10196c06f4065b02850196c10d4065b012d0196c0c9c065b042d0196c10bc065b01450196c138402c50285853c80a1606e60285819080a1614be028580ac80a1606e20285816880a1606ea028584ed80a160f5e0285820980a1603960285809080a160c220285836380a1603ba077e80c2c0394030b01e100c2c29e4030b037500c2c276c030b037700c2c0854030b04a100c2c084c030b0aa300c2c0da4030b0a5f00c2c06c4030b067900c2c2c04030b008100c2c01f4030b0aeb00c2c0dc4030b02d100c2c1694030b03d900c2c20cc030b03e500c2c0dcc030b066500c2c19b4030b078500c2c0cb4030b01c700c2c0454030b011900c2c044c030b076b00c2c112c030b04d500c2c1b1c030b032700c2c04ac030b01d100c2c0ad4030b077100c2c07d4030b01850142c2ab4050b02850213c2384084f03630213c0df4084f03670213c0e1c084f06a30213c02d4084f09e3043f40a1614f2028581b880a1605a2028583c280a1606ea028584ed80a1606ee0285825080a1600fa0285833680a1608960285816780a160ed60285833280a1604260285855180a1614be0285841280a16020e0285806680a16010e0285804080a160b4a028581ec80a160f56028581b980a161556028581b380a160a1e0285856d80a160a160285832780a1600f20285835180a1608f202848196c0c84065b01590196c1a64065b0af30196c255c065b01950196c1fc4065b01bd0196c06e4065b03270196c04ac065b04130196c10b4065b042f0196c0514065b04e100b1406e6086a01b98552806e6039a04168072c29e401cb03750072c276c01cb03770072c085401cb04a10072c084c01cb0aa30072c0da401cb03650072c0d8401cb0a5f0072c209401cb01eb0072c2c0401cb00830072c01f401cb03710072c0b4401cb03d90072c20cc01cb02070072c212401cb00e500dcc19b40373078500dcc06e4065b01c70196c1e1c065b044b0196c2b34065b03670196c0d8c065b035f0196c0d6c065b050d0196c1f0c0a2100e581ae80396010e00e5804280396010600e583d58039606ea00e581b880396039e00e581ab80396153e00e584ce803960afe00e581c680396071600e5835f80396071e00e5821a8039600a600e58316803960f3a00e582cf803960c4e00e584258039603b200e58153803960a6200e58072811c203730a7900dcc0dd4037309db00dcc0ddc0373021500dcc12840373021300dcc2a8c0373036900dcc0d940373036100dcc212403730b0100dcc020c0373007d00dcc2bac0373037100dcc0b44037305a500dcc297c03730b1300dcc06e4065b01b70196c2b3c065b03670196c2a0c065b041b0196c10a4065b01f10196c0cb4084f09610213c109c1637012b058dc061408590acf853c82b3e06ea0acf84ed82b3e06ee0acf825082b3e04260acf855182b3e06d20acf81b282b3e06c20acf842482b3e14be0acf841282b3e10660acf856682b3e086a0ace8589c29e4162703750589c276c162703770589c0854162704a10589c084c16270aa30589c0da4162703650589c0d84162708490589c297c162708250589c2c04162700810589c0dc4162702d10589c0f64162708330589c1eac16270b110589c04ac16270acd0589c1084162703670589c0734162703630589c2a741627035f0589c01d41627050d0589c160407c10b11858082c46042a0b11852f82c4614f20b11841982c46086a0ad28580c29e4160303750580c276c160303770580c0854160304a10580c02041603007f0580c0f6416030a5f0580c20cc160303730580c0dc4160301d50580c1e84160303230580c2c0416230b110589c0534162701bf0589c070416270ad90589c15141627036b0589c0f5416270b150589c2c4c163701e5058dc055c163709cb058dc25c4163707db058dc073416370b17058dc199416370919058dc2b9c163701d3058dc00c41635) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18980408062600fa018982d2806260fd2018983d58062607ca018981ba80626039a0189834580626153a0189822c806260d8e018980eb8062600f2018980fb80626038a018980a7806260616018983bf806260fc2018980b18062614da0189818c8062606360189810580626037601898270806260c6a018983d28062600e2018980fa80626057a01898543806260cc2018982a28062606aa01898554806260f2a018981b38062605660189834a8142a02d30a7900b4c0dd402d309db00b4c0ddc02d3021500b4c128402d3021300b4c2a8c02d3036900b4c0d9402d3036100b4c297c02d3082500b4c039402d30b0100b4c021402d30a8b00b4c212402d30b0f00b4c2b3402d30acf0588403961602) (ReplayFast.packedGroup 2 0xc4c0dcc0313032100c4c05640313008100c4c20cc0313037700c4c0dd40313037100c4c1a64031301b900c4c1fc4031301bd00c4c0624036b042100dac04b4082d018984de8062606ee018981938062606e2018983c2806260cda018983328062606e6018981908062602b201898412806260cf201898083806260112))))
def a0 : List (Nat × Nat) := [(114,0x101070034019a0ae0560278122041), (169,0x17402020fe070034015c0ac0540278122041), (180,0x2020ff070034015c0ac0540278122041), (194,0x3f41d80d0066831013a091), (196,0x2e807102820ff07883981c00d006202b81580a904f026012208804000f8070020), (220,0x174023c0e0068030016009e04e026012208801f00ec06e020), (322,0x1a00cd0548280122088040010405e02d), (513,0x80834019a0c4054824411e08b02080c005e02d), (1408,0x4041a00ae04f0264122041)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3822c8030e0e4600c3801f8030e00f200c3803a8030e0186016984c3805a61532016980e1805a6056601698557805a612f60169827c805a60e4a016980f7805a60a9a0169839082842018703690061c0d94018703610061c1eac0187050d0061c0e3c0187035f0061c1444018703630061c23d4018703670061c0e04018706e10061c173c0187083b0061c030c02d304ed01bc4054e02ae015381bb8054e0bde0153818b82bc201cb0b010072c29e401cb03750072c276c01cb03770072c085401cb04a10072c03f401cb00870072c021401cb007d0072c2bac01cb03710072c0b4401cb05a50072c0f6401cb0a5f0072c20cc01cb07ab0072c0dcc01cb00e500a9c05a402a7043700a9c06a402a7015300c4c07840313015900c4c0c8403130189010cc0d5c0433035b010cc0d7c04330363010cc0c6c04330361010cc0d7404330885010cc21f404330359010cc0e34043302190116c014c045b01c70116c0454045b01130116c1b1c045b01c90116c0c3c045b030b0116c2874045b022d0117c08bc046302310129c0fac04a702cb0129c0aec04a702c70129c112c04a7065d0129c0d540dd102318129808c60c3602548117c29e4045f03750117c014c045f09db0117c0ddc045f04a10117c042c045f00850117c0204045f007d0117c297c045f08330117c1eac045f03710117c1e8c045f059d0117c0b2c045f03eb0117c0e04045f06670117c15d4045f073f0491408b614f2022d81ba808b600a6022d81b3808b613b6022d81bb808b60942022d81b8808b605a2022d83d5808b60bb2022d8116808be0576022f8164808be058e022f832f808be0ea2022f81c1808be0cd2022f845681b32045b0a790116c0dd4045b00530116c276c045b03770116c1284045b010b0116c03f4045b00850116c0dc4045b02d10116c1694045b03d90116c297c045b08330116c1eac045b04970116c0fac045b03810116c08bc045b022d0118c08c4062300eb0188c1c240623072d04f440c2e14be030b853c80c2e1066030b84ed80c2e0616031180e580e9a061f00530187c0734061f030f0188c0c44065b062d0196c1144065b01df0196c0814065b07c10196c2364065b06ab03f840c2e14f2030b81ba80c2e13b6030b81bb80c2e0942030b803e80c2e00fe030b81b880c2e05a2030b852f80c2e1066030b83d580c2e0c22030b816580c2e0576030b816380c2e0f12030b83d180c2e125205d0810cc29e40433031b010cc0d8404330885010cc0c2c043309bd010c40c6e14be031b80ac80c6e0422031b853c80c6e0b4a031b841980c6e15fe031b853782c32061703570185c0d6c0617035f0185c0d8c061703670185c29e4061703730185c0c8406170a5f0185c0564061701e10185c0dd4061709db0185c0ddc061704a10185c021c061700850185c0dc4061702d10185c0f64061708330185c1eac0617035d0185c21f40617038d0185c014c061701b50185c0774061706110185c0fac061701cb0185c108406170ab30185c1b3c0a090219853c8086606e6021981908086614be021980ac8086603c2021981ba8086613b6021981bb808660942021980438086607b20219841980866086a0219820b808660826021981dd808660612021984dc80866161a021981b08086606ba0219843e80866036a038c80c4c054c0313016900c4c2c0403130a7900c4c0dd4031309db00c4c0ddc0313021500c4c12840313007d00c4c0dc4031302d100c4c1694031307ab00c4c19940313066d00c4c1e1403130189010cc071c04330119010cc1ddc043304d5010cc1dac043302b3010cc2ac404330367010cc0d8c0433050b010cc0d7c04330861010cc1a8c043300b5010cc1434043308bd03a84062614f2018981b98062602a6018981908062614be018980ac8062602d201898072806261602018981ba8062613b6018981bb80626042a0189825080626010e01898042806260102018981ec806261066018983d58062606e2018980dc806261562018981b3806260a2a018981b18062606be018984308062606b601898286806260afa018982898062607d6018980ee806d202a7016900a9c039402a70b0100a9c29e402a7037500a9c276c02a7037700a9c085402a704a100a9c2b4402a7015300c4c0da40313036500c4c0d84031308490587405a601ca01698580805a614f2016981ba805a613b6016981bb805a6042a01698250805a6010e01698042805a600fa016981b8805a605a2016981ec805a614be01698419805a60f56016981b9805a6042601698412805a61546016981b4805a606ca016981b0805a606ba016981ac805a602d2018980f08062602b201898190806260312021981ab80866110a0219843e80866071a021981ad8086600a6021981af8086606c6021981c08086607d6021980ee8086605960219815d80866058e0219848e808660efe021981be80866036a021980e380866022a02198363808660392021980de808660f4602198249808660cba021981aa81ba2037b037500dec014c037b07ab00dec0214037b03eb00dec0aec037b065f00dec0b1c037b02cd00dec041c037b05d900dec0e0c037b075100dec1b34037b05d700dec12bc043101bb83c4806ee0d7201bb834a81742036b015900dac1bf4036b01df00dac18b4036b01cd00dac1084036b041700dac04b408690189852f8062602d2018980ac8062601ca018980d88062611b20189853c80626104a018985808062606ea018984ed8062606ee0189810a8062609420189803e8062615d6018981b88062605a2018982d28062607b2018983d5806260cca01898336806260f0a018980c4806d6038e01b5808a806d6023201b58089806d60eee01b5826a806d60ed601b58363806d603a201b58193806d6023a01b583b8806d603ea01b580da806ee06ce01bb81b1806ee0a1601bb81af806ee0d4601bb805a806ee06b601bb8286806ee117a01bb8430827d2036b066d00dac041c036b0aa900dac1514036b037900dac0db4036b0a8700dac04040e41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f83368007e0cca001f81bb8007e01ca001f81928007e0f52001f81ba8007e13b6001f810a8007e0942001f807e8007e0116001f80418007e0102001f803e8007e05a2001f82d28007e07b2001f852f8007e1066001f83d58007e0186001f80e38007e0f0e001f83d18007e0aae001f81598007e056a001f80b48007e130e001f83938007e0f86001f83a88007e003e0189852c806260cde018983808062614260189830d8062604b2039e80b4c29e402d301cf00b4c0dc402d30b0100b4c1e1402d3066d00b4c297c02d3083300b4c0f6402d300c300b4c071c02d3060500b4c276c02d3037500b4c0ddc02d3021500b4c128402d3007d00b4c260402d3066500b4c135402d302d100b4c1e1c02d301b100b4c209402d300e500b4c1ea402d30ad100b4c0da402d3036500b4c0d8402d3032500b4c055c02d3010700b4c020c02d305a500b4c143402d3038f00b4c0d7c02d3051100b4c0d8c02d3046300b4c0d9c02d301ff00b4c2aa402d3041f00b4c151402d3020300b4c0de402d3036d00b4c1c6c0e4100c3853c8030e06e200c385808030e0f0a00c383368030e0cca00c3852f8030e01ca00c380d88030e02a600c384128030e042a00c381ba8030e13b600c381bb8030e094200c383d48030e15a200c380ab8030e03ca00c380838030e010e00c380418030e010200c3803e8030e05a200c382d28030e07b200c384198030e0f5600c380dc8030e03b200c380948030e084200c380e68030e153a) (ReplayFast.packedGroup 0 0x1f853c8007e06e2001f85808007e0f0a))))
def a1 : List (Nat × Nat) := [(15,0xba010107f83801a00ae04f0244082030), (114,0x8083801a00ae0560278122041), (169,0xe203fc1e20ee068033415a091), (218,0x12e07883801a00c005c02a414809e04c024411003e01d80c005e02d), (221,0x5d208e046013c09c04c013409203b01c00dc04402000a0028010004), (222,0xba41c40a083f01c009e04c020009a03001780b4040018), (397,0x65f07f03f41c00d00548244100041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f839a8141a026303690098c0d94026303610098c1eac026303750098c14340263038f0098c0d7c026305130098c1444026303630098c0b04026308f50098c0e040263005501f5404760256011d80c1810b201cb001f0072c038c01cb014b0072c2c0401cb066d0072c199401cb0a790072c0dd401cb09db0072c0ddc01cb02150072c128401cb007d0072c2bac01cb03710072c0b4401cb00e5008ec26f4023b011d0098c071c026301130098c1ddc026306c70098c07440945011d852f804760296011d84cd8047614f2011d81b9804760642011d81bb80476064e011d81b8804760f0a011d8336804760cca011d84ed8047615b2011d82a28047607aa011d80df8047606ea011d810a804760942011d8044804760102011d803e8047605a2011d81ec804761066011d83f4804760f56011d820980476082e011d808e804c6039a01318363804c6153a0131822c804c6038a013180a7804c60efe013183c5804c6061a013180eb804c603ee01318536804c6063201318220804c6031a01318407804c6087a01318105804c600e20131815e804c60cc2013181aa804c60f2a01318502804c605660131834a804c609f201318285804c605be013181b3804c6112203868072c007c01cb00e30072c052c01cb0a790072c0ddc01cb03270072c076401cb0b010072c19b401cb06650072c276c01cb0a5f0072c2b6401cb05450072c0f5401cb03690072c0d9401cb03610072c0dd401cb02150072c128401cb00850072c020c01cb007d0072c0dc401cb02d10072c1eac01cb01cf0072c212401cb00e50098c071c026307770098c2604026301d10098c0acc026305ab0098c128c02630a8b0098c1bb40263083b0098c2a0c026307510098c0e040263038f0098c144c026305110098c0fac02630055047a4039613b600e5852f8039614f200e5800f8039615b200e582a28039607aa00e581b48039606ca00e581b080396109200e5807180396029600e58580803960cda00e583328039606ba00e581ba8039606ee00e5810a80396094200e5804280396010600e580408039600fa00e581b88039605a200e581ec80396106600e583d580396068a00e5820980396082e00e583be80396151600e5808e80396024600e580e680396086600e5841d80396153a00e5839180396038a00e581bf803960eea00e5803a80396056600e58283803960b3607a28071c29e401c703710071c2c0401c707850071c19b401c706650071c297c01c7001f0071c06fc01c703750071c276c01c703770071c085401c704a10071c020401c7007d0071c01fc01c702d10071c0f6401c70aa50071c198c01c706c10071c258401c70aa70071c1dac01c701cd0071c0fec01c701f50071c07c401c701f70071c071c01c701cb0071c104401c705290071c2ae41535001f85808007e14f2001f81ba8007e13b6001f81bb8007e042a001f82508007e0106001f80408007e00fa001f81b88007e05a2001f82d28007e07b2001f852f8007e1066001f80728007e03ca001f83d48007e02ae001f85688007e06d2001f81b28007e06c2001f81ae8007e003e00e3821b8038e035200e384bc8038e02a200e3821a8038e01c200e381ab8038e107e00e383da8038e110a00e382bf8038e06b600e381af8038e06c600e381b38038e075e00e382ac8038e01c60131820b804c60dce013180e3804c606fa01318495804c60d4a013181bc804c6144607128071c0d9c01c703af0071c156401c70a790071c0dd401c709db0071c0ddc01c704a10071c021c01c705a50071c0f6401c701cd0071c04c401c704730071c0e1c01c70a650071c038c02c3072b03894054606ee015180ab8054612f2015181ba8054606e601518094805460c060151853b805460e3a0151840c80546030e015180be80546062e015180b08054602a2016984c281fca01c307850070c06e401c301c703b54007e042a001f853c8007e06ea001f84ed8007e06ee001f82508007e1602001f80728007e0f52001f85688007e06d2001f81b28007e06c2001f81ae8007e14be001f80ab8007e03ca001f80838007e01fa001f80438007e0106001f81b88007e05a2001f82d28007e07b2001f84198007e0f56001f84128007e0362001f80a98007e003e00e181ab80386107e00e183da80386110a00e182bf8038606b600e181af8038606c600e181b380386070200e181d7803860ab200e183f38038601c201698061805a6086a01698096805a60842016980e6805a607be01698239805a603c60169803b805a600b6016983b6805a60c5201698561805a6110e01698101805a603ba016983dc805a60ad601698313805a606f2053c8070c0d8c01c303670070c0ebc01c305590070c1f9c01c301570070c041c01c300830070c169401c307ab0070c0ddc01c303750070c0dc401c301c70070c109401c304610070c24ac01c301ff0070c077401c302cd0070c107c01c303e90070c12ac01c302030070c068401c307f10070c1bb401c301fd0070c0df401c306a50070c0de401c3037b0070c154401c300ff023d4030e06ce00c381d78030e0ab200c383f38030e14be00c380ab8030e14f200c381ba8030e13b600c381bb8030e094200c380838030e01fa00c380438030e010600c382d28030e07b200c383d58030e06e200c382098030e082e00c3836b8030e039a00c380988030e07be00c382398030e070e00c3803b8030e00b600c380708030e158600c384438030e0aa200c383dc80de2003f0a5f000fc29e4003f00e5000fc06c4003f0153000fc2094003f0215000fc0dd4003f09db000fc0ddc003f04a1000fc2c04003f07a9000fc2b44003f0325000fc055c003f0107000fc0204003f007d000fc01fc003f05a5000fc0f64003f07ab000fc0dc4003f0665000fc19b4003f001f0061c2384018703630061c0d9c018703810061c2774018706630061c04a401870aa90061c1514018703790061c0db4018707b90061c01e4018701010061c2a74018707210061c0734018704d50061c071c0841) (ReplayFast.packedGroup 3 0x9db008ec297c023b0a79008ec007c023b0ad9008ec1514023b03d5008ec0da4023b0365008ec0d84023b00e5008ec2214023b0357008ec2c04023b0375008ec0ddc023b0215008ec1284023b0083008ec2bac023b0371008ec2b4c023b0b05008ec267c023b0a7d008ec0644023b01ff008ec071c083500e584ed8039614be00e5853c80396003e00e5856c803960a8a00e581ea8039606d200e581b28039606c200e581ae80396160200e581ba8039606ee00e5810a80396094200e5804280396010600e5803e8039615d600e581b88039605a200e583d5803960cca00e583368039601c600e580728047603d2011d80ac80476036e011d808e8053e1516014f841d8053e0262014f82ce8053e0ea2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14f81bb8053e042a014f82508053e010a014f83d58053e050a014f85798053e031e014f82168053e0396014f80938053e0242014f82328053e0d8e014f80ee81dfa023b) (ReplayFast.packedGroup 0 0x14f853c8053e06e6014f81908053e14be014f834c8053e06ea014f80298053e13b6))))
def a2 : List (Nat × Nat) := [(15,0x4041c00d00570278122041), (97,0x1ac0d0e0fc06802b4140091044020009a04101800bc052026), (112,0x2e804782300e0068030016009e04e026012203e01d80e006e020), (113,0x2e804041a00ae04f0270122041), (114,0x2e804041a00ae0560278122041), (142,0x2020d005802b81580a804f0270122041), (152,0x1ac0aa81c409604a02300cc05702b015003801800b8040019), (167,0x101070834019a0c405802a412208802080c005e02d), (168,0x7101fa0f107602b413a091)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16181b18058600460386800ec0754003b0a79000ec0dd4003b09db000ec0ddc003b04a1000ec022c003b0085000ec01fc003b0665000ec198c003b0037000ec007c003b0371000ec0b44003b05a5000ec0f64003b0a5f000ec20cc003b07ab000ec216c003b0363000ec0d9c003b0adf000ec0de4003b00e3000ec0da4003b0365000ec0d84003b0161000ec0e04003b085d000ec0b2c003b02cf000ec0adc003b001d00b4c006402d304db00b4c0fac02d30a5700b4c117c02d3061100b4c2c0c02d302bf00b4c036402d3038f00b4c031402d3099100b4c144402d30609035b405860cca0161853c8058606ea0161801b805860b4a0161800f8058614be016184198058613b60161842d8058606c6016181b38058615be016181bc8058601c6016181b48058606ee016182508058601fa0161804580586010a016180418058600fe016185758058606e2016181688058607b2016181b980586040e016180b0805a60c1e0169826d805a602d2017d8160805f60e06017d8452805f60b82017d852e805f614ae017d840b805f614b2017d81f8805f615ba017d80e382b8a02d3037500b4c136c02d3008500b4c01fc02d3060f00b4c0da402d3036500b4c0d8402d305a500b4c0de402d3036300b4c0d9c02d3010700b4c03f402d3008b00b4c020402d3003700b4c1eac02d3037700b4c0dcc02d3037100b4c144402d3038f00b4c1d4402d3005300b4c261c02d3088d00b4c296402d3066f00b4c0d3402d3061300b4c008c02d304f700b4c083c02d301cb00b4c0e1c02d3016900bec0db402fb082500bec068c02fb065500bec110c02fb063b00bec2be402fb031d00bec0cf402fb033f00bec25dc02fb0aed0544405a60f56016981ba805a6006e01698398805a610f2016983e6805a60e66016982e58125202c3036500b0c0d8402c3035d00b0c007c02c30a5f00b0c29e402c3083300b0c276c02c3085b00b0c0d8c02c3036700b0c2b7c02c301d500b0c020c02c3007f00b0c199402c3037500b0c00dc02c30aeb00b0c0dc402c302d100b0c1eac02c3051300b0c141c02c3038f00b0c011c02c305a100b0c23cc02c3001d00b0c1b7c02c30afb00b0c2b5c02c3073300b0c072c02c301f500b0c0db402c301a30216400760596001d81568007606ca001d81b08007606ba001d81b18007606ce001d80ea800760106001d83328007614f2001d81ec8007606e2001d80e78007613b6001d8289800760a0e001d81c7800760f86001d84c38007612fa001d80e380076053a001d800e80586124e016181be805860b960ae28072c021401cb007f0072c198c01cb060f0072c199401cb03750072c00dc01cb00530072c261c01cb06130072c073401cb01cb01d34038e14f200e381ba8038e13b600e381bb8038e094200e380858038e01fa00e380408038e07b200e381b88038e0aea00e385518038e09ee00e3839f8038e01d60ae0800fc29e4003f0371000fc0b44003f03d9000fc0ddc003f0375000fc297c003f09db000fc0854003f04a1000fc01fc003f007d000fc020c003f0087000fc2c04003f001f0071c2b6401c705450071c0f5401c703690071c0d9401c703610071c0d7401c703590071c039401c701e50071c1ea401c7011d0071c038c02c3035700b0c221402c3083f00b0c1ed402c3057f00b0c0d6c02c3035f00b0c0d8c02c3036700b0c152c02c3054700b0c048402c3038100b0c053c02c3016100b4c1aec02d305d300b4c197402d308f700b4c0d540d99016181ea8058606d2016181b28058606c2016181ae8058606b20161853c8058606ea016184ed8058606ee016182508058601060161803e8058600fe016181b88058605a2016182d28058609fe016185138058613ba01618474823d2029f035700a7c0d6c029f035f00a7c0d8c029f036700a7c1514029f03d500a7c0da4029f036500a7c0d84029f035d00a7c0d64029f05d100a7c1764029f08bb047c4048602ae012181bb804861582012182f78048606fa012180ee81332023b014b04b54039613b600e5852f8039614f200e5800f8039615b200e582a28039607aa00e581b48039606ca00e581b08039606ba00e5814480396038200e580df8039606ea00e581bb80396042a00e5825080396021600e5807e80396010e00e5804280396010600e581b88039605a200e582d28039607b200e583d58039606e600e580728047606ae011d844280476071a011d81ad8047606be011d81b18047606ce011d81d7804761162011d82ac80476023a012181938048602960121854f80486138e012184cd8048603c2012180ac804860fbe012181be80486070e012181c08048611be0121848f8048600da0ab4808ec276c023b0a5f008ec29e4023b001f008ec2b64023b0545008ec0f54023b0369008ec0d94023b0361008ec0d74023b00e5008ec0e34023b0885008ec06fc023b0b01008ec0dd4023b0377008ec0854023b04a1008ec021c023b0085008ec020c023b03d9008ec0dc4023b011d0090c056402430a910090c2ae41389011d80728047606ae011d81ad8047606be011d81b18047614f2011d81ba8047613b6011d852f80476003e011d856c804760a8a011d81ea8047606d2011d81b28047606c2011d81c78047606ba011d81c68047600a6011d8442804760382011d80df804761602011d810a8047615d6011d81b88047605a2011d84198047606e6011d808e8048603c2012180b0804860702012180a780486022a01218089804860d8e01218090805a6080601698364805a6031e01698216805a6157e01698101805a6033e01698480805a603ba049680b0c0d5c02c3035b00b0c0d7c02c3036300b0c0d9c02c303af00b0c156402c3028900b0c22c402c3054500b0c0f5402c3036900b0c0d9402c3036100b0c29e402c3088500b0c0d7402c3035900b0c0dd402c309db00b0c0ddc02c304a100b0c042c02c3010700b0c021c02c3008500b0c169402c30a5f00b0c247c02c305db00b0c1c4c02c3069100b0c036c02c3071b00b0c287c0ba1) (ReplayFast.packedGroup 3 0x1698289805a614f2016981ba805a613b6016981bb805a609420169801b805a607b20169852f805a61066016981c7805a614a6016981b0805a601c6016981b480d9202c30a5f00b0c056402c30a7900b0c0dd402c309db00b0c0ddc02c304a100b0c021c02c3008100b0c199402c3066300b0c00dc02c3001f00b0c169402c303d900b0c20cc02c307ab00b0c0dcc02c3037100b0c201c02c30ac700b0c081402c307f900b0c1ffc02c30adb00b0c2c1c02c3028700b0c038c02c3016100b4c144c02d300e500b4c143402d304e700b4c0d7c02d309ed00b4c2b7402d309e502a24058606d2016181b28058606c201618043805860102016181b98058606e2016181ad80586071e016181af805860b8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17d81bb805f60942017d8332805f60cc6017d801b805f60b4a017d81ec805f614be017d8419805f60a26017d81ad805f606be017d81b1805f602d2017d80be8060e070201838071809c202fb007f00bec198c02fb066500bec1eac02fb037500bec217402fb02b700bec1d4402fb098700bec1b7c02fb01cd00bec031402fb03a700bec072c1605) (ReplayFast.packedGroup 0 0x5f614f2017d81ba805f613b6))))
def a3 : List (Nat × Nat) := [(14,0x5d0070034015c0ac05402781380990488200082030), (15,0x2020d00570278122041), (113,0x358838012208003c810403e01a), (114,0x174038814107003401800b004f027012203e01800bc05a020), (142,0x7101e20e1056827813a091), (144,0x3441974388128078833415a09101c00c0052026), (167,0x76a2e887102820f104f027013003801800b0040018), (176,0x17401c80e0068033415c0ac05482781380910400104060018), (180,0x38015c0ac048820008202e016007c03a018), (190,0x17401c00d006602c015c0ac04f027012208002080c0058018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36100c1c29e4030707a100c1c297c0307083300c1c276c0307085b00c1c194c0307036300c1c2aec0307036700c1c209415990115853c8045603b20115848c804560cca011580b48045606d2011581b28045606c2011581ba8045613b6011581bb8045609420115807e804560116011580408045600fa01158193804560f42011581b88045605a2011582d28045607b20115852f804561066011583d58045606e6011581ad80456071e011581af8045606c6011581b380456156201158554804560cf201158412804560b96011582a2804560cc2011581bc8045606da011581aa804560c6e011583b08045605fe0115853480456140a0115831c8045607ce011583b2804560ea2011583e68045603ee011580f4804561092011582a68045615d201158190804560f1e0698800ec007c003b0a79000ec0dc4003b02d1000ec1694003b03d9000ec297c003b0833000ec1eac003b0377000ec0dd4003b0373000ec276c003b001d008ac0d5c022b035b008ac0d7c022b0363008ac0d9c022b03af008ac217c022b04a1008ac01fc022b007d008ac020c022b0085008ac021c022b00e5008ac05a4022b0369008ac0d94022b0361008ac0d74022b0a8f008ac2214022b038f008ac0d64022b0159008ac014c022b0183008ac0c84022b0435008ac271c022b037d008ac061c022b0381008ac0fac022b01dd008ac0b2c022b02bb008ac0b1c022b077f008ac06d4022b01c7008ac0454031301bb00c4c07240d8d018781b98061e0642018780ac8061e03c2018781b48061e06ca018781b08061e06ae018781ad8061e06be018781b18061e0f1a018783648061e070e018780e68061e11be018782288061e03be018781028061e0f82080680c1c297c0307015900c1c29e4030705a500c1c0d9c030703af00c1c217c0307016900c1c0dd4030709db00c1c0ddc030704a100c1c021c0307008500c1c0dc4030702d100c1c0f640307083300c1c0dcc0307032300c1c045c0307018300c3c0f6c030f020300c3c2284030f049700c3c072c030f01dd00c3c0e9c030f06fd00c3c0734030f01df03164060e14f2018381b98060e06460183852f8060e02b20183808b8060e0d32018381ba8060e00a6018384ed8060e06ee018382508060e010e018380428060e06ce018383d58060e040a018383fc8060e0ffe018383ce8060e070e018380ef8060e15660183837e8060e0396018380ee8119202d30a7900b4c0dd402d309db00b4c0ddc02d304a100b4c042c02d3010700b4c03f402d3008b00b4c0dc402d302d100b4c169402d303d900b4c297c02d3020700b4c0f5402d3059100b4c195c02d3057500b4c2a8c02d303f900b4c151402d3021300b4c161c02d308a900b4c1c3402d3072d00b4c03ac02d3084500b4c0ff402d3020f00b4c040c02d3067b00b4c232c0f7900e5853c8039606ea00e584ed8039606ee00e582d28039606ae00e581ad8039606be00e581b18039606ce00e581d78039610be00e5825080396021600e5807e8039607b200e581b88039614be00e5810380396071a00e581ae8039606c200e581b28039606d200e581ea803960cae00e582ba80396154600e581fc803960a8a00e58109803960b0e00e58454803960e1a00e5839680396063600e5829c8039612360508800ec007c003b0a79000ec0f64003b0a5f000ec20cc003b09db000ec007401cb08710072c0ebc01cb03670072c0d8c01cb035f0072c218401cb08cf0072c23f401cb035b0072c143401cb00e502894007614f2001d81b88007605a2001d81ec8007614be001d84198007606ee001d81ba8007613b6001d82508007600fa001d804080076003a0169821a805a6159600e0800ec1994003b0a79000ec0dd4003b0663000ec00dc003b00e3000ec0da4003b0365000ec0d84003b09db000ec0ddc003b04a1000ec041c003b007f000ec007c003b0371000ec0b44003b05a5000ec0f64003b0373000ec297c003b0323000ec007402d301e900b4c238402d3036300b4c0d9c02d3084900b4c045c02d3069900b4c05a40307006500c1c129c0307017d00c1c10240307040b00c1c29d4030704ad00c1c201c030701ff00c1c080c03070af500c1c0df40307038100c1c21740307001900c1c0b3c0307074f00c1c1d6c04f9017d81b3805f6050e017d853c805f606ea017d801b805f601c6017d81b4805f606ca017d81b0805f613b6017d81bb805f60942017d8040805f60b4a017d81ec805f614be017d8419805f60f56017d81b8805f6040a017d83fc805f60ffe017d857e805f6070e017d84f6805f60eae017d822b805f60b9a090880b4c29e402d3037300b4c0c8c02d3001d00b4c199402d3037500b4c198c02d3003700b4c038c02d3036900b4c0d9402d3036100b4c212402d30a5f00b4c07a402d3011700b4c1a6402d308e100b4c0d8c02d3036700b4c075402d309db00b4c0ddc02d304a100b4c041c02d3008100b4c01fc02d3001f00b4c0dc402d302d100b4c169402d303d900b4c05a402fb016100bec102402fb040b00bec29d402fb04ad00bec201c02fb01ff00bec080c02fb0af500bec0df402fb038100bec217402fb02cf00bec1d6c02fb0647013b4058606ce01618143805860ff2016183ff80586070e016184f68279a01c70a790071c169401c703d50071c038c02c3037902a24007614f2001d81b9800760646001d80ea8007606ea001d84ed8007606ee001d82508007601fa001d8042800760102001d803f800760cca001d833180076006e001d81b88007605a2001d82d28007607b2001d852f800761066001d800e8058602b20161808b805860d32016180b0805f602fa0183826d8060e01ca018382868060e06be018381b18060e0306018781c08061e01c6027880c1c14340307035f00c1c0d8c0307036700c1c198c0307060f00c1c1694030707ab00c1c0dd40307085d00c1c0064030702cb00c1c0b3c030702b900c1c119403070b0300c1c0afc030700bf00c1c03140307099100c1c15340307027b00c1c12441541) (ReplayFast.packedGroup 3 0x1ff00c8c066c032309f902854063614b2018d83fe8063614f2018d81ba8063613b6018d81bb806360942018d8193806360f42018d81ec8063606e2018d852f806361562018d8554806361076018d8412806360c3e036c80c4c29e40313037300c4c0c8403130a5f00c4c0564031301d900c4c24640313016900c4c0da40313037500c4c276c0313037700c4c12840313032700c4c1e84031305a500c4c0f640313037100c4c0d8c0313036700c4c2ac403130aa900c4c15140313037900c4c061c0313040900c4c1034031307f900c4c19140313033300c4c0cc40313037d00c4c1f540f21018780ff8061e0336018784fc80df20307001f00c1c00740307011500c1c05a40307036900c1c0d940307))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5f00d8c056403630a7900d8c0dd4036309db00d8c0ddc036304a100d8c1694036301b100dbc0664036f019100dbc201c036f07ff00dbc22f4036f0a1b0287406c614be01b180ac806c614f201b181b8806c605a201b18419806c606ea01b181b9806c613b601b18204806c6081a01b18101806c6033e01b1819b806c60a4601b180ee824020323) (ReplayFast.packedGroup 0 0x363036700d8c14340363))))
def a4 : List (Nat × Nat) := [(14,0x70034015c0ac04f0270122041), (113,0x1ac41c0091040010403e01a), (114,0x17441c00d0056024408202c), (138,0x17e4ba010007002b815809e04e8244100041), (176,0x3581a1c23c0f107783901c003e017808003e01a), (180,0xd621000700244100041), (190,0x68707783901c00ae04f0244100041017007c03a004), (193,0xba00e006802b81580a804f0244100041), (195,0x1a20cba1c40a083c41d20a904001e4040019), (196,0x1974ba0100070034015209e04e8244100041), (198,0x3579740aaa0e004f0274122080033010406002d), (200,0xd0c1c40a083c41d20a904001e4040019), (216,0x6ae31a1740aaa100070034019a0ae05602a412208002080c003e019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13f853c804fe06ea013f84ed804fe06ee013f8250804fe010e013f8041804fe14be013f80ab804fe07b2013f8419804fe06e2013f83a5804fe0bfa013f80e3804fe03ba013f8210804fe0c52013f80e6804fe03c603de8072c29e401cb05a50072c297c01cb06650072c0394027f090b009fc21c4027f09a9009fc0ebc027f07d1009fc0d9c027f0363009fc0d7c027f0861009fc0d6c027f050d009fc2894027f06cd009fc236c027f0355009fc0444027f010f009fc1984027f08dd009fc209404bd00e583328039614be00e5853c80396003e00e5800e80396022a00e580ab803960f5200e581b88039605a200e582d28039607b200e584198039606ee00e581ba8039613b600e582508039602d200e58072804fe00fe013f803e804fe0102013f807e804fe01c2013f8331804fe006e013f80be804fe027e01a784708069e00ce01a781b18069e06ce01a781c08069e10ba01a781678069e03a201a7815c8069e056e01a784ef8069e070e01a780b08069e03fe01a780d3806c606f201b18136806c60a8a01b1841d81d8a02c3040900b0c103402c301a100b04069e03aa01a780ab8069e106601a781b98069e06e201a7822e8069e08b601a780f88069e00de01a785738069e039a01a7853980e9a027f017d009fc1994027f0a79009fc0dd4027f00e5009fc198c027f0037009fc276c027f0371009fc297c027f0833009fc0f64027f02d1009fc0ddc027f04a1009fc01f4027f001d009fc055c027f0081009fc0384027f01d5009fc020c027f007f009fc007c027f0169009fc0454027f07a9009fc1eac027f0373009fc069c027f0363009fc0d7c027f035b009fc1604027f0511009fc1684027f0987009fc0734027f0971009fc0e9c027f011b009fc072c027f06d7009fc2bec027f013f00d8c0b2c03630b0b00d8c1ac4036301ff04b24069e0cc601a7803f8069e0cca01a783d58069e06ea01a781b38069e070201a7842e8069e056e01a783a88069e130e01a784728069e039a01a780628069e074e01a780e582c0a02fb00e500bec198c02fb09db00bec29e402fb037100bec0dd402fb0a5f00bec20cc02fb03d900bec0b4402fb037700bec128402fb007d00bec007402fb015700bec020402fb00e100bec03f402fb007f00bec007c02fb016900bec199402fb011500bec169402fb050d00bec0d7c02fb036300bec0d9c02fb038100bec217402fb02cf00bec074402fb02b700bec05f4034f01ff00d3c069c03630af500d8c209415f901a783328069e06ea01a783318069e006e01a780ea8069e02ae01a784198069e06e601a781b88069e08ba01a7822d8069e03e201a780378069e15ce01a781a58069e039a01a782738069e14e603a680bec143402fb035f00bec0d8c02fb0a5f00bec007402fb015700bec007c02fb040900bec103402fb01a100be4062608d2018980368116a022b0157008ac069c022b0793008ac1294022b033502064039614f200e581ba8039613b600e581bb80396094200e580418039600fa00e583328039614be00e5800e8039602ae00e583d480396003e00e581b88039605a200e581ec80396039e00e580ec80396025200e5848c8039601ca011581b38045606c6011581af8045610c2011581ad804560a1a011582c0804560a220115839a80456130e011580e6804560842011580e380456130204608072c29e401cb03710072c1e8401cb07850072c076401cb09190072c0dd401cb09db0072c0ddc01cb04a10072c041c01cb00fd0072c020401cb007d0072c199401cb03250072c297c01cb01570072c169401cb03d90072c20cc01cb07ab0072c2ac401cb0aa90072c209401cb09650072c151401cb01ff0072c0de401cb036d0072c1bec01cb06370072c1d8401cb054d0072c1d9c068d001d800f8007615d6001d852f8007614f2001d8419800760f56001d81ba8007613b6001d800e8039603b200e580728045610e2011581d7804560fa2011581b38045606c6011581af8045610c20115842d8045606b601158286804560afa011583598045606ae011582898045603120115804080456010a011583328045612320115828a804560e4e011582ce8045607d60115844681c2a01cb0a790072c007401cb07a10072c007c01cb0aeb0072c0dc401cb02d10072c169401cb03d90072c1eac01cb03770072c0dd401cb03730072c297c01cb09db0072c128401cb01690072c021401cb01070072c0da401cb03650072c0d8401cb035d0072c0d6401cb01150072c0d5c01cb00e500d8c2a3c0363088500d8c0d6c0363038f00d8c05640363032100d8c0d7c0363005300d8c0d8c0363036700d8c0ebc0363055900d8c1f9c0363018900d8c0e04036303eb00d8c0774036302cd00d8c0b240363091d00d8c0df40363019500d8c0de40363054500d8c288c0363038900d8c1c4c036304af00d8c209406f5019583d58065606ea0195802980656010a019581f580656058e019581668065605960195807e80656010e0195803e8065606e6019581b880656098e019580378065600da019580758065609260195831680656037a019582ec8065607ce01958412819a203130a5f00c4c05640313012b00c4c060c0313019900c4c06540313080700c4c1fc4031301b300c4c0ce4085d0183852f8060e02b20183853c8060e06e2018381688060e1066018381ba8060e06e6018384ed8060e0812018382068060e0406018380cf8060e066e0183824b8060e03ba0900808ac0074022b001f008ac29e4022b0183008ac0624022b0861008ac29e4022b0375008ac007c022b001d008ac060c022b0189008ac0d7c022b057d008ac1434022b0373008ac0c84022b011500d8c144c0363037100d8c1e840363078500d8c07640363091900d8c1994036309db00d8c0ddc036304a100d8c02240363008700d8c02140363007d00d8c0b44036303d900d8c297c0363083300d8c1eac036301cf00d8c28940363058d00d8c0634036301b100dac1454036b03eb00dac0774036b098100dac071c0369) (ReplayFast.packedGroup 3 0x74b008fc17f4023f013f008fc071c023f02cb008fc0aec023f02cd008fc0b0c023f01cb008fc04a4023f011f0092c1b5c024b012500d0c197c034301a100d3c174c034f04d100d3c154c034f003900d3c19c406fd01a181b28068606c201a181ae8068606b201a1853c8068606ea01a184ed8068606ee01a182d28068606c601a181b380686075e01a1842f80686094201a1807e8068600fe01a181b88068605a201a183d5806860d7201a183a880686070a01a18474806860bd201a183668068608ba01a1850d80686016601a1810e8068603e201a181be8068602ce042a80bec297c02fb015700bec29e402fb07a900bec079402fb040900bec103402fb096500bec069402fb01a100bec1ffc162d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x833000ec1eac003b0377000ec0dd4003b0371000ec276c003b001d0072c079401cb01150072c0394023f0357008fc0d6c023f035f008fc0d8c023f0367008fc0ebc023f085f008fc1284023f0169008fc01fc023f0083008fc0da4023f0381008fc0d94023f0361008fc0d74023f0885008fc1ed4023f0359008fc20fc023f017d008fc07fc023f) (ReplayFast.packedGroup 0 0xec007c003b0aeb000ec29e4003b05a5000ec297c003b))))
def a5 : List (Nat × Nat) := [(14,0x1c00d00570278122041), (138,0x7102000f1068033415a091), (159,0x1a00ad048823010006802080c005e029), (176,0x1ac0d0e11e08003c41d00e006802c015a03e017808003e01a), (190,0xd605d108003a01a00ae0568244100041), (193,0x100074034019a0a9048810405e02d), (196,0xbc04a016e08003c81d00d003801b80c0052024), (202,0x5d20e205041e20e004f0260100079026812407c03801800bc05a020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a100c0c0f6403030a5f00c0c081c030301cf00c0c144c0303051100c0c229414a10125853c8049606ea012584ed8049606ee012582508049606e2012581688049607b20125852f804961066012583f4804960f56012581b980496039e01258518804960ec20a3c8072c29e401cb03750072c276c01cb03770072c128401cb01070072c020401cb007d0072c199401cb001d0072c007c01cb0aeb0072c169401cb03d90072c1eac01cb03710072c297c01cb01d90072c1e8401cb014b0072c275c01cb09190072c1e1401cb011f0072c0da401cb03650072c0d8401cb00e50092c0494030308e100c0c21240303036300c0c266c0303036700c0c0e1c0303002300c0c0d2c0303053500c0c16dc0303007900c0c07dc0303040f00c0c10ec030301f100c0c07d40303080f00c0c13d403030a8700c0c151409dd012580728049614f2012581bb8049610220125852f8049613ae012581ba8049613b60125825080496010e012584198049606e601258092806060302019b81af8066e11fa019b842d8066e06b6019b82048066e081a019b81908066e09ba019b82898066e040a019b82008066e0f3a019b80ef81f02030300e500c0c049403030a7900c0c0dd4030309db00c0c0ddc030304a100c0c0204030301d900c0c24640303072700c0c047c0303036900c0c0d940303036100c0c0d740303014b00c0c020c0303007d00c0c0dc4030302d100c0c16940303036300c0c0d9c0303018100cdc0de4033709fd00cdc20ec0337037d00cdc1674033708f500cdc2b240337050700cdc046408350181853c8060606ea018184ed8060606ee01818250806060102018180ec80606023e01818408806060702018181b38060606d2018181b28060606c2018181ae8060612320181852f8060613ae018180a5806060f4201818083806060f56018181b980606144e018182a2806060e1a018181b6806060cf2018183dc80606041e0181803c806060f760181854280606101e018180fb810ea024b0a790092c0dd4024b09db0092c0ddc024b04a10092c0204024b01d90092c047c024b09190092c2044024b014b0092c0dc4024b02d10092c0f64024b0a5f0092c20cc024b012500c0c0d7c0303085b00c0c0d6c0303099b00c0c066c03030a2500c0c0604034309fd0510406060336018180ff80606010e018180428060600fa018184fc806060322018184ae8060611c603868092c29e4024b03750092c276c024b03770092c1284024b00810092c0764024b09190092c1c9c024b011f0092c0da4024b03650092c0d84024b035d0092c020c024b007d0092c0dc4024b02d10092c1694024b0a5f0092c0d8c024b03670092c04940303037900c0c27f40303083b00c0c0df40303059d00c0c23d40303019b02834049606c6012581b38049603fe012581b28049606c2012581ae8049614f20125852f8049613ae012580a58049606ea012584ed8049606ee012582508049601fa0125803e8049606e6012581b880496144e012584fc804960c42012582a28049606fa012580f8804960e1a012580cb804960c7e012580c0829fa01cb0a790072c0dd401cb09db0072c0ddc01cb04a10072c020401cb01d90072c047c01cb03690072c0d9401cb03610072c246401cb08110072c297c01cb09d70072c052c01cb03270072c01f401cb05a50072c0f6401cb03e50072c0dcc01cb03710072c143401cb035f0072c0d8c01cb03810072c0e3c01cb05130072c0394024b01e90092c2124024b03210092c266c024b03870092c0d2c024b00790092c04940343040d00d0c13740343040100d0c0ccc0343033100d0c19140343031f00d0c0df4034301d1034a4049606c6012581b380496075e012582ac804960fce012580838049600fa012583d58049606e2012580cd80496030e012581be8049606f60125834a8049601b601258167811ea01cb0a790072c0dd401cb09db0072c0ddc01cb04a10072c020401cb01d90072c047c01cb03690072c0d9401cb03610072c0e3c01cb05130072c143401cb035f0072c0d8c01cb08110072c0e0401cb03670072c0ebc01cb05590072c1f9c01cb09190072c297c01cb09d70072c041c01cb00850072c020c01cb007d0072c0dc401cb02d10072c169401cb03d90072c0394024b012500d0c0de40343027f00d0c0dec0343083b00d0c17cc0343060d00d0c036c034304d300d0c04c40343053d00d0c28bc0343015900d0c1374034301fd00d0c0df40343064503f84049606d2012581b28049606c2012581c7804960a26012582868049606be012581b18049607020125853c8049606ea012584ed8049606ee0125825080496010a012580418049600fa012581b88049605a20125852f80496024a01a180ac80686026201a18288806860b9e01a181608068605fe01a1806d81262024b03690092c0d94024b03610092c0e3c024b05130092c1434024b035f0092c0d8c024b03670092c29e4024b03750092c276c024b03770092c1284024b00850092c020c024b007d0092c0dc4024b02d10092c0f64024b07ab0092c297c024b02070092c1024024b040d0092c080c024b03370092c1004024b04a90092c0ccc024b06610092c0d54024b012500d0c04c40343051100d0c22940d990125853c8049613b601258322804960f220125805c80df2023f0a79008fc1694023f09db008fc0f54023f0939008fc0de40a8900e582868039606be00e581b18039606ce00e581d7803960ab200e583f38039603b200e5848c8039613ae00e5808380396010a00e5804180396010200e5803e803960b4a00e581ba8039606d200e581c08039606ca00e581b080396071e00e582898039601ca011f81bc8047e06f6011f841d8047e01b6011f82698047e0262011f85178047e0336037c8072c0da401cb03650072c0d8401cb038f0072c144c01cb050d0072c0d7c01cb03630072c0e0401cb00850072c020c01cb007d0072c0ddc01cb03750072c061c01cb01310072c144401cb05cf0072c0b0401cb02ff0072c036c0931) (ReplayFast.packedGroup 3 0x40f00d3c10ec034f01ab00d3c05e4113d01a182868068606be01a181b18068606ce01a183328068614f201a181ba80686006e01a184ed8068606ee01a182508068601fa01a1804580686010a01a1804180686010201a181ec8068614be01a184198068606e601a181b880686040e01a181b28068606c201a181c7806860a2601a1828880686030201a1816080686114a01a18381806860b8201a1852e8068601aa01a1852b80686111a01a1852c8068606fa01a1852780686142e01a185038096a024b050d0092c0d7c024b06630092c29e4024b03750092c276c024b03770092c1284024b01f90092c19b4024b09f30092c04941459019b80a682c5203030a7900c0c0dd4030309db00c0c0ddc0303))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a500d3c0de4034f0a5f00d3c0dc4034f037300d3c066c034f014d00d3c0dd4034f003700d3c276c034f037700d3c1284034f008900d3c0214034f008100d3c01fc034f03d900d3c20cc034f020700d3c183c034f04db00d3c26ec034f03c100d3c2644034f07a700d3c14ac034f034b00d3c0734034f02a500d3c07dc034f026500d3c263c034f) (ReplayFast.packedGroup 0 0xd3c2104034f058f00d3c29e4034f))))
def a6 : List (Nat × Nat) := [(114,0x5d006802b815809e04e8244100041), (143,0x1ac4ba011e070824408201c), (146,0x17401c20ae04f0270130091040010406002e), (192,0x6af2fc02b015009104001e40d004101800b803e01d), (205,0x7883841a00b70548264122037), (208,0x1a20ba00e105702b015009e04c824410007902080c005c01d), (211,0x3b59ac4ba0100070834015c099048820008203001700b403e01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f81fd8017e154a005f81738017e00be009581f38025607620095814d80256114604f28030c0d9c00c303af0030c156400c302870030c297c00c301590030c29e400c305a50030c26a400c305450030c276c00c306f50030c0f6400c303770030c0dd400c303710030c052c00c309d70030c204400c309bd0030c266c00c308510030c0e0400c303870030c008c00c3005d0030c010c00c306950030c074400c300e50030c128c00c300590030c00f400c300970030c1b1c00c304b90030c044c00c301cb0209401760046005d833c8017606e6005d81908017602b2005d81bb8017606ea005d81b8801760696005d8393801760b6e005d829a801760b7a005d803a8017601ca005d80fb8017609e2005d834a8017615d2005d844d8017600c2005d83e080176040a005d80ef81c12002f0a79000bc297c002f08e1000bc0d8c002f0367000bc0da4002f0373000bc0434002f037d000bc0dc4002f0785000bc19b4002f0665000bc0b44002f03d9000bc1eac002f0375000bc276c002f0513000bc005c00bb0663002ec0ac400bb0a03002ec1b0c00bb0753002ec010400bb06c1002ec0fec00bb02e7002ec0174012b08a302794005e06ce001781bb8005e06ea001781b88005e0296001784088005e137a001784cd8005e0702001781c38005e001e001781a58005e00020017801f8005e015a00178058813ca001f00430007c1a54001f02b30007c0394001f03a90007c0154001f000f000bc00f4002f0097025c4000606ee000181ba8000606e2000181a580006007a00018072800060d2a0001804a800060002001780478005e002e0125838380496000e04c08000c0294000303c10000c2984000300010092c024c024b064b0092c0234090100e580e880396056600e5825180dfa01a70a5f0069c29e401a703730069c007c01a7001d0069c043401a703710069c066c01a707850069c19b401a703210069c276c01a700cf0069c1bd401a706650069c0f6401a707ab0069c0ddc01a703750069c1acc01a7007d0069c020401a700850069c068401a701d90069c052c01a709d70069c204401a7099b0069c034c01cb00e50092c27f41441010d80ac804360c8a0ac48072c276c01cb0a790072c1eac01cb06b30072c01f401cb05a50072c297c01cb09a90072c151401cb03710072c043401cb06370072c286401cb050f0072c09cc01cb083b02ce4034e02b200d381b48034e06ca00d381b08034e0a1a00d382738034e071e00d381af8034e069600d382898034e06c600d3803a8034e070200d381f58034e03ba00d381658034e123a00d3834a80df2019f06650067c0074019f001f0067c29e4019f05a50067c0f64019f0a5f0067c20cc019f03770067c0dd4019f03730067c0dc4019f09db0067c1284019f007f0067c0204019f00fd0067c033c01a707a90069c055c01a7011d0069c045401a706630069c068401a700370069c272c01a7014d0069c25d401a709710069c1f6c01a701cd0069c2c6401a704570069c114c01a709770069c07dc01a702e50069c074c01a7006f0069c072401a704ab0069c103c01a7043b0069c25b401a701dd0069c07c401a701770069c07d401a707f30069c180401a70a8d0069c12c401a701f30069c149401a708bf0069c0adc132100cf853c8033e06ea00cf84ed8033e06ee00cf82508033e021600cf807e8033e0cca00cf800e8033e03f200cf800f8033e06e200cf81688033e0b4a00cf81ec8033e06e600cf852f8033e040e00cf80728033e0cc600cf801b8033e034200cf80a68033e033600cf80678034e01a6012580338049600ca012584248049604c6012581b08049606ca012580d38049606d2012580f88049602f6012581ea80496118a0125828d804960d3a0125848b80496145608988069c297c01a70a790069c20cc01a709db0069c007c01a703710069c0dcc01a7001d0069c066c01a7085b0069c0d8c01a703670069c199401a701f90069c0b4401a705a50069c0f6401a707ab0069c2b7c01a703790069c034c024b08410092c1d44024b09330092c0824024b03030092c0bfc024b03010092c2344024b08990092c1654024b063304f24034e06e200d381b98034e033600d380a68034e06ea00d3801b8034e010600d380408034e00fe00d383d58034e06d200d381b28034e06c200d381ae8034e01a60125828380496008e012582d080496130e012580e6804960046012581c38049613f60125846b80496081e0125821d804960e1a012580bc804960356089e8069c0dd401a700370069c021401a700810069c01fc01a703730069c183c01a700530069c261c01a706130069c008c01a700190069c0e1c01a703810069c27ec136d00cf852f8033e14f200cf81b88033e06e600cf800e8033e003e00cf81ba8033e13b600cf81bb8033e094200cf80728033e034200cf80cd8033e029a00cf83328033e0cc600cf801b8033e01fa00cf80458033e05a200cf82d28033e07b200cf83d58033e040e00cf828e8033e024a00cf84248033e06c200cf81b28033e06d200cf81ea8033e0a8a00cf81bc8033e034e00cf80f88033e02f600cf84628033e0a3600cf80698033e019e01b1806a806c60d3a01b183db806c60a0e01b1802b80d32034f037500d3c276c034f037700d3c1284034f008100d3c01fc034f03d900d3c0dcc034f041d00d3c103c034f01f500d3c07dc034f09fb00d3c12c4034f098d04d040686010201a1803e8068600fe01a181ec8068606ea01a181b88068613b601a184b080686154e01a183608068603e201a180fb8068603ea04388092c1434024b035f0092c0d8c024b03670092c1994024b0a790092c0dd4024b00e50092c198c024b00370092c276c024b03770092c1284024b00fd0092c020c024b001d0092c007c024b05a50092c0f64024b03730092c0dc4024b0a5f0092c081c024b012500d0c066c03430adf00d0c0de4034301a100d3c0da4034f01a700d8c09840363070300d8c17040363059700d8c28ac0363077300d8c03ac11a5) (ReplayFast.packedGroup 3 0x2d1000bc20cc002f07ab000bc0ddc002f00170021c216c008708490021c0d8c008706b30021c0d9c0087007d0021c020c008700850021c2b7c0087083b0021c19b4008701a10021c2044008701310021c1674008707510021c1cd40a0d0017853c8005e13b6001780678005e0dea001781b48005e06ca001781b08005e0b4a0017852f8005e1352001782a28005e0cca0017800e8005e003e001785758005e06e2001781688005e07b2001783d58005e06ea001781b98005e0336001783368005e0f0a001780868005e01a6001784708005e06c6001781be8005e06ce0017841d8005e002e004381c78010e00c2004383318010e006e004385018010e0d86004380208010e0086005f80398017e0d82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43839d8010e10ba004381c38010e0082004380228010e0ed6004384b08010e1406004385528010e038e004380f88010e06fa004380e68010e0842004382158010e02ce06d6800bc29e4002f09db000bc033c002f06f5000bc0da4002f0365000bc0d84002f035d000bc1694002f0a5f000bc26a4002f0665000bc0074002f001f000bc0dc4002f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43801b8010e022a004380ab8010e06d2004381b88010e05a2004381ec8010e1066004384ed8010e0cda004383c28010e0342004381588010e119e004381b18010e0702) (ReplayFast.packedGroup 0 0x4383328010e14f2004381ba8010e14be0043808e8010e0cc6))))))
def a7 : List (Nat × Nat) := [(0,0x3811abcbf05540e2047814009d04882100b004f026812407c02d010007c032016), (7,0x2aa047c1760a004e824410804f0268124076037016808003e019), (11,0x17401a00ae0560278122041), (33,0x1ac0ba010007083401880ad04f0260122041), (46,0x702361955038811e08003fc1e20a90500274122084027812407c02f010007c032016), (103,0x17401a00ae04f0244100041), (114,0x55405d828013a091042006402a00a), (134,0x4001e20e106482dc152091), (208,0xba01c40a084001c20d004f0270130041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b9004ac1424012b0067004ac1c0c012b05c103db4024e06ca0093853c8024e0b4a009381ea8024e0a8a009381bc8024e05fe009381ba8024e13b6009381bb8024e0942009380838024e01fa009381b88024e05a2009383d58024e06e60093852f8024e040e009380ac8024e021a0093828d8024e1106009382638024e0f7e0093807f8024e01de0093834e8024e13ee053a8046c0f54011b0a790046c0dd4011b09db0046c0ddc011b04a10046c1694011b0a5f0046c019413910073853c801ce0f42007381ba801ce13b6007381bb801ce09420073807e801ce010e00738042801ce00fa007381ab801ce06b6007381af801ce06c6007381b8801ce05a2007382d2801ce07b2007383d5801ce06e60073852f801ce06d2007381c0801ce06ca007381b0801ce06ba00738442801ce151e007381ac801ce071a007384e1801ce03c2007380ac801ce0642007384de801ce133600738029801ce06fa007381c3801ce07d60073846f801ce14ce007380ee801ce059600738166801ce058e00738035801ce00da00738026801ce0cbe007383bf801ce092600738263801ce06a6007381c1801ce042e06cc8030c0d5c00c307ab0030c147400c3038f0030c0e3400c303610030c0d9400c303690030c145c00c303d50030c164400c305450030c0de400c3036d0030c0bfc00c300db0030c162400c303b90030c1ef400c301f50030c07c408390043800b8010e06ae004381ad8010e06be004381b18010e06ce0043800e8010e003e0043853c8010e06e2004381688010e0b4a004381ec8010e0f560043852f8010e13b60043837a8010e1352004381b48010e06ca004381b08010e06ba004384428010e071e004383598010e0106004380438010e008600618030801ce03ca007383d4801ce02ae0073808a801ce107e007382bf801ce070200738031801ce1396007380a6801ce12e2007381c3801ce12e6007380e6801ce06fa00738239801ce099a0073816281a0a00c7035d0031c20fc00c700870031c020c00c700810031c01f400c7007f0031c0d5c00c7035b0031c0d7c00c703630031c0d9c00c7054b0031c0d6400c7065f0031c151400c705470031c053c00c700630039c1aec00e705d30039c197400e708f70039c0d540d99006381ba8018e13ba006383938018e070a00638366823d200c300430030c276c00c30a790030c1eac00c300170030c1bd400c303690030c0d9400c303610030c221400c306b30030c021400c3007d0030c01fc00c3035d0030c0d6400c303570030c0e3c00c3035b0030c0d7c00c303630030c0d9c00c305a50030c297c00c309a90030c152c00c3001d0030c007c00c303710030c0b4400c303750030c0dcc00c30a8f0030c0e3400c3019b0030c043400c3037d0030c017c00c306bb0030c174c00c3065d0030c176400c304db0030c183c00c303550030c1ba40925005f84ed8017e14f2005f83d58017e0d66005f803e8017e06ae005f81ad8017e06be005f81b18017e06ce005f82a58017e06b2005f832f8017e0a8a005f82a38017e06e2005f81688017e00be0061850580186140608ba802fc0e1400bf05d1002fc1b340b39004384ed8010e14f2004383d58010e002e0043837a8010e06d2004381b28010e06c2004384428010e0d66004380438010e010a004381ab8010e071e004381ae8010e06b6004381af8010e06c6004381b38010e0b4a0043852f8010e1352004381448010e11620043800e8010e003e004381ec8010e06ee004381ba8010e06e6004381b88010e023a004380a58010e1022004385478010e071a004384cd8010e0702004380ac8010e0642004380298010e070e0043826c8010e07d6004380ef8010e009e004380ee8010e0592004383e08010e0a7a00438100823ea002f001d000bc007c002f0aeb000bc29e4002f0371000bc0b44002f03d9000bc297c002f0833000bc1eac002f0375000bc276c002f0665000bc033c002f06f5000bc005c008707a90021c055c0087011d0021c198c008700370021c010c00bf09cb002fc053400bf0971002fc1f6c00bf01cd002fc017c00c300610031c0d7c00c708610031c233c00c7035b0031c160400c7007f0031c020c00c709870031c16840a21006180a68018614be006180ab8018612e2006180e68018612e60061853c801860f52006182d28018606ee006181ba8018612ea006184e580186023a0061833180186022a006184d4801860a8a006184ed801860dea006181b4801860cca006181ec8018606e2006181b18018606fa006181b3801860702006181c380186075e0061841d801860ab2006184288018600c2006380228018e10ba0063858c8018e056e006380e38018e126a006380178018e009a00638049812da00c306790030c199400c303750030c047400c306630030c00dc00c303770030c0c9400c303730030c0dc400c307a70030c279c00c3006b0030c07dc00c3064b0030c251400c30ae90030c263400c302050030c127c00c3085d0030c078c00c30063022a4017e003a005f85758017e003e005f853c8017e13b6005f80678017e0dea005f800b8017e0086005f80a68017e14be005f80ab8017e12e2005f80e68017e12e6005f84e58017e0fb6005f83d48017e0b4a005f81bb8017e06ea005f84ba8017e023a005f83318017e022a005f81b48017e06ca005f81b08017e1352005f82a28017e06e2005f81688017e07b2005f82868017e071e005f82738017e06be005f82888017e06c6005f81be8017e06ce005f81c08017e075e005f841d8017e0ab2005f84288017e12ca005f80ff8017e00be006180228018600a20061842e8018616320061816580186056e006180e380186126a00618024811aa00bf050d002fc0d7c00bf0363002fc0d9c00bf014d002fc199400bf0375002fc198c00bf0037002fc169400bf0377002fc0dcc00bf07a7002fc115c00bf01d3002fc07dc00bf064b002fc25bc00bf098d002fc031c00bf008d002fc07c400bf085d002fc12fc00bf0303002fc0c140501) (ReplayFast.packedGroup 3 0x1590039c066c00e7010d0039c146c00e700730049c0844012708250049c1dcc012709150049c03ac012708c50049c07fc0127069d0049c10240127020502df401ce06ca007381b4801ce07aa007382a2801ce14f2007384ed801ce0e1a0073804980db200c30a790030c0dd400c309db0030c0ddc00c300430030c128400c301070030c03f400c3008b0030c020c00c300170030c007400c301f90030c007c00c30aeb0030c0dc400c302d10030c169400c307ab0030c0dcc00c30a5f0030c081c00c3011d0030c052c00c309d70030c204400c300610039c01cc012b03d5004ac1514012b0379004ac1c34012b036d004ac0234012b038d004ac0d74012b0361004ac0d94012b0517004ac024c012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9381c78024e06b2009381c68024e06c2009381b28024e06d2009381ea8024e0a8a009381bc8024e00e6009381c58024e108e09ba8039c29e400e705a50039c0d9400e703690039c0f5400e705450039c0de400e703750039c276c00e703770039c128400e7010b0039c03f400e703710039c0b4400e703d90039c0dcc00e70a5f0039c081c00e7) (ReplayFast.packedGroup 1 0x24e14f2009381ba8024e13b6009381bb8024e0942009381ab8024e0b4a009381ec8024e14be009381038024e0a3a))))
def a8 : List (Nat × Nat) := [(11,0xba00d00570278122041), (33,0x1a00ae04f0244102041), (47,0x3b517e8ba209c04c024409204101800bc05a01f), (48,0x1a00ae04f0274122041), (49,0x3b518d8ba21c40a083c413c09c04c013407c03801800bc058020), (57,0xcbe5d208003841a00a904e0244100041), (70,0x1ac4122080030010405e02d), (73,0x17442000e106802b815809c048820008202e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x375000fc276c003f0377000fc0074003f04a1000fc041c003f0081000fc05d4003f01ed000fc0dc4003f02d1000fc1694003f03d9000fc20cc003f07ab000fc0764003f07a1000fc2ac4003f0919000fc2094003f04c9000fc257c003f027d000fc01e4003f07b9013d4007614be001d800b8007602e6001d80ba8007602da001d853c800760b4a001d84ed800760dea001d8438800761352001d81b480076075e001d82a28007606ce001d82878007606c6001d81af8007610c2001d81ad800760a1a001d81ab8007614020664800bc29e4002f0371000bc0b44002f05a5000bc0ddc002f0375000bc0dcc002f0a5f000bc081c002f09db000bc007c002f001d000bc005c00870043002fc128400bf00fd002fc018400bf005f0031c079400c707a90031c055c00c701150031c025400c700630033c0f5400cf05450033c0de400cf00ad0033c0d8400cf03650033c145c00cf00670067c272c019f014d0067c25d4019f09cd0067c239c019f05190067c1c34019f036d0067c146c019f09a50067c2594019f02ff0067c131c019f07bf0067c07fc019f00ef0067c27dc0a750067853c8019e0b4a006781ea8019e0a8a006781bc8019e06ea006784ed8019e06ee006782508019e0216006780838019e00fe006781b88019e05a2006781ec8019e14be006784198019e0fd2006783d58019e06e6006781038019e00ce00cf80618033e0a3e00cf80398033e046e00cf81128033e146200cf84218033e0ec2053a8061c29e4018705a50061c0f54018705450061c0de4018703750061c276c018703770061c1284018700fd0061c020c018703d90061c297c018708330061c0dcc018703710061c011c018709670061c1c0c018705c104b44019e14f2006782d28019e07aa006782a28019e06f2006781ba8019e13b6006781bb8019e0942006780858019e020e0067803f8019e06e2006781688019e07b20067852f8019e1066006783f48019e0f56006781b98019e040e006784d98019e00ce00c380398030e046e00c381128030e146200c384218030e0ec2053a8056c29e4015b05a50056c0f54015b05450056c0de4015b03750056c276c015b03770056c1284015b00fd0056c020c015b03d90056c297c015b08330056c0dcc015b03710056c0d74015b08850056c15fc015b083f0056c1c0c015b05c10056c25a412cd0063804a8018e14be0063853c8018e003e0063802f8018e022a006383d48018e03ca006380308018e06ea006384ed8018e06ee006380218018e0942006380418018e002e006381ab8018e06b6006381af8018e06c60063800e8018e06e2006381688018e0b4a006381ec8018e06d2006380be8018e0702006381b28018e03fe006381b08018e06ba006384428018e0afe0063841f8018e084a006380e38018e015a006380318030e029a00c384ba8030a015b0a790056c0dc4015b03750056c276c015b03770056c1284015b00830056c17f4015b02cd0056c0aec015b02d10056c135c015b01070056c03f4015b00870056c1694015b03d90056c1eac015b0a5f0056c081c015b03790056c243c015b06b50056c1c0c015b05ad0056c0db4015b07b90056c28a4015b00770056c0e840a610095852f8025614f20095800f8025600be0095808a8025602ae009583d48025603ca009581ba8025613b6009581bb802560086009582508025601fa0095800b8025606ae0095800e8025606e200958168802560b4a009581c7802561276009581b08025606ca009581b4802560a2e009581ea802560b22009582a28025606f20095804a802b6029a00ad84ba802b612e600ad81b6802b60a3600ad82d8802b601aa00ad82aa802b613ee06c4804ac29e4012b05a5004ac005c012b0357004ac0e3c012b0361004ac0d94012b0369004ac0f54012b0545004ac0de4012b0a5f004ac007c012b005f004ac0454012b0517004ac0794012b06f7004ac0184012b0375004ac276c012b0377004ac010c012b04a1004ac042c012b0107004ac01fc012b001d004ac0dc4012b02d1004ac0f64012b0833004ac1fa4012b07ab004ac0dcc012b0207004ac01cc012b0227004ac174c012b0843004ac1d84012b0a31029d401ce14f2007382d2801ce07aa007382a2801ce06f2007382c8801ce06ea007384ed801ce06ee00738250801ce021600738083801ce01fa00738045801ce01020073803f801ce06e200738168801ce07b20073852f801ce106600738103801ce10ca007382e8801ce006e0073835c801ce059e0073815c801ce0f7a007381a4801ce0a760073839f801ce0c0e0772802fc018400bf0a79002fc0dd400bf09db002fc0ddc00bf0043002fc128400bf00fd002fc020c00bf0017002fc007400bf01f9002fc007c00bf05a5002fc0f6400bf0a5f002fc20cc00bf0373002fc0dc400bf0093002fc017c00e703d50039c023400e705450039c148400e7038d0039c0de400e7035d0039c0d8400e70073004ac1424012b0067004ac011c012b0967004ac1c0c012b05c104b44017e003e005f800e8017e002e005f80218017e00c2005f80498017e14f2005f81ba8017e13b6005f81bb8017e0942005f807e8017e010a005f803e8017e00fe005f81ab8017e06b6005f81af8017e06c6005f82d28017e0f56005f81b98017e06e2005f852f8017e06d2005f81b28017e06c2005f81ae8017e110a005f85478017e06b2005f81c68017e0336005f80868017e00a6005f81be8017e00be009581bc80256015a009581c08025607d60095804a8033e0bb200cf805c81d62015b0a5f0056c0564015b0a790056c0ddc015b09db0056c060c015b09110056c0664015b070d0056c1fe4100d009583d58025606ea009581b88025607d600958165802560d720095834a8174200bf0359002fc0d5c00bf035b002fc0d7c00bf0363002fc0d9c00bf0a79002fc0dc400bf02d1002fc0f6400bf0375002fc276c00bf0545002fc152c00bf005f004ac151c012b06bb004ac174c012b065d004ac1764012b0355004ac1b34116d) (ReplayFast.packedGroup 3 0x3d50021c15d400870aa30021c1514008703790021c1cb4008700eb0021c14e4008703fd034d4007e0a1a001f81af8007e06c6001f81b38007e14f2001f81ba8007e13b6001f81bb8007e003a001f82508007e019a001f80408007e00fe001f852f8007e002e001f80b88007e02ea001f80b68007e07b2001f81b48007e09ce001f81c08007e06ca001f81b08007e071e001f81ab8007e0cca001f800f8010e0cc60043842e8010e13de0043815c8010e056e004383708010e1212088e800fc0da4003f0365000fc0d84003f038f000fc0d5c003f0665000fc297c003f0017000fc05cc003f050d000fc0d7c003f037d000fc0d8c003f0171000fc0e04003f016d000fc139c003f0367000fc29e4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f81bb8017e0942005f80448017e010e005f80428017e00fa005f80b88017e02da005f81688017e07b2005f80328017e00a6005f82ce8017e0b1a005f80c68017e06ce005f828a8017e0a1e005f81b18017e06be08e28021c29e4008703750021c276c008703770021c12840087010b0021c03f4008700cd0021c1694008703d90021c0dc40087) (ReplayFast.packedGroup 1 0x5f853c8017e06e2005f83d08017e0f0a005f80ec8017e1232005f83328017e002e005f80f68017e14be005f80ba8017e003a005f80218017e003e005f81ba8017e13b6))))
def a9 : List (Nat × Nat) := [(11,0xd00570278122041), (14,0xae04f0244102041), (15,0xd600ae04f024408202e), (33,0xd620e004882000a0041), (47,0x2e802b815209e04e824408202d), (57,0xd625d20708270130091040013408201f), (86,0x1ac4c6c5d107082b8150091040010405e02c), (97,0x358838412208002080c005e029)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x665000fc007c008b06630022c00dc008b00450028c0d7c00a308e10028c233c00a3035b0028c235400a30a7b0028c2adc00a300810028c020c00a305110028c0d9c00a3034b0028c285c00a302c10028c01ac00a304cd028540116003e0045852f8011614f20045800b80116042a004580118011613b60045837a8011606d2004580ba8011602aa004582d28011606ee004581b18011606ce004581c380116075e004582ac80116008a005181c0801460fba005184888014613e2005184288014606fa005180d6801461046005184768014615de005180c980146033a07f08022c0d8c008b03670022c0ebc008b05590022c29e4008b05a50022c297c008b09a90022c20ec008b09db0022c1bd4008b00170022c0854008b00230022c0e1c008b06650022c0dd4008b001f0022c198c008b00370022c0da4008b03650022c0d84008b035d0022c1514008b036b0022c242c008b01750022c0554008b07ad0022c207c008b03710022c0b44008b03d90022c1eac008b03730022c07ac008b073b0022c19b4008b03230022c0534008b09d30022c2754008b08510022c1c4c008b037d0022c2324008b00a50022c07dc008b005f0022c141c008b00d50022c0024008b082d0022c16e4008b00450028c014400cb00a30032c217400cb02cb0032c074400cb098d0032c000c00cb03c10032c24d400cb00970032c101c00cb00a10032c02440af1000380248000e0006046a8030c003400c30097025c400260cc60009815b800260586000980478002600120061800a80186097a085c802fc00dc00bf0019002fc017c00c305b90030c188c00c301f50030c031c00c300bf0030c107400c304f30030c07c400c300ef0030c024400c30031025d4017e0032005f80e68017e105a005f820b8017e056e005f82538017e011e005f81638017e038e04bc8011c05d4004701550011c1f8c004701af0011c138c0047032f01ee4007e0cca001f852f8007e14f2001f800b8007e0f5a001f81ec8007e0f56001f81b88007e13b6001f80ec8007e0f42001f80a58007e1232001f83c28007e0dc6001f800e8007e0ab2001f841c8007e075e001f83e88007e0cc2001f81b38007e0a1e001f81aa8007e06c6001f83668007e06be001f84708007e06b6001f83598007e0a22001f803e8007e0102001f80418007e0e6a001f83cc8007e105a0794800ec29e4003b0a5f000ec275c003b014b000ec1a3c003b05a5000ec0ddc003b0375000ec0dcc003b09c1000ec2144003b032b000ec1c3c003b012304064005e14f2001781b88005e05a2001782d28005e07b2001783d58005e06ee001781ba8005e14be001784ed8005e002e001d80f68007602da001d80ba8007602e2001d809d8007602e6001d800e8007e0942001f80418007e010e001f807e8007e020e001f80218007e06d2001f800f8008e06ca002381b08008e06ba002380118017e06ae005f84428017e06b6005f81af8017e06c6005f81be8017e06ce005f81c08017e070e005f802f8018603ca006183d480186064a0061841f801860afe006182fd8018609b2006180ee80186059a006181628018603c60061803b8018600b60061838b8018607fe00618443801860406047a802fc0d7400bf0087002fc021400bf05a5002fc1eac00bf0375002fc0dcc00bf0371002fc2a0400bf038d002fc018400bf0321002fc045c00bf0053002fc152400bf03eb002fc077c00bf01dd037e4008e00be0023800b8008e03da0023852f8008e02ea0023800e8008e00860023800f8008e14f2002381ba8008e13b6002381bb8008e0942002380438008e010a002380418008e01020023803f8008e02e6002380b88008e02da002381b88008e05a2002381ec8008e0f56002381b98008e0cca002383318008e006e002380318008e06c6002382858008e06be002384308008e06b6002380328008e0f52002382c08008e0a22002382d08008e0bf6002384c38008e0596002380118019e10ba05028032c0d6c00cb00370032c15f400cb0ad50032c144c00cb001903094018e0cc6006383328018e06ce006381c08018e070e006384ef8018e0572085c802fc005c00bf01ed002fc297c00bf0175002fc007400bf0043002fc0da400bf0365002fc0d8400bf035d002fc007c00bf0a79002fc0dd400bf09db002fc0ddc00bf04a1002fc021c00bf0083002fc05cc00bf013b002fc05c400bf016d002fc0dc400bf02d1002fc169400bf03d9002fc1e8400bf005f0031c0d5c00c708850031c0d6c00c7035f0031c0d8c00c7037d0031c0e0400c703870031c018400c701e50031c1ea400c701290031c20fc00c7057f0031c17ec00c704d90031c077400c701e303144018606ae006181ad8018606be006181b18018606ce006181ae8018606b20061804380186010a006183d58018606ea006181b98018606e20061854080186071a006181908018600a6006180ca801860a92006181f58018606f2006180ef80186009e006180ee801860592006182a8801860f8200618100823ea00bf0a79002fc1e8400bf01d9002fc005c00bf01ed002fc297c00bf0175002fc007400bf0043002fc007c00bf0375002fc276c00bf0377002fc128400bf0081002fc01f400bf0173002fc05b400bf03d9002fc0dc400bf0665002fc246400bf0727002fc018400bf035f002fc218400bf035b002fc017c00c707a90031c144400c707350031c261c00c700230031c0e1c00c709950031c25fc0a15005f853c8017e0cca005f800b8017e03da005f852f8017e02ea005f800e8017e0086005f800f8017e06e2005f80b68017e02e6005f81ba8017e13b6005f81bb8017e0942005f803e8017e0102005f80ec8017e1232005f80308017e06be005f81ad8017e10c2005f85128017e0f42005f83c28017e0112005f80438017e010a005f80b88017e05a2005f82be8017e0a26005f82c68017e00be006380c682a2a00c303690030c276c00c303630030c0df400c303670030c0e1c00c306950030c008c00c302b50030c27840be1) (ReplayFast.packedGroup 3 0x3230028c053413a1004580f38011614f20045852f8011606ca004581b0801160f6a004581ba8011600aa004581bb8011600ea004584ed801160f5600458442801160d6600458042801160106004580408011600fe004581ab8011606b6004581af8011606ba004583d680116103e0045835f8011602aa0045843e8011606b2004581b88011605a2004581ec8011606e6004580e7801160992004581a58011603a6004580178011600d60045846180116099a004581be80116124e004583c0801160c1e05d0800fc297c003f0a79000fc005c003f0215000fc008c003f05a5000fc26a4003f07ad000fc207c003f01e7000fc0dc4003f02d1000fc0f64003f0833000fc0dd4003f0373000fc276c003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9db0028c1bd400a302150028c008c00a303870028c1eac00a303690028c0d9400a303610028c221400a306b30028c021400a3007f0028c079c00a307b50028c0d7400a303590028c242c00a307ad0028c207c00a303d90028c0ddc00a303750028c0dcc00a301eb0028c1ecc00a300750028c011400a305d30028c197400a306a10028c0f3400a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f000ec0d5c003b035b000ec0d7c003b0363000ec0d9c003b03af000ec1564003b001d0028c29e400a305a50028c297c00a309a90028c151400a305470028c152c00a3) (ReplayFast.packedGroup 0 0xec005c003b))))))
def a10 : List (Nat × Nat) := [(1,0x9401a009203801b80a4048007), (4,0x5d004f027009a04901d80a4040005), (11,0x570278122041), (14,0x1c209e048820409a041), (15,0xba00e104f0244102041), (17,0x7102000f1070833c15e091), (34,0x34417441c20af04e024409e041015808803e012), (48,0x8f813c09a02a00e806801c00b), (49,0xd606872e804782380e0067033013c09c01f00ec05e020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6783d68019e103e006781ec8019e040e006781158019e045200678034826ea00cb00170032c014400cb0a790032c169400cb03d50032c151400cb03790032c0dd400cb09db0032c0ddc00cb04a10032c042c00cb01070032c01fc00cb03710032c0b4400cb03d90032c297c00cb08330032c1fa400cb07ab0032c0dcc00cb02070032c174c00cb05d90032c210c00cb07610032c28c40a750051853c801460b4a005181ea801460a8a005181bc8014606ea005184ed8014606ee005182508014614be005183d68014603ce005181ec80146040e005184d9801460dee005184dd8147a008b001f0022c0d5c008b035b0022c0d7c008b03630022c29e4008b03750022c276c008b03770022c0074008b04a10022c021c008b00830022c01f4008b007f0022c297c008b01750022c005c008b01550022c1eb4008b081f0022c079c008b03710022c0b44008b05a50022c0f64008b07e90022c1eac008b03690022c0d94008b03610022c0d74008b08850022c21f4008b03590022c1afc008b00510022c0e04008b07dd0022c2444008b005f0022c0e1c008b00450032c174c00cb06bb0032c176400cb08f70032c0e4c00cb06eb0032c0bfc00cb021f0032c23ac00cb035503664017e02ea005f80aa8017e0dc6005f83f18017e035e005f80118017e031e005f83218017e033e005f83e38017e024e042c8022c297c008b01550022c29e4008b03770022c05d4008b09110022c1f74008b07ad0022c207c008b03650022c0d84008b035d0022c1afc008b03590022c079c008b087d0022c1ed4008b08850022c0d5c008b035b0022c0d7c008b03630022c0d9c008b03750022c276c008b04a10022c0214008b00830022c0204008b007d0022c0dc4008b02d10022c1694008b03d90022c20cc008b07ab0022c073c008b0045002fc19dc00bf0465002fc119c00bf005f0032c174400cb00290032c1cd400cb05ff0032c132400cb05b30032c11c400cb03c10032c00fc00cb03970032c23a400cb05cb050f4017e0406005f853c8017e06e2005f81688017e07b2005f83d58017e14be005f84198017e13b6005f833b8017e06ea005f81bb8017e0942005f807e8017e0116005f80428017e0106005f80408017e00fe005f80aa8017e03ce005f82d28017e039e005f801b8017e09b6005f83078017e14a2005f852b8017e0992005f81a58017e03fe005f81788017e005e005f84ab8017e110e005f81e08017e0b0e06688028c0da400a303650028c0d8400a3035d0028c0d6400a30a5f0028c005c00a301550028c079c00a30a790028c007c00a3087d0028c1ed400a308850028c0d5c00a3035b0028c0d7c00a303630028c0d9c00a303750028c276c00a303770028c007400a304a10028c022400a300850028c020c00a3007f0028c1eb400a3081f0028c0f6400a307ab0028c0dcc00a301eb0028c1ecc00a301e30028c01d400a300570028c0fd400a303870028c011400a305d30028c1a8400a304d10028c1cdc00a305d90028c074400a300d90028c0c8c00a3014d0028c231c00a305510028c274400a3083502d140116057e0045853c8011606e2004581688011607b20045852f801161066004583d58011613b60045833b80112003f0a79000fc0dd4003f09db000fc0ddc003f001d000fc1284003f0085000fc020c003f0081000fc01f4003f0a5f000fc05d4003f0017000fc0554003f07ad000fc079c003f0371000fc0b44003f03d9000fc20cc003f07ab000fc073c003f0665000fc007c00a301d90028c0c9c00a3014b0028c26fc00a3011f0028c246400a306e30028c071c00a307a30028c260400a305570028c074400a3098d0028c0acc00a305ab0028c128c00a306ed0028c014400bf035f002fc238400bf035b002fc235400bf0511002fc158c00bf05ff002fc198400bf0355002fc1b3400bf0795002fc23d400bf082d002fc015400bf03eb02814014606d2005180408014600fa0051853c801460b4a005181ba8014606e2005184ed8014606c6005181be8014606ce005181c3801460ade00518351801460992005181bc80146007e005182a2813ca003f0665000fc29e4003f0375000fc276c003f0377000fc0074003f04a1000fc020c003f0081000fc297c003f0175000fc07e4003f0017000fc0554003f07ad000fc207c003f01e7000fc0dc4003f02d1000fc0f64003f0833000fc0dcc003f01cf000fc198c003f0037000fc007c00a303630028c0d7c00a308e10028c0d6c00a308d50028c144400a302c10028c291400a3066d0028c0c8c00a3014d0028c1f7400a308c70028c1b8c00a309d50028c2adc00a3050b0028c0d2c00a3006b02664007e14f2001f81ba8007e13b6001f81bb8007e003a001f82508007e14be001f800b8007e02aa001f81b38007e00a2001f83ee8007e118e001f82a28007e07aa001f800f80e0200a306650028c29e400a303750028c198c00a300370028c276c00a303770028c007400a304a10028c020400a3007d0028c01fc00a30a5f0028c05d400a303d90028c0dc400a301a10028c19b400a306c10028c258400a30ad90028c285400a302dd0028c0d2400a3054502794007e06ce001f83318007e0cca001f853c8007e06ea001f84ed8007e06ee001f800e8007e0942001f80408007e00fe001f800b8007e07b2001f852f8007e10ba001f84ee8007e131a001f815b8007e0cda001f80a68007e118e001f83718007e0a8a001f841d8007e070e001f84168007e0c9605b8800ec297c003b0175000ec005c003b0155000ec29e4003b07ad000ec207c003b068f000ec079c003b05a5000ec1eac003b0377000ec0dcc003b09db000ec0854003b06f5000ec0da4003b0365000ec0d84003b035d000ec007c003b0357000ec2214003b07b5000ec1afc003b035b000ec1acc003b035f000ec0214003b0363000ec0d9c003b03af000ec1564003b001d0028c0e0400a309110028c214400a301ad0028c102c00a302030028c067400a3019f0028c119c00a307f10028c078c1055) (ReplayFast.packedGroup 3 0xa930032c105400cb031503654014606ae005181ad8014606be005181b18014606ce005183d680146103e00518347801460f56005181ba801460f66005184ad8014600ae0051840280146035a005180fd801460e1a05508022c29e4008b03750022c276c008b03770022c0074008b04a10022c0204008b0a5f0022c05d4008b00170022c0554008b03710022c0b44008b05a50022c20cc008b00450028c0f5400a305450028c0de400a308c70028c2b6400a300510032c019400cf08650033c01cc00cf05d10033c019c00d309110034c1c3400d3036d0034c208c00d30a090034c07fc11390067853c8019e0b4a006781ea8019e0a8a006781bc8019e06ea006784ed8019e06ee006782508019e14be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f82508007e0106001f80428007e003e004581ab8011606b6004581af8011606c6004580228012e0296004b84eb8012e137e004b80e38012e00ca004b84ec8012e06ca004b81b08012e06ba004b84428012e0f6a004b843e8012e1186004b80ef8012e0096005180288019e0702006781ea8019e1376006781bc8151200cb014b0032c04ac00cb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d80aa8007614f2001d83d680076103e001d80f38007606e2001d8168800760b4a001d81ec8007606ee001d81ba8007606e6001d81038007613b6001d80ba80076003a) (ReplayFast.packedGroup 0 0x1d852f80076002e))))))
def a11 : List (Nat × Nat) := [(14,0x708278122041), (47,0x7101e20e1067833415e091), (50,0x70834019a0bb05802bc13a091)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c7020b400be003e002f8028800be06c2002f81ae800be14be002f853c800be002e002f83d6800be103e002f8033800be0d7e002f81ba800be13b6002f81bb800be0942002f8300800be110a002f8042800be03ce002f83da800be00fe002f8307800be09b6002f801b800be0096002f81ab800be06b6002f81af800be06c6002f81c0800be02e2002f81b3800be02aa002f843e800be0106002f8040800be003a002f81b8800be05a2002f81ec800be1066002f83d5800be06e6002f80e7800be03aa002f8022800be070e002f81a5800be0cee002f8486800be005e00698035801a6039a00698461801a6099a006981d3801a6124e006980e5801a6057e06128033c007c00cf00510033c0d8400cf004b0033c29e400cf03750033c276c00cf03770033c128400cf01070033c022c00cf00850033c020c00cf00810033c01f400cf007f0033c007400cf0a5f0033c005c00cf01550033c1eb400cf01e70033c0dc400cf02d10033c0f6400cf08330033c1eac00cf03730033c081c00cf01cf0033c199400cf06630033c00dc00cf00e30033c019c00d303630034c0d7c00d308e10034c0d6c00d308d50034c136c00d3060f0034c144400d302c10034c297400d306010034c295c00d3088d0034c296400d300690039c145400e701710039c038400e701d50039c011400e7050f0039c0d2c00e706770039c01ac00e700310039c264400e704610039c133400e702ed0039c12a400e703ab0039c037400e703990039c181c08e9006984ed801a614f20069852f801a61066006981ec801a6002e006980f3801a606e200698168801a6003a0069800f801a606ea006981bb801a6094200698028801a606c200698025801a60cca00698331801a6006e00698071801a600ce006981b1801a606be0069846a801a611c2006983d6801a606b600698288801a614ba0069852c801a6010a00698045801a605820069852b801a600fe00698307801a609b60069807e801a601060069803e801a6103e006982d2801a606e600698103801a614f600698472801a606f200698506801a6114a006980c0801a60b8200698381801a60cda0069806a801a607e20069840b801a60a16006980e382b8a00cf06630033c199400cf00810033c01f400cf01550033c169400cf08330033c0dd400cf03710033c0d9c00cf03810033c05c400cf00e10033c011400cf03870033c019c00d30af50034c209415f9004581b9801160646004580aa80116035e00458022801a6062607c68033c0dc400cf03750033c20cc00cf00810033c01f400cf01550033c05c400cf00e10033c209c00cf011b0033c0dcc00cf03230033c075400cf06650033c198c00cf00370033c01fc00cf05a50033c0d2c00cf01d30033c2bdc00cf01cd0033c0e9c00cf01cb0033c049c00cf0afb0033c1c3c00cf02cf0033c074400cf0b090033c07c408310051853c8014606ea005184ed8014606ee0051825080146003a0051852f80146002e005180aa801460b4a005184198014606ca005181b4801461546005180b480146008600518109801460b0e0051821b8014603da005185728014615fe005180d480146161a005183f180146032e05ae8025c01440097004b0033c0d5c00cf035b0033c0d7c00cf03630033c0d9c00cf0a790033c0dd400cf09db0033c0ddc00cf001f0033c128400cf00fd0033c021400cf00830033c007400cf0a5f0033c005c00cf01550033c1eb400cf081f0033c079c00cf05a50033c1eac00cf03710033c0d7400cf08850033c1ed400cf087d0033c0d6400cf07b30033c174c00cf00570033c006400cf07370033c1e0c00cf00d90033c031400cf06b70033c1c0c04ad005180258014614f2005181ba8014613b6005181bb80146003e005182508014602160051800e80146002e005181ec8014606e20051852f80146040e005180288019e07aa0067832b8019e0aea006785518019e01c6006781fc8019e0b0e006780658019e00f200678357822a200a303570028c0d6c00a3035f0028c0d8c00a303670028c29e400a303750028c276c00a303770028c128400a3010b0028c03f400a300850028c020c00a300810028c01fc00a30a5f0028c055400a307ad0028c207c00a301e70028c0dc400a302d10028c169400a303d90028c20cc00a307e90028c1eac00a303730028c073c00a303690028c0d9400a303610028c0d7400a308850028c1ed400a3087d0028c1afc00a307b30028c078c00a302bf0028c01d400a300770028c015400a300570028c0fd400a303870028c0d2c00a304c90028c19dc00a3002f0028c01ac00a3006f0028c230c00a304cd0028c11a400a303510028c249c00a301c30028c183c00a302990028c1c3c00a3024d0028c16a400a3036f0028c094400a30703029e4012e14f2004b81ba8012e13b6004b81bb8012e003e004b82508012e019a004b80428012e0106004b80408012e00fe004b800e8012e14be004b800b8012e0f5a004b80f38012e07b2004b84198012e0f56004b81b98012e0cca004b83318012e10ba004b801b8012e13ba004b81568012e0596004b80e88012e0572004b815b8012e01c6004b83368012e0646004b80228012e0096005181b18014606be005184708014606b60051846a8014607d60051826d801460a220051815f8014614aa005183308014606aa06cc8025c0d9c009703870025c27bc0097088f0025c23941059004580aa801161066004581f28011606ee004581ba801160fc6004581fa80116035e004580af801160f8e004580b680116026e004580aa801160d1a004581d3801160612031e800fc0074003f0a5f000fc29e4003f0017000fc1eb4003f01e7000fc1694003f03d9000fc20cc003f09db000fc242c003f0871000fc26a4003f03af000fc1f44003f0367000fc0d8c003f035f000fc2384003f08cf000fc0d6c003f08d5000fc0d5c003f0511000fc1994003f0663000fc2974003f08db000fc1b34003f0111000fc043c003f0355000fc2374003f0661000fc209404bd) (ReplayFast.packedGroup 3 0x69800e801a60d1e006982d2801a61066006983d5801a606e6006981b8801a60b8200698381801a60dba006982a8801a6019200698324801a6039a006981d3801a6024e00698387801a6109a0069810282792005f0a5f0017c007c005f00510017c0d84005f004b0017c019c005f03570017c0d6c005f035f0017c0d8c005f03810017c05c4005f03670017c0d74005f0a790017c005c005f07ad0017c207c005f06bf0017c2214005f03750017c276c005f03770017c1284005f00830017c0204005f001d0017c0554005f03710017c0b44005f03d90017c20cc005f03730017c00dc005f06010017c00bc00d304350034c1b8c00d303870034c0d2c00d3090d0034c01ac00d301cd0034c230c00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6981b0801a606ba0069852f801a6002e006983d6801a6103e00698033801a60d7e006981ba801a613b6006981bb801a6094200698042801a60116006980f3801a60f6a00698442801a614ae00698017801a60096006981ab801a606b6006981af801a606c6006981c0801a602e2006981b3801a602aa0069843e801a601fa00698041801a60102) (ReplayFast.packedGroup 0 0x69853c801a607b20069800f801a600a2))))
def a12 : List (Nat × Nat) := [(15,0x9e04e0244102041), (23,0x1ac013c09c048810403e01d), (34,0x3880f1070033c15e09e04e0264122020), (37,0xc6c09e04e024409a041), (40,0x65f04f0244100041), (51,0x5d004f0270122041), (52,0x6b004f0270122079027810403e01a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3af0014c0d9c005303630014c2384005306b30014c01f40053035f0014c0d6c005303570014c1994005300170014c1eb4005305110014c0dc40053001f0014c0764005309190014c1cd4005301e70014c2354005302c10014c020c005305ff0014c0214005307d10014c1694005309a90014c0854005301550014c0b44005303770014c0dd4005301cf0014c00f4005300750014c1dd4005303eb0014c1194005304670014c236c005305150014c11c4005302030014c0444005305990014c05c4005303970014c23b404b9001f800e8007e14be001f800b8007e02aa001f853c8007e0f5a001f840f8007e03ce001f81b88007e05a2001f81ec8007e1066001f81bb8007e06ea001f84ed8007e003e00298250800a600fe0029803e800a6010600298042800a6010e00298045800a600a2002981b0800a606ba002981ac800a600ce002981ab800a6110a002983da800a610fa0029835f800a606b6002981af800a606c600298017800a60052003182e9800c600960031821a800c60d76003182ec800c60dc60031847b800c6070e00318018801a605de0069852b801a60cba00698157801a606aa06cc8025c007c009700510025c0d8400970a790025c019c009708850025c0dd4009709db0025c0ddc009704a10025c0214009700170025c079c00970a5f0025c1ed40097007f0025c0d74009703590025c05540097087d0025c00bc009700290025c174c0097060f0025c136c0097004b0034c0d5c00d3035b0034c0d7c00d303630034c0e0400d301710034c0da400d307ad0034c207c00d306bf0034c022c00d300830034c007400d303710034c0b4400d303d90034c20cc00d307ab0034c011400d308270034c0e1c00d3011b0034c00c400d302ef0034c015c00d30a570034c197400d304650034c119c00d302af0034c0d5400d301cb0034c080c00d306cd0034c0e9c00d303c10034c1b2c00d300490034c133400d304690034c0df400d301ff0034c059410010031800f800c600a2003181b0800c614f200318033800c6110a003181ba800c613b6003181bb800c6094200318042800c6002e003180f3800c614be003183da800c600fe003181ae800c606b2003180aa800c610fa00318017800c60052003182e9800c60c1e0031826d800c60096003181ab800c606b6003181af800c606c6003181c0800c602e2003181b3800c6075e003182ac800c60fce003183d6800c6103e0031835f800c6011200318041800c606e200318168800c60b4a003181ec800c60062006981bc801a6043e00698475801a606aa00698366801a6078200698024801a6118600698234801a6053e006980ff801a60d7a006982a8801a603f6006982f9801a6100a0069834f80dea0063001f0018c0144006303610018c29e4006300670018c2214006303750018c276c006303770018c1284006300850018c005c006301e70018c297c006307b50018c01fc0063035d0018c0d64006301550018c21f40063002f0018c00a4006305d30018c183c006304db0018c012c006303570018c0d6c0063035f0018c0d8c006303810018c0da4006303670018c1eb40063081f0018c1afc0063010b0018c041c006300fd0018c020c0063001d0018c0dc4006302d10018c1694006303d90018c20cc006307e90018c1eac006303730018c081c006308a50018c1704006307030018c0ecc006306b70018c1544006309550018c0db4006308250018c068c0063071f0018c0dbc006309e50018c2304006305430018c03ac006302050018c0df4006303ef0018c185c006301ff02d7400be14f2002f81ba800be13b6002f81bb800be0942002f82d2800be07b2002f852f800be040e002f81ea800be1376002f81bc81512005300670014c0d5c0053035b0014c0d7c005303630014c0d9c0053001f0014c0144005303610014c0d7400530a5f0014c29e4005300170014c1eb40053081f0014c1afc005301550014c079c0053087d0014c1ed4005308850014c0d640053004b0014c0dd4005309db0014c0ddc005304a10014c0214005300830014c02040053007d0014c0074005303710014c0b44005305a50014c0f64005308330014c1eac005301cf0014c00bc005300310014c10d4005305d10014c1b8c005300290034c17fc00d307350034c0e1c00d3034b0034c19dc00d3003f0034c00f400d300750034c1dd400d304650034c23a400d304710034c287c00d305cb01cb400c6005e0031852f800c6003e00318028800c606c200318025800c600ce003181ab800c606b6003181af800c606c6003181c0800c602e2003181b3800c606ba0031853c800c6002e003183d6800c6103e0031835f800c602aa003180f3800c610fa003183da800c6110a003181ac800c606ea003184ed800c606ee00318250800c6010a00318040800c6003a003181b8800c605a2003182d2800c607b200318419800c60f56003180e7800c603aa00318022800c6070e0031833b800c600620069801e801a600f20069803a801a608ca00698233801a6039600698101801a6074e006980e6801a60d96006980e1801a608e200698034801ce048e00738474801ce01920a608034c042c00d300fd0034c033400d300830034c1fa400d307ab0034c0dcc00d303710034c1ab400d300690039c150400e703030039c0e4c00e701890039c0b8400e701ff0039c193400e709570124401a60102006983f4801a60f56006981ba801a606e2006984f0801a60bba006983b2801a607260069833a801a60d9a0069817f801a6104a05d48018c00bc006303cf0018c007c006300510018c0d840063035d0018c297c00630a790018c005c006307ad0018c207c006300670018c1afc006303590018c0dd4006309db0018c0ddc006304a10018c042c006300810018c0074006303710018c0b44006305a50018c0f64006307e90018c1eac0063034b0018c00c400d300690039c0de400e702470039c23a400e700c90039c192400e7082d0039c14fc00e701c30039c19ac00e7070f0039c1cfc04a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3181ad800c606be00318014800c600a2003181b0800c606ba0031852f800c614f20031800b800c60f5a0031840f800c60d7e003180aa800c603ce0031843e800c60f6a00318442800c6075e0031800f800c60f420031800e800c606ea003184ed800c606ee00318250800c615a2003181b4800c601fa00318045800c6010a00318041800c60102003181b8800c605a2003182d2800c607b2003181b9800c614ae003181a5800c6099200318035800c6118600318266800c6038e003181be800c602e6003184df800c6025a00318210800c6039a00318324800c6046600318388800c60712003182e0800c60e0606968017c29e4005f03750017c276c005f03770017c00a4005f04a10017c041c005f00810017c007c005f03270017c1e84005f01d90017c0074005f00170017c1694005f03d90017c1eac005f03710017c297c005f09190017c2aa4005f0ab10017c1324005f05450017c2094005f070f0017c075c005f00790017c2a1c005f01230017c0c54005f01f5021f400a614f20029800f800a60f420029800e800a614be0029800b800a602aa002981ec800a60f56002981b8800a613b60029810a800a610e2002981d7800a606ce002981b1800a606be00298470800a606b600298359800a606ae00298040800a60cca002983c2800a60052002f81a5800be0a1e002f80b6800be0fc6002f80d7800be09c6002f819781022005309db0014c29e4005307ab0014c297c0053001d0014c21c40053) (ReplayFast.packedGroup 0 0x318017800c606ae))))
def a13 : List (Nat × Nat) := [(15,0x4f0270122041), (20,0x4f0244102041), (23,0x1abcba009e048813c08201f), (24,0x1abc13c091027810403e01a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33502054007e14f2001f800b8007e14be001f80ba8007e03d2001f800e8007e1216001f80a48007e06ee001f81ba8007e06e6001f81b88007e0cfa001f810a8007e135a001f82d28007e11c2001f81b18007e06ce001f81d78007e0ab2001f83898007e135e001f84ed8007e0dea001f81b48007e06ca001f81b08007e105e001f84058007e1066001f84108007e0412001f807c8007e088e001f84f58007e038e001f820b8007e0de6001f836a8007e13560848800ec0524003b0739000ec04cc0df10017853c8005e06e2001781688005e07b2001783d58005e06ee001781ba8005e14be001781038005e039e001784ed8005e002e001d80f380076103e001d83d68007602aa001d800e8007e003e002180ec800860f4200218014800860942002180288008615a20021803e80086010600218042800860116002181b08008606ba002181ac80086004200318409800c613fe003181ab800c6110a003183da800c610fa0031835f800c606b6003181af800c606c6003181b3800c6007a00318452800c60062003f8177800fe00ae003f852b800fe0cba003f8232800fe0552003f81aa800fe0d9a08f4801ec073c007b0813001ec0d5c007b035b001ec0d7c007b01d9001ec27fc007b002f001ec0da4007b0377001ec0c9c007b0155001ec1eb4007b081f001ec1694007b0833001ec1eac007b0375001ec095c007b021f001ec23ac007b0599001ec0d54007b037d001ec1b34007b0173001ec23d4007b01c9001ec0154007b06ed001ec1194007b0467001ec2a5c007b09bf001ec072c007b0203001ec1084007b08ed001ec1b2c007b0315001ec0594007b086d001ec10b4007b042f001ec0614007b0145001ec0e8c007b07eb021b400c614f20031800f800c60f420031800e800c606ea003184ed800c606ee00318014800c609420031852f800c6002e003183d6800c615a200318017800c6039e00318010800c61026003181ab800c606b6003181af800c606c6003181c3800c606ce003180aa800c603ce00318028800c606c20031843e800c6110a003180ec800c606ba003181ac800c613fe00318085800c601fa00318066800c60106003181b8800c605a2003182d2800c607b200318419800c60f56003181b9800c60b8200318381800c60ec2003182a8800c60d6e0031805b800c6112600318326800c60d2e00318435800c6143e00318443800c6107a0031841280dba00430a5f0010c29e4004300170010c007c0043002f0010c0dd4004309db0010c0ddc004300290010c1284004300fd0010c022c004300850010c020c0043007d0010c0c9c004307a10010c07640043001d0010c1eb4004301e70010c0dc4004302d10010c1694004303d90010c0dcc004300210018c0d8c0063035f0018c23840063035b0018c2354006303570018c1444006309190018c1e14006302c10018c229c00630031001ec143c007b0aa9001ec2ac4007b018d001ec1514007b0825001ec23d4007b0379001ec0db4007b05c3001ec17040f3d0031853c800c607b20031852f800c60042003181b1800c611c20031800b800c603ce003181af800c611aa003183d6800c606b600318288800c60582003181ba800c613b6003181bb800c6005200318250800c606e20031800f800c60f42003181ab800c60f0a00318453800c600fa003180ec800c612320031839a800c60106003182ff800c6020e00318044800c6010a00318040800c605a200318419800c60fd2003183d5800c6040e003180e7800c60cee00318264800c6007e0031801e800c600f20031803a800c611ea003181f5800c608ca00318233800c614b200318238800c601ae0031806f800c6072e00318176800c6057a00318177800c60f8a00318234800c600e20031823a800c607e600318077800c60b92039a8010c297c00430a790010c005c0043001f0010c00bc004307a10010c0074004303750010c276c004303770010c00a4004304a10010c1eb400430ad10010c0d9c0043002101c3400be06ee002f8193800be02aa002f81f2800be06e6002f81b8800be02da002f8371800be0fc6002f809b800be035e002f82f6800be0d1a002f8096800be0842002f83e3800be02b6002f8183800be062a031e8010c0ebc004305590010c0a1c004300290010c0144004303610010c0d74004303590010c29e4004303750010c276c004303770010c12840043010b0010c041c004300850010c02040043001f0010c1e840043001d0010c297c004300170010c1eb400430ad10010c0c9c0043081f0010c0dc4004302d10010c1694004303d90010c1fa4004307ab0010c00bc004308850010c1afc004300310010c075c0043003f0010c00f4004300790010c01d400430a970010c012c004303790010c1514004303890010c215c0043053f0010c13cc004308950010c13ec00430a130010c008400cf07130033c019c00d303bd03874012e0052004b80288012e06c2004b81ae8012e14be004b853c8012e002e004b83d68012e103e004b80178012e0d7e004b80f38012e0f6a004b84428012e0f56004b81ba8012e13b6004b81bb8012e0942004b80428012e0062004b803a8012e08ce004b81018012e003e004b83d08012e003a004b85688012e152e004b80958012e02e2004b82328012e0f66004b803c8012e007a004b801f8012e03ae004b81ab8012e06b6004b81af8012e02aa004b843e8012e06e2004b81688012e07b2004b84198012e0cee004b81438012e06b2004b81b48012e0216004b80838012e0106004b80408012e03b2004b81b98012e039e004b83568012e00d2004b82388012e009600738033801ce0bfe0073850f801ce0b9603968034c070c00d3059f0034c0a5c00d306cb0034c077c00d305b50034c108400d303c90034c1bb406f9006781bb8019e064e006783d08019e03b2006782d28019e0f56006781b98019e1176006783788019e104a006783878019e150e006780fa80e92009703c10025c2984009700490025c27b4009704690025c07fc12ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f84708007e06c6001f81b38007e075e001f82ac8007e0e26001f84198007e1042001f84ed8007e0dea001f81b48007e06ca001f81b08007e03d2001f84178007e0cda001f800e8007e0042001f84248007e021a001f81be8007e0172001f81908007e03b6001f80e78007e1036001f81588007e1016001f81688007e0fd2001f83d58007e0082001f807d8007e003e002981c8800a603ba00298317800a613d6002980ff800a6038e04308010c29e4004303770010c0dd4004303710010c005c004301490010c0dcc0043067d0010c169400430a5f0010c05d4004308e10010c0d8c004303670010c0ebc004305590010c26bc004301e90010c0854004309ad0010c2664004301a50010c23fc0043) (ReplayFast.packedGroup 2 0x3c005c000f01db0003c29e4000f01cf0003c206c000f0a5f0003c20cc000f08210003c19b4000f02b10003c202c000f03710003c0b44000f09db0003c124c000f09eb0003c001c0dd1001f84858007e002e001f80a48007e14f2001f81bb8007e06ea001f81b98007e06e2001f833e8007e042a001f852f8007e02ea001f84d68007e0b4a))))
def a14 : List (Nat × Nat) := [(3,0x2e815f823009102c012408200a), (11,0x278122041), (14,0x7101c20d005802bc13e091), (15,0x23a0e10488204082031), (16,0x1c20ad0488204082031), (23,0x3880f106782bc13a091)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f83368007e03b6001f80e78007e1036001f84708007e1016001f82888007e1476001f800f8143200530a5f0014c29e4005300070014c21c4005303af0014c0d9c005303630014c0d7c0053035b0014c0d5c005307d10014c1694005309a90014c242c005308db0014c1b34005301110014c043c005303550014c2374005306610014c209404bd001f853c8007e14be001f84198007e002e001f84108007e000e001f84388007e075e001f81b38007e06c6001f81af8007e06b6001f81ab8007e0cda001f80ed8007e039e001f840d8007e13b6001f83d58007e11c2001f83598007e010a001f80418007e00fa001f82d28007e1352001f810a8007e06e2001f81688007e06ea001f80f38007e11aa001f81608007e09b6001f847a8007e11b6001f80888007e021e001f838c8007e11ba001f84778142a000f0a790003c276c000f06f50003c0da4000f03650003c0d84000f035d0003c1694000f0a5f0003c26a4000f02150003c005c000f067d0003c20cc000f08210003c076c000f03710003c0b44000f03d90003c1eac000f03770003c0dd4000f03730003c073c000f01750003c0524000f001f0003c1acc000f007f0003c01f4000f00830003c0214000f00210003c001c005301570014c0564005308fd0014c2a7c005303630014c206c0053066d0014c0d9c005302b10014c0ebc0053083b0014c1564005309af0014c241c005303810014c04c4005305f70014c22dc005308f502834001e13b60007853c8001e0f560007800f8001e0d66000780438001e010a0007803e8001e002e000785198001e02920007837a8001e06d2000781b28001e06c2000781ae8001e06b2000782d28001e14be000784d48001e05120007810a8001e1066000784108001e06e2000781688001e07b2000781ba8001e06e6000780148001e03c2000783728001e021a00078003800f606ae003d843e800f6107e003d81ad800f600a6003d81af800f606c6003d81be800f606ce003d81c3800f60702003d8458800f611be003d81f5800f600d6003d8165800f60592003d8163800f60926003d845d81a12000f0a5f0003c29e4000f03730003c0854000f010d0003c1ea4000f00170003c0084000f09db0003c1eac000f001f0003c1acc000f00870003c01f4000f01490003c0ddc000f03750003c0dc4000f067d0003c05d4000f09ad0003c28cc000f06f50003c242c000f08330003c2084000f01db0003c0b44000f03d90003c073c000f081b0003c19b4000f02b10003c001c007b0363001ec142c007b035f001ec124c007b035b001ec1434007b057d001ec01ac007b0513001ec1364007b06db045b4001e002e000780ed8001e14f2000780e78001e10360007852f8001e1066000784108001e0cda000781588001e06e60007810a8001e021a000780a48001e0dca000784ed8001e0f560007800f8001e0d66000780438001e010a0007803e8001e00fe000781bb8001e06ea000781b88001e0cfa000780ba8001e135a000785198001e0b4a000784d48001e0a8a0007837a8001e06d2000784858001e05a2000781ec8001e06ce000781c38001e0702000781d78001e0a96000782688001e0bee000784718001e0ab2000783308001e0076000781af8001e0e26000781aa8001e06fa000782978001a00530a5f0014c29e4005300170014c0084005309db0014c1eac0053001f0014c1acc005300830014c0524005303770014c0dd4005303730014c0dc40053067d0014c0854005301750014c26b4005306f50014c0da4005303650014c0d840053035d0014c169400530029001ec0d5c007b057f001ec0e2c007b0a8f001ec0d6c007b06f3001ec0d7c007b01c7001ec0d8c007b0425001ec0d9c007b01ff001ec0ebc007b099902ac400a614be0029853c800a6002e00298010800a613b6002983d5800a6003e00298359800a601060029803e800a600fe002980a4800a606ee002981ba800a606e6002981b8800a60cfa0029810a800a602ea002984d6800a6121600298405800a6106600298410800a603b600298168800a6039e0029840d800a60cda00298014800f606c6003d81af800f610b6003d81ad800f60a1a003d82c0800f60de6003d808a800f60a22003d851d800f6038e003d8333800f60ed6003d8230800f60ac6003d82fb800f6058606ee8014c005c005301db0014c29e4005301cf0014c206c00530a5f0014c20cc005308210014c19b4005302b10014c0084005309db0014c1eac0053001f0014c1acc005300870014c020c0053007d0014c01fc005301490014c0ddc005303750014c0dcc005303710014c19f4005302150014c05d4005309ad0014c28cc005305a50014c26a4005305450014c1bd40053090b0014c0b44005303d90014c0d9c005303870014c0ebc0053083b0014c1564005309af0014c1c4c005309110014c0e04005304d10014c17dc0053003b0014c01d4005308f50014c14bc0053026b0014c178c0053006b026c4008602ea002180aa80072003f0017000fc0524003f0a79000fc0ddc003f0375000fc0dcc003f0371000fc19f4003f0215000fc297c003f0175000fc26b4003f0a33000fc276c003f06f5000fc0da4003f0365000fc0d84003f05a5000fc26a4003f0545000fc242c003f080b000fc20cc003f0821000fc076c003f02d1000fc1fa4003f07ab000fc0f94003f01cf000fc07a4003f08e1000fc20bc003f0363000fc206c003f066d000fc0d9c003f0387000fc0ac4003f03af000fc152c003f0559000fc1984003f09af000fc1c4c003f0355000fc0ca4003f0911000fc0e04003f001d000fc0084003f0849000fc0c84003f010d000fc0df4003f00b9000fc007c005304d10014c17dc005301d70014c00ec005300070014c00a4007b0395001ec0774007b0031001ec0f2c007b0803001ec1fdc007b014101a0400c602fe0031832c81072005300b90014c0854005302090014c03cc005303030014c111c005304f30014c26ac0053002d0014c0244005308590014c07dc0985) (ReplayFast.packedGroup 3 0x3d829b81392005303af0014c0dd40053038f0014c14440053097f0014c0d3c005303790014c0a0c005305450014c1da4005305370014c153c0c49001f80a48007e0fb2001f809781b9a000f0a790003c297c000f08330003c005c000f08210003c076c000f03710003c0b44000f03d90003c1eac000f03750003c073c000f09db0003c001c003f0871000fc0ebc003f0367000fc0d8c003f035f000fc2384003f035b000fc1acc003f0357000fc206c003f066d000fc0ac4003f0029000fc007c007b07a9001ec218c007b0513001ec22dc0a19001f80148007e14f2001f852f8007e1066001f800b8007e1042001f80038007e10e2001f81d78007e06ce001f81b18007e06be001f81ad8007e06ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298003800a6094200298085800a601060029803e800a61016002981b8800a605a2002982d2800a607b2002981b9800a606d2002981c3800a606ca002981b0800a6109200298379800a6038e002983b5800a613d600298035800a600de002980f8800a60a5a0029800f800a606fa00298058800a60052003d805c800f606f2003d8389800f60a8a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29800b800a6104200298336800a611c2002981b1800a606ce002981d7800a60ab2002980f4800a6004200298519800a60292002980ba800a606ea002984ed800a606ee) (ReplayFast.packedGroup 0 0xa614f20029852f800a61066))))))
def a15 : List (Nat × Nat) := [(3,0x244102041), (15,0x3841a00c905802b413e091), (16,0x3880f107082bc13e091), (20,0x1ac0ba00e10540244082031), (24,0x2000fd07083541a00bc05c02c81480a0)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3650028c0d8400a3003f0028c00a400a30a5f0028c008400a30a330028c052400a301750028c0dd400a309db0028c0ddc00a300070028c128400a300fd0028c021c00a300830028c01f400a3080b0028c20cc00a308210028c0dc400a302d10028c0f6400a303730028c0d9c00a303870028c010400a306f30028c007c00a301c70028c1dac00a309eb0028c01ac00a300b90028c0df400a3035f0028c0d6c00a3050d0028c291c00a305110028c28ec00a304d90028c287c00a305c10028c1c0c00a30a590028c016c0d2d004181b38010613b60041853c801060fd2004181b9801060f560041800b8010603b6004180e7801061036004181b88010605a2004181ba8010606ee004180038010609420041801f801061462004181588010606ba004180148010614be00418010801061466004180a48010602ea0041808580106010e004181ec801060082005181c78014600960051851a80146146e0051840a8014601d60051830c801460e7a00518272801460e52005181db8160a0097003f0025c005c009701db0025c29e4009701cf0025c206c009702b10025c00a4009703750025c276c009703770025c001c009704a10025c022c009700830025c01f40097007f0025c202c00970a5f0025c20cc009708210025c0dc4009702d10025c0f64009707ab0025c15140097083b0025c287c009708b70025c00ec0097048b0025c141c0097079b01a640106007e004180038010614be0041853c801061066004184ed8010607b2004183d58010606e2004183b080106002e004180ed80106039e0041840d801060052004181ba8010606ee004182508010602160041807e801060116004180428010601060041803f8010605a2004183f4801060a2200418289801060e06004181608010609b600418307801060c2a004185318010604120041817f801061076004184978010611a200418439801060d42004183a382332007f0029001fc297c007f0a79001fc005c007f0021001fc28cc007f0149001fc07e4007f0375001fc276c007f0377001fc001c007f04a1001fc021c007f007f001fc202c007f0833001fc2084007f03d9001fc1eac007f0371001fc19b4007f0357001fc0d6c007f035f001fc0d8c007f003f0020c0784008307a90020c0564008306e50020c00f4008303650020c0d840083035d0020c0e3c008303590020c0e34008305d10020c014c0083008d0020c0e1c008303810020c237c00830a670020c00640083004d0020c197c008308550020c22d4008303830366400fe14f2003f852f800fe1066003f800b800fe1042003f8336800fe0052003f8010800fe1466003f80a4800fe02ea003f81ba800fe13b6003f81bb800fe000e003f8250800fe0216003f833e800fe1016003f81b8800fe05a2003f82d2800fe07b2003f81b9800fe007e004181ea801060a8a004181bc8010615b2004184d68010606de004182c3801060082004b81b08012e06ca004b828c8012e007a004b84da8012e02ae004b84d18012e0126004b80e681d32008303570020c00a400830a5f0020c29e4008300170020c0084008301490020c05d4008303750020c276c008303770020c001c008304a10020c0f64008303710020c2a7c0083038f0020c07940159003f8419800fe1042003f8336800fe06ae003f81ad800fe06be003f81b1800fe010e003f8041800fe00fe003f8405800fe0f56003f81bb800fe06ea003f81b8800fe06d2003f81c3800fe06ca003f81b0800fe06ba003f82bf800fe153e003f81c7800fe06b2003f81c5800fe09b2003f80ab800fe0de6003f82e8800fe0242003f803a800fe038e003f81c0800fe0f8604d08014c29e4005303750014c276c005303770014c001c005304a10014c042c005301070014c01fc00530a5f0014c20cc005300170014c2084005301db0014c0dc4005302d10014c1694005303d90014c1fa4005307ab0014c0dcc005302070014c073c005301e90014c00f4005303650014c0d840053082f0014c206c0053066d0014c00a4007f03d5001fc1514007f0379001fc210c007f0a31001fc1d840a750029800b800a614be002980a4800a603d20029853c800a6007a002981b2800a606c200298417800a60052003f8372800fe03b6003f80e7800fe1036003f8419800fe1042003f8336800fe0562003f8470800fe06c6003f81b3800fe075e003f82ac800fe0fce003f8519800fe02ea003f81ba800fe13b6003f81bb800fe000e003f8250800fe0216003f803e800fe00fe003f833e800fe06e2003f8168800fe0b4a003f81ec800fe0f56003f81b9800fe070e003f81c0800fe09a2003f80eb800fe00f2003f84d8800fe007e00418389801060b0e004181a88010606f6004180378010603820041824980106021a037c801fc29e4007f0375001fc0ddc007f07ab001fc005c007f01db001fc073c007f01e9001fc00f4007f0365001fc0d84007f082f001fc206c007f0a5f001fc20cc007f0821001fc19b4007f02b1001fc276c007f0007001fc1284007f007f001fc2384007f0363001fc0524007f0029001fc1b94007f0381001fc1344007f0079001fc00ec007f0a33001fc0e1c007f0367001fc05d4007f010b001fc041c007f03d9001fc0dc4007f0a1f001fc1ab4007f07b9001fc28dc0a89003d853c800f6002e003d8519800f60292003d852f800f602ea003d81ba800f613b6003d81bb800f6000e003d8250800f60216003d833e800f60b4a003d81ec800f606e6003d81b8800f606d2003d828c800f607aa003d84d3800f60a8a003d8318800f606f2003d856c800f61346003d84d6800f6136a003d810881c3200530a790014c0dd4005309db0014c0ddc005300070014c12840053010b0014c041c0053007f0014c297c005308330014c005c005308210014c076c005303710014c0b44005305a50014c0f64005307e90014c1eac005303730014c081c005301cf0014c206c0053066d0014c00a4007b03d5001ec1514007b0379001ec28c4007b0843001ec1d840a75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6982ac801a60fce00698033801a6120a00698379801a6038e006984f5801a603e200698296801a60e26006982c3801a606f6006980e08240a00cf02b10033c020c00cf007d0033c0dd400cf04db0033c22dc00cf08f5013440146002e005180ed8014614f2005180e78014610360051801f8014600520051852f801460042005185198014602ea005181ba8014613b6005181bb80146000e0051825080146010e005184058014607b2005184198014606e2005180288019e06c6006781af8019e06b6006782868019e0b020067844b8019e1476006782858019e003e0067842d8019e0afa0067856c8019e09b20067841d8143a00a300170028c076c00a30a790028c073c00a3081b0028c0da400a3) (ReplayFast.packedGroup 2 0x51853c801460b4a00518028801a606f20069800b801a603b6006980e7801a61036006981b4801a606ca006981b0801a606ba0069801f801a600520069852f801a60042006980a4801a602ea006981ba801a613b6006981bb801a6000e00698250801a600fa00698405801a6106600698410801a606e200698168801a607b2006981d7801a61076))))
def a16 : List (Nat × Nat) := [(20,0x708244082031), (30,0x68907082c0122041), (31,0x708244082018), (32,0xd0e6362e803841580a804881e409e041), (37,0x1da8d5e5fa2e803841580a804881e408202f), (40,0x3581abcba00e105802a0122041), (51,0xaa81c40a083e015c0a803c00f8070030016808003a019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d001fc1c0c007f0373001fc1704007f0a5f001fc20cc007f0017001fc2084007f066d001fc0d5c007f035b001fc0d7c007f0363001fc0d9c007f03af001fc00a4007f008b001fc0214007f03d9001fc1eac007f0207001fc073c007f0545001fc152c007f0551001fc0e24007f07e5001fc015c007f0a57001fc296c08c9003d853c800f614be003d8419800f6002e003d8410800f60cda003d8014800f606ea003d84ed800f606ee003d8003800f60942003d8085800f601fa003d8405800f606e2003d8168800f60b4a003d81ec800f60f56003d8103800f603d2003d84d9800f6110a003d82e8800f606c2003d81b2800f606d2003d81ea800f60aea003d8551800f602d2003d8021800f60a8a003d8109800f60b0e003d821b800f603da003d81bc800f615fe003d8344800f601d6003d834f800f607fa003d80ff800f60cf608c48014c29e4005303750014c276c005303770014c001c005304a10014c042c005301070014c03f40053007f0014c005c0053067d0014c202c005305a50014c0f6400530a5f0014c20cc005307ab0014c0dcc005303710014c081c005301f90014c05d4005301490014c28cc005300210014c00fc005300410014c1ea400530029001ec0f54007b0545001ec0de4007b0ad9001ec1d84007b09ad001ec0dbc007b077b001ec14ec007b0843001ec1d1c007b023f001ec023404810029852f800a60082002980ac800a6007a002981b2800a606c2002981ae800a6002e002980a4800a60dca0029853c800a60f52002980f0800a6007e002980148019e0042006785198019e02ea006781ba8019e13b6006781bb8019e000e006782508019e010e006780428019e01060067803e8019e06e2006781688019e07b2006783d58019e06e600678033801ce06ae0073841f801ce10fa007381ad801ce138e00738029801ce06be007381be801ce06c6007381c3801ce07020073826c801ce07d600738035801ce059604928033c005c00cf0a5f0033c052400cf00410033c1b9400cf0a790033c1ea400cf003f0033c00a400cf00210033c28cc00cf03750033c276c00cf03770033c001c00cf04a10033c021c00cf00850033c01f400cf01db0033c0dc400cf02d10033c169400cf03d90033c073c00cf081b0033c0ac400cf00670039c0de400e700730047c0d8c011f035f0047c0d6c011f050d0047c144c011f08b70047c20ec011f050f0047c238c0a290073853c801ce0b4a00738033801ce06f20073800b801ce03b6007380e7801ce10360073852f801ce029200738020801ce0dca007380ac801ce007e00738014801ce0042007380ba801ce06ea007384ed801ce06ee00738003801ce09420073803f801ce0cfa007381ec801ce06e6007381b8801ce06ce007381c0801ce075e0073841d801ce0d42007382ac801ce03ae007383f3801ce136200738389801ce0b0e007381bd801ce038209028033c00fc00cf00170033c076c00cf0a790033c073c00cf081b0033c0ac400cf0a5f0033c052400cf00410033c1b9400cf03730033c0c8400cf01590033c1ea400cf00290033c008400cf0a330033c05d400cf03750033c276c00cf03770033c001c00cf04a10033c042c00cf01070033c021c00cf007d0033c01fc00cf080b0033c20cc00cf08210033c0dc400cf02d10033c0f6400cf07e90033c1eac00cf07610033c28c400cf004b0033c0d8c00cf01910033c0d7c00cf035b0033c143400cf05130033c22dc00cf00510033c152400cf050f0033c140c00cf092f03504014600d60051842780146038e076a8025c1eac009703770025c0dd4009703710025c0d9c009703870025c0e04009706a10025c00ec009700790025c13cc009707b90025c1ab400970a3702a240106007e004180148010614be0041853c80106002e00418010801061466004180a48010602ea004181ba8010613b6004181bb80106000e00418250801060216004180838010601fa0041803f801060cfa00418405801060b4a004181ec801061066004183d58010606e6004181b880106040e004180208012e07aa004b82a28012e06f2004b856c8012e0ec2004b84d68012e06de004b83bd8012e0a76004b84218012e0e8e004b811e8012e018602408020c00fc008300290020c297c00830a790020c005c008300210020c28cc008301490020c05d4008303750020c276c008303770020c001c008304a10020c021c008300830020c0dc4008302d10020c1694008303d90020c20cc008303690020c0d94008303610020c0d74008300410025c0d5c0097057f0025c2a7c0097038b0025c0d6c0097038f0025c055c009706f30025c007c0097035f0025c071c009703630025c0df40097074b0025c24ac009703670025c0e1c009707410025c0344009704d90025c0de40097005b02a84010606d2004181b28010606c2004181ae80106007e004180148010614be0041853c80106002e00418010801061466004180ba8010606ea004184ed8010606ee00418003801060942004180438010600fe004180ed8010607b2004184198010606e2004180e7801061036004180348010600a2004180ab8010600ce004180208012e06c6004b81af8012e11fa004b82868012e15b2004a8020c0da4008303650020c0d840083035d0020c297c008309db0020c29e4008303710020c0dd4008303770020c0f64008300070020c12840083007f0020c021c008300170020c28cc008300210020c00a40083003f0020c076c008301cf0020c206c008300690020c0144008301570020c019c0083004101c34019e13b60067852f8019e14f2006781b88019e06ea006781bb8019e07b2006780038019e09420067803f8019e010e0067800b8019e1466006780108019e00520067801f8019e03b6006780e78019e1036006780348019e1016006781688019e0b4a006781bc8019e1076006780338241200d303670034c143c00d303630034c0d7c00d3050d0034c160400d304d90034c078c00d3057d0034c01d400d305850034c1a840a29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9db001fc0ddc007f0007001fc1284007f07e9001fc005c007f080b001fc20cc007f0821001fc1744007f03b3001fc0f64007f0207001fc19b4007f0357001fc0d6c007f035f001fc0d8c007f0367001fc2294007f003d001fc0214007f007f001fc183c007f04db001fc04cc007f0155001fc0224007f0083001fc1694007f003f002bc015c00cf05cb0033c197c00cf03830033c1b3400cf03c10033c012400cf04cf0033c071c00cf029f0033c108400cf098f0033c049c0e1d005781d78015e00520057853c8015e06ea005784ed8015e06ee005780038015e0942005780858015e020e0057807e8015e0b4a0057852f8015e1066005783d58015e06e2005781c48015e0a660057843c8015e06da005784128015e06de005784f28015e0e8e005781028015e09e60057834f8015e03fe05e08021c29e4008703750021c276c008703770021c001c008704a10021c020c008700fd0021c297c008708330021c005c008708210021c19b40087038b0021c0dc40087003d0021c1c0c008703730021c17040087080b0021c0d64008705d10021c0d5c0087035b0021c0d7c008703630021c0d9c008700290021c0214008707ab0021c1ecc008700190021c015c008707830021c03140d6d00418099801060cfa004181bb8010606e6004181b8801060bd60041837c801060cb60041836c8010602ba0404801fc29e4007f0375001fc276c007f0377001fc001c007f04a1001fc020c007f00fd001fc0dc4007f) (ReplayFast.packedGroup 0 0x1fc297c007f0171001fc29e4007f0371001fc0b44007f07ab001fc0dd4007f))))
def a17 : List (Nat × Nat) := [(20,0x384122041), (30,0x488104062018), (31,0x174819a0af04881e409e04101680a4048018), (32,0x7101a00b0057828013e091), (33,0x5fa05602a0122079026810405a018), (37,0x3581a1c38817e0be04701c20d0067033014009f04001e40ac05401f008003a019), (40,0xc685d008c03a01700b705802b813809801c00dc04e020), (52,0x35704b82380f106702ec15c0a804880f8076037018008003a019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x207002dc0f6400b70371002dc0b4400b70029002dc0d6400b7080b002dc174400b7003f002dc006400b700fd002dc169400b70213002dc209400b70889002dc11dc00b70a2901b64015e06e6005781b88015e131e005783868015e00de0057834f8015e03fe04228027c021c009f03750027c18b4009f00530027c041c009f00890027c01fc009f07e90027c0dc4009f05690027c21dc009f08b50027c0a8c009f00710027c1634009f098f0027c03bc009f08250027c0db4009f0a090027c181c009f05f30027c25440a99004384ed8010e039e0043853c8010e14be004381038010e07b2004381b88010e05a2004384198010e002e004384108010e000e004381ba8010e06ee004382508010e00520043801e8010e06d2004381b28010e06c2004381ae8010e06b2004384058010e0ba2004383368010e001a004380f08010e107e004381ab8010e10c6004381c78010e007e0043800c8010e00a6004381ad8010e06be004381b18010e06ce0043807e8010e0b4a004383d58010e06e6004380ef8010e057a004380368010e009a004385368010e0cbe0043845a8010e06fa004381c18010e0bae004383668010e0166004384558010e115a0043810d8010e104a0a8c800cc0dd400330053000cc19b400330357000cc0d6c0033035f000cc0d8c00330367000cc0ebc003303cd000cc03340033008b000cc022400330087000cc01fc003307e9000cc1eac00330371000cc1514003308bb000cc0e24003308b5000cc1a240033004d000cc0f0c003302a3000cc01c40033058d000cc03bc003300eb000cc19ac0033003b000cc02f4003306a7000cc0d3400330a0f000cc0064008702e90021c1d74008705310021c11b4008700e90021c02cc0909003f853c800fe06ea003f81b4800fe06ca003f81b0800fe14be003f8419800fe002e003f8410800fe0cda003f81ab800fe001a003f8431800fe071e003f81ae800fe03c2003f841f800fe00a6003f8405800fe06b2003f82e8800fe007a003f81ad800fe06be003f8014800fe13b6003f81bb800fe000e003f8250800fe01fa003f8045800fe010e003f8042800fe06e2003f8168800fe07b2003f83d5800fe06e6003f8533800fe09b2003f832f800fe03be003f8036800fe009a003f8027800fe0706003f8536800fe116a003f81be800fe0bae003f8366800fe0166003f8263800fe0ede003f8157800fe05b6003f8455800fe0bce003f8166800fe14ae003f81da80d32001b0a790006c005c001b080b0006c297c001b08330006c2084001b03690006c0d94001b03610006c0d74001b03590006c1744001b003d0006c19b4001b03570006c0d6c001b035f0006c0d8c001b03670006c00a4001b03750006c276c001b03770006c001c001b04a10006c041c001b00cd0006c0224001b00830006c01fc001b03710006c0b44001b05a50006c0f64001b038b0006c00fc001b03790006c08cc001b05450006c22ec001b07690006c015c001b057f0006c010c001b01570006c0484001b03810006c0314001b094b0006c21ec001b01cb0006c0054001b000d002dc0f0400b701c5002dc1b4c00b70203002dc069400b7094d011a4015e06ca005781b08015e06ba005781c58015e06ae005781ad8015e06be005781b18015e06ce005781d78015e010a005780418015e00fe005783d58015e06ea005781b88015e03ce0057840f8015e02aa005780998015e0f6a0057835f8015e09b6005783078015e0782005780248015e1186005782668015e08d2005780e38015e053e005781be8015e114e005780b98015e0842005780e58015e08be005782328015e05f20057817880f5a007f0369001fc0d94007f0361001fc0d74007f0a79001fc297c007f0833001fc005c007f0821001fc19b4007f038b001fc202c007f0359001fc1744007f003d001fc0d5c007f035b001fc0d7c007f0363001fc0d9c007f0029001fc0dd4007f09db001fc0ddc007f0007001fc1284007f010b001fc041c007f00fd001fc0224007f0087001fc020c007f007f001fc0dc4007f02d1001fc1694007f03d9001fc0dcc007f003f002bc0e3c00af057f002bc010c00af0157002bc048400af0381002bc015c00b70387002dc05b400b7005b0033c2a5400cf09550033c0db400cf08250033c265c00cf098f0033c081400cf006f0033c1a7c00cf01ff030b4016e14f2005b81ba8016e13b6005b81bb8016e000e005b82508016e0106005b807e8016e06e2005b801e8016e0e06005b81b98016e0b82005b852f8016e1066005b800b8016e1042005b83368016e06ae005b81ad8016e06be005b81b18016e06ce005b81d78016e0052005b80668016e0116005b80448016e010e005b81688016e07b2005b83d58016e0a8a005b82a88016e0712005b802d8019e0d12006780628019e07a6006784a58019e05f6006782798019e0076034c802bc0dcc00af0371002bc170400af07ab002bc0ddc00af0375002bc136400af0075002bc01dc00af005b002bc134400af07b9002bc1ab400af0887002bc0b2c00af082503e94010e14f20043852f8010e10660043800b8010e1042004383368010e06e2004382bf8010e06ae004381c78010e06ba004381c58010e1016004381ac8010e0ba20043801e8010e06ea004384ed8010e06ee004380038010e0942004380438010e010a004380418010e00fe004380ed8010e05a2004381ec8010e039e004381c68010e133e004385408010e09b6004383078010e0ebe004383168010e053a004382438010e004a03aa801fc0da4007f0365001fc0d84007f035d001fc29e4007f0a5f001fc20cc007f0017001fc2084007f066d001fc0e2c007f0359001fc00f4007f0357001fc0d6c007f035f001fc0d8c007f0375001fc276c007f0377001fc001c007f04a1001fc020c007f0371001fc0b44007f01e7001fc207c007f0155001fc1ed4007f06bf001fc010c007f0381001fc05c4007f003f002bc0e1c00af01af002bc1f8c00af05ed002bc2bbc00af01df002bc133406f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa79000cc297c00330833000cc005c00330821000cc19b400330357000cc003400330863000cc0e3c0033035d000cc07840033083f000cc202c00330359000cc17440033003d000cc0d6c0033035f000cc0d8c00330367000cc00a400330375000cc276c00330377000cc001c003304a1000cc0dc4003302d1000cc1694003303d9000cc081c003301cf000cc00fc00330019001ac010c006b004f001ac00d400b7028f002dc0a4400b706cd002dc197c070500358014800d614f20035852f800d610660035800b800d61042003584ed800d607b2003582d2800d606e200358168800d6000e003581ba800d606ee00358250800d60cda003581ab800d606b6003581af800d606c6003581b3800d6007a00358405800d606d2003581b2800d606c2003581ae800d606b2003582e8800d6001a003580f0800d6107e00358431800d6071e003580e7800d6040e0035801f800d6003200358021800d6009e003582eb800d6010e003583ce800d6040a00358316800d6070e003580b6800d609b6003580ac800d601fa00358044800d603b600358243800d6006a005b80738016e00b6006784c78019e00ae006780548111200b70369002dc0d9400b70361002dc29e400b70a5f002dc20cc00b70017002dc208400b7066d002dc0d5c00b7000d002dc218c00b7038f002dc00f400b70375002dc276c00b70377002dc001c00b704a1002dc021c00b7035d002dc078400b7083f002dc010c00b7079d002dc073c00b7) (ReplayFast.packedGroup 0 0xcc0da400330365000cc0d840033))))
def a18 : List (Nat × Nat) := [(6,0x6b00540244082018), (12,0x6b004881e4082018), (39,0xed66af2aa07102820f8078838010007901f00e006002f016809804001d), (43,0x3b587102f013607f03e01e20ee06802c010007902c00f804c020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b0026c1704009b07030026c164c009b02c10026c205c009b06cd0026c0abc14ad003f801d800fe0086003f84ed800fe14f2003f83f4800fe06e6003f83d5800fe06e2003f8168800fe06ea003f81bb800fe000e003f8250800fe0032003f8006800fe1462003f8158800fe006a003f852f800fe1066003f81ec800fe0ec2003f81b4800fe06ca003f81b0800fe0052003f807e800fe010a003f803e800fe00fe003f801f801360b96004d82a6801360e42004d837d8013612a6004d82b0801361126004d831e801360b52004d81b680136104a004d81b78013600ae004d80268016e0f6a005b826d8016e0c1e039e8026c00d4009b003f0026c29e4009b03710026c0b44009b03750026c276c009b03770026c001c009b04a10026c03f4009b00190026c0034009b00290026c00ec009b07210026c224c009b07ab0026c1fa4009b02b10026c01f4009b0a5f0026c20cc009b03d90026c1d84009b03730026c28c4009b054d0026c1bec009b05a90026c010c009b09530026c0db4009b08250026c0dbc009b00570026c1e5c009b08310026c1694009b03f90026c00f4009b05cb0026c0224009b00830026c01fc009b06610026c0d54009b0a690026c290c009b004d002dc1ea400b70863051f4015e14f2005781ba8015e13b6005781bb8015e000e005782508015e0216005780438015e06e6005781b88015e0c320057839e81a5a009b03690026c0dd4009b09590026c0d7c009b03630026c0e1c009b004d002bc28fc00af0a41002bc048400af0593002bc17dc0701004d80b6801360b4a004d80aa80136035e0056801dc010c00770035001dc00640077000d001dc29e400770375001dc276c00770377001dc001c007704a1001dc042c0077007f001dc0f64007707ab001dc297c0077055b001dc00ec009b036d0026c1d54009b08250026c20f406dd004384ed8010e14f2004383f48010e06e6004383d58010e06e2004381688010e06ea004381bb8010e000e004382508010e0032004380068010e1462004381588010e006a0043852f8010e1066004381ec8010e0ec2004380148010e00fa0043800b8010e1016004382a28010e007e004381b38010e06c6004381af8010e06b6004381ab8010e148e004383358010e0a4a004381aa8010e07120043805b8010e0ac20043831e8010e0d9a004384458010e116a004382898010e11aa004383d4828ea007f0019001fc0034007f0029001fc29e4007f0375001fc276c007f0377001fc001c007f04a1001fc01fc007f03af001fc287c007f071501c4400d6003200358006800d6000e0035852f800d614f200358419800d613b6003581ec800d60f56003581b8800d60ec2003581b4800d606ca003581b0800d60052003581ba800d606ee00358250800d602160035807e800d600fa0035803f800d6002e003580ed800d605a2003582d2800d60fd2003581b9800d6039e003580f4800d611c200358442800d606c60035840d800d606ce00358158800d614620035801a800fe07f2003f82a2800fe007a003f81c3800fe02da003f809a800fe007e004382a68010e0e420043837d8010e0c36004384a98010e0bc6004380ff8010e038e004381b68010e00de0043834f8010e0842004384128010e040a004380e58010e06de0043823e8010e00f204e8801fc00d4007f0545001fc005c007f01db001fc29e4007f01cf001fc0064007f0369001fc0d94007f0361001fc2214007f081b001fc0034007f0375001fc276c007f0377001fc001c007f04a1001fc042c007f007f001fc297c007f055b001fc00ec007f036d001fc177c007f0825001fc20f406dd003d83f4800f606e6003d83d5800f606e2003d8518800f60562003d8085800f601fa003d8066800f600fa003d803f800f606ee003d801e800fe10ea003f805b800fe12a6003f81c9800fe0c9a003f81b6800fe0412003f80fa800fe104a003f8194800fe09d6003f81b7800fe041e06ac801ec0dd4007b0371001ec1534007b055b001ec1d1c007b036d001ec209410cd0035853c800d614be00358470800d606c6003581b3800d6075e0035800b800d603b6003580e7800d60032003581b4800d606ca003581b0800d6110a0035840d800d6001a00358014800d606ea003584ed800d606ee00358003800d609420035803f800d6143e0035838a80e2200330029000cc29e400330375000cc276c00330377000cc001c003304a1000cc042c00330107000cc03f40033008b000cc0dc4003302d1000cc1694003303d9000cc297c00330207000cc0f5400330591000cc15d400330aa3000cc151400330379000cc03ac0033072d000cc0ff400330539000cc19ec003308c5000cc1ef4003302f304c440036007a000d853c8003614be000d841980036002e000d8410800360cda000d81ab8003606b6000d81af8003606c6000d81b380036075e000d82ac8003606ea000d84ed8003606ee000d8003800360942000d8083800360112000d804380036010a000d84058003606e2000d8168800360b4a000d81ec8003606d2000d81b28003606c2000d81ae8003606b2000d82e880036001a001980f08006610c60019841f80066071e00198029800660032003581bc800d611760035845a800d6078600358151800d60b1a0035801a800fe0e26003f8412800fe046a003f82f9800fe0c1a0550801ac29e4006b0375001ac276c006b0377001ac001c006b04a1001ac0224006b03d9001ac1fa4006b0369001ac0d94006b0361001ac297c006b0833001ac005c006b0821001ac19b4006b0357001ac0034006b0863001ac0e3c006b0371001ac202c006b035d001ac0d64006b05d1001ac0784006b083f001ac014c006b003d001ac0d6c006b035f001ac0d8c006b0367001ac1694006b0019001ac0de4006b08bb001ac22d4006b004d001ac0b44006b0087001ac0f0c006b02a3001ac01c4006b079d001ac1514006b0029001ac08cc006b008b001ac1eac006b0a23001ac03c4006b07cf001ac0424006b02c9001ac14fc09e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa790012c1fa4004b03730012c1eac004b03710012c0b44004b03750012c0ddc004b00070012c1284004b00190012c0034004b0a310012c297c004b08330012c0f64004b07610012c00ec004b05250012c0ac4004b00350012c00a4004b00870012c0214004b007d0012c01fc004b00170012c202c004b08210012c076c004b01cf0012c0e24004b05cb0012c0134004b01e70012c016c004b01e10012c1ea4004b01590012c0c84004b01910012c2204004b05130012c0144004b03e10012c22e4004b04d90012c136c004b060f0012c121c004b06ef0012c00940b8d005b84ed8016e14be005b853c8016e07b2005b81b88016e05a2005b84198016e002e005b84108016e1016005b80038016e06ea005b81bb8016e0942005b800c8016e001a005b801a8016e007e005b81b38016e06c6005b81af8016e0fd2005b81b98016e0f56005b85188016e0ec2005b801d8016e0a4a005b80148016e0712005b80268016e03ce005b81ad8016e06ae005b82e58016e0cc2005b81aa8016e020e005b807e8016e0116005b80418016e0b02005b851d8016e0a22005b82f28016e14b2005b83668016e0e06005b802b8016e0d2e005b81578016e0442005b83f78016e104a09928026c0d6c009b03570026c172c009b06610026c0d54009b00fd0026c022c009b00850026c020c009b007d0026c01fc009b03750026c0dcc009b03710026c2564009b050d0026c136c009b060f0026c1eb4009b06ef0026c1444009b) (ReplayFast.packedGroup 0 0x12c00fc004b03670012c0d8c004b035f0012c0d6c004b03570012c276c004b))))
def a19 : List (Nat × Nat) := [(6,0x3580244082018), (12,0x1ac4122041), (18,0x9103c818008201d), (26,0x4881e4082031), (29,0x9103c816c08201d), (30,0xed674135787102820f8078838018008003c815809e03e01c008003a019), (31,0x6af04881e408201d), (33,0x76a04881e408201d), (43,0x38182440fe072032010406002f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35838a800d6004a003582d2800d6000a003581bc800d6005200358042800d601060035800b800d610160035852f800d6106600358410800d605a2003581ec800d60f5600358524800d60f5a003580aa800d6026600358525800d609b600358307800d60e5e00358526800d60a2a003581b3800d602e2003581b1800d606be003581ad800d60a2200358160800d611ea003582ff800d614b20035801a801360b4e004d806080136038e004d84298013603960420801ac1fec006b055d001ac0f14006b055f001ac1dac006b0855001ac071c006b01cb02104009e0032002780068009e0562002780128009e14f2002782d28009e000a002781bc8009e0a8a002780148009e06ea002784ed8009e06ee002780038009e09420027800b8009e1016002781b88009e05a2002781ec8009e14be002781c48009e075e002781b38009e06c6002781af8009e06b6002781ab8009e11b6002784458009e004e0035845b800d61476003583d4809d2004f05a50013c0de4004f05450013c0e24004f03af0013c0d9c004f03630013c0d7c004f035b0013c0d5c004f08db0013c21fc004f08f104ac4009614f2002582d280096000a002581bc800960a8a0025800c8009606d2002581b28009606c200258006800960052002581ba8009613b6002581bb80096000e002582508009600fa0025803f80096002e002580ed8009614be00258419800960f56002581b880096039e0025847080096110a002581b1800961036002581b3800960562002581d78009607120025838a80096091e002582808009609e6002583988009601820025801c8009610f60025814b82932000b00190002c0034000b03690002c29e4000b03750002c276c000b03770002c001c000b04a10002c03f4000b00870002c0214000b00830002c01f4000b00170002c202c000b01db0002c0dc4000b02d10002c0f64000b0a5f0002c20cc000b07ab0002c073c000b00350002c0094000b06630002c0134000b08750002c186c000b00b70002c224c000b07970002c0014004f00510013c014c004f06110013c1524004f062d0013c0fac004f059b0013c0a74004f02a70013c121c004f002702384014613b60051852f8014614f20051800b80146000e005181ba8014606ee00518250801460106005180428014601fa0051800c8014606d20051800680146006a0051840580146004a005183318014600fa005180268014610ea0051830d8014606e20051816880146016e0051844980146000a00518419801460f2e005183d5801460fd2005182fa8014606ae005181ad8014606be005181b18014606ce005181e78014607b2005183b08014606ca005181b08014606ba0051808380146019a005180458014606e6005181c680146107e00518090801460b8200518381801460702005180288015e00ae005b850f8016e10f2005b805d8016e06da005b82368016e104a005b82b880dba00af09db002bc29e400af0375002bc1eac00af03d9002bc001c00af0377002bc128400af008b002bc033400af0019002bc003400af0a5f002bc20cc00af0371002bc1d8400af0017002bc202c00af0025002bc0f3c00af0663002bc0d5c00af035b002bc0d7c00af0363002bc0d9c00af004d002bc02dc00af07e9002bc01f400af00fd002bc21d400af05f5002bc020c00af0085002bc0da400af0035002bc186c00af02d1002bc224c00af0005002bc0dcc00af0365002bc0d8400af035d002bc20fc00af05c1002bc1c0c00af0797002bc0e3400af0121002bc0e0400af0051002bc1a5c00af0057002dc28a400b7036f002dc209406d900518335801460aa20051805d80146141e00518175811b2000b01c70002c0d5c000b035b0002c0d7c000b03630002c0d9c000b03650002c0d84000b035d0002c1eac000b03750002c0dcc000b03710002c1ed4000b038f0002c1eb4000b01550002c04cc000b038b0002c1704000b07030002c25fc000b05ff0002c001400a3037d0028c05cc00a304210028c072c00a3045f0028c119400a302f90028c0afc00a3005504044013614f2004d800b801361016004d8012801360cc6004d81ab8013606b6004d81af8013606c6004d81b380136075e004d801a801360032004d800680136000e004d852f801361066004d84ed8013607b2004d83d58013606e2004d83b08013606d2004d81b28013606c2004d81ae801360052004d81ba8013606ee004d8250801360216004d80838013601fa004d804580136010e004d80418013600fa004d8168801360b4a004d83f48013606e6004d81c48013607f2004d82a2801360076004d84e780136071e004d80f080136107e004d8029801360086004d82a6801360e42004d83ac817d2008707ab0021c0dd4008703710021c1f240087003f0021c219c008708250021c0db4008701010543400fe020a003f83a4800fe05d6034c801dc0d6400770239001dc197c007705e9001dc198c00770357001dc0d6c0077035f001dc0d8c00770367001dc03f40077008b001dc020c0077007d001dc1fa4007707ab001dc0dd400770373001dc0dc40077081f001dc1eb4007706bf001dc0e2c007705f5001dc170400770703001dc23d40077054d001dc13f40db90025801a8009600320025800680096000e0025852f8009614f2002584198009613b6002581ec800960f56002581b8800960ec2002581ba8009606ee002582508009601fa0025803e8009605a2002583f48009606e600258103800960562002585188009600860025801d80096007e002581b38009606c6002581af8009606b6002580128013610ea004d837d80136016e004d84a9801360c2a004d80ff801360b52004d82b0801361126004d82f1801360c7a004d81b68013601ea004d84128013606de004d80268014611aa00518289801460a4e005183b78014602ae005180d280146040a005182878014602da041e8026c0e74009b00850026c01fc009b07ab0026c0dd4009b04db0026c183c009b072f0026c0e7c009b02ef0026c11d40951) (ReplayFast.packedGroup 3 0x1582fb800560aa60015800a80146055e0051803a801460396005181e98014607be0051809f8014605ea005184928121a009b09db0026c29e4009b03710026c0dd4009b03770026c001c009b04a10026c01f4009b00190026c0034009b02b10026c009c009b048f0026c01fc009b07150026c0094009b05a50026c0014009b03790026c1514009b00170026c202c009b0a5f0026c20cc009b08210026c0f64009b07ab0026c152c009b05010026c1874009b04f30026c1984009b07310026c0304009b03550026c00e4009b08530026c0a5c0dd1003584ed800d614f2003581b8800d606ea003581bb800d6000e00358250800d600fa0035800c800d6001a00358158800d6004e00358247800d600fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15853c8005606ea001584ed8005606ee00158003800560942001580438005601060015803e8005600fe0015800b800561016001580ed8005607b2001583d58005606e20015852f80056040e001580e7800560f52001580ab800561476001582888005600d200158446800560b320015824e8005602da001582858005615820015828a800560d42) (ReplayFast.packedGroup 1 0x56009a001581b38005606c6001581af8005606b60015801a8005603ce00158013800560032001580068005605620015801280056000a))))
def a20 : List (Nat × Nat) := [(2,0x2440f2041), (10,0x5d0056824408201d), (18,0x244082031), (19,0x48818008201d), (26,0x5d0048810405c01d), (29,0x5fa0e205041e20e00578270100079030015807c0380180080038019), (31,0x5f827408003f81e40b603e01e00ec06e02a), (33,0x1dace821c40bf05f02740f80788380100079030016c07c02a), (38,0x6af2e8024408201d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fb000ac24c4002b00ef000ac0dbc002b08250546400360526000d814a800360d9a000d833080d52000f00850003c020c000f007f0003c0dc4000f035b0003c2564000f050d0003c136c000f060f0003c22bc000f07cb0003c1eb4000f06610003c1444000f03550003c0b04000f06cd04a44001613b60005852f8001614f2000581b88001606e6000581ba8001606ee000583d5800160fd2000584198001607b2000582d28001605a20005800b80016104200058405800160cfa000580038001609420005803e8001601060005804280016010e000580458001600520005800c8001606d2000580068001606ca000581b08001606ba000581ac80016000a001581bc800560a8a0015801280056002a002783318009e079e002781238009e11d20027811d8009e06ae0027832f8009e06b6002781c28009e06be002781b18009e06ce00278013800ae006a002b8029800ae008e002b80f0800ae02b2002b8190800ae009a002b83eb800ae0a02002b8016800ae0cfe002b80e3800ae0b36002b80f7800ae056a002b80158014600d60051834c801460dd20051846f801460c5a005183ce80146048a005180e680146054e005181028014602da005183fa801460e86005185358014610d2005183158014614e20051851180942009b0a790026c0dcc009b00470026c0c84009b0a5f0026c0564009b03750026c276c009b03710026c0b44009b00170026c0ddc009b00070026c1284009b007d0026c020c009b00850026c0064009b03690026c0034009b00250026c202c009b00150026c198c009b00290026c0014009b05a50026c091c009b03650026c0d84009b035d0026c0d64009b08e90026c009c009b03d90026c021c009b008b0026c00d4009b00530026c0794009b01e70026c0d5c009b035b0026c0d7c009b00cd0026c1eac009b07c90026c013400a3034d0028c1fb400a302eb0028c07b400a3046d0028c02d400a3037d0028c046400a309c70028c247400a301390028c077400a304210028c072c0c21004d83318013606ae004d81ad8013606be004d81b18013606ce004d81d7801360ab2004d81ba80136020a004d8080801360e26004d84128093a008f0a790023c0dd4008f09db0023c297c008f03710023c0b44008f00170023c0ddc008f00070023c1284008f007d0023c020c008f00850023c0064008f03690023c0034008f00250023c202c008f00150023c198c008f00290023c0014008f05a50023c091c008f03650023c0d84008f035d0023c0d64008f08e90023c009c008f03d90023c021c008f008b0023c00d4008f00530023c0794008f01e70023c0d5c008f035b0023c0d7c008f03630023c0d9c008f03af0023c0de4008f024b0023c1fec008f08330023c1eac008f038b0023c1afc008f07b30023c2af4008f06930023c0f4c008f062702b6400b614f2002d81ba800b613b6002d852f800b606e2002d8168800b6002e002d81bb800b6000e002d8250800b600fa002d8041800b6010a002d800c800b606d2002d8006800b6004a002d8405800b6002a002d8331800b60052002d8002800b60b4a002d8123800b606ca002d81b0800b606ba002d81ac800b611d2002d8013800b607b2002d8043800b60116002d801a800b600a6002d80f2800b603ce002d81ab800b606b6002d81af800b606c6002d81b3800b6075e002d81bc800b60496002d83fd800b6079e002d82a2800b60112002d8419800b60f56002d8335800b60a02002d8247800b6005a004782c58011e038e004781658011e092e004783088011e07d6004782b68011e0396004781218011e157a004780b88011e02b2004783728011e02720420801ac202c006b0663001ac0d5c006b035b001ac0d7c006b0365001ac0d84006b035d001ac0d64006b05a5001ac23a4006b067d001ac1eac006b03e5001ac0ddc006b0375001ac0dc4006b038d001ac20fc006b07a9001ac055c006b0325001ac1664006b0047001ac23d4006b0a39001ac0df4006b01c9001ac0164006b048d001ac0914006b0173001ac1bb4006b03df001ac0814006b0135001ac258c006b0421001ac0aac006b06d7001ac0d34006b0167001ac083c006b0869001ac05ac006b018b001ac051c006b03d1001ac0cec02c5002781ab8009e06b6002781af8009e06ca002781b08009e06ba002783d58009e06ea002783da8009e071e002780f28009e0f5a002780aa8009e02660027835f8009e0716002782cc8009e11ea002781be8009e03920027802a8009e02e6002783768009e08ca002780e581082002b0a79000ac1694002b0005000ac0de4002b0545000ac0064002b000d000ac0dd4002b09db000ac0ddc002b0007000ac1284002b007d000ac01fc002b0371000ac0ac4002b0027000ac1c54002b048f000ac00d4002b04f3000ac0054009b03670026c0d5c009b03630026c0d7c06b500358013800d6003200358006800d600520035853c800d606ea003584ed800d606ee00358003800d6094200358066800d600fa0035803f800d6002e0035833e800d610160035852f800d6106600358410800d60f5600358398800d6018200358057800d603ae003582f1800d608da003580e9800d603ee03c6800ac29e4002b05a5000ac0014002b0379000ac0dd4002b09db000ac0dc4002b02d1000ac0f64002b0019000ac0034002b0035000ac0094002b02b1000ac0ddc002b0007000ac1284002b004d000ac0d9c002b0363000ac0d7c002b035b000ac005400a305130028c22dc00a30a590028c1fec00a3007d0028c021c00a301e70028c15f400a308b90028c021400a3007f0028c183c00a304db0028c009c00a3048f0028c1c5400a300290028c022c00a300890028c297c00a308330028c1fa400a307ab0028c0dcc00a305250028c157400a303c50028c157c00a305590028c163400a302af0028c22cc00a307e70028c1ccc00a3034d0028c07d400a3037b0028c083c00a308250028c0ca400a304eb0028c088c00a302090028c186400a306150028c20a407ad) (ReplayFast.packedGroup 3 0x5f9000bc0b3c002f01d1000bc11fc002f04c7000bc07c4002f037d000bc159c002f086f01a940056000a001583398005606ce0015849f8005613b60015816980056127a001583598005601020015803f8005606e2001581688005607b20015826f8005603b20015840e80056128e00158496800560cca0015842080056111a0015852c8005615b20015801b800560ef20015800680056002a001782798005e0b960017824a8005e073e0017842e8005e08920017833b8005e0ca2001782bb8005e03ea001781c38005e03ee0017821c8005e0702001780a1826da002b020d000ac276c002b02d3000ac0014002b0673000ac24f4002b06b3000ac042c002b0081000ac260c002b03d9000ac0dc4002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef0008c276c002302d30008c24f4002306b30008c02240023007b0008c01fc002302d10008c0f64002304df0008c1fa4002305730008c1a94002300190008c0f04002300110012c0adc004b02c30012c12cc004b06870012c126c004b03bf0012c113c004b009d0012c120c004b00a7024440066009200198019801c2002f028d000bc0a2c002f) (ReplayFast.packedGroup 0 0x8c0dc40023))))
def a21 : List (Nat × Nat) := [(2,0x122041), (3,0x6342e807102820f101e00ec070030017008003a011), (6,0x1740aaa00b), (8,0xaa81c404001e40e006002b810405c02900f007402200a), (10,0x34397403880f107082640f205a02a010407601d), (11,0x68832e95502f011c05c026412c08003c81d8076038010007402200b), (12,0x13603b015c07c03801b80c8052007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x59000dc00e40037001b0013c1d14004f06410013c0d34004f05bb0013c12d4004f04c50013c1134004f044f0013c0bec004f009f0013c026c004f03ad0013c026408dd001580f38005613b60015816980056000a0015833980056127a0015835980056010e001581ec8005606e2001584d480056127e001584a18005611b6001581b38005606c6001581af8005606b6001582be800560a26001581fb822d20027020d0009c276c002702d30009c0014002706730009c24f4002706b30009c0224002700850009c02040027007b0009c01fc002703710009c0b44002703d90009c1fa4002701d90009c001c0027035f0009c0d8c002703670009c0ebc0027093f0009c0054002704db0009c183c002700130013c22bc004f07cb0013c1984004f03550013c1b34004f09210013c0f04004f03890013c1c44004f07b10013c1514004f07fd0013c0094004f098f0013c01c4004f08250013c03b4004f061f01b6400960542002581528113a002b0005000ac19cc002b09db000ac0b4c002b0371000ac0b44002b093d000ac1acc002b0007000ac0d7c002b0363000ac0d9c002b093f000ac0ebc002b020d000ac042c002b0083000ac0204002b007b000ac01fc002b0373000ac0c8c002b0983000ac0f64002b07e9000ac0ddc002b01d9000ac009c002b00150012c0b54004b02d70012c2824004b02b90012c0ecc004b03030012c17e4004b02bb0012c1984004b03550012c1b34004b09210012c24dc004b05750012c0e24004b00250014c1994005303690014c1514005305c10014c1c0c005306810014c15cc0053013d0014c253c005306970014c0f04005306a50014c2094005308370014c0df40053036f0014c244c005300f70014c040c005306ad0014c0d0c005301f10014c234c005303870014c07dc005305670014c075c005306d102b24009e000a002783398009e13b6002781698009e06e2002781688009e127a002783598009e000e002781af8009e06c6002781b38009e127e002781d78009e041a002780858009e020e002780458009e0106002780408009e00fe002784c18009e07b2002781bb8009e06e60027816c8009e0c0e00278013800a6071200298012800a607f2002982a2800a60b8200298381800a60086002981b6800a60d2e0029803b800a6104a0029817e800a606de0029807581aa2004f00050013c19cc004f093f0013c24f4004f04df0013c276c004f081d0013c24b4004f06650013c0db4004f073f0013c209406dd00158002800560ce6001584ed8005605a6001581b88005605a20015849e800560d66001580038005606be001581b18005606ce0015849f80056040e001580408005600fe001581b9800560646001584c180056002a002782ba8009e0e22002784728009e0a9a002781b48009e126e002780778009e0cca0027809e8009e002e0027800880096004a0027837f8009e0f5a026e8012c15d4004b03690012c0d94004b03610012c0d74004b02670012c207c0a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298106800a613b600298169800a6127a00298359800a6021600298083800a6011200298043800a600fe002984c1800a605a2002981ec800a60fd2002981bb800a60782002981de800a609960029815b800a600f200298013800a606de00298412800a606da00298546800a60c160029817f800a607da002981f1800a608f600298171800a60156002981c0800a60d7a002982bd800a605ee002981be800a602de002984a0800a6131603868013c0dcc004f03710013c276c004f06190013c1cf4004f0729035b4006e0fd2001b81b88006e003207448005c276c001702d30005c24f4001706b30005c022c001700870005c020c0017007b0005c01fc001703d90005c0a340017028b0005c002c0037) (ReplayFast.packedGroup 0 0x2981d7800a60712002982a2800a610ee00298388800a60aea002981b4800a6040e))))
def a22 : List (Nat × Nat) := [(5,0xaa81c402d010407602f00e806002200b), (9,0xba01c407882640f206002080ec05c01d), (10,0x17403880f8078838010206002080ec05e01d), (13,0x2aa071026c12e09401d80ae03e01c00bc052011), (18,0x4400600270100044018007), (19,0xd5e1c40bf04b81c008003f81e40c004101d80c005e014), (20,0x1abcd0e65d2aa07101e20e004f825810007903b01800ae04101d80dc05e02c00e8044014006)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1422 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1422 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1422 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1422 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1422 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1422 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1422 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1422 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1422 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1422 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1422 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1422 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1422 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1422 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1422 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1422 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1422 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1422 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1422 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1422 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1422 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1422 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1422 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1422 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1422 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1422 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1422 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1422 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1422 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1422 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1422 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1422 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1422 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1422 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1422 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1422 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1422 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1422 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1422 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1422 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1422 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1422 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1422 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1422 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1422 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1422 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1422 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1422 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1422 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1422 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1422 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1422 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1422 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1422 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1422 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1422 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1422 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1422 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1422 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1422 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1422 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1422 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1422 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1422 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1422 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1422 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1422 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1422 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1422 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1422 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1422 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1422 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1422 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1422 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1422 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1422 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1422 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1422 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1422 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1422 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1422 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1422 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1422 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1422 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1422 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1422 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1422 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1422 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1422 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1422 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1422 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1422 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1422 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1422 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1422 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1422 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1422 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1422 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1422 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1422 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1422 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1422 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1422 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1422 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1422 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1422 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1422 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1422 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1422 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1422 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1422 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1422 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1422 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1422 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1422 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1422 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1422 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1422 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1422 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1422 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1422 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1422 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1422 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1422 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1422 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1422 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1422 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1422 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1422 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1422 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1422 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1422 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1422 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1422 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1422 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1422 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1422 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1422 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1422 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1422 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1422 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1422 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1422 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1422 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1422 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1422 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1422 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1422 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1422 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1422 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1422 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1422 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1422 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1422 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1422 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1422 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1422 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1422 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1422 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1422 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1422 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1422 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1422 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1422 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1422 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1422 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1422 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1422 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1422 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1422 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1422 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 35, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1422 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10979) : outRef i%2≠0 → outRef i/2<1422 ∧ newAt (outRef i/2)=i := by
  by_cases he0_86 : i<5504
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
    · by_cases he43_64 : i<4096
      · by_cases he43_53 : i<3392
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
        · by_cases he53_58 : i<3712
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
          · by_cases he58_61 : i<3904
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
      · by_cases he64_75 : i<4800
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
          · by_cases he69_72 : i<4608
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
        · by_cases he75_80 : i<5120
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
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
          · by_cases he80_83 : i<5312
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
  · by_cases he86_129 : i<8256
    · by_cases he86_107 : i<6848
      · by_cases he86_96 : i<6144
        · by_cases he86_91 : i<5824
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
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
          · by_cases he91_93 : i<5952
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
        · by_cases he96_101 : i<6464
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
          · by_cases he101_104 : i<6656
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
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
      · by_cases he107_118 : i<7552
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
          · by_cases he112_115 : i<7360
            · by_cases he112_113 : i<7232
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
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
        · by_cases he118_123 : i<7872
          · by_cases he118_120 : i<7680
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
          · by_cases he123_126 : i<8064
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
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
    · by_cases he129_150 : i<9600
      · by_cases he129_139 : i<8896
        · by_cases he129_134 : i<8576
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
            · by_cases he131_132 : i<8448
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
          · by_cases he144_147 : i<9408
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
      · by_cases he150_161 : i<10304
        · by_cases he150_155 : i<9920
          · by_cases he150_152 : i<9728
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
          · by_cases he155_158 : i<10112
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
        · by_cases he161_166 : i<10624
          · by_cases he161_163 : i<10432
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
          · by_cases he166_169 : i<10816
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10979 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10979 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10979 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10979 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10979 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10979 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10979 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10979 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10979 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10979 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10979 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10979 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10979 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10979 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10979 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10979 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10979 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10979 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10979 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10979 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10979 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10979 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 14, newAt (1408+i.val)<10979 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1422) : newAt i<10979 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
