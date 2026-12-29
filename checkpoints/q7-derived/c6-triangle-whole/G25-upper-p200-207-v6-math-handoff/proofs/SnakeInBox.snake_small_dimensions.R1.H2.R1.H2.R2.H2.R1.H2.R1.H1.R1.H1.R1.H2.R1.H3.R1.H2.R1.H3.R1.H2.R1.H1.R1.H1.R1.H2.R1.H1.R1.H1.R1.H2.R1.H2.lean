import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa1ca868a17a851a102833a08e8115081587505d66f5ae5418561166c3884e2e4c38e364c5d4d2a19e850463684fa03c9a927f103e20e47eda16e80e154684da0351af0d651a8a0302d23f6d02f40ba80b152a80907909e014e452f14b831e0c703fd0fe030e0c342be0af011606c41b0 else (if page < 2 then 0x6aca885a0a6818585a8a7a212817a231526a28e89aa20e86ca18a855a09e81665e534d650193a6a1d93c49bd27e62ad27b62a516845e585345c5a6645d51746a0e882a1ae81565b0e5162899df2f08bbd21fc86d21c086f21cc86b21ba881a05052510457cf5f397cd5f297d75f46878 else 0x6375f5a7d626cc9b0e6e674797ec5fae6ce9b2d7ab5ec17a95ec57aa8dba5358d6a5b9949e61b8d9e52f968563558e963d85854a754d953a54d153891aa4df92d24bb7b3a411769241288562dd87021ea8ad9eb48a1628485c9d8d7f29e3572c5caf757d7725dee8a9a29a886a1bda01)) else (if page < 5 then (if page < 4 then 0x67cd9e967619c666a997d62b18555bd545751053544a011bf45f504b3fbce6b30c0bc7281098115884150d982df05de6b19ade6b29ae26ba9fa264599125c9974a5c89e3e50d9d1649892564a19d8e37a9d563178c823149ce63278c5a73e9de27388c92323895625d89467099c22704 else 0x361cd7c35b0d6a35a0cd03324cc032f0cb832dccb632cccab329cca63294c833200c7f31d8c6d319cc63315cc4230f4c3330c8ad22b40ac22ad4a832994a45290ca4128d0a23287ca1123d08ea23548cd232575a9b057be6d21b446cddb1d6c65afc6ad9aa86a85a976a2da736925a06) else (if page < 6 then 0x49895e15618ba845414cb25e8fe83f9d4535148fdc3dbcf603d60f5723dc8d1231830b06e68eca371aff6b01a1460b582260858206035803568559c522d46051792d04ad12b04abd2ae482d20947b51e647350db43410cd41b50673e04f6a3d74f5a3748dc33708dc136ecdb436c4d89 else 0x9dcdc9a998a30693e260f8bde4f3983a5fe922a59c88ce484966e12d8fc2586741e3ee8fa9cdf8515cdc84fde9e7a11d7275b5d627419cde72f9cb2758dcb372919a76bcdae76b991bd6a7da9d6a6d0476a210466a15a823e1da6869919e3280d9bc25f4908241090366999a0041566e))) else (if page < 10 then (if page < 8 then 0x52fd2e048890e85761a3a66219093358ae16771999624005f60ddb0b6c5a60c576e5995315b426cca8e3a38a8dba36a8d9a35e8d6a3568d4a34e8d2a3468ce6cbc03708ae74c542270384b8eea4ff583d9dee7d19fd24c38fce3f58fd27d99f367c98a7618b85326de853a6dd9e26777 else (if page < 9 then 0x99726608a99fa090043db97c5fe699fdf8074a5b6890d9ff87fddb73792e4ce778a6ae7481a0009e997c023992ca399521545e6bc3ecd33d8751264992e58d58f98a61d356e069428df335cae274ea4037e880307c1124b504e2194cf9a5164d56b049de8dd395dd7179de7843d28959 else 0x681c265557c3700739f013d9157b871e6317ea1480899e595717e79d981de5d700e771658092c55cd6b1599ceeb3ba43c70a103d05a9d6a9502d3ff50044db13d822d083c372094821a93d664697a663c84e9eee85b27617f6def39a3a6927f75ca57fbddeb77d23e27fc5ff597d25f0)) else (if page < 12 then (if page < 11 then 0x607981f64d1a7e2d848300a0c6c1229c8d03e4a8e40945eaa01e4759024438d693808f10c01393e40331075500a242c1d3a39d980692992313099cd130c1ca0a74b2b7499a76698d891624922443a990b57694c14b8983941e83611b5ce028bf598266c998b597d2c174897b48582244 else 0x1d5c5341ab966555784a173c4e5c8549dfc86c9b2e9245acf2928ace3124a2e8561ac8439e3185138f9411e5366092c0831388b590e1849d11ac5113b2448c8e50fbe8bd5f001b025ea09d56a167d5ad8693ce5ea380f912430eff664904146e51d868e02a820cce5d6639a570a9cdae) else (if page < 13 then 0x8e31aee97d451f23bc25d450c54966d48e3393219f11e887e9e05a529bd90154a5239266bda7420c417a5b55d245b596d4390556e8f3c42510b59ad7264bc12c911c005f277f11793c34f191445b5d04d37e4e5b664169f5b116c710c5a564cf19331add351118036c08e51131f34762 else 0x5ed66945a790454f56494088a77264351763fc1a09134cfc805d127589d54f21ec0f755a0c20d1d726b36b681731b89a4b115c78f126a11d01f653604ce1399b01f7c20e82c48dc1fe928996cc5b24cd2621ca0c4368ae32b75a2b378ccd82280f553d58d526d582338f7d6a8503a387)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1d1d50d7c49b9b7111345214ccdb0e04dd00ae87d07b0c32d647a3265db92785ebdfab76747a2686db136b061636b08dd53329a1a687a31d020524e3c5418544b899d7b0a1c86ac5b6553c546f88f9c576d4cc4d487ca2f3130ad34b512136ee1b576db1bb996c9e182311bbb6d39767 else (if page < 16 then 0x913613728a453d9fb5e211159c784c013ca1f54c435e4d7ae76718ad21f09fe5298ba3547dad96b5c0141d4213805d50874f1193e69f28de69dd1b222144f012b436e45086bf038445f0abcef12d1072f1088b972d8c68053714d8065d52899dd32238113012d0826a4f21160980e4f2 else 0x8dca5825554cba96eda59696a5d8631d8c202498eb86de20637a089d878d8e26e99ba471b5c8571e5a2594e5a4d7eb23213c0a2d0009e26100b25858b6676f951dba370ce74f9055ae56b927508dfa75d950276c9f19458a3aa65f3ac890d1cf478c722158996d5575075156459fd05a)) else (if page < 19 then (if page < 18 then 0x51b14a38bd106227d957208118f504b45285e41c8342658f86bbdb2a76a230505e53719a59a726491c7b6864dfa503590c630177e5dd579f5e557a05dd179c1dfd3b85b394fd50ae2a26305ca1641e6233968c506a3a8cc19b5de3a32c38a475c02d01865834d4d8ff8e2d62969b9a2f else 0x2b7d8f41bd0cd4222c88a1d90cd36eddb044dc8e7262bc29c62ea4cc5551b9738516f074597da77bdb2398596b87df8771993a3045f6d41694e9aed19ba2e9632da0d68a9df744f158561b8b545aed87037942183111ab57e5567e1341adb6c7d5d6471d1c356ed1d48b562d639a5061) else (if page < 20 then 0x68393654e60877714a3534c809af3bd0ed09364178743940009f866888b483c20a07f64cfc7664f0158a1e0137f0b82710745e22b106dad36b395dc02116d08b71781971a70c11340ba14cc4619224ada333da364860293602983e59c1001987d67964184cd4e743fa501dc8b5b15b26 else 0x3959aeb476caee4bccb606cb0bad360d2e44bd1ad45e493af4eea2724504e523a18e923b6d1194ca93ad4e193b938540eb5d800c64d5a59a2d54dee4edd695539d3f1596d78b8e556dd56f16d92da9d1447bd8075a04b9503f532c142c51512644bc394d3362690f1e4d74db08738ca3))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x4e88896147a467604808c6071813606d3e1207d3574da96d33bf46d9a3368cf6b588213a5c50d70840902b8087920ed13d0e3cde261be6d36b5652c2a28e6d8689329885d0591e80e956c49b0184ec00b05f43685e993b377515608f9918c90a952584bd90114858bf2db0cb94e04f6d else 0x1ca42ea38012541d0877d87486c61e9846d118c4375d6c82511d47fb1ff88261150448146845c12413852870aa011744671d9c4212c9c43810704622db442803088510ab44494db085f3b9213487097734bc512f20046de1d687c41bcc0b434f233311d808d133087121a4800018c7f9) else (if page < 24 then 0x5b0578e5af96c24cd543a2a85dfb76596729a69f852920d8e5e3c1320cd9d9a89ba4715eccf5f5b20e3f9a7d50e4eee46d47551585ea18759a6187361d234a5b616cb7eaa6354ef23ef21a142750a53bd2120e174559363031075b57b0478132d5d759dce4270c56db289045011a073f else 0x7afe1bc4c4cddf539a490211e11e1eb915724652e62b7958896a53aa3e9e24794ec84d6eaa30a1eb11708afe5aa5afdc4f59255be6815902875a6955eb5c558b616af0cc247050847962e60e2c9010e3464687e887f046a96f5dea0dfcb4b39214b02124469458421c4d9dc3219adc58)) else (if page < 27 then (if page < 26 then 0x1ae115f4fe8e762118230086c52251917a42dda228452d3b2635cb252739b225e8d1c26cc56cf113a3028c042f44ed57a71585a4349499932dfcc4b1e554022e8442c1b68e7d496538f5b487451e194b25b19fed058d2684bc976c4ec4a3c3128de01fc4164382d3ae286445b70721d5 else 0x1ff16da2068a4b8bc97712024eb65de0749202872d19a88195eda5bc1d3044c11dc46c01948271198b9914f84fb114937645744fe44c939f2088e83201d8c601b57a270757594bf563f1b6d3a65e94edc02c4bfb0f8d6e34d89c0253a91902ced2334fc0ef24045c3930106d51d74790) else (if page < 28 then 0x131168211cc7248c0c843219d3bf3804861218886657a1502493160239d0e78573482910d40bb1d8c24c1dd86c21dcc7cb1b610681d813e420b4df44db87431d7c733533c6c71d486d668d474f5e010aa05a8cc31b9085921608561cd08604ea4854875ccd51d20434202c8152048816 else 0xa3b4001212c0a24e3084c2224837213976463213a711b80b502c98c963d8eb4209085e212885a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x9fea7fa9fea7fa9fea7fa9fea7fa20221281ba46ea201a7fa347480f37355081ff92e383c12e457427fa9fe80b013093131a027fa9fea7fa1d447cc362080010e221d1eb80015b446aa1fed4db1ebc70c35488071edd6af1cf47da5b6542a587c8041f2dae7884080a200c8052024810 else (if page < 2 then 0x20b67fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa36193519fea7fa583e7fa9fea7fa9fea7fa9fe8dcb2cb27fa1ec67fa9fea7fa9fea7fa47016139fe87229fea7fa9fea7fa9fe96dc1fe27fa58127fa1e4c7ad477960858827fa09067fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fe86519fea7fa9fea7fa)) else (if page < 5 then (if page < 4 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa4c267fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa4d3a7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fe90339fea7fa9fea7fa9fea7fa9fea7fa9fea7fa42ea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa) else (if page < 6 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa573e7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa))) else (if page < 10 then (if page < 8 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else (if page < 9 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa)) else (if page < 12 then (if page < 11 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa) else (if page < 13 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else (if page < 16 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa)) else (if page < 19 then (if page < 18 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa) else (if page < 20 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa) else (if page < 24 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa)) else (if page < 27 then (if page < 26 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa) else (if page < 28 then 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa else 0x9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa9fea7fa)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xa084de8212fa084b682129a0847e8211da0846682111c104081040638208102080e704082039018e0820408203dc1040810407f8204101f80c70408203f01ce0810407e03d8203f017807e080fc06e01f8203f01b80be080fc07601f8203f01d80be080fc0760379d84be761299d02e80f403e01e00ec06402a9b84a66e1119b02d807c03801b80c804c016b703b80dc02f6e07701b809f881040620118203101680465e12d978447780bc05600f9684a65a111d603b01780aef01680ac017d80bc05a02b948447480a404a009d20290138097380bc052027dc05e029013c7c2237c07e01f007c64223b807c02e007dc03e01900bcf017804401f3c03e011007de01f008803e7804401e00bf804401e00ba204d0088036680b402200d9a011006802ed008803401724032011004d201900880269008802400b48044012007c8044012007,0xa200a0a09f409de09c809b2099c098609700941091208e308b408850856082707f807ca079c076e0740071206e406ce06b80654063e062805c4059505660538050a04f404de04b0049a04840456042903fc03e603b8038a035c032f031902eb02d502a8027b024d021f01f201c40198016a013c010e00e100b300860059002c0000) else (if page < 2 then (0xfe07b03b81befa141be8466fa111fe07b02d80eef2171bc8506f2111bb8517f81e40ee037b88586e214fb88506e212fb884b6e2129b88466e2111e206f0368147f81c40de02ffe071037813f881bc0ce04ffe071037819f881bc0d604fe206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137881a4092029f207103480a7c81c40d2049e206903280a7c81c40d2065f206903380a7881a40ce029f2071034819ec2141b084bec2111c205f02c8147f817c09e01ffa06102e8137e81840ba05bf206102c8067c81640ae019e2061028804788144092011e205102680470814409a011e205102780468813c092011a204f02680469e141a784469c0ce02f014009e04a023003b6813408a00dda0510268116e814409a045da04d025811748164092045c5032815408b8a05502681168213b,0x9c00992097c096609500922090c08f608e008ca089c08860870085a0844082e0818080207ec07be079007620734070606d806aa067c064e062005f205c405960568053a050c04de04b00482046c04560440041203e403b60388035a032c02fe02d002a202740246021801ea01d401be015a012c00fe00d000a20074004500160000) else (0x77034019e0ca063023809dda0cd06282374419a0c5046ec83441920c5d1064831c18bae0cf064831f941aa0c5042ea833418a045d5064831408bca0d506483179419a0c9062c041820a1020c041820b1020e082c4142041808304172041c105f8284083fe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82dfec17609b01dfd82ec15603bfb05f82ec077ec0be05c02dc1640a604b7b02f81700b7059025806dee0b704b80dfdc16e0a701bdc82dc12e037b905b829c06f820b105782a7041620af056d882bc15a0abeb05d82bc157760af055822ec415e0a9053db82bc14e087b705782a414fc20c10508267841820a104ee0828413a099c1050827c133820a104f8276ec13a09b045ed827c13a09bbb04f82741374209f04c825f5c16e097043e782bc13e08fc90548264113920a9044821724132089042e48264112087810388184083020790388106fe171bf8586fe141bf84bff81ec0de05f,0xbd30b7d0b4e0b1f0af00ac10a920a630a340a0509d609a709770947091808e808b9088a085b082c07fd07ce079f07700741071206e306b40685062f05d905aa057b054c051d04ee04bf049004610432040303d403a503760347031802e902ba028b025c022d01fe01cf01a001710142011300e400b500860070005a0044002e0000))) else (if page < 5 then (if page < 4 then (0xdd02eed816f640b3ae057d502ae881473409b92049bf01fd980cec40635e02fad016d580aea40534e027a5012cf807e6c037320199700bca80563c01f1a00d8b005c480261400b0107e83841830107e83e41830107f83841830107f83e41830107f83f41830107e83ec1dbfe0fb07582eff41f60eb05dff83dc1ae0b7ff07b839c16ff20f706b82dffc1f20f706bfe83b41ca0adfd076839419bf20e906482a7a41ca0c9054fc83a41ca0a9e106e83641a3c20df067827ffc1c20df067fe837419a09dfd06e835413bba0d50668277f41ba0d5066fe83841ba09de106e833413bfa0e106e8337f41c20dd06af083741aa0cdfd06e836c13bc20dd06d8277e41b20c904cfc83641aa099d906a8324133f20d906a8327841b20d5064f0834419e0c9,0x90808f308de08c908b4089f088a08750860084b08360821080c07f707e207cd07b807a3078e07790764074f073a0725071006fb06e606d106a106710641061105e105b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf005702780e002e00f7f02b013c07e016007bf815009e03f00a003df00a804f01e005001ef005402780e002800f7f03f013807e03e0073f81e009c03f01c0039fc0e004e01f80c001cf007002700e006000e7f033813807e0270073e019c09c03c0138039e00ce04e01c009c01cfe06602700fc04c00e7f032013807e0240073c019009c0380120039c00c804e018009001cce064027009c04800e7f02b813807e0170072b81380730170073c015c09c03800b8039fc0ac04e01f805801cc8056027009002c00e7f02a013807e0140073c015009c03800a0039e009c038008c039fc09e04e01f803c01cf004f02700e001e00e56027813802c00f0072a013c09c0140078039fc0f004c01f80e0018f807802600f007000c7803381300700270063c01900980380120031e00ae04c01c005c018f005402600e002800c7f027813007e00f0063e013c09803c0078031e009e04c01c003c018a804f026005001e00c7f027013007e00e0063c013809803800700315c09c04c00b8038018c8057012005c013ce0540138050013ae04e00b8038013fe04c01f8030013ac04c00b0030013cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077ef037f681b7ac0d7d2069e7033f28197840c3be05f,0xea80e5f0e160dcd0d840d3b0cf20ca90c600c170bce0b850b3c0af30aaa0a610a1809cf0986094a090108b8086f082607dd07a10758070f06c6067d063405eb05a20559051004c7047e043503ec03a3035a031102c8028c0250021401d8019c0153013d0127011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 6 then (0x8203d016c101e80efc81040730407201982039014c101c80dfd00afa025e404be80cf9019da029012e6023ac0473808e5011e6013d804ee013f006802ec00fda8eafb08d5ffc0fc07c01f80f8078fe07c03c00fc0780387c03c01c00780380183e01e00c803c01c0091fc0ce06401f809c048fc06703200f804e0247803381900700270123e01980c803c0130091c00cc0640180098048fc06702e80f804e01d70032017406002400ebf81f00b603f01e006de00ba05b01c0074036cc05d02d809803a01b7c03c015c07803800bbc01980ae038013005df00c805701e009002ef006402b80e004801770032015c06002400bbf819c0ac03f0138059f00ce05601e009c02cfe05d02b00fc03a0167f02d815807e01b00b3c015c0ac03800b8059f00f005401e00e0028f806702a00f004e0147f033015007e02600a3f81580a803f00b0051e00ac05401c0058028fe06601f8098023f805701e005c023fe05401f8050023ae05400b8050023f807802780f007000f7f033813c07e027007be019c09e03c013803de00ce04f01c009c01ef806602780f004c00f7c032013c078024007b3819009e027012003df00ae04f01e005c01e,0xda40d830d620d410d200cff0cde0ccb0cb80ca50c920c7f0c5f0c4c0c390c260c130c000bee0bdc0bbe0bad0b950b7d0b340aeb0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a5045c041303ca0381033802fc02c00284024801ff01b6016d012400db009200490000) else (0x35c1abc80d4066032018a084fd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe41820b9c105c82a7e41720b7b905b8266e416e0a9c105c82dfd01780b80590290129660a5bb05b82cf9414a085e50568297941520a5d504a82175413a0959904a821674132095ab047822e3c11a08ba7047821e5c11e087c7044821f1414a085c504a82171411a085c504482162c10f1608587042f903a8157e81e40ebdc0e7d40e7bc0d602bf606f035fb03681af781b40d7bc0ce027ee06f033e9033809fb81a40cfbc0d2067ce023d6065ce065f605f02df702b805ef81640af640aa015e6013b6013ae013e6055b6055a201900a804c0240114009f408203d,0x826081107c807a6078407620740071e06fc06da06b80696067406520630060e05c505b0058e056c054a0528050604e404c204a0047e045c043a041803f603d403b20390036e03590344032f030e02ed02d902c502a4028302620241022001ff01de01bd019c018801740160013f011e00fd00dc00c800b400a0008c007800210000)))) else (if page < 10 then (if page < 8 then (0x31b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e046d906d016b6c1abc1a8054d606870660132aa022810800a00268832e8320091da41f80f803e01e3b583e00f1c405d710075c405b71006ddac1fc07eed60fc03e714376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bff6907f03f00fc07caa808604200180091003881840520200088038011fc0f007783a81cc0cec105b810406fc50668327d01820bb05b82901296003c81c40c205e02c01400417004001c40d806802800c38a04d024fa83941abfa0f5072fe83e41ebda0eb055f2831414bda0e5052f4839414bd60e7eb072f38397ec1b609bd906b825f5418a095f506a8317741aa095dd06a83176c1afb60d5,0xa1a09e809b609840952092008ee08a20870083e080c07da07a807760737070506c606a1068b0675065f0649062405ff05e705cf05b7059f0587056f0557053f0527050f04f704df04c70488044903e5039c036d034a0301029d02460223020101df01bd019b0179015701350120010b00f600d400b20090006e004c002a00150000) else (if page < 9 then (0xfd07d03d01d80dc05e4001fa0fa07a03b0179c00dd06d035019809cbe05802bc1540a60477702f81600af055029a5806c01800b405400c8003e41e80e806c02e3801800a104f02701210007f83e81dc0de05f6f02f814009f04b023b20150098048022410d900a804c0240112084f807803a41cc0c80547803801a20cc0640243c01a20ce0660320121980ac0480234114084cc056027012008d0457803b41d40e406602b36018209d04c8223f41f40f906e03078a0c9042eb106a81fc0c205f8c01d40b002000c80238a0f00700354120051aa801f008803c009ac41aa06102f813fa01c0ef008003c81d00e206701bde0100079038819c0b0037e806c03401920c60624b009a03c01800b4054024e806ed03881bc0c802f80030417c0b004e8267ab1c0c2e00e404001c40dc050024810405b0007e83e81e80cd06282f3880b3e282ec077c5032813680079038810407601f008f1008203fe806ed03501980c9c08d6369813801cb4c09800c6b02781300970437683ac17c0b0057829bb817c0af055029811d5500140060026e02f014009d04d0232e008003881b809e04d01800b7c01d00c005c02b81580a90530290061fa0d505e02e01640a404cf5638181c40de064017f5638181a80cc064eac70303881bc0c804fbf02000fe07303700fbab1c0c1c8071036819805bbb0d5fbb0d8605f027807ee01600a9052023c10fd40da066032c115fc0f807b83981ad4503901a80cc0640115040e803c01c00c8048014,0x111c10d3108910400ff70fae0f640f1a0ed10e870e3e0df50dac0d630d1a0cd10c880c3f0bf60bba0b7e0b5b0b1c0ad20a880a490a0a09f2099b094408fb08a40858080e0781072a071406f106ce06770654061505fd05d805b30577052e04e504b3046a04060389033302e702a8025c021201b901a10162011900dd00a100570000) else (0x1f00e003c01a80cc0640304600b0037010007c032008bc02000f207603a01240711002480c004001100700323005800f8064022007e106682f013a0990464b00d803c01800b40477804001e40e606801c6c03241820a904e8266000fd07d03e419a0bbee05f02bc1540a90475d80fc077033015806dfa0d50500274135fc0f7073035816dc80ac0540294109fc0fc07d83a81b5fc0fb0750368175b409e04e026c115a809c04c0254109f80f807a83901a9c4067813e30069024811407002000c8052f008003c81d80e805801c5f810007f03d01d80dc03ebe02000fa07a03a01b00796004001840bc0580280082c008003081700b00500104b007803001680a804800c9400e006002901300900112c03600f006002d0120032fc08003f81d80dc05e01f5f810007f03d01b80bc03eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c8c00e004001900b00500111002800c00400110060022000fd07a03ac1760ad8003f41f40f407602ee000f907b03d01920b88003f41e80ec06e02efd01b80d806a8310129b80bc04e826812808cf606f03601ae0c604b4001c20de06e03601a1c00c00508270130090dc05e028013a0940464041fc0f807803801810107f03f01f00f006070030014209e04c024310148094046022010be00b105702b0150090e805c02a414c0a40447402e01600a90520223d01d80e80728310149e00c005882b0150090f006002c415c0ac0484001f20f607a0360171f20f607a03a01b00b8,0x132912d3127c122511ce1184113b10f110a7105e10140fcb0f810f450f090ecd0e910e550e190ddd0da10d7e0d1a0cc30c6c0c150bbe0b670b100ab90a620a0b09b4095d090608af0858080107aa075306fc06a5064e060405ba0570052604dd0494044b040103b8036f032502db02920249020001b7016e012500dc009300490000))) else (if page < 12 then (if page < 11 then (0x1ac0cba1c50260123570714098048ed46af03881bc0c804fed46af03e81c40da066b002000c20550280134040019b802000fe07103581340600119400e00600290118022aa044009e04d0180080032011e406002f81680ac05402700780251802c00e0040019009f40376808f9f1bb6300380100064026008bb056828013a094045f56381955025c06e03200f806002f014803800955022005002680bc052020008d54027804401e004aa8110028013c08a0300100044019da8d5e06a0330192aa00bc02200f00244009e049018008003201100744009e04501800b4040011002f6a357808e2005002780c005a020008802e2004f02480c0040011003cb809e03e01d80c005e02d013702357804e2005002780c0052020008801fb51c0fb501c80d406603201680ac054ed46af03901a80cc064e046af03f817c0a804f8f016c09e03e01d808003e00ee046af03c81840b40598f01840b603e01d808003e00ee204d80ec041014803c00f28038819407003001480238811e03f816c04001f00ceae0e282175707140cbc501c8064d120cc0266ae0660132fc02b00597e0150028d5c0ce02765c05d00eb1a02d806d8d015c02ed0c0c80245fa05602a00580289d01ac0b603e01e00ec017c409404600b00410148064023c40bf047810007f02b808003f0007e83d01b60bb04ef0235781680ac054e046c306a81680adc08d5e0d702d0152f808003e81e80f205c01e6b006702b809c02ee2833410bc406081078a0c105b82c815e0a604b4001c20de0680324182099,0x11a9116a113810ec10a0103c0fd80f8e0f280eb90e6f0e4a0e320de80d9f0d050c9f0c600bed0bae0b6f0b0b0aa70a820a1e09c70963093e08da08c2085c081007c40760071406b00659060205ab05860561053c051704f204cd04a80483045e0439041403ef03b0035902f502910247020801c9018a013300f400d100ae00570000) else (0x155022005002780b4052020008d54088013c08a030010004401f10027812406001f00c8046f807f03e81d00e206b01e5e00f207403881840920388f017808203700f806401de80bc05902a4132085d5e0e003f817c0a801fc9062830413a09904b7c83941520a60446682ec13e09d04cf3f07f03f00fc07cfd07283341920a9e7e0fe07801f80e174813c09800f0062aa838013006000c5d204f027003c01cba409c04c0070031f20d5050026412dcfc1f80f003e01c2aa83f815007e0144001fa0e50668276e816c0b3019703011c7c19c08003f81c80dc06402f01500a004f02680f80440120076002000e206e036014008203e01e00e0061550220084028013c08a030010004401155025c06e03380f807603001780380090007103701a009a03e01800bc04c00e8003e81e80c205502800f0040019e204901c00a404802000880323c05702780f804001f00c803a5c06e02080f805e02a008803a5c07103580f8076030017803ac008003f81840b004f02480823c05e01d808003e0160074001c20de06c033418a0a09601c40d603b01800b404900070830417c0b80580277701780a004e826411910027812406002f0100064023fe0fd07c83d81920b88c01840aa0380100064011c08d5e1c40bf02000fe06e02f015007dd58e061c40bf02000fe071032017b5883c00e1ac40d40660326b103f817c0a801feae6b1d62023d62013e201fc0fa020e0468706701fc0be054c6c5d105702a006e027c680ae05600ec0578d01820b101700b35883800c15500520110050026e008003f81c40d804f0180047811abc0fe05f02a007f811abc0fe06102f8153ab1c0c0fe0710378192aa006402200a004f141e009e038013009001e,0x13a9134312dd1286122f11d81181113810ec10a31067102b0fec0fb00f710f320ef30eb40e750e390dfa0dbb0d7e0d4f0d370c6b0be10b610ae10a6409f40992092e08ca0866080207ab075406fd06a6065d05f905b0055904d904660441040f03d003b803a003880358030c02c002810242021d01de017a012e00e2009600570000)) else (if page < 13 then (0x1fe0e106f03541820a0d620738003f41f20f606c02e32e04b81740ae05601b807c0300074e817403e01e00ec0540138c01e40c202000c80580117004001e40e206e02800c00538d816c0ae04800d803e00fdd81c502d015a3c05e01f008003e013e046af02f815009e01fcd062830413a09a04cc7807c02000f804c01dab838a05102780475707141abcf80d40660326b032e87141980c89b02d80ec03e01d80e006e026c680c105f80d805d0007083781b80c906282835707140abac0cba1c5032f5638185c01c808003c81c40dc04d018004758197438a005d505b02b808203fd6065d0e282171b17e416c0ae02080fee816c0ae02080ff1b02d815c04101f807ef008003e81e40d005801c68832418a0b805802a414910038814005201f00c804401d10038814005202000c804401dac0cba1c502ac001fa0ec07203301900c505e02135881e40b405900cc600f205501b808003e019cb80ba05702b0057ab838a005d6065d0e283573810006e030817809e04902280c00400110075c0100071032814008a030b802000e206e0328114061da8d5e17004001f40e206e02800c00538d016c0ae02080ff1a02d815c0a8013f02357858010006102c014008a02000feec030817c0a801fdd807f030817c0a9d00d5e17e04001fc0fa06e03201780a803efe05b02b813c04101fff02e815c09e02080fe2007102480c0040019008803bb51abc0fe07103781935783f80e206f03200bf5783f80e206f032013f8813407802d0148080032011e7c71503881bc05f4104001c40dc04902280c00400110074901e00c005a02a012008002200e0065001b80c005e01f00c8050022008aa808003881940a003c01c00b4053da8d5e17004001fc0e204d0148046aa044009e04901800b4040011,0x144d140413ec13a2132f12d81281121d11c41192114810fc10b31069102a10050fd30f940f300ef10e9a0e750e430db60d840d480d160cca0c8e0c420beb0b950b310acd0a9b0a2a09eb09940955093008fe0867081007b9073906fa06bb063b05fc05bd053004e7049e043a03ee03a2035602f402b5023701bb014c00d900660000) else (0x65f0608107f41f20d10648314183ac42fc0d404001fc0f206e03201780a803ebc02000f206702c009ee008003881ac09e04d0184001f20f40708324153600a003801800800320140088038011b0838a0d4e283fc1f204ee806ed03881a80d2029bf45d105602a004babc1c006a03301900c12e01f00c005e02300763409402a00d004101b80bc049c507f03380fc04e002f6a35781c80e206d03300b7880fa05782b41357e04001fc0f407902780f806f2c038813407802d0148046740ba03d00f807803b011df80fe07a03c81d80dc04101f6801c00c0052024010004401c00c0046b032e955038a11002780c0052020008fe83e41ec0e8060f0307801c38a04d002fd03c81c40d80490180064023c0c0e406a03301922005002680c005a020008803a5806c01e00b4054024008c780bc037017808003e0190077b835c1820a004c8253ab1c0caa812e037019007c03701800bc01c004e202fc15f2808c02dc06e0300148080032011002fe83b41ca0bc05c02c8129d80e807283701b00d50627101bc09f04d025811d7e81580a802080c4023a181ae0b704c8250052011004f1017e09fe283541820ac05002741217401b80c104600700318d016c09e02080ff1a02b813c04101fd5507f02700fc01caaa0f006601c00997481820a100f00700315541c00a803000a2e802600315541fc09803f0062aa83f81c007e0305d004f007ae80270039fc0fc07c8300023740b4e022ba45a90115d22d3827804401ebb04f826c10c084ba411004e02600a0041018004401c008d906a82f01700b20526af0e205f81fc0f806a82000f006e02f00fb5819742e00cc06402000f207103700c3e41c20c105f02f01600a0,0x1367134212f9126c122211cb1181110510e010b0106410250fd90f8f0f290edf0e860e490de50d8e0d370cd30c570bd70b9b0b760b530af10ab20a4e09f70993094a08b0088d080f07b90763071906cd0667064405ed05a10562052304e404a50459041a03f503b603770352032d02f102cc02a70268022c01ac016300d600560000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x5b8178082037017807c0237804001fc0f205802a80de000fd076037014009d0466f02ec16e0a004f8238109bc0cf05d82dc14009f04271507f03c019c06f03200bec00790308178092041008dd006a83141820bb04f80722005002080a40320110067802780e006a033019003d55038811e00f8064022009b801e40e206c03080a4023c407d02f015e09f045f1023c01f00c8044017abc1fc06102f815009f0007f83f41e80db04edf00fa0790360170083abc1f8071036819805bf40c105d82dc154041ee06082dc15e0a90477101ec0b8054827c10fc40a080bc05a029008f4107803800e0060e7e0fe07c01f80f15541f00f003c01c3880f605782a412dcfc1f00f003c01c2aa83c013c07000f55507802700e001caaa0f007001c00c1abc1c00730304001c20de06c034013bd58e0655409701b80c803e01d80c005e00e0026ae0e285c010007903881b80a004f01800b7b587101fc0fc0105d0016809402400a0035e025008003c819c06e030014dd02aa84e823c05b01f00f007602000f805b880fa05e02bc13a08be1064830415209d04ceb032e87141fc0ce03881bf901980c806282e01400990440212fc07f03c81c40bc04f01f00dff81f20f6057027812c04101f80dbf41f60f906c82ec133c407702c015e09f0427101f40bc050027c12c0860425d0080030417c0b805800780395541fc0ac03f00b2e8030414201c00c5d0060828403c01cba455507802600e0018c6c55507802b80e002eaaa0e005601800595e09f0478213880b0057829813e0860426f02f814009f04b02241099e09f0478212000ff072035019e0be05be482a4114089afc5550096782bc11e0848a04302135885040fa07903601a00a8041,0x139f134912f2129b124511ef1196113f10e6108f10390fe00f890f3f0ef50ea90e5f0e150dc90d800d370ced0ca30c640c250be60ba90b6a0b2b0aec0aad0a7b0a310997090a08cb087f081b078e074406fb06a2063205ce055e051504cb0467040103c20383034402f802ac026d023e01e701910162010b00dc00b7008800660000) else (if page < 16 then (0xe202bc15a0a9f907282f01700b20568252e9035412a01c00c6ae067027802200fd621c407f03f01f00f0e203e81e80be05e02e014808f044c4009e04d01800b404001100772033c1820bb05782b4109d00dda1c409701e40ee06e03200c005f7004001e40e206e02781240612e037013c07c03001780a80237401a80cf05f028010801e00e6ed07c03c01c0081020e082b4152041e283d817c0b7053027c10fe00e0067033012005102765d0e283c00a204f008dd004f026006e017e705f02e016e0b204b00daf008003f81e40aa03700ceb10bc03e010007403881a80c8037ed46ed07801c3b51abc1e0070f606d03301900440120050018009ac0cba1c50b001e40c205b020807c023ca0c505e02e0164094cba1c5067013800b8d01820b204b00d805c028b803f819c0ae04001c40de05002280c39f83f81e006f035813f9f07140d4066ed4741357e5d0e283c00e006a03376a31a82e80cc02f015eae0e281840a2011e806ed04001c40c805002680f806e02f014803b1a02e815806e01f00ec064030017806801d0007d03a01ac0a0030016808002200e0067563819ac0cba1c50b802000e204f01800a6aa0440108050027811406002d0100064023c08d5e55408f01840a8037017808003e004ce03701a40bc04f0248114060020008803aaa053819c06e02f014009e00e006802781197438a16004001f40c205e0280082f011805b82000f205801b8094040019e204b823c07701800bc04001f008e802800c005202400f806402200ef207603a018408203e01e00c0033bb02c008003081780a004d01000665011801800a404c02000c80580237e04001fc0f205e02d80ec06f7e04001fc0f205b02780ec06f55038812e09400bc0520110037082ec16e0af053827c1080378003fc1fa0ee07203781a80bebf20f4060829012804101f80bf8817e08f02000fe05b010007f8817e09702000fe06701800be000f204901800a404802000cd040d005801800a40400190045c0100071033813c092030b801e40e206e0280104053fc0fd07c83701b40c105d7141fe0eb05f02ec1640ad,0x180017d0177a173b16fc16b0163f15db1585150514a1143d13d7138b135c130512af1263122411ce1177110410d210a010310fb10f680f290ed00e520e060dd40daf0d630d170cd80c3e0bb10b270a9a0a0d098008f6087607f6077807070698062905b6054504e1047d041703b4035002ea0286022201bf015b010400ad00570000) else (0xe106f830413fe80e406a03301900c505e02e0165ac42f00c504001fc0f206a02a8114071c5066032013805500e4001fe0e406a033c1820b7bf20fe05701c40de064d620fe03881bc0c90007e83e41be0d405e02e2aa03901bc0d4068033c18a0af042013aaa03b81c80de06a034019e0c5047021009d740aa80d406782f81760a0042004401e004d6065d0e283b81bc0d0067823809dc404f8274133c4070827c1337401fe0df06a007b880f90708300023c40708274133dc0e406f03501a00cf064823809ddc0e406082f815e0ad0470213b81c80c105f02bc15208e04272033c1820be05782a4109c80cf05f02ec1600af04272033c1820be05782b4109bb43880fe07c81f80f8060ff07c83901bc0d406082bf819740aaa06a0330192000ff07203781820af054823b841ba0d604ef101fc0f903e8083880e104f8277c00e407002d01580a80120050018009f20da06c82675781c80d406603200880140060025d02d81670007083781a80d0064828013bfe0e106f8353fc1de0e4057f7039017c0b005782a411c084d4067830417c09f04e8213841be0d4067f5039016e0a9053f5703976a3a081cbfc1be0d4067ff837c1a809fff077839019fde0e406782bf681ac0d4ea073039388033ed073ffd07d03d01d80e105e4001f40e806c03081780b805801e008376004e5c03e01800bc04601f008cb80e204f01f00bc046011e203b819e0b005782131b174415e0a702080e6000ff07d03841ae0be05beb10bc02000fa07903401740b403888014009a0300168080022007bc02000f207602c0154071c401ee340e200b8058028,0x127c124d11dd115d111310bc107010310fda0f5a0ecd0e400dcd0d9d0d6d0d2e0cf10cc10c510bee0b8b0b350adf0a890a3009da098e092a08fb08be088e081107e2076f074d06e906ba068b062805d205a30567054f052a04fb04cc049d046e044c042a041403fc03b30336031e02c70270022601da0183011000ac0055003f0000))) else (if page < 19 then (if page < 18 then (0x19701be0d406082f013a03a01b6362fc83041760a604b00da000e106082ec16e0b004edf80608104058028e205e025008003c81c4052017bc02000f207302c00e2e8155400f97438a0d505b82c015e04e880114060020008803800bda8d5e14e06701b80c805e02a014009e04900773f07e03c0182081020f2033c1820b705802bc1098d8ba21c405800b8051fa0bd0276ec039f6b08083040fc07ce283d81ce0be05c02dc1640878003f41f40d505e02775807141980c8002eb10bc05c01f80f8078039010006a0280114070030ff07083541a00cf06283072e87141980c8032eb103f817c0a804fff072033c1820af05682138a0f00700330190070030702357858010006102e014008a02000fe362e884a016c0ae05602a00d0030e283fc1fa0e102771410204ee2a0fe07e03e01e00810390107f01f00f00720380102064020f6b07e03e0102041dda0fe0780380102041ed60fe07c0204083cfc1f00f00408184083cfc1fc0f80780204083ac42c00f804001840bc04d0100047e41e00ec074032418204101865c05d027808203fd6217e0bc03f81e00e004001e40c803e01bf1409c0318003f41ca0e006a033018a0bc04e4001fc0ee072038419e0c5050027811c0840277203841a80d1067831410997438a0d5067013b8a0ff07e83781820bbd6206102f815003f7403880e100f00735881e40e206a034eb12e815563c03e017808003e013008ee836818209d04c8223b51abcba0555880184092030014808002200cc6c5d106082c405c02ced455503501980c8022005001800955023c03e01d808003e016008802c009f80f807203501980c806282f01700b2cba1c507f03380de02fd601c5067033019004eff07083701a80d00608283b583901c20de06082f815e07d03d80ef2e871410a065cba1c506a830413e060,0x14d91473141a13c31384132012d612b1125812011167111b10c510791057103f10000f9c0f520f130e6c0e160dd70d980d420ceb0c6b0bf80bbb0b980b320acf0a900a440a0509b9096d08fa0897085807cb07a80737069f0649060a05c005810542050304de0487043e040c03a8035c02e9026901ec01a0015400fe007e004c0000) else (0xed46af2e91554130018e2827c09d748aaa1c507802700a201c008eb12e9155413801cd5c1c5038814402397438a0e00388144023c0cd625540b804b822008003c81c40a004502080f806002f0100046e803781a80c105f027c11c08400e60827413208f04276b06f83501820b803e01e2f012807e03c015008003c81c00ce04701c00c35885f82e016007f03c01c0080028011407c030014808343071419c0550274a00ca04501c00c0052008cba1c5067019409dc507f83f41e00e4067830417c0acbc02000f206802a8114071fe0d4060827c13a08e0426b032e030415e04101f80b003f820af04280ff5418a0c1042e5d066032018a055022e082dc15e0a90520223b587141dc0d406082f817607e03e4001fe0ee07203781a80be05de081fc08203ffe07b838019c0be050027c12c08eaa816106702100dc05e028013c08a0300100046000fd07a03981b80c505e7e83841a80d006082f013bac40fa06102e815808bc507c83c01c20ce06680c3fc1f20e407083501820afeac6af039f1005a013008fe83d01cc0cd06482ec15209dd601c5067021409dc507003301900650307141fc0e006603200fc060f807803a41c80c806082c0148088a082000f20510248114060029f806702a009c04101cff83381820980270132fc02a010007902480c0040019c680ff06a030416c09d042010407f9c0cc06081380997401fe0fd07203501820af00f7702f81600af05500e0060029012008002200c0045d006a033c1820be0420078039ac0cba1c507f03c019c06fba01c506a030417609f04e823b3807bac0cba5d00e2844015a09d046813c06002000776a39f83c00e1dac38a0ee06a03041780bb04e81f80f9dc0c506082ec15e0ad01d6362e883b818a0c105d80e805c02cc6c5d107f83901820bb04200e805c02cbe05e02ec1640ad04e822c0758d8ba210006082f01760b805000b80590007e83841bc0c9062828013b0007e83701a20cd062828013bac0cba1c507f03380be01fbf45d10608104058028,0x170c16c0169d163715f815b9156d1492141f13e3138a12f2123e11ff11a8116910f810a1104b0fe50fb60f870f3b0ef20e7f0e1b0dec0d7c0ce20c8b0c350be90b920b3c0b170ae70a840a4509fb09a4093408d00887083e07d80765072906c3061f05b9056004fa04e5044b04190399034302d0025001ed016d010900a5004c0000)) else (if page < 20 then (0x7141e00e003801a80cc060d5e0fe06002000e206c032014009e04101f00f0070030cb812e05d02d815c0ac054013c07c030d600cc064014409e011ee072030415e0ad04f82138a0e406082ec15e0ad04fff033818209e027010407e02fed61c409b03f81f003e013005b5887101fa0f906602000ec06e02e0150041c407803301800800380130041c507f83b81760b005782b72e87141980c8002f403141700b00548216e007903881b80d8050018710100079038810406002901000235717403880d506702a01300410148048023c4072835415a099e20104062011ed46af2e807101c20c003c8104060011bf45d12aa071025812805b82bc14e02d008f4037683e01c80d4067830416e078037819005fac0ba2554088030409e04101800bc040011d5e17007f03c010007e036014009e04501863605b02a0082039e283e41e00cc048018409c020008c001f40e807103601a00b805001e00c2fc02a0130090004f083681b20c9fd07083701aa0c90620216000f907a0324152099a0030014809804001900a804401d55438a0f006a81c2aa87141fc0f007201f80e1740aaa13a05d01e807c03c01df3e2aa071425c06e01f00ec06002f00700132e04001fe0ee072037813c04101feae0e284001c20de068028013b0207f020c001fa0f906c035c16f0007c839c1ae0c9d004f02480e0060029012008002200eaa8110027813406002d0100044009c08aa81c5060818009e038018008002200faa811f06701b80bc0500278114060020008803a000f907a039c16e0a9ba457f07c02600f0018ba455507c02700f001cd5e5d02aa83800c1c507803541580700165fa2e884a01580a801c00c004c008e283c01aa07002601238a04e024e5c06082bc14808c02080f68208003c81d80ce030014809a000ff072035019e0c105df6b31a83fc1dc0de060810407bc507e83e41bc0d4067833409dbb0ba055408f03901a80c102f010407c01f00773f35783f81f00e006082000f0071032015009204502080c2e8038419a0bc04c80b402200dd621c5078033819a07803000c38a0ff07e83c01c80cf06082bc1098d816c0ae04f010407fdac1e80dc06082ec0fc07c,0x18d3187c17c8174816fc16a6164f15ec158614f91495143e13ff13b6135f12ee1261122411f4117410e7104d0fc00f330ef40e830e060dc70d980d420cf80c890c4a0bf10b8b0afe0a8b0a250a0309b9097c0900088d08000766071c06d00684064505fb0588053e051b04c2045e040703a1033d02a301e2017c011600a500590000) else (0x32e87141fc05f027807ee815540e7dacba21c40a083841580a804001e40e203e01800b38817809d04a02300f004e02000f207002d80f80700300148080038019d5e1c407803941c208003e01c0082030017f1028208003c81c409202000cf6b0e203941c207e03e702357871028208003c8168082019e205041e00e105702780f207102080b803dda8c6c5d10a082dc15c0a804001e40e203e01d80dc06002fd621c40780384100079038810406002fd5e5d02aa83c00e1fc0f80780380102041f907803341900c506082ec15009902080c3e41e00ec06e0304082030e282f81780bb05b82a813597438a17007002000e206002780c0053b0c1fc0e002f813c03f97438a14107f03e01c80e006a02000e204f01f00c004197438a1410700330190080038813c060020cba5d00e285801f00e004f0260100061028013c041dac2e00fc07c01c409e02d014f150e283e01e00e004081bc08202fe283c01c00d406603201820980420204082030d6065d0e285c01e00c9060827013008003881b809e04101f00c3e41e00d50608104061d58e065540a081c408a03e01e00ec06002f016807fab1c0caa812e037019007c03001780b403e004d621c50a083fc1c20d406803041400790270107a01bb4c6812e05701b80c804f01f00ec0600120027c83c01a80c105f02ec16e09f02080e806c030e2837c1a80be05e02ec1700b7cba1c507c0354100071030813c06002000ce340a083041760ae04c017809e03e01d00c004001fe283f81f20f0072035019e0c9060810406197438a17e07f03f01e00e404001c00dc04f01f76b07f03e018006e02f0104078037cba1c50b803e01aa08003881b809e030e7e17c07e03e01e008003d01c00b803cdda1c507f83e01e00d406082ec102041ff07083541a00c505065c05d02d808203fbe05d82c815e09d04580eb2e02e815c04101fe5d0e285801e00e004001c009e02000cf141f80f805e02e0164085c6c0ae056027808203f0167141e00850380130091abccba5d00e283c013c09804001c00c204f02080fb5783f81e00c104001c40c204f022810407c03c0180067a01bb4aa812e037019009e03e01d80c005e004e283c01c006f030013c05fac4ba21c50b804b818208003881b808203e01d80c005e00ec681c509703501820be05d82e01640ae05401b808203e01800bc01d8d02820c105d817807c03a01800bc04001f00c803b1a02d813005e01f00e006402f014808003e00ecba1c5070017c09e01fcba1c507801bc09e02f9b02d807c03801b808c02d04043abcba217809704a01c00ae05402000f2071030010407c03b01b80c38a0d504f013009001ee106682b413a099d5e5d00e285f01c008003e81e40d4066030015808201c,0x1f161eca1ea51dfe1d181c8b1c271bdb1b681add1a1c199c195d1914188a183417dd175d1711165d15d0152914c3145013b812ea12a111fa116010c6101f0f880f240e970df00d650ccb0c580bd80b580ad80a8f0a5009fa09bb093b08e4088b0841079a06e6064c05f50534045903b2031802cc028002290215013a00f000b40000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x1c507f03e41e00e407083781a00cf06082ec09c0410187f03e41800bb05b8290128011c6c5d10e284b81fc0d4067030417c0bb05702a00dc03e018003b3c18a0be05b82c015e0a9cba1c5042813009174813c02f011004802200f0026b00e28354098048d601c5042813009197438a0d50260122e008003c81c40ce05002780c358997438a14107802d810004f01f00f007603801b80c0023cfcbf21c507203841820ba04f82100fc07802080fc06c030d601c50a003fc1c20ba04f020008203c01c00c35807141fe0e406a03041740b604f810407fdac3880e103c00838808003c81c408202900c80479f15579f169fa09abc1e0070d6068707e83e81ca0e106e030017808003881b808203e01e00e0060011ed670235785f82f016007f03f41c00c005e02000f205401f00ec07003701073e0e284b809e03e01d80c005e00ede06a030415e09f04c8213f813c07e027804401e004d625d22aa8260031c507803800a204f008dfa2e88304082031008eaf0b803e0100078038819009e04d01800a6e887141820be05b82bc100071026810405001100676a3579748aaa09e00f65d0e283f41c20cf060826409c04c8003f41f40e1068833418bda8aaa0f00384001fe0e406f035016e0afcb81c50a002e813e08404001040780380180063811abcba45a70e2050413208003f81800b40540110083880de06782bc13e09a04ceb10e201e40e206002080bfa81920b70548298148099c6c5d10e200b8058028ed45d12aa071025c12c03800c0050011d5e17e0bc05801fc0fd078030017808003c81c00c205401f00ec0700370105d02aa83f81f007e03c76906a82f01700b205202640f8078fd06c035419a0c904a6af0bc05c02500b704001e40e407103080e006e03001480440140060025d02aa8016e8155401722041c6c5d10e205041980ae05602a0082030da06a032416e09904a02239f85e01fc0fc07c02000fc07602480e3141580a8052eb02e884b01980ac05400f006002ad5c1c4096033015c0ac05476b0bc03f81f008003a01a006fc407a02fc148094cba1c5067032009d8d8ba20c105702a0100067027810407c03c01c003b8a0f806703200f004ee046ed32e87142c00e0040013c040019d5e0fe07002700be0540278073b59ac0cba5fa2e887142820fc07c02b015008001e00c25c04f01f00c005e023,0x1abd1a0b19a818da1884184517df17a01761172216be15fd153c14a2141513d61372135a134213101228113310c0106a10140fd50f8b0f3f0eb20e0b0dbf0d4c0cf50cc30c6c0bd20b1e0ac70a6e0a1809cc094c0857080b0798074f06670642061d06080588053204b20483041003b70351031402d5022e01e4016400fe004a0000) else (0x2e815502820c1028011407c030016808003e011cba5540e2844011404f02600c005a020008802bb5169c38817e08f02000fe054010007fb51abc38814104001f40cc030016d540e204400c204d02080a403e011b002000f206102a8134040011e2036c19e0cd06482bc13a099bc046016e08003c812406e02000c8046aa04b02500cf064830017c0bb05b82bc15809904800ec07003701800b4052011eac7032e8955038a14106081b80c804101f00c005e0110076b032e87142820ce037017809e030010004401d7e0aa8141060813408a04101800bc0320110075e0100079032816008a041d625d00e2838018209e0400134082030008dd02aa04401c00d4060814009a041018004401dac438a0d50608278100061026810407c03001780475887141aa0c105702000c204f026010407e030017804758974038a14107c83801a80c1040013c082030008e5e32e97e4aa81c507f035019c0c105701b80bc05002780f806002d010004401dac4ba0141060827410007f030811407c030010007c02200ebf01c50880380182061026810406002f0076af2e807142820e006082740f005f02a013807c030010004401d7402200e006a03040a0041018006001d97038a14006a030415c080030813c08203e0185d02aa03b81c80d4068033c18a0c10420138038018ba01c506a03241820ae042010407e018d5e0fe06702000dc06102a013c092045018008002200ee2820009e04902080f8060029008803bb5197438a0e006702000a804f02480c005e020008f6a32e974038a0e0040015009a030010007c03201100770235785801c008003c815009a045010007c033ac0cba5f80e2844018204f0268104060019008803ae804401c00d406603040a0041018006002200eba011007c03801a80c104e814009e049018008002200ee0465d0e285801c008002780800331002680c005e029010006402200ebf45d12aa0440182050026810406002f0088013811abcba0160070030411808003c814009e0450208046aa04780bc04501f008003e00e0068027811abcba05540a0838018209d02a013407c030010007c02200ee2850010004f02080f8070030e046b00e285801c009c04001e4082011e046b032e87142c008003c818409e020e203d01ca0bc0548253880f405202741337e038812808c02a01300790308107b51abc3880fe07c02000f006402080c005fac42f012805b82000f206a01b80c0053da8d5e5d00e2038010007902080c005e011aa81c404001e40c204101800bc032011d5e1c40bf05f02f012807f03f01f00e0060020007c0300148080023c40a082000f204901800a4023748afe12e04f027007c030017807002355023c05e01d80dc04001f008801208077801be0d5067027b5797e8ba217007c03041000710370134082030008803b5797481e00ae04f02400e0012008803c009bb0d865d02aa04781c80d4060813c08203e00f803b2e87141c80c105781c40a204e008f6a358197438a0f00288120023ac4bf25d00e285041820bb04f02000fe06e032010406002f008eaf2fd03f818209e04001e40e2064026810407e0300178044018004cbc65d2fc84b81fc0d4067013c07c03a01b00c005e011,0x246a23d0233622b6224321d0216c2108208a1f881ec71e2d1d931d3c1caf1c151b6e1aba1a131911185017c316f5167515db153414b41400138212db1227118d10e6104c0f980f250eb40e1a0d660ce60c180bb40b340ab40a6a0a2d09ba092d08ad082007a006c5066105e1056e055a051e046a03dd033602c3025d018f00b40000)) else (if page < 24 then (0x32e030417409902080ff2e83c01aa0c10408107f815c09e042810407f8d815c09e04e010407fc507f03c00de04f017f1419c0a804f82400637409e04c010407e018e506482dc1520a604467832416e0af04c821f301900ba04e010407bfa0f9075036018a0c1c105b828013e0990475d006082dc11c01e00c5fa060827808203100f7e03e41e00c104081063003700f80640220059600ec05a029008802f841820be04f826810fc406b833c15e09f04d6ae067830417c0af054fe03e41e00cf06081065007903880c0052023c6c0ba057027808203fba057027808203f00ffe83e41de0e40648306f007f03c81840aa037fc07c83c01820410187141ec0bb05b82bc1538d03880fc05480b80594003e81c408203e014fe83341820ad04e810758071419c04e0267e83e41aa0c5060d550e2833809c04ccba1c50670138099820b705782a413f7e41740ae02080fee816c09e02080ff0416e0af054823bf41f20e106c82ee020f906081040618a0c105882bc14bc40bc8104023820ae02080c6fc0304082031e20500082030a002000e204101f00f0070011a002000e204101b80b403f40038818408203e01e00a68007f02080f006e030d625fa08803301900ac04e013c08203000880132e955038a110042813c0600290100047b51abc2fc08003f81900a804f01f00eefc04401c80e106282ec15009d0420140082030008803ae807142000ff07e03b817c0b005782b413c09802f010407603700f803b2f18d41dc0c506082bc15a03acb80e406283041600af02080f6fc87142000ff077035018204101f807ffc1a80c1057827c13a084e2839019e0c105802bc08203fba00c10478210038018aa81100280134060029010004401d7e038a11007003040a004101800a402200eba05550e285041c00c1054020009e04101800a003e011,0x14f214a6145a141113c5137b133112e8129f1256120d11c4117b112f10e3109a105010060fbd0f730f270ede0e940e480dff0db60d6c0d230cd90c8d0c430bfa0bbb0b7f0b400b010ac50a860a4a0a0e09d209950959092908fa08c80898083407dd0786073c06a2062205a204ee040603a0033a02ba0264020001b4014100b40000) else (0xe106f02f81780b704f8274117c506a03041760b705002741337e04001fc0f407903880dc05f7401fe0d4067830413a08400f6001fc0f206e02f0104078037ff07e83e41dc0de06b83141534003f81c408203e01e00e00230007c83d01920c5050026412900071034013407802d0148047e81e40e204d022810407c029b004f02080dc03e01a00c8052dc0fe06b02080ec06e030017dd007e830413a08c0440063041760af04f0260082039fd07c83841bc0d005d82df2e83c01aa0c103c01040612803c81c406e02f0148093fc1c20d40680334182099ff07e83901c20d406082bfe016e09c03c010407c011ff07202dc1600af0470213fc1c20d4068032418209d9401c409203801680a40237803c81d80e807103080a78a0de06082f017609f04ec001fe0ee06f03501760b7e283f81740ae042810407fdc0e406082bc15209f0425f00fa079035817008203cfa05f02f01760b204580eb8a0fe070033019009e02ff141f20f0070833c19004ee283501820bb05b8274133fa0f9077839019a0c5060ea83041640b105602a0083dc0e405d82c015e09f0424001c20d4067832414009de205f80fe07903881ac07d1002800bc05a020008802f58197419e0c105f02bc1537e01fe0e406082100820319601c409a03c016809002340040010407c03c01800666c0b603c815c07603700ff141ae0be05c02dc1640a6bf01fc0f407903080dc03fc50780380120070028813e5806b02680ec06002d008ff03f41f20c9060827c133100280124082029008803bfc1f20e406f03501820b7ea06482dc1520a60520223701780a403e0190088032000f204901800a4040019bf01fc0f406e027810403ffe0d705f02dc16409901b5000fa07102080f807001188013c092041014804401dc40bc01e40e205802080a78804f02080c002200c00450010004101f00f0070030e106082bc13e09d04246005202000c804c023c20c105d82bc13e084,0x162015bd155914f5148f142c13c913651301129e123c11da1177111e10c8107210190fc20f6c0f160ec00e6a0e140dbd0d660d0f0cb80c610c0b0bb40b5e0b070ab00a590a0309ad0957090008a9085207f907a0074906f2069b064405ed0596053f04e90492043c03e60392033c02e5028f023801e1018a013300dc009300490000))) else (if page < 27 then (if page < 26 then (0x1550220050022810405e0290100064023ab838a17004001c40dc06b0280104053c0c2e007f03c81c80e206a0320140061978bf20ba05b02000f404101800a8041dac2800c1038813808203e01e00e00238007f0280104078038018004401c008c0028010407c03c01c00c002200c0045f808803801a80c1027813408200ec105d82dc15e0a904c8210074036ff07203501820ba057827c108041d5e5d02bf15542300e003c80800330007e83e41c80d406682dc152099e0614103c81c40d406402080dc053c507c83c01c20d40670280082030ff072038419e0c9050027411c04ee203000fe07902c010404001f00ce362e884d81740b605702a0082016ed61c507f83501820bb05b81f80f9fe0ee06a030415e0a004f8210083f00e4067830410804101c80b8059dac1fe0ee07203781a80c105f01f2000ff072035019e0c104f010407fb00a004d01e00b4052020008803bfc1fa0e106a033018a0c105e0277f41c20de06a033018a0c105e0276aa071025011801800a40400190054001f20f006f83501820b802080c38119741c20d406082bc13e09d020eae2e9071419c0ae04f024010800fe8070235787102f817803e81e40c3ac42e008003c81c40dc05001800b7811abc38817c0bc01f40f206102a5e025007903881840600290130066e903841820be05c02c014201e00e4001c40dc05002680f005a024008f5638185c00fe07903881b00a0030c004001e40ae04101f00f006e019d005802800c005202000c804401d0007903401840bc0500148064023f40e206102f013c09a0300178082000e206e028013408203e01c00b7b583f01f006c02e010407c030d605d006a830415c09f02080feaa04400c204901800b403e011e7e1c407f03f018007801000478a0ff06a03041760b704f80db7c1a80c105c02b813c04101ff142000f0070835419c0a004865d0e284a00d403801800a400bac43880f007081e40e2041016f6a35787100fe06402080c005f7e038812808c02a0130058020fc83c01c20d00608280082030d406082ec16e09e02080780317401c20c105e02ec14001e00e5d00e283781820bc05d827403dde0c104001c409a04101680460008a04101d80e005e02d002c001fc0ec04f01800bc04c01fe283e41e00d10670240082030ba00d5066032018204100e0062000e206e02680b404001100772037c1a80c50608274132084e283301900c105d82dc13a099,0x1b911b111a911a11199119111894181717a4173416c4165115e0156d14fc148c141b13a8133512c5125511e211711102109210220faf0f3e0ecb0e580de50d720cff0c8e0c1b0bab0b380ac80a5909e9097a090a08a4083e07d80772070e06ab064705e1057b051504af044c03e90383031d02ba025701f40190012a00c700640000) else (0x1c507f038013c081037018009e04101f00c005e0118003fc1c80d406782b808203fe065fa0e203f818009d02080bc02374038809d00f0063880fd06682b413bc407f03f01c007003001077615503880fe07e83801a80c004e82000c004e02080bc023740aaa1c40b004e810006102d814007c020e203f81f80f803c01c0083c407f01c00c205402080bc03e011e046882fc87101fc0e006a830015c09d040013808202f008d540e205040a0030017808003e011ba45550e205041380800308104024011bf41c407f03801aa0c0057027008202f008f88106000ff07703901bc0d406082df5817402200e0060821409e041018007c023ab8bf05d008803801a80c1027810406001f008803b5717e0ba011007c03801a80c102781040600110075d02aa04401c00d406082100a004f02080c005a0110077402aa04b81c006e032018009e03e01d80c005e0110070013589974bf41c508802a01380850278104060011d6065d0e2844009e04101800b405201100775635885e02e010007f83f01e00e406f035017c07d03c81c40a004502080c00337401c80d406283041780b6056827407003701900bc04c02000f805001f978cba5f92aa071425c0fe06a033815c03e01800b401dd58e0655409704400dc06402280f805e02d010004401dd58e0665d0e283381980c803e81e40e206403080e0061d58e0665d0b8033019008003881b80c804f02080a71b17e425c0d406082ec16e06e01f00d806002f00763409b04b82500b605702a00dc04501f00e0060029d6214107e03c01c808003e81e40e20500228104061740aa81c408f0470230110070827407c0380180047ab1c0cd6065d0e281e40e204902080f807803001070307202000fe07203881900bc05002780f805e011ee07203501a00cf064831418209d04c821009dc08d5e55408f015009e03e010007c03200e0027f83e01c80d4062830417c0af04e8264108041e283fc1bc0c105f02dc15c0a8050027c132084ed46af2fc05c018208003881b80a00490228107ab1c0cd6065d0e285c0100079038813c06002fd620fc07c03c01c80c1057014008a04101f00f2aa07102f012c08c02000f206101800b4032011d625f80b803040f207103701900a00410184001fe0fd07c83901bc0c506082f8108041d621c50b003f41f20c104001840a004f01055408881b80bc04101f00bc04001f00880132e02e815008003d010407c03c01900c00357e8ba20ac05401e40e206102680f006000cd601c506f03501a00cd05f02c014004e01feb106001fc0dc06402f015008203c01b80c38a0f607a03901820bb05b82bc1580940426b10bf039010007f032015009e03e01bdf827408003f81e40b603c01d80dc055abc3880f804e82000f2070020807c033ac0cba1c50b802000f207102780bc05b97438a17004282000f2071037013c0616007e83e418a0c104001840bc05001076b0e205041fc0f804001b806002f0134001fe0e4070835019e0c50500274109978ba213a05d02d815c0ac01f00f00357e0aa8141060814009a041014806402300071037012408203e01c00a4040011ba012c060826813204101680a8048011,0x23dd233822d42261222221e5218e20cd20401fe91f781eb71e441dc41d371d221cbe1c311b8a1ae31a2f196e18d418471745165d15a914f51441139a12f3124c11a510fe10570fb00f190e7f0de80d500cb60c1c0b820ae80a5b09d0094308b60829079c070f068205f7057704f9047903f9037902fb027b01fd017d00fd00800000)) else (if page < 28 then (0xe0465d2aa07142fe06e02f014009e03e010007c01dabc2800f80678304174080038018008203eed60fc07c013408a04101f00c002200e88030415c070030813808201e008fe83841bc0d406783141820bc04ec401a80c105b02b80e0061027010406c011e40600104023d58e0617004001c40d00500278114061ac438817e08f02000fe054010007f5887101fc0e0067030015c09c0400104023ac43880fe070033c1800ae04e0200082011e066360e203f81c00c00570270082011e7e6af0bf03f81e008003801900a804f01f00eeaa83f813c04101f80dfb5197438a17004001c40c805002780c005b5541fc09e02080fc077ac0cba1c50a083f81c0080038813c0600290106b032e87142820fe07002000e204f01800b4041fe0db05f02ec16409d01d5f82e815542820a804c0104060011d605540e2844010a07101800800320110076b02aa071422008502780c005a0200088013581974aa81c5088013c06002d0100046aa04400a004f02280c0040011004702357858010006102c014009e0450100047811ac0cba5540e282000c205002780c0040019008f023581974aa81c50a082000c204f0180080023740aaa1c40708260082029008f3f35787101f20c004001c00c204101480640237e8aaa1c407802bc0e002c01455409604400e204d01d80c005a020008f5638185c01c808003c81c40d805002780c2e008003c81c40d804901800475787102fc17808f038010007f03c81c40c003e01c008003fc0c38817e0bc05c010007f03c81c80e205001f00e006155038808003c81c408202900f8046aa04b022007102801340760300168080023ab8aa811e08803380c203b01b80c004001f008eed35785f82f016007f03f41c00c005e02000f2070030810407c03b01bf0234419742c011806402000c20370100064023740aa81c4070030013a098020807c023d00dd85540e203800f206002b0104052019008f3e07203800c17e8aaa1c4070830015e09c027810403e011bf45550e205e02820fe070833c1920c00578270132079020f6b2fd174438817807e838419e0c906002bc13209004001e4070028bf45d10e2050415e07402a80e000b748aaa0e004e01800397e8ba25540e202bc1000710278104032011d105540e203f81f00e0057827009e041008dfa0e203f81c00c905782701320790278104023c407f0380138079038013c082011bf45d12aa071025011005781c4092038018008003e011d605540e203801aa0c005782781380790208046fd17443880d5064827c13208003c81c4082030e203f81f00e004e01c4092041008f083501760b704e8267b51748aaa09c00e7023581974aa81c5037014009e04101f00bc03e011d6065d2aa071422004f01800800320110076b00e282b813c09c038013c08202f008eb00e203f81c20c005702781000410178046fd07101c20c004f02000e004101780471b07101fc0e1064830015c09f040010405e011,0x217020c9203c1fbc1f4b1edb1e501e211da11d2e1ca11c141b941afa1aae1a2119d5193b18a1184b17d8174b16be163e15cb153e149713fd139712fd12971217118a112610650fb10f3e0eb10e170d2f0c950c150b7b0b490abc09fb092008ad086107d4074706ad063c058804ee045403e3039a035b02b4022701a7011a009a0000) else (0x3811bb4d5e65c31a174028213a09703f41d80e406a03141820bc05602a413a09004202000fe06e028013c08a04101f00e006002000e0047811abc28208003f81b80c2050027811407c020d606af2fc033818208003f81e40e206f02080f80237402e012808802000f2071028013408a030014808003e01200880135819741fc0f8072033818208003f81e40e205002080f8061ac0d5e0fe067030410007e03c81c408203e008eb00e283380e2051008eb0357997438a17007f03c019c08003f01e40e2030008eaf07f03e01c80cf040010407c011d6214107f038418209d04001e40e206f0288107901c20d4068033c18a0af042013b5897442e00fe06082000f20710280104061d58e065d12aa050418208003881b808203e017804401dabcba01100700350182060028013408203000f8044009da8d5e5d008f044018209d03f81c40a804d01f00c004001f0088012aa03901c20d4067831415e0840276b032e87141c80e106782bc09dda8d5e14104001fc0e206403081500a003e01076a3579974ba00c105e0278100061028013408203e0180047f81f00e404001c0082011c6814107203841a80bb04201fc0a004f02080f8023ab8aa8110060813c082011,0xe060c4e0bb40b0d0a32097108d7088b07d7076406ca065a05cd05190465038a031702b102170156010000590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1814 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10477 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000200000000000000080000000000000000000100000000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204004000000000002000101000100022100012002001001180004000000180224101000110020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10478 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10478 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10478 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10478 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10478 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10478 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10478 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10478 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10478 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10478 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10478 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10478 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10478 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10478 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10478 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10478 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10478 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10478 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10478 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10478 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10478 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10478 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10478 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10478 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10478 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10478 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10478 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10478 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 22, refAt (1792+i.val)<10478 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1814) : refAt i<10478 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_25 : i<1600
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
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10478, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1814) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10478, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1814
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd836d80b76019e02dd800780b76185a02dd829380b76074e02dd825680b7603be02dd81b580b76027602dd810480b76039a048a8080c0f0c02030df30080c0efc020302c70080c03640203051f0080c0eec020305050080c087c0203021d0080c08840203097d0080c1a5c020300430080c2824020308f90080c14a4020305910080c078c02030e250080c1fc402030b8f0080c0b74020302df0080c19b402030101069040b1e05f602c783c280b1e195e08f88141c039c0507007b0141c01c4050702fb0141c0eec050700430141c14140507021d0141c28240507026b0141c23e4050702ff0141c033c050706c70141c201c0507000f0141c30b405070b7f0141c0e9c050700130141c11d4050707390141c29f4050700b70141c0cb4050708150141c20ac085d026b8079809ae01ce026b803c809ae00e2026b8061809ae1c4a026b81d3809ae09e2026b8184809ae0616026b8193809ae0a8a026b8191809ae064a099480e4c38140393004300e4c37cc039306ff00e4c0f14039303c100e4c14140393021f00e4c087403930b1300e4c28240393040d00e4c15a403930e1b00e4c24640393028300e4c1d44039303df00e4c0b540393054700e4c154c0393093d00e4c10b40393054b00e4c0f3403930e1f00e4c09ac03930c7300e4c30ac03930b9d00e4c0bbc039302f700e4c0b1c039300d700e4c0424039303a500e4c10d4039306cd00e4c020c03930cbb00e4c1504039308f900e4c2404039303bf00e4c0ffc0393069500e4c225c0393069d00e4c0f0c0393055f00e4c18c40393064d00e4c0f8c039305cf00e4c30fc03930b8700e4c17bc039303f700e4c2f9c039301d702dc40426081a010982b4804260ea20109806b804260a0a010981ef804260a8e01098216804261c3e0109802180426043a0109858980426153e0109850480426021201c981e180726077e01c9829080726077601c982938072611f201c9862c80726112e01c9838e807260d3a01c983f2807260d5a01c9861f807260392031f806e80c7e01ca031f830080c7e0bfa031f857880c7e0cf2031f85c382eca039303bf00e4c0eec039300d700e4c151c0393042d00e4c0b540393093d00e4c14140393021d00e4c2c4c039304bd00e4c12ec03930d3100e4c1b8403930af100e4c0c7c0393032100e4c2e1c03930be700e4c2ecc03930c8b028f40426081a010982b4804260ea20109806b804260a0a010981ef804260a8e01098216804261c3e010983e080426103601098021804260dfe010981e2804260782010981de80426043e0109810e804261626010981e3804260c620109831e804260caa01098328804260afe010981f3804260a82010984c5804260652010980848072601d201c9830e80726098201c984768072607c201c9810a807260abe01c981bd8072603920411856081046128a0d8c8194c1414065305470194c10b4065306510194c195406530e1f0194c010c065306ff0194c0f14065303c10194c087406530a090194c12f406530de30194c1eb4065309010194c225c0abd02c7817780b1e0a0a02c781ef80b1e0a8e02c7821680b1e1c3e02c7848c80b1e178202c7849680b1e086a02c783f280b1e0c2a02c7865d80aa204d70df30135c141404d703df0135c151c04d7042d0135c387c04d700430135c087c04d7021d0135c039c04d701050135c18b404d706150135c12f404d7026b0163c0b1c065300830194c1bdc065305410194c156c0653031f026140b1e0a8e02c7820680b1e141202c786f980b1e0a0a02c7810e80b1e085a02c7870f80b1e008602c7807380b1e0c5a02c7830a80b1e1c5202c781fa80b1e012a02c7803e80b1e00e202c782a580b1e0f8202c782a980b1e162602c7816380ca60786032981df80ca607760329869880ca60d2a0329844b80ca615e60329857880ca60bfa032982ae80ca61ba20329870180ca611de032983d580ca60a460329805680ca6148a0329860281a5a058f00e70163c10b4058f0e1f0163c12ec058f021d0163c18b4058f01050163c01c4058f03c70163c18f4058f06510163c15fc058f05970163c153c058f07870163c182c058f04c10163c00540fa1026b8073809ae0a0a026b81ef809ae0a8e026b8216809ae1c3e026b8021809ae043a026b8316809ae0c2a026b825d809ae00ee026b8038809ae0dfe026b81e2809ae0782026b8589809ae1412026b84be809ae07e2026b85e0809ae04d602c7814580b1e12ce02c7836680b1e0c0602c7806780b1e12020e0e8141c386c050709190141c3814050700430141c37cc050706ff0141c0f14050705050141c087405070b130141c2824050702fb0141c301c050700710141c01f4050700e70141c0414050704110141c10b40507059f0141c19f4050705470141c0f54050702830163c3854058f062d0163c33ec058f0cb90163c1a54058f089d0163c21cc058f05750163c0ca4058f09730163c34a4058f04bd0163c0ff4058f03bf0163c0304058f03c30163c2eec058f0d0f0163c2bbc058f0c130163c296c058f0c05034b40a0e085a028382a380a0e07aa0283802180a0e12320283817d80a0e180e0283808280a0e01fa0283807980a0e01ce0283828280a0e043e0283810e80a0e1626028380fa80a0e01360283805080a0e013e0283805180a0e12fa0283849280a0e0b1e028381d680a0e02e20283812f80a0e050602c781bc80b1e1c3202c784a280b1e0c5602c78163817e6066605f982fc81bee10f606fb82d081bea08230e050208c010c08230e1b0208c2464082302fb0208c301c082301050208c039c082300810208c01f40823040d0208c37cc082305050208c087c0823021d0208c2c4c08230a9f0208c282408230e1f0208c388408230e230208c0f0c082303bf0208c0eec082306950208c0de408230e270208c104413cb078504f2c27941c5704bd0715c20b41c5708f90715c149c1c57020d0715c03041c5700b70715c079c1c57040f0715c32bc1c57075d0715c2f041c570af30715c2bc41c55) (ReplayFast.packedGroup 3 0x4d822780136170a08f88024c0f0c009303bf0024c0eec00930df30024c14140093021f0024c0874009302210024c25f4009306970024c2c4c009306950024c010c009302fb0024c0404009304330024c2e8c009305230024c0bb4009302f10024c0bfc009308f90024c14a4009301e30024c030c009307f10024c147c009300170024c1e8c0093069d0024c30fc009305ef0024c1484009306250024c075c009306e50024c01340091010181e180406077e010181dd804061be60101828280406043e0101810e804060442010184be804060d2e01018021804061412010180388040600ee0101803c8040600f60101807380406058e010181418040607aa0101806c804060a3e0101808080b7605fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3806c8034e01a600ff8448803fe05c200ff8171803fe05ca00ff8173803fe01fe0101817f830b201ff03c3007fc147c01ff03bf007fc141401ff021f007fc14a401ff0cd9007fc164401ff07f1007fc214c01ff0b8f007fc23a401ff0523007fc013c01ff065b007fc03fc0cb9004d8038801360776004d828280136043a004d85048013616fe) (ReplayFast.packedGroup 0 0xd381e18034e077e00d381dd8034e11e600d385508034e1be6))))
def a0 : List (Nat × Nat) := [(36,0xcb80fe072035019e0c904202000f207103201500a004d02080f8022004), (38,0x2fc15502820c1028013408203e018007c022004), (105,0x3b51970aaa13a09b04b01f00e406782100fe07103781a80c804d02080f8022004), (132,0x35783f81f00ce06082000f0071027813008203e01b00a0030011), (228,0x35783f81f00e4040010407c011), (309,0x1da8ba014104001e40e206f03201500a004d02280e0060029010007c022004), (355,0x17e02e00c104001e40e206e028013408203e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10181df8040610ea010181e18040612b2010183828040610b201018328804060afe0101813d804060bae0101822781b1a01930df30064c032411f100d380738034e018600d381d38034e064e00d382ad8034e064600d38192826520193020f0064c039c01930df30064c14140193021d0064c010c0193062d0064c087c019302210064c26640193097d0064c2534019303d50064c151c0193042d0064c018c019301ef0064c1bfc019303c50064c0f0401930a090064c0efc019308750064c0f0c01930b890064c2564019307050064c214c019308590064c18f4019306510064c15fc019308930064c09f40193026b028d4021e1be6008782828021e043e0087810e8021e0442008784cc8021e12fa008782a38021e085a008786b18021e03ea0087804f8021e0146008785838021e15e6008785788021e07ea008781e18021e1c2e06a68024c3814009300430024c37cc009306ff0024c0f14009303c10024c0ef4009305050024c2c4c00930a9f0024c0724009303cb0024c198c009305330024c0f1c009303c30024c0efc009303bb0024c1a54009300490043c2464010f05250043c034c010f00d70043c021c01930c070064c30ac01930b9d0064c0bac019302ef0064c0bdc0193071d0064c1a7401930b870064c1484019305270064c23e401930bb30064c30fc01930be90064c1f9401930cc70064c147c019305230064c19e4019306350064c1edc0193003f0064c076c1a01008782928021e01ae008785898021e0796008781e38021e0786008781df8021e07760087834a8021e1be6008782828021e12ee008782998021e0a62008780218021e043a008785048021e016a008780738021e0b160087825e8021e01b2008780808021e11f20087820e8021e0192008782be8021e0c16008783c38021e010e014f83fc8053e0036014f82dd8053e0a3e014f8602813fa02030df30080c010c020305050080c25dc020305250080c039c020300d90080c0f7c020303cb0080c0f1c020303c30080c0efc020303bb0080c01c402030e010080c23cc02030aa10080c12f40203007d0080c2c4c020306950080c14cc020306630080c18cc020305310080c087c0203021d0080c2824020301e30080c0bdc02030d030080c33f4020300b90080c37640203057d0080c224402030c830080c023c020308110080c0a5402030ad30080c1fe4096100d981e580366078e00d981e180366077e00d98282803660f0a00d9839e823e201a701c90069c012401a705250069c246401a703cb0069c0f1c01a703c30069c0efc01a703bb0069c37cc01a705050069c198c01a706f10069c14cc01a706330069c381401a700430069c2c4c01a700d3006cc301c01b30c2b006cc0bec01b302f5006cc2e1c01b30751006cc2aac01b302bb006cc2f9c01b30569006cc157c01b30e01006cc0094161500d380e48034e009200d382928034e079600d381e38034e078600d381df8034e077600d386f98034e0a0a00d387028034e12ee00d380218034e00e200d380738034e1c0200d385558034e01a600d9839e803660f0a08f88069c381401a700430069c37cc01a705050069c072401a709770069c012401a705250069c039c01a703cb0069c0f1c01a703c30069c0efc01a703bb0069c01c401a70e010069c2aac01a70aed0069c23cc01a70aa10069c2b7c01a7007b0069c01e401a703d50069c246401a70b130069c1a5401a705330069c198c01a706330069c14c401a7021d0069c358c01a70a090069c083c01a707c70069c1f1401a708910069c0b8401a702e50069c2f5401a705270069c23e401a70c490069c30b401a704c90069c1fe401a702970069c15f401a701d10069c356c01a706170069c065c0d55004980e4801260796004981e3801261be600498282801261c0a004984bb801260a660049833180126043e0049810e801260442004984cc801260afa0049806980126009200d9806c8040601fe0101817f80406195e01018177832ea01ff03c3007fc0efc01ff03bb007fc37cc01ff0505007fc087c01ff021d007fc088401ff097d007fc1a5c01ff0b13007fc1a5401ff0043007fc23e401ff00ff0080c078c020302f70080c005c02030ba30080c0bf4020305230080c012c02030b9505c14012e03d2004b817b8012e03c6004b82828012e043a004b80178012e007a004b8025804061a86010181b180406029e010181ae8285201b303c3006cc0efc01b303bb006cc37cc01b30505006cc087c01b3021d006cc088401b3097d006cc1a5c01b30043006cc083c01b300d90080c147c020307050080c03fc020302ff0080c2e8402030c070080c1484020302f70080c1d640a4d00ff81e1803fe0a3e00ff86f9803fe0a0a00ff810f803fe19b200ff82c8803fe171e0ba28024c034c00930e050024c37cc009305050024c0724009305310024c18cc009306570024c198c009305330024c25dc009303cb0024c0f1c0093021f0024c0874009302210024c26640093057d0024c147400930049007fc0f0c01ff03bf007fc0eec01ff097d007fc1a5c01ff0b13007fc1a5401ff0379007fc14bc01ff0043007fc282401ff0751007fc2aac01ff044f007fc03fc020308310080c383402030df70080c147c020302d10080c183402030bc50080c321411f100ff82b4803fe1be600ff86d5803fe16c600ff8310803fe004a098c8069c381401a70df30069c141401a701c90069c14c401a706330069c195c01a706630069c14cc01a709770069c0f2c01a703c70069c087c01a7021d0069c088401a709990069c15f401a7051d0069c012401a703df0069c0f0c01a703bf0069c0eec01a7097d0069c1a5c01a70b130069c1a5401a700430069c2a7c01a70a090069c01c401a7007b0069c01fc01a700810069c039c01a7004d0069c2aac01a705750069c034c01ff04bb007fc033c01ff008f007fc23e401ff04b1007fc12b401ff01e3007fc074c01ff0017007fc073401ff09cb007fc147c01ff045b007fc320c01ff0823007fc05e410b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe70064c151c0193042d0064c010c019305050064c087c0193021d0064c0884019309990064c021c0193062d0064c0324020304bd0080c12ec020307850080c02dc020305430080c1b84020300c70080c23e40203057f0080c0f0c077d00c98073803261be600c9828280326043a00c9802180326129a00c981ea80326081a00c98043803260c5a00c9810f80326044200c984cc8032612fa00c98038803260a8e00c982168032603de00c9850480326041e00c983098032601a600c9806480406020201c981dd807260a4e01c9844b807260d2e01c980a780726078601c983538072612b201c9838282162029f065100a7c15fc029f044f036340406041e010181ea804060a8e010182168040603de) (ReplayFast.packedGroup 2 0xd381ea8034e1ac600d382828034e008600d380738034e0a8e00d382168034e1c3a00d381e18034e077e00d381dd8034e112e00d3810e8034e1c3e00d383168034e00e200d385048034e0c2200d380698040612fa0101837180406051a010185e08040611f20101822781b1a01930df30064c2534019303d50064c0b540193093d0064c10340193))))
def a1 : List (Nat × Nat) := [(36,0x3f81f00e4040010407c011), (37,0x31a04441a80c105d81b808203e01800bc05200e), (67,0x76a376839019e071028810407e011), (100,0x1abc2820fe072033c100079038810407e011), (105,0x35785041fc0ce06082000fc07903881bc082011), (108,0x1ab82e00c104001e40e206e028013c082030), (127,0x19702800f8072035019e08404001c40dc05002080f8058011), (167,0x3581974aa81c50880140090030016808003e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d011cc10b404730063011cc018404730043011cc14140473021d011cc2824047301c9011cc256404730c05011cc27d4047309f7011cc0fd404730abb011cc083c047300a7011cc1e14047300eb06e740726078601c98589807260d2a01c980f7807260a0a01c98514807260c4e01c9865580726189e01c981b182902020303c30080c2534020303d50080c151c0203042d0080c14140203097d0080c0a340203095b03534034e07aa00d382a38034e085a00d380218034e1ac600d385048034e078e00d3870e8034e07e200d3806e81b4a010f05050043c2534010f03d50043c151c010f042d0043c387c010f040d0043c010c010f06ff0043c0f14010f03c10043c0ef4010f0d630043c2c4c010f0a090043c0efc010f03c30043c0f1c010f06310043c1944010f0e1d0043c0fc4010f00dd0043c03ac010f0b2b0043c0fd4010f00870069c0fec01a709010069c0ddc01a706d30069c363401a700cb0069c2b4401a70de50069c378401a70ac50069c190401a703ff0069c0fdc01a70c3f04bf4032e085a00cb82828032e077e00cb81e18032e0c6200cb86648032e10fe00cb862782eda010f05050043c151c010f042d0043c1944010f021d0043c2c4c010f0a090043c1a54010f08970043c157c010f055d0043c3744010f0d890043c0744010f01cd0043c1a74010f06ab0043c06341131002382068008e1be6002384a68008e07aa002382a38008e03de002380218008e0a0a0023810f8008e043a002385898008e1412002381108008e010e002384be8008e1332002380658008e03ce002380698008e07760023834a8008e112e0023834b8008e01b2002381e18008e1166002383548008e0d4e002381ae8008e1046002385c48008e12b2002383828008e10ae002380b28008e02ce0023861d8008e0a4e0023863e8008e1156002380618008e05d20023834e8008e07ea002383d18008e00460cb2806cc151c01b3042d006cc195401b30651006cc15fc01b3014f006cc113c01b3000f006cc033c01b30037006cc037401b30c85006cc11d401b303a7006cc0cb401b3031d02ad4034e019600d380f38034e1be600d382828034e043e00d3810e8034e044200d384cc8034e12fa00d382068034e129a00d381ea8034e0a8e00d382168034e00c200d380f78034e008600d3837f8034e078a00d381e08034e162600d385048034e077e00d381e18034e0c6200d383268034e0c7a00d3832a8034e0ca200d382bf8034e001e00d385818034e07fa00d385c48034e1c1600d386188034e02ca00d381fa8034e1a3e00d383f48034e0d2a00d3844b8034e00b200d3802e8034e089e00d381fb8034e07fe00d385a28034e18fa069c8065c37cc019705050065c087c0197021d0065c08840197097d0065c2534019703d50065c151c0197042d0065c034c019703bb0065c23e4019705290065c1a5c019700c30065c032c01b303c3006cc256c0d4d00cb86f98032e06ee00cb82828032e043e00cb810e8032e044200cb84be8032e0d2e00cb84a68032e07aa00cb844b8032e162600cb834a8032e133200cb82068032e010e00cb82b48032e103600cb82a38032e085a00cb81e68032e03de00cb80218032e141200cb83188032e0c9a00cb831e8032e0ca200cb82bf8032e07c600cb84298032e089e00cb80f98032e020200cb830c8032e0c3600cb85a68032e01ba00cb81b18032e148200cb85a28032e074e00cb86678032e019603b68069c37cc01a705050069c087c01a7021d0069c088401a709990069c25f401a7094d0069c0f5401a7040d0069c021c01a705470069c152c01a705530069c10b401a701ef0069c010c01a706ff0069c0f1401a703c10069c0ef401a70a090069c0efc01a703c30069c18c401a7064d0069c194401a7057f0069c034c01b300d900e4c1e14039300dd00e4c0404039303fb00e4c214c0393061900e4c186c03930bf900e4c0ff403930c3f00e4c017c03930af500e4c2ce40471010185898040614120101844b80406123e0101822782e1201b30505006cc253401b303d5006cc151c01b3042d006cc0efc01b303c3006cc193401b30631006cc07bc01b306ff006cc0f1401b303c1006cc2c4c01b30901006cc247c01b30059006cc017c01b303f7006cc0ff401b307f1006cc30c4053500d386f98034e0a0a00d3810f8034e043a00d381108034e133200d384a68034e07aa00d382a38034e085a00d381df8034e078600d382bf8034e0ca200d3832a8034e0c7a00d383268034e0c6200d384be8034e03de00d380218034e0dfe00d381e28034e162600d385048034e0c2600d3843a8034e171200d387058034e10a600d380b28034e112600d3812b8034e0e3e00d3813e8034e089e00d3802c8034e00ba00d385a28034e054e00d381528034e18fa069c8064c37cc019300490064c2534019303d50064c151c0193042d0064c0184019301ef0064c3814019300430064c14140193021d0064c358c01930b130064c2824019300710064c01e40193007b0064c039c019300c90069c0f2c01a705310069c18cc01a705330069c25dc01a703c70069c0f0c01a703bf0069c0eec01a700d3006cc149401b30e01006cc2b7c01b30aa1006cc23cc01b30aab006cc2bb401b300d90080c083c020307c70080c1f14020308910080c0b8402030bd50080c0a4c020308f90080c3124020308590080c30b4020307f90080c2e1c0203061702be4034e162600d381e58034e078e00d381e18034e077e00d381dd8034e0d2a00d382828034e0a6600d383318034e00c200d380f78034e043e00d3810e8034e044200d3848f8034e106600d384cc8034e0d4e00d382be8034e17b200d384ad8034e0db605268064c039c01930df30064c01240193094d0064c0f54019305470064c10b4019302d50064c3814019300430064c141401930d630064c10340193093d0064c15a4019307510064c032401a70e1f0069c387401a703c30069c0efc01a700d30080c12f4020304bb0080c1e14020300b70080c1b8411f1) (ReplayFast.packedGroup 3 0xe9806e8374a01a705050069c253401a703d50069c151c01a7042d0069c387c01a7040d0069c010c01a706ff0069c0f1401a703c10069c0ef401a70d630069c2c4c01a70a090069c0efc01a703c30069c0f1c01a7072f0069c18f401a706550069c194401a70e1d0069c0fc401a700dd0069c03a401a700eb0069c2cac01a70dd30069c0fd401a70d8d0069c0de401a700cb0069c2b1401a70ad10069c240c01a707f30069c23b40afd008786f98021e0a0a008784a68021e07aa008782a38021e085a008780118021e1c3e008780438034e077600d3847c8034e0a5200d3844b8034e01a6010181e18040602020239811c809ae0d2e026b84ad81a9a04730df3011cc0ddc04730b13011cc1a540473))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ef0080c28240203097d0080c24dc020306e30080c0a3402030bc10080c27cc020308b30080c1aa4020306a70080c01640203005d0080c113c02030c8f0080c033c0203035d0080c334c02030a2b0080c1f24020305270080c1c0c0203034703ac403a607aa00e982a3803a6085a00e98021803a61ac600e98504803a6078e00e9870e803a607e2) (ReplayFast.packedGroup 1 0x80c0f0c02030b130080c0eec020306950080c14140203094d0080c0f54020305470080c10b402030e1f0080c01840203))))
def a2 : List (Nat × Nat) := [(17,0xd5e0fe072033c100079038810407e011), (67,0x1abc2800fe07202000f207102080fc058011), (100,0x5041fc0f80720200082011), (101,0x7022fc83841820bc04f827408203f), (105,0x35797e41fc0ce06082000f207102080fc05a011), (108,0xed46af32e955038a0800388140090030016808003e011), (116,0x6af32e955038a0fe06702000fc079038810405a011), (128,0x65c2fc15501fc0ce06082000e204e02080fc05a011), (228,0x6b032e17401820bc057027c08203f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298072800a60052022581ff808961a8a022583de812da04470df30111c14140447021d0111c31b4044708290111c0bec044703bf0111c087c044702210111c22bc0447097d0111c2094044706ff0111c0f14044703c10111c0ef404470b130111c177c044700170111c088c044b09910112c335c044b03d30112c2e8c044b01550112c0564044b08c90112c01f4044b00b50112c0fdc044b03ff0112c2cb4044b05bd06734088e013e022382068088e0dfe022381e28088e0782022381de8088e1626022383e08088e1b1a022382208088e166e0223806e81e1201bf02fb006fc0efc01bf0087006fc37cc01bf0505006fc087c01bf021d006fc088401bf08af006fc008c01bf0825006fc1bfc01bf03c5006fc358c01bf0b13006fc282401bf0695006fc037c0447042d0111c2274044705470111c0384044708290111c264404470ba30111c01c40447007d0111c039c044700e90111c25cc044703fd0111c057404470cd700d1c085c1a8100e98282803a603ea00e984ba803a602520a468070c2c4c01c306950070c141401c3021f0070c087401c302210070c22bc01c309990070c25f401c30aef0070c2d9401c301a30070c04a40cfd00df86f98037e0a0a00df810f8037e043a00df81108037e12fa00df834b8037e162600df834a8037e05f600df81df8037e010e00df84578037e133200df80118037e104a00df837f8037e078a00df85048037e079a00df83188037e0c9a00df832a8037e0ca200df82bf8037e07c600df84148037e013e00df805c8037e018a00df84c88037e174600df80388037e00e600df805a8037e01ce00df87088037e0f9e00df80648037e14fa00df84168037e01a600df82e88037e0ca600df83488037e082e00df81dc8037e07fa00df83838037e19d600df80ae8037e11a200df869a8088a01a7053d031140326089e0b628062c2c4c018b06950062c0de4018b05050062c22bc018b097d0062c1034018b05470062c381c07e900b98094802e6038a0c368043c37cc010f05050043c087c010f021d0043c0884010f08af0043c2664010f00230043c2094010f040d0043c15a4010f0d630043c2c4c010f0a090043c1694010f06cf0043c1f4c010f074b0043c18c4010f064d0043c18f4010f06510043c15fc010f02fb0043c20a4010f0087005cc0efc017303bb005cc14a401730695005cc29a401730c79005cc0124017308d1005cc113c01730c07005cc147c01730dfb005cc0bf4017301c1005cc2294017308c9005cc358401730dfd005cc0ae401730b57005cc00940f5d008780118021e1052008782068021e0ad2008786b18021e0e960087817d8021e0d9e008782a58021e0fa6008786f98021e0a0a0087810f8021e043a008781108021e115e008784be8021e104a0087837f8021e078a008781e08021e077a0087854f8021e1412008784c88021e180e008780388021e00ee0087803f8021e0092008781fd8021e11a2008785868021e1bf6008780e08021e114a008784648021e1ac2008781fb8021e07ea008786fa8021e1bf2008786148021e0a7605108024c358c009307d30024c1b3c009305050024c087c0093021d0024c0884009308af0024c2c4c00930a090024c1a5400930a690024c31e40093044f0024c2cc4009308c906fd4008e1be6002382828008e1c0a002380248008e129a002380308008e00c6002381ea8008e0a8e002382168008e0046008781e58021e078e008781e18021e077e008781dd8021e010e00b980f3802e6047200b9805c803160a4a00c5806280326155600c9870080326005e00c9801b8032618a600c9836d815f2018b00b90062c1494018b02e90062c2c4c018b03cb0062c0f1c018b03c30062c0efc018b03bb0062c1a54018b00630062c0184018b00430062c1414018b0a090062c030c018b0c6f0062c15f4018b052b0062c1e2c018b09af0062c1a74018b07f90062c17ac17fd00b98589802e6079600b981e3802e6078600b981df802e6077600b9834a802e60a0a00b98299802e60cc600b98030802e603de00b9810f802e6043a00b98504802e6044200b98419802e6133200b98459802e60d5200b982be802e6187e00b9830781a72010f00230043c0f2c010f03c70043c0f0c010f03bf0043c0eec010f0df30043c1414010f0e050043c25dc010f05330043c198c010f00490043c2534010f00430043c23e4010f05290043c021c01730525005cc034c01730751005cc2aac01730e01005cc0374017300c9005cc0314017300b9006fc15f401bf06f703e14034e1be600d382828034e0cc600d382998034e079600d381e38034e078600d381df8034e0a5200d380438034e0a4a00d3847c8034e162600d381dd8034e0d2a00d384bb8034e129a00d380218034e141200d380618034e019200d3806f8034e01ba00d380708034e1c0200d385ea8034e0d2200d381dc8034e0e0e00d386018034e044a00d3838e8034e170e00d385ff8034e18fa00d3848d81aa2019303c30064c0efc019305290064c0eec0193094d0064c0f54019305470064c10b4019305050064c0874019304bd0064c083c019307c70064c256c019309f7034b4021e1626008781df8021e07760087834a8021e03de008784198021e10a606a68011c032400470df30011c01240047094d0011c0f54004705470011c10b4004700630011c018400470e050011c010c004705050011c28240047040d0011c15a4004707510011c008c010f0e1f0043c021c01a701e70069c034c01d303bb0074c225c01d300e90135c040404d702390135c17fc04d700c30135c181404d700dd0135c15ec0979023981e1808e61626023981dd808e60d2a023980f7808e60a4e0239811c809ae03ba026b802c809ae00be026b802e809ae1166026b8354809ae0d4e026b81ae809ae1766026b84ac809ae1456026b83e4809ae068e0702811cc2c4c04730695011cc0de404730505011cc2a7c04730697011cc1c6c047301c9011cc1ab404730959011cc1c4c04730bb9011cc246c1459) (ReplayFast.packedGroup 3 0x2190013c1bfc004f03c50013c0f04004f03bd0013c2824004f03cd0013c18c4004f064d0013c1954004f06510013c15fc004f03e30013c20a4004f08d10013c027c004f0c6d0013c0ff4004f02230013c02e4004f00290013c2644004f0cd70013c244c004f0ba30013c0564004f03f70013c01c4004f00790013c01f4004f007f0013c03cc004f03ff0013c337c004f05610013c2f54004f00270112c281c044b02db0112c075c044b07070112c1a3c044b0cbf0112c17bc07d90029804f800a60186002981df800a60a0a00298457800a612fa00298206800a60dfe002981e2800a60782002981de800a60a8e002982a9800a60f82002982a5800a608820029857a800a60f0a002982e3800a60f72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2982a3800a61be600298282800a6043e0029810e800a6044200298457800a61332002984be800a60dfe002981e2800a612ae00298577800a611a200298636800a607fa002981e9800a616c2002984648163a004f0df30013c1f94004f03770013c0bec004f03bf0013c1414004f021f0013c0874004f02210013c22bc004f09990013c2094004f) (ReplayFast.packedGroup 0 0xa6085a))))
def a3 : List (Nat × Nat) := [(17,0x1fc0f80720200082011), (19,0x3581abccba5f92e883fc1c80cf05682000f207102080f8052011), (20,0x1ac4cba5f907f83901aa0cf05682000f207102080f8052011), (36,0x35797402820ff07c035019e0c104201c00a804d02080f8022004), (67,0x1abccba0f8072033c10007002080f8058011), (92,0x3fc1c20d4067832418209d), (98,0x76a3579974ba00e006082000a004e026810407c011), (100,0x5d02aa04401c00d4060814009a041018007c022004), (105,0x1c08d5e16004001e40c205a028011404001f), (111,0x6af32e97e4ba00f8072033c10007902080f8058011), (112,0xd6265d2e803fc1aa0cf0608200082011), (116,0x6b132e85041fe0d406082740f20710288138082011), (209,0x35885041e00e404001f40f20710280114082030), (284,0x3581970bf00c1056010407e028)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5070112c115c044b0af10112c0b04044b01290523403be05ee00ef86f9803be0a0a00ef810f803be043a00ef8110803be12fa00ef81df803be077600ef834b803be115e00ef8412803be162600ef8504803be11a200ef828f803be002e00ef844d803be11de00ef8383803be169e00ef8003803be0a6e00ef820b8158a01bf021f006fc10b401bf03f5006fc2bc401bf0129006fc07141a1100bb817b802ee1be600bb8282802ee043e00bb810e802ee044200bb84be802ee077e00bb81dd802ee0d2e00bb8457802ee162600bb84ab802ee02e200bb80b7802ee11a200bb8643802ee0a3e00bb800b802ee010e00bb8320802ee0f4600bb8038802ee05e20c068043c1414010f021f0043c358c010f0a9f0043c07d4010f08d70228400a61be6002981bb800a605ee00298282800a6043e0029810e800a60442002984be800a60786002981df800a607760029834b800a6115e00298011800a6104a00298206800a60432002986b1800a60fa600298534800a60052008780628021e180e0087805d8021e010e00df836680132010f00710043c37cc010f05050043c087c010f021d0043c0884010f097d0043c0efc010f03bb0043c1a5c010f08af0043c2664010f0d630043c2884010f0087006fc234401bf08a9006fc147c01bf001705c140316162600c581e180316077e00c581dd803160d2a00c582828031605fa00c581808031612260522805dc07d401770d63005dc29a4017707d3005dc1b3c01770df3005dc14140177021f005dc087401770221005dc25f401770697005dc2c4c01770695005dc22bc0177040d005dc008c01770a09005dc021c017706cd005dc020c0177008d005dc022c0177044f005dc2cc4017708c906564021e00e2008784148021e1ac6008783678021e05ee008786f98021e0a0a0087810f8021e043a008781108021e12fa0087834b8021e16260087834a8021e115e008784cc8021e104a0087810c8021e1412008785108021e169e008784368021e000e008780e98021e11de00878043802ee07ea00bb8094802ee038a0d088043c01e4010f09650043c03cc010f00730043c029c010f06750043c16ac010f04fd0043c1e24010f04530043c134c010f03130043c0c0c010f00bb0043c03bc09d1002986b1800a60d9e002982a5800a60fa6002982d2800a61be600298282800a6043e0029810e800a60442002984be800a60d2e00298457800a6133200298011800a60dfe002981e2800a60782002981de800a616260029854f800a61412002980fb800a612ae002980b8800a602de00298579800a611a20029846d800a6190e00298586800a6055e002986fd800a6167200298464800a601620b428013c37cc004f05050013c087c004f021d0013c0884004f08af0013c008c004f0d630013c021c004f00270014c0eec005308f90014c14a4005300c50014c0f7c00530c610014403161be600c581bb8031605ee00c580f1803160a0a00c5810f80316043a00c581108031612fa00c581dd803160d2e00c58589803160d2a00c5845780316104a00c5810c80316141200c580628037e085a00df82cf8037e01c200df82a38037e105200df806f8089604460225860380896181e022582198089605da022581788089605e6022584c88089607a6022584708089619ae02258489808961192022585e1808961ac2022580ae8089616ca0225815b808960c4a0225828f8089618be022586a780896005e0b828111c030c044700e70111c1e14044703a70111c18b4044703270111c1054044703230111c0c94132900df82168037e0a8e00df82828037e03ea00df84ba8037e01d200df84a28037e181e03d28062c37cc018b03770062c0bdc018b05050062c087c018b021d0062c0884018b097d0062c0eec018b06970062c2c4c018b06950062c22bc018b09990062c2094018b02190062c0f34018b06310062c1934018b06550062c1944018b057f0062c0f8c018b08290062c00a4018b08d10062c027c018b0c6d0062c02e4018b08e10062c244c018b0d610062c031401bf051f006fc148401bf0017006fc2e0c01bf0071006fc00bc01bf0c07006fc0bc418bd00c5804f8031605ee00c581dd803160dfe00c581e2803160a0a00c5810e80316153e00c5850480316132200c581fb80316174600c580388031600f200c580408031601ce00c5802680316170600c584de80316058e00c58712803160ce200c581958031619ce054a8013c021c004f0df30013c1414004f021f0013c0874004f02210013c22bc004f09990013c25f4004f040d0013c15a4004f081b0013c008c004f06ff0013c0f14004f03c10013c0ef4004f0d630013c009c018b03df0062c3184018b05470062c154c018b07c10062c10b4018b054b0062c1934018b06550062c1944018b057f0062c2c1c018b00290062c0fec018b09010062c2344018b02f70062c0ff4018b04410062c2bd4018b07b90062c2c3c018b03ff0062c039c018b01590062c1c2c018b0c0f0062c070407c100298282800a6043e0029810e800a60442002984cc800a60a8e00298216800a6079a002981f1800a61ac600298583800a60afe00298589800a60d2a0029805c80312004f03bf0013c021c004f0df30013c1414004f021f0013c0874004f02210013c22bc004f00230013c2094004f06ff0013c0f14004f03c10013c358c004f02fb0013c037c004f03fb0013c2404004f00270014c10b4005305470014c00a4044708290111c264404470ba30111c088c044b03fd0112c2c24044b015d0112c068c19ad022380738088e0b3e022382168088e0186022382828088e115e0223810e8088e01b6022380748088e0c5a0223820b81e1201b70505006dc087401b702fb006dc03cc01b7095f006dc039c01b7007d006dc01c401b7042d006dc151c01b7059f006dc22bc01b7097d006dc1bfc01b703c5006dc0f0401b703bd006dc2c4c01b70a09006dc177c01b70979006dc005c01b70973006dc384c01b70975006dc036c044708c90111c1c0407a5) (ReplayFast.packedGroup 3 0x22584be80896077e022581dd808960d2e02258589808960d2a022584578089613320225806f8089615e2022581018089611a2022585c180896002e051e8077c0f0c01df00c30077c02ec01df0df30077c0ddc01df02f70077c2c4c01df03bf0077c0eec01df06950077c141401df021f0077c087401df02210077c266401df08250077c086401df01f50077c027c01df00a30077c037c01df05470077c031401df0ba30077c030c01df00bb0077c0bdc01df0b130077c0efc01df03bb0077c1a5401df0df30077c141401df021f0077c087401df02210077c22bc01df09990077c01c401df00770077c01e401df007d0077c03cc01df0bd50077c13c401df06910077c20b401df03b90077c03bc044b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb0135c0bdc04d70df30135c141404d7021f0135c087404d702210135c25f404d703bf0135c0eec04d706970135c22bc04d7040d0135c01c404d700790135c03cc04d70bd50135c13c404d706910135c20b404d703b90135c088c04d7054b0135c1c1c04d702250135c1b34009902258216808961be60225828280896043e0225810e808960442) (ReplayFast.packedGroup 0 0x135c030c04d7))))
def a4 : List (Nat × Nat) := [(19,0xd5e65d07c039019e08002080f8058011), (20,0x6af32e03e01c80cf05682000f207002080f8052011), (67,0x1fe0d506783040a2041), (93,0x63407f83901aa0cf05682000e206802080f8052011), (98,0x76b32e03b81a80c105e01f808203d), (109,0x3589974ba214107f830413808003c81c40d004e02080f805e011), (111,0x3811bb438a0ff072035019e0c104e8180098048), (119,0xdda65c07f839019e0ad04001e40e205102080f8052011), (273,0x1d58e0614104001e40e20500228104060029), (274,0xe046ed31a04401fe0e406a033c15a0500260104052011), (309,0x1abcc6814107f839019e0ad04001e40e205002080f8052011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27b80e8809ee0d3a027b85a9809ee09ea027b83988197a01df0df30077c0dac01df0b130077c1a5401df02fb0077c2e8c01df00b50077c01f401df00430077c103401df06ff0077c0f1401df05050077c282401df054b0077c2cac01df00ef013dc1c5404f70707013dc071404f703b9013dc1a4404f70811013dc0ff404f7015d013dc04ec0b65026b8318809ae146a026b8216809ae0b3e04128112c37cc044b0b130112c1a54044b03790112c0f1c044b05050112c03fc044b00430112c087c044b021d0112c358c044b097d0112c0fc4044b08a70112c2eec044b042d0112c068c044b01f30112c2d94044b05470112c334407a500ff810f803fe043a00ff80fa803fe013600ff804f803fe014600ff870f803fe125600ff8492803fe0b1e00ff80b883172018f02fb0063c009c018f09190063c008c018f0df30063c1414018f021d0063c358c018f0b130063c2a7c018f0a090063c031c01ff00ff0112c0f0c044b03bf0112c0eec044b0ba70112c23e4044b06950112c29a4044b0c070112c078c044b00710112c089404d705fd0135c157404d70dd10135c2e0c04d701d10135c073404d700070135c272c04d706ab0135c06341131022585d3808961ac6022582d2808960a0a022584be80896178202258144808960d9a004c807fc37cc01ff0023007fc009c01ff00c7007fc0bec01ff0029007fc358c01ff07d3007fc1b3c01ff05a5007fc246401ff040d007fc0f1c01ff03f1007fc09ac01ff0a69007fc03fc044b0ba70112c08940a51026b8282809ae1ac6026b82d2809ae0c9a026b8367809ae05f6026b837f809ae078a026b81e0809ae043e026b810e809ae1626026b8504809ae1596026b81fd809ae1202026b8603809ae06ee026b8038809ae016a026b8369809ae1656026b83a3809ae0e8a026b841c809ae04d6027b80f9809ee199e027b86fd809ee03a6027b800c809ee12ba07488135c358c04d70b130135c1d1c04d703c70135c169404d706ff0135c0f1404d703c10135c0ef404d705050135c282404d7057f0135c0f9c04d70c150135c280c0e3100ff8013803fe1ac600ff82d2803fe078e00ff81f8803fe1be600ff8014803fe123200ff837f803fe078a00ff81e0803fe0a0a00ff8504803fe14d200ff807f809ae04d6027b814c809ee0d66027b8369809ee00e20c068135c246404d70d630135c169404d703c70135c0fc404d700ff0135c37cc04d705050135c194404d70a690135c157c04d70b130135c1a5404d703bf0135c18f404d7064d0135c1b3c04d7040d0135c008c04d706ff0135c0f1404d703c10135c087c04d70a9f0135c089404d701eb0135c2ea404d70bf50135c20dc04d7015d0135c2e4404d70be50135c34d404d7066b0135c287c04d703f50135c071404d708390135c316c04d70abd0135c2e4c07fd02258282808960ca2022582af8089616260225834a80896043a0225850480896180e022586e58089600e2022581fa808961b12022586e880896122e0225834e80896039a0225835580896031a0898807fc358c01ff0a69007fc2c4c01ff0695007fc37cc01ff0505007fc169401ff064d007fc1b3c01ff040d007fc008c01ff021f007fc0dac01ff00ef007fc07ac01ff0ba9007fc20dc01ff0c49007fc057401ff0d35007fc287c01ff03f5007fc07140b6500ef86f9803be06d600ef8282803be0ca200ef82af803be162600ef834a803be06f200ef8326803be043e00ef810e803be141200ef8603803be1b9600ef8038803be07ea00ef86c4803be0aba00ef86e8803be025200ef834e803be03a200ef80e6803be0e6200ef827a81cb2018f02fb0063c00a4018f0d630063c1694018f09190063c1414018f021d0063c2c4c018f0a9f0063c07d4018f00bb0063c0f0c018f03bf0063c0eec018f0ba70063c23e4018f06950063c301c018f092f0063c0314018f0bc10063c0b14018f01f30063c31540fc100c580fa803161ac600c582d2803160a0a00c5854f80316184600c580948031618aa00c5844380316032e09f8805dc0f1c017707df01f8400a61ac6002982d2800a6123200298282800a6043e0029810e800a61626002984e0800a60c62002980b8800a602de002984cf800a6078600298444800a613f20029846d800a60fca002981df800a60abe00298293800a60776002985d3800a6169200298643800a6180e002986828266a004f040d0013c15a4004f081b0013c008c004f0df30013c1414004f021f0013c0874004f0d630013c2c4c004f02210013c25f4004f09990013c22bc004f00270014c0f0c005303bf0014c0eec005308f90014c14a4005306950014c1a5c005302f70014c00a40177074b005dc0f7c01770547005dc1f0401770897005dc02ec018b08290062c02fc018b00c50063c1b34018f004d0063c301c018f0c0f0063c0bf4018f03e10063c22940a4500c586f9803160a0a00c5801180316043e00c5810e80316044200c584cc80316162600c581e180316077e00c581dd803160d2a00c5805f80316085a00c582948031611f200c584578031615e200c581128031611a200c580388031601ba00c5828f8031601fe00c5831681102017f009f005fc028c01bd00bb81ef802ee0a8e00bb8216802ee0ad200bb86b1802ee0e9600bb81df802ee077600bb86f9802ee0a0a00bb810f802ee043a00bb8110802ee115e00bb84cc802ee004600bb8589802ee141200bb84ab802ee02e200bb80b7802ee010e00bb805d802fe15e600bf8468802fe190e00bf805f803160dda00c581588031619fe00c5822080316018e00c5806e812ea00530df30014c0ddc005302f70014c14140053021f0014c0874005302210014c25f4005303c30014c0efc005303bb0014c1a5c005308af0014c008c005308250014c1034005302190014c00a4018b00c30062c02ec018b00ef0062c09ac018b0c070062c10cc018b00c5013dc148c04f707c1013dc264c04f70911013dc071404f7051f013dc005c04f70b83013dc037404f7004b013dc18b40881) (ReplayFast.packedGroup 3 0xa7d013dc20b404f70505013dc193404f70b13013dc1a5404f700e7013dc02d404f70043013dc1bfc04f703c5013dc282404f7069f013dc2e0404f70b2b013dc1a5c04f70d2f013dc2e2c07f9018d8589806360d2a018d828280636043a018d8504806360bfa018d86e8806361b12018d848b80636039a018d834e8063616a6018d835580636031a08988077c010c01df02fb0077c2e8c01df00e70077c2bb401df0df30077c141401df021d0077c18b401df00710077c1bfc01df03c50077c0f0401df0a090077c146c01df00ef013dc09ec04fb0a7d013ec213404fb082d013ec1bdc04fb0d3d02bf409ee1626027b834a809ee06f2027b8282809ee043a027b8504809ee0bfa027b82ae809ee1b12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef8316803be01a200ef82ad803be0ca200ef8040803be00fa00ef8038803be0dfe00ef8077809ee0fca027b80c6809ee1542027b853e809ee11e6027b813d809f604fa083e8068c0344050706f70141c1fb40afd027d841c809f6043e027d8408809f60522027d841b809f602ba027d85c8809f60272027d84f5809f619ae027d844281b6204f7) (ReplayFast.packedGroup 1 0x3be077e00ef8021803be05f600ef85d1803be01ce00ef8576803be1be600ef8282803be043a))))
def a5 : List (Nat × Nat) := [(19,0x6af07c039019e08002080f8058011), (20,0x1aa0ce06082000e004101f00e0058011), (93,0x1ac0cba1c507803380a2011), (95,0x70237687141fe0e406a033c18209d0388144090011), (98,0xff06a030413a070028813c082011), (99,0xd5e0f807202000f207002080f8058011), (104,0xd6065d0e285c010007903881ac09e030), (119,0x1ac0d5e65d2fc97401fe0e406a02000f2071028013c08203e01e00b0050011), (127,0x7141fe0ce06081c40a2011), (198,0x6b032e9740aa811006a030415a0500278104060011), (274,0x32e97402820ff07203381000790388138082011), (309,0xcba1c50b803e01aa080038819009e030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f30024c333c009301d30024c006c00930a830024c212c0e2d003386b1800ce0b4a00338282800ce0c620033841c800ce038a00338589800ce0e8e00338094800ce06f20033817d800ce043e0033810e800ce1412003382bf800ce0d46003380cb800ce0b6e00338443800ce03f6003380bd800ce120a003382d8800ce0932003382ec800ce07da003380ea800ce09aa06448013c01c4004f0d630013c1f4c004f05a50013c0104004f040d0013c1414004f021d0013c2c4c004f0a090013c1a54004f0a690013c009c006705550019c180400670dd50019c26b40067099b0019c031400670b7f0019c1ec4006705810019c2e1c12b9002786b18009e0d9e002782d28009e0082002782828009e043a002785048009e12fa002785e08009e05120027801982dfa001700150005c0104001702ff0005c1034001705690005c358c0017074b0005c0bec00170c070005c01c4001706cf0005c152c001707d30005c1694001701e70005c008c00170df30005c1bfc001703c50005c0f04001703bd0005c14140017021f0005c087400170a9f0005c2824001702210005c20940017097d0005c26640017000b0013c0eec004f03bf0013c0f0c004f064d0013c1944004f057f0013c003c004f00330013c12c4004f01d30013c2c34004f015d0013c2614004f085905414002e1be6000b82828002e043e000b810e8002e0442000b84cc8002e12fa000b80118002e104a000b800a8002e0082000b817f8002e081a000b82b48002e1ac6000b83a58002e05f6000b86038002e01e6000b856d8002e0fa6000b83678002e1626000b85048002e0d2a000b85348002e0d2e000b85bf8002e03ea000b80438002e004e000b81e18002e0066000b85108002e01be000b800580126169e0049805382d9a0067021d0019c02740067008d0019c022c006703f50019c23241959000b86f98002e1412000b82828002e043a000b80208002e05fe000b817d8002e180e000b810f8002e0442000b84be8002e0d2e000b85bf8002e010e000b84148002e03ea000b85898002e0d2a000b84cc8002e104a000b80798002e00fa000b803d8002e00e6000b80388002e1ac6000b83678002e1442000b806f8002e169e000b84368002e10de000b80538002e03a6000b828f8002e09ee000b84778002e0842000b80198002e0016004982df8012609720049823a801260df200498193810ba004f05050013c087c004f021d0013c0884004f09990013c358c004f05a50013c1934004f063d0013c1944004f004902bf40056081a001582b4800561be60015837f80056078a001581e0800560a0a001586b1800561412001580138005612320015800a802560e96009581ef802560086009582a380256085a0095804a8031e077600c784808031e077e00c7817b8031e078600c785d18031e078e00c7832a8031e01ce00c781f88031e0af600c785648031e1a06057e804ac0054012b03df004ac151c012b042d004ac37cc012b0505004ac008c012b0027004ac1034012b0569004ac358c012b074b004ac03fc012b0043004ac2464012b06ff004ac0f14012b021f004ac2c4c012b0695004ac225c012b00950063c023c018f0c070063c30ac018f02f50063c0bdc018f069d0063c23e4018f03bf0063c0ffc018f03c30063c0564018f06550063c3184018f064d0063c34d4018f057b0063c2e1c018f03fd0063c362c17cd008f81ef8023e112e008f85898023e0d2a008f82a38023e085a008f82068023e0ad2008f86b18023e0e96008f80218023e1036008f82828023e043a008f85048023e00e2008f80738023e0bfa008f82ae8023e1ba2008f83168023e03a2008f80e68023e0af6008f825d8023e0c16008f80478031e0afe00c781e18031e077e00c7847c8031e0c7e00c783148031e18ce03e0804ac0f7c012b0547004ac10b4012b0043004ac2464012b0505004ac2824012b097d004ac2f04012b02a9004ac1a5c012b06cd004ac1f94012b044f004ac0a7c012b092d004ac2e14012b007105d140056004e0015848c800560046001586f9800560a0a0015810e8005614120015817d80056018e00158021800561746001580388005600f2001580738005601e60015807f800560c5a0015800a802560786009581df8025607760095847c802560186009585ea802560ce6009581d38025612be00958278802560d220095819380256105a009581dc80256044600958216802560a960095838380256012a00ef8576803be0bfa00ef8201803be11de00ef85a4803be170a0302804ac0874012b097d004ac2f04012b0697004ac1b341c49001580138005612320015817d80056018e001585d18005601ce001586f9800560a0a0015810e800560086001580118005601fe001583168005601e60015803c8005600e20015837f80056078a001581e080056077a0015810f800561ac600158589800561412001581e380056012a001581dd800561202001580618005617aa0015833980056074e00158278800560d1e0015819380056105a0015864f80056044600158216800560a9600158318800560c9a001581f8800560da6001583838005615da001582a480056141a001581f780056107e001581fe80056002a00ef80ae803be0c7e00ef869a80fb2012b0027004ac2464012b02fb004ac031c012b0ba3004ac039c012b0df3004ac1414012b021d004ac010c012b0023004ac03fc012b062d004ac025401df007d0077c01c401df06ff0077c0f1401df0d630077c282401df02250077c09ac01df00ef013dc10b404f7059f013dc227404f701a3013dc25cc04f70547013dc088c04f70413013dc17f404f7055d013dc374404f708f9013dc1eac04f703fd013dc080404f70837013dc057419ad00ef8021803be05f600ef85d1803be01ce00ef8576803be1be600ef8282803be043a00ef8316803be01e600ef803c803be00e200ef8504803be01a200ef813d803be01de08f8813dc194404f700c3013dc2f5404f70549013dc1b4c04f704f1013dc2a84107d) (ReplayFast.packedGroup 4 0x24c37cc009302fb0024c0bfc00930ba30024c03cc00930b130024c1a54009308290024c01240117082d0045c151c011703c30045c0de4011705050045c087c0117021d0045c08840117097d0045c1a5c011708250045c03f4011700410045c086401170a090045c21b401170b4f0045c21bc011701d30045c147c01170a4b0045c00cc011705230045c0c5c011703190045c2d9c011709930045c244c011700a50045c07141401004983a18012611ea004980e28012603f607408019c01f4006700710019c105c1a950013817f8004e05f6001385d18004e01ce0013803d8004e00e2001380208004e0a0a0013810e8004e14120013832a8004e0afe0013804f8004e001e001380678004e0d8e001384038004e185a001386578004e16fe001381d38004e08ea00138009800ce0e720033853e800ce016e00338196800ce0d92054a8005c0054001700410005c0bfc001701e70005c1034001705690005c008c00170df30005c1bfc001703c50005c0f04001703bd0005c14140017021f0005c358c00170b130005c2824001705a50005c1b3c001707d30005c2b6c0017074b0005c152c0017056b0005c0bec0017068f0005c301c001700710005c01cc001700b50005c03cc0017000b0019c009c006703bb0019c0efc006703c30019c0f1c006706310019c0fc400670dd30019c2cac006707470019c1c1c006703f50019c0de4006701c50019c20e4006700330024c07cc0093))
def a6 : List (Nat × Nat) := [(5,0x35783e01c8080038010407c011), (9,0xd606af32e974018208003c81c409004101f00b403e011), (10,0x35783e01c808002080f8058011), (19,0x35797402820ff07c033818207002080f805a011), (25,0x7563819550282071032011407c02f016808002200e), (36,0x1c0cd5e65c2e815501fe0e406a034019e08404001e40e206002080f805a011), (71,0x35797402820f806082000f00500278104058011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49810f80126043a004986b180126153e00498504801260442004984be8012613320049834b801260092009580198025601b200958603802561856009585d0802560786009581778025605ee0095838e802560d3a0095829080256077e009583568025602b20095843b80256187e009582938025612c2009580e28025602ce009582918025607c20095857c802560b2600958066802560a3e0095836280256002e0095801b82d4a00930df30024c14140093021f0024c0874009302210024c266400930087005f4004e00160013800a8004e00820013817f8004e0046001386f98004e0dfe001381e28004e0782001382828004e043a001385048004e05f6001385d18004e00e2001380738004e00260049807f801260c5a00498024802560776009581df8025607860095804a80296085a00a582cf80296198600a5811180296041e00a5820980296082e00a581fc80296177600a585468029607fa00a5809d802960d8e00a5822b8029602ba00a580e9820d2012b0049004ac0eec012b03bf004ac0f0c012b03c7004ac0bfc012b02fb004ac2e8c012b00e7004ac37cc012b0505004ac0874012b0041004ac03fc012b062d004ac03f4012b00f3004ac02d4012b0071004ac1bfc012b03c5004ac0f04012b03bd004ac2c4c012b0a09004ac0f34012b0631004ac0fc4012b0dd3004ac378c012b0aed004ac3444012b00d1004ac0ff4012b008b004ac1ba4012b0b2b004ac1744012b06c9004ac1a3c012b030d004ac0cbc012b0331004ac23d4012b0707004ac17dc012b0c51004ac1e84012b01fb004ac0fbc012b03e3004ac0fe4012b04ef01f64022e02ba008b841b8022e038a008b841c8022e18b6008b82378022e19ae008b83ae8022e042a008b81998133a009302ff0024c0bec00930ba30024c039c00930df30024c14140093021d0024c0104009300ff0024c18b400930a090024c01240117042d0045c167c0117089d0045c330c01170b7f0045c104c0117097d034b4012616260049834a8012605fe0049817d80126174600498073801261be60049828280126043a004980208012601fe0049831680126016a0049803d8012600e200498504801260066004985508012614fa0049847980126105a004980248022e15da008b80458025607860095804680256081e0dc08046c0efc011b08f30046c225c011b0aa10046c2c4c011b06950046c0bfc011b02fb0046c2e8c011b00b50046c01f4011b007b0046c01e4011b00410046c0864011b05050046c0874011b054b0046c1c1c011b07390046c0ee4011b06910046c0b94011b08110046c2f54011b04f30046c1324011b051f0046c149c011b00cd0046c0744011b015d0046c04ec011b036b0046c2384011b05b3059a4022e11e6008b853e8022e1542008b85518022e081a008b80688022e109a008b841f8022e1656008b81708022e05ca008b82798022e07ea008b82648022e041a008b83ae8022e0252008b80e28022e03a2008b80cc81dea00930df30024c1414009300ff0024c0104009302ff0024c28240093097d0024c24dc00930bc10024c1a5c00930c8f0024c1b6c009306c70024c30b4009300170024c074c009307390024c1424009302290024c057410b100338589800ce0d2a00338038800ce0082003380f3800ce0a0a0033810e800ce153e00338504800ce16fe0033834b800ce0e36003384be800ce02be00338356800ce0aaa003382a8800ce1ba200338431800ce1baa003382c1800ce170e09708009c0054002702ff0009c002c002702fb0009c2e8c002700e70009c0104002701e70009c008c00270df30009c1bfc002703c50009c14140027021d0009c358c002708250009c004c006703bb0019c00cc0093062d0024c00ec0093042d0024c167c00930cc30024c068c009305470024c105c009303d30024c0ff40093015d04b0400ee0776003b81df800ee0786003b8282800ee043e003b810e800ee0442003b84cc800ee05fe003b85d1800ee00f6003b8038800ee0082003b837f800ee078a003b81e0800ee1412003b81e6800ee0c62003b82bf800ee07c6003b8414800ee001e003b8067800ee0db6003b8363800ee185a003b8657800ee08ea003b81fc800ee03a6003b80ef800ee0076004981b58012610d20049832180126027603fc8019c0eec006703bf0019c0f0c00670df30019c14140067021f0019c0874006702210019c26640067097d0019c0bfc006702fb0019c2e8c006706ff0019c0f14006703c10019c0ef400670b130019c28240067009f0019c021c00670b090019c15fc006700e90019c0ff40067042d0019c167c006705df0019c25e4006700170019c036c006700bd00194004e1be6001382828004e043e0013810e8004e0442001384be8004e002a0013817f8004e00160013817d8004e1746001380208004e0046001385898004e14120013834a8004e0d2e0013800980126113a004985bf8012603ea0049805180126010e004982c78012602520a468009c37cc002705050009c087c0027021d0009c08840027097d0009c1a5c002709990009c0054002702ff0009c002c002702fb0009c2e8c002700770009c0104002700230009c358c00270a090009c004c009303c30024c0efc009300490045c2dfc01170a7d0045c20b40117008b0046c152c011b089b0046c088c011b051f0046c149c011b015d0046c04ec011b036b0046c215c011b09e70046c115c011b03430046c0cf41261008b84798022e1542008b803e8022e00f6008b83838022e0e72008b81dc8022e185a008b83488022e15e2008b818d8022e1026008b82798022e0a3e008b84c281d7200930df30024c14140093021f0024c0874009302210024c26640093097d0024c1a5c009300130024c2c4c009306950024c0bfc009302fb0024c2e8c009300770024c103400930a090024c07d40093009f0024c028c009300870024c02fc00930af10024c1744009306910024c0ee4009300490045c1c1c011709a10045c226c011700b90045c385c0455) (ReplayFast.packedGroup 3 0xb982a68147a016f0b13005bc1a54016f0379005bc0f7c016f0547005bc10b4016f0041005bc1414016f021d005bc2824016f0555005bc17f4016f0601005bc1574016f09ad005bc3754016f0d59005bc2624016f07310161402960a8e00a58216802960caa00a586e98029601ba0de2804ac0bbc012b0b13004ac1a54012b03df004ac151c012b042d004ac0104012b02ff004ac1414012b097d004ac2f04012b0a89004ac24b4012b028b004ac1b34012b0c2d004ac1cc4012b044f004ac00dc16c5004980098012607be0049844b8012616260049834a801260a8e004982168012600160049800a8012600820049817f8012603ce00498206801260ad20049840d801260046004986f9801260a0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x95801980256180e009586158025605de0095817a8025605ee0095838e802560d3a0095835680256012a00b98052802e6078600b981df802e60a4200b98293802e602b200b9861f802e60a4600b9805b802e6006e00b9801e802e601ba00b98616802e60b6a00b98316802e60ab600b982bd802e60f0e00b9825e802e615e200b98190802e61a6a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x49800a8012600820049817f8012603ce00498011801261be60049828280126043e0049810e8012616260049854f8012614120049834a80126112e004980248025601fe) (ReplayFast.packedGroup 0 0x1260026004981ef801260a8e00498216801260016))))))
def a7 : List (Nat × Nat) := [(9,0x35783e01c808003c810407c011), (25,0x1ac0ba05540a083fc18205002080f805a011), (29,0xd605d107f83b819e0c104001c40a004101f00e005a011), (36,0x35797401f00e4040010407c011), (69,0x1dacd5e17c07f83901c20d406082bc100079038819807802d), (70,0x3811abcc685d02aa83fc18208003c81c40a004f02080f805a011), (82,0x3b51974aa81c504001c40a004f01800b4040011), (91,0xba055408803e01a80c105482640f0050027810405a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1383678004e0b4a001380058004e03de001380118004e1be6001382828004e16260013834a8004e14d2001381bc8004e00260015800a8025e03ce009780498025e0786009780438025e106e009784ac8025e012a009785c58025e124e0097834b8025e1166009781b18025e00b2009785208025e06ba009786268025e1bb6009785158025e02ce009784108025e0e060097862b8025e06920c26804ac1414012b0a9f004ac1ab4012b0123004ac04a4012b0169004ac2c441371009380f38024e16260093834a8024e1be6009380318024e00c2009380328024e03de009382828024e1412009381e38024e0c62009383268024e07e2009386e98024e00e2009380588024e1656009381fa8024e038a0093841c8024e01120093834b8024e00b2009380488024e15ce0093841b8253a012301c50048c07bc012306ff0048c0f14012305050048c358c01230a9f0048c2f4c012309830048c0d74012303630048c23ec01230ddb0048c123c012308210048c202c01230c270048c06f4105d0089841c8022606f2008980f7802260a0a008984ae80226189e008985728022618fe008983818022617ba008981a480226023e008983f18022603720820800ac2c4c002b0695000ac358c002b05a5000ac002c002b0023000ac37cc002b00150044c0124011300870044c25640113095b0044c2e2c0d2d008781e18021e16260087834a8021e06f2008780e481a9a009303c30024c0efc009305290024c14140093021f0024c255c009300490043c20dc010f095b0043c27dc0d2d0049865581a9a002b0df3000ac002c002b0023000ac1034002b0569000ac358c002b074b000ac004c002b00150024c2c4c009306950024c0124010f0a690043c1b3c010f05a50043c018c010f00610043c0194010f01ef0043c1414010f021f0043c2824010f06310043c1934010f06510043c157c010f00870044c0224012308370048c2e2c01230d350048c1a7401230dcd0048c3624012303f50048c01c4012301c50048c20e40123094f0573402261ac600898534802260a0a008982d2802260ca2008982af802260c6200898589802260d2a0089836780226081a0089837f80226078a008985048022607fa00898151802260fca008980c680226005e00898049802260162008980788022601f2008985958022607ea008980e280226107200898094802260112009180f88024612520091832f802461406069c8044c358c011305a50044c18f4011303cd0044c1b3c0113040d0044c15a40113021f0044c08740113057f0044c0f8c011306590044c241c011301ff0044c2124011305d90044c1d7c0113050b0044c311c0113050d0044c0224012307bf0048c0c540123096b00484021e1be6008782828021e0c9a008783188021e16260087834a8021e06f2008781e68021e00ca008780f78021e043e008785048021e03d20087802f8021e0d2e0087838d8021e10c6008786488021e12ba008785728021e176e008785c38021e11f2008786e68021e182a008781fa8021e07c6008780e28021e18fe0087832c8021e1076008783818021e1092008780d38021e02ee008781a38021e0372049e800ac358c002b05a5000ac0fc4002b03c7000a401261ac6004982d2801260a0a0049805d80126002a0049806280126012e0049804c8266a002b03c3000ac358c002b05a5000ac1414002b097d000ac0a24002b095b03534004e1ac6001385348004e16260013834a8004e0d9e001382d28004e1be6001380328004e03de001382068004e0ad2001382828004e043e0013810e8004e1412001381108004e12fa001384cc8004e0d2e0013802f8004e00260015800a8012603ce004984b0801260bb2004980248021e19aa008780e28021e02ce008781fa8021e17120087801d8021e0d4e008780588021e029e03c28024c14140093021f0024c0874009302210024c26640093097d0024c358c009305a50024c07bc00930a9f0024c255c009306310024c05bc009306ad0024c22cc009302af0024c059410a900158206800561be60015828280056043e0015810e800560442001584be800560d2e0015802f800560026001584cc80056104a001586b18005614d2001583e9800560d9e001582d28005600ca001580f7800560dfe001581e28005614120015800a8012610520049866a8012619ae004980e28012602ce004980b48012607ea004985c48012617a6004983538012607fa00498157801260076004981e18012611f20049822b80126016200498328801260afe0049843582e12007700d3001dc02a411990015810f80056043a001584ab8005602de001584cf8005611a202ae8009c37cc002705050009c087c0027021d0009c08840027097d0009c358c002706cf0009c1694002701ef0009c07d4002700870009c20a400270cd50009c0714002701670009c05a4002703f50009c2e2400270d1d0009c02740565000b82068002e0046000b86f98002e0dfe000b81e28002e0782000b81de8002e0a0a000b810f8002e1ac6000b85898002e1412000b800a8002e05fe000b80208002e001600138009800ee07be003b82a3800ee0f82003b8216800ee0a96003b8024800ee0776003b81df800ee0786003b81e3800ee18c2003b832a800ee0c9a003b831e800ee00760095807f8025607e2009586f180256014a009580738025601c6009584d1802560e0e00958603802561856009581bc80256134a009581778025605ea0095817b8025612de009586168025607fe009581fc802561766009582bf8025607ce009581fe80256168e0095862e8025602f604f4801dc37cc00770505001dc0f7c00770547001dc10b4007703bb001dc0efc007703c3001dc193400770655001dc010400770d63001dc3184007702ff001dc008c007706ff001dc0f14007703c1001dc087c0077021d001dc088400770825001dc26640077057f001dc2c1c0077003b004ac0bbc012b02f5004ac0bdc012b0cbb004ac0ffc012b03f9004ac275c012b0159004ac215c07f9) (ReplayFast.packedGroup 3 0xb1004cc2b9c150d009781bb8025e03de0097837f8025e078a009782828025e07fa009785db8025e0c960097802d8025e00ae009781ae8025e06c6009786528025e0f02009785fc8025e103e009786ed8025e1216009783ed8025e10420097808c81c0a002b0df3000ac1414002b0d63000ac1694002b03bf000ac0f0c002b064d000ac18c4002b06cf000ac07bc002b06ff000ac0f14002b021f000ac0874002b0a09000ac0884002b0825000ac20a4002b08d1000ac25f4002b0999000ac335c002b0d7d000ac0ff4002b0bb7000ac192c002b057f000ac0714002b005f000ac0fd4002b0c95000ac0274002b0df9000ac029c002b00ab000ac02c40995001382068004e0ad2001386b18004e0e96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cf000ac002c002b0063000ac0184002b0065000ac07bc002b0023000ac1bfc002b03c5000ac0f04002b03bd000ac087c002b0b13000ac2824002b03fb000ac2404002b0015004cc0fc401330097004cc20dc013309f7004cc04e4013309eb004cc2e4401330059004cc092c01330749004cc1a3401330d35004cc1b4c01330429004cc01c40133) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x505000ac358c002b05a5000ac004c002b03bb000ac0efc002b03c3000ac1934002b0631000ac0f1c002b040d000ac2b6c002b056b000ac15a4002b074b000ac1f4c002b) (ReplayFast.packedGroup 0 0xac37cc002b))))))
def a8 : List (Nat × Nat) := [(5,0x1abc1f00e4040010407c011), (9,0x35797401f00e404001c0082011), (10,0x35783e01c80800380104058011), (29,0x1c08d5e16004001f40f2061028011404001f), (36,0xd6065c2e803fc1c80d5060810407e02c), (67,0x1ac0cb85d006082b808203f), (68,0x1ac01fe0e4070835018209f04e821008203f), (72,0x7f83901c20d406082b815809e04e810407e03a), (73,0x1c08dda6b032e9740aa80ff072033810007902080fc05a011), (74,0x19701fe0ee072035419c0c1056027408203f), (75,0xbf20ff07203501820ae056821008203f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93005fc0f7c017f089700524024e1be6009380098024e0a0a009383268024e01320093834b8024e078e009380548024e07e20093800c8024e01fe0093802c8024e00c6009380308024e00ca0093837f8024e141200938049802fe07ee00bf81df802fe017e00c5803880316016200c5806e8031601e200c585738031601760b3a805fc1414017f0a09005fc2d04017f061702bf4024e1be6009380098024e0a0a009383268024e01320093834b8024e078e009380548024e07e20093800c8024e01fe0093841b8024e16260093834a8024e06f2009380318024e00c2009380328024e0432009385048024e012600bf82a3802fe122600bf8066802fe0d9600bf82bf802fe0fe600bf8642802fe01ba00bf8078802fe01f200bf806a802fe011600ba8049c0f1c012703f10049c37cc01270b130049c1a54012703790049c004c012700610049c01940127040d0049c0864012705050049c28240127054b0049c024c017f0897005fc1c1c017f0913005fc0ee4017f00cd005fc1b2c017f0691005fc15fc017f04f3005fc00dc0fe500bd802e802f600b200bd80f7802f60dfe00bd81e2802f60a0a00bd85c6802f607fe00bd80b1802f606ba00bd8515802f61bb600bd8381802f6104200bd80978309a015700150055c37cc01570b130055c1a54015703790055c14140157064d0055c008c0157000b0055c004c015700010055c018c015700610055c0194015701ef0055c1bfc015703c50055c2a7c015700ab005ec1a5c017b0bd3005ec260c017b0059005ec017c017b005d005ec30fc017b0363005ec0d74017b03fd005ec328c017b0ddb005ec2294017b0821005ec06e4017b0c27005ec0514017b01e1005ec0464017b0703005ec0484017b0c45005ec2984017b01bd005ec0794017b081f005ec20bc017b0207005ec149c017b09cb005ec1d74017b02e9005ec1b14017b00390263402ae002a00ab86f9802ae162600ab834a802ae06f200ab8282802ae0c9a00ab832a802ae004600ab8005802ae002600ab8000802ae00c600ab8032802ae141200ab80ee802ae12fa00ab8413802ae12ba00ab8044802ae192200ab804d802ae03a600ab85c3802ae176e00ab8055802f6016200bd806e802f601e200bd859d802f61bc600bd81ef802ee0caa00bb8068802ee15da00bb8374802ee0d9200bb8053823d201570b130055c1a54015705050055c282401570b410055c2cf40afd00158589800560d2a001586f9800560a0a0015832680056078e0015801180056001600158009800560002001580318005600c2001580328005603de0015810f800560dfe0015850480056002a00ab841b802ae013200ab869a802ae0d2e00ab8054802ae0d3a00ab802c802ae01fe00ab81f8802ae003200ab8024802ae07ee00ab81df802ae11f200ab831f802ae00e200ab8058802ae01ba00ab8573802ae14ae0a5e8024c0174009300590024c07bc009306ff0024c0f14009305050024c087c009309110024c14a400930b8d0024c0ffc009301630024c0d7400930a2b0024c376c009307030024c20840093012f0613400561be600158589800560d2a001581bc800560a0a0015832680056004600158005800560026001580f7800560dfe001581e280056002a0049834b8012617a6004984c18012614460049802c8012600ba004981b18012606ba00498485801260f02004986ed801260e060049840f8012610420049808c81f6a002b03c7000ac37cc002b0023000ac002c002b0013000ac1414002b064d000ac0054009303f10024c0004009300ff0024c2c4c009306950024c0de4009300630024c01940093040d0024c2824009301dd0024c209c0093095d0024c022400930c910024c074c00930b870024c2edc009308f90024c2e0c009300b10024c0374009300f10024c2a1c00930a5f0024c151c009307b30024c0f7c0093082d0024c029c11e900158589800560d2a001581bc8005603de0015837f80056078a001582828005618f2001586be8005610660015802c8005600ba001585e8800560c8e001580b1800561446001581ae800561216001583c0800561bb60015838180056103e0015841080056023207da8009c141400270b130009c2a7c002706310009c0f0c002703bf0009c0eec002706950009c0124002700870009c079c002708370009c1ab4002700950009c05941711000186f9800060016000180318000600c2000180328000603de00018206800060ad200018011800060a0a0001810f800061ac600018504800060b4a00018367800060e9600018009800060776000181df800060786000181e3800060c620001832680006002a00018000802ae106e00ab804c802ae015200ab805d802ae07e200ab8055802f61a6a00bd805c802f600e200bd8058802f6165600bd81fa802f6038a00bd841c802f6129e0ae6805cc358c017305a5005cc1bfc017303c5005cc0f04017303bd005cc141401730a09005cc374c01730749005cc1c6401730019005cc17ec017306c702bf402ae1ac600ab82d2802ae0a0a00ab81df802ae078600ab8318802ae0d9e00ab8032802ae162600ab8504802ae0e8e00ab8125802ae1ba600ab85c6802ae016200ab80e282cb2015305050054c33540153016705c440266106e009986768026619b6009980b2830e2000300150000c079c00030d630000c169400030df30000c1414000300130000c0eec000303bf0000c0f0c000306310000c18f4000303e90000c19440003064d0000c1034000305690000c1d2c000307d30000c1b3c0003000b0000c0184000301ef0000c008c000302190000c1bfc000303c50000c2824000303fd0000c2edc0003064b0000c017c0003005b0000c015c0003036f0000c0d74000303630000c337400030ca50000c085c00030bf90000c1d2400030c950000c024400030ddb0000c0fd4000308210000c0fac000301b90000c02a4000301450000c075c000301190000c1c0c000303b50000c311400030001004cc085401330675004cc03ec1465) (ReplayFast.packedGroup 3 0x3981e2800e6078200398282800e607fa003985db800e60c960039804b800e600be0039802d800e600ae003981b7800e606c6003981ae800e607f600398652800e61946003985fc800e6192a00398452800e61bb600398410800e6037200398613800e6028a003980f0800e6023200398381800e6024200398622800e614c2003980de800e603ca0039840f800e6105e00398103800e607f200398375800e60eba00398003800e60d8a0039801c82672002b0df3000ac1414002b064d000ac0f1c002b0023000ac002c002b0013000ac0004002b0065000ac07bc002b021f000ac2c4c002b0a09000ac1a54002b00150049c02ac012700990049c34d4012700a90049c1a74012700ff0049c0fc40127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9381e08024e043e0093802c8024e00ba009385c68024e0032009381fb8024e07fe009380b38024e0382009384878024e18ae009380498025e07f2009785e48025e025a009786778025e03720097847e8025e068e04268049c195401270d530049c037401270a5506f1400e60776003986f9800e600c600398030800e600ca003980f7800e60dfe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9380008024e0a0a009383268024e002a0093801c8024e0132009380548024e07e20093807f8024e106e009380f48024e0776009381df8024e00ca0093837f8024e078a) (ReplayFast.packedGroup 0 0x24e078e009386f98024e0046009380058024e0026))))))
def a9 : List (Nat × Nat) := [(0,0x1abc1f00e404001c0082011), (9,0x1ac01fe0e406a830408203f), (10,0x6b03579974ba00f80720200082011), (28,0x1abcba20ff072035015c084038810407e011), (36,0x7f83b81a80c105d82bc13a08402080fc05801f), (73,0x6b035799741f00e4040010403e011), (76,0x7f83901a80c1057827c108041), (84,0xff072035019e0c1057827808203f), (92,0x32e844018209e04c01c00a004f02080c005a011), (93,0x3819ac0d5e65d0e285e02e00e004001e40e205002780e0060019), (94,0x2fc83fc1dc0d406082ec15e09d042010407e01f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf8094802fe02ca00bf8350802fe0b1e00bf851f823c201630a9f0058c37cc016305050058c20dc016300910058c07a4016306ff0058c0f14016303c10058c0ef40163021d0058c2824016303fb0058c2404016308930058c23440163085b0058c030c016308f10058c03fc016301d30058c25bc01630df10058c178c016300dd031f4024e0a0a0093810e8024e043e009380b88024e02de0093846a8024e070a009381c48024e085a009382a38024e0b3e009380318024e00ca0093854f8024e086e009384888024e1302009383568024e0252009380b28024e0b1e009385c483522012309f70048c048c0d59003986f9800e6004600398005800e6001a00398282800e6043e003981c4800e6071600398032800e6000200398009800e6002a003981dd800e600be0039837f800e6078a003981e0800e6077a00398589800e6007205de802fc0efc00bf0959002fc20dc00bf01ef002fc1bfc00bf03c5002fc141400bf021f002fc016400bf005d002fc0fdc00bf0b91002fc0ffc00bf03ab002fc346400bf0bad002fc138c00bf01b7002fc04b400bf081f002fc04d408ed003986f9800e60a0a0039810e800e6043e003980b8800e602de003984f4800e611aa00398005800e6001a003984ac800e600460039841b800e6002600398000800e600ca0039837f800e6078a003981e0800e612fa003984fb800e604d60039806e82e6a001b00130006c10b4001b05470006c0004001b000b0006c008c001b02190006c37cc001b06ff0006c0f14001b05050006c087c001b000d001cc024c00730379001cc017c007303bb001cc00e401230bb70048c192c012305070048c115c01230cdd0048c0d74012303630048c085c1119005f86f98017e0046005f80058017e0002005f80098017e001a005f80498017e06f2005f82168017e0a8e005f81ef8017e00c2005f80f78017e0432005f837f8017e078a005f82828017e043a005f85048017e012e005f834b8017e17a6005f84c18017e00b2005f802f8024600ba0091866e8024606ba0091861f8024606c6009181fe80246042e00918199802461bb60091834e80246144a009184108024603f2009180dc80246028a0091808c802460e060091848580246188a0091829480246012200b1810a802c6019a00b182c7802c612ea00b182e2802c6114600b18053802c612860816804bc2274012f0093004bc0de4012f059f004bc10b4012f0065004bc07bc012f0505004bc0874012f0a09004bc0774012f097d004bc209c012f0123004bc3244012f009b004bc2edc012f0649004bc025c016308f90058c02ac016300dd0058c1554016305fd0058c1804016305510058c26b401630b7d0058c2bdc01630c7f06ac402ae0b3e00ab8216802ae0c5a00ab82098330a012f0505004bc25f4012f009b004bc0874012f0a9f004bc2824012f01e3004bc030c012f0df1004bc0374012f0dd1004bc2e64012f0d3304e54024e0dfe009381e28024e0a0a009385898024e0d2a009385fc8024e0776009381fe8024e176e009383258024e00b60ca48006c10b4001b05470006c0f7c001b059f0006c1674001b059b0006c018c001b00650006c07bc001b02190006c1bfc001b03c50006c0f04001b03bd0006c1414001b021f0006c0874001b0a090006c0e24001b03850006c05c4001b016f0006c0e2c001b064f0006c2354001b09e90006c0054001b03bb0006c0ff4001b0bb70006c1e44001b005f0006c015c001b04170006c2604001b035d0006c077c001b00930006c2fe4001b068d0006c2bd4001b0c810006c0ee4001b04290006c1c1c001b000d004bc3214012f00cd004bc1b2c1409000d81b7800360a0a000d810e80036043e000d80b88003602de000d84f48003612ae000d837f80036078a000d81e0800361412000d81fd800361202000d848580036000e000d806180036182a000d81f2800360daa000d800682bba012700650049c141401270a090049c25f4012708810049c113401270cb105af400560a0a0015810f80056043a001580b78005602e2001586b18005616260015854f8005614120015834a8005601c20015864380056114e0015823180056147e001582c78005602520a2e8009c002c002701ef0009c008c00270df30009c141400270b130009c004c002b00150049c0f0c012703bf0049c0eec012706950049c021c012709590049c0264012709270049c1a5c012708b30049c0d8c0127035d0049c016401270a2b0049c376c012707030049c20840127012f0613400561be60015801180056001600158009800560002001580318005600c2001580328005603de0015837f80056078a001581e080056077a0015828280056043e00158589800561412001581e3800560c9a0015800a8024e00720093841b8024e0132009380548024e01fe009381f88024e0126009782ef8025e1a6a009782f18025e012e00ab8058802ae07be00ab8055802fe176a00bf81b1802fe017e00c581fc80316025a00c5842c80316027600c5823b80316069a00c5838180316068e00c582048031606be0502805fc183c017f0c1502bf402c6158a00a48055c20dc015706550055c1034015702190055c02ac016300b1005fc0374017f00f1005fc03e4017f0de3005fc2bb4017f008b005fc02ec150d00ab81bc802ae0c9a00ab81de802ae1ba600ab8562802ae122600ab8066802ae0d9600ab82bf802ae0fe600ab8307802ae03a600ab842c80fe2012f0df3004bc008c012f000b004bc004c012f0505004bc1934012f0001004bc0054012f0039004bc0264012f0093004bc1bfc012f03c5004bc0f04012f03bd004bc07bc012f021f004bc2c4c012f05df004bc34d4012f05e3004bc0f1c012f00a9004bc0fc4012f00ff004bc20dc012f01e9004bc018c012f0061004bc0194012f040d004bc2824012f03fb004bc2404012f0893004bc27ac012f085b004bc001c012f01d3004bc12d4012f0071004bc02c4012f00dd004bc03c4012f0ae7004bc2a1c012f00bb004bc0f7c0a8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5df001cc0eec00730059001cc017400730b8d001cc0efc007303f7001cc2434007303ff001cc0714007301c1001cc23840073035d001cc163c007304d9001cc0ccc007300cd001cc017c007304db001cc33bc00730c11001cc0fe400730821001cc030c00730769001cc07f4007309cd001cc03d41011001586f9800560016001580068005612b20015801180056106e0015800980056085a001582a38005607be001582cf800560002001580328005603de0015810c800560dfe001581e2800560782001581de800560a0a0015810f8005616260015854f800561412001581c48005607160015800a800e607760039802f800e6007200b18048802c6012600b185da802c6016200bf80f3802fe0d5a) (ReplayFast.packedGroup 2 0x730df3001cc141400730023001cc00040073000b001cc00540073000d001cc256400730099001cc02a4007300ff001cc20dc007301e9001cc004c0073042d001cc151c007303df001cc018c00730061001cc0194007301ef001cc0864007306ff001cc0f14007303c1001cc0ef400730b13001cc1a540073))))
def a10 : List (Nat × Nat) := [(6,0x35799741f00e40570200082011), (9,0x1ac0d5e0f80720200082011), (10,0x35799741f00e406a8200082011), (28,0x35799741f00e404e0200082011), (47,0xbf20ff07a03901820af04a010407e01f), (72,0x38a0ee07203541820af04f8274120084), (73,0xd6265d07703901aa0c105d82bc13a07e03c81c408203f), (75,0xd6265d2e803fc1a80c1057027c100079038810407e011), (85,0xd6217004001e40e2050027811406002d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cb0006c0f1c001b03c30006c147c001b03bf0006c0eec001b0df30006c008c001b000b0006c1a5c001b00170006c2c4c001b06950006c2e9c001b05050006c14cc001b06630006c2824001b08f90006c14a4001b01e30006c0034002b0521000ac1894002b0015001cc00e4009300070024c270c0c0d003986f9800e60a0a00398011800e6000200398589800e60796003981e3800e60786003981df800e607760039834a800e60a3e00398005800e60d2e0039847c800e60cc600398299800e60a5200398006800e60a420039800a800e605ee003980f1800e6002e00398009800e6174e0039810f800e60e3a0039834e800e6069e003982b2800e60e060039801c80126169200498597801260afa004980388012603e6004985ca82cfa00730533001cc198c007303cb001cc087c00730999001cc14940073051d001cc209400730d39001cc043c00730179022d400560796001581e3800560786001581df80056077600158299800560cc60015810f8005603ea0015833280056133200158292800560afa0015828e80056104a00158008800561a720015860b81a72001b01550006c10dc001b03790006c0d8c001b035d0006c376c001b07810006c242c001b08210006c207c001b07030006c06e411bd000b82828002e0cc6000b81e58002e078e000b80098002e0786000b828f8002e1626000b81df8002e0776000b834a8002e174e000b82998002e1412000b84be8002e02be000b84ae8002e1066000b83328002e0036000b85c38002e1232000b86158002e00e2000b825a8002e0962000b82ab8002e000e000b82be8002e001e08f88000c008c00030df30000c141400030b130000c002c000301ef0000c0004001b03c30006c0efc001b03bb0006c1a54001b000d000ac004c002b0959000ac0264002b0927000ac22cc002b0437002e4004e0786001382828004e14520013828f8004e0d4e001383138004e00b60ca48006c2c4c001b03c30006c0efc001b03bb0006c1a54001b05050006c087c001b0a9f0006c255c001b03890006c0e2c001b000d0009c20dc002700910009c22cc002706a90009c10dc002709110009c0eac002700950009c2eb41711000d81e180036077e000d81dd800360a0a000d810f800361626000d8514800360ee206a68000c004c0003042d0000c151c000303df0000c16740003059b0000c0004001b0df30006c002c001b00610006c0194001b01ef0006c008c001b06ff0006c0f14001b03c10006c0ef4001b05050006c087c001b021d0006c2824001b000d000ac2564002b0015001cc0264007300a9001cc03fc007300390024c34d4009300490058c0eec016303bf0058c02c4017f0bb5005fc0fdc017f0bf3005fc0d8c017f0059005fc1a34017f03b9005fc1c1c017f00bf0062c0314018f092b0063c1ec4018f00dd0055403160a0a00c5850480316001e00c5830782b1a017f0837005fc07a4017f0df3005fc1bfc017f03c5005fc0f04017f0a09005fc0fec017f0901005fc224c017f085b005fc030c017f01d3005fc32d4017f00a7005fc163c017f01c502d9402c6009200b181dd802c61be600b18006802c6004600b18005802c603de00b18282802c6043e00b1800a802c612b200b1801c802c61a6a00b18000802c6013200b18054802c601fe00b1841b802c603d200b18009802c6085a00b182a3802c607be00b182ce802c60b3600b18032802c60dfe00b181e2802c6078200b181de802c6043a00b18504802c6086e00b18487802c6017a00b18346802c60bc600b181dc802c60e0e00b18058802fe125600bf83d8802fe01ba00aa8058c37cc016300230058c00340163000b0058c2564016300150058c0264016301ef0058c14140163021f0058c00e401630d350058c1bfc016303c50058c0f04016303bd0058c20dc016300490058c0eec016300bd0058c178c016300130058c10b4016305470058c0f7c016302190058c2544016303330058c085c016301e90058c10dc0163090f0058c0004016300a90058c03fc016300630058c0184016300650058c087401630d630058c28240163000f0058c183c016303f90058c2164016301d30058c1b1c016307b50058c0374016300f1046c401261be600498006801260046004980058012603de0049828280126043e0049800a8012612b20049801c801261a6a00498000801260132004980548012601fe0049800980126085a004982a38012607be0049803280126043a0049837f8012614120049844e801260d2e0049834e8012600b200498024802c6176a00b181fb802c606c600b18058802fe017e00c583d88031601ba00aa805fc1a5c017f089d005fc37cc017f0505005fc03fc017f059f005fc0874017f0d63005fc2824017f0bbb005fc1f2c017f000f005fc2d94017f044f005fc12c4017f08c9005fc0714017f0839005fc0374017f00f1005fc3544057d00b181df802c6106e00b180f4802c61be600b18504802c611f200b18294802c60b2200b18061802c610b600b180e9802c6196a00b18053802c60b1e00b180e2816ca00930df30024c0034009300230024c002c009301ef0024c14140093021f0024c0054009309590024c00e400930d350024c1a74009300990024c1a5c009300130024c2274009300010024c02a4009300ff0024c20dc0093042d0024c151c009303df0024c167c009300650024c08640093021d0024c2824009300490058c2544016300cd0058c02c4017f0dc1005fc03740f6100b18009802c6085a00b182a3802c607be00b186f9802c60a0a00b1800a802c6001600b180f7802c6004600b18006802c6106e00b1810c802c612a200b18199802c6042e00b184ac802c6007200b1804c802c60d2e00b18024802c6113a00b18000802c6015200b1807f802c600c600b18032802c6043a00b186b1802c6141200b185dd802c60f9600b18007802c6089e00b18258802c60f6a00b1806e802c601e208d8802ec0d8c00bb035d002ec376c00bb0a2b002ec208400bb0703002ec04bc184d) (ReplayFast.packedGroup 3 0x3c3001cc0efc00730ba7001cc0eec00730505001cc087400730a09001cc30ac00730071001cc01dc0073007d001cc199c007306e7001cc1a44007303b9001cc1c1c00730e01001cc2da40073099902be40056001a0015817f800560002001581e580056078e001581e1800560a3e001581df800560776001586f980056004600158005800560d2e0015800b800560a0a0015833180056002600158589800560d2a001585d3800560a660015810f8005614120015834e80056170e0015864180056187e001582908005605ea001586038005600e20015803b8005600fa00158333800560dce0015834880056077200158383800561c0200158019800560a4a001580fa80056104a086c8006c0004001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd81e580036078e000d81e180036077e000d81dd800361be6000d8011800360016000d834b800360a0a000d8331800360026000d828f800361626000d834a800360a66000d810f80036043a000d86b180036001a0015817f8005600720015834e80056002a00498641801260b4a004984528012612ee0d2c801cc005c007303cb001cc0f1c0073) (ReplayFast.packedGroup 0 0x360002))))
def a11 : List (Nat × Nat) := [(0,0xd5e0f80720200082011), (5,0x35703fc1820ae04f8200082011), (6,0x3e01c80bb0570200082011), (9,0x19701fe0d406082b808203f), (28,0xd5c0c1040010407c03c017807c032011), (46,0x7141fe0d406082f81760b7057827410803a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f0035c0fbc00d707070035c33fc00d701f50035c1f7c00d700150035c325c00d701650035c058400d70cbd0035c005c00d70b390035c2eec00d70a3b0620401861be60061837f8018616260061834a801860776006181df8018607ee00618000801861ac6006185e580186073e006181bd80186175e0061800580186078a006181e0801860a0a0061810f801861412006180118018600c2006b8480801ae07f2006b8018801ae138a006b81be801ae19d2006b821d801ae042a0cf88030c0bf400c30b130030c1a5400c303bb0030c0efc00c303c30030c358c00c30bcb0030c1bfc00c303c50030c0f0400c303bd0030c141400c3021d0030c282400c302f70030c301c00c300710030c01dc00c3007d0030c02d400c300e70030c041400c300610035c177c00d70b170035c005c00d7089b0035c23bc00d704b50035c12c400d70c1d0035c1c1c00d70b370035c2ccc00d7057f0035c29fc00d709690035c2b0c17750061817e8018605ee006186038018601ce0061803e8018600e200618589801860d2a006181dd80186077e006181e1801861ac6006185e58018600160061828280186043e0061810e801861412006184be80186183e006180928018604420061800d80186141a006186068018604c60061867280186142e0dde800ec37cc003b06ff000ec0f14003b0b13000ec1a54003b03bb000ec0ff4003b0ba9000ec0004003b000b000ec0f04003b03bd000ec1414003b0a09000ec007400c301e70030c0bfc00c300290030c177400c30c2b0030c01c400c300770030c01f400c300410030c30cc00c300490030c25f400c305df0030c2c5c00c300170030c226c00c306890030c1c1c0b0500498589801260d2a004981dd80126077e004981e1801260dfe004981e2801260782004981de801260a0a0049810e8012614120049800d801260fe6004983d8801260b5e004984bc815fa00830b130020c1a54008303bb0020c0efc008303c30020c37cc008300010020c0db40083000b0020c358c00830baf0020c332c008305050020c07d4008307df0020c005400830aff0020c2eec0083009f0134400a606da002986b1800a6175e00298665800a61796002981cf800a60a0a0029810f800a600520041822c8010609da004182548010606fa0041822e80106073a0041837e80106094e0041828080106072a004183ad8010608f6004181c181392005301bb0014c1c9c17d5002380008008e1be6002386b18008e03ea0023800a8008e02560c96800ec37cc003b06ff000ec0f14003b0b13000ec1a54003b03bb000ec0ff4003b0001000ec358c003b0ba9000ec2f2c003b039f000ec2ebc003b000b000ec0f04003b03bd000ec1414003b021f000ec2824003b03fb000ec2404003b04ab000ec0bdc003b0beb000ec07ec003b0bb1000ec0034003b05dd000ec001c003b0015000ec0074004705df0011c005c004704b50011c1bcc004700710011c0bcc180d001d837f80076078a001d81e0800761202001d817b8007607f6001d83f2800760776001d81df800760786001d81fe800761752001d828280076043e001d810e800761ac6001d84be8007602a6001d8110800760036001d850680076165e001d803e82bea002b0b13000ac1a54002b03bb000ac0efc002b03c3000ac37cc002b0001000ac002c002b0505000ac358c002b07df000ac25d4002b0999000ac09a4002b0a3b0131400361ac6000d85e5800360a0a000d810f80036175e000d81cf800360956000d85f5800360fca000d80c58003614ca037c8005c14140017021f0005c358c00170a4d0005c2efc0017006b0005c0194001700410005c010c00170bd70014400061be60001828280006043e0001810e800061ac60001858980006141200018011800060002000b81e58002e0cc6000b82998002e078e000b81e18002e077e000b81dd8002e174e000b834a8002e0016000d841b8003602ba000d804c800361a6a000d834b800360d3a000d800680056002a001d8459800760a46001d817e800761856001d803880076003a004985bf801261bb2004985ec801260a4a004983fc801260fe6004982fd815f2003b0d63000ec37cc003b0505000ec0034003b0663000ec14cc003b0099000ec0f2c003b03c7000ec0f0c003b03bf000ec2e9c003b0a09000ec23e4003b0529000ec001c003b08d1000ec1fe40969001581e580056078e001581e180056077e001581dd800560d3a0015817c800560d2e001580ae8005616260015834a80056174e00158282800560a660015833180056043e0015810e8005614120015821b8005612220015802e800560a5200158354800560a420015817f80056003a001586158005600ee0015803f80056141600158348800560772001585bf800561bb2001583838005617b2001583fc8199a001b05330006c198c001b021f0006c07d4001b06650006c1eec001b09770006c1494001b0e170006c1d14001b082904374002e1be6000b85898002e0002000b81e58002e078e000b81e18002e077e000b81dd8002e0d2a000b81bc8002e174e000b82828002e0a66000b83318002e0046000b810f8002e1ac6000b85048002e0a3e000b80098002e0016000d834b80036002e000d8006800560a460015817e8005600720015838e800560d3a001585c38005619060015800a80126180e004981758012605de0049817d8012605ee0049847c8012603ce004980188012600920061801b801860afa0061829580186133200618304801860cd2006185a8801861312006180ed80186143207b6801bc1b1c006f00370221401260cca004983dd8012612ee004984cc801260a4a004981668012619c602ca800ac005c002b0df3000ac0f2c002b03c7000ac0f0c002b03bf000ac2e9c002b03bb000ac1414002b0533000ac198c002b0633000ac087c002b0a09000ac01c4002b0077000ac01f4002b0667000ac1b9c002b0691000ac0ee4002b0707000ac3804002b0999000ac1494002b057d000ac2094002b086d000ac07d40099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d000ac0204002b006b000ac2404002b03f9000ac00c4002b0c8d000ac19dc002b00150024c30cc009300490048c25f4012305df0048c2c5c012300170048c1c1c0123058303444005616260015834a800560776001581df800560786001586f9800560dfe001581e28005607fa00158000800561ac6001585d4800561796001581cf80056175e00158005800560782001581de800560a0a001583ef8005612f60015800a802460ab20091837a8024618820d4c8035c0be400d70b130035c1a5400d703bb0035c0efc00d703c30035c37cc00d700010035c002c00d7036d0035c1bfc00d703c50035c0f0400d703bd0035c141400d7021d0035c358c00d70a090035c001c00d70c030035c15cc00d7) (ReplayFast.packedGroup 2 0x2b0df3000ac1bfc002b03c5000ac2c4c002b0695000ac0eec002b03fd000ac0efc002b0ba9000ac0f04002b03bd000ac1414002b021d000ac2824002b001d000ac0fdc002b02fd000ac0184002b05dd000ac0be4002b0c2b000ac01c4002b0073000ac01e4002b))))
def a12 : List (Nat × Nat) := [(0,0xf80720200082011), (5,0x1f20d50608200082011), (6,0x1f20e406a03041760ad04c8210082030), (10,0xfe07202b8138084040010407c011), (17,0xfe07202701320800288104060011), (20,0x7f03e41c80d406082ec15809c04c8210082030), (27,0xa004d01e00c005a02a012008002200e), (32,0xfe07202ec1380800288104060011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8970027c10b4009f0dcd01fa400c61ac6003185d4800c61796003185d7800c6073e0031801f800c60a0a00318566800c6043e0031810e800c604420031848c800c6001600318615800c600e20031803e800c616ba00318027800c6078600318291800c6077e0031828f800c60036003185fb800c60fd6003185c1800c6006208f88027c1414009f021f0027c0874009f02210027c2464009f0c2b0027c02d4009f00710027c358c009f0a090027c289c009f0a1d0027c2684009f05fd06c4400fe0a0a003f810f800fe043a003f8110800fe1232003f81bd800fe1752003f837f800fe078a003f81dd800fe077e003f81fe800fe176e003f81e1800fe07ee003f8445800fe0036003f8058800fe0062003f82df800fe00fa003f801f8013e00a6004f86038013e05d6004f81778013e009e00bf8362802fe042a00bf8106811f2016306ff0058c0f14016303bb0058c0ff40163001b0058c1414016303bf0058c0f0c0163021f0058c0874016302210058c222c01630d630058c2b34016309190058c2ea4016303c10058c2824016303fb0058c2404016307e50058c0bdc01630a8b0058c301c0163007d0058c02d4016300e70058c0414016307eb0058c25a4016300350058c377c0f7d0095800a802560002009586f9802561752009585d7802561ac6009585e580256001600958109802560a0a0095810f80256043a00958589802561412009584be8025613320095803080256010a0095830c802561232009581e180256077e0095828f8025607760095834b80256002e009580488025618560095803b8025600fa0095844d80256102600958348802560772009583838025616d200958492802561782009581d680256130e009585ac80b220123039f0048c0dec0123071d0048c1a740123034f0048c31c40123037d0048c19a4012301a10048c10ec0123038f03c1401ae002a006b86f9801ae1752006b8000801ae06da006b8005801ae1ac6006b85d7801ae1996006b85e5801ae073e006b81bd801ae0a0a006b8627801ae0a26006b8410801ae00d60091830d80246075e009180da802461366009181c681ca200d70df30035c000400d7000b0035c2ea400d700150035c012400d70d630035c2f2c00d7037b0035c1bfc00d703c50035c0f0400d705050035c087c00d7021d0035c2a7c00d70a090035c016c00d7006b0048c0eec012303fb0048c0efc012303fd0048c0bfc012303c30048c30ac012300710048c02d4012300850048c08840123001b0048c1fcc012305570048c1f7c01230c890048c15fc012309450048c34940b1d008581e3802161be600858000802161ac6008585e58021606f600858005802160a0a0085854f80216141200858030802161776008586448021607e2008580f980216128a008584e78163a00d7005b0035c37cc00d700010035c358c00d70ba90035c2f2c00d70baf0035c005400d7039f0035c144c00d7000b0035c208400d700570035c141400d704370035c0db400d70ccb0035c0dec00d702d30035c087c00d7021d0035c2a7c00d70a090035c324400d7006b0042c0bfc010b0c2b0042c01c4010b00850048c0884012300190048c1fcc012305570048c3224012309450048c2d7401230a5d0048c15fc012303c3051e402161be6008585d48021600b6008580358021605fe008586158021600fa0085803b8021600e20085828280216002a00858000802161ac6008585e58021606f6008581b6802160016008585d78021619960085864880216189e0085821b80216081a008581e88021604260085810f80216043a0085854f80216141200858030802161912008584a2802160122008581e1802160a3e0085800b8021611360085840980216142600858477802160d22008585aa802160772008581838021612ce00858042802560e0e009584168025607e2009583ba802561492042c8048c1414012303c70048c2eec01230b6501f8401ae1be6006b8282801ae002a006b8000801ae1ac6006b85d4801ae1796006b81bd801ae06da006b8005801ae175e006b8665801ae1922006b802d801ae05f2006b8024801ae189e006b821b801ae0dfe006b81e2801ae043e006b810e801ae1412006b8294801ae077e006b81fe801ae0786006b800b801ae00d6009181108024614fe009185978024600ee0091803e802460d860b008035c14a400d703bf0035c0f0c00d703c70035c37cc00d700010035c002c00d705050035c018400d709190035c222c00d702ab0035c0fc400d709630035c2c141855005b86f98016e0002005b86b18016e1752005b85e58016e175e005b800a8016e073e005b82898016e0016005b84108016e00ae005b80248016e0a0a005b81b68016e1996005b81bd8016e189e005b837f8016e078a005b81e08016e077a005b810f8016e043a005b85898016e153e005b85048016e003a005b81dd8016e077e005b81fe8016e0786005b81fd8016e0bc6005b800b8016e00b6006b8035802460442009185068024614fe009186448024616b6009184a2802460e32009182f080246159e00918642802460c5e057e8035c37cc00d700010035c002c00d705050035c358c00d70a090035c018400d7088b0035c2eec00d70c8501204018606da006186b180186175e006186658018617960061828280186043e0061851d80186131e037c802dc37cc00b70001002dc358c00b70bcb002dc0dec00b7000b002dc141400b701f5002dc1f7c00b70945002dc266400b70975002dc090400b70a3b011f4015e06da005780938015e069e005784208015e0d82067a8024c358c00930bcb0024c0e7c00930baf0024c144c009308210024c14140093021f0024c2f0c009304ab0024c0df4009309b1040f4007606da001d838e800760d3a001d81a7800761082001d8360819ea002b0df3000ac2ea4002b0001000ac002c002b06ff000ac0f14002b0d63000ac2c4c002b0695000ac0eec002b03fd000ac0054003b01ef000ec2fe4003b0bb7000ec192c003b005b000ec015c1485) (ReplayFast.packedGroup 3 0x4f81dd8013e0002004f86b18013e1796004f81cf8013e0f22004f82168013e0dfe004f81e28013e0782004f81de8013e12f2004f82cf8013e0ab2004f85b68013e0a8e004f81ea8013e043a004f85048013e0082004f81d58013e07fe004f817a8013e173a004f835f8013e165e004f848c8013e05fe004f80818013e01ca004f80598013e1882004f84b482402002b0001000ac37cc002b0d63000ac2ea4002b0bcb000ac0e7c002b037b000ac2ebc002b040d000ac002c002b0505000ac087c002b021d000ac2c4c002b0a9f000ac2824002b00150027c01ac009f00950027c0884009f0c890027c2514009f0acd0027c00fc009f00910027c00c4009f094d0027c28a4009f03d50027c151c009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3fd0011c0f0c004707910011c1934004708830011c10b40047059f0011c1694004709790011c21d4004705470011c1564004703d50011c2db40047004f0011c2fb4004703f70011c31cc00470c2b0011c1cfc004702f70011c17740047003d0011c0394004709010011c008c00a70b370029c10f415ed004f86f98013e0a0a004f85898013e0d2a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4570011c141c004701cb0011c000400470d630011c2ea400470bcb0011c0e7c004706ff0011c0f14004703c10011c0ef400470b130011c1a54004703bb0011c0efc0047) (ReplayFast.packedGroup 0 0x11c37cc004705050011c087c004703410011c0d0c0047))))))
def a13 : List (Nat × Nat) := [(10,0x35783f81c80ae0420200082011), (14,0xba010007e83e41b40d70608274038018), (17,0x7f039015c09c0428200082011), (24,0x6af07f03e41c00c105d02b810004f02080f8032011), (31,0x5d108003f81fa0f407003041740ae040013c082011), (36,0x1f20e406a03041760ad04e8210082030), (43,0x8003f41f20da06b830413a099), (45,0x1fc0e405d82b810808002080f8030011), (48,0x1fc0f9072035019e0c10420138082030), (66,0xcba0fe07202741080800270104060011), (72,0xba010007f03f41f20e406a03141820ba04e8210038018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5690006c0004001b02130006c0ef4001b05050006c358c001b0a090006c0034002f03f7000bc005c004707df0011c00c4004705dd0011c008c007f094d001fc0154007f0059001fc0f54007f06a5001fc0934007f0547001fc2ba4007f042d001fc373407e9002385898008e1be60023837f8008e078a002381e08008e077a0023800a8008e0d2a002381dd8008e077e002380068008e07ee002380188008e0bba002382828008e0786002386b18008e002e002383ef8008e05fa002385658008e0002002380058008e043a002385048008e1856002380388008e0046003f84bc800fe0f62003f82e5800fe000e09008011c2c4c004706ff0011c0f14004703c10011c0ef4004705dd0011c0bf400470c2b0011c0414004700e70011c14140047021f0011c0874004702210011c1a54004703bb0011c0efc004703c30011c1034004705690011c358c0047091d0011c19540047063d0011c008c007f0de7001fc2504007f0a4f01be400c61be600318282800c616260031834a800c60776003181df800c60786003186b1800c6002e003183ef800c6043e0031810e800c604420031817e800c60dfe003181e2800c6078200318565800c60002003181b6800c60016003185d7800c61996003185e5800c6077a00318504800c615a6003182ef800c600b20031853f800c6003200318014800c6180e00318038800c600ee0031825a800c6096200318599800c60e8e00318352800c612f20031806b82daa0053039f0014c0eec005303c10014c0bd4005302f70014c0ffc005303f90014c271400530ce901be4005e05fa001785898005e0d2a001781dd8005e077e001781e18005e078e001786f98005e0dfe001781e28005e0782001785658005e0002001781b68005e0016001786b18005e175e001786658005e1796001781cf8005e077a001782828005e043e0017810e8005e153e001785048005e12fa001784cc8005e00c2001784b18005e0bbe0017812f8005e1912001781368005e04d2001785dd8005e07e2001784398005e00b2001781d68005e094e001780418005e139e001781088005e0b42001782c78005e0986001782808005e020a0017861581772001b0df30006c1bfc001b03c50006c0f04001b0b130006c1a54001b0acb0006c0004001b036d0006c002c001b0d630006c2ebc001b0ccb0006c2f2c001b037b0006c0eec001b03bf0006c0f0c001b00150006c07a4001b040d0006c15a4001b03bd0006c1414001b021f0006c0874001b0a090006c0544001b00410006c005c001b02210006c0034005305dd0014c0be4005300310014c2534005303d50014c1794005306a50014c151c005300a50014c10b400530dcd0014c224c005309090014c24740053063d0014c09c4005309ab0014c32f40053066b0014c26a4005100318282800c6043e0031810e800c604420031848c800c60dfe003181e2800c6078200318589800c60d2a00318565800c606da00318005800c61ac6003185d7800c61996003181dd800c6077e003181e1800c6141200318615800c600ee0031805a800c6005200318513800c600460031850e8163a005306ff0014c0f14005303c10014c2c4c005306950014c2b2c005305050014c358c00530a9f0014c087c0053021d0014c088400530c890014c0eec005303bf0014c0f0c00530bcb0014c0ef400530c010014c318c005305df0014c0ffc00530a7f0014c00640be90023805a8008e0776002381df8008e07860023837f8008e078a002381e08008e0a0a002386b18008e1412002385138008e1bba002386ef82402001b000d00144005e1be6001782828005e086e001785898005e0d2a001781dd8005e077e001781e18005e078e001780008005e1ac60017837f8005e078a001781e08005e1596001785e58005e0016001781de8005e043e001785048005e12fa001784cc8005e00c2001783e58005e12c6001782ef8005e04d20017812f8005e1776001781f88005e10e6001785e78005e12f2001784878005e089e0c84800ac37cc002b0001000ac002c002b036d000ac1414002b021f000ac358c002b0a9f000ac2824002b0ba9000ac2f2c002b0baf000ac0dec002b039f000ac332c002b0015000bc141c002f0023000bc333c002f0053000bc005c006303bb0018c00fc006303bf0018c273c006303c30018c163c0c99001782828005e1896001782838005e1ac6001785d48005e1796001781bd8005e06da001780058005e175e001786658005e043e001786678005e067e0017819e8005e08ae001780e58005e081a0017854f8005e1412001786338005e0062001784be8005e1332001784e78005e0d2e001781568005e0b1e001784d08005e0e86001781fa8005e1266001784678005e126a0017815e8005e002e006b86eb801ae105a006b82c2801ae007a073e8029c37cc00a705050029c005400a705070029c000400a70d630029c2ea400a70bcb0029c0dec00a7036d0029c002c00a70baf0029c332c00a7021f0029c008c00a70ccf0029c0e7c00a704570029c21f400a701ed0029c1bfc00a703c50029c2a7c00a70a090029c313c00a70bfb0029c310c00a700530035c0eec00d703bf0035c0ff400d703c30035c193400d708830035c10b400d7067d0035c169400d7058f0035c151c00d709750035c273c00d70d3b01ea4014e1ac6005385d48014e1796005385d78014e073e005382898014e0016005384108014e00ae005382828014e0a0e005381bd8014e06da005386658014e043e005386678014e08ae005386278014e1886005385fd8014e0686005381a08014e07560053821b8014e1412005386488014e0d3a0053817c8014e009e005381e18014e077e0053828f8014e002e005385098014e1422005386158014e05fe08f88027c1414009f04570027c141c009f01cb0027c087c009f021d0027c358c009f0a9f0027c2824009f064d0027c220c009f09550027c1694009f089d0027c2d94009f058f0027c21cc009f044f0027c2bdc009f09cf0027c08841695) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd86f9800360dfe000d81e2800360782000d828280036043e000d86b1800361626000d834a800360776000d856580036077e000d81e180036001a001784ac8005e0a0e0017822b8005e06860017819e8005e0c9a001784418005e10f2001782168005e0b3e001782d28005e10e6001782a38005e07aa0017800b800c60046003181ff800c612a6003181fc800c61aaa0031806e8351a004702f50011c345c0047010505974005e16260017834a8005e0776001781df8005e0786001786b18005e153e001785048005e1332001784e78005e151a0017862080982001b0b130006c1a54001b03bb0006c0efc001b03c30006c37cc001b06ff0006c0f14001b03c10006c2b2c001b00150006c1034001b) (ReplayFast.packedGroup 2 0xc60a0a003184be800c60d2e0031848c800c600160031810e800c61ac600318504800c6185600318038800c6002e003185de800c61782003185bf800c60b4a003180518163a002f0505000bc25f4002f0697000bc358c002f0a9f000bc2824002f01f3000bc1b34002f09cf000bc1f841c21000d800a800360002))))
def a14 : List (Nat × Nat) := [(6,0x1abc1fc0e404e0200082011), (10,0x1abc1fc0e40570200082011), (11,0x6af2e804401f20e006a033818204e0268104060011), (17,0x35887141c808003f81900a804f02080f806e030), (20,0x31b17442000fd07c83901a80c504c8210082039), (24,0xd5e5d007c838019c0c1040013808203e01800b4032011), (39,0xd5e65d2e803f81f20e0060827810a08002080c003e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382168008e0b4a002382c78008e0a8e002384e78008e07aa002381108008e00460041852c801061232004181ff80106173e004184a980fe2006301ed0018c0de400630d630018c2f2c006305050018c141c0063000b0018c087c0063036d0018c2ebc006308710018c333c0063033f0018c0cf4006303430018c2564006301cb0018c07a400630b130018c282400630c670018c0764006302f90018c0104006300310027c2cbc009f05d30027c01c4009f0b5d0027c055c009f09530027c1934009f0d5f0027c0f0c009f07210027c0efc009f05910027c37641ba90041828280106043e0041819f8010606860041822b801060a0e004184ac80106039600418206801060016004186b180106153e004185048010612fa004184cc80106139e0041834b801061342004181fa8010605820041846780106009e004182a380106013e0041806480106132e00418038833da002f0df3000bc0034002f0379000bc0054002f040d000bc15a4002f0001000bc002c002f06ff000bc0f14002f03c1000bc1414002f021f000bc0874002f0d63000bc2824002f00170020c07ac008300650020c010c008308af0020c2b2c00830ba70020c1694008306cf0020c179400830a690020c0884008303bf0020c0f0c008303c70020c1f7c008306510020c2474008306550020c18f4008305970020c157c008300410035c0fd400d701290035c301400d706810035c2f9400d701510035c37fc00d70de701fb40106081a004182b4801061ac6004182f2801060b4a004182828010607860041831e801060d9e0041810f80106043a0041811080106078e004182cb801060caa0041848e801060dfe004185048010600a600418686801060082006b8083801ae02a2006b86f380fda00a70d630029c1b3c00a70a090029c176400a70a390029c041c0f51004186b1801060fa6004181b6801060426004182828010616260041810b80106038e004184b680106087e0041801f8287a002f0df3000bc0034002f0379000bc1034002f0569000bc0004002f000b000bc1bfc002f03c5000bc0f04002f0505000bc087c002f021d000bc358c002f0a9f000bc2824002f0bcb000bc2ebc002f039f000bc005c008302210020c3224008309450020c2b34008300410029c0eec00a703bf0029c0f0c00a700530035c253400d703d50035c179400d705470035c1f0400d7042d0035c0fd400d7091d0035c195400d7063d0035c1d8c00d70d0d0035c03ac00d709d30035c378c00d704bd0035c083400d703fb0035c240400d706ed0035c298c00d7047d0035c012400d7020b0035c063c09bd005386f98014e00020053800a8014e001a005380208014e00b2005381dd8014e077e0053800b8014e0a0a005386b18014e1796005380058014e06f20053854f8014e043e0053810e8014e0442005386448014e128a005385668014e0dfe005385048014e00a6006b81fb801ae165e006b805a801ae00aa006b86928163a00b303bb002cc358c00b30bcb002cc0e7c00b30baf002cc0de400b306ff002cc0f1400b303c1002cc141400b3021f002cc0bd400b302f7002cc203400b303ff002cc0fe400b30157002cc04ec00b309a7002cc207c00b30947002cc109400b301a1002cc18ec00b301ad045a401560776005581df80156078600558282801560c7a0055832a80156081a005582b4801560dfe005581e2801560782005586b180156141200558082801561bce005586ee801561bbe09008029c0eec00a703bf0029c0f0c00a70df30029c141400a70d630029c000400a70bcb0029c002c00a703790029c2a7c00a7021f0029c087400a702210029c322400a709450029c2b3400a7036d0029c2ebc00a70ccb0029c0e7c00a706ff0029c0f1400a703c10029c282400a70c4f0029c144c00a700490029c208400a703fb0029c015c00a70c650029c2cbc00a700710029c02d400a700b90029c377400a70d2502c740106002e004186f9801060a0a004186b1801060002004185e5801060016004180068010606f20041854f80106043e0041810e8010604420041864480106128a004185668010606da004185d78010619960041800a80106081a004182b48010605a6004185898010614120041801f801060d2e0041852e801060082005384a68014e07aa005382f28014e0a8e0053844b8014e07ea005386868014e01d6005384a48014e0c5a06108020c0b4c008300170020c37cc008300010020c358c00830bcb0020c002c0083000d0020c0de4008305050020c2a7c0083021f0020c0874008302210020c3224008309450020c2c4c008300150020c0db400830baf0020c332c0083003f0020c1a5c00830a5d0020c006400830acd0020c246400830a090020c00c4008300910020c30ac008300710020c01dc008300b50020c12d4008304b10020c3434008309a10599400fe02b6003f8389825c2006305050018c358c00630bcb0018c002c006303790018c2a7c0063021f0018c0874006302210018c3224006309450018c2b34006309190018c0db400630baf0018c332c0063039f0018c0b4c00630b130018c2824006305130018c3244006308210018c006400630a5d0018c007400630c2b0018c01c4006300770018c02d4006304b50018c12c400630d0d0018c26841665001780008005e1be6001785d78005e1ac6001785e58005e001a001781bc8005e0016001782828005e043e001785898005e153e001784be8005e00c2001780428005e1232001786448005e0786001784a28005e077e001781dd8005e007e001784598005e0122001786158005e0062001780388005e0a520017800b8010617860924801fc0034007f0085001fc0f0c007f03bf001fc0eec007f0df3001fc0004007f0d63001fc2f2c007f000b001fc0de4007f0505001fc2a7c007f0061001fc3224007f0945001fc0e7c007f0baf001fc1034007f0569001fc2c4c007f0513001fc0124007f0821001fc14a4007f001d001fc00c4007f094d001fc0f54007f05e5001fc225c0201) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xdf3000ac1414002b021f000ac0874002b0001000ac1bbc002b0221000ac070c002b000b000ac0db4002b06ff000ac0f14002b0d63000ac2a7c002b0a09000ac2f2c002b0ccb000ac3224002b039f000ac213c002b0c1b000ac2294002b0d27000ac1924002b015f000ac0584002b0c97000ac2b34002b0015000bc1d84002f0821000bc06cc002f0057000bc1b44002f05ad000bc0824002f037d000bc30f4002f0bc3000bc0684002f0c75000bc298c002f09d1000bc11a4002f020d000bc05f4002f0b2f000bc01e4002f007d000bc02d4002f00e7000bc232c002f09fb000bc0e9c002f0a270633400560c920015828280056043e0015810e8005604420015848c800560dfe001581e2800560782001581de800561ac6001585898005614120015834a800560bbe001581dd800560032001581df8005607fa001581ff800560786001581fb80056141a0015817a80056141e001585978005615d60b6a8006c37cc001b05050006c358c001b00170006c0034002b0043000ac2e9c002b05a5000ac0efc002b064d01e1400361be6000d828280036043e000d800b80036067a000d81a18003608ae000d828380036002a000d84ac80036001a002381bc8008e0002002380058008e06da0023837f8008e078a002381e08008e043a002386b18008e153e002385048008e1796002385d78008e073e002384388008e10fa002386678008e0062002381dd8008e077e002381e18008e0c9a002384418008e12aa) (ReplayFast.packedGroup 0 0x2b))))
def a15 : List (Nat × Nat) := [(6,0xd5e0fe0720200082011), (10,0x3fc1c80840400104060011), (31,0x2e803781a80c1057827c10801c), (41,0x1cfccba1c507f03f01c808003801b80c205e028013c08203e), (42,0x6b035797442820fe070030410004f02080f8076030), (44,0xba20f9072030415e09d0420104072030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318585800c60d2e00318431800c6189e00318291800c61376003182e4800c6006a0031845d800c613fe00318085813fa00330df3000cc2c4c003303cb000cc0f1c003303c3000cc0efc003303bb000cc1a5400330379000cc141400330663000cc1bc400330531000cc14bc00330001000cc231c0033006d000cc019c0033006f000cc086c0033021f000cc358c00330a09000cc22e4003308bd000cc299c00330569000cc2b7c00330547000cc080c00330129000cc238c00330e01000cc26ac003308c5000cc009400330b0b000cc251400330199000cc1a5c00330905000cc21fc199d001586f9800560a0a0015810f80056043a0015800080056118e001581108005600d2001580338005600de0015810d800560dfe001581e2800561ac60015854f80056081a001582b48005611d6001581bd800560016001580068005606da00158526800561912001581cf8005610e20015842780056183600158452800561a4e001580af8005602c20015864b80056159a0015801780056002a001983b0800661042001980d98006600ae00198368800660b5a00198241800660412001985288006603f60019861e800661786001980d08006618ea0019854b8006614c6001980118006602fa001980ea80066083e001980ed80066003200318465800c600a20d06800cc37cc00330001000cc01bc00330d63000cc293400330821000cc1414003308c7000cc086c003306ff000cc0f1400330b13000cc282400330697000cc0074003300190018c31ac00630cb50018c0ffc0a4d002f86b1800be0b4a002f80868163a002b0df3000ac1414002b06ff000ac0f14002b03c1000ac0ef4002b0b13000ac177c002b0001000ac231c002b0695000ac0eec002b03bf000ac0f0c002b0a0f000ac358c002b03fd000ac2834002b0067000ac01bc002b0a09000ac361c002b0651000ac0434002b0da1000ac348c13a9000d8005800361be6000d8000800361ac6000d8206800360ad2000d84758003606f6000d810d800360a0a000d810f800360fce000d80068005614620015862d80056002e0015800a800be19a2002f8094800be128a002f80cc82412002b044b000ac10b4002b0df3000ac1414002b0001000ac231c002b0067000ac01bc002b06ff000ac0f14002b03c1000ac0ef4002b0d63000ac2c4c002b0a09000ac1a54002b03bb000ac0efc002b03fd000ac0f0c002b03f7000ac2834002b00150017c1954005f06510017c2754005f003d050d4005e1ac6001783e08005e15b60017808580f7a002b0d63000ac2c4c002b0747000ac042c1345000d828280036043e000d810e80036118e000d8110800360436000d86b1800361626000d854f8003617fa000d8650800360786000d809480036077e000d81dd81a5200170df30005c000400170d630005c1034001705690005c23ac0017037b0005c14140017021f0005c0874001708c70005c0884001709b50005c019c0017006f0005c1bfc001703c50005c0f04001703bd0005c2c4c00170a9f0005c2824001708b90005c22fc001703d50005c0db400170a4d0005c322400170ce50005c2504001705470005c25140017012b0005c0594001701610005c32f4001702670005c1a94001705dd0005c0064001706cd0005c020c001705710005c00941a6d000186f9800060a0a0001810f80006043a000186b18000616260001854f800060002000b81b68002e0016000d80068005607960015829980056078e001581e180056077e001581dd80056174e0015834a800561796001585d78005619960015800a8005e06f2001781cf8005e002e002f8110800be1912002f84a2800be0062002f80f7800be129a002f8031800be07aa002f82a3800be085a002f8043800be007e002f834b800be0ff2002f8459800be0d52002f84ad800be1aba002f8024800be0a26002f81ae800be187e002f8017800e6047200398410800e60d3a00398174800e6000e00398613800e603c204c68018c37cc006300010018c358c0063000d0018c0f2c006303c70018c0f0c006303bf0018c2e9c00630bcb0018c002c00630b130018c0eec006306950018c0de4006305050018c2a7c0063021f0018c0874006305330018c0054006300170018c088400630c890018c2514006309190018c2ebc0063036d0018c332c00630031001cc00fc00730697001cc1fe400730d5d001cc01c400730b2f001cc30ac007302f5001cc0bdc00730b87001cc148400730bb30293400c61be600318000800c61ac600318006800c60796003181e3800c60786003181df800c6174e003185e5800c6001600318589800c607760031834a800c606f200318282800c6153e0031810f800c6043a00318299800c6002a0031800b800c6044200318644800c6128a0031848c800c6175e00318504800c60a3e0031800d800c6006200398048800e6185600398038800e60b5e00398678815f20063000d0018c0f2c006303c70018c0f0c0063051f0018c37cc006305050018c087c0063021d0018c00040063000b0018c14cc006303bf0018c2e9c006300150018c005c006302210018c246400630b130018c0eec006306950018c0de400630baf0018c0db400630d630018c332c0063005b0018c00e41921001781e58005e078e001781e18005e077e001785d38005e0a0a001782998005e00c205248006c37cc001b00010006c002c001b05050006c087c001b0d630006c0034002f00170018c0d0c006303410018c008c006300430018c2e9c006305a50018c0efc0063064d01e14008e0386002381b68008e0a0a002386b18008e1796002386658008e06f6002381cf8008e1836002384528008e107a0360800bc0004002f0df3000bc0034002f01c3000bc1414002f06ef000bc1034002f000b000bc1bfc002f03c5000bc0f04002f0d63000bc2c4c002f0015000bc07ac002f0065000bc010c002f0c2f000bc2b2c002f0ba9000bc1b3c002f03bf000bc1a54002f015d000bc0264002f093f000bc0fd4002f03c3000bc10fc143d) (ReplayFast.packedGroup 3 0x6f10018c14c40063021f0018c0874006300010018c231c006302210018c019c0063006f0018c086c00630d630018c2824006307e70018c230c00630031001ac147c006b0837001ac0574006b0099001ac248c006b0793001ac34d4006b07f9001ac3574006b040b001ac1a74006b0025001ac17d4006b05c1001ac23fc006b053f0337400c61ac600318000800c60fce0031840a800c60032003186f9800c61626003181e5800c6078e003181e1800c6077e003181dd800c60d2a003181bc800c60a0a00318331800c60de200318298800c60a5e00318319800c6118e00318033800c600de00318529800c60036003186ad800c6004a0031801e800c61502003183f5800c60d22003181dc800c60e0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c3001cc0efc007303bb001cc1a5400730129001cc0de400730663001cc1bc400730067001cc01bc0073001b001cc2c2c00730ad5001cc324c0a4500358094800d606f200358668800d6033209048018c0054006300190018c37cc00630b130018c0f2c006303c70018c0f0c006303bf0018c0eec006306950018c0de4006305050018c198c0063) (ReplayFast.packedGroup 1 0x730df3001cc141400730001001cc231c00730adf001cc38040073003d001cc009400730569001cc2c4c007303cb001cc0f1c0073))))
def a16 : List (Nat × Nat) := [(0,0x720200082011), (5,0x6af07f0390082011), (6,0x6af07c0390082011), (10,0x6af0720210082011), (11,0x74135783e0102041), (12,0xd5c0fe07c0390082011), (17,0xff07c83901a80c10520250082030), (23,0x3588380102041), (24,0x1f00e40700210082011), (26,0x10007f83f41c20d4068831418209d), (28,0x1cf8d5c0e4070810405e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa09001fc1cec007f07f7001fc1f4c007f07c1001fc0f34007f0875001fc0f24007f03c5001fc0ff4007f0d85001fc326c007f07ef001fc3604007f0a990132400e616260039834a800e60776003980fb800e613ba003985d2800e6020a0039803b800e60002003986b1800e614120039810b800e6032600398012800e60072003f801e800fe07fa003f812e800fe14de003f81e2800fe1bde003f81e680f22007b0203001ec2ad41b0900398000800e6040a00398589800e60d2a003981dd800e610ea00398472800e60406003984ee800e6174a00398082800e6086200398401800e607ae003980ee800e610ca00398018800e6044e0039812d800e604ba00398116800e618ee00398076800e6196e003982b7800e6062a06d68018c2194006300010018c081400630b130018c1a54006303bb0018c21d4006302030018c0efc006303c30018c0f1c006309dd0018c2e94006301050018c0f5c006302f50018c10c4006308030018c282400630ab50018c0f3400630ad90018c0f24006302150018c0f1400630c7b0018c3604006302310018c29d404c9002586b18009616260025853b80962004703d90011c10c400470c590011c0004004703910011c0dfc004704050011c07dc004709dd0011c2e94004701050011c2eac004703d70011c081400470d630011c2c4c004708b10011c0f34004703c90011c0f140047000b0011c008c004b0d990012c2a14004b0d9d0012c1cac0d490023800a8008e0002002381028008e1756002382188008e07ae002386b18008e13ba002385d28008e020a002384588008e079a002381e48008e078a002380058008e16260023834a8008e0776002381df8008e0786002381e38008e081a002382b48008e03ee0023807e8008e153e002385048008e07e2002380068008e04020023800e8008e00420023839d8008e0a8e002383e98008e1982002380518008e1c1205e88010c0004004302050010c277400430ba50010c04140043001d0010c23940031001d8206800761ac6001d85898007604e2001d83a18007604de001d81fa80076105a05a6800cc005400330001000cc081400330bab000cc10c4003303d7000cc358c003309dd000cc2e9400330105000cc22c4003303cd000cc0f24003303c5000cc0f04003303bd000cc2c4c00330695000cc0eec003303bf000cc0f0c003301f7000cc02d4003302f5000cc0f6c00330a09000cc1dcc00330aad000cc0f8c003300a3000cc364c003303a9000cc029c0bb90015800080056040a001585d5800560862001581eb800561ac6001584ee80056174a00158082800561162001581e6800560792001581e2800560016001581e080056077a001580fb8005600ee00158589800561412001586ca800560bbe00158352800561b42001582f8800560cda0d668006c1af4001b04390006c0f74001b03d90006c1ddc001b049b0006c0d9c001b0ab70006c046c001b068b0006c04bc028d000b81e08002e1626000b834a8002e0776000b86b280ff200030df30000c14140003021f0000c00040017006f0005c0054001709570005c14cc001703430005c0d040017000b0006c008c001900158000800560436001586f9800560a0a0015810f800561ac6001585898005614120015800a8006607960019833180066078e001981e180066077e001981dd800660d2a001981bc800660032001d81b68007617c6001d81cf8007610e2001d8012800760ec2001d8427800761836001d8693800761042001d828f800760a42001d80af800760366001d800e800860d2e002182d68008609060021801c800860a3a002180fd80086004200318004813f2004b0df30012c0004004b0d630012c0064004b0be30012c1414004b00150012c198c004b0b130012c0f2c004b03c70012c0f0c004b03bf0012c0eec004b06950012c0de4004b006f0012c087c004b021d0012c231c004b02210012c2a7c004b0c890012c2514004b021b0012c0db4004b08710012c1bc4004b09b50012c019c004b08bf0012c00c4004b051f0012c00fc004b07f90012c1a5c004b0d5d0012c0094007b0b0b001ec1a64007b010d04df400c60002003184da800c607aa003186f9800c61ac60031800c800c617c600318282800c6002a00318331800c61626003181e5800c6078e003181e1800c6077e003181dd800c60d2a003181bc800c600de0031810f800c6043a00318463800c604420031854f800c61912003184a2800c6117e00318471800c610560031840a800c60c6600318298800c600ce0031810d800c60036003185fb800c60062003d8048800f60a46003d801c800f6007a004185408010615aa00418348801060bca004181dc80106021a004183838355a00730df3001cc141400730001001cc231c0073001b001cc358c00730019001cc2f8c00730015001cc198c00730b13001cc0f2c007303c7001cc0f0c007303bf001cc0eec00730695001cc0de40073006f001cc087c0073021d001cc088400730a9f001cc322400730945001cc2824007305af001cc33c40af9003186f9800c60a0a00318000800c6118e003186b1800c617ee0031800d800c60032003185f1800c6002a00318331800c61626003181e5800c6078e003181e1800c6077e003181dd800c60d2a003181bc800c600de0031810f800c6043a00318110800c6153e00318644800c6128a0031810d800c606da00318438800c60de200318319800c6136a00318033800c6141200318627800c61922003186bf800c614ba003186ae800c6021a003184df8348a00330b13000cc0054003303cb000cc0f1c003303c3000cc0efc003303bb000cc1a5400330df3000cc141400330663000cc1bc400330001000cc231c0033006d000cc019c0033006f000cc086c0033021f000cc358c00330a09000cc006400630031001cc080c00730839001cc04a4007309b7001cc00d4007308eb001cc230400730569001cc2b7c00730547001cc380400730025001cc00e4008309ab0020c2c2c0083051f0020c02640d2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd630020c2c4c00830a090020c1b3c008305e50020c08bc008300ed0020c29c400830a790020c1e6c00830d150020c0c54008302510020c0794008306d70020c083c09d500398101800e607b200398218800e618b200398000800e60746003984ee800e6174a00398082800e607ae0039817a800e61006003981ee800e6040a00398589800e6007e0039810b800e606ea003980c9800e6007200418012801060136004184fe80106041a0041840c80106042a0041836e8010604ba0041855a8010600620d84801fc2c4c007f0695001fc0eec007f03d9001fc10c4007f0c59001fc1034007f0569001fc2774007f0ba5001fc01f4007f03d7001fc0bd4007f0bab001fc0004007f0205001fc358c007f) (ReplayFast.packedGroup 2 0x4384ee8010e174a0043803d8010e00e2004381ed8010e0002004385898010e1412004383528010e0462004385708010e14ea004381298010e04ca004383ff8010e0bce0043812b8010e1b8602668020c1af40083040d0020c15a400830ba50020c0414008300810020c01e4008300730020c0f5c008302f50020c10c4008308030020c0f6c0083))))
def a17 : List (Nat × Nat) := [(0,0x390082011), (5,0xc6c1c407f03801aa0c00570270082011), (6,0x7101ec0e006f033c1800af04f8270120084), (10,0x35787101fc0e006a830013c09c04001e4082011), (12,0x1abc3880fe07e83801aa0c005e02701000790308178082011), (14,0x1abc38817e07f038013808003201800bc041), (16,0xd5e1c407f03f41c00d5060027010007902f0138082011), (17,0x35787101fc0f8070035418009c0420200082011), (18,0x1abc3880e507082b813808003e01c0082030), (24,0xe203f81fa0e106e03001780ae04f8270100079038810405e011), (28,0x35787101fc0f807083541800ae04e0200082011), (30,0xe203f81c20c00570278100079038810405e011), (31,0x35787101fc0fc07c03841800ae04e0200082011), (32,0x6af0e205e01fc0af04e026011c08003c81c0082030), (33,0xe203f81fa0af04e026010007e03c81c4082011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10011c0e8c004703530011c0f74004703730011c2ca4004709dd0011c2e94004700b50011c01e4004700730011c10e4004703db0011c0f64004703d70011c0e4400470a9f0011c2824004705d50011c23740047019f0011c0534004709470011c128c004704a50011c139c004704a10011c07ec004703990011c06c4004706b90011c2c9c004704870011c11840047013f0011c04f4004704930011c32640047033b0011c0d2c004706b50011c1c44004702010011c0064004703cd0011c14b4004708b702c7400660792001981e2800660782001981fe800661af60d6a800ac0e04002b0431000ac0f64002b0001000ac0e4c002b0d63000ac2c4c002b0a09000ac1a54002b0c59000ac0eec002b03bf000ac0f0c002b03c7000ac008c002b0339000ac0d6c002b0355000ac005400330039000cc07a4003300190027c1cec009f04950027c1fdc009f04e10027c1f4c009f03cd0027c0f24009f03c50027c0f04009f03bd0027c3634009f004f002dc219400b70061002dc177400b70d9f01f84013e0792004f81e28013e0782004f81de8013e1626004f834a8013e0776004f81df8013e0786004f84ee8013e174a004f803d8013e00f2004f80388013e07ae004f817a8013e07b2004f80008013e1412004f826e8013e0bbe004f836f8013e1b72004f86cb8013e07f6004f81fc8013e07c6004f84ec8013e0e120bf0800cc0d5400330173000cc0d6c00330339000cc0cdc003303a3000cc10e4003303dd000cc0f6400330391000cc358c00330a9f000cc0dd400330193000cc0d8400330b29000cc271c00330367000cc11ac00330467000cc124400330489000cc06bc003301b1022f4005603ee001584ee80056174a001580828005607ba0015800080056040a00158589800560042001581ba80056002a00198542800660032001c8010c1034004305690010c277400430ba50010c03f400430bab0010c10c4004300010010c081400430d630010c28240043073b0010c151c004307d30010c0fd400430cc10010c028c00430e0902f440056000200158102800561756001582188005607ae001586b18005613ba001585d280056020a0015845880056079a001581e480056078a0015800580056002a00218589800860d2a002181dd80086077e002181e180086078e002181f880086022e002181d180086151e0021821c8008607ba002181ec80086153e002181ba800860042004f81b08013e0402004f809f8013e06ce004f824d811b2004703d90011c10c400470c590011c0004004703910011c0dfc004704050011c1034004705690011c07dc004709dd0011c2e94004701050011c039c004703d70011c0bd4004708030011c0f6c004702050011c0e4c00470d630011c2c4c00470a090011c008c009f00390027c013c00b704d7002dc379c00b703b1002dc026c00b70aed002dc27f400b7020d002dc018c00b7005b0032c1cec00cb0b970032c15e404e9005b80008016e0746005b84ee8016e174a005b80828016e0862005b81ee8016e07ae005b81ba8016e1032005b802d80196042a06dc8031c1af400c703dd0031c0f6400c703d70031c358c00c70a9f0031c1c4c00c707950031c1c9400c704230031c04dc00c701330031c121c00c707030031c0d940ead004f80118013e0072004f80f48013e1626004f834a8013e0776004f81df8013e0786004f81e38013e07b2004f82188013e18b2004f82158013e0002004f81c88013e06fe004f82028013e03ee004f84ee8013e174a004f80828013e00ee004f85d58013e07ae004f86b18013e1412004f80278018e0e760063824a8018e0fee006383e98018e079a006381f88018e0792006381e28018e0782006381de8018e1b1a006380308018e0bbe006385bd8018e1b720063813a8018e1562006381998018e08920b788030c0f3400c303c90030c0f1400c303c10030c0ef400c30b130030c1a5400c303bb0030c0efc00c303c30030c0f1c00c309dd0030c2e9400c3007b0030c01c400c303db0030c282400c308650030c069400c305dd0030c2b8400c30a750030c2ac400c303e30030c370c00c301830030c060400c303e70030c06440939004f81698013e03ee004f84ee8013e174a004f80828013e00f2004f803b8013e1756004f82188013e07ba004f81ec8013e07ae004f86b18013e1626004f85048013e06ea004f80278018600a20061802d80186186a006180308018e078a006381e48018e079a006386f78018e193a006385908018e048e006383ff8092200c309dd0030c2e9400c301050030c10c400c30c350030c07a400c30b130030c1a5400c300010030c0e8c00c300770030c01cc00c303d70030c0bd400c302050030c282400c303c10030c0ef400c305df0030c1e3c00c305150030c143c00c305d10030c339c00c3068f0030c2ac400c303f90030c0fbc00c3093b0030c1d3400c30b290030c1c1c00c301d70030c075400c307fb0030c1dac095d005b81ee8016e06ea005b821c8016e07b2005b80008016e1626005b83528016e0086005b81268016e1b72005b81b38016e0832005b81ab8094a00a3040d0028c15a400a302d30028c358c00a30b130028c282400a306cf0028c179400a3024b0028c1e3c00a3051502874013e07ba004f81ba8013e0002004f81d18013e13ba004f85d28013e020a004f80738013e1756004f82188013e07ae004f81028013e10ca004f83898013e0082004f80218013e186a004f80768013e009e0051843980146113e0051836b80146097e0051810a80146041a08188027c2194009f01930027c0f74009f03750027c2c4c009f06950027c0eec009f03bf0027c0f0c009f03c70027c0004009f03a30027c2774009f0ba50027c0f64009f0a090027c0f34009f03f10027c0f24009f01a50027c0f14009f03c10027c0ef4009f05dd0027c2b84009f0a750027c0fe4009f03e30027c0d5c009f03650027c1d5c009f01ab0027c05b4009f01830027c0604009f07030027c1224009f049d0027c06fc0ecd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b86b18016e1412005b802d8018e007a006385378018e07fa006381e28018e0792006381e68018e085a006386f78018e07aa05468030c217c00c309dd0030c2e9400c300770030c01cc00c300710030c01d400c303d70030c0bd400c304310030c0eec00c30dd9069f4016e108a005b842f8016e1ac6005b853b8016e047a005b8689809fa009f00150027c1034009f05690027c0004009f03a30027c07dc009f09dd0027c2e94009f01050027c0f5c009f02f50027c10c4009f08030027c0f74009f03db0027c0814009f0d630027c125c009f00390027c067c009f00230027c1294009f0de70027c026c009f020d04fe400e6081a003982b4800e61412003980108329a00470d630011c125c0047) (ReplayFast.packedGroup 2 0xb70845002dc103400b70569002dc277400b70ba5002dc041400b70431002dc000400b70205002dc358c00b70a09002dc016c00c70ae30031c1d2c00c707510031c151c00c70b230031c21d400c705a90031c16240501005b84228016e13ba005b85d28016e020a005b803b8016e0002))))
def a18 : List (Nat × Nat) := [(10,0xd5e1c407f03e01aa0c004e0200082011), (12,0x6882fc87101fc0e006a830015c09d0400138082011), (16,0xd5e1c407f03f01c008003c8150082011), (17,0x1c407f03f41f00e006a830013a0840400138082011), (28,0xd5e1c407f03f01c00c00400150082011), (39,0x1abc3880fe07c03801aa0c00420200082011), (40,0x1abc38817e08f03f81aa09e04e02000e0041), (45,0xd5e5f90e203f81f00e106002b813a08003e0150082011), (48,0x17e03880e10540274082011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa30003c2c4c000f06950003c2774000f0ba50003c01fc000f00790003c01cc000f00710003c0f64000f03d70003c2824000f03bd0003c0fe4000f05dd0003c300c000f00070041c1aec010703b30041c1dbc010700470041c359c010705390041c0b640841000b80058020e078a008381e48020e079a006f86f5837b200db06af0036c2c4c00db06950036c0f7400db06930036c0dd400db03d90036c0da400db00010036c0e8c00db01f70036c0e0400db09dd0036c2e9400db007b0036c200c00db04390036c0f5c00db0d630036c2a7c00db0a090036c277c00db04190036c210400db04870036c0e6400db03970036c0e6c00db04810036c1adc00db02110036c050400db01ff0036c066c00db006d0037c1c4c00df07250037c11e400df020f0037c079400df09ef054a401b60d26006d8000801b607ba006d81ba801b60872006d81ec801b606d2006d820c801b60736006d81cb801b60702006d8420801b60732006d835b801b60336006d80ff801b60746006d8240801b60422006d8589801b60d2a006d81dd801b610c2006d80fb801b6040a006d8504801b60016006d843a801b6078a006d84f7801b6079a03c88032c277400cb0ba50032c01ec00cb00710032c0f6c00cb0b130032c282400cb06a50032c09c400cb02670032c095c00cb00a306db401460d5e005180278014607ba0051800a801460d26005181ba8014607b2005181b4801461412005184238014610c20051810980146081a005182b480146103600518000801460746005181c08014613ba005185d280146020a005181eb8014605ea005182188014610060051821c80146040a005181c9801461ac60051854f801460352005181ab80146165200518554801460d0e005181c38014607160051824d8014608e600518240801460d6e005180a08014602860051810680146035e005180d880146037e005182f6801460836005183b3801460e46005183fa801460e1e0051838480146080e005181a2801461296005181008014608ca0051826b80146003a005180bf8014601460051810781732009f0b130027c1a54009f03bb0027c0efc009f03c30027c0f1c009f03dd0027c0054009f06930027c0dd4009f08610027c1034009f05690027c07dc009f09dd0027c2e94009f01050027c01dc009f04310027c0f6c009f00010027c0814009f0d630027c2a7c009f05a50027c1b3c009f05e50027c379c009f026f0027c0144009f03cd0027c0fc4009f05870027c1abc009f03c90027c1c34009f05a90027c0f14009f020f0027c0f04009f000b0027c203c009f03bd0027c013c00cb02510032c121c00cb0dc70032c277c0bb9004f81e48013e078a004f81e08013e077a004f80008013e0746004f84ee8013e174a004f805a8013e00e6004f81ee8013e07b2004f81eb8013e1626004f85048013e025a004f82f68013e1652004f82758013e0ff6004f80998013e0e120db0800ac1034002b0569000ac0004002b03a3000ac07dc002b09dd000ac2e94002b0079000ac01cc002b03d7000ac0bd4002b0bab000ac10c4002b0803000ac0f74002b03db000ac0814002b0d63000ac0054009f03730027c0d4c009f0b290027c0194009f04970027c00e4009f004f0036c175400db08dd0036c067c00db035b0036c05cc00db014d0036c129400db0b270036c128c00db04a10036c083400db01b10036c07ec00db01d10036c326400db03bf0036c0f0c00db03c70036c01b400df03df0037c1d2c00df07510037c151c00df06150037c10b400df03f50037c173400df009d01f3401b6174a006d8082801b6016a006d803d801b600e6006d8218801b61006006d81ed801b607b2006d81eb801b61ac6006d8504801b61162006d81e6801b60792006d81e2801b60782006d8036801be1816006f81fc801be0a36006f834e801be0f4e04c48036c103400db02f50036c358c00db0a090036c1b3c00db0aad01fa401960002006581d180196002a006581a98019607ba006581b980196165200658206801960ad2006580fb8019613ba006585d280196020a006580738019600f2006580398019607ae0065817a80196086200658102801961ac6006585048019610be006584228019600ca006d8571801b60e96006d83a8801b60a8e006d830a801b60d0a006d82c4801b604f2006d811b801b61a06006d8301801b60a2e006d8142801b6050e006d80fd801b6154e0ca68023c011c00db004503ce401960002006581d18019606a6006581ee8019606e6006585948019600c2006581df801960786006584228019610be006581bf801961092006581698019603ee006584ee80196174a006580828019600ee006585d5801960862006581eb80196040a006585048019600ca006d8033801b6186a006d8035801b60f1e006d828a801b61bde006d8287801b6079a006d8673801b60792006d81e2801b60782006d81fc801b60d3a006d853a801b619c2006d81f1801b603f6006d80b68128a00d703d70035c03b400d709dd0035c2e9400d701050035c10c400d70c350035c01e400d70bab0035c0f6c00d703d90035c000400d702050035c2c4c00d708a10035c01a400d703c10035c0f1400d703c90035c0f3400d708730035c168c00d70b210035c1b5c00d704470035c08cc00d700f7031c401a6077a006981fc801a615c205e28033c277400cf0ba50033c01e400cf00770033c2eac00cf04310033c0f6c00cf0a090033c0f5400cf05470033c276c00cf042d0033c0f3400cf03c90033c0f1400cf03c10033c0ef400cf03f90033c2b8400cf08f70033c278c00cf00050033c1a6c00cf05e30033c223c0b1900658206801960ad20065816980196174a006580828019600ee006586b180196141200658367801960bca00658031801960f1e0065828a8143a00c70d630031c1b3c00c70ba50031c020400c700790031c01cc00c704310031c200c00c703db0031c0f5c00c70a090031c1d2400c702770031c08d400c707370031c333400c70a710031c14640ed9) (ReplayFast.packedGroup 3 0x8730042c11541a35008381dd8020e077e008381e18020e078e008381eb8020e05ea008384ee8020e0862008384018020e079a008381f38020e07920083804f8020e078a008386798020e001e0ab08036c0f7400db03750036c0f6400db03690036c0e8c00db03810036c10e400db03d70036c106400db08410036c176c00db03970036c050c09010051802780146002a00518430801460016005180fb8014613ba005185d280146020a005184018014607ba005181ec8014607ae0051800080146040a0051854f8014600a2006d8389801b600da0083824d8020e0ef2008381008020e003a008380038020e0782008381e28020e0792008381e68020e085a008384398020e1a36008381ea8151a000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb130032c1a5400cb03dd0032c1a4c00cb03750032c0f6400cb03690032c218400cb00010032c0e8c00cb01f70032c277400cb08030032c10e400cb03d70032c081400cb01e30032c06a400cb03570032c2ca400cb07ff0032c04b400cb06870032c0e1c00cb038b0032c17b400cb06b70032c073400cb01af0032c0194010b00830042c163c010b) (ReplayFast.packedGroup 0 0x32c07a400cb))))
def a19 : List (Nat × Nat) := [(3,0xbf41c405402701300800388184082011), (5,0x3880fe07003541800ae04e0200082011), (10,0x6af0e203f81f00d50600200082011), (35,0x25011805b81dc06e0300148080032011), (39,0x1abc3880fe06a830013808404001c0082011), (40,0x1abc3880fe06a830013e09c0420200082011), (49,0x6af0e205e015009e04c02000f2070032010406001e), (50,0x7101fc0f906a830015e0a904e01c4082011), (51,0xd5e1c407f03841800a804f026010007e03c81c4082011), (52,0x2fd17443880a804f0260100079038810403c011), (53,0x1c407f038415009e04c02000fe079038810403c011), (54,0x7101fa0f90728354140099), (55,0xd621c407f03801800ae04e0200082011), (65,0x1ac0ba21c406603000e204101700a0022008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5800080016040a000585d5800160862000581eb800161ac60005862c8001613ba000585d280016020a0005845880016079a0005805a80016002a000586c88001607c6000581e480016078a0005824b80016078e000581e580016081a000580048001601fa000581ee8001607260005854f8001606ae000580d580016022a00058559800160916000580f080016025a000582428001610ea000581fe800161bd2000581b8800161a16000581fa800160032000583e080016193600058662809d200070b130001c1a54000703bb0001c0efc000703c30001c0004000702050001c2eac000704310001c0f5c00070d630001c0f6400070c590001c277400070ba50001c0414000708b10001c0f3400070d910001c0f8c000703c90001c0f14000703c10001c0ef4000703c70001c0f2c000700e70001c01e4000702f50001c2824000703f90001c278c000700c30001c000c000b00050011c13c4004700230027c366c009f03f10027c2fbc009f07030027c0ed4009f01cf0027c2a941b41002381dd8008e07b6002381ec8008e07ae0023843a8008e07fa002382ca8008e1a160a6c800cc0e8400330367000cc0e4c00330d63000cc2a7c00330357000cc06ac003305e7000cc045400330ab3000cc22b40033048b000cc04b400330489000cc06c4090900158589800560d2a001581dd80056077e001581e180056078e001581e58005607ae0015817a800560862001581ee8005607b6001586b1800561412001583678005604e6001583e98005604de001585e6800560e76001581ba82b5a001309dd0004c2e94001300790004c01cc001304390004c0f74001303d90004c000400130b130004c0e8c00130009000ac0f2c002b03c7000ac0f0c002b03bf000ac0eec002b0695000ac0dcc002b0353000ac2ca4002b0015000cc0da400330693000cc1f340033019f000cc128c003301fb000cc0624193100158589800560012001581e580056078e001581e180056077e001581dd800560d2a00158000800560746001581ee8005606e6001581a980056165200158030800560a4e001581c08005613ba001585d28005600fa0015803d8005600f2001580398005607b6001581c98005614120015800a8006619320019834e800661bb20019800c8008e03f6002386668008e1b5e002380b98008e09460023816b8008e17be0023834b8008e033e002383cb8008e0a520023808e8008e09c20023836f8147a002b03cb000ac0f1c002b03c3000ac0efc002b0001000ac0e8c002b03dd000ac2c4c002b03bb000ac1a54002b0373000ac0d4c002b0b29000ac149c002b09dd000ac2e94002b007b000ac01e4002b03d7000ac0bd4002b0803000ac10e4002b03d9000ac277c002b0367000ac0054004705290011c1f34004706db0011c314c0047052b0011c14740047019d0011c061c094500198589800660012001981e580066078e001981e180066077e001981dd800660d2a00198000800660746001981ee8006606e6001981a980066165200198030800660a4e001981c08006613ba001985d28006600fa0019803d8006600f2001980398006607ae0019817a8006607b6001981c980066153e00198504800660d3a001984e5800661bb2001982b380066199a001986d78006613c20019816b8006617be0019834b8006609ae001983cb800660a520019808e8006600460019828f8006609c206de800ac2c4c002b03cb000ac0f1c002b03c3000ac0efc002b03bb000ac1a54002b0001000ac0e8c002b03dd000ac0dcc002b0353000ac2ca4002b0061000ac358c002b0497000ac149c002b01f7000ac2774002b0ba5000ac02d4002b007b000ac01e4002b0077000ac01c4002b03d7000ac0bd4002b03db000ac0f64002b0a9f000ac2824002b01d9000ac277c002b0b27000ac35e4002b0529000ac0e64002b0755000ac147c002b06bd000ac002c002b073b000ac35d4002b0d6f000ac1f54002b0abf000ac1884002b0773000ac36d4002b0b6f028e4002e033e04a48004c0004001303a30004c277400130ba50004c02d4001300790004c01cc001303d70004c0bd4001304310004c200c001304390004c0f74001303db0004c0f6400130d630004c2a7c00130a090004c1034001300150004c2184001303690004c1a4c001303750004c013c0013000b0004c0d4c0013019f0004c2bf4001307cd0004c1ff400130b290004c1ae40013047f0004c077c001304a30004c121c0013014d0004c07ec001301850004c0624001304a10004c3264001301d10004c0efc001303c30004c01440013001b0004c0f34001303c90004c0f8c001300190004c0f14001300a10004c170c001301e90004c33cc001308e70004c00240d39001b82168006e0b1e001b82a38006e0146001b82668006e08aa03d4800cc005400330001000cc013c0033000b000cc0d4c003303a3000cc1a4c0033019f000cc0f6400330369000cc0f7400330375000cc10e4003307cd000cc128c00330189000cc277400330ba5000cc01cc00330b29000cc01e4003301fb000cc3264003303bf000cc0f0c003303db000cc1ae40033047f000cc0534003304a1000cc074400330185000cc218400330071000cc2824003303c9000cc0f8c00330019000dc0f14003704f9000dc006c07f9005184ee80146174a0051805a8014600e6005180388014607ae005186b1801461412005182d2801460d9e005181e68014607ea005186d88014607c60051844a808ea009f03dd0027c0f64009f035b0027c0d5415f9000b800a8002e10c2000b80058013e0d26004f80fb8013e13ba004f84018013e07ae004f80008013e040a004f854f8013e009e005180288019608e2006580368019600ca00858042802460782009181e2802460792009181e680246085a009182c78024610e6009182a38024607aa0091822a8346a010b0a090042c211c010b040d0042c2774010b0ba50042c0414010b00010042c0814010b0b130042c0ef4010b00070042c177c010b08510042c17c40039) (ReplayFast.packedGroup 3 0x581ab8001607ba000581c9800161ac60005854f800160742000581ba800160bce0005859480016115a0005826d8001609120005808980016036200058245800161832000580988121200070bab0001c277400070ba50001c02d4000701050001c0f64000704310001c3164000700150001c0004000702050001c0f5c00070d630001c22c4000703cd0001c0f24000703c50001c0f0400070b130001c1a54000703bb0001c0efc000703c30001c0f1c000703cb0001c03f4000700790001c10e4000703dd0001c2824000703670001c0014000703f90001c000c00330b1b000cc0d6c00330351000cc0e840033037501b04001607b2000581b38001616260005834a800160776000581df800160786))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9dd0001c2e94000701050001c02d400070bab0001c0f5c000700010001c081400070d630001c2824000704970001c22c4000703cd0001c0f24000703c50001c0f04000703bd0001c005400070d910001c0f8c000700030002c1774000b0ae10002c0fe4000b0005000cc1cec00330021000cc151c003303050538400160356000581ec8001606ca) (ReplayFast.packedGroup 1 0x1c2c4c000706950001c0eec000703bf0001c0f0c000703c70001c0f2c000703d90001c10c400070c590001c00240007))))
def a20 : List (Nat × Nat) := [(1,0x1c407f03e01c00c004e0200082011), (4,0x7101fc0d50600200082011), (5,0x4001fa0f4076035417609d), (13,0xd6216007f03801aa0800388160040011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f803c8007e07ae001f817a8007e1756001f82188007e07b6001f81ec8007e040a001f85048007e002a001f81e58007e078e001f81e18007e077e001f82938007e0a52001f839b8007e0d62001f80078007e1842001f83308007e098e001f84908007e0bca001f80228007e041e04d0800ac358c002b06cf000ac1034002b0db301fa400161ac6000582d280016079a000581e480016078a0005836780016174a000580828001600f6000581eb8001615260005854e80016081a000583e9800161af2000581fa8001607be0005861280f52000700090001c277400070ba50001c01ec000700710001c10c4000708030001c0f6c000703d90001c0f5c000700010001c358c00070b130001c2824000706950001c3164000703bb0001c0efc000703c30001c0f1c000703cb0001c000c000b0005000ac007c002b00150012c1cec004b07f70012c00fc004b05470012c0f34004b01e90012c0f3c004b03c90012c0f14004b03c10012c0ef4004b05dd0012c3634004b0ae10012c29d4004b0cb70012c29c4004b0d9f0012c2ac4004b03f90012c0f8c004b03050012c07f4004b03f10012c370c004b01ab0012c0fcc004b09c90012c0604004b03e70012c05d4004b016b022240056003e00158002800560006001581018005607b2001582188005618b2001584ee80056174a001580828005600ee001585d58005607ae0015800080056040a0015850480056002a0025802180096186a0025807680096004200258216800960b3e00258439800960b46002583eb800960b4e0025826880096088e0025819a800960622002586f78008a004301e90010c2c4c004306950010c0eec004303bf0010c0f0c004309dd0010c2e94004303d90010c000400430a090010c0f34004303c90010c0f14004303c10010c0ef4004305dd0010c2b8400430a750010c0fe4004303e30010c04b4004305e70010c2fc4004301cd004140056003e00158002800560006001581018005616260015834a800560776001581ec8005608620015862c8005613ba001585d280056020a001585d5800561006001581eb80056000200158102800561ac60015843a80056002a002180ee800860042002582168009614d6002582a38009604ba002581168009601da0025826880096196e002583ec80096146e0023833e8008e0b36002384698008e062a056e8010c0054004300010010c081400430b130010c1a54004303bb0010c21d4004303dd0010c0dd4004303bf0010c0f0c004309dd0010c2e94004300e70010c0f34004303c90010c0f14004303fd0010c00c400430d810010c06540d05001f80028007e0006001f85898007e0d2a001f81dd8007e077e001f81e18007e078e001f81e58007e07b2001f82188007e18b2001f84ee8007e174a001f803c8007e00e2001f81eb8007e05ea001f80008007e1ac6001f85048007e10ca001f81b38007e003e0021839d800860fee0021801f80086079a002181e480086078a002181e080086077a002182ef800861b1a002186cb800861b72002181f18008607f2002180d580086022a002181ab80086025a048c800fc2194003f0b13000fc1a54003f09dd000fc2e94003f0105000fc10c4003f03dd000fc0f5c003f0001000fc0814003f0d63000fc085c003f03a1000fc0dd4003f0015000fc007c004300210011c10b4004708730011c3274004705470011c29ec00470a730011c06c4004700ed0011c134400470215040c4008610ca0021800a80086003e00218589800860d2a002181dd80086077e002181e180086078e002184ee80086174a002185d580086079a002181e480086078a002181e080086077a002181fc800860bbe0021858c800861b72002181f1800861b52002186d380fc2003f06bd000fc0f74003f0375000fc0004003f03a1000fc2c4c003f0695000fc0eec003f03bf000fc0f0c003f09dd000fc2e94003f0105000fc039c003f03d7000fc0bd4003f0bab000fc10c4003f0439000fc0f6c003f03d9000fc0814003f0393000fc358c003f0357000fc17cc003f07ff000fc04b4003f0ab3000fc0064003f042d000fc19f4003f0c9d000fc095c003f0255000fc02841b75001981ba80066078e001981e580066079a001981f1800660142001986df8006601820019810680066097a0019840c80066041e00198308800660296001981f8800660e0a04ea800ac0f74002b0375000ac0004002b03a1000ac2c4c002b0695000ac0eec002b09dd000ac2e94002b0105000ac039c002b0431000ac0f5c002b0205000ac21d4002b003d000ac0974002b03fd000ac30d4002b00ed000ac1344002b03c5000ac0854002b03c9000ac2064002b03cd000ac0834002b089f025f40016000600058589800160d2a000581dd80016077e000581e180016078e000581e58001607b2000582188001618b2000584ee80016174a000580828001600ee000585d58001607b6000581eb800160002000586b1800161412000582d2800160d9e0005813980016079a000582cc8001607920005801280016078a000581e080016077a00058002800560082001582ee8005614e20015829a800560f32001582ef80056022e02688002c358c000b05a50002c0f34000b03c90002c0f14000b03c10002c0ef4000b03dd0002c2824000b0b130002c1a54000b03bb0002c0efc000b03c30002c0f1c000b03cb0002c1f4c000b073b0002c0dd4000b00010002c0e84000b09dd0002c000c000b02730002c1664000b00250002c0f64000b04310002c3164000b03d70002c03b4000b024f0002c1d1c000b06cf0002c080c000b042b0002c2e94000b01050002c01fc000b00770002c0bd4000b0bab0002c2074000b08030002c10e4000b03db0002c2a7c000b08650002c0d9c000b024b0002c1e3c000b0ab90002c0cd4000b077d0002c368c000b0a910002c13ec000b030f0002c2c54000b02630002c1004000b00ad0002c077c000b02690002c0d84000b0da50002c2fbc000b03510002c00ac000b03b50002c007c13e1) (ReplayFast.packedGroup 3 0x1f84ee8007e174a001f803e8007e00ee001f81eb8007e05ea001f85d58007e07b2001f85048007e1ad2001f86b68007e0f4a001f83bf8007e015e08048002c000c000b034f0002c0f64000b03670002c219c000b01d90002c358c000b04970002c0f74000b03730002c0024000b09dd0002c2e94000b00710002c10e4000b03db0002c0004000b0a090002c0e84000b05130002c1754000b06b90002c2ca4000b0b270002c2084000b09ed0002c12a4000b01df0002c0d64000b02150002c0524000b014b0002c0014003f001f0012c1d3c004b02cd0012c0a3c004b0b7701504007e1ac6001f854f8007e0002001f81d08007e1652001f82438007e13ba001f85d28007e020a001f805a8007e00f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f81e58007e078e001f81e18007e077e001f81dd8007e1af2001f86da8007e003e002b828f800ae004a002b8293800ae1632002b85bb800ae0a3a002b84f6800ae17de002b85b9800ae09c2002b854d800ae0e66002b808881c0a004b03c70012c0f0c004b051f0012c0f64004b03930012c2f1c004b03570012c04b4004b0ca90012c2acc0a39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x580388001607b6000581ec8001607ae00058000800160726000586b1800161412000580ec80016069e000580028007e0e76001f86ba8007e1ade001f83e98007e157e) (ReplayFast.packedGroup 0 0x1607ba000580018001606e6000580048001613ba000585d28001600ee))))))
def a21 : List (Nat × Nat) := [(1,0xe203f81f00c004e0200082011), (2,0x3880fe07c038018009904001c0082011), (10,0x35785f82f016007f03f41c00c005e02000f207002080f8076037), (12,0x35819742e00fe07e83d01c20c805f02ec15e0a904202000f207103200ec060011), (16,0x35807101fa0c0057827013008003c81c4082011), (17,0x35881fc0f606002f81580a801e), (18,0x6862aa07102200fc07282a413206101800b803e011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xed0008c1454002303bf0008c2454002303c30008c0f1c002303cb0008c1444002303350008c1df400230da30008c0c3c00230a910008c13ec0023044f0008c1004002303e30008c003c0023023b0008c1bac0023002d0008c35dc00230cf50008c12cc0023001104f64003e0002000f81d08003e1ac6000f82d28003e079a000f81e48003e078a000f84ee8003e174a000f80388003e07ba000f81ec8003e0722000f85048003e03c6000f80968003e1272000f85588003e17e2000f84f68003e001e003180e6812ca003f05a5000fc0f34003f03c9000fc0f14003f03fd000fc1c5c003f03bb069f4001613ba000585d28001600f60005803c8001600e6000585d5800161ac60005850480016000a001f800f800c60e76003186ba800c61ade003183e9800c6122a0031855f800c607960031856e800c6078e00318214800c6078600318053800c61a560031858e800c60a2e0800800fc0014003f0d63000fc125c003f0003000fc0024003f09dd000fc2e94003f00b5000fc0f74003f0001000fc2824003f03a1000fc144c003f05d5000fc2084003f09ed000fc007c00630031001fc0f7c007f02cf001fc0b34007f0243001fc1f54007f009d001fc1e7c007f0577030f400c603f2003186b1800c61412003184f6800c60002003181d0800c60d9e003181ee800c606e6003184ee800c6174a00318082800c6016a0031803c800c600e6003185d5800c60862003181ed800c607b2003181eb800c6002a003181e5800c6078e003181e1800c6077e003181dd800c60d3a003185b8800c60a3a00318015800c61bb200318293800c6164a003181fa800c60ea60dac8015c0efc005703bb0015c1a74005701e90015c0f74005703730015c277400570ba50015c01cc005703d70015c0bd4005704310015c200c005703d90015c000400570d630015c2a7c00570a090015c078c0057012d0015c2ca4005708010015c2fc4005701d50015c003c005701cd0015c1c2400570cf30015c3024005704af0015c0484005707e10015c2f6c0fb9001f80048007e0002001f81d08007e07ba001f80018007e1ac6001f824b8007e0a26001f84108007e03f2001f85048007e0baa001f84f68007e000a001f84ee8007e174a001f80828007e00fa001f81ed8007e07b2001f81eb8007e040a001f800f800ae0e96002b8167800ae056a002b8634800ae0f1a0660800fc0f74003f0373000fc2774003f0ba5000fc0414003f00b5000fc2eac003f0431000fc0f6c003f03d7000fc0054003f03cb000fc0f1c003f03c3000fc0efc003f051f000fc0eec003f069d000fc00ac003f0b1d000fc23cc003d002b86b1800ae0d9e002b8004800ae13ba002b85d2800ae00e2002b8504800ae07ea002b83a2800ae0ae20d72800fc2774003f0ba5000fc02d4003f0081000fc01cc003f03d7000fc0bd4003f0431000fc358c003f0a09000fc2c74003f00a7000fc2dd4003f009d000fc2a8c003f0aa1000fc29f4003f056d000fc35c41085) (ReplayFast.packedGroup 4 0x9dd0007c0f5c001f02f50007c2e94001f00750007c01c4001f00730007c01dc001f00030007c0014001f05a50007c0f34001f03c90007c0f14001f03c10007c2114001f0d830007c007c001f06bd0007c0f64001f03dd0007c0024001f0d8f0007c1b3c001f01050007c0204001f0bab0007c200c001f03db0007c0004001f02050007c2824001f00110007c32dc001f0b710007c00b4001f03bb0007c0efc001f03c30007c0f1c001f03e30007c0f2c001f07d30007c344c001f0a710007c29cc001f00630007c3454001f00f70007c03b4001f000f0018c0794006306d70018c074c0063020f0275400b6108a002d86b1800b60b4a002d81e6800b60792002d81e2800b60782002d84ee800b6174a002d8040800b600ee002d8039800b600e2002d803a800b607ae002d817a800b60862002d8401800b607b6002d8589800b61412002d8450800b61a7e002d83ee800b60eca002d85f0800b60c6e002d853e800b611e6002d86e4800b60e6a002d8421800b612760dc48008c358c002304310008c2774002303d70008c0bd400230ba50008c01d4002300710008c01cc002300770008c000c002300050008c1694002303cd0008c0f24002303c50008c0f04002308450008c360c0023001f0008c0f64002303dd0008c002400230d8f0008c0ef4002306cf0008c041400230bab0008c2074002308030008c28240023069d0008c10a4002305e30008c0914002307190008c0eec00230add0008c1e3c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f86db80a72006303d70018c30941b79000f84ee8003e174a000f80828003e07ae000f858f8003e18f603d48002c000c000b00090002c2774000b0ba50002c01dc000b00730002c01c4000b00750002c0f5c000b02f50002c10c4000b03dd0002c0f64000b0d630002c2824000b00050007c363c001f00110007c003c0063073b0018c1f4c00630abf0018c0f2c00630d3f0018c0f1c006303bb0018c0f0c077d001184228004613ba001185d28004600fa0011803d8004600f20011803b8004600e6001180388004600ea001181eb8004605ea00118218800461ac6001185048004615c6001183a780046048600118147800461a7e001183b280046199a0aae8007c085c001f0d630007c10c4001f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc2d001fc0f0c007f03bf0294400c6000200318102800c6175600318218800c607ae003186b1800c613ba003185d2800c6020a00318458800c6079a003181e4800c6078a003181e0800c600f60031803b800c600e20031817a800c607b600318504800c6081a00318018800fe07aa003f82a3800fe112e003f81fa800fe1b72003f8051800fe0a36) (ReplayFast.packedGroup 0 0x1fc0f2c007f052b001fc0f1c007f))))))
def a22 : List (Nat × Nat) := [(2,0xe203f81f00c004001c0082011), (7,0x35797403880fe07002000f4079038810405e011), (8,0x1c407c038413a09803c01c0082011), (15,0x71023c11c08c04401e00e105702740e003e01c00c005c011), (21,0x18d03880f4070035c1980c906002bc15209d04c0134082011), (22,0x2e807101c20af04e82600f207002b0104032011), (24,0x1abcba01c407f03801980ac05402000f4079038810403e011), (31,0x35704b01980ac03880f0048011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1814 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1814 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1814 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1814 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1814 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1814 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1814 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1814 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1814 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1814 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1814 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1814 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1814 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1814 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1814 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1814 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1814 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1814 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1814 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1814 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1814 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1814 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1814 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1814 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1814 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1814 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1814 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1814 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1814 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1814 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1814 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1814 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1814 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1814 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1814 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1814 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1814 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1814 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1814 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1814 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1814 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1814 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1814 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1814 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1814 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1814 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1814 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1814 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1814 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1814 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1814 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1814 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1814 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1814 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1814 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1814 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1814 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1814 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1814 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1814 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1814 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1814 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1814 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1814 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1814 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1814 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1814 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1814 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1814 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1814 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1814 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1814 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1814 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1814 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1814 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1814 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1814 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1814 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1814 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1814 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1814 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1814 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1814 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1814 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1814 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1814 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1814 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1814 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1814 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1814 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1814 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1814 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1814 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1814 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1814 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1814 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1814 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1814 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1814 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1814 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1814 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1814 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1814 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1814 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1814 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1814 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1814 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1814 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1814 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1814 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1814 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1814 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1814 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1814 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1814 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1814 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1814 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1814 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1814 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1814 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1814 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1814 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1814 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1814 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1814 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1814 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1814 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1814 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1814 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1814 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1814 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1814 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1814 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1814 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1814 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1814 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1814 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1814 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1814 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1814 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1814 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1814 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1814 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1814 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1814 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1814 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1814 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1814 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1814 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1814 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1814 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1814 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1814 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1814 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1814 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1814 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1814 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1814 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1814 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 58, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1814 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10234) : outRef i%2≠0 → outRef i/2<1814 ∧ newAt (outRef i/2)=i := by
  by_cases he0_80 : i<5120
  · by_cases he0_40 : i<2560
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
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
        · by_cases he50_55 : i<3520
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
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
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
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
        · by_cases he70_75 : i<4800
          · by_cases he70_72 : i<4608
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
  · by_cases he80_120 : i<7680
    · by_cases he80_100 : i<6400
      · by_cases he80_90 : i<5760
        · by_cases he80_85 : i<5440
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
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
        · by_cases he90_95 : i<6080
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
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
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
      · by_cases he100_110 : i<7040
        · by_cases he100_105 : i<6720
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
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
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
        · by_cases he110_115 : i<7360
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
    · by_cases he120_140 : i<8960
      · by_cases he120_130 : i<8320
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
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
      · by_cases he140_150 : i<9600
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
          · by_cases he145_147 : i<9408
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
          · by_cases he155_157 : i<10048
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10234 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10234 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10234 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10234 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10234 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10234 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10234 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10234 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10234 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10234 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10234 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10234 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10234 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10234 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10234 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10234 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10234 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10234 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10234 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10234 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10234 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10234 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10234 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10234 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10234 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10234 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10234 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10234 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 22, newAt (1792+i.val)<10234 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1814) : newAt i<10234 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he21_25 : i<1600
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
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
