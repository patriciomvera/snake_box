import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x98ce625985505347dc36f47cc36d47c263d98ca62498502e84284203426420042586fd1ae072b2cce631988e613988a612107cc6a319435b318a61128d0a4228d81ef28c856415c41d80cd4563156c55a0cb8418109013104c0419105441404b412c0c882d30b902d90b542d4049c1c1 else (if page < 2 then 0x36ccdbb36ad71660c0c053054c045b117f2300c8ce23448d523356ba234170a5ada65d15516d999716db5b5d6d55b5020d59ac17b59126653a794904cea664996a64198d8c744800c6f56451fe993a640989c9fc29250a429110a32154861221d14c996264d98fe634989a616993263e else 0x9a7269b9a5a66c998a65698ba69a9a5668d9a2a67799c666b9986655992263b98b583e6101901655d97a56855af56815b29a5267099aa660995264798ea62c60958ef60a18f065694d8531d4d7536d35b5e4d2a85c851b44706668997a63898717c35e0177e60f0dad36d0dbc36b171a)) else (if page < 5 then (if page < 4 then 0x56f15be57215bd7dd54e753b14e453994ee7b8def57c0225374662ea74562e58ad1c8f7001bfe796de8a7aa617677f5f9182b5d8d7d61d8b82bdd0073fa0a77211f857e4dbe66f91f867609c7277f9cea73a1d8e6c75b1b6c69b167369cd8735dc7a7225c7b6c35b0a6c25bb9626d89f else 0x95de57997da3698dc65728ca6331955a5dc8cda5598b225308b4652b97662d394ba5e587f61fe86ce1ba86ca149851a54e961e54d954207c94825237c8e51f95325197c8655f94725455d465075ebe4ed93add1c7019b81599db8093bdb7f599a4e9939a4e586461a08d5609356fd5c6) else (if page < 6 then 0xc8412b9b566c5937563e66d19a7666997b65e595c6561942643590363ed8f163998cf62a5856610582960617fc5f456e358dd40d4df52bc48211c942c905f3f34ee036fcc7c3068a5127388fa16184310de42f1060a5cb97325fb973649f980a45191764508fb63f68e8639f8e923a0 else 0x7d8a58993ddf6193da583961a58258e613990ba1298c6a0598f060508ad9f4188cdf5a91f5f5e88be22e6db222b889db696cfdf596cf5f556cf1cec7365cd67345bb76cf9b1363258c8655194942b58de31e57f35230bf4468c9cd41789c24150170414416f413c9c005509bd054c9bb))) else (if page < 10 then (if page < 8 then 0x26a89a926a09a72695317498113f624576263558c05c1d8f401596b365a997690ad56e8ef9486668d9959b326c49b0e6c29b026bd9af26bb9aea6b700b960a30f9b8e8dae4190eac9e33db8f695855f6f6ebe58a977e58b977a2f289762329776231976a5d8976e5d7966a5097d824f8 else (if page < 9 then 0x87b23908e523929051c2e925649976bd9d16ec226a8bf5d60756a212676d9e8613828f5e09ec452b55894aca6cf936229f886408c8ecd5ca755617893d11c38b2e6c859a4d1729e59d900a019987c5491756203457818b19b1978c27ecc3d6d7a0ce859dcc594c5cc293fa59326b89af else 0x57895df0eb450f3de4f6a0a6d01740c83eb0fa43f2544040b087822112704a61420506149821d09b03ac0ecdb599151db47d35f356e3e1ee95cc2707831d3092a234091dde0d6c1622075d5cc68b75e207189d7275e42a6832a0cd703223e8e5e5748e3e1680ffa1ea7199c297065d23)) else (if page < 12 then (if page < 11 then 0x898f4e87a4c13085d7e05ad17635c2126245054824c650d90a202810d503745f5980590e43ba7ba15d941d03af0a81014050c11f0478a29316cc57317d1e83178a230474c5606e499793ce32c7b99bfb6bf1cf173b51b10fe9cad8219cbc6b19a605ed53f055f8da48b6ddb25455621 else 0x2cd96104db435278c15d362be2f55c78bdb268c2c09b25010256cbe13e2d4a52f703655f910a8429d2012ff43b7623c3bf0af43e06d557e11d502bc6d042991bd4b4d9b3438990380890ec58ae8c3a18420660d902201495f49cc97ce107725681e09b406a121ba122204d8aa5f5d7e2) else (if page < 13 then 0x1fe8862084c27e31141f71d9c702216d1d475150200f5433a5334b9e26449786d4d1ce41ba56b0aa9bee52f22c217285b28529013261c4cb0f249a2047021a09fc24840a558c365d58d0d1c4d9265847508504a40a791a8053103d4a7d29e2ff1150689c2351bc97756d5028a04fdf24 else 0x73ad35686a64a24d5dc868fbcba219f8b243950d183f80fe137059c1887482e1af9950119827108fa1db5ea51593d7885d1188dae3031b6208f4972963e3470f481ea305013e03b1c9a7ec536c142a58e755c0900fed0b462d080f0e2c28725780c40c082900f7844204e438e08fc198)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1b609924636294711cbd008d8fb36c81d076798d797085a76645dc9d0131ea26885a1d6889cb56e4da1f248da2466ea592764c09108b85132cdc22008e051c41809c1616484a67414af52a94c93ef8f7b086cef92c9a3915b35b51717d8ab3af496a8fccd9612d235d050a4dc8d95db6 else (if page < 16 then 0x954a4b3f096363f01f4b64759681645d689b1c0f512ccb9f3144448118613a53c438c457c4890a714920accbee0fd0b4636383f80a083cb3a44c1e53003576aa424285788661b481577dc0c122cf52a3454e0d88531d766fe46c55316185360c4c3775c8383e7135206481725021406 else 0x854defd7bedd4e7a025fd83f20d497aa3ab8abe36d86d624e95b994497561b696465a086c257b975196b8264fbf50926d36f85e632ff9b456acc7bc6ba90fb09ba23960da3d857558b348701cb8aa950878655f573de2d72efc4e6127a5c111fc87d792607183f55a82f5887f76c4c66)) else (if page < 19 then (if page < 18 then 0x61f9fb0302e55b1585b23154c54392a51eb43da3a71bfc7656f71b796209cf863397798988308673c81b418903f831a498326888c9ad44fe4388c180e886e55fa1ded67500802871627877e4463ed077287965ff793a3158c5a4592409fcc807e0023961ffd6aaa5fc16dde9a953de87 else 0x3e90a04012ca522ea4fc73ef11b558c9d747e2df250905d9c7da8fc63f2cfba061061b48763873655162812a0497d24f8d09f027a3a18fc5362ddfc53382f207a5b2410d9e2711c40c06a36345623578890c550f8651d0d0e49b85088c24a5e3994f1a2102a20d190f8cf04004daa38a) else (if page < 20 then 0x3e2814d3e5485321f0f3869884477d1dfd5463a5695759487030c0b390d40955a4843a570819669acd767ee0f7d280cf1c59e9a6c0624f1442f50e3436dead7c1dee489b1bb270bd8043e6cf17000182c5da9a466749e797eb1eb436f5e6b3121ae82cc83500d7dec168f61da7739e81 else 0x3bad89d22394ac09b473220a1a9a082d7a31dc54e353806bc1ae87032160769259da38418c34169514e28f446906d182ac8f35dd368451b63a68bcd1cdc6c32de03e48db21bb7aae3837be9b364cd9e950504348567a0910510faf6f64db853062d021497c8628207e57c87146ed11b0))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xed49d2467cf820e8cf801d1419d0f994d13e0c7e715603821cf47467ab90b080299fa1d002190e9117f1ae5b3b6d9dde282220ef81b0f11213e10f76b14ed6d61a9b84be0eb84b86e26d906fa2a6612512dcba153c84670169741541c05e044405552f948e1bacb350d91ac70100309 else 0x4d8cfb222f575a223488a02513e64d9a0d37b2d2651e55b480e542f437811801f7489e4d9459e067c5d91f488221c210fa1f6c8044d046fc1f8936422146f321823790e747da223d21e1f908301d20f8116cc3c306883dc2d257e63bb91673670ee7499c18b2eb071a079cd56356cef7) else (if page < 24 then 0x1e50bae220c73e1fc0bab02722ae0f647d51a9c7441adc8400be87ea1c64efa1dec27b21a02911de87782ec86e02208557113c13504e812102f00a002686bd1a046df1ab88e30bd441c1b7989310042ca11704691db42dc09412a420dcfa517e5de717da0db35f08bf1fb4bd220a47ef else 0x171c65d18d45e5195c651199467519dc61519e05af19c86262b10dec435cfed4becdfb4860cce43ccad03958cb22f809b2434129b37e8a102facb54266cd7e3bd05a017c05902fa0be2189e02c133240d8b34e894574baa21cc87a20c471d460471c09502f9093086c821d08721aa08c)) else (if page < 27 then (if page < 26 then 0x957a4ae92b64af5d9556a2adca6b299894844a900a400987129d8c922a58ddc4b8187a661587f658d8752ad5259495924b490d23e48dd13b44e594c6520b1b2c68b162bfcaf82bc56ad5aad69e33052ed5ccd7325a64d0f3434cfb33c97034b98e254c3d30b4c35970447512132c1137 else 0x7b9c474117c865224c0a620c847b64a970d15280ba4a099b266b99b102ec0c55fb59ac66a40ea140d06170708f380349900f0140208cc18a11a87aa69788572081adb92b140916686193e1c67992909c42271902344867a665113e4c55316344ce522c7c57b55a131444f5888664cea4) else (if page < 28 then 0x11352bb66ae4aa46186ea164c3a521e4ef0948a1de036c74e1d3474770994e1928c2ea21589df3660be466cd25d14413110fe44d16ca043b02a536e02886ab092c7dc3ba02510cec43725c0741094c7831e38d271488b31695c8f75278261202d9af49787861dfd1af5c4def93e10511 else 0x26d62dd52ba23f1279729047a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1a6e6681d3205e99a084f1cb4683450516399a266899a19522036668210515799a0ebd4d300ab4940bc9450115e77847f1309c5d81a9c662463e6681f68d362f4a2e601748131ed83b7863800025bd69951c0ed319944362ca50a2447c5e145607450006265775cf6077606d165ba444 else (if page < 2 then 0x99a266899a11a7203a66899a03d099a266899a266899a266838ca66899a26683b4266834c50cb1ca48631f28757235a66899a266810f424a17d666809548151caa66812c068799a07c999a1da499a1b8599a06d206805a099a09b499a266899a266806847c885626687fc473199a0722 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668145266899a266899a266899a266899a266899a266899a2668214c84744fe66899a26681b7e66899a073799a266899a024999a266899a266899a266899a16af99a266899a266899a07d6)) else (if page < 5 then (if page < 4 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668095266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 6 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668))) else (if page < 10 then (if page < 8 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else (if page < 9 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a26682d5666899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)) else (if page < 12 then (if page < 11 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 13 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a26682c3a668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else (if page < 16 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)) else (if page < 19 then (if page < 18 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 20 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 24 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)) else (if page < 27 then (if page < 26 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 28 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x266899a266899a266899a2668)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9684765a119968447680c405a025d603b01780afb01780ac017ac07602d015f602d015802fb01780b40572908fca423b2908cca4223a4062029004e701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc052027c202100c8046100e80640230807c03a0118403e01d00cc7c23b1f08cc7c2231d08cc742237403a015006db01d807c0376c07601d00df601d00d802fb00f807403719088d9010806402f5c06e01f00bd701b806402fb806402e007dc03e01900bd1027804401f3c05e01f007cf017803c00f3c05e00f005cf017804401f3c03e011007de01f008803e7804401e00bc405a011006cd016807401b3403a00d002da01d0068016680b402200d9a01d0088036d00e804401b6804401a005e804401a005b403a00d005c20190088026480a403200992029008802648064022009a4032011004c900c802400b48044012007,0xa300a1a0a0409ee09c0099209650937090a08dd08c708b1089b08850857082907fc07ce07a107740746071906ec06bf06a90693067d06670651062305f505c7059a056d0557052904fb04cd04a004730445041703e903bb038d035f0332030402d702a9027b024e022001f201c50198016c013f011200e400b60088005b002d0000) else (if page < 2 then (0x6102e815403bf40ba05b00edd02d813403bf40ba05b026fd03081740b7e40b204900cf90308164033840b204900cf90308164093e40c205902ad902b8124033840a2049008e10288134023840a204f008d10278124023840a204f024d10278134023840a204f026d102781340934f096d3819c06e02f014009e04a0076f028813c0974d096eb02d813c097ac0b604d025eb02781340976c09e04d025cf024811c00f5c09e049023cd024811400b9409a049022d0425ff80dc05e01ffe03f01d80dff01d80dc05f3b097cec25b3b08fcec23b7607b01d806eec0f603b015dd80ec05601bbb03d80fc0777603f01d80ae6e1299b847e6e1199b01d807c03801b80c804c016b703b80dc02f6e07701b809edc06e02700bdb80fc06e027c405a029008e202f0148047101780b4023880bc05a0299784b65e12997847e5e11d9784665e1119684a65a11f,0xa3f0a1109e309b509870959092b08fd08cf08a108730845081707e907bb078d075f0731070306d506bf065b062d061705e905bb058d055f0531050304d504a7049104640436040903f303dd03c703b103820353032402f502c602b0029a0284022001f101c2019301640137010a00dd00b0009a0084006e00580042002c00160000) else (0x5fc2fb7f0bcdfc2c37f097dfc25b7f094dfc2337d0bcdf42c37d0a7df429b7d09ddf426f7d097df425b7d094df423f7d08edf42330207d0368176040fa07b02ec081f40f606d8103e81ec0eb0207f03e81eff81ec0b603bfe07b03580efe81ec0b603bfe07d03d80eef2161bc84def212fbc84b6f2129bc847ef211dbc8466040f206902cc081e40ea0698103c81dc0b30207903b81a6040fe07903bff03b819c06fe40ee05701bf903b819c06ffc0f207701bff037813c05ffc0de06b027fd036813405bf40da06b026f90348124053e40d2067014d8425f61096d8423b61088e102f81740a3fc0c205f027e102f816c09f0207d0308177e817409a01dfa05d02a8077e81840ba01dc205d0268077e81840ba04d,0x8a3088d08770861084b0835081f080907f307dd07c707b1079b0785076f07590743072d0717070106d206a306740645061605e805ba058c055e05480532051c050604f004da04c404ae047f0450042103f203c3039503670339030b02dd02af02810253022501f701e101cb01b5019f01710143011500e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x5d82ac13603bbf05d826c077f60bd05d80eef417609b01dfb02f81700b7059029812dee0b704b80dfdc16e0a701bdb829c12e037bf05b825c06fee0b905b80dfc41620a9048f882c415a091f105882bc123de0af055829fac1760ab045f582ec15e0abbb05682ac117d60af05682afc41d20b1054d882a414e089b7057829c10f6e0a9053821f84142099048f0828413a091e1050827c123c20df050827f7c14209f047ef828413e097df050827c137ba0a104e82377414209d04ad0827413608ddb05d827c1377609f04d822eec13a09b045dd827c13a09ba104c82541134209f04c825f5c16e09f04bdb827c12e087b704c825c10f6e09f04c825f44142091046d0824411a089cf057827c11f9e0af047822f3c13e08f045e682b413a08dcd056823410b9a09d0468216b413a08d042ce824411a085cd05682341179a09d046822eb413a08d045d08264122089c90548264113520990488226a4132089042d4824411208599048822410b52091044821e040fa079030c081fc0f2061,0xbe70bb80b890b5a0b2b0ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7883bc1d20d1f107783b41a30107f83c41dfe20ef06782bffc1e20ef057ff83c41de0cff1076833415be20ed07282b7c41da0e5066fe83c41da0e5f107683ac15be20ed0758337c41d20c9054fc83c41d20c9f10748394153e20e90728327e41e20e9072f883a41ce0a9f1074839c193f20f1074839f841ba0d1050f0837c1a20a1ff06f833c13ffe0e106f827f841be0cf04ffe837419a09ddd06a833413bfa0dd06a8337f41c20dd06af083741aa0cde106e836c19bc20d906a8267841b20d5064f083641ae0c9f10708344123e20e10688327c41c20d1066f8834419a0c9f1068833c123e20e1068833fc41a20cf064f8834419e0cdee06f034019e0ca047013bbc1be0cf063e8833c19604fdd068833418bba0cd06583173c19a0cb045f3832418e087e5066831410baa0cd06281175419a0c5042f2835419a0c5e5064831410baa0c90628117941aa0c9062f283341920c5d5066832418bfe0bf057827ffc17e0bb04fff82fc1760affa05f02f01760b2055026bec17609b01dfd82ec15603b,0xc0f0be00bb10b810b520b230af40ac50a960a670a380a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4005e002f0000)) else (if page < 6 then (0xd80340176005ed4757d846afe283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee8177640b3ae057d502ae881472c0977e03fb1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130a0058083e41e20e18083f41e20e18083f41f20f18083fc1e20e1ff07d83dc17f0107f83ec1effe0fb06d82effc1f60eb05dfe83ec1b60bbff07b835c16ffe0f707382de020f106882c7c41d20d1058c041e20e9058f883b41a20b1,0x6dc06bd06ac0694067c06660650063a0625061005fb05e605d105bc05a70592057d05680553053e0529051404ff04ea04d504c004ab04960481046c04570442042d0418040303ee03d903c403af039a03850370035b03460331031c030702f202dd02c8029802680238020801d901a9017a014b011c00ed00be008e005f002f0000) else (0x1ba0d504afa83741abba0d5062ec835412bb20d5062ee83641abb60d5d706aea03301900c50420113f417a09dfd05e82eef417609dbd05d82b7e4172099f905c82dee416e099b905b82a7d01780b80590290129ea0a5a504afa82f6f412b7a0a5b9052f2829410bca0ad052f282a414b520a5042ea825410baa09d04ace825410baa09904acc825410b9608f045d582341173608d045c782341171e089043e2825410b16085fa075032f903a8197e81e40ebec0e7bc0ce027de069033df02d806fa81640abe4072037e406e019e406e029ea015ea0259402b9405a025b404a005ca029012d2025002da029012d500e8057a015002d500c80572015002f4032015,0x80107df07bd079b0779075707350720070b06c206a0067e065c063a061805f605d405b205690554053f052a0515050004eb04c904a7048504630441041f03fd03db03b90397037503530331030f02ed02d802b70296027502610240021f01fe01dd01bc019c017c0168015401410120010000df00bf009f007e005f003e001f0000)))) else (if page < 10 then (if page < 8 then (0x9781d007803801900900292d03a00f007003201200525207401e00e006402400a47c0e803c01c00c80480148c81d007803801900900298d8bf20ae0175fa2e882b00597e8ba20a801470237683800c1ac0d0e0ce02774038a83a81cc06a03372c38183900c9ac0d0e0cc02675639683a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f38a1bb7581a27571a1f44197f4319771b17ef1a17e6fd174efc1746d315feaa02181080060025f810007f03d01d809e03e9d01e807c03c01d80a80359c09e048023c1140868003c41d80e806802be000f907b03c41ca0b8bc03e01d808003e01d00b00500191e02f00f804001f00d005ac008003081780b80500105800c205e02e01600a0020bf01fc0f4076037017807dbc0be050027c134096e606b033818e086f50728357f41ea0e5f907a8357e41ea0e5ed07582afa41ce0a7ed0728297d41da0e5e90728297d41d20e5ed0748397ac1cbce0e5f706f835f7c1ae0c7d50628257d41aa0c5,0xc380be10b8a0b330adc0a850a530a2109ef09bd098b093f090d08db08a9086a083807f907d407be07a80792077c07570732071a070206ea06d206ba06a2068a0672065a0642060305ac0555050c04c20478040903b2035b030402ad02640228020601e401c201a0017e015c013a011800f600d400b2009d00880066004400220000) else (if page < 9 then (0x10007083781b00d00504001e20ec07403401610007883b81d80d00584001e20ee07403401610007c83d01d00d805c6c02e014009904a0222000ff07b03b81bc0be8003fc1f40f606f02faf814009f04d025811d900a804c0240112084c6053025811c088043fc03a41cc0e406402a3f01da0ea0720330159d80bc05802b414808cec05e02b41540a40467602f01600ad05502933015809c0468228109980ac04e024011a084d620d503f81840bf1803a81600400190046b106a81840be04f8003c41c20dc06c02801237e04001fc0f406102b80f806f7e04001fc0ec06102d80f8077d58e0607d036819805bd00e07d00d8068032418c0c4f107282dc15e0a9f107582ec1600ad052554017807c01e004e202cf8a0bb01dfa837014009d04678833c17c0af055029813f0007083781aa0d0062f5638183900f206a03480a6000f107703b01a00a9e046b1e2031408b69813801cb5009c04c00700319809c0480234114084aa800a0030012aa0214014006f107083781b80d80507f03e81e409e04d01d80def01600ad0550290119fa0d505e02e01640a404cdf010007d03a01b00b803ceac70303501980c9bb0d5fd58e060e403f81bc0c804f8003f81e80ec06e01f00e006e032013005a000fe07a03b01b807c03c01d80a8035b80cd05e0274134085fc07003741b40d404e70037c1b40d6067027ba81b40ce065822ba81b40ce066032f6819c0cc065822b981ac0ce064031ff81f00f7073035af207401e00e006402400a5f40e803c01c00c8048014,0x1185113b10f110a7105d10130fca0f800f360eed0ea40e5b0e120dc90d800d370cee0ca50c5c0c1d0bd30b940b3d0ad90a750a290a1109c8098c0943090408ee08cb088f083907ef0796074c0734071106ec06ad06640632060005b70562051904c3046c042d041503bc033202b5026c022301da019e0162012600ea00ae00570000) else (0x17c04001f40f407402e00f2f807d03d01d00d805c01e4700b803c00e806802800c9701b807c030017809801d6004001840bc05c02c0082c008003081700b00500104a00d003801480980480089401a007003001480980492c03600f006002d01500925806c01e00b40540240064b007803001680a804800c9601b007803001680900197803c81d80e806802c00e29806c02e014009a04a0064400a0020008803801800888014006001100700300111e02f00f803e01a00b003a3c05e01f008003e0160074b80dc03e01780a804c00e9700f806002f015009801d2e03700f806002f015003a20030010004401c00c0044600b003801000640280088e00f004001d00d00500191c02e00f004001d00a0033141780a004e826810b0007e83d01d80dc05df082f813e09a04b023bd01b80d806a8310129b80bc0500274134094ce057024011e08a0434001c20de06e03401410007083781b80d80684600b002000c8058011c00c00508270130090bc05002741340940464041fc0fc07c0380181fc0ef075039819c0ae8003f41e80ec06e02f3801800a104f0260121880a404a0230110085f407603a01ca0c40527603701a00cd06202332815409a0470230117f40ee07603ac1940aac005882b81580a80486c03401920c60620223701a00cd0650310119d80dc068033419408c9401a00600290130023801ba0da06a0330139f80e006e836819809cd0058024411c08c0447702f81600af055029a000f107703b01d00b08003c41dc0ec0740343c41dc0ec0740340161fc0df06d035819c09e9601b006002d0150032000e106e03601a00a0e806c03401920c40446c02e013209604a0223401600a00488238111a00b0050024411c08c,0x13a9135212fb12a4124d11f6119f114810f1109a10430fec0f950f3e0ee70e900e390de20d8b0d340cdd0c860c2f0bd80b810b2a0ae10a970a4e0a0509bc0973092908df0895084c080307b90770072606dd0694064b060205b90570052704de0495044c040203b90370032702de0294024a020101b8016e012400db009200490000))) else (if page < 12 then (if page < 11 then (0x44009e0300100044018008b002000fa06102a8140092020ff07083701b00d005070235781e40b405900cf803001000740340140088038018008d620d702d01532f8320091a2419c04ed120cc0265f805600b2fc02a00518d016c036c680ae0175fa05602a0058028e046af08c01840b40370100064011c409404600b00300148080032008e200c005e029010007c03200b9d01ac0b603e01e00ec017c08d5e05a02b0153811b0c1aa05a02b7e83e81f00f407883801b80c005dc7007802000e806803200c8003c41d60e807082a41237c04001f40d806102a80f25c04f01f00c005e02a0134700b803c00f807402800c9400dc06002d01480980112802480e006002901300923803c0100074034011002cb408802400a0030010005948110048014006002000b7903b01780b0057023005a9e07a02f01700b604a00d4a40f405e02e016c09401abf81e80bc05c02d81280357d03d01b80d806b02500aafa07a02f01700b604a00d4640ec05e02c015c08c0168e8110048014006002000b1f03d01780b805b025006a3e046013005801c008003c700fa05b01d808003a014ff07883841aa0cf062c001e20ee074034015b0007883b81920a9048f402e01600a9052021f880d4066032018a084bb05802b4148091045dd828013a094048822ef007d03c81840920299600ec05e02d01480337c13c09c04d822bf41aa0a004e826ba815c0ac055822b901580a805282135013809804a8213880cf027c001e20ee07403401800ae05402400617e03f81d80dc05b02780f80777c04001f40e805b01d8077fc1d80eb06783281760aaff06782f813e09a04b023af008003c81d80e805801c5f810007f03d01d80dc03e,0x1367131012ac12631217119c116a1145112010fb10d610b1108c106710280fb50f440ee00e890e4a0e0b0d9b0d440ced0c960c3f0be80b910b3a0ae30a8c0a3509de0987093008d90882082b07d4077d072606cf0678062f05e5059b0552050804bf0476042c03e203a6036a032e02f202b60293021501b1015a010400ae00570000) else (0x2aa071006002f016807c03a019e046af0e205f810007f03701780a803ee806ed03f81bc0c802f8e00ec05a02000e8064017b80bc04e8268128091be01f40f406502e0134079ac40d40660324001fc0fc07883a01a00ce06602c015c0acd6207d036819809bfc0ce04f02480dc05202400cfd03d01d00d805c01e00e006402400a5540148064014009eae6b1d62023d62013e204d80ce05701f0098033c403f81f40417e03f81e80dc05702780f806ff40f406c02a81340780380190090033e80b803e01d80b404001d005f0234383380fe05f02a63405702a006e027c6c5d105702a006e027c680ae05600ec0577803f81f40f206101b8067a00f007003201800b405402400a00335883800c1c408c80c005a024010007403200caa802900880280130006102a814009203c01000740199a0c9056826410bc08d5e07f030817c0a955022004f02480c004001d008d5400c8044014009d806482e0132096042ca0070030014808c01155022004f02680c0040019008c700fa05b01d808003a019e7c6edeac7030e201f40a004901680a402200e0064001f20f6070835417155009e01100780123806102680f004001d00a0033b51abc0d40660327883941760af056f101dc0cf05802bc15409fb002000fa06102c0134040011d506682ec14009f04ed54017804401e004a004901e00c005a02a010004400babc1c006002d01580a9760a004e825011808bcd05d828013e09d04a4b809e03e01d80c005e02d013702357804e2005002780c0052020008801fb51c0e3c05e02780f804001f00b00465006702480dc060029008f603841a00cd06502b413b6004001840b80550248080023da8d5e07203501980c9ac40b405602a6b103f81840be054,0x13d2136c12ec12a01249120011a9117710ec10ad104b0fcf0f900f780f600f480ef10ec10e5d0de10d7f0d330cf40ca80c690c120b960b710b000ac10a510a1509c90963092408db0891082b07d407bc072f06e506a60642060305c70570050c04c30484041503c90380033702d302ae024a023201ce0177012100bd0071003f0000)) else (if page < 13 then (0x155022004f02480c005a020008cb80dc04f01f00dc05e029008d5408c016006e02000c80280112f02c00c005202601000640113a03f81ac07c03b016806a5003701800a4048019003cb00d8030016809003a0119400dc05e02d01480640232c036013407802d01480465c07f03380dc06002f0157602b41540a004e82681192803400dc06002f01480923805c01d808003e01d00647007602000e805002200bbc02000fe07903a016006f1802c00c405202501000663807d02680b404001d00a4600b005701b8080032014f405e02c8152099042cb00fa06501800b40552803c81940600290137f83c41d80e8070833e5003701780b4052008b7054828013a099043de00fe07d03c812406ffa0e5066832415374813809000e0042e902601200180084001fa0e5066827781808fd01d00bc05c02d81280780380190090034014f403e01e00ec06002f015009803400ef403e01d80c005a02a010007403400ce806c034019408803c01c00c8048014e804401e00e006402400a0030010005e0060029013009004001100700300112808c02dc0d003701800a40400190045e02c013c07c01f00c80580220088003e81e40ce03701800a40497e04001fc0ec06d03580f80770007d03a016c07c03b0150076fc08003f81d80dc06b01f00ee5c03e01d80c005e026008802e3c05e01f00ec04001f00e803a000fa07402d80ec04001d00a44009e04901800a40400110074400a002000e804401c00b0044780bc03b010007c02c00e9401e409203001480900117804001f40f206701b80a65003801800a404c011002cb00fa06b01d80c005a024be02000fa07903580ec05b7c04001f40e806b01d80b6f008003e81e40ae03700cee03600ec06e02f01680a7601900b8054028013209404802137014007c030017809804001100700222004f02480c005e02000c80475881840be054027fa02f01700b2056826410b18030815407002000c802230038010006402c011002f101f2091,0x1699163315cf1569150514ae1457140013a9135212fb12a5124e11f711a0114910f2109b10440ffb0fb10f670f1e0ed40e8b0e410e050dc60d870d4a0d320c9c0c200ba40b280aac0a3109b3094408e1087d081a07b6075206ee068b062705c3056c051504be0467041003b90362030b02b6024601ca0166012700d1007a00230000) else (0x1c407d02f817808f045f6a35781bc0c804f017f1017e09fe203fc17fd58e0606f032013c05fac09e04c025c1130007f83e41e80d805bdd004801b80a004f01f00dc05e0290100066e80240021740130018ba009e00f5d004e0072e8169c045748b52022ba45a704f008803d7609f04d8218109b20d505e02e01640a4ba009c04c008402355038812f01800b403a019008eb1039c4009e04d018008003a0110074600f2061010006402c008bc03e01c008003e01900b005001c0088003841bc0d50628282000e106a833c18a0a0027cb00fa06b01780b40536004001840b80580278083e81e40c204901680a4023f409e04d01800b404001d008803af808003e81d00d804d00ed8010006102f01700a0019cd05d828013e09d042c4009e04d01800b402200e0044600b00490148080032014cbe1c506af883b01d00d006782c015f1c02e008003a01a0064600b00380100064028007d6207902d0164033e00e006002d01500800320160088016aa071023c02f015808003e004dc06d034019c0cd0620230115f00e006c8320131ac40fe06f03200be5c03e01d80c005e02d013003b58197438a0d5bb05802b41540a404655402780bc01e0049601b007803001680a40198d016c0ae054009fab1c0c1cc0e40330192000fa07a03a01840b004d01e0080023780b803e01e008003e01d00d00380197808c02dc10007902c00dc04001900447c0e803c01900c405202000c805802955025c03e01b80bc0540290088012aa04a007003001480980480110057102f011804001e40c202000c8022c20bb04001f40c203b0100074019780b003e01b80a403e019008803b801800a404c02000e804401c005dc03e01d80c005e02d0120038019780b003e010007c0320160070022aa04a00600290130064014006,0x1481143713eb13c813a51359131d12d31246122111fc11d711b2118d1168112910ed10a410650fff0fe70f830f2c0eb00e660e0f0dc50d6e0d190caa0c530bfc0bb30b4f0af80ad30a7d0a3309dc099d092208bc0859081d07de077a074806ff06c00669062a05de056104e5046703e9037603030292022101b2014400d500660000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x1e40bc04f02480f806e01f00c80478816104001f40e806101c008003a014bc04a010007903380dc060029e203c415a0a9f105c02a414c0a40447102f011804001e40d00610100066800f806e02f01500a40400110070022e80278120061010e802c014009104702177019a0bc050027c13a08bcc04e025c12208f04682135885801f008003081780a002000ee802c015a0a004f8244111b80bb05b82a414009d04c82135887100f80780386c02e014009904a0234115740130037011005c014004f106682a414009f048d7827c11e0849f048823c1099e09f04782139419a0c905c02a413a08acd056823410d9e0910478212bf15540259e0af04782122810c084ed610007f83e81f00ee07303781adde0ae05602ac11bac4ba009e042013c01e004b005001c00c004001900a004401c0089701b807c02f01500a401d7809203b01b807c03a019d805001800b405401100700300111002800bc05202000880380112e033813c07c03001780a401d7e8ba20ac0540096e9027813809800f00575783800d406603201825c06e01f00bc054026008f403201700b005202601200890425f80fe07a03c81840bc03e01bdf810007f03d01e409e03e01bde00fa07903b01840b0037ba409e04e0260120021d621c403e81e00c0020d003801800a40480200088038018008fa079030817809e04d01680823804d01d808003a01a00cfe83c41dc0e806802c35881e40d4069024fa83a01520a604c8217c41ca0b805802a4111c0c0e406a03301938803f00fc60092037010007c0320148003fc1f40ee06f02de5807d02680c005a02a00ec780bc037017808003e01900771017e0af94046016e03701800a40400190088017b01d00e506e03601aa0c4fd07883b01d00e106482bf880de04f826812c08e,0x146513f61378131412e4129b122a11ae116f112610d0107a10070fb10f4e0f0f0eb90e600e170de80db90d8a0d340d050cd60cb10c820c600bed0bb10b580adc0a850a3009c1095d08f908ba086e082207cb075b06f70693063c05f005a4052804c6046f042603e7039e0355031602f3029c025201fb0197017400f600a0004a0000) else (if page < 16 then (0x4400a0030016808003a0110045d004f026006e017cbc1c40600278138090010f101fc0c004f00ff2f030013c09804800879418a0bc05c02c8129ac438807e03e01c3b587101e207c03c5d204e02601200150087602c015a0aa04676a3a09abf58955023c08402a013c07c037010007c009b80bc03701800bc05202000f806401d7808c02dc10007902c00dc04a02000cc001fc0ec05c02d813c09a03e01d806b7014007c03701780a4040019008803b7014007c03b01780b404001d008803bf81fa0fa07c03d01c00cd0600277f81f40f207603701a007c03b01c5e02e00f807602000f807401c00ceac7030e202000fe07d01780b4053b009a03e01d80bc05a026008803a000f207603a01a00520260120022fc08003f81e40b604f01d80dec208003c81600920300148023e81e40c205e027813405a019fe06b027813407602d0120033e816c07c03b015008003a0198003e81e80aa038019009003ba007803701780b405402900671023a06801800a40400190047501800b405402000e8068019c409b01e40ae038013007e3806102a80f004001d00d5e010007f03c81600aa0378f017807602f00f8064017bc0cf05d82dc14009f0427603701780b405200e0044001fc0e106a831414009e9701fc09e03701780a4023c403b00bc05201f00c80470014809804001900b0017fc1b60bb050027c12dabc1c007902d01640331c02e00ec03e01d00cdf00fa079030813405b2802480dc05e02d014ea83141760a004f8276000fd07a03c419a09df107283341940c90467101ec0b8054827c10f1c03e813403a019008de00fa079030815c06fc407e836c15409ffa07a03a01b007003201800b404802100ec780bc037010007c03400ef105f02bc1540a60474a00f204901800a4048011ed61c407f03f0041c401f80bee800b404a012005001afc155038809101280171a02b8150090018df805602a0120031,0x15cf156b152c14d31496144a140113c21383133712fb12d6124911cd114f10d210560fda0f6a0efb0e8c0e190daa0d3a0cd60c720c100bae0b4c0ae90a870a2309c1096a091308bc0865080f07bb0764070d06b60662061905cd0583053904ef04a6045c041303c9037f033502f8026f021801cf01780139011600ca007e003f0000) else (0x7083741ac09d8003e41e20ee06802b4123f20f1070833c15a091e106b02ec14009d04671013e09d048f101fe0f9078f101c209f04ef1019a0af050027c13bf20f107503a6e816c0b38003c41dc0e406803341600a9f1077839015fc20df06a027fa81c80b7054829fc41de0e4067f570397f83c41de0e4ff06f835013ffa0e106e835be41c20da06cef835019e09fda06b0353a81cc0e4d621c404081f80f1c407f83ac1780af04d70030013c098048008788033ed073fe203d817c0a904b021f8419e0b005682641230007d03c81b00d006102680f0070019bc05b829414009d04c8217880ff067828013e0849700f806002f011807c023c4077033c1600af04265e0e205001800a801800a25003701800bc0520150047883941700b0054829b5887100f607002dc001fe0fa070835c17c0b7be02000fa07a03c8134079ac438807b03801980c98d8ba21c407880b805910018008002e011006001f880f105782a6f008003c81d80b005501c7101fe0e406702f01600af055027813a090e200f7701780bb056827412808bfd07503981780b005682ab811abc2c008003f81840a004d01000675884780a804f01d80dc04001f00747807c03b010007c03a0160077c03dc1de0e606fc4009e04d01800b40400110074b80dc04f01b80c005e02a008f1013a099048ed0364192099d606682ec15a0a004ef0303e81ec0cc06401ddd00e201840420199701b809e03e01800bc054011ff06f02ec13e09a04b023ae802f814009604700ec03a01b,0x115f113010d91090104710170fe70fb70f6d0f3e0f1c0eb80e890e5a0e1e0def0dd70da80d790d4a0d1b0cec0cca0ca80c690c1f0bd60bc00ba80b5e0b150a980a4209f809a1095708fe08a7085e081f07c80771072506d90682065205fb0570055a050404ae042e03bb0357031b02b70253022301f401ab015f012000bc00660000))) else (if page < 19 then (if page < 18 then (0xd621c407f81f00c1f00f706c8350190098d6216004001fc0c205602a014009a019fe070037c1aa0ceaa81c409704a005e029008803f3813c0900478217b51abc29c0ce03701900bc054028013c09200eeac70308883380c805e028013c07c030017803ae807101f20e106071010007f03c81740b602ac6c5d10e202c005c028fd07a03b01d00e606e03601aa0bb05c02ca5003701780a4048019008f1025802f016809003a011d806482e013209604a021fd01aa0bc05c02c815a085e820fe07001f80c1b80cd05e02ec13a094045e5d0e28330190065d6207f02f815009f0007c03c41dc0eb07203201600ad054554094046006e03001480980400190056402a012008f04482135885801f0080030817809a020008e802680f007003001680a80520269601bc0d603c01800b40490007e83941c00d4066031417809cff07d03d81e20de05f5d00e2038403c01cba01c4070826405e02d008eb12e815578812e01800bc04600ebf45d10e203c4058028d5e5d02aa83800f205900cc400c204901800a40400110067102f205801800a4040019008eb10e205f02f007d03c81840a99c0ae04f024011f900a804c025c112084eac7032fd155025c0ac05401b80c803e01800bc01c004fe07a03701600ae04f02300f806e016d621c403e01c007ffa0f107083781ae0c90507e83c41cc0e106682eee80710120061010c700c205b01d80b403a011ff07883841b00cd0507101fe0fd078f1018009f04c8246000f107603901a00af056f101e20af056c001fa0fa07a03c41cc0bbe203e41e20c0008f1013e09d04cf101c209f04ce002f816e0a004f8266e803fc1be0d400f7101c209d04cea033c17c0b7050027c109c407e83e41e374038801e00e0042000e106682ec13a091e106e835819bac0cd05d828013a091,0x14a0146114181398135c12f612ba12201186114710f010a4101a0fc30f6c0f160ec00e810e2b0dec0dad0d2f0caf0c660bf30b840b2d0abc0a730a3409db09b6096c092008c7086307ff0799075d0714066005e405a5054f050604c70470042703f703ba0363033302dc029f026f023f01f601b701870131010100c2007800490000) else (0x32f07101800ac0160087b5871026c0fe07c00f804c016afc03700f805c014004ba01c407b02f814c09e00bf1010007902480a4040019e041c4070030013c091010f101c00c004f02440f0021ed61c407f03e00fa06c02480a7880c0057027807fd80e106b034019a0c40467101dc0e8073835819c0c804c825f841b40b7050026412c094dc06801f00c005e0290130038011a00b0056828013209104770835416e0a004c825b8415a09e04c024404374013c09c04c0086e80278130061010e5d0e28330190005ba21c406001c007e02c0086340e203c405c02cff07883b01d00d006682c38817c03e81e40c202900ec001f40e806b01d80c005a029e204001fe0ee06f02b4133c4072835415a099e506a82f01700b20568253880f907881f4041c409481540700240100064011ac423006102d00dc04001f00c802388061010807ee807101c2090010eaf0e204e80fe05602a008c03bfc0e1067828413e08fed617807f03e010007402c00defc02a0130090004f100ec05801c00bc04001900a001f3815c0900478216800c0052026010006402a0110074001e20ee07603401800ae05602434013c09203801800a4048020008803aaa044009e04d01800b40400110024001f20f407883a01c80cc06282641090007883b01a00c905802bf579740aaa0e00307102fc07f03c81b80c204fff07b03c41c20d606a02f8177ac438817804001e40e006802c00e3880ff078833c15e09fec05e02ec1600ad052022ee9047013809804800f004001a00800338a0d5042dd004e026009e038018008002c0110060022e8027013005001c00c005a02000b0044011ac40fe06f032013fab1abc0e7c4016804c0232803c819c06e0300148093811bb4ba01c40108047a087100f807803901c2000fe078839418a0b00574b00d803b01800bc05a00cd5e0fe07e01f00de064017c001fe0f107703a019a0b0,0x1596154a14e41498143f13e8138f133812d21295123f11ce1178110910b3106a10210fe20fa30f640f0b0ecc0e760e1f0dbc0d650d280cd20c950c310bbe0b8e0b4f0ae90aa00a3a09fb098a094e08df086e07f2077f070106aa066b061405b1053e04f4049e041e03fb036e02e102a2027d024d01f601aa015e010700b000570000)) else (if page < 20 then (0xed61c407881e00412806783241800be05d82dc15e0ac04c8240070030014804400bdac3880f106a033c1920af04f827404155025812806783241800be05d82dc15e0ac04c824007603801b80c005a029008cb00fa04d01800b4054011ed61c40bf03e01e20e006a833c1800af04f827410003e0106a033c17c0bb04f827412c08488013406002f01480800320110077101e80e505e02a4129c407a029013a099d6217809402dc10007903500dc060029e203fc1e20e4070833f581a1c2f80f1077037819e0be05d827c13a08003e81e80f204e01e6af0bc03f81f008003c81d00d406402c00e006f74838812e06a033c14e09d01f00c005e02d011004400955023c05e01d80dc04001f0088012000ff07c83b81c80de05f02eeaa047017609f04d821007802000e8050022004cba1c506a8130091740aa811c01f00ec07002000f80740320110077101fa0fb06f035019e0af04f80eefc155038812c09404702300f101c00c004001d00c802800dfe0cf05b827c13409904258010007d03081600a002000ef101bc0cf057827c134099d621c407c8180041c0c38813607c01f00e003e013005b5887102fc1780b0030010007c03c81c00c203e01d80e0041ac0cba0fd06f827c13204e0260123880d4067827c1340990425d02aa8016fc1780b003f81fa0c005e02000fe079030815c07c03801b80831b07101e202e01600a2fc07101e202c0145fa0e203c415e02c0147101e20e1057827c123c408003c41c20cf0578246000f1070832416e0a9048fc03ac1d20c80547c03a41c80c8054025811c088043ed03501920b704c8250111ac438817807001e40ec05a02b76b0e204041e20e10105d008f027813809802f00f80760370104001fe0fa07b03c41c80bed621c40bc03801ae07903b016b2e8330190061028813ffc1e20e406782bc13e0910424001f20f1072033c1980c805782601220890427c83c41c20d506783301900c505782781380918003e01c20de06b03501a00cd0640263880e1067827c123ac0d0e0fd07d039417806102e8077841b40c905b82641233a035816c07c03c01d80bc035fe0e406782ec1600af04247809e03e01d80dc05e02000f8074033d80c005a024010007403200b9600f006002d012006c017c4078834019c0cc06403141600ae0500247c419e0af04e8264122084f107083781aa0c50507101c20d4050027c11de20cf054828013a091,0x1b701b311a6519e518e3188c17cb176816f716ad167015f015a614cb1431137d130a12a6120c11cd113310c210010fab0f470ef00eb10e3e0d7d0d0a0cb30c8e0bc20b760b370aeb0aa10a4a09f309b7094708f1088b083f07bf0768070206b6065305bb052404a6046903f603ad034902f30275021401bd013200dc009300490000) else (0xd6207d03c81840a804f02480a4041d00e046af0e205f02f007d03c8187a01bb4aa81c409704b005e02d008eb10bf01fc0f4079030815007c037f205701f00dc06402600c80500117809e04d01f00ec06001f00e80479f87101fc0fc06001e0040011e203b81a80d0067827c13a0849b01e40ae03e01b80c805e007f907883841b80cf04c824409f740aaa1c409600c005a01d008ff83c41a80bb05b827c12e037ff07b83901760b7057823806f55038812f01800a403a019008f1025003001680a403a019008f102f207903080c0052019008d54088821407603701680a4023a007002d01500a404c01d008d540e2015c05a01f00e8064029c506a82f01580a004e8240109f40f206501800b40540290136e02800f805e02d0100044017c4078834418a0a90488213c41c20b705482641220378003fc1e20e406f02ec16f1803c812404001900a0047880b8054828013a099042ca00ca03701800bc0520088003fc1dc0de06a02ec16fc408003fc1bc0d704f823bb81760b705802bc11c084c681c409602b815804d014ce80fa05b01f00ec05401fe2058410007902a80800331c02e013407601f00e80463805c02680ec03a019008f100fe05b015008003e0198003e81e80aa02000e8033880ff07883841a80afe203fc1e20e4070827f841920b0056827c123e20ee07283341920b0e204001e20cd0568247c41d40b7054824410b8d03880f104800c405fc4078838415a09d048c6006e01f00c804400b2c01d80b4052011005df00fa079030816c077c406b833c15e09f04d47007601f00e804400b8009c04c02400c2021b705802a4148091043eaf07001f40ba05600ede00fe079030815406f0007c83d01e20d8054d540e200bc05a029008f101f20cc0308147588710102079030c001f20f606a8267f01800ac04e00f6380610268074034011d805b8264128088043de010007903b0184092029,0x15b8154514d2145f13ec137d130e12a8124411e0117d111710b410510feb0f870f230ebd0e5b0df50d910d2f0ccd0c760c200bc90b720b1b0ac40a6d0a1609c00967091008b90862080b07b4075e071406ca0681063805ee05a50559050f04c5047b043103e7039d0354030b02bf0275022b01df01a20163012600ea00a000570000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x35887101c007f03c815804001d00a003358871018008003e01e40ec07003080f804001d00c805b5887102fc17809402000fe07903801900c2030014eb10e204a41fc0fd06002000f2061010554088018409e030014808002200cd621c408883f81fa0c004001e40c2020d6265f2e8071025c0fd07c03c418009f04e02000fe06101800bc05802000e8046aa007402200d0037100fe079030816c04001d0066b10bc03e010007f03a01840b4037d621c409783f81fa0c004001e40c2020e204b41fc0fc07c038018008001f00c0052020008eaf31a07101fc0fc03c818407c03001780b404c02000e804401f0007883b818009001f00ec06002f016809804001100700335798d03880fe07e02000f206101f00c005e02d013808003a011d601c407f03f01f00f1070030013e08001f00c005802000e8047880f107202bc13e091c681c4078839015009f048809f541920b7054827c133c406f035019209f04c823810974038811f07882bc06002d014808003a011e200f806002f014809804001d0088038018008e203c41bc0cf054827c13409902480f806002f016808002200ce205e025c0fe07c0380180080033018006002f014f1006002f01680a403a019008f101e80bc054825010be80e505e02e016409d042ff83a81c80be05b82bc15408eff06f036c19e0cd05d8274135c406f035419e0cd05f027c13bfa0d50668324133ac42fc1780b003f81fa0c005e02000f206101f00ec0700370105540e204b825003e01800bc054029008f283541780b8059029013bc407a03b81ca0be05e02c015e0940474001fe0ee06f02f816e0b005782a806fb40d406482dc132085e203f41a80cf04f8274109fa0f4076036c17609de2035c19e0af04f8276000fd07a03b01aa0bb04eca02300b703b80dc06002901000640239a0c9054827410bc08d1065d0b0046019008003080dc040019008dd00e2027403c018e203f419a0ad04eeb108f015009e03e01d808003e0190075d02aa071025011c08c027007803801800ac05202000cc001e20d005802b40fe07d03c81d807c03b01c5d00e284401980c8060013c06002000e804401d5f8aa81c402800e006001d00c805002200e0027c03a41c80da068033c1980c8054023811a04ed621c40be05e027408003c81d00e005802a00e3901b80d006401f00dc05e02d014804801c004eac7032aa04b80c804f01f00ec06002f0025d02aa046013809801b80a404000a00270235785e010007903a01840b405401bf030bf02000fe06e032017807c03b01bd540b081600a004901780b4040019008f0235787100fa07902b00a803e01d00cee02780f807603001780b404001d005f101b80d806a83301900bc0528212aa04a006e030014809002200a0025540e204a0230030014808003200a,0x1fb21f321e7e1dd71d571ce41c641b621b231abf1a4c19cc19271859179a16cc15fe15b4154e150514a11414137c12b0120b11a7115d110710a410410fdd0fa10ed30e530dfd0d7f0d010cb80c610c180bce0b770af90abd0a2309e409a70927087307db074106a70610057604e0045303d3035302d3025301d3015700e600730000) else (0xd621c40b083e010007f03c818405f800be05b827c1380900308087880ce06002b809c031008d55067030009d9783880c004f027005e02d008e5e0e2030015009c03700bc05a011afc5540e2014006002f00e80640280110027101fc0f907883001000610187101f20f106002b410007f03080bf880cf056828013e09df1075039016e0a905202475787101c008003f81f40f206001800bc05b55038805002680f806002f016808003e011f1072037019e0cd05b82a413a099042d540e203c415e05001c00c005a029010006402200caa81c402800f806002f0168080032011006002b880fe07e83e01e20e0060027410006002680c005801ee204441fc0f8070030010006001800bc05355038811f07882bc06002d0148080023da8d5e5f82aa071025c12c08803c40c204d01800bc023d00e046af0e205f82f008003f81e40c202fe2030013a01e00c0042aa013405a00d0037102f00f8078830014009d04001fc0f207003080c005e01e00876b2e807102f20fd07c03c41c00c004e82000fe07903080c005c0220100046c008003f81840b004f0100046aa07102fe17804001e40c203001680640238d03880f101700a2aa07102fe0f105780e006002d014808002374038817907f03c418009d04001fc0f206101800bc040011bf02000fe076030813c06e02fd6216004001fc0c204d010006402374038817904e81e40c203001780a4040011e066b10e205f82f00f804001fc0f2061017eb12aa07102f012e07c02000fe07003080c005e02d008f03358955038817809702000fe079038018406002f0100064023c08d5e5d00e205e01fc0f804e82000fe07903080c005e029008ff03e01e20ee07403801a00c00585540e204b019e0c906002bc13205001c00c005a029010004401955038811907882bc07003001680a4040011e806ed2aa07102fa02f0168047880fe078830013a08003f01e40c2030016554088018409a02f01480800239783880c004e008402374038817f01f00c005e02d0100074023ac438811d07f03f418008003c81840417403880c004f8060021ac438811c07001fc0f2061010007403200caa81c4096047006002d010007401e006e205e40f6030016808003a00ce204740dc05801800bc05a02000e8067811abc38817e04001fc0dc06102a6b12e887101fc0f106002000f206101800b0041ac438817804001fc0f2070030813c09a03001680a75895503880f804001fc0e006101800bc05a01dd621c407f030010007903080c005e0290106b10e202000fe07d03c80c005e02daa811802c00dc040019006802800dac438817809702000fe079038018406002f0168080033ac4ba21c409704a02200f8078830017c09c04001fc0c20300168080038011e204b807c03001780b4022007d621c40bc04a01f00e0060024010007f038019806002d014808003bac43880fe07c038018009004001c006002f016808003bac4ba01c408803e01c00c004f827010007f03800c005a020,0x21e0216d210a20b32081201b1fa81f1b1eb71e461dfc1da61d191c8c1c0f1b681ace1a1c19911911185d17d017861747167b158615221495145613c9130812a4123111a4111710630f950ec70e570d890cfc0c960c0b0ba50b590ad90a590a0d09800900089c081e07ab0711066a05d0054304d0045d03a902b40250017500c10000)) else (if page < 24 then (0x71019c0c0057027813807d03a017807003001780b404001f008eaf0e205e01fe0f1070027c10007d03c81800b402d0100067ab1c0c3880f107002000fa079030016c09e03001780b4023c407f83c41c00ce06002b813e08003e81e40c003001680a004001d008dd02aa07102200f107083601aa0c0054827813209002780c0058020008eb10e204b41fc0f804001fc0f202a0100066fc07101800a901f00c005e02d013808003e0190088012000f107603841920b0054eb10e201c00b603e01800b405402000e803358071019c0c0057027013003001680a0040011bf05540e2030015203001780b404a02000e8064023c08d5e5d02aa071023009c04c01d40a803801800b405402000e804758955038817904001e40e002000e80640230007d03a018409a0300168090023740aa81c407882f815e03801800b405202000f807402200ad621c409403fc1e20c0057827c10007d03c8184052020008f102f2128078830017c0af04f81e40c20300148080038011d621c40bc02000fa079030814009e02d0106b00e203c419c0c005602a012008003e81e40c202e00f00478817804001e40e806101800a404802000c8023ab1c0caa81c409704a01c807901f00bc052011d621c40bc830015c07d03c818405c0290100078011c40bc830015c07d03c818406002e0148078023ac4ba01c404001f40f2076030813c05e02000f00475882000fa07903b01840a004f01c008003355038808003c81d00c2030016809c040019008f1010007d03a018409a03001780b4023ac4aa81c404001f40f20610178080032011007e892e8071025c0ff067827c10007d03c818406002f010006402200eba05540e204b80e805801c00c005e02000c804802200e002fd030814006002000e804401c005e201d0060029013008002200e00400172f07101e20c004e026010007d03080c005e0290100044009c407e03e018008003e018406002f01480800320110025f80e2030015207d03080c005e02d010007403201100276a3579740aa81c404280c005e02d00e8064023d58e065d02aa071025c08003e81e40c203001780b40400190090047ab1c0c38808003e81e40c202f016809c040019008eb10e203f01f008003e81e40c2030016808003a019008e5e0e203f01e20c00570260120080030813c02355038805001800bc05a02000c804401c00ad6068706a82f013a09a016804401b7e0aa81c406002a40a003001780b404e02000c804758871025e07d03c81c00c3c404001f40e806c02e00c005e02d0065540e2014006002f014809804001d00880380138d03880fc078830010007c02800c005e029013008003a0110076340e203c415c0a902800c004001d008803b58955038808003e81e40c203001780a403a011d1065d2fc035416e0a804f8240022009bf01c403e81700a004f01800bc0520260100074022008be02000fa07a030813405b0007903b01840920300148090023ac43880fe07e03e01000610178087880fe07e03c41800ae04802000c20310108043b81c80be05d82dc1600af0477102c00fd078830013a090040018406202f0160084021c407e833c14009f04eeb10e205801f00e004001fc0f2061028008003bc407f03f018006101880475887101f00f107003381800ac04e02000fe079038018405c02c01000475887102c20e004001fc0f20610100067880cf060027c13a0610160084023c407e83e019e0c004f827410007f03c81840a003101780b0040011,0x276f26a325e22521243b235322c6221221bb212e20941fed1f121e851e151d541c931bd41b471a8619ee195418ad1815176e16e1164715c9152f14541393132412a611e51133107f0fe50f0a0e630daf0d150c880c150b6e0b150a9709fd092f08a20808078806d4067d060d059a0502049f03ed03a3030902b201ca014a00d90000) else (0x18009c04800700219c0c00480138021800ae04800b80218009e0480078021980c00480130021900c00480120021c00c00480180021f00c004801e0021f80c004801f0021800a804800a0021fc0c004801f80218009804800600218009003980430015809001600430015809801600630015809e016007b001580a801600a30015802c011f0030015c0600176002b813c02e00f6002b815802e0166002b813802e00e6002b815002e0146002b813002e00c7142000e106a834018001ee203c41dc0e106f83541800be04880b805801ced61c407f02000fa07902780bc04c019e804f01f00f007603801900bc05a0290130052fd03c416209101600a2000fe07603701ac09e04d01f00ec05b8d03880f1072024405c01ee2019c0bc05802b812407002f00b7030e205e010007d03c81840aa02900cf1010007d03c818404001d00cf102f208003e81e40c202000e80534487101fe0f8078838018009f04e026010007d03c81840aa02000eeb10e202000fa07903081700ae02f0168082e8071018001e00c00438811e07e03c41c80e1060027812002f010004388179078838418009004001fc0fa02f010807803a01900a00435887102f20ff078827c13408003e81e40c202f01480678813603c815c07c02600cf102f20c005f027c13209004001f40f206101780b4021c408003e41c20d505002678807a03700f805e02a014806801d0007c83a01c20d505c7c83c41c20d5054eb10e201f40f205402780f806002f015009803fac438808003f81e405e02d014f5635887102f008003e81e40e006101f00b405402000ce340e203c4062029008e5e0e203c41c20c0057827c120029008d550e203841800be0108047811abcba01c407882bc0a804f01800b405202000f8074023ac438808003f81e406002f014d540e2030013c09c04c824005e02a014808003e01d008f0235798d0aa81c40bc03f815c09c04c02000f202f014808003a0110045d02aa071025209c04c00a404001d00d0044015c08d5e5540e2015805e02a014808003a0190088023ab1c0caa81c40be83900f202f01480475419a0bc0568274135c40bc04d810007903a015c07c038013756381955038813707201e405e029008f101fe0f106a028013e09a,0x19911955191918dd18a11865182917ed17b11775173916fd16c116921656161a15de15a21573153714fb14bf14831447140b13b4131c129c120611ba113d10e410730ff30f8f0f1e0e430db60d6a0cd20c060b520afb0a4909f20981093708fb086107fb074706fb067b0622056104fb0447035f02c5021e019e015500d700570000))) else (if page < 27 then (if page < 26 then (0x38a0cec6e0c0cbc63506065c06071409d9781800ba01d5c82dc050018fc050827c0f801c00c70028413e06000e00630015802c009f003001500600147e03000f8023e00600180047c00c003981830013809800e00630013c09c00f00730013c09800f00630015009e014007b201800ae02400bbf01c00c003e0183f81f80c003f01f3f81c00c003f0183f01f00c003e01e3e01c00c003c0183001500980140063f01800ac03e00b3e01800ac03c00b3801800ac03000b3381800ac02700b3301800ac02600b3201800ac02400b3f81800a803f00a3f01800a803e00a3f818007e039fc03000f0073fe06002600fc018fc06002600f8018f806002600f0018ce060026009c018cc0600260098018c80600260090018fc06403000f8048f806403000f0048e006403000c0048c0056027005801cce06002b809c02efc06703000f804ef806703000f004ece064030009c048fe06002700fc01cfc06002700f801ce006002700c001cce060027009c01cfe06603000fc04ccc06002b809802ecc060027809801efe06002b80fc02ef806002b80f002efc06002b80f802efe07c03000fc078cc06002a0098028ce06002a009c028c0054027005001cf806002a00f0028,0xe0a0df40ddc0db70d9f0d890d570d280cdf0c960c670c2b0bfc0bcd0b9e0b620b260aea0aae0a720a3609fa09be09820946090a08ce08920856081a07de07a20766072a06fb06cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x2000f1077039019a0a9048f56381955038812e07201e409a03001780a40400110075540e2022810806801800bc05202000e804401d2803c812406e02f01480472f0710258110078830015c04f02680c005a011d5e5f82aa07101d80e006f02f015a09f04b02100f404f01800bc0540290100074022004cbc1c408003f41d80cd0600084023d00dda5540e2018409a03001780b40400110076b10e203f81c00810386340e202b81580a80278137b51abc29c0fe06701900bc054028013c09202f0076b108f030013c054028013c07603701800b405202000880135898d038a10007883b81a00c005d02d815c0ac05401f407c030016eb107f03f01c0081fe07e03e01c00c0040eb107e03e01c0081aa805002780ec06e03001680a404001100255409604a007603701800b40520110025d02aa83f81f00e006002040a9fc0fc07c8380180090040f88390180080eac7032aa01f40c805e027811407c03801780b405202000f8013c819c09e03e01c00c005e029012003bab1c0c0fa079036013c07c03701800bc05a02a014809bc41c00cf06002bc13c0980488223b587141fe0f1072030015c09f04e826412008403c0047b587142000ff07e03e41e20e406002d815e09f04cc001f40e804d016808003a014d6211107082f813e08e03c80f007602000e80640197e01e20e406782f815e090047021006310027813404001d008803801155022004f026808002200e004001a2004f02480c005201d008803b5884780a804f01d80dc04001f008fe03d01c80c005d02e01640ac0540270128084eac70304001f40f206401d80dc05a029008eb12fc04401580a8028013c040011f1072033c17c0af0568213b51554181da83880c005702400639783880c000e00600219783880c001700b0021c407f03f01f00c003c0082aa8300120010aaa1c506a83030015c09c04c00b802bc00c806002b80a202e008eb0066030015807d036e5e0e2030013801ccbc0c00480042aa83f018007caaa0c005400a2aa830015c02eb4e0c005700baaa830013801caaa0c004f007aaa8300130018c004f024009e02f007e603201800ba01d7141980c806002b805dc506603201800a80147141c00cc06403000c1c507e03301900c003e70033417c0b804e018005e01f,0x19e2198b18d7183d17e6174c163015bd152314d7147e13d71316123b11fc11b3117410e7106710010fab0f7c0eae0e320d7e0d0e0c5a0bb30b500aa90a2909c5095208ee087b07e4075706e4068e0669061d05d10585052e04fc04ca0481042b03df03a0036e033c030a02d802a602740242021001c7018b014100f700ad00630000)) else (if page < 28 then (0x3ab1c0c38807d03c813c09202f01680800320110077101e20e4070833c18009804800b7b597483880fe07e03841b40d00678270130090040fe83c41c80c0cbc5540e203c41800a804e026012005c02680bc05397838810007083701aa0d0067830013806c01800bc05a02000c8046300c004e026012005801b808002c010aa8110026812406002f01000440199783880f106002bc13809804800a40239783880fe07c03c41c20c004c024005c02d0104001e20e106f03701aa0c98003c41c20dc06a8324141978aa81c5070830013809103f81b80bc03c01780a404001f00c8013441974c681c4078835415e09f048013c05a02000e80475798d03880fe07882b812004f02480b404001d008e342aa07101e209c04c013c05802000e8047c41d40e405b82a4122088f1072034019c0b705702b014a0a004f0264122037f1072035018174813009002480a4013ac40fe06a027813409203c01c00dc05a029008f403601a00ca058028013409203c01c00c805a02100c805b8807f03b01b80b604f01f00a803bac0aa81c4080038418009102780bc05a02900cf6b07f03f01f0081fe07e03e01800ac04080b3380ec06e034019c0bc050027812404c00efe07e03e01800ae04080ba5806c01e00b40540290065d22d4027013009004081e40dc04f01f00dc05e029010007001dc407883841800a904e0264120085bf05540e203c418003001780a004001d00c804401dabcba05540e203f81f009c04c00c005e0290100074022004fe06703000de064017dd02aa07101fc0f1077030015e08102700f806002d014808003e01d0088012fc15503880c0054816006002f016808003a019008f1005e01f00e8064022008ba05540e203c41c20af04f027413003e01800b4052020008dd02aa07101fc0f8060027813809904800bc052020ba05540e2027013004f01800bc04e02000e8044011b809e03e01d80c005e01d00c804401755038802d0148080032017008803b8812f03c81d80e805801800a404c02000c8052e8155038809c04c013c05e029010007402374038804f01680a404001d00880235895503880f1057817809e02d014808003e011eac7032aa07101c807902f013c07c02f014808003e011c685540e202b815005e016808003e01dc681c409702b81580290074001c20de068013c07c03c01d80dc05e02000f8074033c4078839015e09104276b07f03f0180081008c001fe0f107202f81760b70578244076037eac70308883900f204d01d80e006002d01480440118d0aa81c407882bc0c204f01800800235541f80f807003001037e038810007f83c41c809104280b3ab1c0caa81c407201e40bc04f01f00c005e029010007c02355038812f02f00c0052026010007c0237d03a01b00d00650268124053abc1c007d03001740ac04d8003c41dc0e406482b4123dac3880fc07882040c20209700f806e02f01680a805200e,0x20fa20531fe21f3b1f0c1e651d8a1d0c1c991c191b7f1b281ad119f61942189b180e17b8171416e5169915ff154214d1143713f813a2131812c2126b119d112c10850fc40f7b0e860ddf0d880cc70c200b790afd0a8a09f2096508f2085807a4072406cb061905cf058304f8045103d103850312025101d1016d011400bd00640000) else (0x5e02000ff07d03c41c80be03c81d00d005801c6892aa07101f80f1072033815e09e04e824010205401680a404802000f8067880f1072038418009c04c024005bac4ba01c404f0270130011e203c41c80e1060026012002f016f883b81c80e106703341920c005702b013a0900457d027813406002d015008002200e,0x3db0343024e01dd01840113006f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1799 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9942 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000000000018402001000000000400000000000000002100100010000000100000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9943 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9943 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9943 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9943 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9943 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9943 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9943 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9943 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9943 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9943 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9943 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9943 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9943 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9943 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9943 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9943 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9943 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9943 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9943 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9943 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9943 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9943 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9943 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9943 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9943 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9943 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9943 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9943 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 7, refAt (1792+i.val)<9943 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1799) : refAt i<9943 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9943, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1799) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9943, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1799
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b1805a816c61b0205b181db816c6199e05b180ab816c61afe05b18333816c6003e056e80f0c0f6403c3006f00f0c37e403c303c900f0c0f3403c3043500f0c163c03c3078b00f0c28c403c30d5700f0c0bcc03c303d500f0c0f5c03c303db00f0c070403c306f900f0c365c03c3096f00f0c293c03c302d500f0c27a403c3057100f0c0f4403c309ff00f0c0cac03c3031f00f0c217c03c305e700f0c08ec03c30ddb00f0c0b3403c301e102d8c00bc0b63070b02d8c109c0b6300b502d8c04f40b6302c502d8c28fc0b63047902d8c1acc0b63058302d8c0b740b63012b02734078607b201e18037807861bf201e181e480786079a01e1821a807860b1e01e183c580786146201e186ab8078605e601e181ea8078607ae01e181ed80786038201e1837c807861b2e01e184b78078613d201e182b88078607a201e184ff80786065601e1818f80786109601e184108078619fa01e181e280786078201e1839a8078603c205b1802d83122084f002f0213c1c2c084f00810213c022c084f06590213c1bdc09ad01e186fc80786079201e181e680786086a01e182c7807860f1601e18518807861aae01e181798078607aa01e181eb8078607b201e181ed807860df201e186cb8078612de01e185278078605aa01e184f4807860ae201e184ff8078607a201e186ed80786059a01e1867e80786078a01e181e08078619c201e1839a8078619ba01e183e480786136a01e18359807860b0601e182b980786025601e1801b807860cba01e18063814d2038303db00e0c0f5c038303d500e0c355c038302f300e0c37f403830e0500e0c3824038302b300e0c21cc038301c100f0c33ec03c30d1d00f0c1fdc03c303c300f0c159c03c30b4900f0c225c03c3090f00f0c0efc03c3082700f0c0c6c03c3009700f0c37b403c308c700f0c1ff403c3093900f0c293c03c3071300f0c0b5403c30db500f0c2de403c3074f00f0c163403c303bd00f0c01b403c305b90373407061bb601c1870480706068a01c181b88070610fe01c181ed8070606d201c18702807061bfa01c181ec8070607ae01c181ea807061bf201c186ab8070605e601c1867e80706078a01c181e480706079a01c182b880706086a01c182f3807060b1e01c181e880706084e01c186cc807060df201c180e080786056e01e184a080786098a01e1843c807861bd201e181df80786040601e18152807860ae601e181fa80786134e01e1807180786104e01e185338078607e201e18153816c203830d5700e0c0bcc038303d700e0c0f6c03830df900e0c0f24038303cd00e0c10d40383058f00e0c109c03830d9900e0c293c038302d500e0c37f40383057100e0c38240383087300e0c381403830cfd00e0c0f14038301c100f0c1bb403c30c5100f0c337c03c30d0f00f0c209c03c30da501f8407061aae01c181798070607ae01c181ed807061bf201c181e480706079a01c1821a807060b1e01c186cc80706149e01c1816a8070610be01c1844b8070607ba01c182b88070606d201c1843980706056601c181ea8070619fa01c180e080786058a01e1804b8078611d601e18463807860e2601e183bf807860ae601e1811c8078608f201e1812d8078604ce01e184298078618a601e180f08208a03830d5700e0c0bcc038303d700e0c0f6c03830df900e0c0f24038303cd00e0c10d40383058f00e0c366403830a4f00e0c0b540383089700e0c0f740383057100e0c21cc038303d900e0c0f5403830ddb00e0c0b3403830e0b00e0c07040c0700050301c180c0c3f0d11030fc1c4c0c3f0033030fc34f40c3f0635030fc013c0c3f006d030fc04dc0c6d060380e08180e000a060381858180e07aa060381e48180e079a0603821a8180e0b1e0603844b8180e07ba0603818f8180e0ae2060386ed8180e068a060381b88180e10fe060381ed8180e06d2060384398180e07b2060381668180e06e6060386ab8180e1662060385ad8180e043e060382b98180e0472060382518180e1b5a060383018187e097a061f86b48187e026e061f806f8187e0e46061f82b78187e054a061f846e8187e041a06ac8251c00c4094705ad0251c004c16c5021f81858087e0cfe021f80338187a0383082700e0c355c038302f300e0c0f5c038303db00e0c37e4038303c900e0c0f340383043500e0c163c03830d9900e0c293c038302d500e0c225c038303dd00e0c15c403830ddb00e0c0d140383037100e0c21fc0383036900e0c21cc038303d900e0c0f54038302cd00e0c0dcc03830cdd00e0c34640383071300e0c009c03830d3d00e0c1dfc0383004f00e0c01340383057300e0c288c0383092d00e0c08fc0383023900e0c37a40383056f00e0c23740383020d00e0c1ab4038302a500e0c0704043f019d010fc1354043f084f010fc1d2c043f02a1010fc214c043f021f02514382e1aae0e0b81798382e07ae0e0b81ed8382e1bf20e0b81e48382e079a0e0b821a8382e0b1e0e0b86cc8382e149e0e0b816a8382e10be0e0b844b8382e07ba0e0b82b88382e1bb60e0b81a28382e06e20e0b843f8382e06d20e0b84398382e05820e0b81ec8382e07aa0e0b81668382e1a2e0e0b84b78382e18b20e0b869e8382e0efe0e0b80278382e009a0e0b82b98382e14460e0b84968382e0ade0e0b846e8380a084f03c90213c0f34084f04350213c163c084f0ddb0213c3824084f03450213c0dc4084f087f0213c0f6c084f03690213c21cc084f0e050213c37f4084f02c10213c0f64084f03d50213c37e4084f02cd0213c355c084f02f30213c33f4084f03c50213c0f04084f06ef0213c34a4084f0c7b0213c31a4084f0c790213c1c24084f08270213c0c74084f0c6d0213c1cdc084f0e0b0213c0adc084f04c50213c37a4084f02030213c07fc084f05730213c3764084f04270706c373c1c1b03dd0706c208c1c1b02c507064109e06e6042781b88109e10ea0427842c8109e091a04268706c0f441c1b02f30706c0bac1c1b032b0706c03d41c1b011d0706c187c1c1b0dcf0706c04fc1c19) (ReplayFast.packedGroup 4 0xa6b03d9029ac01bc0a6b0789029ac0c040a6b0601029ac0f5c0a6b03d5029ac37e40a6b0ddb029ac0b340a6b0d57029ac0bcc0a6b0cf9029ac0f1c0a6b03cb029ac28c40a6b0999029ac073c0a6b078b029ac34ac0a6b058f029ac34cc0a6b0435029ac0f340a6b03ed029ac37440a6b056b029ac26d40a6b075d029ac0f840a6b03e7029ac03d40a6b053502d8c335c0b6307c902d8c197c0b63055b02d8c012c0cb90535807a814d6086a053581f6814d60f1205358180814d607aa053581e5814d6024a05358097814d60bae053586e9814d60ab60535801b814d60cba05358063814d203c301c100f0c0f6c03c303d900f0c0f5c03c303d500f0c37e403c30ddb00f0c0b3403c30d5700f0c0bcc03c30cfd00f0c0f2403c303cd00f0c10d403c3058f00f0c0f4403c3078b00f0c1be403c30a3100f0c293c03c30d9700f0c0b5403c3096f00f0c07840b6303f502d8c345c0b630c5102d8c31540b630d2502d8c31640b6303bf02d8c296c0b6309a902d8c160c0b63005102da407861bf201e181e480786079a01e1821a807860b1e01e183c580786146201e186ab8078605e601e181ea8078607ae01e181ec8078607b601e180e0807860df201e186cb8078612de01e185278078605aa01e184f4807860ae201e1842f8078607a201e184108078600de01e180f0816c619be05b18671816c6005e05b1801f816c60c5205b18028816c60116))
def a0 : List (Nat × Nat) := [(224,0xe203c41c80e1060026012002d), (240,0xcbe1c407883901c20c004e026005a020), (271,0xaa8079027812406002d0148080022008), (531,0xeac70303e817809e03e01b80c005e02d015008003e019), (593,0x5540e203c415e04f01c00c005a029010006402200f), (666,0x5f80e203c41c80e1060027c12202f016808003a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfb001cc122c007303c3001cc020c007307a302b54000e0382000380f08000e00a60003801c8000e000600b3867d802ce0dda00b381e180efa00a70d570029c0bcc00a70ddb0029c08ec00a702b70029c00ac00a703db0029c0f6400a703d70029c0f5400a70cfd0029c00b400a706f90029c28c400a70d970029c257c00a703f501df400b60c02002d86fc800b61bb6002d81b9800b606e2002d86ab800b605e6002d86e4800b6136e002d856f8123200070d570001c0bcc00070ddb0001c07040007023b0001c0784000702b70001c00ac000702d50001c1804000702c10001c0f64000703d70001c37e4000702cd0001c33e4000703c70001c0b0c0007006f0001c00e400070cfb0001c347c000703c30001c014c000703010001c0efc000706eb0001c28c4000709990001c373c0007058f0001c34cc000704350001c0f34000703ed0001c37440007056b0001c07ac000709b50001c1d74000703e10001c17c4000703e70001c0b740007025d0001c007c000708530001c0b7c000700b30001c3484000701090001400ae0982002b81ba811fa000708210001c0f640007006f0001c34cc00070cf90001c0f1c000703cb0001c163c000705930001c10d4000703ed0001c000c005700db0015c0f540057031d0015c030c00570c890015c0494005701510015c00ac005b03170016c0cbc005b04ed0016c036411e5002b8425800ae1042002b82f5800ae09fa002b8189800ae02da08f28001c00b40007002b0001c1a84000707870001c000c065b00c50196c151409d900c3806d8030e0b1e00c382c98030e07aa00c3818e8030e109600c384108030e065600c381968030e0a6a00c381898030e0186063c829ac1bf40a6b05a9029ac04a40a6b006306e540cb607aa032d818e80cb61096032d841080cb6005a032d801580cb60d42032d83c380cb60006032d8062818ea01670cf90059c0f1c01670dcf0059c163c016704350059c0fb4016703d50059c0c74016707890059c0f2c01670cd70059c334c016701250059c04bc016705d70059c03d401670dd30059c156c016700370059c031c01670c410059c1504016705a90059c0cb409cd003981ec800e600de003983c4800e60586003980f0800e6038200398300800e6047600398410800e607b6003981eb800e607aa003986fc800e61bb600398166800e61aae00398179800e619fa003981e2800e60792003981e6800e6086a003982c7800e607a2003981ee800e61b9e0039842f800e613d200398518800e6149e003982b8800e612be0039816a800e60a6a0039866f800e619c60039801f800e6005e00398059800e60072054d82a6816c60ba605b181f8816c601220c2082a6c355c0a9b02f302a6c35fc0a9b043702a6c32c40a9b02e102a6c007c0a9b010902a6c13b40a9b031502a6400e607b2003981ea800e601020039805b800e609be0039851f800e6007205828059c0f64016703d50059c0144016700b302d8c137c0b630a3f02d8c00e40b05053580f0814d61aae053580e0814d60c02053586fc814d60792053581e6814d6086a053582c7814d61b9e05358518814d612be053584f4814d60ae2053581ee814d607a2053581ec814d600de053583c4814d60586053581ea814d61bb605358166814d605e60535867e814d6078a0535829a816c6006605b18017816c60b62061f82e98187e07e2061f8048830820b6303d702d8c0f6c0b630a4f02d8c0b540b6303c902d8c27a40b63057102d8c1be40b63085f02d8c0f540b63060102d8c0f340b63043502d8c163c0b6303dd02d8c0c7c0b6303d102d8c0cac0b6305e702d8c08ec0b6302c102d8c212c0b63082102d8c07ac0b6309b502d8c35fc0b63043702d8c11e40b63057302d8c119c0b63056f02d8c0b840b6302dd02d8c03d40b6302df02d8c0a3c0b6300db02d8c37540b6309a702d8c17cc0b6306f702d8c0ba40b63006306e5414d603c2053586ab814d6038205358300814d61bf2053581e4814d6079a0535821a814d60b1e053586e7814d61462053584af814d613d2053582b8814d607aa053581ee814d6063e053581e8814d60656053583c4814d6058605358425814d61042053581ec814d619fa053581e2814d6078205358670814d60e6a0535829a816c60ba605b1862480fc20a6b0d57029ac18040a6b0df9029ac0f240a6b03cd029ac10d40a6b058f029ac373c0a6b0a31029ac1be40a6b085f029ac0f540a6b03dd029ac0c7c0a6b03d1029ac0cac0a6b023b029ac0b040a6b0821029ac0f6c0a6b03d9029ac0f5c0a6b02f3029ac07ac0a6b09b5029ac35fc0a6b0437029ac11e40a6b0573029ac32440a6b0467029ac0b840a6b02dd029ac03d40a6b001f029ac04240a6b028f029ac269c0a6b02e9029ac139c0a6b013b029ac05c40a6b04fb029ac02c409f901e180e0807860c0201e181ed8078607b201e181eb8078607aa01e186fc807861bb601e186ab8078605e601e180f0814d619f60535868f814d60786053581df814d60dda0535829a816c60ace05b185a4816c6188605b18434816c60e1205b180f3816c61b3605b18389816c6006605b186cb816c6172205b1814f816c60f1605b182d88187e054e061f86998187e00e2061f840b8187e009e0a90829ac07840a6b0cfb029ac0f0c0a6b03bf029ac1bb40a6b0d1f029ac07040a6b0601029ac0b040a6b0821029ac0f6c0a6b03d9029ac0f5c0a6b03d5029ac37e40a6b0ddb029ac0b340a6b0d57029ac0bcc0a6b02c3029ac1e240a6b006f029ac14d40c3f06eb030fc00fc0c3f05b1030fc27a40c3f0a4f030fc0b540c3f073f030fc26a40c3f0603030fc01440c3f008b030fc02d40c3f002f030fc1e9c0c3f0d9f030fc0edc0c3f056b030fc055c0c3f09b506564180e0602060381ec8180e19f2060381e38180e16f2060381f68180e19460603852d8180e0f92058282d8c0c040b630cf902d8c0f1c0b6303cb02d8c0be40b63078b02d8c34ac0b63058f02d8c34cc0b630a5b02d8c15640b630a8902d8c28dc19ad) (ReplayFast.packedGroup 3 0x5380f68014e10a60053836f8014e094e0053815c8014e0a26005381708014e09da005380f58014e030a005382a98014e01020053805b8014e0282005382418014e05ba005381db8014e054e005380598014e077e005381e18014e19f6005381e48014e079a005384288014e063e00528059c0f54016708c70059c1ff409bd005381788014e11fe005384288014e02a604e6801cc0f640073006f001cc0664007302a5001cc1804007303d5001cc37e400730ddb001cc0dcc00730371001cc355c007302f3001cc33e400730dcf001cc12340073058f001cc143c00730863001cc260400730751001cc10d400730a99001cc0f3400730491001cc11e4007303c9001cc0f84007302e1001cc0b140073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39822a800e605a20039811d800e600560039816a800e6054a003981ec800e606d2003982fb800e603fe00398101800e603fa00398158800e61bd200398442800e605660039816b800e6058200398410800e60886003981eb800e607aa003981b9800e600de0039801c8014e05e20053842f8014e13d2005384d38014e0812005381748014e0512) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x398439800e60382003986ed800e606e2003981ed800e603a20039843c800e60332003986cd800e612de003981a2800e60a3e003983a5800e61aae00398179800e610fe) (ReplayFast.packedGroup 0 0xe60006))))))
def a1 : List (Nat × Nat) := [(1,0xe203c41c80e1060027013002d), (21,0x2000e106f03541a00a0), (22,0x1c407f03c41c80e106f830012202e), (28,0xe203c41c80e1060026005e02d), (89,0x174038811e070827813005e01f007003400e), (769,0x1c407e033818005402700f805a02a010007c03a019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c181f8807060e6e01c1800080706007e01c1840c807060fb201c1804080706014a01c1805a8070601fa01c180ab8070602b201c182c180706076e01c1834f807060f7e01c1815f80706058a01c1815d81252000303d50000c0c7c0003032b0000c0f6400030c790000c3444000300970000c000403830a2100e0c1864038305c700e0c10e40e4500018425800061042000181eb8000600f6000181fe8000609aa000181838000605420001800080706140603ba80c7c1be4031f03db00c7c0f64031f03d700c7c0f54031f0a6700c7c269c031f028f00c7c080415910185802a8061602da018584f4806160ae2018581e68061610be0185806180616000601858449806160582018584108061607b2018581ea806161bb601858166806161aae018581798061618f60185862c8061618a60185849880616002a0185869e80616012e01858170806160102069e806cc015401b3016d006cc0bc401b30d57006cc0f3401b30851006cc0b5c01b308ff006cc0cac01b309e9006cc15c401b302f3006cc0f5c01b303db006cc293c01b302d5006cc1be401b300c3006cc000c01b30361006cc376c01b30241006cc0d0401b30893006cc0b0401b30443006cc0f6401b303d5006cc33f401b303c5006cc042401b30121006cc007c01b300d900c2c063c030b02b700c2c2504030b096300c2c11d4030b03f100c2c07d4030b018500e0c269c038308f500e0c234c038301fb00e0c144c03830de900e0c0df406b9018f800f8063e0212018f86ab8063e05e6018f81eb8063e07b6018f85278063e05aa018f84108063e07b2018f80c78070618da01c1866e80706004e01c1801f81a5a031f001f00c7c0484031f010900c7c355c031f02f300c7c0f5c031f03db00c7c293c031f02d500c7c0f64031f018500c7c0a9c031f07d900c7c31e4031f00970363406160df20185842f806161042018581ed8061607ae018581ea8061617220185853380616058a018584d3806160d3e018581768061602c604fc806cc33f401b30c7b006cc0fd401b30c59006cc1e0414e9005580b68015605ae005581e68015611fe005584f4801560ae2005586ab8015605e6005581eb8015607b6005585278015605aa0055842f801560186005586ed8015600060055812080156112600558446801560582005581ec80156104e0055863d8015612de0055862a8015618b20055800a8015600aa00d98013803660fb200d9808480366192600d9811b8036601b2093080b6c030c02db000300b6c224c02db088d00b6c0f5402db0df900b6c376c02db02cd00b6c355c02db0cf900b6c0f1c02db03cb00b6c1fe402db003900b6c163c02db0d3300b6c10d402db03cd00b6c0f2402db0cfb00b6c347402db0d1f00b6c1fec02db03c300b6c159c02db0b4900b6c0efc02db086900b6c1c2402db031b00b6c025c02db06eb00b6c305402db0be300b6c0bf41b7500c381eb8030e000600c381b08030e1bb600c381208030e068200c384468030e058200c382218030e07b600c381ec8030e07aa00c386fc8030e1aae00c381798030e19f200c381e38030e0186016d811d805b603a6016d8528805b60912016d84b1805b608ea016d8122805b606fa016d80f7805b603ea016d8150805b6030e016d8289805b606ba016d80fd805b6134e016d801c805b60b1e016d821a805b6079a016d81f3805b60792016d867d805b61a3e016d81e1805b6003e016d82b5805b60a36016d80418194a018703d90061c01bc018707890061c000c018708930061c2234018703d50061c37e401870ddb0061c355c01870cfd0061c014c018703c90061c0f34018704350061c179c0187058f0061c0f44018700390061c0bc4018709e90061c2144018705710061c3434018700c300b6c054c02db08c503774054e063e015381618054e0582015381e28054e07e20153839b8054e0ba6015380488054e1aa60153822783542018702c30061c000c018708930061c355c01870ddb0061c37e40187088d0061c014c018703c90061c0f34018704350061c163c018700390061c27a4018708b50061c1be4018702410061c0b04018703db0061c0f64018703d70061c0f54018703730061c0bcc01870dc30061c030c02a7096300a9c228c02a701af00a9c07d402a7045d00a9c1d2c02a709a700a9c0a3c02a7020300a9c080402a7040b02544030e1bf200c380018030e111a00c384498030e00a600c381e48030e079a00c3821a8030e0b1e00c381e88030e1aae00c386ed8030e007200c381788030e10a200c381958030e07aa00c3818f8030e05e600c381eb8030e07b600c385278030e05aa00c384f48030e0ae200c3842f8030e0f1200c381618030e048200c381608030e07b200c3815b8030e04aa00c384988030e01b200c382b78030e01860153863f8054e19c20153804982ffa01b3085f006cc0dc401b3086b006cc036402a701db00a9c063c02a7020d02434030e003e00c2806cc1be401b3085f006cc0f5c01b30361006cc110c01b3086b006cc09a401b301db006cc214c01b30865006cc25ac01b3028900fb4030e1a1a00c380378030e021200c383ec8030e18f200c380498380200a70b77068e400e605e6003983c5800e61b9e0039815b830a2000702c10001c110c000703db0001c0f64000703d70001c0f5400070df90001c376c000703710001c355c000702f30001c33f4000701c10001c08ec000706010001c000c007302b3001cc074400730873001cc0da40073087f001cc0d14007305f7001cc21e40073002b001cc115400730de9001cc147c007302b1001cc07f400730203001cc0664007302d5001cc0b4400730d9b001cc1d2c0073096f001cc00e400a70c510029c00b400a70cdb0029c323400a70c8b0029c159c00a703f50029c0c7400a709a70029c0cac00a70cfb0029c0efc00a702e90029c0a2400a701ed0029c0f2400a708530029c1b7c00a703cd0029c0b7c00a705130029c1c6c00a701eb0029c061400a704e70029c120c00a7013d0029c0a9c0165) (ReplayFast.packedGroup 3 0xf80c28003e031e000f81538003e11ea000f80ab8003e054a000f800d8003e001e0047800a8011e0dde004786948011e18f2004786368011e0e6e004782158011e07c60047840c8011e07f20047802e8011e067a004780528011e02be00478023807060f7e01c1824f807060b0601c1817080706106604fc80abc0f5402af031f00abc208402af03d900abc070402af06ef00abc1bac02af0d3d00abc00fc02af07d900abc014402af008100abc029402af00b500abc03f402af015700edc056403b704d100edc160c03b703b700edc0c5403b707bf00edc0afc03b704e900edc0aec03b702c5024a4070607aa01c1818f807060bce01c1821a80706058201c184108070607b201c1867e80706078a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf816b8003e11fe000f81958003e13d2000f82b88003e05e6000f81eb8003e07b6000f85278003e05aa000f837c8003e10be000f86ed8003e0006000f81208003e0682000f84498003e0582000f84258003e1042000f81ec8003e059a000f81b88003e05ca000f867e8003e078a000f806c8003e0ade000f811b8003e1106000f84518003e056e) (ReplayFast.packedGroup 0 0xf802a8003e07aa000f80b68003e05e2000f86ab8003e079a000f84288003e063e))))
def a2 : List (Nat × Nat) := [(0,0x75638187101c80d8060027813209404802100fa07901680a404802000f007401c00c), (1,0x7101e20e4070830013002d), (7,0xd121c407883901c20c004800f805a01d), (28,0x3b587101fc0fc0708354132081), (41,0x32f071018009e04e024005e02d), (42,0x6890e203c41c80e106002a412002d), (97,0x7101e20e4070830005e02d), (169,0xeac70331b174415007d03c813c07c03701780b405400e), (182,0xe203f81e20e4070830012002d), (199,0x7102000ff078839015e08e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3610016c00b4008f040f0023c1bac008f0047004cc0b0c01330827004cc063c01330b49004cc1e040133074d004cc06940133029f004cc0154013302b7004cc2ca401330369004cc2104013309ed004cc1b7c0133037d004cc1d84087d005581ec8015607aa005585ad82782008f0ddb0023c0dcc008f03710023c0004008f0d570023c0bcc008f03d70023c0f6c008f0df90023c000c008f0a4f0023c21d4008f0d610023c3644008f000d0023c00b4008f040f0023c0d84008f03410023c0f34008f03c90023c33ec008f03c30023c0efc008f0d1d0023c1be4008f02c10023c2084008f04430023c0f64008f0cf90023c0f1c008f05670023c1744008f00530023c289c008f0a0f0023c0da4008f056b0023c0154008f03e70023c011c013302b7004cc229c01330a4b004cc194401330cd1004cc336401330765004cc1d2c01330d21004cc0cac013309f7004cc0b4c013301bb004cc16640133033b004cc058c01330205004cc0bb409f9005581ed8015606d2005581a0801560df20055842f8015607ae005581168015604960055821b8015611ba005585b28015604d2005583a58015610a6005580d780156051208468023c355c008f00010023c37e4008f00030023c21d4008f0d610023c0f34008f03c90023c3474008f0cfb0023c0f0c008f03bf0023c376c008f02f30023c0f5c008f03db0023c293c008f0d910023c0034008f002d0023c1bac008f05670023c0094008f0a270023c0f64008f02c10023c1744008f07130023c0b54008f085f0023c0f54008f00190023c2d9c008f0ae50023c039c008f009b0023c3364008f06210023c020413ed002d81e6800b60792002d867d800b60786002d868e800b607ae002d867c800b6078e002d844a800b604a6002d868f800b61652002d81f6800b61bca002d82b3800b6144e002d8014800b6141e002d82b5800b61742002d856d800b601ca002d8071832a2001b0d570006c0004001b0df90006c000c001b08750006c3584001b03cd0006c0f24001b0cfb0006c0f0c001b03bf0006c3474001b02f30006c0f5c001b03db0006c293c001b02d50006c3644001b02c10006c0f54001b06ed0006c0034005b084d0016c1bac005b07fd0016c1c4c005b002d0023c0b0c008f08270023c063c008f0b490023c1e04008f02a70023c2d6c09b9002d8389800b607aa002d818e800b60786002d8160800b61042002d81ec800b60ace002d82e8800b6144e002d8507800b6004a002d8385800b60d62002d82b5800b60116002d85f981a9a001b0d570006c0004001b0df90006c000c001b08750006c3584001b03cd0006c0f24001b0cfb0006c0f0c001b03bf0006c1bb4001b0d1d0006c3644001b02f30006c0f5c001b03db0006c293c001b02c10006c0f64001b03d50006c376c001b0cf90006c0f1c001b02530006c0fb4001b000f0006c1ba4001b000d0016c0b0c005b08270016c063c005b0b490016c24e4005b07810016c0a9c005b075b0016c072c005b06c10016c297c005b06bf01f34003619f2000d81e38003607b6000d86ab800360002000d86fc800360006000d843a800361ac2000d81e6800360792000d867d800360786000d81df800361bb6000d86c88003605e6000d81eb80036149e000d81298003607da000d8007800360dd2000d81b4800361a3a000d80dc80036175a000d81a2800360582000d81ec800360ace000d82e880036144e000d801480036005a000d815b80036100e000d80068011e0b2e0047866c8011e07ce004786908011e01be073c8016c0f5c005b0d570016c0004005b0df90016c000c005b08750016c3584005b03cd0016c0f24005b0cfb0016c0f0c005b0d1d0016c3644005b0a0f0016c15ac005b035f0016c33e4005b03c70016c0bcc005b03db0016c293c005b02530016c0fb4005b00290016c289c005b07890016c0efc005b0ddb0016c003c005b06e90016c0da4005b01b90016c2eb4005b06f90016c217c005b04430016c0f64005b0ae50016c0aec005b0bab0016c0b2c005b00df0016c10dc005b03e70016c09a4005b05a10016c214c005b01c90016c0a2403ed000f81e48003e19f6000f81e18003e1a3a000f867c8003e00ae000f86f28003e0ace000f85138003e0052000f85078370200070d5906b1400060582000182218000607b6000181ec8000607ae000181ea800061bb6000186ab8000605e600018001800060682000181208000606c200018061800060002000f811d8003e03a6000f85288003e0912000f84b18003e0056000f823a8003e06fa000f80f78003e03ea000f80168003e030e000f84d38003e0a26000f80fd80d72000300c30000c000c000308930000c2234000303db0000c0f64000303d70000c355c000302f30000c05b400030a4f0000c0b54000300010007c0f24001f0cfb0007c3474001f0d1f0007c1fec001f03c30007c159c001f0b490007c0efc001f018f0007c025c001f06eb0007c0a9c001f0ad70007c1c4c0c51000180b68000613d200018178800061bb600018001800060482000181a08000611260001816b800060582000184258000607b6000181ec8000607ae000181ea800061aae000181798000619fa000181e280006079a0001821a800060bce0001847f8000610a20001819580006063e0001802a80006008e00018007800060e26000184b780006013200018054800060156000183758000618f20001866e80006031e0001852e800060e6e0001800a80006012e000181538000611ea0001808d80006000200d9822781e4a008f00550023c0f54008f016d0023c0bc4008f0d570023c0f34008f08510023c0c7c008f05e70023c10d4008f09e90023c15c4008f02f30023c0f5c008f03db0023c293c008f02d50023c030c008f00030023c0d84008f0ddb0023c0904008f03410023c224c008f088d0023c0f64008f0c7f0023c344c008f0ce10023c320c008f0c550023c009c008f0da50023c025c008f02b70023c11d4008f08a30023c0a84008f056f0023c36540d7d) (ReplayFast.packedGroup 4 0x11e19f2004781e38011e1aae004780008011e1bf2004780068011e0c02004786b08011e1ac6004781798011e07ae004781ed8011e149e004781298011e07da004781548011e079a004781e48011e19f6004781e18011e077e0047815a8011e110e004781ea8011e07b20047837c8011e1b2e004782b38011e0f12004786c88011e008e0099856e802660ad600998185802660122009984c6802660b2a009982f480266011a06528023c0034008f02a90023c355c008f00010023c37e4008f06010023c3584008f03cd0023c0f24008f0cfb0023c0f0c008f03bf0023c0ad4008f08870023c0c04008f0cf90023c0f1c008f0d630023c0bcc008f03d70023c0f6c008f0a4f0023c094c008f03ed0023c0f54008f03d90023c1be4008f0d970023c159c008f07890023c0b04008f05d10023c0b54008f085f0023c2084008f0ddb0023c0b34008f03cb0023c149c008f0d7f0023c0f84008f03e70023c036c008f001f0023c00b4008f0cd10023c3364008f00f50023c1f24008f065f0023c166c008f004b032e400b60602002d8081800b60b56002d8078800b6022a03a88006c0004001b02c10006c110c001b03db0006c0f5c001b0df90006c376c001b03730006c0dc4001b0d570006c0bcc001b00030006c21d4001b0a4f0006c3584001b0d910006c0b54001b03cd0006c0f24001b0cfb0006c3474001b03c30006c0efc001b000d0016c0d04005b))
def a3 : List (Nat × Nat) := [(0,0x3880f1072038418002d), (1,0x1fc0fc0700300120081), (6,0x3880f1072030012002d), (7,0x34415503880f106a830013e09002780b403a019), (22,0xc205e028013409203c010007403200c), (35,0xe203c41c80c004f80b4040019), (42,0x2aa07101e20af02f00c005a029010007c022004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8186658020618ba008186768020618ca008186318020618c2008184b780206128200818373802060ffa008181e1802060052008182c680206063e008183bf80206077a0081867d8020600a200818026802060ae6008183a78020613b20081811c8020604ce008183748020608f2008181b48020610fe008181a280206058a008182db80206198a0081846e8380a00c300470030c37e400c30ddb0030c0dcc00c303710030c355c00c302f30030c33f400c303c50030c0f0400c3000d0030c0184010302b70040c1c9c010307f70040c1ecc0103087f0040c0d14010303c90040c0f34010304350040c163c01030dcf0040c21640103039d0263401860002006181ea801861bf2006186ab8018619f2006181e38018607960061820d801860b66006183c5801860b1e0061869980186086a006181e68018607920061867d801861a3a006181e18018612ae0061853980186077e006184de80186127200618513801860dda006183758018600b6006183d7801860abe006180988018602660061833d8018600d2049c8023c0004008f03db0023c0f5c008f03d50023c37e4008f0ddb0023c0b34008f03730023c355c008f02f30023c33f4008f03c50023c0f04008f08730023c28c4008f000d0023c011c00c309410030c0efc00c303f30030c20ac00c308bf0030c0f0c00c307890030c016c00c3031b0030c33ec00c303c90030c0f3400c304350030c163c00c303d10030c373c00c30d990030c0f4c00c303630030c309400c305af0030c054400c302dd0030c099400c3086f0030c0ba400c30c750030c376400c300610040c31f4010301250040c2364010303a70040c05d40103049d0040c13cc010302c50040c0ae4088d00618118837ea008f00010023c212c008f03d90023c0f5c008f03d50023c37e4008f0ddb0023c33e4008f03c70023c0f2c008f041b0023c16cc008f02f90023c1e2c008f058f0023c34cc008f04350023c0f34008f03c90023c33ec008f0d1d0023c347c008f03c30023c255c008f08970023c29cc008f0b9d0023c0efc008f09bd0023c1e24008f0a270023c0c7c008f06ed0023c016c008f0a650023c36fc008f03010023c29dc008f062b0023c186c008f05590023c010c1819000d8000800361bf2000d86ed800361aae000d83bc8003618460dcc8000c212c000308210000c0f6c000303d90000c0f5c000303d50000c37e400030ddb0000c0dcc000303710000c355c000302f30000c33e4000303c70000c0b04000300010006c0034008f02a90023c1804008f0d630023c3584008f0d910023c1be4008f0a4f0023c365c008f03cd0023c0b54008f03c90023c33ec008f03c30023c159c008f05d10023c0efc008f00470030c0abc00c3089f0030c203c00c303610030c34bc00c30c350030c103c00c300610040c15ac010305d50040c36840103030b0040c0c6c010300910040c250c010309730040c25d401030cd90040c340401030a570040c0cac01030d210040c0f9c010306110040c1e4c010308cf0040c0c941011006181198018607ae006181b080186101e006181ed80186149e0061837c8018610be006182218018607aa006180f580186031a0061821b801861bbe006181cc80186051e006184d38018603e6006183bb8018606a6006181a480186040a006183a8801860a320061819c8125a008f0d570023c0004008f0df90023c0034008f06010023c3584008f03cd0023c0f24008f0cfb0023c0f0c008f03bf0023c0f64008f02c10023c0bcc008f03d50023c0f5c008f03db0023c358c008f06f90023c365c008f05d10023c159c008f0a4f0023c0b54008f0d910023c376c008f03730023c0dc4008f0cf90023c0f1c008f06ed0023c011c00c3040f0030c1bac00c307fd0030c01840103056b0040c17540103030b0040c0244010305ff0040c1ba4010300990040c0adc010308810040c0f9c01030a410040c020401370083004dc1ee4013706750340402660122009981ec8026607aa009982af802660f5a009982f480266088a07b48030c08cc00c303d50030c0c7400c307890030c0f5c00c303db0030c293c00c302d50030c0f3400c306f90030c217c00c302c10030c212c00c308210030c110c00c303d90030c0f1c00c305270030c35fc00c304370030c0f8400c303e70030c0b8400c304670030c0e6400c3073f0030c0a3c00c306e90030c269c00c303690030c260400c302e90030c081400c302b70030c0ac400c303ad0030c013c00c300810030c029400c307110030c028400c303150030c018401330b5302764011e07aa004786ab8011e0002004786fc8011e001a004783008011e1ac2004781e68011e07920047867d8011e0786004781df8011e0dda0047818e8011e05e6004781eb8011e07b2004781ed8011e1ac60047837c8011e1b2e004782b38011e0f12004785278011e0552004781608011e1096004784108011e1bb60047867c8011e078e0047815a8011e04a6004784438011e07da004781808011e008e0099815b80266100e009986688026619b200998195802660132009b856e8026e1892056a804cc21dc013306f9004cc217c01330601004cc0f6c013303d7004cc0f5401330373004cc0d7c01330527004cc35fc013306ab004cc126401330099004dc28a401370349004dc06240137028f004dc1ddc013701f304d34026603d6009981eb8026607b6009985278026604a60099843b802660df200998221802660eb20099804d80266013200a981aa802a606b200a985b5802a6142e00a98147802a60dc200a983a5802a603c60204804cc026401530a5302634026e03d6009b837c8026e0886009b81ed8026e07ae009b81ab8026e06b6009b85b58026e142e009b81478026e0dc2009b83a58026e03c60204804cc217c01330d7f004cc149c013301eb004cc0f54013303d7004cc0f64013303db004cc1be401330d97004cc110c01330437004cc262401330481004cc119c013304c7004cc117c01330339004cc0a3c01330399004cc0d5c0409) (ReplayFast.packedGroup 3 0xd110055c36dc1a2500a983c4802a60bce00a982f2802a6086a00a981ec802a607aa00a9867e802a6078a00a981e0802a61b1a00a98601802a60dc600a9839a802a619c200a98616802a6077a00a985b9802a614ca00a982c1802a60cfa00a985eb802a6106600a98021802a601fa00a9806a814f201370789004dc0f5401370cfd004dc0f14013703c1004dc34a401370c79004dc1fbc01370033004dc157c013705e90369402061aae008181798020607ae008181ed8020600c2008185278020605aa008184f48020610ea0081842f80206008e008180008020607b2008181ea802061bb6008181b88020619fa008181e280206057a008183bc80206104e0081845f80206137a008184df80206198e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b81788026e1aae009b84288026e0656009b81798026e07ae009b81ed8026e149e009b816a8026e008e009b84258026e1042009b86fc8026e1bb6009b81668026e05ca009b81e08026e013600a9804a802a618f200a983f7802a6186600a9801981a4a01370d0d004dc0cac013703d5004dc0c7c0137009b0054c001401530bc10054c02a40157) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b84f48026e077e009b81e18026e19f6009b81e48026e0ae2009b80408026e0586009b81ea8026e19fa009b82e98026e078a009b80008026e117e009b816b8026e11fe) (ReplayFast.packedGroup 0 0x26e00c2))))))
def a4 : List (Nat × Nat) := [(0,0x1c4078839018002d), (6,0x7101fc0f107203841800a9), (35,0xe203c41c80e1060027c130090), (48,0xe203f81e20e40708300130090), (64,0xe203c41c80e106002a4130090), (76,0xaa81c401780b4052026010007c032016), (77,0x6b12e887101e20e4070830013809804800bc040019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa582df802960ae600a581068029612da00a583a980296035e08e2804dc08dc01370061004dc1bbc01370ddb004dc011c01370241004dc224c01370001004dc355c013702f3004dc2fdc013702c504354020602120a3a8030c011c00c308930030c0b5c00c300010030c0f6400c303d50030c37e400c30ddb0030c0b3400c30d570030c33f400c303c50030c0efc00c3082b0030c22fc00c303c30030c1e2400c3005b0030c33ec00c303c90030c0f3400c304350030c179c00c309cd0030c163c00c300390030c0f7400c309e90030c15c400c30d0d0030c0184010300950040c020401370819004dc01b40137008b004dc195c013706f7033e4020619fa00818000802061056008181e280206117e0081803080206012a00818023802061126008181df8020607860081867d802060792008186ab802061bb6008186fc80206079a0081821a802060b1e0081801c8020613d2008182b8802061a1a0081842f8020605ae008184e68020607ba008182f38020607aa0081818d8020607e60081844d802060ef2008184468020607b6008181b88020605e6008186888020619c2008180408026e0ade009b811b8026e04e6009b84418026e0a1a009b816e8026e013600a586bd80296043200a580cf825b201370367004dc065c013701df004dc12ac01370463004dc0834013702b9004dc24bc0ae50081804a802060dae00818042835f200c30df90030c0efc00c303c30030c33ec00c303c90030c0f3400c304350030c163c00c303d10030c0b5c00c309cd0030c0f7400c3032b0030c179c00c303d50030c33f400c303c50030c000400c308bf0030c0c6c00c3082b0030c016c00c307890030c0fcc00c300470030c224c00c3088d0030c208400c303d90030c376c00c302cd0030c0b9400c303c10030c192c00c30c790030c30cc00c3003f0030c014400c3006d0030c029400c300b50030c057c00c307bf0030c160c00c308330030c03f400c3052d0030c28fc00c309930030c199c00c304fd0030c0c5400c302bf0030c10e400c302a50030c0b8400c306690030c0b140fd9004780008011e07b6004781ec8011e07ae004781ea8011e1bb6004781b88011e1aae004781798011e19fa004781e28011e0782004780238018600c20081837c8020613d2008180408026e013600a9815b802a60e4e00a984a0802a610f200a981b4802a610fe00a981a2802a607e600a980cd802a6032600a986f4802a6098a00a9844d802a60e9600a98236802a6040600a9845a802a6134e00a98144802a603e600a980fa802a6080e046a804dc020401370d57004dc0bcc013703d7004dc0f6c01370061004dc293c013702d5004dc27a401370047004dc0004013703d5004dc33e4013703c7004dc026c015303cd0054c0fb4015303c90054c33ec01530d1d0054c0f0c015309570054c289c015300290054c0efc015309bd0054c24e4015307890054c1bb4015306eb0054c1ff40153031b0054c1c2c015306d30054c01b4106d009b80408026e1aae009b81798026e07ae009b81ed8026e00c2009b85278026e05aa009b84f48026e10ea009b842f8026e05e2009b80238026e05ae009b80008026e1096009b81ec8026e07aa009b86ed8026e059a009b867e8026e11fe009b84288026e063e009b804d802a6137e00a98415802a612ae00a98377802a60dda00a98375802a60ffa00a98461802a619f600a98703802a6000a00a98389802a6079200a981b4802a60ae200a98013802a6154600a9831a802a60da600a98027802a6009a00a98036802a6014a00a9805a802a6026600a9809b802a60d6600a98181802a6014200a9831b802a6147e00a9802e802a6058a00a9815f802a6085600a986a0802a6104600a98151802a60ade00a980558315a01370061004dc0bc401370d57004dc2144013705e7004dc10d401370081004dc0bcc013703d7004dc0f6c01370a4f004dc0b54013709e9004dc21d40137085f004dc011c01370001004dc0f5401370ddb004dc0dc401370cfd004dc0f1401370789004dc026c015303690054c21fc015303450054c02a401ab06ef006ac1bb401ab06eb006ac230c01ab0025006ac1c2c01ab004d006ac01b401ab008b006ac2f5c01ab09bd006ac159401ab0c85006ac0f0c01ab081f006ac1dfc01ab0cfb006ac02ac01ab0573006ac321c01ab0239006ac16dc01ab0529006ac0b1401ab025b006ac11ec01ab026b0429402a61bb600a9804d802a6068a00a981b8802a610fe00a981ed802a606d200a983c4802a6058600a981ea802a600c200a98178802a61aae00a98428802a6063e00a982f3802a6086a00a98040802a605e600a981eb802a6149e00a9816a802a613d200a9843a802a610be00a98023802a6000200a9867e802a6078a00a981df802a607e600a9845f802a60ba600a981e1802a6103e00a9867d802a6079200a982b8802a61a1a00a9805480356015600d582b78035601be00d58061803561a1e00d586d18337a018700950061c0014018709f10061c24cc018707430061c019c01870137024e402ae06e200ab843f802ae06e600ab811b802ae04e600ab80d0802ae0b1200ab8294802ae095600ab8206802ae041a09b28054c0204015302c30054c0f5401530cfd0054c174c015303c50054c0004015308bf0054c1e24015300610054c0bc401530d570054c21440153031f0054c0b5c015308ff0054c011c0153084b0054c0f6401530df90054c376c015302cd0054c34a401530c690054c31e401530c330054c00cc0153004f0054c0294015300b50054c0284015307bf0054c04cc015305830054c12f401530a3f0054c01d40bd1009b80238026e013600a9870381bba01370789004dc0184013702f1004dc355c01370851004dc179c01370435004dc0bcc013703d7004dc0f6c01370a4f004dc0b54013709e9004dc011c01370001004dc33f4013703c5004dc0f04013703bf004dc22fc013703c3004dc33ec013703c9004dc15c40137009b0054c343c01530cdf0054c368c0c91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1004dc0f6c013703d9004dc0f5c013703d5004dc37e401370ddb004dc0dc401370d57004dc0bcc01370cf9004dc0f1c013702c3004dc00940137009b0052c0af4014b005b0052c0c6c014b00950052c1a1c014b00a50054c0f34015303c90054c33ec015303c30054c15b4015300a90055c217c015709e90055c293c015703ed0055c0b54015706290055c29d40157004d0055c01b40157008b0055c0f9c015706250055c20f40157062b0055c08dc015702730055c0f84015706e70055c14340157020d0055c0ef4015702dd0055c25b40157097b0055c13c4015702a50055c0c54075d00a98477802a6112600a98446802a6007200a98699836ca014b06ef0052c0f54014b031b0052c1ba4014b005b0052c1bac014b00250052c0254014b06870052c0f64014b04350052c179c014b08c30052c163c014b0c110052c0f74014b00750052c01dc014b06af0052c171c014b04390052c01b40939009b80238026e111a009b80308026e0dd2009b84498026e0dd6009b83778026e07ae009b81b08026e1bb6009b81208026e0682009b80008026e07b2009b81ea8026e1bf2009b81668026e06e2009b86ab8026e05e6009b867e8026e078a009b84de8026e0786009b867d8026e0792009b81e68026e086a009b84618026e0b1e009b81e88026e0072009b842f8026e13d2009b82b88026e1032009b80288026e009a009b80408026e0ade009b811b8026e013600a582b28029604e600a5823d80296058a) (ReplayFast.packedGroup 1 0x4dc011c01370893004dc0184013706eb004dc1c4c0137088d004dc1ba4013706ef004dc23bc0137))))
def a5 : List (Nat × Nat) := [(35,0x7101e20e40708300130090), (48,0x2e887101e20e40708300120020), (64,0x4700fa04d01d807c03a011), (77,0xe203c41c80e1060024005e020), (97,0x4081e40a004d01c00bc052026010006402200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fb0023c13cc008f01090023c04d419a5002781808009e1096002781ec8009e07aa0027867c8009e078e002781e58009e05f2002786958009e01ea0027853b8009e09a6002782ac8009e00960027802181c7a004b00010012c2084004b03db0012c0f64004b03d70012c0f54004b0df90012c376c004b02cd0012c0dcc004b03710012c355c004b02f30012c33e4004b03c70012c0f2c004b041b0012c009c004b00030012c217c004b08750012c293c004b0d610012c3644004b02d50012c0f34004b03c90012c33ec004b0d1d0012c0f0c004b09570012c289c004b03bf0012c15b4004b09bd0012c1e24004b005b0012c0c6c004b00470012c103c004b06eb0012c0094009b004d004dc0adc013708a7004dc1fec0137090b004dc202c01370ce5004dc334401370cd9004dc0f9c01370861004dc0cac01370c09004dc300c013707bf004dc166c01370d87004dc01140137014b004dc13f401370641004dc17d4013702e1004dc047c013702bf004dc01d4013703e9004dc10e4013705c7004dc0f940137049d004dc141c013702c9029e40136004a004d81ea8013600b6004d83c48013607b6004d81ec801361b16004d826c801360c56004d8056801360b8e004d83c880136009a009b80368026e0e76009b824e8026e0596009b816e814a200bb0d1d002ec33ec00bb03c3002ec0efc00bb06eb002ec009400bb03d9002ec0f5400bb07f7002ec1bb400bb07fd002ec188400bb055f002ec013c00bb006d05404011e0002004786ab8011e004e004786fc8011e00060047843a8011e1ac2004781e68011e07920047867d8011e0786004782b68011e0ef2004784de8011e12ae004785138011e1a3a004781798011e07ae004781ed8011e149e004786ed8011e19f2004781e38011e07960047820d8011e04a6004785ce8011e07da0047802380176112a005d85948017600c2005d81f78017600ba0cd08030c00a400c303d50030c016c00c307890030c039400c30d830030c1cec00c3060d0030c1bf400c300670524401761aae005d8013801761bf2005d80018017610ea005d86b080176079a005d81e480176008e005d844a801761a3e005d86c8801761a3a005d80008017619f6005d84ab80176144e005d81e180176137a005d867c80176078e005d81798017607ae005d81ed80176149e005d81298017607da005d80148017607aa005d802d801760ada005d83bc801761bb6005d85ce801761652005d83c48017615aa005d8578801760df2005d844880176038e005d81b38017610be005d8425801761042005d82218017607b2005d8166801760796005d82c7801761b06005d81e88017619ca005d8430801761806005d853780176142a005d82cd801761736005d8021801760296005d81658017601c6005d8320801760a52005d865480176057e005d812d80176040a005d81478214a008f0d570023c009c008f0df90023c000c008f08750023c3584008f03cd0023c0f24008f0d1d0023c0004008f0cfb0023c255c008f0cf90023c0f1c008f02f30023c0f5c008f03db0023c293c008f02530023c0fb4008f00290023c0f0c008f056d0023c1de4008f0ddb0023c2e74008f03d50023c26f4008f005b0023c0d9c008f07890023c0efc008f0a270023c0b54008f0d910023c2084008f03d90023c0b34008f03710023c0f2c008f041b0023c1bb4008f0047002ec0adc00bb0807002ec1b7400bb090b002ec202c00bb0ce5002ec334400bb0cd9002ec0d1400bb01b9002ec0f9c00bb0861002ec300c00bb0c2d002ec12e400bb00df002ec361c00bb0c09002ec166c00bb02a5002ec052c00bb04e1002ec17d411e1004781e68011e07920047867d8011e0786004781df8011e0dda004784ab8011e07aa004784de8011e00b6004781ed8011e0ada004781b38011e0f12004781ec8011e19f2004781e38011e0072004780dc8011e180e004781f38011e0b6e0047801e8011e00ce004780428011e0c560a80801cc33ec00730de1068f4009e0002002784258009e1042002781ed8009e07ae002781ea8009e1bf2002786ed8009e059a002786ab8009e05e60027867e8009e078a002780238009e111a002784498009e048200278013800e6056e003984a0800e60ff6003984b1800e6185200398415800e6117e003981e4800e6055a003980f7800e603ea003983c4800e600b60039818d800e6079a0039821a800e60bce003982c7800e607a20039801c8017607ba005d84f480176149e005d845180176134e005d8195801760ae2005d816a801760ade005d817680176051e005d86868017610a6005d816d801760bde005d802e80186182e00618601801861812006180508018609fa006180958018601f20582802ec208400bb03d9002ec33f400bb03c5002ec0f0400bb064b002ec31e400bb003f002ec042400bb04df002ec057c09f9002780238009e1126002784468009e0002002781ec8009e07aa002786fc8009e1bb6002781668009e1aae0027867e8009e00c2002783778009e0dd6002783748009e0136002784df8009e12ae0027867d8009e0792002781e68009e086a002782f28009e1186002782c78009e0dce0027801c8009e077a002784f48009e0ae200278013801761032005d802880176009a005d850d801760156005d82b9801760012005d80718017609c6005d83118017615e2005d84bd8017600ba00b58064814ba01570ddb0055c0dc4015700010055c026c015709570055c33ec015703c90055c0f64015700610055c1bbc015700470055c224c015706eb0055c2234015706e90055c37e4015703cd0055c10d40157058f0055c0f4401570d570055c00e4015709e90055c15c4015700270055c0b34015703d50055c2064015700510055c02040157056f0055c220c015702370055c0f5c015703610055c0904015703410055c0bcc0157020d0055c02a40157018f0055c315c015702730055c25b4015707530055c06bc11c500a98052802a6076a00a9819b802a6067a04a08052c0cd41405) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d81ea800761bf2001d86ed80076059a001d86ab8007605e6001d867c80076078e001d81e5800760836001d82d9800761092001d817c8007610e6001d837d800761126001d84dc800761462001d84cc80076039e001d8006800761b9e001d86e6800761b92001d8015800760b1e001d8699800761456001d80f480076145e001d83b3800760f12001d816a80076086a001d81f3800760542001d81e68007607da001d81e48007607c2001d867d800761a3e001d806d800760786001d856e80076077e001d84de800761646001d818080076003a004d80268026e07be009b86448026e0212009b80a88026e024a009b804d80286006e00a182ac80286019600a1829f8035a006f00370050c03ac014300c704574026e024a009b83c48026e07b6009b81ec8026e07aa009b80568026e0086009b83a08026e0ab6009b80bc81772009b03010026c0f54009b031b0026c33e4009b03c70026c163c009b04350026c0fb4009b00db0026c1e24009b084b0026c2084009b03d90026c0b34009b03cb0026c0be4009b0a770026c1564009b00430026c03ec009b00cb0026c011c009b0cd70026c0cac009b014b0026c190c009b053f0026c0c3c1ad5004780978011e029e004780928011e0a76050a800ec0f54003b031b000ec0efc003b02a1000ec1804003b084b000ec2084003b03d9000ec0a9c003b06a1000ec1dbc003b0785000ec0074008f00c50023c22cc008f05330023c150c008f063b0023c2004008f) (ReplayFast.packedGroup 0 0x76004a001d811d800760c02001d8154800760002))))
def a6 : List (Nat × Nat) := [(14,0x3880f1072038418009f), (18,0x1c40788390180090), (19,0x38107101fc0fc07c035418004d02480f80700260100074032008), (27,0x7f03d01b80ae04f02480f806e019), (28,0x1978aa81c4078830013809802780b0040011), (35,0x4081fc0f205e02e016c09e04a01f00ec05e01a), (46,0x1978aa81c4060027813009002f00c005e029), (48,0x6af0e203f01e2081030813c06002f0148080022008), (82,0x1b00b704c825011e087), (84,0x6e03601a00ce066831016e09e04c825012008f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8542800360a42000d8211800360e96000d80d88003608de000d80d4800360356000d84d8814a2001700250005c1804001702a90005c0004001708210005c0f6c001703d90005c0f5c001703d50005c37e400170ddb0005c355c001702f30005c33f40017023b0005c00740017000b0006c26fc001b082b0006c34b4001b02bd0006c1bac001b03c90006c1c4c001b03cd0006c10d4001b058f0006c0f44001b0dcf0006c0f74001b032b0006c217c001b06f90006c293c001b0d970006c0b54001b0c4d0006c315c001b003f0006c28ac001b01e90006c14a4001b0d850006c00cc001b0c930006c11ec001b04690006c1bb4001b01090006c0b84001b02890006c0e5c001b01d30006c2594001b09790006c269c001b02a70006c137c001b02ed0006c057c09f9000b800e8002e004a000b811d8002e0c02000b80008002e07b6000b81ec8002e07ae000b81ea8002e1bb6000b81b98002e1aae000b81798002e19f2000b81e38002e0f12000b80068002e10be000b837c8002e13d2000b85278002e05aa000b80058009e079a002781f68009e07920027867d8009e0786002781df8009e0ada002784de8009e1b1e002783758009e0ef2002785128009e1456002780f48009e0a52002786c28009e00b60027818d8009e005e0027868f8009e05ba002782348009e07c20027801f8009e0512002781cb8009e0e7e002784bc8009e134e002783768009e09be002781008009e0682002781208009e06c2002780e98009e12ca002780368009e12d20027823a8009e0ed6002781508009e0d460027815c813ca00170d570005c0bcc001703d70005c0f6c0017000d0005c293c001702d50005c27a4001706f90005c217c001702f10005c1e24001702c30005c0074001700250005c08ec001702d70005c2084001704430005c0f64001703d50005c376c001703730005c0dc4001708ff0005c21440017032b0005c0c7c0017000b0013c2234004f03410013c0904004f03610013c074c004f0a510013c2654004f09690013c11d4004f057b0013c0ab4004f01f50013c0a84004f02d30013c0df4004f09a70013c0bb4004f028f0013c07ec004f08530013c0d74004f096b0013c0ae4004f0ddd0013c0b74004f01e90013c11ec004f09650013c0b84004f02a70013c13f4004f015f0013c0584004f00270028c016c09e50027866e8009e19060027801f8137a001703d50005c0034001702f10005c355c001708510005c0c7c001702d70005c23fc0017032b0005c0bcc001703d70005c0f6c00170a4f0005c0b54001709e90005c217c0017001d0005c0094001700010005c0f640017000b0013c33ec004f03c30013c0efc004f056d0013c26f4004f06eb0013c230c004f06ed0013c2894004f0d850013c1ba4004f004d0013c1cfc193d000b81ea8002e001a000b81788002e1aae000b84288002e063e000b816b8002e11fe000b81958002e13d2000b837c8002e003a000b80128002e0476000b82218002e07b6000b81ec8002e07ae000b86ed8002e06e2000b81798002e0792000b82b88002e0016002783758009e1186002783768009e00660027801380146057a005180268014603a2005181b48014610fe005181a28014610f2005182bd801460bee005180cc8014604060051828980146134e005180f681b7a009b03d50026c016c009b06eb0026c00bc009b06ed0026c1ff4009b07890026c212c009b08210026c0f64009b06e90026c257c009b098f0026c0c04009b00510026c013c009b006d0026c022c009b06930026c2a8409b1003381eb800ce07b600338527800ce05aa0033842f800ce07b2003381ea800ce144a003386c2800ce0dd20033839f815ca004f000d0013c217c004f0d570013c0bcc004f00250013c08ec004f0cfd0013c0f14004f00010013c311c004f04790013c0b74004f047b0013c27a4004f03c90013c15c4004f001d0013c002c004f06eb0013c00bc004f06ed0013c0f54004f02f10013c2144004f031f0013c0b5c004f08ff0013c0cac004f03d70013c0f6c004f0a4f0013c0b54004f06f90013c1e24004f04430013c0f64004f0df90013c317c004f09b50013c35fc004f05730013c119c004f073f0013c03d4004f028f0013c0e64004f06e90013c269c004f03690013c0ba4004f02050013c139c004f02b10013c04f40165000b80068002e13d2000b81e48002e0ae2000b81788002e1aae000b84288002e05ae000b847f8002e0656000b867e8002e078a000b81e08002e0bca000b83728002e05e6000b81eb8002e07b6000b85278002e05aa000b837c8002e10be000b83c48002e003a000b80128002e0476000b83008002e0002000b84108002e07b2000b81ea8002e07e6000b845f8002e0ef2000b85128002e1456000b80f48002e0a52000b86c28002e12c2000b82b78002e08f6000b816e8002e08d2000b82b98002e05c2000b816d8002e0512000b84d38002e05da000b80138002e09fa000b80848002e01f2000b82178002e19c2000b83598002e0066000b800580136005e06828013c179c004f04350013c3624004f05f30013c1bdc004f00cd0013c01dc0a71000d83c4800360586000d800e80036004a000d811d800360c02000d8000800361042000d81ec8003607aa000d86fc800361bb6000d81b98003606e2000d86ab8003605e6000d867c80036078e000d80068009e1b9e002786e68009e0b1e002785128009e086a002781e68009e07920027867d8009e1a3e002781e18009e0baa002781df8009e0dd60027801380136091a004d81f6801360056004d815b8013603a6004d86ce81bb2004f03d50013c0004004f0d570013c0094004f06010013c37e4004f0dcf0013c163c004f04350013c0f34004f03c90013c33ec004f03c30013c26f4004f031b0013c0efc004f0dcd0013c2894004f0d1f0013c33e4004f03c70013c0bcc004f0a2b0013c0f9c004f01e90013c0074004f0ddb0013c218c004f08450013c3614004f09610013c1bb4004f03e10013c002c004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb83528002e086a000b82c78002e05ea000b817b8002e0436000b81098002e11b6000b84ad8002e0bce000b81bb8002e0702000b81bd8002e1a4e000b867f8002e19ee000b86fc8002e1aae000b81798002e0d9e000b82958002e0462000b825f8002e056e000b80e68002e1b9e000b86cc8002e07a6000b86278002e05aa000b85088002e0dde000b820c8002e1a0e000b85368002e03a2000b843d8002e133a000b83768002e140e000b86f38342200030df90000c376c000303730000c0dc400030d570000c0bcc000303d70000c0f64000303db0000c110c000300010005c0094001706010005c002c001b0d630006c3584001b085f0006c1be4001b0a4f0006c0f34001b03c90006c33ec001b03c30006c15b4001b0d8f0006c1de4001b0a2b0006c07a4001b0d850006c235c001b08530006c0a24001b09a70006c0804001b000d000ec103c003b050f000ec08cc003b0751000ec14a4003b0a99000ec0e5c003b0481000ec125c003b06a3000ec0644003b06f5000ec0d4403ed000d81ec8003607b6000d86ab8003605e6000d8012800360c02000d86fc800360016000d86b1800360df2000d81eb800360002000d86b080036079a000d81e48003619f6000d81e1800360ada000d80f48003610be000d86c2800360ef2000d846b8003610a6000d814480036134e000d8100800360406000d81b3800361456000d86c7800361bb6000d81b98003610ee000d844f800360eb2000d824c800360d56) (ReplayFast.packedGroup 0 0x2e1bb6000b80008002e0d76000b867d8002e0786000b81df8002e19f2))))
def a7 : List (Nat × Nat) := [(0,0xe203c41c80c0), (5,0x7883901c20c0), (38,0x1740aa81c404f027013007402780e005e029)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f84e6800fe1846003f81cd800fe0762003f823b800fe056e003f8433800fe03ea003f842c800fe037e03a48013c0b0c004f038b0013c0e24004f0027001fc15c4007f04b5001fc00fc008b026f0022c08dc086d003f81e6800fe086a003f82c7800fe07ba003f81e9800fe07b6003f81ec800fe07aa003f82b7800fe004a003f8212800fe06e2003f81d0800fe07a2003f842d800fe04da003f81b5812ca004f03cd0013c10d4004f058f0013c0f74004f03d30013c0d2c004f02630013c0f6c004f03890013c093c004f02310013c002c004f00250013c09bc004f08a90013c11f4004f03d10013c373c004f02c5058740096079a0025821a800960b1e002581ee8009607a6002584108009607b2002581ea800960ade002580068009607a2002586e7800960292002583278009602e2082e8006c0f5c001b035f0006c0d2c001b02630006c110c001b03db0006c09b4001b039f0006c0dac001b04ad0006c0d74001b033302914002e0742000b821d8002e0056000b82568002e056e000b813681e2a00030cf90000c355c000302f30000c376c00030df90000c0004001702f50005c0bdc00170cf70005c33fc001706a50005c1aec001709190005c0e04001702130005c0e0c001703770005c086c001708630005c10d4001705e30005c179c001706d90005c33ec0017095b0005c236c001703c30005c0efc0017000b0006c3584001b0d650006c2844001b06f30006c341c001b05690006c0034004b02330012c21f4004b056d0012c0094004f06eb0013c1d14004f0027001fc24ac007f0365001fc0b74007f0033001fc3424007f01e7001fc261c007f0991001fc21b41a750033805f800ce0dee0a948013c376c004f00010013c1aec004f0cfb0013c0f0c004f03bf0013c0094004f06eb0013c355c004f0cf90013c1a94004f0df90013c002c004f0d610013c0bcc004f0cff0013c0034004f02330013c218c004f087d0013c15b4004f02f70013c0e04004f03770013c3594004f06f30013c15a4004f02f50013c084c004f021b0013c2844004f0d070013c33dc004f0d050013c115c004f0d030013c236c004f095b0013c179c004f04350013c2464004f0d270013c2574004f00270019c34240067099f06a74009e06360027805f83552004b000d0012c355c004b0ddb0012c33e4004b00010012c1a94004b0df90012c002c004b0d650012c3584004b0cff0012c218c004b09190012c1aec004b02f30012c2684004b02530012c0094004f0cf50013c082413bd002586ed8009600020025835d8009619f6002581e1800961aae0025867c800960d4a002586fc800960016002586b08009605e60025867f80096001a002581198009610c60025843e800960ada0025817a8009605ee00258109800960436002581c08009606ee00258508800961a0e00258684800960122002586b2800960de6002582b4800961a06002582208009601760d668006c0004001b02f50006c376c001b02f70006c084c001b021b0006c0e04001b0d570006c0bcc001b03770006c33e4001b06a50006c37e4001b000b0006c3584001b0a110006c341c001b06bb0006c33ec001b0d650006c1bcc001b05690006c0c6c001b0cf70006c3414001b09a30006c0f0c001b03bf0006c236c001b095b0006c179c001b04350006c33fc001b08630006c2464001b0d270006c0b34001b0d1d0006c0034004b06eb0012c1dc4004b00250013c24ac004f0a090013c0b74004f086f0013c0964004f069b0013c017c004f00270019c34240067002f0019c34d4006701dd0019c09ac006702950019c2274006702270253400be0ada002f83c0800be1a6e002f8185800be00ce04f08013c16b4004f00bf0013c0254004f07390013c022c0fd1002586ed8009600020025835d8009619f6002581e180096077e0025817a8009605ee0025810980096043600258005800961a0a00258006800960ee2002583758009619f2002584ad800961a4e0025867b800961a3a002582d6800960702002586ab8009605e600258352800961bf2002586b08009606ee002586b2800960de6002582b480096142200258683800961a06002580858009613460025822b8009611b6002582f380096086a0025848c8009619fe0025825880096127200258376800960ffa0025800e800961a12002580128009e1a6a002781638009e040e0027826e8009e0d12002786858009e009e002780788009e128a002784ed8009e008a002780658009e029605308012c1aec004b0cfb0012c0f0c004b09390012c3474004b02f50012c0bdc004b02130012c086c004b0d070012c0c6c004b03bf0012c33e4004b095b0012c2464004b0d270012c33dc004b056d0012c1e04004b0d5f0012c2454004b0cf50012c0da414b1001d837b80076012a07e68006c0004001b0cf90006c0bd4001b0ddb0006c0bdc001b021b0006c084c001b095b0006c349c001b0cf70006c1aec001b0d1d0006c16b4001b03810006c355c001b02f30006c0ddc001b06a50006c37e4001b000b0006c3584001b0a110006c341c001b0d650006c1bcc001b02eb0006c33ec001b03c30006c0efc001b04350006c163c001b03830006c2464001b000d000ec1bb4003b0d4b000ec24ac003b0365000ec183c003b069d000ec1e0c003b0d4d000ec0b74003b02b7000ec06d4003b06e9000ec1214003b0a9d000ec0a84003b0067024e400361bb6000d8000800361232000d867f800360eae000d86ab8003619f2000d8352800361bf2000d8005800361aca000d81298003605ea000d817b800360436000d81098003612b6000d86938003619ee000d835d800361a3a000d82d68003619f6000d81c08003605e6000d86b08003606ee000d8379800360ad2000d8508800361a0e000d8682800361346000d81e18003611b6000d82f380036086a000d84318003600b2000d8006800761a12001d8105800761a8a001d84ef800761a6a001d8685800761abe056c8006c1bdc001b07e10006c0b1c001b00bb0006c277c19e9) (ReplayFast.packedGroup 3 0x2781e18009e04c6002781a58009e06be0027867d8009e0792002781e68009e086a002782c78009e07a6002783548009e007e002781ee8009e024e002780138013e0472004f80058013e10ce004f80228013e0f16004f81e88013e1b9e004f815b8013e0292004f81958013e0a02004f82608013e02fe004f8169813fa008b04430022c0f6c008b026d0022c0e7c008b036b0022c12b4008b035d0022c08540a21000b811c8002e07ae000b81af8002e0696000b81318002e0712000b81b88002e0422000b811f8002e00160045820280116089600458127801160f3603a28013c0f24004f03cd0013c00fc004f002702b9400fe07ae003f81af800fe04c6003f816b800fe0df6003f81ed800fe07aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f82c78013e1a66004f86988013e086a004f81e68013e0792004f81f08013e19f6004f807a8013e0786004f86dc826f2001b03db0006c0e24001b026d0006c0e7c001b08a90006c0034009f024702654009e0f12002784398009e1042002781ec8009e07ae002781ea8009e00020027816c8009e19fa002781e28009e077e0027845f8009e07e2) (ReplayFast.packedGroup 1 0x4f81618013e0002004f867c8013e078e004f81e58013e0836004f82d98013e001a004f83c58013e14e6))))
def a8 : List (Nat × Nat) := [(0,0x3c41c80c0), (5,0x3b587102000fe07c03c41ca0e106a832415209f), (6,0xe204001fa0f107283841900a9), (14,0x75638181900bc04f01b80bc05202000f806402200e), (18,0x1a243880fe07c03c41ca0d40660320152049), (19,0x174438810007f03c41c20c004f826005e028), (23,0x6b12fc02b0150090034014009e0380148098040011), (25,0xeac70303901a00c804f01b80bc05a02900f804801c004), (31,0x6b10e204001f20f1072838415209f), (34,0x7101fa0f107403941a80c905c0290138098), (39,0x7102000fe07883841900c0054824005e0280100074032011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfd0005c0f140017000b0013c009c007f0ceb001fc31b4007f0cc1001fc15ac007f0ccf001fc0fc4007f0d19001fc0164007f0897001fc177c007f03c3001fc3204007f0cbf001fc33ec007f0181001fc03cc007f026d001fc0e7c007f04cb001fc0f24007f02d3001fc0f34007f0b85001fc13dc007f0b41001fc1604007f056f001fc1eec007f079f001fc2f9c0dd1002780058009e07ae002780008009e089200278013800fe007e004f862d8013e1692004f863d8013e18a2004f86478013e00b2004f867d8013e112e004f82ef8013e0792004f86468013e1916004f81e68013e1416004f83268013e170a004f85a0815ba007f0027001fc0f5c007f035f001fc0004007f0449001fc002c007f02d9001fc33e4007f03c7001fc0f2c007f041b001fc16cc007f003f0027c0f24009f0cfb0027c3474009f03c30027c289c009f08970027c0efc009f09bd0027c1bb4009f004f002fc011400bf0003002fc014400bf058f002fc1fac00bf0d33002fc0fbc00bf090b002fc2cbc00bf0bb1002fc29cc00bf03ed002fc03cc00bf0db9002fc1ba400bf005f0036c0f9c00db07550036c065400db022103ce4017e0f12005f83d28017e0032005f80738017e1206005f852a82d82008b00010022c0f5c008b04490022c0f64008b07790022c33ec008b05d10022c1e24008b035f0022c0d2c008b02630022c0b64008b0cf90022c0f1c008b026d0022c0e7c008b064d0022c12b4008b03e70022c0844008b02150022c011400bf0ab5002fc0fb400bf0dbd002fc201400bf0085002fc023c1aed003f8000800fe07ae003f8224800fe05ca003f81e6800fe086a003f86b7800fe0b96003f82c7800fe007e005f83c58017e172a005f844b8017e17260b70801fc0004007f02d9001fc0f34007f0435001fc163c007f03d3001fc1aa4007f05cb001fc0b94007f0d6f001fc1e24007f03d7001fc0d7c007f0449001fc0d2c007f0263001fc0f6c007f03d9001fc0f54007f02b5001fc0e24007f02ef001fc09b4007f039f001fc2264007f0889001fc0dac007f064d001fc132c007f0763001fc12b4007f02ed001fc0a34007f09ef001fc15bc007f02d3001fc049c007f0211001fc0854007f0907001fc2154007f0501001fc0114007f02c5001fc0b3c007f0179001fc05f4007f0ab5001fc070c007f09ad001fc15c4007f0b51001fc1f8c007f00ad04024009e0002002781eb8009e0892002780058009e007e002780138017e1916005f862d8017e18f6005f86288017e191e005f802c8177a004f000b0013c0004004f003f0013c000c004f07790013c0f5c004f04490013c2084004f03d90013c0f54004f0cf90013c0f1c004f03cb0013c106c004f07890013c009c00bf0cfb002fc347400bf03c3002fc289c00bf05d1002fc225c00bf03bf002fc26f400bf06ed002fc013c00bf03cd002fc0f8400bf0051002fc163c00bf0d33002fc0fbc00bf090b002fc03a400bf00f1002fc2eac00bf059d002fc2a2c00bf059f002fc2aa400bf008703534014607a6005181ee801460f16005181e880146100e0b68801fc0d2c007f0263001fc0f6c007f026d001fc0e7c007f036b001fc132c007f04ad001fc27bc007f0433001fc0dec007f0333001fc00fc06dd004f844b8013e05ca004f821a8013e1ade004f82e58013e0b1e004f84038013e07a6004f81ee8013e0f16004f85758013e15ea004f85858013e168a0b008013c0004004f03d70013c1124004f02e50013c0f24004f03cd0013c10d4004f0d6f0013c172c004f058f0013c009c009f02eb0027c2224009f08970027c2dc4009f0b9304ff4009e05b2002781e48009e079a0027821a8009e0b1e002781e98009e0d52002782e58009e05ca002786b78009e0ae6002783c48009e07ba002783558009e004e004f80128013e007e004f85ca81e2a007f026f001fc0d2c007f0263001fc0f6c007f039f001fc0dac007f079f001fc12b4007f09ef001fc08740a210027821a8009e0b1e002781eb8009e06be002781318009e0886002781ed8009e07b2002781ea8009e05b2002781c48009e07420027822d8009e151a002780be8009e0c9e002781e88009e04da002781b58009e11d2002781bf827ba001706fb0005c0f6c001703d90005c0f5c001703d50005c0004001703890005c33f4001708730005c009c001709bf0005c2d2400170cfb0005c0f24001703cd0005c10d40017058f0005c0f4c001700bd0005c002c007f0c6d001fc333c007f0c53001fc3464007f0c83001fc015c007f078b001fc09b4007f039f001fc22a4007f0899001fc132c007f0c87001fc0bb4007f0203001fc0b4c007f085b001fc28e4007f05d9001fc06cc007f0a1d001fc0124007f05bd001fc1324007f0571001fc0a9c1a85000b821a8002e0b1e000b84398002e07ae000b80008002e0892000b801f8002e18f6000b862a8002e18a2000b802b8002e0f16000b800580032004f06fb0013c0f6c004f03d90013c0f5c004f02b50013c0004004f038b0013c0e24004f02c30013c009c009f08ef0027c1bbc009f06ed0027c231c009f09410027c0c04009f004f0028c330400a3056b0028c320400a305df0028c0f0c00a30cbf0028c33ec00a3026d0028c0e7c00a308a90028c226400a304cb0028c321c00a302030028c0b4c00a302470028c216c00a30a390028c219c00a301b30028c012c00a304c90028c0e9400a30a4d0028c24f400a302570028c15cc00a304b50028c09840921004f80138013e0dda004f815a8013e118e004f81808013e07aa004f818e8013e1282004f83778013e11de004f81618013e10e6004f84258013e1042004f81ec8013e0002004f867c8013e078e004f81e58013e0ef2004f8027801460016005182c7801461a660051869880146086a005181e68014607920051867d801460786005182e880146137a0051800a8014617d6005186dc801460b92005182e68014606420be88005c0f5c0017035f0005c0d2c001702630005c21cc0017078b0005c002c0089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2780138013e0f16004f81e88013e056e004f801f8013e07ba004f812f8013e0736004f81b18013e0762004f86128013e08ee004f80fa8013e10ce004f842c8013e037e03a4801fc0f64007f03d5001fc02f4007f031b001fc0474007f012703ed4009e05b20027821a8009e0b1e002781e98009e0d52002781ea8009e00b6002781618009e07b20027805e8009e0df6002781ed8009e07ae002781c58009e0712002781728009e05de002781368009e073e0027844c8009e0996002783b18009e0406002781238009e10b60027808e8009e10ce002780d98009e0992002781d28009e054e0027849e8009e04ae002784b38009e096a00278162811ea001703db0005c0f54001700010005c0b940017) (ReplayFast.packedGroup 2 0x9f03d90027c0f54009f00010027c0b64009f0cfd0027c0f14009f03c10027c1bbc009f0c690027c192c009f082b0027c0c2c009f001f0027c1f2c009f05ed02f94009e086a002782c78009e07a60027837d8009e07b6002781eb8009e07aa0027816c8009e0d52))))
def a9 : List (Nat × Nat) := [(5,0x1c408003f81e20c004f8260120028), (19,0x35887102000fe07883941c209f02480bc052008), (31,0x7100fe07d03c81b8092029), (34,0x1ac0cbc1c407f03f41e20c906002a413e09801800bc05a011), (39,0xd621c4078830013809804801fc09e04d02480b8052010), (40,0x76b35797403880fe07e03e01c008001800bc05a019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfb0062c0f0c018b09390062c0efc018b0d1d0062c0f54018b0cf90062c0f1c018b02b70062c229c018b06dd0062c35cc018b0b8d0062c0f9c018b03ed0062c00a4018b00df0062c35b4018b066b0062c0a94018b04e10062c3354018b008503d8402fe0f1200bf81df802fe07b600bf81b5802fe073e00bf81ea802fe05b200bf867c802fe078e00bf805d802fe0ada00bf81a6802fe095a00bf8108802fe042a00bf8107802fe119600bf81f3802fe156a00bf81f6802fe1b7a00bf806f81bc2017703d5005dc0c6c017703d7005dc33e4017703c7005dc0f2c0177030b005dc283c01770671005dc251c017708bd005dc01a40177013f005dc356c0d2900b58172802d605de00b5804d802d607aa00b5802d802d60f1200b58376802d6111200b581ec802d6000200b5816c802d619f200b581e3802d6079600b5820d802d6015600b58668802d60fe200b5865d802d6121200b58644802d6114e00b58074802d601e200b58699802d60bf600b5833c802d60fc200b58315802d611ee00b58034819ea015703d50055c016c015707890055c1bb4015703d90055c33e4015703c70055c0474015700f50055c35e4015700690055c02340157013f0055c18ac015700ab005ac3354016b03d3005ac229c016b0d33033d402ae0dda00ab81ea802ae063600ab8093802ae0f6200ab8273802ae07da00ab822c802ae056e00ab85c681b7201370d6f004dc1d8c01370c1303f94013e0002004f81cf8013e04da004f81ed8013e0996004f81698013e07b2004f81c48013e1132004f81008013e05da004f81778013e004e004f80058013e0df6004f81eb8013e07aa004f816c8013e05ca004f867e8013e0792004f81e68013e1ade004f82e58013e115a004f83b18013e0fe6004f80278026e0ae6009b80368026e013600ab8055802d6056e00b58453802d616fa00b5802c802d6105600b585c6802d60c8e00b58659802d6196200b5804b802d6014200b5809f82c52015703d50055c00040157026d0055c0e240157039f0055c0f6c015708990055c0bb4015704cb0055c0b4c015702e50055c0f3401570d6f0055c172c015702ef0055c22b4015707630055c1fcc015703d90055c08040157006d0055c026c0157031b0055c33f401570af90055c02840157082b0055c1bb4015700050055c03cc01570b850055c13dc015705810055c1eec01570139030240286000200a181308028607aa00a1809380286079a00a1815e8028607b200a1816c80286058200a1818580286012e00a18486802860be600a18050802ae08fa00ab81d981292014303cd0050c08bc014302350050c15c40143056f0050c244c1889009b80008026e04c2009b86348026e18f6009b81d98026e0596009b81178026e0ae2009b80878026e0e56009b80bd81b0a00db03db0036c0dac00db038b0036c0e2400db0c130036c307c00db02c50036c025400db081d06324013e07aa004f80938013e079a004f81768013e07b2004f85008013e02fa004f80a38013e0772004f82808013e0e5a004f853c8013e0ae2004f83548013e05aa004f822d8013e13ae004f863d8013e18a2004f802c8161a004f03d50013c002c004f031b0013c212c004f08210013c0f64004f00010013c0b64004f0cfd0013c0f14004f03c10013c21cc004f004f0013c0f24004f00270036c0f3400db02390036c098400db04350036c179c00db058f0036c0f4c00db008b0036c1e2c00db03d10036c0adc00db09410036c01b4013703bf004dc0f7401370dcf004dc0cac0137009b0050c0fd40143082b0050c0ecc0143030b0050c34e4014302e10050c09bc0143064b0050c1fbc01430c770050c10040d89009b81ea8026e024e009b81ec8026e017a009b818d8026e1826009b860f8026e058a009b804a8026e153e0c648045c0984011702390045c1bec011703db0045c0f64011703d70045c0e2c011703890045c09b40117039f0045c2264011704cb0045c1c0c011704910045c080c011702470045c216c011704b50045c219c011701b30045c22ac0117093d02644013e10e6004f81ea8013e0016004f818d8013e057a004f84258013e07b6004f81ec8013e0002004f867c8013e078e004f81e58013e0836004f82d98013e19f6004f868e8013e1832004f868f8013e0786004f82ea8013e0f06004f844b8013e1652004f82b38013e077e004f849c8013e0f12004f83768013e0602004f85678013e0ada004f80278022e0f16008b85398022e0b1e008b86998022e14ee008b86058022e1b7e008b803a8022e015a008b86068186a009f03db0027c0d9c009f02710027c0d34009f07890027c1bec009f03d90027c0f5c009f03890027c0e7c009f08990027c132c009f02030027c0804009f085b0027c118c009f01b30027c0a94009f04c90027c0a9c15a9002780058009e07aa002780008009e19fa002781e28009e0782002781e48009e0ae6002781e68009e1bb20027821a8009e0bce002782c78009e07a6002780138013e009e008b83c58022e07a2008b815b8022e1282008b84158022e0616008b80368022e07ba008b84b88022e1b9e008b808e8022e024e008b81958022e007e008b82278022e064e07d28036c1bec00db03db0036c0f5c00db03d50036c097c00db039b0036c0d8c00db03b10036c309400db04770036c07d400db08670036c216400db01bf01d24013e0002004f80058013e079a004f867e8013e078a004f81e08013e1bb2004f80138013e086a004f82c78013e07a6004f84398013e0df6004f81ed8013e07b2004f81eb8013e056a004f81c48013e05ca004f81778013e04da004f81cf8013e1152004f844c8013e0996004f83b18013e0ade004f81018013e05a6004f81238013e10b6004f84338013e0366004f82648013e074a004f815b8013e127a004f82b88013e009e006d802f801b61056006d8376801b6118e006d807a801b60602006d851c801b6009606bc802fc0f5400bf031b002fc208400bf03d9002fc0c2c00bf0dd7002fc00640f95) (ReplayFast.packedGroup 3 0x8a70062c2984018b0b470062c2e14139100bf8027802fe19f600bf81e1802fe077e00bf8376802fe001600bf815e802fe127200bf868e802fe183600bf81ec802fe07b600bf8000802fe071200bf81cf802fe113200bf8100802fe040600bf81b5802fe111200bf8136802fe05de00bf8013802fe07aa00bf816c802fe05ca00bf867c802fe078e00bf81e5802fe083600bf83c4802fe013600bf81e6802fe016a00bf81f0802fe04c200bf8062802fe017e00c786688031e0fe200c7865d8031e121200c786448031e1a6600c782fd8031e141e00c782b68031e069a00c782568031e042200c7810a8031e041e00c784658031e07ce00c7855a8031e01ce00c7837880fb2018b02c30062c0af4018b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c70062c0f2c018b00c50064c0f9c019303ed0064c0064019300df0064c031c019302b70064c229c0193046f0064c249c019302a70064c1d6c01930a5f035f4031e07aa00c7818d8031e0afe00c785b18031e007a00c780338031e117a05608062c0f54018b031b0062c0f64018b02e50062c35bc018b05cb0062c22b4018b07f30062c230c018b) (ReplayFast.packedGroup 0 0x18b06fb0062c0f64018b03d50062c33e4018b))))
def a10 : List (Nat × Nat) := [(19,0x1c408003f81e20e1060027c130090), (39,0xcbe1c408003f81fa0f1060027c130090), (47,0x6b10e201fc09e04d02480b4052011), (54,0x35887101fa0e506002a812008003f81e405e029), (69,0x1c408003f81fa0f1072838419209f), (77,0x6b10e203f81c007c03800c005e029), (80,0x344871025010007883b01920c004802000fe07901f00b4052011), (85,0x6b02e807101fc0fd070030013e09804801e409203001780a4022008), (90,0x2e807101fc0fd078838018009f04c024009203001780a4022008), (93,0xba01c407f03e01c00c003c80bc05a0290100064022008), (95,0x38810007f03f41e20c004f826012002f), (98,0x5d00e203f81e20e006703301800af04f826812c09003e01e406002d0148064022008), (99,0x6af2e807101e20e005781e40a004f01800b405202000c8044018008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1802780286000200a181cf8028604da00a181ed80286099600a181698028607b200a181c480286113200a1810080286040600a181468028605da00a181b580286111200a181778028607ae00a1837d80286001600a1844880286056e00a1844a80286112600a181ea8028605ca00a1867e80286079200a181e6802861ade00a182e580286115a00a183b1802860fe600a1857c8028601b600a18050803ae105600eb8374803ae01d600f1862b803c6170e00f1850e803c6139e00f1842a803c605aa00f18124803c60e5a00f18662803c602f608d08075c0f5c01d703610075c110c01d7034d0075c253401d7035d0075c118c01d708550075c0aac01d702a50075c0b3c15fd00a181e480286061600a18050803ae012e00eb83c6815ca01b703d5006dc049c01b70893006dc0f2401b703cd006dc172c01b703d7006dc1bec01b70891006dc0adc01b70895006dc33f401b703c5006dc0f0401b706ef006dc31ec01b7064b006dc20ac01b700d7006dc0b1401b700d9006dc31f401b7072b006dc043c01b7017b006dc05f401b703ab006dc280401b702cb006dc24a40ae500d9813c8169201af030b006bc0f5401af0127006bc208401af03d9006bc000401af02d9006bc0b9401af090d006bc17cc01af0b05006bc01cc01af017d006bc050401af063102774009e009e002780008009e073e002781368009e07b6002782658009e05a6002781ec8009e07120027844c8009e0402002781018009e06d6002781778009e07ae0027837d8009e0016002784488009e056e0027844a8009e06c2002784498009e1042002782218009e07aa0027816c8009e05ca0027867c8009e078e002783c48009e004e00d7867d8035e1a3a00d7868f8035e078600d7860d8035e013600d7806b803660ada00d981a680366129a00d983038036606ba00d9823180366138a00d9815580366054a00d986de8036607da00d98267803660112067c806bc347c01af0d1d006bc0b0c01af02bd006bc208401af03d9006bc0f5401af02c1006bc01bc01af0b75006bc005401af04a5006bc1f1401af02e3006bc0b740925004f80008013e073e004f81368013e07b6004f82658013e05a6004f81c48013e1132004f81768013e1112004f81778013e07ae004f837d8013e0016004f84488013e056e004f844a8013e1126004f84108013e07b2004f81ea8013e05ca004f867e8013e009e00d784df8035e169200d7867d8035e079200d781e68035e1ade00d782e58035e115a00d783b18035e0fe600d785928035e017e00d7806a8035e0dd200d7800a8035e114a00d782678035e063200d781848035e15da00d780be829e201ab03c5006ac0efc01ab03f1006ac112407e900bf8000802fe18da00bf8224831ea009f03d90027c0f6c009f00010027c0e24009f039f0027c2264009f02030027c0a34009f026d0027c132c009f036b0027c0f5c009f06fb0027c2244009f02b70027c2254009f03610027c224c009f04430027c0e2c009f02c30027c009c009f0cfb0027c0f0c009f056b0027c098c009f034b0027c196c009f04210027c12b4009f049b0027c2714009f02250027c12d4086d002783c48009e0586002781cf8009e04da002781ed8009e0996002781698009e07b2002781c48009e1132002781018009e05da002784448009e05de002781eb8009e035a002781b08009e1126002781ea8009e05b2002781c58009e05ca002781e48009e079a002786b78009e0b96002783b18009e0fe6002780938009e16fe002783548009e0a02002780be8009e1426002782c08009e09ee002781d58009e05a2002780778009e0596002782b98009e04c2002782dd8009e09220027825a8009e0eae002784e28009e0e02002781088009e0452044a8005c0f64001703d50005c0004001702d90005c33e4001703c70005c0f2c0017041b0005c002c004f02bd0013c009c009f004f005fc000c017f00c9005fc0f24017f0cfb005fc3474017f03c3005fc306c017f0897005fc0efc017f0939005fc1bb4017f00cb005fc02fc01ab0567006ac255c01ab00d5006bc229c01af090b006bc339401af0cd9006bc21841a7100d581ea80356063600d5867c80356078e00d581e580356083600d583c5803560b1e00d586998035607de00d585988035614c2068c8065c33e4019703c70065c0f2c0197041b0065c16cc01970cd10065c229c14e500bf805f8032e07aa00cb802d8032e019200cb81e48032e19f600cb81e18032e077e00cb83768032e057a00cb849c8032e1a3a00cb860d8032e000600cb867c8032e078e00cb81e58032e083600cb806580356056e00d58453803560dba00d584858035619b200d5866a8035616d200d582c780356189600d584bf8035616da03ec8065c1e24019708970065c33e4019703c70065c0f2c0197041b0065c1e2c019700bb0065c163c01970ae10065c0fbc019706e90065c2cfc01970b370596402fe000600bf805f8172a019300030064c0f540193031b0064c1bec0193084b0064c2084019303d90064c0f5c01930cfd0064c0f34019304350064c172c0193058f0064c0f4c0193078b0064c0f44019300bd0064c0adc019308a70064c2df4019301490064c0efc019300bf0064c20ac019303f50064c0c2c019308710064c15bc01930b990064c04840193017f0064c05bc019301630064c05c4019304530064c19bc01930c690064c173c019305db0064c0f7401930a0d047d402fe086a00bf82c7802fe07a200bf83c5802fe07a600bf82f3802fe172a00bf83eb802fe112e00bf85b783192009f00270027c002c009f02bd0027c0f6c009f03d90027c0f5c009f00010027c0e24009f02ef0027c09b4009f039f0027c2264009f08890027c0a34009f02030027c013c017f0cfb005fc3474017f03c3005fc306c017f03bf005fc24e4017f06ed005fc02fc019305670064c255c01930def0064c191c01930aaf0064c2154019301b30064c2ac4019300c50064c3344019307f10064c3284019308a70064c34cc1b25) (ReplayFast.packedGroup 3 0x30b0075c036c01d703cd0075c03ac01eb03e1007ac002401eb0da7007ac0fb401eb043d007ac03c401eb02bb02a4403c6104200f181ed803c607b200f18035803c6010600f1835b803c6015a04ea8075c0f5c01d701ad0075c225401d703610075c224c01d7080d0075c098401d705bb0075c0ecc01d7075b0075c08bc01d702350075c1c0401d708f9024d4029e061600a7800a8029e07aa00a7818d8029e0df600a781728029e079600a7820d8029e07de00a784938029e0b8e00a786d38029e07da00a7821e8029e057600a782a58029e0c7200a780358029e00ce00a780418029e014e00eb858f803ae105209ca806dc0bbc01b70d6f006dc172c01b70763006dc1fcc01b70af5058040286004e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8950013c224c004f03db0013c0f64004f03d50013c0004004f03890013c0b94004f0cf90013c0f1c004f026d0013c0e7c004f08990013c2224004f04cb0013c0a34004f02030013c0804004f02d30013c013c004f031b0013c009c014300a10075c33ec01d70d1d0075c347c01d703c30075c306c01d705670075c255c01d700150075c0efc01d7) (ReplayFast.packedGroup 0 0x13c0f5c004f06fb0013c002c004f08910013c0adc004f))))
def a11 : List (Nat × Nat) := [(5,0xe204001fc0f1060027c130090), (19,0xe204001fc0fd078830013e090), (83,0x3581a1cba01c407c03c41c00af055027c0f806001f00c005a029010007402200a), (95,0x3c41800b704800b8050010), (100,0x1a243880fe07e03c41c00c004f8260120029), (101,0xba01c407f03f01f00e006002400f0011), (106,0x18d8ba20f107282dc05c028), (107,0x6b10e204a01f00f1070030012008003f81e407c03001680a404001d), (108,0x7101e20cf05802bc15409f), (109,0xd625d00e203f81fa0f8070030013e09c03800c005a020), (120,0x1c4094817006002d012008003a00c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x655007dc325c01f706f7007dc00a401f70811007dc380401f70dff007dc021c01f70085007dc023c01f700b9007dc050c01f7056f007dc15cc01f70237007dc083c01f704ad007dc0e8401f70a69007dc03f401f702a5007dc1a1401f7057f007dc03ec020f02a10083c1f94020f02d10243403f6041e00fd811b803f604a200fd81c5803f60f3a00fd8255803f612da00fd8121803f6148a00fd819e8103201f703d7007dc0d7c01f70093007dc0f6401f7006f007dc1e2401f702c3007dc1bec01f70821007dc241401f7057f007dc055401f702a1007dc16f401f703b7007dc1ddc01f702a3007dc0ac401f701d5007dc130c099100f98169803e602b200f98255803e6054a048a800cc024c003303d9000cc01bc003302e5000cc0bc4003303c9000cc0f34003307f3000cc21d400330435000cc163c003303dd000cc0cac00330821000cc0f6c003303d7000cc0b840033026f000cc15bc00330019007cc27dc01f3007b007cc058c01f30df1007cc16dc01f30573007cc15c401f30275007cc291c01f3070f007cc37ac01f302ed007cc0b4c09f900b181eb802c606be00b18131802c6012600b181ec802c600de00b18172802c605e200b181e4802c6079a00b183f9802c610ea00b1821a802c60b1e00b181ee802c6065600b181ea802c6063e00b182f3802c60f1200b18410802c6088600b181ed802c605b200b1800a802c6016200f9832a803e60ae200f9837b803e6005200f98408803e60fbe00f98363803e60d0a00f98044803e6010a00f98047803e6017200f980a1803e602ca00f98165803e601c600f982b7803e6062a00f982bf803e6091600f98027803e60ae600f98267803e6054200f98243803e6020e00f980ac803e605a20a968058c2084016303db0058c0f64016302e10058c09bc016309050058c15bc0163007f0058c058c016301090058c1adc016300b1027e40286079a00a1800580286114200a1843a802860df600a182218028607b600a181eb80286000200a1867e80286078a00a183778028618d200a1863680286117e00a181a58028606be00a18050803e60b9600f986b0803e601f200fb815b803ee16fa00fb80dc803ee06d200fb855e8300201f302e5007cc002c01f30875007cc10d401f3058f007cc0f7401f302f1007cc1fcc01f30ba9007cc0f6401f3006f007cc179c01f30789007cc110c01f303db007cc0f5c01f303d5007cc000401f302d9007cc307401f30c3d007cc05c401f30c7f007cc185c01f301b9007cc0da401f30abd007cc17cc01f3085d007cc29a401f30a47007cc018c01f30701007cc0b8c01f302a7026d4028607ae00a181af80286058600a18005802860df600a181ea80286000200a1812880286014200f9815b803e601ea00f981d0803e6005600f98075803e6050200f9813e803e6106a00f980f9811ca01eb06fb007ac0f6c01eb03d9007ac0f5c01eb03d5007ac29a401eb0c01007ac1eac01eb0203007ac20c410a900eb8131803ae0caa00eb8128803ae10e600eb81a5803ae07b600eb81ec803ae095a00eb8368803ae130600eb8600803ae126a00eb80fc803ae0a2209ee800fc2084003f03db000fc0f64003f02e1000fc09bc003f056f000fc0424003f001f0075c1c3401d7007f0075c058c01d704fb0075c02c409f900a1867e80286078a00a181e08028610e600a183f7802860c9600a180058028604a200a181ec8028600de00a181eb8028606be00a186348028605ca00a1817880286079a00a183f98028610ea00a1821a802860b1e00a181ee80286065600a181ea80286063e00a183c4802860df600a1842580286104200a18000802860f9200a1835980286014200eb8162803ae106a00eb838b803ae057600eb80f9803ae054200eb853b803ae08e200eb8269803ae0b0600eb8176803ae02b600eb81fb803ae020e00eb803c813f2014303cd0050c31a40143000b0050c21d4014304350050c163c014303dd0050c0f640143006f0050c0b94014302f10050c1fcc014307890050c33f4014303c50050c0f04014308730050c192c014307c90050c1acc014307ef0050c0944014303d70050c0d7c014307790050c00040143034b0050c098c01430d290050c0f540143031f0050c0b0c014306fb0050c110c014303db0050c009c0143056f0050c09bc014302370050c1954014304370050c31f4014302e30050c2a1c01430b1b0050c013c014304ad0050c0d5c014303a10050c028401d708550075c25b401d702910075c06fc01d7074701024028607b200a183c4802860f9200a184108028607aa00a18522802860aea00a1815380286020e00a1826b80286099e00a18043802860d6a0b0c8027c085c009f021d0027c083c009f05110027c266c009f07f50027c07ec10610027832f8009e00fe070c8005c1bec001703d90005c0f5c001703d50005c0004001702d90005c33e4001703c70005c0f2c0017041b0005c16cc0017000b0013c224c004f08950013c2244004f02b70013c009c009f00030027c1e2c009f02fb0027c163c009f09110027c10d4009f03ef0027c0f34009f03c90027c33ec009f0d1d0027c347c009f0b890027c29cc009f004f0050c2d24014305670050c255c0143030b0050c028401d70cd70075c0cac01d706330075c25440b0900a1867c80286078e00a183c5802860b1e00a1821a802861a6600a181e580286083600a181f780286171200a181e680286079200a1867d802861b2600a181f680286061600a182d98028614e600a1844b8028607b200a181ea80286000200a1805e80286024e00a1857480286172e00a183398028607c200a181708028604c200a1811780eca009f078b0027c163c009f04350027c0f34009f03c90027c33ec009f03c30027c0efc009f0cf90027c0f1c009f03cb0027c106c009f05b30027c29cc009f03ef0027c2e24009f08970027c34cc009f07eb0027c0f64009f07890027c2b84009f0ae30027c2cbc009f0b270027c2b9c009f06a70027c050c009f0b570027c29f419ad) (ReplayFast.packedGroup 3 0x1981ee800660656001981ea80066063e001982f3800660f1200198161800661096001984108006600020019816c8006619fa001981e280066016200198667800661a32001986418006606020019836d80066003200fb800a803ee004e00fb82e6803ee0ade00fb8188803ee046e00fb82cf803ee116200fb8171824c2016300930058c0f640163006f0058c002c016302510058c21cc016308750058c0f24016303cd0058c10d40163058f0058c0f7401630cfd0058c0f14016303c10058c1794016306e50058c0b94016302f10058c1fcc016305e70058c1e24016306fb0058c0f6c016303d70058c0f54016300010058c0b64016302630058c0d2c016300b1007dc344c01f7042f007dc006401f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9410058c03d4016303f10058c0e840163002b0058c0d7c016300eb0058c08c4016302370058c0a04016302e10058c15c40163056f0058c20d4016300290058c0aec0fa9001981e4800660142001980498006607b200198037800660582001980058006604a2001984398006605ca0019817880066079a001983f98006610ea0019821a800660b1e) (ReplayFast.packedGroup 1 0xcc002c00330251000cc0f24003300a1000cc1e24003302c3000cc0f64003303d7000cc000400330cfd000cc0f14003300190058c0adc0163))))
def a12 : List (Nat × Nat) := [(5,0x7102000fe078830013e090), (12,0x32f87102000f1070830013e09804800bc05a028), (15,0x34487101e20ed07281f40e803001680a803a014), (19,0x3e813406002d015008003a014), (39,0x10007f83e01ca0e106f034019a0c505f02ec1700b7059027013003b), (80,0x1a24388100078830013e09804800bc050010), (122,0xe204001fe0f1070835014009f), (124,0x4b01d80d0066831010207d02e80c005a02a), (126,0xe204001fe0f107603941c20ce066832413e08c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bb0099c1ba402670bed0099c04c40267083f0099c0cac0267029f0099c2eec19a1011581eb8045606be01158000804560696011581ec8045600de0115867d804560786011581df804560586011582218045607b6011581ea80456056a0115867c80456078e011580dc8045606d20115855e80456111e0115853480456148e0115808a804ce10060133813a804ce010a01338047804ce07da01338305804ce1aee013381f0804ce07ce013383aa804ce032a0133819e81e72026303d50098c0efc026306ed0098c0c74026303d90098c01bc0263056b0098c0b0c0263084b0098c208402630cf90098c0f1c026303cb0098c12ec026306e90098c2fb40263083f0098c0054026303010098c0a7c026305cd0098c2eec0263092705f5404be121e012f821a804be0bce012f8461804be0b96012f86b0804be0b1e012f81ee804be17520bb68092c0f5c024b035f0092c0004024b034b0092c0efc024b07890092c2284024b08750092c110c024b03db0092c0f54024b02b50092c3364024b0ce90092c334c024b0d1b0092c03cc024b06e70092c36e4024b04310092c06e4024b03690092c2af4024b088f0092c29a4024b0a470092c200c024b02e30092c09d4024b02a70092c328c024b00e50092c2954175d00a1800080286003200a1867d80286078600a182b58028604c600a181df802860dda00a184de80286144e00a1868e80286058600a180058028605e200a181ed8028607b200a181eb80286056a00a181728028605ae00a184398028604a200a1846380286128200a180508049617da0125813a8049604620125832a80496148e012583878049605c2012581c9804961bea012580fd8049606fe09ee8050c0054014303d90050c01bc014303bf0050c1e24014307f30050c230c01430bef0050c1c94014306b306dc400660016001984508006610ea00198178800661042001981ed8006600020019816c8006605ca0019867e80066078a001981e480066079a0019821a800660bca001983f9800660b1e001981ee80066065600198050800660032012582e5804961ac2012585d480496024a012f845f804be0dda012f8373804be114e012f8079804be187a012f8218804be06d2012f8095804be058a012f8080804be025e0131862f804c6069a01318232804c60342013182b7804c60b46013180a3804c602de0131851e822da025f02e50097c0f34025f08750097c10d4025f058f0097c0f74025f02f10097c1fcc025f0ba90097c0f54025f031f0097c1e24025f03d90097c0f5c025f02d90097c098c025f035f0097c20d4025f047d0097c124c025f02bb0097c0b2c025f02e30097c09d4025f07310097c15c4025f00770097c2f3c025f012902f9404060002010181708040604de0101813880406198a01018080804be0b46012f80b78107a025703cd0095c230c02570bc90095c03cc0257032b0095c0f540257031f0095c179c025705e30095c10d4025707890095c0f6402570bc50095c2f1c02570a9302b84049600160125843a804960792012581e68049611420125800c804961ac2012582e5804960142012581728049605e2012583f980496086a012582c78049607ba01258195804960df6012581ed8049607ae01258049804961796012582b780496023a0125815b8049616fa012582d08049603720c00808ec024c023b03d9008ec01bc023b02e5008ec0f34023b0875008ec10d4023b058f008ec0f74023b02f1008ec1fcc023b05cb008ec2ea4023b08a1008ec3584023b05e7008ec178c023b03db008ec0004023b0cfd008ec0f14023b00eb008ec042c023b01b9008ec0da4023b0115008ec0e84023b0345008ec27bc023b0ccf008ec0fc4023b0d1905db404560f12011581ed8045607ae011581ea8045610ba0115853480456148e011584018045605c6011581538135a021700930085c0cac02170cfd0085c0f14021703c10085c1794021706e50085c1e24021703d90085c344c0217042f0085c2f3402170bc90353403ae07b200eb8037803ae10ea00eb81e6803ae114200eb86b0803ae0b9600eb8172803ae05e200eb83f9803ae086a00eb82c7803ae07ba00eb8195803ae0f1200eb8159803ae187200eb8082803ae0c5e00eb861b8160a003303c9000cc02840033000b000cc21d4003303cd000cc10d40033058f000cc0f74003302e5000cc0bc4003307f3000cc0b0c003306fb000cc110c003303db000cc0f64003303d7000cc0f54003302b5000cc0004003302d9000cc33f4003303c5000cc21cc00330251000cc006401d708bf0075c1bb401d708c70075c250401d700b10075c03ec01d705710075c03ac021702c50085c041c02170c5f0085c0d34021703670085c11940217091d0085c1184021702010085c07fc021708310085c2324021701ed0085c07d4021704c90085c24d40217042d0085c08dc021708830085c11f4021704bf0085c0984021706df047e4041e04a20107837d8041e07b6010781ec8041e07ae010781ea8041e04c6010781a58041e06be0107841a8041e0e2e010785f88041e03e2010780f98041e0e5e010782388041e126a010781018132201f7000b007dc094401f706fb007dc110c01f703db007dc0f6401f703d7007dc0f5401f70001007dc09d401f70231007dc195401f70a47007dc11cc01f7070f007dc24c401f7038f007dc07b401f701f5007dc080c01f701fb007dc141401f708e103ab403ae118600eb8376803ae0bce00eb821a803ae0f1200eb81ec803ae07aa00eb837b803ae005200eb86d7803ae0b7a00eb86d8803ae09f200eb8044803ae010e00eb82da803ae0d66067a8058c0b94016302f10058c1fcc016308750058c10d40163058f0058c0f740163032b0058c1e24016308210058c0f6c016303d90058c0f5c016303d50058c0004016302d90058c0e24016302e10058c09bc016302710058c3314016301090058c1e64016300890058c0574016304fd0058c0bb4016300af0058c20b4016308310058c1d24016300630058c0b8c0e61) (ReplayFast.packedGroup 3 0x3c1000fc21cc003f064b000fc002c003f08a1000fc31bc003f0875000fc31c4003f032b000fc3474003f03c9000fc0f54003f005b000fc0c6c003f0789000fc0b0c003f084b000fc2084003f03d9000fc0004003f0091000fc01bc003f0c49000fc007c014300fb02b8400660016001982218006607b6001981eb8006600020019800c8028619f600a1868e80286078600a181df802860ad600a181a58028606be00a1805080456056e0115836e804560372011581b480456157a0c008050c0284022b0019008ac33ec022b03c3008ac0efc022b06ed008ac15ac022b09bd008ac289c022b0d1d008ac0b0c022b000b008ac2284022b0875008ac0b94022b011d008ac0494022b012f008ac04540267))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f81958027e18d2009f81ea8027e00b6009f83c48027e07b2009f81eb8027e0f92009f82a78027e0d66009f80438027e1b56009f804f837ca003f0cfd000fc0f14003f) (ReplayFast.packedGroup 0 0x9f867e8027e078a009f81e08027e0fde009f83258027e1a3a009f81e48027e079a))))
def a13 : List (Nat × Nat) := [(12,0x1c408003c418009f04c024005e028), (15,0xe204001e20e1060027c12002f01680a4028010), (79,0x3880c004e026012007d03c813c06002f01500a4040010), (88,0x1ac438810007f83c41da0e106f030017c02f0160074032011), (117,0x34487101fe0f1070030013e09801780b404001d), (125,0x38810007883b01c20cf06002b813e090), (128,0x7883b418008003e81d00c205801e00b0040011), (131,0x38810007f83c41d80e507083381600ae054827c130090), (133,0x1ac438812e060027013008003e81e40c202f0168080038011), (149,0x344974038812e07f827c10007d03c81900c20300178080032011), (151,0xd625d00e203f01f00e003e81c006002f0168080032011), (152,0xd605f80e203fc1c00c004f827013009003e81d006002f01680a0040011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4628025c0c04009703db0025c0d9c009703d50025c016c0097031b0025c1e240097084b0025c2084009703d90025c33e4009703c70025c0f2c00970cd90025c0f4400970cd30025c346c0097058f0025c03cc00970a770025c302c009704d30025c0afc009700ad0025c012c01eb0463007ac0a940aa900cf804a8033e086a00cf83f98033e0b9600cf86b08033e0b1e00cf81ee8033e014200cf86718033e1a1e0b9e8050c10d4014300050050c29840143068d0050c30fc0143015b045b400e600320039800f800e6012a003981ea800e600b6003983c4800e6001600398000800e605b20039867e800e6078a003981e0800e610e600398128800e6013e0039801c80286056e00a184a080286165200a1807a8028607e600a181e480286074200a184c280286005600a181a68028604e200a181e680286095a00a1811880286047200a1821a802860bce00a1816e802860ae200a182b9802860dee00a18014802861bb20966801cc00640073001f001cc21cc0073009f001cc0254007303d5001cc016c007302bd001cc1e24007302c3001cc002c007303db001cc000400730cf9001cc0f1c007300390050c0f34014303c90050c33ec01430d1f0050c0f0c014309390050c15b40143034d0050c09c4014303670050c03ec014303ed0050c00a401430ad50050c0a94014300170050c118c014303e70050c0afc014300fd0050c1dcc014300e301f0400e605860039800f800e6003200398439800e6013e0039801c8028605ae00a1804a8028607aa00a1802d80286057a00a183c48028607b600a181ec80286000200a1816c802860e4a00a1819580286014200cf867d8033e1a3e00cf81e18033e077e00cf849c8033e0dda00cf84618033e060200cf85328033e0c5600cf80588033e015a00cf803b8033e181a00cf82f98033e0236049c8058c0254016303d50058c0c6c016307890058c212c016308210058c2afc016306910058c0c3407f500a1816180286003e00a1800c8028610e600a1804f80286007200a1816b802860e4a00a182f380286086a00a1804a8028607aa00a1802d80286063600a183c480286001600a181ec80286000200a1816c8028605ca00a181e480286014200b18671802c61a1e00b18631802c604e200b1807d802c60ae200b1837b802c6005200b1833e802c60d0e00b18042802c61a7e00b1836b802c60ae600b182b7802c601fa00b180cb802c6033e00b186bd802c607c600b1808d802c600ea00b18020802c6105a0c268050c33f4014303c50050c0f04014305e50050c1b94014302c30050c007c014300190050c21cc0143009f0050c00e4014302d70050c1c94014305e70050c10d4014300950050c0f540143005b0050c1e24014308210050c0f64014303d70050c0004014302d90050c0014014300a10058c329c01630d130058c09c4016300fb0058c15c4016306f70058c00a40163067d0058c3714016300870058c02140163008d0058c02e4016301430058c19e4016309eb0058c15fc016308d50058c1acc016302ff04c940286003200a1800f80286000a00a181618028610e600a1804f80286007200a1816b802860e4a00a182f380286086a00a180058028604a200a1804a8028607aa00a1802d802860f1200a1837d8028607b200a180008028605b200a180588028601f600a182b8802860dee00a1833e80286011200a1833c802860b6a06b2801cc21cc007302d7001cc002c007308a1001cc0004007308ff001cc333400730d1b001cc0f3400730271001cc0f24007300fb001cc00e41945009f804a8027e141e009f86878027e159e0d12800fc0f54003f0019000fc0c6c003f000b000fc2284003f0875000fc1bec003f03db000fc0f64003f03d7000fc0004003f02d9000fc0b94003f0d1d000fc31bc003f0c69000fc31c4003f03c9000fc0f34003f0435000fc027c003f02b7000fc007c01430c730050c3584014300f30050c2df4014301b90050c0da401430c2f0050c3004014309210050c1874014307970050c30fc014308b70050c0d14014305a10050c0b740143082d0050c17cc014305830050c058c0143016b0050c12e40143056f0050c01dc0143011f0050c03dc014300cf0050c1b34014302a50050c1394014305390050c3194014302cb0050c0b8c0a51001f804f8007e056e001f800c8007e0016001f81ed8007e07b2001f81eb8007e0002001f867e8007e078a001f81e08007e10e6001f81288007e01ea001f83f78007e0742001f84c28007e0056001f800f8028618ca00a181a68028604e200a181b380286095a00a181428028604fe00a18230802860402070e804fc3474013f03c9004fc0f34013f0435004fc002c013f0875004fc31c4013f0c69004fc2284013f0c6f004fc0064013f0789004fc2084013f03db004fc0f64013f03d5004fc0004013f02d9004fc027c01430c730050c3584014300f30050c30f401430c7f0050c06e401430c2f0050c1874014307970050c30fc014305f30050c22dc014305830050c05bc014301690050c03dc014309930050c0c8c09ed009f868e8027e0792009f81e68027e086a009f80058027e1142009f86378027e10ea009f86388027e0656009f86338027e10c2009f86348027e07aa009f800c8027e0636009f83c48027e0586009f837d8027e1096009f84108027e07b6009f81ec8027e07ae009f80008027e05b2009f867e8027e078a009f81e08027e10e6009f81288027e0c96009f83f78027e003e009f86328027e069a009f81388027e06ce009f807d8027e18fa009f837b8027e013e00a181628028608c200a1815f80286040200a180ff802860f9200a18464802860d6600a180fa80286099200a18153802860e8200a18043802860cc203fe804fc0f6c013f0367004fc3474013f03c9004fc0f34013f0c69004fc34a4013f0821004fc0f64013f0cfd004fc0f14013f03c1004fc027c014302bf0050c01d4014300ad0050c01dc014304630050c17a4014305f30050c0a940143011b0050c1f0c1235) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b81df8012e1272004b82b68012e0dda004b81a68012e04e2004b81b38012e009600f5807a803de1b5200f781f6803de04ea00f78129803de107e00f78523803de08e600f781a3803de03da094a807ac0b9401eb02f1007ac21d401eb08a1007ac033c01eb03cd007ac0f2401eb0cfb007ac0f0c01eb03bf007ac025401eb0cf9007ac0f1c01eb03cb007ac249c01eb0d91007ac270c177d00ad81e6802b6079200ad868f802b619f600ad81e1802b6077e00ad8376802b6060200ad81ed802b6013e00ad82b6802b606ce00ad8000802b604e200ad81a6802b6012a00ad815e802b619f200ad81e3802b61b5200ad8532802b61bee00ad81f6802b6016200ad81f3802b6107e00ad815f802b6033e) (ReplayFast.packedGroup 2 0x12e0072004b800f8012e0032004b815e8012e0016004b84508012e10ea004b81788012e0df6004b82218012e07b6004b81eb8012e07aa004b80008012e05ca004b867c8012e078e004b825d8012e013e004b80678012e079a004b81e48012e19f6004b868f8012e0786))))
def a14 : List (Nat × Nat) := [(15,0x1c408003c418009f04c024005e010), (28,0x1c408003c41c20c004f826012002f), (37,0x388100078830013e09c04c024005e020), (79,0xe2030013809801780b4052011), (80,0x1ac438808003e81e40c20300148080032011), (86,0x6b02aa07101fe0f1060028013e09c04c02400e805c01780a4040011), (88,0x5540e204b80e802f01500a4028011), (103,0xd621c407e03e01c00c004e02600fc07001780a4040011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f1009bc0f54026f0001009bc0b64026f02e5009bc10d4026f05e7009bc1fcc026f05cb009bc3584026f058f009bc0f74026f0ba9009bc04d4026f0b79009bc2e7c192d0135837b819f20267009d0099c0af4026700190099c0b0c0267000b0099c0004026702750099c094c026701150099c253c026703950099c0e44026704a50249402760086009d81eb802760df6009d800c802761122009d815b80276112a009d8449802760586009d8005802760002009d867c80276078e009d804e804ce079a013381e4804ce19f60133868f804ce078601338513804ce137a013382b5804ce06960133808a804ce07da01338014804ce1742013380728047e0052011f800a8047e07b2011f80378047e0f12011f81618047e1142011f843a8047e1042011f81ea8047e0002011f816c8047e19f2011f81e38047e0796011f820d8047e07de011f86728047e19a2011f866c8047e10c2011f85fc8047e0dee011f80688047e0d0a011f80448047e011e011f818a8047e120a011f80ac8133a022b03d7008ac0d84022b0443008ac0f6c022b03d9008ac09d4022b0253008ac291c022b070f008ac0e84022b0341008ac07ec06b9009d80218027607ae009d837d802760032009d844880276056e009d844a802761126009d83c4802760016009d84508027610ea009d81788027607b2009d81ea80276056a009d80008027605b2009d81728027619fa009d81e280276086a009d82f3802760fe6009d82e5802761ac2009d82c78027607ba009d85d480276022a009d84de80276117e009d81e18027619f6009d81e480276023e009d82b8802760dee009d85e880276013a01338094804ce0e620133803b817ca024b00e50092c00a4024b0bc305494047e07b6011f81ec8047e07ae011f813a8047e04a6011f85238047e0e1e011f84a78047e0742011f81a08047e03f6011f84f781592022b02e5008ac0bc4022b07f3008ac21d4022b0435008ac163c022b03dd008ac2ea4022b032b008ac0f54022b031f008ac179c022b02c3008ac0f64022b0001008ac0b64022b02c1008ac01bc022b0093008ac2f2c022b00d1008ac0434022b03c9008ac347c022b0015008ac00e4022b0a35008ac03b4022b0b1d008ac20b4022b01290281404360ade010d8025815c201a306f704084012e0002004b81378012e04ea004b8116824c2008703d70021c1bec008700190021c2244008702b70021c2254008708930021c1e240087000b0021c2284008708750021c0f6c008703d90021c0f54008700010021c0b64008702e50021c33f4008703c50021c0f04008706ef0021c347400870c6f0021c31c400870c730021c192c008703c90021c0c7c0087032b0021c060c008701050021c0f340087001f0021c00e4008708bf0021c31940087005b0021c254c0087094d0021c059c008701710021c217400870a470021c30140087061d0021c09d4008705830021c20b4008705f30021c31f4008700430025c0434009700d1029b400e6020a003980c1800e60656003983c4800e607b200398037800e6186e003983178160a003f000b000fc2284003f0c6f000fc0414003f0875000fc31c4003f0183000fc0cac003f03d5000fc0c7c003f03db000fc0f5c003f02cd000fc03b4003f0309000fc2174003f0a47000fc1df4003f0275000fc1b2c18f9001983c4800660016001981ed8006607aa001980008006605b20019867c80066078e001981e58006608360019800c8007e057a001f802d8007e003e0039804a800e60072004b802580456056e0115805c80456037201158600804560742011583d08045601ee011581e68045607920115867d804560786011581df804561272011584538045612160115867280456124e0115843080456141e011582b680456069a011581388045616da011582568045607da0115816e8045600520115837b8259a01ef0789007bc228401ef0875007bc0bc401ef03d9007bc0f5401ef0001007bc0b6401ef02e5007bc10d401ef05e7007bc1fcc01ef05cb007bc358401ef058f007bc016401ef03dd007bc2ea401ef0d39007bc2e0c01ef0cb3007bc1bdc0cf900b9850c802e6165200b982e5802e6079a03c88025c00e4009700190025c007c009700950025c0af4009702c30025c002c009708a10025c21d4009700010025c33e4009703c70025c0f2c0097004b005cc03dc017303cd005cc0f2401730cfb005cc0f0c017303bf005cc24e4017306ed005cc04540173011d005cc15b40173034d005cc03d4017303ed005cc023401730cd1005cc01841761008d80148023619f6008d81e180236077e008d837680236057a008d849c80236012a008d81ea8023600b6008d8161802360002008d816c802360656008d85e080236011a00b980c182ec2011b03d50046c016c011b07890046c2084011b03d90046c33e4011b03c70046c0f2c011b041b0046c0fbc011b0ce50046c249c011b08610046c1bdc011b0a930046c259c011b00870046c0234017300b9008fc19e4023f011b008fc2354023f07a9008fc15740839011d81ea8047619f2011d81e3804760796011d8507804760ca6011d8493804761a66011d86c88047600d2011d809f804760d1a03dc808ac0064022b02bd008ac002c022b001f008ac00e4022b004b008ac03dc022b03cd008ac0f24022b0cfb008ac0f0c022b0939008ac0254022b02c3008ac2284022b0001008ac33e4022b03c7008ac0f2c022b0cd9008ac346c022b0a0f008ac15b4022b034d008ac03d4022b0ca3008ac0184176100f7804a803de0f1200f78450803de10ea00f78178803de07b200f781ea803de000200f7816c803de05ca00f7821a803de0bce00f783f9803de0b9600f786b0803de0b1e00f781ee803de1a7200f785d4803de014200f78376803de18c600f781df803de069a00f781e1803de19f600f781e4803de01ea00f782b8803de0dee067c807ac0f6c01eb0369007ac1bec01eb0443007ac0f5c01eb03d5007ac09d401eb0253007ac291c01eb0473007ac07b41579) (ReplayFast.packedGroup 4 0x33000b000cc228400330875000cc1bec003303db000cc0f5c003303d5000cc0ad400330cf9000cc0f1c00330789000cc0064008708930021c2254008708910021c0adc00870043004ec0274026702bd0099c016c026700950099c04cc02730137009cc0fb4027303cd009cc00a4027303c9009cc33ec02730d1f009cc0f0c027303bf009cc01d4027300e5009cc018402730105009cc2e6c02730b9d009cc2e940273088f009cc291c02730d33009cc0b8c027303dd009cc19f40273016504a94018601ca0061801480186012a006181ea8018600b60061867c80186078e006181e5801861a36006185d180186174a0060803ac0f3400eb03c9003ac33ec00eb03c3003ac0efc00eb03d5003ac0c6c00eb0095003ac00a400eb03d7003ac1bec00eb0891003ac0adc00eb005b003ac225400eb0d1f003ac1a1c00eb01ad003ac224c00eb0789003ac228400eb0875003ac0f6c00eb03d9003ac0ad400eb0001003ac0b6400eb0cf9003ac0f1c00eb03cb003ac106c00eb03ef003ac339400eb0cd1003ac336400eb0927003ac218400eb0a0f003ac2a4c00eb0cc9003ac021400eb034d003ac09c400eb094d003ac0d9c00eb05bf003ac1b5c00eb088f003ac0f8400eb03e7003ac170c00eb0ad9003ac04e400eb0d75003ac0afc00eb0075009ec118c027b019701f1404e6012a013981ec804e605da01398404804e60dfe0139808d835ea026f0095009bc1e24026f08a1009bc21d4026f))
def a15 : List (Nat × Nat) := [(12,0x7102000f1060027c12002f), (15,0x7102000f1060027c12006102a808003a010), (28,0xd621c403e81e40c205401780b404001d), (37,0x10007f83c419e0cd06002b8158090), (48,0x6340e203f01e20c003e018409e02f014808003a011), (58,0x35807101fe0f1060027c13206002780bc052011), (70,0x19783880fc078838018009804801f40f204f01780a4040011), (92,0xe2038018009c04c0240042011), (104,0xeac703097019009e03701800bc054011), (122,0x1c408003fc1e20e5067829013e09d), (123,0x6b10e203fc1e20e0060027c13a09801780a4042011), (134,0xd1210007f83c41800ae056024009c04c), (138,0x1c408003fc1e20e5067829013e099), (142,0x5d00e203f01f00e006000bc05a0290100064022008), (143,0xe203fc1e20e0067030013e06002780c005e02d014008003a011), (146,0x1d58e0655409701f40c806102780f8076030017808003a011), (154,0xeac703097019009e03e01b80bc052011), (155,0x1ac43880ff078838019c0c004e00bc052011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780038003e057a000f818d8003e0086000f81fa8003e18aa000f86288003e1272000f80078004618ae001181388004601f60011800b8004600ae0011816280042002f03db000bc0d9c002f0271000bc0d34002f0043000bc0944002f0873000bc21d4002f06fb000bc110c002f03d9000bc0f5c002f03d5000bc1194002f091d000bc1184002f0201000bc07fc002f0831000bc2324002f01ed000bc07d4002f0803000bc24d4002f042d000bc08dc002f0955000bc220c002f038f000bc0984002f04bf000bc0d74002f037904cd4004600020011802180046194a001182b38004619f6001181e480046079a0011868a80046077a00118439800461a4a001186288004618aa0011843a80046191a0011868b8004619fa001181fa8004600620011815280046002e00118008801261926004982d68012615360049807e8012601c605728018c0efc006308730018c1bec006308210018c0f64006300310024c15fc009302a706a34008e06ce002381388008e069a002382398008e148e002383878008e03da002384a58008e0dbe002381008008e06fe002381c18008e08c2002383828008e050a04be8007c0064001f08730007c0004001f000b0007c010c001f0c550007c21d4001f0c8d0007c001c001f001f0007c003c0047032b00114010e04a20043837d8010e0886004381ed8010e07b2004381eb8010e07aa0043813b8010e1466004382398010e0e1e004381d08010e03e6004380f68010e03f6004381008010e0f1e004383ad8010e069e004381a380d720047030b0011c025c004703d50011c0c6c0047084b0011c208400470c510011c3494004703fb05314003e000e000f815e8003e003e000f804b8003e0046000f84398003e05ae000f800c8003e0016000f84508003e196e000f847f8003e1a36000f86458003e1936000f86518003e079a000f8007828ca0047000b0011c0004004702750011c08c40047091f0011c03ec0047038d02864001e0016000781288001e003e0007800c8001e0df6000781ed8001e07b2000781eb8001e07aa0007815a8001e00020007867e8001e1692000784df8001e01aa0007867d8001e0dda000784638001e1282000781e48001e0602000780218001e0ae2000780038008e058a002380118012604ee0049855c801260402070e8011c002c004700190011c007c00470cfd0011c0004004703d70011c0354004709410011c2d2400470cfb0011c0f24004709bf0011c0ad4004708c70011c1bb4004703010011c010c004705710011c001c004702c50011c0b94004702f10011c0f34004707f30011c0b5c004707250011c0cac004702510011c1bec004708210011c0f5400470c530011c0d7c004708350011c041c004701f30011c0b840047026f0011c11c400470c930011c0bb4004701090011c197c0047015d027e4001e19fa000780008001e07ae0007806a8001e16920007867d8001e0792000781e68001e1186000781728001e05e2000783f98001e05ae000783928001e056a000784638001e0dda000784df8001e04a2000784398001e0df6000782218001e07b6000781ec8001e07aa0007809c8001e004600078003801260ade0049813b8012614660049813780126046e00498239801260e1e00498122801260766004980f68012603f60049825f80126072206de8003c33f4000f09bf0003c0004000f03d70003c0354000f06ed0003c0b94000f02f10003c2d24000f0cfb0003c0f24000f03cd0003c1fcc000f08c30003c04e4000f00150003c21d4000f04430003c0f6c000f03d90003c0f54000f0c530003c0fd4000f02630003c0d2c000f035f0003c324c000f026f0003c08dc000f004f0003c12b4000f03a10003c00c4000f02a10003c001c009307770024c15cc009301f30024c121c0093023d0491400c60dda00318180800c607aa0031818e800c61042003181ec800c60afe003182bb800c6122e00318024800c6007a00318033800c600f600318020800c6006a09d48011c0054004706fb0011c2084004703d90011c0a9c004700230018c00c4027b0d47009ec16f40ffd01398180804e60cbe01398024816da008702e50021c002c008702f10021c0f34008707f30021c0b5c008707250021c0cac008702c10021c0944008708210021c0f5c0087050f0021c09d40087091f0021c03ec0087010d0021c1c3c008702e10021c04240087065f0021c0bb40087015d027e4007e0032001f80058007e1142001f843a8007e0df6001f81eb8007e0002001f816c8007e19fa001f81e28007e0782001f83778007e1a3a001f86378007e18f6001f86388007e017e001f84158007e0792001f813b8007e123e001f81e68007e0ae2001f80218007e1126001f844a8007e18e6001f86b08007e0c96001f85be8007e0266001f800f804e6058a01398304804e614fe01398390804e60ae601398516831da0087000b0021c006400870c7b0021c247c00870d1d0021c0f24008705710021c0f34008708a10021c31bc008708750021c31c40087032b0021c0f540087031f0021c09dc00870cfd0021c1bbc0087082b0021c0f5c008700bf0021c34a4008703db0021c0f14008703c10021c31a400870043009cc31cc02730d61009cc0274027301b9009cc04e4027b02b7009ec21c4027b0c01009ec31dc027b045703e6404e600020139816c804e6114201398637804e610ea01398638804e61a3a013981e4804e6079a01398099804e6058a013984bb804e60ae601398130804e612020139823c804e618ee01398165804e60f4a013980b882f720267030b0099c0cac026703d90099c0f54026709510099c18cc0be5009d837d8027607ae009d867e80276078a009d81e0802760c96009d85be830f20087030b0021c1bec0087084b0021c2084008703db0021c0f64008703d70021c0f54008708730021c09440087064b0021c1fbc008704730021c1c3c008703f70021c0fec008701f50021c080c008702010021c0e9400870ab90021c0adc008702c50021c26341501) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x318598800c61b5a06d4800bc0af4002f0cfd000bc316c002f03f5000bc3234002f0c8b000bc3144002f0bd3000bc0164002f0183000bc24e4002f032b05ec40046000e0011800f800460032001180058004611420011843a8004605e2001181eb8004600020011816c8004605ca0011867e8004616920011806a8004619f600118376800460792001181e680046086a001183f9800460b96001186b0800460b1e001184538004607ba0011861e800460dd200118007800460ae20011848f8004601ea001181a58314a001f03d50007c0c74001f03d90007c0394001f0bdd0007c2f3c001f01710007c04a4001f061702f94001e003e0007800c8001e0016000781ea8001e00020007867e8001e10e6) (ReplayFast.packedGroup 2 0x4981608012600020049816c8012619320049864b8012603060049800782f6a0087030b0021c025c008703d50021c0c6c0087084b0021c2084008703010021c0fec14c50031804b800c607aa0031818d800c619b200318669800c6196e0031868d800c6194600318002800c60946))))
def a16 : List (Nat × Nat) := [(3,0xe204001e20e1060027c130090), (7,0x358871010007d03c81900c204f0168080032011), (8,0x1c408003c418009f04c024005a028), (11,0x3880fc07c03801800ae04c024006002e014809003c011), (15,0x7102000f1060027c120010), (17,0x2000ff07883b81ca0e106f02f81760b705902b4076037), (24,0x3880fc07c03c41c00ce06002bc13007c01680a4040011), (33,0x7100e802d0148074032011), (36,0x1c4078838019c0c0054027012007d03c80b805a02000f0070032011), (78,0x71018009f04e024010007d03c8184032010), (153,0x6b10e202000fa07903200c005a029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7821a8031e026600c781ee8163a003f0001000fc0b64003f0ded000fc34ac003f03c9000fc04cc07990019844980066056a001980038006605e60019814e8006610e60019814b800660536001980058006600260019804f8006607a200198645800660b1e0019860c80066086a001981e680f220027029b0009c0a5c0027029d0009c0bcc002703d70009c000400270cfd0009c004c00330019000fc0354003f0b49000fc2504003f0cfb000fc26ac003f03c9000fc163c003f043501e640066052e0019814e8006605e600198049800660032001f85948007e0792001f81e68007e086a001f82c78007e07a6001f858780f7200330093000cc0a6c00330297000cc0a74003302f3000cc0f64003303d5000cc0004003302d9000cc33e4003303c7000cc0f2c0033041b000cc26ac00330d2b000cc177c0033058f000cc1fac00330d33000cc0c7c0033032b000cc327400330cb9000cc2cbc003306db000cc142400330615000cc29ec00330579000cc050413c9001381ec8004e07ae001381ea8004e00020013816c8004e0716001381c48004e19f2001381e38004e07960013820d8004e079e0013865f8004e19ae001381e88004e19a60013865b8004e1a360013864d8004e08920013805e8004e024e001383f58004e1a62001386458004e0db6001380378004e0bf6001383368004e14f6001381f58004e02ee062c8005c212c001708210005c0f64001703d70005c0f5400170cfd0005c0f14001703c10005c347400170c6f0005c31ac00170c710005c192c001707ef0005c31a4001703c90005c05240017031f0005c0cac001703cd0005c002c002700bf0009c0c2c002704010009c100c002707c70009c14240027061302c14002e1a3a000b81e48002e079a000b821a8002e0b1e000b86388002e0656000b86358002e0bbe000b81ec8002e07aa000b805e8002e00de000b86188002e0c5e000b8359824ea000f06fb0003c0f5c000f00010003c0b94000f0cfd0003c002c000f02f10003c21d4000f08a10003c0064000f001f0003c001c002708930009c2254002708910009c0adc002700130063c255c018f09bf0063c20ac018f0cfb0063c1ba4018f03c90063c0f34018f04350063c1fcc018f05cb0063c3584018f058f0063c0414018f03dd0063c254c018f01610063c05bc018f0be10063c0044018f0c570063c15c4018f034d008a4004e07ae0013837d8004e000e001384488004e056e001384498004e003e0013800c8004e0016001384508004e10ea001381788004e00020013816c8004e002600c7804b8031e002e00c7848f8031e009200c7806380336086a00cd86b080336026600cd84ff8163a018f000b0063c0004018f02d90063c21d4018f08a10063c0064018f00070063c224c018f001f0063c004c018f00970063c005c018f091f0063c09dc018f03d70063c1bec018f08910063c0adc018f08950063c0f6c018f02b50063c33e4018f03c70063c0f34018f03ed0063c0f24018f0cfb0063c347c018f03c30063c3794018f03bf0063c223c148d004981728012619b20049868d801260fe600498651801261b26004981e68012607920cfa800bc159c002f0c8d000bc322c002f0cfb000bc013c002f03cd01e44004e07ae0013837d8004e11220013815b8004e112a001384498004e11420013843a8004e05e2001381ed8004e07b2001380008004e05ca0013867e8004e16920013806a8004e19f6001383748004e07920013800a8004e079a001383f98004e0b96001386b08004e020a001383458004e0022001382b88004e123e0013808a8004e06960c528008c10d40023058f0008c0f74002300e50008c1b2c002307690008c03b40c110007800f8001e0032000780058001e11420007843a8001e05e2000784108001e07aa0007815a8001e00020007816c8001e05ca0007867e8001e000e001180088004e12ae001384df8004e10560013867d8004e0dda001381e48004e000a001381e68004e086a001383f98004e0b96001386b08004e0b1e0013802c8004e07ba001380508004e0656001380798004e12ee001381628004e0202001382b98004e04c2001382498004e08fa0013813b8004e046a001385ea8004e19260013830e8004e105a06988008c001c0023001f0008c00640023000b0008c2284002308750008c0f6c002302b50008c0004002302d90008c0044002700970009c0c2c002700170009c247c002700130024c0adc009300b90024c21c4009301b90024c0da400930c010024c0d14009304b90024c1314009302a50024c0b4c009300310024c0124018f0cd10063c016419690049818580126012e00498160801261042004981ea8012619f2004981e3801260796004980278012607da004986908012607ce004983378012601be004980418012601a6004980b180126121a00498272801260f4a0049806681cca00630cd90018c0164196d001380058004e056a0013843a8004e11420013800c8004e003e001380038004e00220013804b8004e06160013800b8004e123e001381ea8004e0636001381ec8004e0062001386688004e13fe0013865a8004e1942001380728004e1a66001386af8004e00260b628018c002c006308750018c22840063001f0018c001c006300110018c0ad4006300190018c025c0063030b0018c005c0063091f0018c00c4009300010024c0b640093004f0024c0f34009303c90024c33ec009303c30024c0efc009306ed0024c0ad40093000b0024c09dc009300010024c0b64009308750024c22840093001f0024c025c0093004f0024c0f34009303c90024c33ec009303c30024c0efc009300e30024c33e4009303c70024c247c009303ed0024c0cac009302bd0024c0064009303db0024c0f64009303d70024c0f54009303cb0024c0014009300430024c0124018f01b90063c0da4018f0bad0063c15fc018f00c7007ac00f401eb0067007ac01ec01eb00e5007ac1c1c01eb092706ae4038e07b600e381eb8038e111e0a468027c35840265) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13f06074006619fa001981e280066137a0019845f800660786001984a08006619f6001984d5800660792001982c780066086a03cc8009c212c002703d90009c0f54002700010009c0b64002702e50009c33f4002703c50009c0f04002706ef0009c347400270c6f0009c31ac00270c710009c192c002707ef0009c31a40027082b0009c22fc002709590009c0f24002701270009c177c002701490009c0c7c0027032b0009c30c40027005b0009c0f34002706630009c1aa40027003b020b4002e000e000b814d8002e052e000b84498002e10e6000b814e8002e05e6000b815a8002e0002000b816c8002e00160013800980066012e0019804f800660032001f800f8031e165200c781e48031e079a) (ReplayFast.packedGroup 2 0xfc0f6c003f03d9000fc0f54003f0001000fc0b64003f0cf9000fc0f1c003f03cb000fc335c003f03d1000fc334c003f0cb7000fc346c003f0ccd000fc326c003f00bd000fc163c003f0005000fc169c003f0057000fc10d4003f0c8b000fc34c4003f03cd000fc016c003f0903000fc2994003f03c9000fc13e4003f0cfb000fc23dc003f))))
def a17 : List (Nat × Nat) := [(3,0x388100078830013e090), (5,0x7101e20e1060027c12002d), (8,0xd6216007c02000c205c027808003a011), (9,0x3880fe07e03e01e20e1060027013009004000b003c010), (11,0x7101f80f8070030015c06401800b805a029), (12,0xe204041e20e10600240058028), (15,0x3880fe07e03e01e20c004e026012008003e00b0052011), (24,0x3f01c00c004c01f0042011), (36,0xe203f01e20e0067030015e07e03e00c0040011), (39,0x1ac43880fc07c03800fa07903200c005a029), (113,0x174038810007f83b81a801e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x130010c225c0043000b0010c001c004302f30010c0f6c004303d90010c0f5c004300010010c0b9400430cfd0010c0114004300d50010c2d24004306ed0010c33ec004303c90010c0f34004304350010c172c004308ad0010c1fcc004307630010c163c004308a70010c0bc400430b850010c03cc004303d10010c2d0400430b4d0010c0e7c0043036b0010c2c940043056f0010c15c4004300630010c0b1400430021003bc2c8400ef06e9003bc06e400ef024d003bc1f7400ef0413003bc080400ef0ab5003bc036400ef0345003bc27bc18a5006381ed8018e06d6006382e58018e170a006381788018e086a006382c78018e1186006382f28018e07aa0063818e8018e112e006381ec8018e05ca0063806d8018e169e006385a582b02008b00130022c225c008b000b0022c001c008b02f30022c1bec008b03db0022c0f64008b03d70022c0004008b02d90022c0b94008b0cf90022c0f1c008b02c30022c1e24008b006f0022c024c008b00450031c0adc00c700b90031c00c400c70b8d0031c0db400c701b90031c145c00c7026d0031c0e7c00c708a10031c36f400c70ab30031c215400c701b30031c11bc00c703a50031c0a9c00c703870031c135c00c700c10031c05e400c700850031c023c00c701430031c015c00c703cd0031c0fb400c703c90031c20e400c70d770031c0d7c00c7079b0031c0f9c00c704c30031c09340ed90057821a8015e0b96005783f98015e167a07628022c004c008b00930022c0b0c008b08970022c0b04008b000b0022c001c008b02f30022c1bec008b04430022c0f6c008b03d70022c0f54008b00010022c0e2c008b0cf90022c0f1c008b03cb0022c106c008b0045002bc0f4400af04b7002bc336400af0cbf002bc334c00af0cb7002bc346c00af058f002bc1fac00af027b002bc098c00af034b002bc0d7c00af00f3002bc10d400af03cd002bc0f2400af0cfb002bc2ec400af03c3002bc0fb400af0db9002bc326c00af01b9002bc0da400af0abd002bc29a400af0505002bc27cc00af02a7002bc068c00af0343002bc2b2c00af0d71002bc145400af07f5002bc0e4c00af03e7002bc081400af022d002bc067400af0293002bc123c00af04af002bc076403ed004580498011607b200458037801160f12004581ed8011600020045816c8011619f2004581e38011604da004581cf801161142004581b5801160076004581e68011607920045867d801160786004581df801160ad6004583768011604c6004581a58011613de004580228015e095a005781f08015e0666005781c18015e0a220057855a8015e1b7a005781f68015e100a005780428182a007708a1001dc024c007703d9001dc01bc00770789001dc225c007703d5001dc0004007702d9001dc0b94007705cb001dc1fcc00770763001dc2bac007706a9001dc049c0077066d001dc20b400770501001dc05f400770b3b001dc2c2c1a1d001380058004e000e001381798004e0df6001381ed8004e07b2001381eb8004e07aa001380008004e05b2001381728004e19fa001381e28004e0782001386948004e1a3a001386398004e18da0013805f8004e0792001382248004e079a0013821a8004e0b1e00138009800ee112a003b8448800ee0c96003b85be800ee13fe003b8175800ee063e003b801d8015e05de005786158015e020a005781958015e00720057800f8015e059a005780768015e0612005784128015e10ba005783be8015e1a92005781748015e0252005783658015e09ea0057863b8015e1192005784168015e18fa005781658015e04de005781488015e04060057851a8015e0822005784e28015e054a0057810e812aa00770435001dc163c007703d7001dc0d7c007703db001dc0b94007703d1001dc1fcc0077039f001dc0dac00770b13001dc27bc007702c5001dc06dc0e2d0013868e8004e0792001381e68004e07b2001380378004e0f12001381eb8004e06be001380008004e0892001381a58004e18ce001384308004e0016001386398004e000e001381798004e1096001384108004e0886001381ed8004e07aa0013816c8004e05ca001386348004e063a00138009800ee05de003b800f800ee10ea003b8638800ee013a003b8195800ee1752003b80dc800ee06d2003b855e800ee1802003b842e800ee14d2003b815b800ee1006003b860e800ee054e003b80a2800ee02e2003b850f800ee0c2e003b82f9800ee00c6003b82f0800ee0d4e003b82c1800ee060a003b82a8800ee00f20402800fc3474003f03c9000fc0f34003f0435000fc163c003f0c73000fc0bcc003f078b000fc12dc003f0b9305b84004e18d20013868e8004e0792001381e68004e086a001382c78004e0002001381eb8004e0892001381a58004e04c6001380058004e18e6001380038004e05e6001381ed8004e07aa0013815a8004e0716001381c48004e05ca001381e88004e0fe6001383b18004e04da0013814c8004e073e001384508004e06d6001380938004e16fe001380798004e13de001382568004e0666001381c18004e0a22001385598004e156a0013842a8004e18fa0013825a8004e021e001385a18004e02fa001384d28004e11da0013827b8004e0d860013815b8004e0596001385a88004e058a0b348005c001c001702f30005c0ad400170cfd0005c0a74001708730005c224c001702970005c0a6c0017000b0009c004c003f0019000fc007c0077003b002bc255c00af082b002bc33ec00af0941002bc0f2400af09ab002bc0f3400af058f021a400ee052e003b814e800ee05e6003b804a800ee0076005785948015e0792005781e68015e086a005782c78015e07a60057860980f7200770095001dc0f540077031b001dc0a6c00770297001dc0a74007702f3001dc0f6400770001001dc0b6400770cf9001dc0f1c007703cb001dc26ac00770d2b001dc177c0077058f001dc34cc0077032b001dc327400770cb9001dc0c0400770a65001dc189c007700b1001dc15e400770077001dc22e413c9) (ReplayFast.packedGroup 3 0x45816c8011605ca0045867e80116078a004581e080116086a004582f2801160bce004582e5801160b1e004581ee8011617520045806880116008a006380858018e00c6007781e4801de19f6007781e1801de077e0077809781bb200c703db0031c06e400c700930031c0cac00c70bcb0031c1e2400c706fb0031c110c00c703d90031c0f5c00c703d50031c15bc00c705710031c08b400c702530031c2b1c00c70ac50031c215400c70a690031c29c400c7028b0031c141400c7029f0031c0a9c00c709e30031c1a9c00c701f70031c2ed419e50045844b80116086a004582c78011607ba004582e58011601260045817780116176600458075801160dda004581e480116077e0045867d80f0a0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c30031c09ec00c702c10031c0bcc00c706fb0031c208400c704430031c000400c7038b0031c33f400c703c50031c0f0400c70cf90031c0f1c00c703ed0031c27cc00c701a30031c0a7c00c705150031c081400c702ed0031c0a4c00c709e70031c07dc00c7016504f1401160126004581ec8011600de0045817780116112e004581ea801160002) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b50031c0f3400c703c90031c33ec00c703c30031c0efc00c7088f0031c0f6c00c701b90031c0f5400c703d70031c29a400c708030031c0da400c700930031c1e2400c7) (ReplayFast.packedGroup 0 0xc7))))))
def a18 : List (Nat × Nat) := [(5,0x3880f1070830013e090), (9,0xe203c418009f04800b4050010), (15,0x38810107f03f01e20e006002b8120010), (16,0x1c4078830013e09804801f005a028), (29,0x6b10e203f41e20e0060026010007c01780b4040011), (34,0x35887101fe0f1077038018009f04c02000fa02f01680a0040011), (43,0xd621c40bf05e01f00e004001f00e002f), (49,0x6b00e204041fe0f106a030017009f04e81f40f204e01780b4044011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc181ea80306000200c1816c8030605ca00c1821a803060bce00c182e5803060b1e00c181ee80306065600c185d480306179600c185838030601a200c18042803061a3e00c1868980306190600c181e48027e0696009f81318027e07b6009f81ec8027e07ae009f82b78027e0ae2009f81378027e011e009f81ab8027e03f2009f82568027e043a09d28047c094c011f02630047c1e24011f04430047c0f64011f00870047c01e4011f09c50047c196c011f04290047c1c64011f02bb03154021e0742008781a0827ba010b032b0042c179c010b04350042c024c010b03d50042c0054010b01050042c00e4010b0ba70042c03b4010b03090042c113c010b0c3b0042c04a40e51002181eb800860df6002180078008611220021815b80086112a0021800980086112e0021800580086000e002181798008600020021816c8008605ca0021867e8008600420085806a802161692008583748021619f6008581e480216079a0085821a802160b96008583f9802160ec6008582c78021605e2008581e88021601b60085816280216010a008782b88021e1226008780728021e124a008780bd82e2a010b03db0042c0dac010b00010042c0e7c010b06fb0042c01dc010b0c530042c069c010b02790042c20ec010b033f055d401de07b6007781b5801de073e007781eb801de06c200778221801de04c6007781a5801de0cb600778292801de08420077837082712004303d70010c1bec0043000f0010c2244004302b70010c0abc004300130010c002c004300010010c0b9400430cf90010c0b0c004300930010c008400ef02f1003bc228400ef07f3003bc336400ef0cbf003bc33c400ef03cd003bc005400ef03c9003bc33ec00ef0045003bc328c00ef0029003bc03941741004581a58011607ae004581b0801160df6004581ed8011607b2004581ea8011607160045812980116008a0077803c801de138a0077803b802160316008580fd802160eee008580f98232200f306fb003cc0f6c00f303d9003cc0f5c00f30203003cc06fc00f308c9003cc0a2c10a900778129801de0126007783c4801de058600778160801de0df600778221801de07b6007781eb801de138a00778569801de06620077819f801de0316007781f0801de0a2a007784d7801de052202048022c024c008b07890022c0f6c008b03d90022c0f5c008b03a10022c0d04008b0adb0022c27bc008b03e10022c07e415a500218009800860126002181ec8008600de002183c4800860586002181eb800860df6002180078008611220021815b80086112a002181b080086112e0021800580086000e002182218008607b6002180008008605b20021867c80086078e002181e580086096e002181cf8008606d60021801080116079a004581e48011619f60045868f801160786004582b58011606960045832d8011613de0045821080116036e004583bb801160576004580ea801160dc2004584e2801161b7a004581f6801160e6200458014801161bc6004580428011607c200458409801160c9a03e68010c002c004300070010c004c004308970010c12dc004300930010c0f5c004306fb0010c003c004308910010c0adc004308950010c0bcc004302e50010c172c004307f30010c1d8c004300db0010c2c0c00430af50010c2bac00430af905844003e0026000f844b8003e0582000f80058003e000e000f81798003e0df6000f84108003e0886000f81ed8003e07ae000f81ea8003e0002000f816c8003e0716000f867e8003e0042000f81778003e096e000f80318003e008a000f806a8003e1692000f83768003e19f6000f81e48003e079a000f821a8003e0b96000f82c78003e07ba000f81958003e187a000f8007801de01e600778374801de0ae2007780dc801de06d200778129801de123e00778629801de04c6007781a5801de06be0077855e801de14d200778401801de13e6007780d1801de068600778566801de0a2a007783fa801de072600778102801de05da00778149801de0d32007780fb801de192600778116801de12aa007780ce801de03b204ae8031c002c00c703db0031c000400c702b70031c02e400c701b90031c0da400c70c010031c0e8400c703450031c27bc00c70ccf0031c016419d5004580098011601260045816180116000e0045800580116112e004580108011605de0045825b8011604f6004581608011605e60045837d801161042004582218011607b6004581eb8011607aa004580008011607160045867c80116078e004581e5801160836004580228018e079a006381e48018e19f6006381e18018e0ad6006381a58018e06be00638031801de19a2007784ff801de1762007783f5801de1a66007781f6801de165e00778129801de00ee007980dc801e606d20079855e801e614d200798401801e613e600798153801e60346007981a1801e6159a007986b8801e60a2a00798173801e607ce00798102801e6082600798176801e605a604fe803bc34cc00ef0cfb003bc0f0c00ef03bf003bc1bb400ef0093003bc0f6c00ef03d7003bc33e400ef03c7003bc0f2c00ef04bb003bc347c00ef0bb903db4018e07ae006380038018e05e6006380058018e0026006380108018e112e006381778018e096e0063813d8018e008a006381e68018e07920063867d8018e0786006382b58018e06be006380008018e0696006381df8018e0dda006380498018e05860063837d8018e0886006381ed8018e07aa0063815a8018e19f2006381e38018e0656006380988018e0372006381b48018e157a006384478018e14d2006384018018e054e0063803b8018e1762006385e58018e07da00638031801e607ce007984f9801e60c8a00798460801e6155600798043801e602320aa8803bc024c00ef03d9003bc01bc00ef0789003bc225c00ef02ef003bc12dc00ef02f3003bc000400ef02d9003bc33e400ef03c7003bc0f2c00ef041b003bc0fbc00ef0ce5003bc339c00ef0861003bc018c00ef06f7003bc201400ef0bfb003bc050c17f9) (ReplayFast.packedGroup 3 0x1fb0060c274c018308c90060c062c018301f303bb4024e123e009381298024e07ae0093837d8024e11220093815b8024e035a009381b08024e0886009381ed8024e0002009381c58024e010e0093803c8024e138a009381988024e067e009380c58024e0a2a009382428024e040a009381688024e0522009384e88024e156e0d228022c0f5c008b06fb0022c2244008b02b70022c2254008b00010022c33e4008b03c70022c0b0c008b00930022c0304008b03cd0022c0f24008b0cfb0022c347c008b03c30022c0054008b056b0022c0114018f03ed0063c00a4018f011f0063c0394174100c180498030607b200c18037803060f1200c181eb803060df600c1844880306056e00c1844a80306112e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d50007c0004001f0cfd0007c004c001f08970007c003c004303610010c2254004308910010c0adc004300210022c0bbc008b04b70022c0114012700d50049c2d24012706e90049c33ec012700150049c0f24012703cd0049c172c012701050049c1a2c012700110049c15c4012702530049c247c01270c530049c0d2c012700930060c07e40183) (ReplayFast.packedGroup 1 0x1f02c10007c002c001f00070007c0bcc001f06fb0007c0f6c001f03d90007c0f5c001f))))
def a19 : List (Nat × Nat) := [(7,0x7101e20c004f824005a028), (49,0x3880ff078830013e09804800a0042011), (59,0x1c407e83c41ca0cf05802a413e099), (60,0x7101fe0f106f035013e09b), (66,0x1ac438808003e81e40c202f016808003a011), (67,0x3880e506a82f0152099), (71,0x155038812e07f83c41ca0cf05e02a413e09901800bc022006), (79,0x344955038812e07f83c41ca0a904f826409c04c01800bc022006)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cd005bc0f24016f0cfb005bc0f0c016f03bf005bc025c016f030b005bc0f54016f031b005bc33e4016f03c7005bc049c016f0b97005bc0f84016f00b70069c364c01a700d301f6402de07b200b781ea802de017a00b781ed802de06d600b78487802de19f200b781e3802de079600b78535802de0e9e00b780bb802de022e00b7805b80366028200d981de80366138200d9850980366127e06e68069c005401a70aef0069c0f6401a703d50069c02f401a708a10069c025c01a7030b0069c0c6c01a708210069c0f6c01a703d70069c000401a702d90069c2d1c01a700d3006cc020c01b300f1006cc13ac01b30b33006cc044401b300af03964034e017a00d381b58034e002a00d3804b8034e061600d3818d8034e058200d3867c8034e078e00d381e58034e121a00d384fc8034e13fa00d3808b8034e016e00d380a08034e150600d384e08034e142600d380208034e00e200d382ad8034e0cee00d3831f8034e065207148053c031c014f03cd0053c0f24014f0cfb0053c002c014f000f0053c0084014f08950053c024c014f006f0053c159c014f03c30053c0efc014f0d1f0053c025c014f08970053c0c2c014f03d50053c0c6c014f00070053c0bcc014f06fb0053c2084014f03db0053c0f64014f03d70053c0004014f02d90053c33e4014f03c70053c0f2c014f0cd10053c3354014f09270053c02f4014f01270053c2d1c014f00a70069c020c01a7090d0069c033401a707330069c0fb401a7012303164029e002a00a7804b8029e061600a784108029e07b200a785108029e09d600a7815f8029a019b00bd0066c025c019b030b0066c0c6c019b02c10066c33e4019b03c70066c0f2c019b078d0066c2434019b0ca90066c1ccc019b09f90066c27f4019b014d0066c01cc019b00b70066c2a0c019b004101db401be0792006f867d801be0786006f81df801be1a3e006f800a801be012e006f8185801be057a006f8160801be1042006f81ec801be07aa006f8000801be05b2006f867c801be078e006f81e5801be0586006f803780336141e00cd85ba8033611ca00cd8252803360f8a00cd8493803361a3600cd81718033600f600cd816e80336117600cd8450803360e3a00cd81f080336045e0dbc8063c003c018f00930063c025c018f08970063c0084018f08950063c002c018f00070063c0bcc018f06fb0063c0b94018f04350063c172c018f08ad0063c1fcc018f07630063c163c018f02f10063c0f44018f0af50063c036c018f0aeb0063c2be4018f00d705844024e07ae009380108024e035a0093844a8024e06c2009380078024e0016009380038024e05e60093837d8024e0886009381ed8024e07aa009380008024e05b2009381c48024e05ca0093867e8024e078a009381e08024e1a3a009386398024e18de009383258024e0792009381368024e0532009381cf8024e1142009381b58024e079a009386388024e18d6009384568024e15f20093860f8024e024e0093806b8024e18f6009381628024e00ca0093863e8024e1226009380878024e124a009380bd8024e02fa009383b48024e1402009381658024e01ba0093863a8024e18ee009381308024e1586009381078024e145a009382568024e069e009383ad8024e15b20093840a8024e03ee009380f28024e0f2a009384068024e10aa009381c28112a00cb06fb0032c0f6c00cb03d70032c069c00cb02790032c290c00cb033f055d40086001e0021815e800860016002180038008605e6002180108019600ca009381e68024e07920093867d8024e1a3a009381e18024e1836009382b38024e077e0093849c8024e1bde009383768024e012600c781788031e114200c7848f80122012703cd0049c0f2401270cfb0049c306c012703c30049c0efc012700bb0049c225c0127030b0049c0f540127031b0049c2084012703d90049c0f5c012700010049c0b6401270cf90049c0f1c012703cb0049c024c018f06050063c0304018f07f10063c32ec018f0c890063c163c018f0d330063c02f4018f05c10063c158c018f0b470063c17f4018f04510063c04b4018f0aad0063c1614018f008304664030614c2068c805dc243c017703d5005dc0c6c01770069005dc2cc4017705b9005dc1d3c017706e701de4024e079a009381e48024e19f6009381e18024e077e0093844b8024e1836009381ea8024e0636009381ec8024e19f2009381e38024e07960093820d8024e07de009386688024e19aa009384938024e0b1e009384bb8024e017a009385a38024e1662009386548024e012600bb81f6802ee094600bb83e8802ee1b5a00bb83d4812f2012709f504fd40196001600658007801960042006581ea801960636006580038019605e60065837d8019600020065816c8019605ca0065821a801960b9600658456801960fe6006583b1801960b1e006581788019605d6006581e88019604da0065857c80196008a0065804b8019601ae00658002801961a1e0065862880196168e006585ef82bea000b00050032c298400cb00f30032c158400cb0173057d4011607ae004581ea8011600020045816c8011605ca004586948011618d20045863d8011612ee004580798011618ea0045813080116008a0065816280196006a0065863e801961226006584928019602e6006580be801960d2a0065803281dd2006b022f035c4006e0b96001b83b18006e0fe6001b81788006e086a001b82c78006e07a2001b85928006e07aa001b80938006e115a001b81ec8006e1642001b857e8006e0bf2001b800d800d6006a042a8022c0bac008b03d50022c049c008b02f10022c0c2c008b08210022c0f64008b090d0022c20b4008b05f30022c01cc008b0bf50022c13bc008b08cd0022c18c4008b04150022c05cc008b098b054040086057a002181728008601220021800980086079a002181e48008619f60021868e8008607860021844b80086141e002181df80086127200218699800861a1e0021868d8008607ba00218450802ea002707f30009c0bc40135) (ReplayFast.packedGroup 3 0xb188033c0f6c00cf036b0033c228400cf08950033c0f3400cf03c90033c347c00cf00150033c33ec00cf000f0033c025c00cf030b0033c001c00cf02f30033c1bec00cf08210033c0f6400cf03d70033c0f5400cf00010033c0b6400cf0cf90033c0f1c00cf00b70033c32f400cf03d30033c34cc00cf0d930033c0fb400cf00d30033c019c01b300f1006cc22ec01b30997006cc040c01b30203006cc271c139d00d386998034e0b1e00d3800a8034e012e00d381858034e063600d381608034e19f200d381e38034e079600d383c68034e121a00d381f08034e0b0a00d384fc8034e13fa00d380398034e00fe00d380a08034e150600d384528034e008200d383e08034e0f7a0a8e805bc2284016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30b0020c0c6c008302c10020c0f5c008302d90020c33e4008303c70020c0f2c0083007b0020c32ac008309f90020c27f40083007f0020c2a0c008300410038c01c401b3063f006cc1adc01b302ed04cb401ee0b1e007b800a801ee012e007b8185801ee1042007b81ea801ee0b16007b8074801ee1176007b82e2801ee0b0a007b803d80366119a) (ReplayFast.packedGroup 1 0x20c0f64008303d50020c02f400830d330020c32ec008303db0020c0dac008300150020c025c0083))))
def a20 : List (Nat × Nat) := [(2,0xd621c409402000fe07903801900c20300148080032011), (9,0x35887101c007c03800c005e029), (13,0x35895503880e006002000f8070016808003a019), (16,0x1c4078830013e09804801f005a020), (26,0x3c41d80e806783241600af), (32,0x1da8d601c40bf04a01fa0f8072833c1800be057826412008003f81e00c202d014808003a011), (34,0xd621c409403c41d80c004c024010007f03c818407c02e01680a4040010), (50,0x3880f4078839419e0bc05802bc13e099), (51,0xd601c407e83c41800af04f826412007903080b4040011), (55,0x6880e203c41c00c004e02400f802f01680a4040011), (73,0x1c4078830013e09003e00b4040010), (83,0x3880fe078830013e09003e018005a020), (91,0xd601c407e83c41800be057826412008003f81e40c202d014808003a011), (93,0x174038811907882bc06002d0148080022008), (96,0x71023008003c81840600290100064022008), (99,0x6b10e203c418009f04801f005a020), (102,0xaa8128070033c1800be05d82dc15e09904801fc0f206403000f007603701680a403a011), (105,0x3b51a202500cf06002f81760b7057826412008003c81c80c806101e00ec06e02d014808003a011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f81b0801fe07b6007f81b5801fe0df6007f8221801fe0712007f850e801fe139e007f8202801fe10ae007f80fb801fe0842007f815d801fe03ae007f815c801fe069e007f83a5801fe0546068e803dc0f5c00f70361003dc0f6c00f7036b003dc0e7c00f70443003dc0d3400f7094d003dc181c00f7035d003dc271400f702ab0038401ce01ca0073857b801ce0b220af08038c208400e303db0038c0ac400e3054704ee4019e05e20067858b8019e15d60067844b8019e056a0067867e8019e137e006784de8019e07860067867d8019e00ce00718553801c615e606e88033c230c00cf02f10033c10d400cf02e50033c2ce400cf0be70033c2d140dd100418007801060016004180038010605e60041837d8010607b6004181ec8010607ae004180008010605ca0041867e80106078a00418377801061a3a004186328010618e6004186378010610560041845f801060792004181a68010604e2004181b3801060532004181cf801061142004181e68010618e200418635801060026004185bf8010600da0041816280106040200418232801060aae0041800a80106171e0b7c800ac0b4c002b02a5000ac31ac002b0d1d000ac0f24002b03cd000ac0f6c002b0367000ac31cc002b0821000ac110c002b03d7000ac0ad4002b0cfd000ac0f14002b03c1000ac2c94002b00150020c192400830b550020c0d840083064b0020c0d74008302ab02674005605a600158152800561a3a001581e480056079a001586398005601e600158590800560d960015863f8005618fa001580e282db2001f000b0007c001c001f02f30007c1bec001f08210007c0f6c001f03d70007c0004001f02d90007c33e4001f03c70007c0b04001f000f000ac0054008302ef0020c010400cf02b70033c224400cf00670038c225c00e300970038c02e400e304b70038c06e400e303690038c300400e303450038c168400e304c50038c0b4c00e3006f0038c0f3400e30d210038c0f9c00e303c90038c19bc00e30cfb0038c058c00e303c30038c107c00e303bf0038c0cac00e308a70668401be086a006f8099801be07ba058e8033c0f5c00cf06fb0033c010400cf02b70033c224400cf00150033c0bbc00cf03d50033c003c00cf031b0033c002c00cf00070033c0bcc00cf08210033c0f6c00cf03d90033c000400cf02d90033c347400cf0c730033c31a400cf03c90033c2df400cf03cd0033c032400cf01b90033c0da400cf08750033c300400cf0c710033c0d1400cf05a10033c12e400cf0c770033c0a9400cf01210033c1e9400cf08430033c058c00cf011b0033c371c00cf007302f940106002a0041817780106001e0041800580106000e004181798010600020041816c8010619f2004181e38010612920041825b8010600820067804b8019e00b2006781e68019e07920067867d8019e00ce006f8668801be13fe006f8699801be141e006f82b3801be123e006f86c980fb200cf00010033c0b6400cf00070033c0bcc00cf000f0033c005400cf00410033c025c00cf00590033c0f3400cf000b0033c0bbc00cf09490033c12dc00cf027b0033c0c2c00cf02bd0033c0b0400cf03d90033c0f5400cf02b50033c33e400cf03c70033c0f2c00cf032b0033c18cc00cf09510033c1ccc00cf06c90033c2f9400cf03e10033c0f9c00cf0a2d0033c129400cf02c30033c247c17b50059821a801660266005984ff8163a008300070020c002c008300150020c0bbc008309490020c12dc0083027b0020c003c008302f30020c0004008302d90020c347400830c730020c31c4008303c90020c0f34008301330020c0b14008300910020c31ec0083091f0020c31f4008300210020c31dc00830a2d0020c15cc0083051d0020c29fc008300e10020c051c0af90021806e800860f4a002180b882f72002b000f000ac0c2c002b02bd000ac002c002b0007000ac0bcc002b06fb000ac0f6c002b03d9000ac0f5c002b03d5000ac0004002b00150010c0adc004308910010c0084008308970020c025c008300b90020c00c4008301b90020c2e340083026d0020c0e7c008308a10020c145c00830ab30020c2154008301b30020c11bc008302a70020c010400b303cd002cc0f2400b30cfb002cc0f0c00b303bf002cc24e400b306ed002cc229c00b307b5002cc334400b30c5b002cc21c40189004181ed8010603720041837d80106056e004181eb80106112200418018801060002004181cf8010604da00418559801060a2e0041842a801060366004182378010606d2004181ea8010605ca004182e5801060fe6004183b18010600260041802c80106024e0041862880106172e004183ad80106195e004181a780106099a00418130812b2004303d70010c1bec004300150010c0adc004308910010c003c0043000b0010c001c004302f30010c0f6c004303d50010c0004004302d90010c347400430c730010c31bc00430c690010c0f2400430b7d0010c09b4004302990010c0e7c004308a10010c0f34004301b90010c2e3400430ab30010c31c400430c6b0010c145c00430c7d0010c307c004308550010c244c00430c7b0010c0b3c004309250010c21c40043017b0010c05f400430c770010c284c004300dd047d40056001e0015800580056000e0015801080056112a0015804980056112e0015804b80056018e001581e68005607920015867d8005600de001582b380056002a0041825b8010605e20041848f80122002b00c7000ac0f34002b03c9000ac33ec002b000b000ac003c002b0021000ac2254002b0093000ac01bc002b0567000ac347c002b00150020c025c008308970020c0c2c008303d50020c0c6c008300070020c0bcc008306fb0020c2084008303db0020c0f64008300010020c33e4008303c70020c0f2c008308a10020c029c008300670020c1fc400830c890020c163c00830d330020c02f400830b470020c364c008303ed0020c010400e3006b0038c020c00e300f10038c229400e304eb0038c03fc00e300af0038c114c0ab5) (ReplayFast.packedGroup 3 0x7f818f801fe024e007f8180801fe1642007f849b82bc200cf05cb0033c0bc400cf02f30033c2be400cf0b250033c2bd400cf03db0033c0dac00cf00010033c0e7c00cf026d0033c0f5400cf031f0033c225c00cf06fb0033c0f6400cf03d70033c0ad400cf02d90033c0b9400cf0b170033c230c00cf0067003fc2c4400ff0005003fc255c00ff06ed003fc2a9c00ff0cfb003fc224400ff06e9003fc0f2400ff0073003fc15c400ff007b003fc315c00ff0065003fc069c00ff0279003fc0a1c00ff0283003fc01fc010702b10041c06f4010702030041c07fc010701c70041c2814010705570041c1e3c0107022b0041c15bc010701d70041c088c0107074b0041c0d3c0959007f81eb801fe035a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x778041801de0dda00778553801de0dd2007785c5801de01ca007785bd801de00ee0091803d8317a010708c30041c172c01070b7f0041c0bc401070b250041c33f4010703c50041c03cc01070b410041c2d340107056f0041c2dec0107007f0041c1ba401070b810041c2a94010700e90041c15940107064d0661401fe0b96007f8079801fe07aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x778179801de05e200778592801de112e0077815a801de00020077867e801de078a007784df801de117e007784dd801de16fe00778513801de11860077867d801de0792) (ReplayFast.packedGroup 0 0x778003801de001600778007801de00ce00778162801de0b96))))))
def a21 : List (Nat × Nat) := [(7,0x3880f1060027c12002d), (10,0x1c40b003f81fa0f407003741800ad052027c12008d04001e4040010), (16,0xd621c404001f40f2061027813405a020), (32,0x7101e20c004f82400f8010), (44,0xd621c407882000fa06401800b4052020), (51,0xd621c408083f41e20e0060027c0fe07901800b0040011), (55,0x6b10e203e010007d03200c005a029), (56,0xaa81c408e027c1360840100074028011), (57,0x554088018409e030014808003a011), (59,0x35887101fa0f1060027c12007f03c80a0040011), (61,0x2aa07102380fd072833c15a09f04c808003a011), (63,0x358955038811c07001fc0f202f0100074032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3c70004c1d5c001308570004c271400130ad90004c080c001303e10004c265c001300090035c03a400d700ef0035c1f3c09e9003d8450800f60002003d81cf800f600ce003d8007800f600ca003d81e6800f60792003d867d800f60786003d82b6800f604e2003d81a6800f607aa003d84de800f60636003d815e800f612ae003d8513800f600b6003d83c4800f6077e003d8020800f6112e003d8005800f6000e003d8179800f607b2003d867c800f6078e003d81e5800f60dda003d849c800f60156003d8079800f614c2003d8060800f607c2003d833c800f6007a006b8034801ae00fa006b8051801ae04c2006b8315801ae0c36006b8473801ae0b72006b8256801ae0ebe006b818b801ae041e006b84be801ae0cc6006b864a801ae1a660b588033c0f6c00cf000f0033c019400cf03cd0033c0f2400cf0cfb0033c0f0c00cf056d0033c0d9c00cf00010033c0d3400cf09570033c289c00cf09bd0033c0f5400cf005b0033c1e2400cf03bf0033c010400cf08970033c002c00cf00070033c0bcc00cf06fb0033c110c00cf03d90033c0f5c00cf02d90033c33e400cf03c70033c0f2c00cf041b0033c0fbc00cf0ce50033c336400cf09270033c113400cf08610033c0e7c00cf08a10033c237c00cf01270033c019c00d702af0035c0d8400d708910035c33bc00d7035d0035c0aac00d7006b003bc01ec00ef0665003bc0fb400ef0dbd003bc171c00ef0029003bc04d400ef0967003bc05e400ef011b003bc18b40e29006b81ea801ae00d600778044801de0276007783bd82b4200cf000f0033c019400cf03cd0033c0f2400cf0cfb0033c0f0c00cf09bd0033c002c00cf00070033c0bcc00cf00410033c225c00cf09570033c289c00cf0cd90033c228400cf0b5d0033c000400cf039f0033c33e400cf03c70033c0f2c00cf03bf0033c249c00cf056d0033c09c400cf034d0033c0af400cf06fb0033c0f5c00cf02b50033c1bb400cf09390033c02ac00cf0ca90033c098400cf04ad0033c085400cf02110033c083c00cf03e70033c2d7c00cf05b70033c12ec00cf088b01f640196008200658007801960016006581728019619fa006581e280196086a006582e5801960fe6006583b1801960b1e006581788019607a2006580328019e114e006784158019e117e0067804a8026a00cb00010032c0e7c00cb026d0032c0bc400cb000b0032c172c00cb08970032c003c00cb00070032c0bcc00cb02b50032c0b6400cb0cfd0032c2c9400cb00670032c0b1400cb00770032c025400cb0c1b0032c20ac00cb0cfb0032c230c00cb03c90032c020c00cb06ed0032c2a9c00cb06e90032c0194012305710048c244c012300e50048c24940123017b05c54019607b6006581b5801960002006581cf8019600ca0091803d8315a010703c90041c172c010700010041c03cc010709770041c2e1401070b4d0041c15cc01070b410041c15c4010702610041c15bc010700350041c083c01070c570041c0d340959) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2981e4800a619f6002981e1800a60ada00298138800a6069a002984de800a6057a002984ab800a6144e002981df800a6000e00298179800a60dda0029849c800a6016a00298655800a604c200298256800a6041e002981f3800a6165600298073800a60226081a8004c0194001303cd0004c0f2400130cfb0004c003c001309570004c289c001303c30004c26f4001303d50004c016c0013056d0004c0efc001300410004c225c0013000b0004c001c001302f30004c0f6c001303d70004c0ad4001300010004c33e4001303c70004c019c001300090014c12dc00530029001ec2254007b01ad001ec2534007b0c9b001ec223c007b0061001ec01e4007b03ed001ec200c007b09d3001ec0a9c007b0ba3001ec039c007b00e9001ec0f9c007b05c30656400a607aa0029818d800a6057a0029802d800a6196e0029849c800a6177a00298060800a600d2061a8004c019c001303db0004c003c001300650004c0f34001303c90004c33ec001303c30004c15b4001303670004c255c00130a270004c26f4001303d50004c016c001307890004c0104001300070004c0bcc001304430004c0f5c001300010004c0b6400130cf90004c0f1c0013039f0004c22840013003d0004c0d84001308950004c2534001306070004c347c001300090014c0fb400530dbd0014c00a400d700e50035c183400d7006b003bc2e9400ef03d30699401ae07aa006b8492801ae02f207b08004c0f34001303db0004c0f640013) (ReplayFast.packedGroup 0 0x298032800a6079a))))
def a22 : List (Nat × Nat) := [(4,0xe203c418009f04801f00f2020), (20,0x1c08d5e6872aa07101fc0fd07c03d01e20e5070030013e09804801fc0f807803080b0040011), (50,0x1ac43880f1060027c12007c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1799 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1799 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1799 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1799 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1799 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1799 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1799 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1799 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1799 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1799 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1799 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1799 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1799 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1799 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1799 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1799 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1799 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1799 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1799 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1799 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1799 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1799 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1799 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1799 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1799 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1799 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1799 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1799 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1799 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1799 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1799 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1799 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1799 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1799 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1799 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1799 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1799 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1799 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1799 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1799 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1799 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1799 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1799 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1799 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1799 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1799 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1799 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1799 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1799 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1799 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1799 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1799 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1799 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1799 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1799 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1799 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1799 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1799 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1799 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1799 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1799 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1799 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1799 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1799 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1799 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1799 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1799 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1799 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1799 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1799 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1799 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1799 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1799 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1799 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1799 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1799 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1799 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1799 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1799 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1799 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1799 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1799 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1799 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1799 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1799 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1799 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1799 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1799 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1799 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1799 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1799 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1799 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1799 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1799 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1799 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1799 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1799 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1799 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1799 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1799 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1799 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1799 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1799 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1799 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1799 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1799 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1799 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1799 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1799 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1799 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1799 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1799 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1799 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1799 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1799 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1799 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1799 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1799 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1799 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1799 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1799 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1799 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1799 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1799 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1799 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1799 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1799 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1799 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1799 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1799 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1799 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1799 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1799 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1799 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1799 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1799 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1799 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1799 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1799 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1799 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1799 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1799 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1799 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1799 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1799 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1799 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1799 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1799 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1799 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1799 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1799 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1799 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1799 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 40, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1799 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9832) : outRef i%2≠0 → outRef i/2<1799 ∧ newAt (outRef i/2)=i := by
  by_cases he0_77 : i<4928
  · by_cases he0_38 : i<2432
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
      · by_cases he19_28 : i<1792
        · by_cases he19_23 : i<1472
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
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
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
        · by_cases he28_33 : i<2112
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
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
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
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
    · by_cases he38_57 : i<3648
      · by_cases he38_47 : i<3008
        · by_cases he38_42 : i<2688
          · by_cases he38_40 : i<2560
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
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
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
        · by_cases he47_52 : i<3328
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
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
          · by_cases he52_54 : i<3456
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
      · by_cases he57_67 : i<4288
        · by_cases he57_62 : i<3968
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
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
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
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
        · by_cases he67_72 : i<4608
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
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
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
            · by_cases he74_75 : i<4800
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
  · by_cases he77_115 : i<7360
    · by_cases he77_96 : i<6144
      · by_cases he77_86 : i<5504
        · by_cases he77_81 : i<5184
          · by_cases he77_79 : i<5056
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
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
          · by_cases he81_83 : i<5312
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
      · by_cases he96_105 : i<6720
        · by_cases he96_100 : i<6400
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
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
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
        · by_cases he105_110 : i<7040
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
    · by_cases he115_134 : i<8576
      · by_cases he115_124 : i<7936
        · by_cases he115_119 : i<7616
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
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
        · by_cases he124_129 : i<8256
          · by_cases he124_126 : i<8064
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
      · by_cases he134_144 : i<9216
        · by_cases he134_139 : i<8896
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9832 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9832 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9832 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9832 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9832 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9832 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9832 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9832 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9832 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9832 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9832 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9832 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9832 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9832 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9832 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9832 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9832 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9832 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9832 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9832 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9832 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9832 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9832 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9832 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9832 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9832 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9832 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9832 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 7, newAt (1792+i.val)<9832 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1799) : newAt i<9832 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
