import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2618c8325e4d6a2600c7b5fc17e95f557b61f687e45fbd7d419685af2c945892f4c5aa2c2d7e75f797d35f357b45f497b33000b7f094024f0938b7c2ded7b22a64162058015e0574a9213757ca5ec57b00acc7ef1fcc23f08f47f11fc023c1a1815305482b40abc2ab08541ef04ec136 else (if page < 2 then 0x4bb52894a211e540f903f4101815605181260097f75fb97e65f717be39f505660457ed5ef4f7d38c8f7e40418105fd57da5ef0d9e3d90da13d98ffe60297ff5fe57f45fb17e35f657cf5eecc0e3034c1b3c34c183c2d0042d5cb623b4cb562d70ed023448dc3b257b925e898331f8977 else 0x401cfff3fb0f853dd0f4e3ca8f0e3b54e873460d033268c1d2e28b642a88a72285c8e01ff469019285d90af425707ec1105aa56ab5aa96b75db567e5d6d7395ce95365d854ce5cad727535976b51bd47a51b947851dd75637e14923520d4a5049410497948f496d40a47f11fb50212f3)) else (if page < 5 then (if page < 4 then 0x11a846911a0466118c46111644581154454114c44b1128449111c44610f443c10ec43a10d843510b042b10a842910a042310684161054414104c412104440f1034405101040310084000ff43fc0fe83f90fd83f00fbc3ed0fb03ea0fa43e80f9c3dd0f5508e422108041b906c415d018 else 0x20c482f20b082b20a8823208881f2078809201480320007251c8871e1c7471b1c647181c5c7161c547121c287071c106ff1bf86fd1be46f81bdc6f61bd46f21bb06eb1ba86e81b9c6e51b906d61b546d21b406c51b086c11b006bf1af46bc1aec6b911e447811c847111c046f11b046b) else (if page < 6 then 0x30f4c3230c4c263094bb02ea0af12bacade2b70ad72b4cac62ad4ab42ab4aac2520945250093a24e493624d0933249c9252484920247c91d247091924609172454914242c90a23f88f123c08ed23b08e921a8869217c85e217485c215084e2124844210c84220ec83920e083420cc832 else 0x3de8edd3d80c072318e022d48b4a1924a71190ca6f1918a6e1914a6d344cd1229a8252085c15404f013a6131849611505940ad0283ec0fac3eacfa53e88ef03bb4ee93b9cebc3ae0eb73a7ce993764dd83754dd03730dc834f8d3934e0d3634bcc583148c513134c4c3128c48311cc41))) else (if page < 10 then (if page < 8 then 0x3efc8731ca8ff83f8cf763d18f453bd900a402500800f4ebf418506a421907e612184360f183b60e983760d983560d183360c983160b801c4cacdb55ea171a55d15775e5178a5e214995c5d76c5bb97575d613e44fd155659293eb4a9928a4a1d20147a11e647a50512e24b884030ffa else (if page < 9 then 0xdc8cc8332c38e098c27509f15f354a96b95a0d5f653714014b156055df56c94d3d2363e0148907414a1528829f4925230488568d48b13445b796e04c7d0a66118d9c4f644514a41091374470561008741cac01704785bc391098860f85de32957542888a1e1794d5f318cbcb2c00dfc else 0x30acc2c3f90bcc2c04d603190dfd3b00ef73be0bcd2c08f7837f8d613194f352af0abd3dd4f2f05955ce2940a773e5827836a8b741facbda4b316a34cb4dcb08186fb1bf1277594d2735da569a49c5699442d743046c68b2328f883938e450de82920720dbc05dce6b39b83150c6c33a)) else (if page < 12 then (if page < 11 then 0xfd06ca20588f8510102d3150d3a34ecad9014027f0e9c25a076402c3854f430d2035f07240f22980d9f37dd0e74d6424735ed0393f4ca4c55a18411714a9d077012a11f0f323ef557b3058e4d25a46086111298016854d077cfd20174f2b41318471608fce3cc14435480f313ce0f9a else 0xa5503b594548c2db96be392c29e1a4c47d1cb094e21d4a2328908e148ed04e0a503ad3a00b4007388d2056cdb0197418436d02885cb4b8b5a040560a70d5c2a90e5932c0ccd3da42960e4c26616c08881f8450d3930cc70624e31363458536a08d6040d204361d07740c4475102041c) else (if page < 13 then 0x40e90385c8183f015004f17743870cfc25f32a0d0909a42e4034ce391674b390ea0265427011f099cd46362ca5b15f429d0518c14235cd9741a0dd24da102a251cfaa018c09015d1586340126b47dce2805f9729379546644652694c010933b18e582a7c17629ccf99299813e28495c8 else 0x2c9143846653d65130a6500cc1913328b1a3ebc01d517d46259d104342d005c5611498351c66d39fce8541352ca0a84291508503c0178b34413ca393ed55e059596802db15694004b83428140c429cfdb359567f43614d551e564951a504741197525d8173f5e1184a5b2c44f307cd9a)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x18dd08d2978d850cf8b51349d0e344706a8109899f25f4f4239b0bf30a90fba50f54355af40d9015c7e935a01b60c28d0851780294d842f83d1057e1f803070e2565f05702461630b63379057f51d136f35548b84d5505408b80ef2360b071a4408360bd0370a8d22a32e4eca03300cd else (if page < 16 then 0x56893b556dd60f597569d5ba97891728efb462978b56555f4544550f2d1844010903a931a409d0d3ce6d32b49740d8488525d4caa54b03f509b444e0f98f973a983fb1030ea510d040e411028622ed36d22d4b16293cc0f4c2003a5aec09c41053e02d781cf3c5d0bb38b88d3092051a else 0x4ce410a3d1cf485c90ec73bf0ec349891805d193f65c0174c0ebd7215d20cd44cfd6f25c6d73e5c885c90edc5cc3b14c9458293bd583165a5de92ff54501f9515d7354f297824e95623589151a4dc5464587d7ac585966c54097835b956a05ead5064cf544d53d94f14e554e54995187)) else (if page < 19 then (if page < 18 then 0x5c2d61b43853e55bed30b311893724d4938312d44f56695eb51955a348b8c493a3ced805a0e8a059810d043cf4a0410a7046591ba3b6cfe65d2978c46f0f1d3d88f7c3ff43c20f157a046dcf045ba16ce50d03bb0ed099740757aa555d1a95c8d64254b96d0532d64354c16415a61781 else 0x1550271124c59739f05923cf806c3f854553cfc25846e11b939a5365218044c1f951bf54051973fbcbef47091745b00acc4fd4c15205113a437d7414eb47233ec53f84188fdd2f60beb368cbd64dd519f267539c4ddd38d4f116d838d10dd50a04d65d09787101950948c8989262972f) else (if page < 20 then 0x3fb8fea5e3d57d5d40f263d44fed04511bd5d3d05e0db85b533916f3449039c175d7513d4c1165e41397530c88430b83f225ac99259401083ab8abe4cbd0d44580071451546b5120fda331160655f1613407d61845614e62fe85ab0a606ae1a546cb5108eaf17009223990a8f3ab5588 else 0x398937a56943d8031438653c92c713b87d635bc4e346954835dbd6da55841155d113b8441810c5e380dd4f6cc6f5b1123e44951ac4e6d4415488c222200f563d48e9b5b5d10c58852bc36acbfd0698b2c41d56f4553d34e4f0153c280541d54115290b9921c439537b509c99154611be))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x491d5a6365107940bcfa746353634d991b54424a1829b0bfc4f3416316990ca3d3d6cc5648f283fc0c3632b0f9f3fcc5872b08f55337880f5b6d39a4fe45d52b056d160e16634fa4bea0e6d553452536e32041a835dd20a4c3ccbd2fc8d7e32d8fa150dd5124c5d50d3c9c88a33496ff else 0x39f897f46453181b213144cb93804554fa61b1937651c915643f56a64171619595d47c3a0929254781e001bc0014c0539646bd43250f11460f1150551f9672152c3d65ac8fb73fa4cfa3c9133b59851374520dee44c92c642dd648467918445c12333facce604494aa1f6c9903d007e8) else (if page < 24 then 0x4d0d36c4dd136b326143f3fc4f9e33316d64e0447f359c3904c413fa50f81c02664ce839d0e7b33a4cea50c515b4415122445cb3a3d24f4d2d4c5cf5bd50f93510811527506f0f010de466ce8401ccfe7453505f41f4fb33d4177e46ed17759ed4685d7c1e20ac14c8531d0ec5b14f5b else 0x4efd61537794ca51cd439266ccf1173837b2c896074d2174d5b854822cb40d7514945322043472fa0c455674cd92ff95a03304e5b3828e61266099c35e93b44e650c151290da4568cdf51a85d22160e075280b4504454443e44f92325cc8c47413b322c00b233951750e4535c5061302)) else (if page < 27 then (if page < 26 then 0x4df852d15590b121e898b56e137c146c51923108bf44a88c04ce08c733688c13f5cbf02f8cc080ec512b0a402f016205690d6d12014f80b102184da446911b0c3112c443d1720be4551399d4813980cf034a1488155455703040823314bf4468111445411281a98078382cea23a59669 else 0x5438c602ce05214d28510511c2f125f852f0e754fb512c8894df4c5f2aa0c5e0fc4aaa5144af21040ab74de0ab810943e54dfcb33010802044456d944600e3361820f25988be01608b71634a562c5c9822c748b40a3d65253d42f5447d0ab57c4c8857d4cd14640ceb151111d3340cec) else (if page < 28 then 0x1ac93051acc6b15a95671505cbd14c708bd0facc683199360466037f2f388b22f3cc6d519cc6c0ef4bd02c650f42c80b1f25d847e1ac0c2d13906f11bb94f43978d2b1c0c6f01bbcdf41be84991bcc4e62cdc4f916d85a72cf8cce58984fc0bb850031c04fa4080ba345bcd703170c5d else 0x613444111086b516e05a809ac516145ccab14543921460c96540049a12606e316c82721244bee16a5129149cbe241086b4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x61018402654c052114ca161008c751f918151488ca6100cc3610035f0d796131ae8bed30c8beb44f0974102d840331531d2c70cc71381460211800051b546146985bb30d0b1a25fd4632cdc4df0eac59c1158b1e2f5ccee2ca844b0ff096d4230b240cf088a20c46fb16746fc02e06bb else (if page < 2 then 0x610184061018400eb4c230eb05ab50c85b3513d84010c82eb0cf4297023d3032fe09941be4c8b447498116b05ae2c950f7460051e1a8937f22e8bee50ec36830118406100bda211d3266100ac650e5840111984043e88b80aed840230c5826100bd92fbcc4c6100c110e458406100698 else 0xa4c6d361018406100bd4610184061018406101840610184061018406101840610184061018405175840610113d61018401bdcca3104d46a41ad32416dd840610132561018402f4984061008b96101840610044461014f509b1840328984061018403a30ca5610184061018406101840)) else (if page < 5 then (if page < 4 then 0x301984061002df110c44511698406101840511d84058651432fa984061018406101840610184025cd84061005b811458401161550610184011644336101840610184061018406101840610184061018406100b4a12884541ae18401028455527d8401be98401ae584061018406101840 else 0x6101840610184061018406101840610184061018406101840610184061018406101840389984061018406101840350584061018401be1365610184061014646101840610184061018406101840610184061016046101840300584053ec4e86101840610112f23182880fc98402ff9840) else (if page < 6 then 0x6101840610184061018406101840610110161003db61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061005284d85840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840))) else (if page < 10 then (if page < 8 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840440984061018406101840 else (if page < 9 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840)) else (if page < 12 then (if page < 11 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840) else (if page < 13 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else (if page < 16 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840)) else (if page < 19 then (if page < 18 then 0x6101840610184061018406101840610184061018406101840610184061018406101840610184061018402f4d8406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840) else (if page < 20 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840) else (if page < 24 then 0x61018406101840610184061018406101840610184061018406101840610031861018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840)) else (if page < 27 then (if page < 26 then 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840) else (if page < 28 then 0xf598406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840 else 0x61018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3f80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b807ff01d80dc05f3b097cec25b3b08fcec2233a05d00f807803b01900a80353a05d01e807c03c01d80c803537097cdc23f3605b00f8070037019009802dc406202d008f101880b4053880b4052011e203101780b7101780b4023880bc05a0299784b65e12997847e5e11d9784465a11f968447881b406202dfc07602f015eb01780ac017d80bc05600bd602d015802f580bc05a02bec05e02d015ca4223f80dc05e027ce037013801f7017809c00fb80a404e007bc052027003ee02f014809e100f80740231f08ec7c2231d088dd010807401b0807c03a01bb603b00f806fb00f806c017d807403600bb601f00e806fb00f8074037f00e806c0175c06e01f00bd700f805c00fb807c02e0079a02d00e8036680b402200db403a011006da01d006802e480a402200992029004801e48044012007,0xa720a440a1609e909bb098e0961094b0935091f090908a50841082b081507b107830755072806fa06cd06a0068a0674065e06480632061c060605d805ab057d0550052204f404c704b104840456042903fc03cf03a20375035f03490333030502d802aa027d0250022201f501c9019b016d0140011200e400b7008a005c002e0000) else (if page < 2 then (0xcd04e824411b9a09d046822eb413a08d045d482641120878103e81e40e30207f03c81c6040fe07d038dfc2fb7f0bcdfc2e37f09ddfc25f7f096dfc2537f08fdfc223fc0f607701fc081fc0f6077be85c6fa12dbe8447f81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc84bef211fbc8447f81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067b8853ee213bb884dee212fb884b6e2129b8847ee211db88447e81b409a02de206d02680b7e81c40da02dfa0710368137881b40d602de206d0358136040f2071034f10348124053e40e2069014f903881a4093a40ce049014f1034819c053c40d2067024fd02e813403bf40ba05b00ef902c815c0934f088ff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01f,0x91808e908ba088b085c082d07fe07cf07b907a3078d07770761074b0735071f070906db06ac06960680066a063c060e05e005b2059c05860570055a052c04fe04d004a20474045e04480432041c040603f003da03c403ae03800352032402f602c8029a026b023d020f01e101b301850157012900fb00cd00b70089005b002d0000) else (0xe9034f3819f940cbba05dd902cea8157440a39a04dc9024df80fecc06762031af017d680b6ac05752029a7013d28096840433a01d9b00dcb805e5402b220118d006c5802e240130a005fb075836c177fe0fb06d82eff41f60db05dfe83ec1d60bbfd07d83ac1b7fe0f907b82dffc1f20f706bc041c20d9068c041c20dd068f083741b20a18083841ba0d9e106e833413bfa0e106e8337f41ba0db066f083741b609dfd07083741b7f20d90648267e41c20d904cf08364192099f906c835c133c20d906b8267e41c20d906bfd02f81780bb05902a80757e0bb059826ef81700b7059029812c036f605f02e016e0a604b00dbdc17e0b704bdf82dc166097b10548294113b60bb04f826f64132097044eb82dc132097d704c825c10f6e09904b821f5c13e09904be682b413a08d,0x960094b09360921090c08f708e208cd08b808a3088e08790864084f083a0825081007fb07e607d107bc07a70792077d07680753073e0729071406e506b606870658062905fa05cb059b056b053c050c04dd04ae047f0450042103f203c3039403650336030702b10282022c01d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x1f00e004801e00c0010e004801cc0c0010f007002400e00600087f033012007e0260043c01980900380130021fc0c804801f8090010fe05d02400fc03a0087e02e812007c01d0043c017409003800e8021c00ba0480180074010cc05d024009803a0087f02b812007e0170043f015c09003e00b8021f00ae04801e005c010f005702400e002e0087002b81200600170043f815809003f00b0021f80ac04801f0058010f805602400f002c0085602400e602c0086402b01200480160042e815809001d00b0021e00a804801c0050010e005402400c00280086602a012004c01400432015009002400a0021740a804800e8050010ac05402400580280087f027812007e00f0043c013c0900380078021c009e048018003c010cc04f024009801e00864027812004800f0042e813c09001d00780215c09e04800b803c010ac04f024005801e00854027812002800f0043f813809003f0070021f809c04801f0038010f804e02400f001c0084e02400e601c00870027012006000e0042e813809001d00700215c09c04800b8038010ac04e024005801c00854027012002800e00427813809000f0070021fc09804801f8030010fc04c02400f80180084c02400e601800878026012007000c0043801300900300060021980980480130030010ba04c024007401800857026012002e00c0042a013009001400600213c0980480078030010808207fc0fffa07dfb03dfc81e7dc0efda06d,0x10a11058101c0fd30f8a0f410ef80eaf0e660e1d0dd40d8b0d420cf90cb00c670c1e0bd50b8c0b430b070abe0a750a2c09e3099a0951090808bf0876082d07e4079b0752070906c00677062e05e5059c0553051704ce0485043c03f303aa0361031802cf0293024a020101b8016f012600dd0094007e00690054003f002a00150000) else (0xac04e01cc05801ce005602700c002c00e5d02b013803a0160072d815809c01b00b00395c0ac04e00b805801ce005402700c002800e6402a01380480140072b815009c01700a0039580a804e00b005001ce004f02700c001e00e5b027813803600f0072b813c09c01700780395809e04e00b003c01cfe07e02600fc07c00c7f03e013007e03c0063f81e009803f01c0031f80f004c01f00e0018f004c01cc0e0018fe07002600fc06000c7e038013007c0300063e01c009803c0180031c00980398180031e00e004c01c00c0018fe06602600fc04c00c7803201300700240063301900980260120031fc0ba04c01f8074018f005d02600e003a00c7002e813006001d00633017409802600e8031fc0b604c01f806c018fc05b02600f803600c7802d813007001b00638016c09803000d8031980b604c013006c018ba05b026007403600c7f02b813007e0170063f015c09803e00b8031f00ae04c01e005c018f005702600e002e00c7002b81300600170062e815c09801d00b80316c0ae04c00d805c018f005402600e002800c7002a01300600140062e815009801d00a00315c0a804c00b8050018fe04f02600fc01e00c78027813007000f00638013c09803000780319809e04c013003c018c804f026009001e00c5d027813003a00f0062d813c09801b00780315c09e04c00b803c018a804f026005001e00c7f03f012007e03e0043f81f009003f01e0021fc0f004801f80e0010fc07802400f80700087c03c01200780380043c01200730380043f81c009003f0180021f80e004801f00c0010,0x120c11d01187113e10f510ac1063101a0fd10f880f3f0ef60ead0e640e1b0dd20d890d400d040cbb0c720c290bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce009200490000)) else (if page < 6 then (0x3801980ae030013005de00ba05701c007402ee005d02b80c003a0177802d815c07001b00bb8016c0ae03000d805dc00ba056018007402ce005b02b00c00360167f038015007e03000a3c01c00a80380180051fc0ba05401f8074028f005d02a00e003a0147f02d815007e01b00a38016c0a803000d8051c00ae054018005c028fe05602a00fc02c0147e02b015007c01600a3201580a802400b0051740ac05400e8058028fe07e02780fc07c00f7f03e013c07e03c007bf81e009e03f01c003dfc0e004f01f80c001efc07002780f806000f7c038013c078030007b8013c073030007bc01c009e038018003df80c804f01f009001ef006402780e004800f7f02e813c07e01d007bf017409e03e00e803df00ba04f01e007401ef005d02780e003a00f7002e813c06001d007bf816c09e03f00d803df80b604f01f006c01ef805b02780f003600f7802d813c07001b007b8016c09e03000d803de00ae04f01c005c01ee005702780c002e00f7002b013c060016007bc015009e03800a003dc00a804f018005001eba054027807402800f5b02a013c036014007ab015009e01600a003dfc0f804e01f80f001cfc07c02700f807800e7f038013807e0300073f01c009c03e0180039f00e004e01e00c001ce004e01cc0c001ce006602700c004c00e7f02e813807e01d00738017409c03000e8039c00b604e018006c01ccc05b027009803600e6402d813804801b00738015c09c03000b8039900ae04e012005c01cba057027007402e00e7f02b013807e0160073f015809c03e00b0039f00ac04e01e005801c,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8036c032302da0291024801ff01b6016d012400db009200490000) else (0x7b02e816ee816c0976c0aff407a02df405a01dfa03d01df901c80a7901b80a7a8057a8096500afa025e402bc8097300ae6025e4067d80dc067680a404b2c05600bac01a00b9c02e0078e009003ce009003f6a3abf40396f16381ff03f01f007e03e01e3f81f80f003f01f00e1fc0f807801f80f0070fe07e03800fc07c0307f03e01c007e03c0183f01f00e003e01e00c1fc0f007001f80e0060f007001cc0e0060fc07c03300f80780267f03c019807e0380133f81c00cc03f0180099f00e006601e00c004cfe07e03200fc07c0247f03c019007e0380123f01e00c803e01c0091f80cc06401f0098048f006603200e004c0247f03f017407e03e00ebf81f00ba03f01e0075fc0f005d01f80e003afe07002e80fc06001d78038017407003000eb801980ba0300130075fc0f005b01f80e0036fe07002d80fc06001b7e038016c07c03000dbc01c00b6038018006dc00cc05b0180098036fe07c02b80fc0780177f03c015c07e03800bbf01e00ae03e01c005dfc0e005701f80c002efc07002b80f80600177c038015c07803000bb8015c07303000bbc01c00ae038018005dfc0cc05701f809802e,0xd430d220d010ced0ccc0cac0c8b0c6a0c4a0c360c220c0f0bfc0be90bd60bc30bb00b9d0b7d0b5d0b3c0b1c0afc0adb0abb0aa30a8b0a730a2a09e10998094f090608bd0874083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce009200490000)))) else (if page < 10 then (if page < 8 then (0x1c08dda0e00305a82bf82700396a0afe09800c72c38b83980cdcb0e060e40326ec36183680b5b68d620d402a6d835783500a9ac0d0e0cc02675639683a80d5d00e2e0ea03573e38a83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078ed60fe03f76b07e01f39f1c5f811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060027702f81600af053023af007903b01d00e205801c7e83e41ebf60eb065f3831c14fee0e7053f5839fac1cbce0e5db065826fec1b60cbfb06e836fdc1ae0c7f706c835f6c1afe80bc05c02c8148094bd04ade8296ec16e0b39d04c82572c13608bab046822e6c11a08bc704b821f1c112087a7044821e2c10ff40f2075f606b015ed03580afd81b40d7dc0d2067,0x951091f08ed08bb08890857082507f307c1078f075d072b06f906ba06880649062405ff05da05c205aa0592057a0562054a0532051a050204ea04d204ba04a20463041a03c303a1037f035d033b0326031102fc02da02b8029602740252023d01f401df01ca01a8018601640142012000fe00dc00ba00a500840063004200210000) else (if page < 9 then (0x12e03700c005e02a013003ae008003881b80d00500185c010007103701b00a00309701b807c03001780a801d1002800c004001100700323803c01000740340140064700b803c010007402800c8003f41e80eb05d82b6000fb070836c1b00a08003f41f40f407602ee000f907b03d01920b88003f41e80dc06682b7f817e0ba05b02b813dec0de06c035c18c096dc05e028013a0940467f03c01de0ea07302ba020fe07e03e01e00e08003f41e80ec06e02f3c01620ae05602a0121d00b80548298148088be02000fa07a0360173e81bc0dc06d83281352803400c00520260047003741b40d40660273f01ba0da06a03301392c03600c005a02a0067403601a00c90630223601700a004c8258111a00b0050024411c0888003e41e80e806c02e3601700a004c8250111c00a104f02701300908003fc1ec0ee06f02fa000ff07d03b81bc0bede05f028013e09a0476602b013808d0450213a01c0ef008003c81d00e206701beb831c1700a004c8252d81200360086502ec15a09d047022f201500980448218109c00cc06402e80c003acc06402e813003a00c702358da604e0072d30260031550014006002554042802800d7004001c40dc06b02680c00237c04001f40e806c02e00f2fc08003f81f40dc05e01d807f761abff81e40e407103701a00c805e02a014007c03b01800880250007d03d01d00e206e03601a0078030fe07c03dc1cc0d6bd81c80d4066032008a5607203501980c80229081c80b405602a004b1b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403a,0x120911b2115b110410ad10560fff0fa80f5e0f140eca0e800e360ded0da40d5b0d120cc80c7e0c350bec0ba20b590b0f0ac60a7d0a3309ea09a10958090e08c5087c083207e8079f0756073e06e7069e066f062605dd0594054b0533050e04e904b70485042103ca0366034e0291021401d8018e014400fa00c80096006400320000) else (0x17e416c0ae01b00bb1b02d815c0360177140720192e982b005974c150028bf60b601b5fb05700bb1b82e807597c190048d120cc0266ae0660132fc02b00597e0150028db60da02d65c05d00eb1a02d806d8d015c02ed620d606a01580a97441580a801600a2fd02b015002c0146d907003680c005ae046af02d01580a93605b01d807c03801b80c800f960ae05602ae5007103380dc0600290124a00e206501c00c0052026f807001e00d406603201823805c01e007c03a0140065e010007903b01d0092038b881e80dc06c03581280552f03d01780b805b025006ae007f03e81c40a002f016f0833417809d04c8232000fd07d03e419a0bbee05f02bc1540a90475e80f807b03501680752a03500e805c02b0056a82d813003600c7282d813003600c7502b81580ab0457c03dc1cc0d605b6d02e813809b0457f03f01f60ea06d7f03ec1d40da05d6d027813809b0457e03ec1d40da05d6a02701300950427e03e01ea0e406a7202d015804401d00a802800d7804001e40e805701c005ef808003e81d00b603b00edf810007f03d01d80dc05ebe02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e0260074b007803001680a804800c9401a007003001480900117804001e40ec07403400e220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e,0x10ad106e102f100a0fe50fc00f9b0f760f510f2c0f070ee20ebd0e980e730e4e0e290e040dc50d860d470d080cc90c650c360bdf0b880b320adb0a840a2d09d6097f093608ec08a30859080f07d30797075b071f06e306a7066b062f05f305b7057b051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 12 then (if page < 11 then (0xba4098048006002174813c09800f0062e9027813801e00e5a7054027805001ee106d82ec13a099e7e0fc07801f00e1d041e00ae03800bb8016c08503000db801aa0b603000dad382d81500360146b12aa04781a805e02a00f804001f00e8038009b00bc03e01d80c005a02000f807402c00c8003f81c40ce05e02800f806002f0075001e00c004001d00d005002200e0065e025008003c81d80d00300148023901a80c8037017809c02400a0025f810007f03e81d80dc03e01deb106a01fc0f607903b81900a91e02f00f807602000f807401d2e03700dc06002f014807c01d2803c812406002901200225003801800a404c011002cb00e206b01d80c005a024bc02000fe07903a01a006fb60be05e02ec1640aa01d6e03301780ac050027412809004270833417809d04a02465803b01800b404801d005df810007f038819c0bc03e01beb107801c35881a80cc0648003881b80d806801b80bc052024c705702a014fd5cd63fc0f005702b00fc031008e362e882b8150037013d540138034014009aa811c01d80b405602000e806800d5f8120010db46af070836413205602a6b10700182000f907a03c01c80d806402e0151d00dda07d036819805b7c04001f40e606c01e4d80ce05701f00e006e032013007eaa004f9f1bb6ec15a0a004e8250117d58e0655409701b80c803e01800bc05200e002554088014009a02f01480800235500920110050027b51abc0d4066032756381955025c06e03200f806002f0168038009abc1c006002d01580a9c08d5e073ed47039401a00920300148098023da8d5e07203501980c9ac40b405602a7083781b80d80680274133fa0e106f03601a00a0dd805a02b015358835c0b4054e800e003501980c8060,0x13dc139d135e131f12e012a41265122611ea11ae116f10d5104c0fcf0f530ee20e730e0f0da90d450ce10c8a0c330bdc0b850b2f0abf0a760a1f09bb0996096408f408c508ad0857080b07cc0759073406db06b6064505f905af053e0526050e04c5042b03c50386034702ad0261023c022401cd0181014f00f900b0007e004c0000) else (0x2000e206c03401400780300168090019c0c1e00708003f81f20f407403981700b6cb05d02701379702740ba03980f807802a8003f41e80eb06582f3ab1c0c2f808003e81e80e807103300f2000e206e036014007802d0148032e902dc13809700f0070031740120010ba009800c5d004f007ae80270039740b4e022ba45a90115d22d3827804401ef807803901900b805802a4148088d620738003881b80a004d01e00c005a02400665c09702e815c0ac03700f806000ec680b605701fc07f7004001e40e206e02800c0053f40e206e03401400600290130022f808003e81d00d804d00eca00f204901800a4048007bc02000fa079034015c0713605b01d807c037013005a20050018007402200e0045e010007d03c81a00b00388e017004001d00d0032000fd07d03b01c20cdcb80ba05702b00570007c83d01ce0c705c6ec2aa04780bc05401f00dc04001f00700125806c01e00c005a0290067c839c17c0b705902a406d8d016c0ae054009fa01abc2fc08003f81f40dc06402f015007dd58e0617004001f40e206e0280124061d58e0617007201f40f20710370140061d58e0617807201fc0f207103501900b10007103701b00a003c01800b404800c8003e81c40dc05001f00ec05e02d0076e01f00ec06002f016809001c00c8003e81e80e8071037014005a0119d01fc0fa03b01780b403e01d9d01fc0d603e01d80b40352c03600c005a02400e8046f807f03e81d00e206b01e5c00fa07103701a00a003088014005a02000880380117c04001fc0fa07403600eef008003e81e40b005701bc001c40dc04901480980237803e81e40e205802480e2f808003e81b00aa01d9600c005a02a00e8016dc1520a004e826410f7803f81f40f204901bf3f07f03f00fc07ce7e0fe07801f80e1d041e00900380042e9027012001c0085d204f024003c010,0x152214a51480141c13ed1394134a12ca125a120111dc11b71192116d1148112310e41074105c0fdf0f6c0f2d0ec90e5a0e030dac0d550cfe0ca70c500c060bbc0b7d0b330aa60a4f09f909ba092d08ad082d07ad073006b3064405d40570051904c2046b041403bd0366030f02b90262021801ce0185013b00fc00bd007e003f0000)) else (if page < 13 then (0x1da8dda0f003876a35783c00e1f80f007783b41c80cced4741357d5408f0178076037010007c01c004e8011e03901780a803e01b808003e01d0070012fc08003f81f40dc06402f015006e02200f804ba01bb4100071032014009a03e01b80bc05200ec680ba05601b807c03b01900c005e01a0074001f40e806b02800c005a02000880380198d016c0a803f81e40e206e02f014007c030bc04d816c08003e81e40ce03e01b80cae80f406e01f00ec06002f0168038019b80a003e01d80bc05a02000e804401d8d0aa80b604c822410802f0138013e81e80f207103701b00a004901e4001e40e807103701600a0029008fd03d01e40e206e03600f00600298003d81c40d605001f00c005e00ebc05c01f00ec04001f00e8038019a00b704e826412208e0440212aa04b00d803b01800b4018006dc03e01d80bc05a0290070032f816e0b2054826410e036bc02000fe07902c015406f2c03e81ac06002f01680925807d02680c005a024008cb00fa04d01800b405200c9401a005e029008801f5783f00e206d03300b74383300fa05d02b0076f007f03e81e40b0037e7e0fe07c01f80f1980c805d0194075fa0cd04e8264123cfc1f00f003c01c3a083e013c07800f6af07001cc0c1d58e0655409701c40c803e01d80c005e00e002756381955025c06e03200f805e02900880125007902480c0052024008e682f01600ad05502a6fc02b0150090018f703a81600af056029811c08ae10648280132096043f6b0be03f01f007f02e00ef2e02e816c0ae05602a00180088003f41d60db066f5836c17c0bb04580ebf41f60f906c82ec133b80bb05b82a414009d04c8213601700a004c825011a08ad006682c0140099048823a2810c084d6217806b035010007f03c81a00a8049d6217e06a02000fe07903701900bc05401f5e0100079033816004fb00a003001680a802200e0060022fd17441580a8012eaf07001a80cc0640306362e884a016c0a803400c005e024a003701680a402200e006001ee902781380980480087f41dc0ec07583281760aa,0x17751743171116c816a31630159614fe146413d7134d12c0124211c5114910d610670ff70f880f180ea90e460de00d7e0d280cd10c7a0c230bcc0b820b360aea0aa00a610a2509e909aa096b0939089f081207bb0772073306d00687062e05c8058b054204f90496044003ea03c8034802bb0271020201c30177010400a200560000) else (0x3ab1c0c2e00e404001c40dc05001800b4053c20cd0568274133700b60500278132085f906482a414009904a6c035416e0a004f82665807b03580f006002d01257e01b807c02e00a0026e03400f806002f014809801c008b801e40e206e03601400610007d03a01ac07603001680a7a083e01c007803055404c82441120060024001f20f406482a4133bb02000fd07c83681a80b704cc001fa0f906c035c16fdac1f80f804081c74016009d04c824411c084ed46af2aa04b80dc06401f00c005e02d0070013e01e00ef0748390151d40cc065826ef81700b705902b815009604780db2e04d81740b605702a0070016c680b604f01fc07f9701740b604f00ffab1abc0e7f20d405e02dc14009d04c82325806c01d80c005e02d00665c05d02b815809e04e00f80600200067c03dc1b20d40640263b51cfc1e0070aa812e037019c07c03001780b401c004d5e17809403f01f008003e01a80c803701800a77601ceaa008fa083f81c007e0304001fa0f407803901b80cc05e02b3e01ee0e906c82da000f907a035c18e0b8cb813a05d027813803e01e00c80558e0b6054029f5881e40e206a034dc010007103581a006002bc8054026012e0890424001fe0ee06f035017c09b04be602c01580a004e026412208e04502135883f80e206f0327c038015006001c80de000fd07c837c1a80bc05c77039017c0b705802bc11c084e106e835813bf20da06c8266e816c0b3ff07e83e41dc0e406f035019a0bf04cf5703976a3a081cbf41c20dd06b7c83841b40d9da06b0353a81cc0e4ed073ffd07d03d01d80e105e65e05d02d812003300865e05d02d815c0330176b10bc03e010007403881a80c8037,0x133612a9126d122411db1192113b10ef108010290fc60f870f3b0ef10e8b0e410e020dac0d120cc90c9a0c2a0bc40b850b460b210abe0a6709e7099e096c08ec0852083a082207e30772073606ec0679064a060b05b4056b0507048a044b040203ab0348031902ea02c8024b0233020e01df01b0018e016c0154010b00bf00730000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x74036013407803801900c005a02900e8053b583f81f80f8040dd01f40d603e01d80c806002d012634057027807e037ba03d01b807c03b01800bc05401a0075e010007f03c81d00ce038014ff83501760b805b828013a09901d00dbe01c00d606a03201700a805002641280900426a032416e0ad0500274132084cb80dc0460070031620a803800b8050010e006682f81700ae04e018003fc00cd05f02e0138060017807e040fc07c03c01d40c806002a5f810808003f81f40f206e02f00fb8185c00fe07903901c40a0030016c001e40e206502800f006002d00673e07203800c1c20d405d82dc13a099d6065d07082b415209d04cc001fa0f406d832c17955016c08003881b80ce05001f00e006e03001780a4009abc25c072037019007c02f01680a404400e00265e2e884e81740b605702b007c03c00d7030bf02000fe06e032017807c03b01bdb00f806e03201800b405202600b00232e17e025c0ba05601b807c02f008803af013605b02000f207402b80f806e0328003f41f20e406a033416e0a904cd5409400dc0600290120044014004e106603241700b00500270132091d805002680f005a029010004401dac42f00e106c826410007f0340152000e206e028013407802d0120046740ba01e00ec06e02f016806a000e206e02680b40400110077f03c81c407c03701780a401dfa0f907083781a00bb05bca00d004901b80a40480079600c005e02d012007401728038812407002d0148046f008003e81e40ec071014fd02f81780bb059022c0752c038813407802d0120046000fd07c83d81d60cd04cc001f20e80648280132091ff06b82f816e0b204c80da5807102680b405201de106482e0132094048c201fc0fa07b03c81de5803b01680a402200b8e00ec03e01d00880175783800fa05d02b00765807d03880b405402990018004201e00e0062aa04780bc03b01b808003e01100273e2d3f4135783c00e12c03881ac0760300168033e01c00d406402dc14009904a02231b17442500b605702b01500490185e010007903b01c40ae049eac7032aa04b80dc06401f00c005e02900f8013ab1c0caa812e037019007c03001780b403e004,0x18bf183617f71787174816cb166715ea155314f014b11468140513a2133f12ce125b11eb11b91170111710cd10190f7f0eff0e7f0e020d820d040c930c200bb00b410ace0a5e09fa0997093508df0888083107da0783072d06d6067f062805d20588053f04f604ac0462041603cc0382030f02f702c5026e01fe018b0134009a0000) else (if page < 16 then (0x5882bc153620a9048dc82a6fc1760afbf05d82def4177d20c9063f4839688134023c40a204d8d042f68396c415a0a9bd056c001780b80580282f81780b805802835899741fe0f0070833019009904881e40e206e01800a6fc02c4058010d6065d078038415c0a004f82640580280086b032e838010007f03c81c40c005e01f00c005e00eeac70335817e4aa80ff07e03e00e203e01800bf6d1abcaa80e1054828013208402a00dc03e0170026b132f85fc10007f03e81e40e206e00e803b5899742fc08003f81f40f206e02f00fb5899741f00d504001fc0fa07103700f80619742020f907803800c0030017807f5819742020fc07c03840f007101800bc03e00ed605f92aa03800f207103000bc05201f00ef6b35819741fc0fc04001e40e2030017807fb59ac0cba0fc04001fc0f2071037017807c030cbe0f90708282e803841a80be04f8060021550220050018008003e01100663405880b8021f80b104c01f005c0180087e03800f806a03301900c1ab813a0990260123f016209c03e00b8038010b104f00b805001e0086b032e827413204c0246362fc82c405c02c0085fa058827805001e00876b07f03e01020718880c005a02a010007403400c9601c409a03b01800bc05a01de106a82a4140099048f103701a00a004d01800b405201deac7032aa05c40e203c01d80dc06002d014f903701a00ce04601b80c0052024d5e0e003881b40cc060016f203401580a8052828012208eafc55409b02d807c03701900a403e00a0024001fa0f907203501960c905e6af2aa03801a80c9050026410806002a00dc03e01700273f07f03e010207d038fe833415a0a004e82535783e00e206a03480a6000f207103701400600290130023ab1c0cc6817005702a010007d03881b80a1bc0d406482b414009f04e826411c084be02000fa07903881ac0777c04001f40e80710268076740ba01f00ec06402d00e802f5885f02f012c04001f40f207101800b403a011,0x166f164d162b161615f415d215bd159b158615651544152f151a14f814e314a6146a13b6138412f7125011b6110f108210020f750f020e680ddb0d4e0cb40c820c290bc30b910b3b0ae50aa60a500a0709bb096f092308e40880081c07d3076406d70668060f05ac051f04bb040703bb0372032602b6022901ac015500fe009a0000) else (0x3b81bc0d0065031811d2400b640ab740abaa0cdaa049aa04d9a049c90638227901a80cc0640213641abaa095d5064fa83569c06e02f01400940460076e834419bba0d5b802000e206c02f80c32c11fde0c7ef065f78347841a20cda2049008de011007f1028804788144093c40de02fbf05882bec415e091bf05b82bee416ffe0e106fe482c0140099048823a000be0580282c8124013c20a104cf083781b80d80687083441230107e838784142091e105f02f01700b08002f81780b805840017c0bc05c028284132091b904cff83bc15f0107f83f7fc17e0afff05f82dffc17e09f8083fc1c30107f82fffc17e0bb8083fc1f3fe0df04fd7827c11f4209f04cdf82dc13f7e0af04fd0827c123c20a104ff4832411312085,0x8be08750861084d08390824081007fc07e807c6078a07750760074b073606df06bd06a8065e06490634061f060a05e805c705a70586056505440522050004de04c904a7045e042e040d03eb03af038d036a0348030c02cf02920270025b0239021601f401d201b0018d016a01480125010300e100bf009d007b0059003700150000))) else (if page < 19 then (if page < 18 then (0xe5064f7839015f5e08f0427a02ec16e0a404a668327401920a9050024411d0105701e00e00600174041fe09e03c018003d0104f01f80f006000f40413c07e03e018003d0105701f80f806001740017609f04cf082f815a0a9e105f02e015e0ad80038417c0bb04cf082ec15e0a99d04c82581110105701f00f00600176702b811ed81340979c08e007ce049023c9023801ea801728017281565002e5012ca82175410bb409a04bda065e506afa83979410b7c0a3fc0be057fe05f02dff037819e5803ef803ffc1de0ebc9042ed02e8137641920c78082fc17b4209d04cde01f007fc02200ffe05f00fff03881be020fd07cf282969410bda0d1066c0417a0b1bd0588287f417b7a09d8082fc163010588286fc17a0b1f905cc041f20e1,0x8e808d308b1088f0853083e07f507ab0761071706cd06830653062405e805ab057c054d050304e204c104a0047f045e044a04360422040f03fb03e603d103b0039c03870372035d03490328030702e602d202be029c028702660244022101ff01df01c0019f017e015b01460131010f00ec00ca00b500a0007d005a003800230000) else (0x554088012406002d0100046aa04400a003001000440191e02f00f804001f00b00465c07f01b80bc052011bf02000fe07301f4b80dc03e01b80bc052011d5e0e003f817c0a955002200f00274037681fc0de064e106f03701920a004cf0235781fc0be054afc0d805c0280132094005e482173410b7e04001fc0fa06b02f00fb6019209d04c8247801aa09c03000735415c09001700427407a01f00f007603700d6ae042fc838417c0bc04fdc0280132096042eae032dc00e206b034014006002dc80540240112086e406f03401940c60578212000fd07d03d019a0bccc06402b815002e014720330190095eac70303881b40cc02dcc064027813801e00e6a02f813e09d0424f823c109c20df06a5f02dc15e0aa0548247e01980c804c01e0031f80e006603200f8060c904e826412ddac20207c03c75638181c40de064b802000e204d01780b6e008003881b809a030016db80dff81f40e203b01780b6f81760a904c8247601700a004c8217761b0c0be01fbe05d82a4140091be05682641237c0a904e8246000be05e02e0123fe0f9072035017d7603b9104782137013a09a04cc780fe03e010007c034011ff06f8353fc1de0e4cc064027012001c00840015a0a90506c0274132088fe07d03a01c40d803b00fdf80fe07d03880ec03fca0cd,0xeff0ea60e4d0df60dac0d6f0d180cd90ca70c680c1f0be00b870b720b5d0b060aca0a8e0a5209fb09e309a7096b095308fc08c0086a082007d707a8075c071306d706b50693064a060105b805890557051804ce04770462041a03de03a203700334030502d60299025d0248022601f701a0017e015c011300e300b4005f00150000)) else (if page < 20 then (0x32f81975802140cb97c1cb0007c83c01aa0b805465f06aeb032e81c40a3ac0cba055d6065d032eb032e801758197410bac0cba0d5ed60ec06e01f00f1ab816c06e02600f806002f014809001dc0c1c808003f81c80e206402f014007c02f008eae0b802000e206e03600c35819741980c8de05f02ec14009f04c8213c819c09203e01b80c005e00ed5c051008eae06aeae02aeae002eae072fc838419a09f048c001c20be05c0276000bc05c02c004201f00ee3405f80d805d980c804c02400300109701c406e02f014807f58817c0a801f8003f81f20e507082e016d2c03600f006002d002e5f0260122fd17441d80aa01600a3b816e0af054823bb81c80be05782a411c084e405f02bc152084aa802f00780135017c0b7050027c109000708350192099fe07c838413c099d5e0fe03881bc0c97004001c40ca0500186682f816e0b0057c001f20f407803601900b80544001fe0f906a02ec15fd58e2e0ea07301c40dffe0f907203781a80afe405f02bc1540a60427202f815e0aa053027ee008003e81c40d0030016c001f40e203e01d80bc05a011fe06b02680ec05a0240065d0050807003174814201e00e0062e8028403c018e106f035819209d04ceae0260122e008003f81c40d8030008f802780e004c024007afc08003f81f40dc05b01f5c40ec071033812404dac0cba04c0245b82bc1540a9,0xfba0fa20f7d0f650f1b0f030ed10eac0e870e620e3d0e180dd90d590cbf0c660c340bde0b7c0b570b3f0b270b0f0af70abb0a7e0a2709f509ac0962093008d9088f086a081e07e2078c0750071e06d50698065c061d05d30597053304e9049d0454040b03c2036b030802b302810242021001c701a2014b010200ab0061002f0000) else (0x6b10bf035010007f03e81900a803e8002b41320918002f81780af054f0828403c0180086b12aa047810805401f00dc04001f0024b80ce03e01800bc05200eee07083401940c6057827f841ac09d04a02323c07f01d807c03a011ba03f81f40e203b016807c035ac0cba07f03e81e40dc03b01bde02680f807603000f8074023780ba050027813a085fa05f02f01760aa04d7f83f41e80ec06dc001fe0fd072035017dec0be05c02dc1640a6cbe005d840d4ff05f02c015e0aa048ff839015e0a90488212680175819741cbda8d5e55409701c80c803e01d80c005e004f706b8280132094b802000f207102480c005f0007e83941b80bcad0548298111a80be050027c132084b605802b8152085e406a02c01520a0048fe836c17609d04cff83841b00d005065e05f82dc0740360174700aa03b010007c03b97c0b4056cbe055f007281c0098048ff07d03d81c80d405f72035013a09a04c82581090007f82f016e0b0d0058028012208cfa07903b01c40dc06802680e3ab1c0cd6065d0b802000e206e01800b7581974aa81100180080022008b801f40f207101680a79f84041c207e03e65f0660322b01500a5d5056028013a090ff07082bc123d00b705782a41490005e02e007e021f807083781b60d00668320131c20d504fc001c20d50507d02680c005a02000e804401da00910470230111b00c805402801320940480212000bc05802641239a09d04d0267811abc0be05400fff83f416e0a0cbe085,0x10f31080105010130fd70f570f000eaa0e6e0e240dc10d5b0cf90cb00c670c2b0be10b980b800b680b1f0ad60ac20a9d0a1009d4097d0940091108c8088c0843080707cb077f0735071006f806bc0673061d05e005a4054204c2045c041203d303ae038c0350032102e502a80245022301f30191015500f200b50086004700180000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0xe505c02c0152088d5c0be05782a7b585e0202079034016006fdac20207e03e7f03c01980c803f01c3c01c00cc06401c00c1780b80500274132091042ea82f017009d04c82476819209d04c8247f01f00bc05c02c810bc80d40688244109760b705800871b17441620a801700975805c01980c804001e40e206e01800b7fc1c20d5048cb80dc03e01800bc0520079701b807c03001780a8023dc0e405782a413e08e04265d0728156000fd07d0394179ca0bc05c02c015a0a9f00700330120051cba0f003801a80cd5c085026012005d9741fc0fc07803800c003e01865d07001a80cc060e7c06a0334001c40d803e01800bc04c011bf00b101600a38119740b4056b802000e20650185d006a02f814008400f0072000ff07d03b81a80becd05802a4140091d804e826412d9741e0051008dfa2e882c40580288003fc1c80de06a031c17dc58d6065dff07583901ae0bb05bf282f01700b204a5c00f2071037013406002dfa06e03580ec06e030017803ac415e0a5ee06a034017c0a004f82135819741600a004c8246fc08003f81e40bc037017d5404001f40f207103701340520110045f810007f038815c07c037e806c0340192099043f7035c1a00ca05c02801320940475c00f207103701b009a030d5c17004001e40e206e02800c005b7e03f81e40e205e01f00dee0080038819c092030fe07803800de060e106482a413a099fd07082e01600a0e105f027c12c08e8002f01700af05065f03881467406b01d80dc03e01dcbe17003f81f40e20500187e83e41a20c9,0x11bc1180114e10f510c3107a10310fdb0f920f560f0d0ed10ea20e560dd60da70d500cf90ca30c7e0c410bf80bbc0b7d0b410adb0a9c0a770a1409e209b00973091a08d008940865083307f4079d0778072f06f3069c063a061805c20576051f049f044803ff038f033802c5026e022401e801ac0170013400f700d20088002f0000) else (0x6603201740b604f01fc07f3a03f816c07803b01b807ec0140091042db828013e0990475d005b823803c018de04f826812c08eb705782a411d0007e83841bc099048c001f20e40708350140084d104881c00c17401a80be0420078031980c80548264123fa0e106a0334133fa0e40708350140084af054027c1220848003fc1c80d405df6b06f835017007c03c7f83e41c80e106a02bff81f20f407403981c20b6f90728384133780b8048820407fdc0eb06f03581a00c8047022ffc1c20dc06a034014155002e00a004d5400f803c009c80d406802c0140099048f203501a00b0050026412208ed406802a413e091b705802bc152085d405d82dc14009d04cea02ec16e09d04cea02dc14009f04251007f0837c13fac0cba1000708266000ff072035016fab8aa811001680a4040011ba40a10480078030010ff07e83781779741aa09f03065d0428196f8140081018ef028d8028012208fff07383901b60d405d82df5015e09f04e8213501760a004f8213e81780bb05b8268075a80be050027c134084db050027412808cf4077039017c0bc05c02c015e0940470213f01f00e406a03301900bc05c02cb5c1700a004c8217901c20d406882139016e0b00578213741b409d04c82232e8330190065cba170066032010007903881b8061ac01980c8002eb032e82f814009f04ece807c03c01d80c805401ad5e0fe02f815003fac40fe05f02a76b07f03f01f008003700ec06e01a,0x10a3104d0ff60fc70f8b0f4c0f100ee10e970e400e110dc50d890d4d0d040cc80c8b0c3f0bf60ba00b710b350ad20a890a570a2509cf096c093008f408ab086f0833081f07fd07be0781072806dc06ad067b06560627061305e4058e0552051604cd0484044803be034e031202d6029a025e022c01b90187013b00e400a500730000)) else (if page < 24 then (0x1b00c805b82a014009904a0243541520a004c8247941600a904c8246bc1520a004c82472e83c00de02fd6065d070833016e09d04ce5d06603200d4066f007001c00d40660306af0b803f81e008003f01b00a0030ff07e83901c20d405f7f83f41c2099048ff83841aa0a00084001fc0fa07902c00f8076037cba55409701b807c03701800bc05a00eb8050027c13409904b023b541700a004c825b841920b704e82671a02d815c0a803700f8070030012007c0119741c005f00fe5d0b803e01aa08003881b80619742fc0fe07e03c01c808003801b807d9742fc0fc07c03501980c804001fc0dc03ed6065d0b803f01f008003881b8061dacd6065d0b803f01f008003881b8061ac0cba0e105b82bc14009d04cf2032c1740b005782b0152084e405f02bc1520910424001c80e106a0274132084d6065d070827c13a0990425e025008003c812407a030014f0033019006002ae5d06603200abf00cc0640260072029f006603200a2011d5c0cc06468033415e0990488213901a80cd06582f816e08401b5d005d823803c01cff07e838017609e04e76b06a02f817609c03f01f3e0120078017803e7413208f0427082d813c099042d7821407f8d8aa80ae04f003c009e00cc06401c00cbdc0e405782a413e084ed66b032e84001f20ef03e01e3b583fc1dc0e406f035017c07cfe070033019007e0306b00728157f41f20e5070ea8217fc1fa0f007202bc1090007f83e41ca0b7fd07082f8133fa0f90750362aa01b80bc03e01800bc04001f0070034013740134099016804401bfe0fd07083501980bc04efe83841bc0d406602f013bca0c805802a41300900424001fa0f40730370179da8cba07f03d81980c8056,0x1379131612da129e1262123011d71198114f10dc10931057101b0fb80f380ee20ea60e6a0ddd0dab0d450cc50c380bc50b450adf0a7c0a3309dc0983091f08e308b10868082c080707be075b071c06d3067a063e060f05d305b10565052904e0047a041403cb03a603770362031902dc02ad027e01f101a5014f00f900a300590000) else (0x80038417c0af048c001fe0fa06a02f815ffa0f907202ec16e0af04200ebf41c20de06a02f013b000708334133ac0cba0e105b82bc13a099e040e002f807fb519742e00fc07c03c0100030d6008502880465c07101f00c005e0260075f025808003e81e409a03001680a72416e0b0057ea82e01500a004c8243f41f20d5d6065d08003fc1fa0bebe05e02ec16e0aa04d76b0b803f01f007101680a6aa04b80dc03e01780b40520048003e41c209f04ceb032e84001c209f04ce5d2aa047810a03e010007c03bc08d5e11e02a00f807602000f807401dda8d5e65d0b802000e206e028013006002dd5e0fe07002b80be0540177282e016c0b005702a7ab1c0ccba170066032010007d0388190061abc2e00fe066032010007e03880c005b7c0b705802bc1537004001f40e206e02680c35785f81c80e004001fc0fa064030015007dd00e046af0bf03c010007f032015007c03bd6217e06a02000fe079032015007db0c1fc0e002f807f2e83f80be01fd5e17e07002000fe07903201800bc03e01bf282dc15e0a9048f2035015e0a905002478417c09f04c8238109a80bb057828013e099ee07202ec1600af0470213e41c80be05d82dc15e0a604275638185c01c807d03c81c40d40660187e83841a80c904cf803800a2011d5e0fe07002700be05400e6af32e85f81c80e004001fc0f2064030015007c03b8003f41ca0e005e02732e85c01c00800388180060029cba0cc0640016000e10680274133e00cc06401fc0e005fd860fe078038013c07002fff03c00de02ff007001bc0c002fd6065d070832013a0990435b82bc1520918003881b809a030016809003b974aa811e04280f804001f00e80132e85c010a08003c81c40dc030e406f037419a0c605782132e955025c0e003701900c003e01800bc05a00ee106a032413e09c04c0247941780b80590270131980b8054826412208e,0x1588154b1501149e1455142513cc139a1334130212ab123a120b11c211a01154110b10b2104c100f0fc30f5d0edd0e500df70dae0d210ca10c650c0e0b810af40a810a420a100983094708fe08b5086c081607b3073306f706c8066f05c8057e051804e604a90460040703d8039c0343031402b1023e01d8018200e8009200490000))) else (if page < 27 then (if page < 26 then (0x2000ff0708360132091eac70332e95501c80d504001c40a002d010007c023ac4cbe55407202000e20300168080023960ac04e0234109abcaa811e08e03800a803e01d80b404001f00ee5f0bf02000fe03b00fe5f07e83e41c20c7054e5f0708350160099048eb132e83f01f00d503880c005a01d008eb12e804001fe0f9070835013c07d038814006002d00e804758997c2000f8070835014009f03880c005a01dd6265f08003841a80a004001e40e203e01800b403bc20d405f027c132084d6265f0be05e025808003e81e40e206402a00c005a01dcbe10007e83e41c80e106f034016e08ee0665d04001fc0fa07103701b00d205c02a80f807803000ef5638199742e00e504001f40e206401876b07e03e00e206802a80c005a01deac70332f83901bc0d005802bc1580a904201e40e20690327563969a242e00fd07c83841bc07103701a00a0030016eb104001fc0f207603881a00b003e01800b6000fe07d03c81c40d605e01f00b75885f02f014e06a02000fe07d03c81b80bc05702a014009200e8003901c20d404f82641090007f03e81d80e806e028013407c02d00e80322004901800a403a0110076b032e844410007d03c80c005a029008df82aa04401580a80280080023d00e0465d2aa02000fe07d03201780a805001f008003e00eee07203841a80d005d8274132084ba00d505d82dc132090042008403e011d6255406a02000fe07d032015007c02000f80740095500a003b01b80c005a0290100044009ac4aa811e03f80f806e02000f8074023f00e006a03341760a90500274132084e407083741a80a90500274132084eac72d32f95502f814e07083501a00bb05b828013208404001f40e806e02f012002200e8003901c20de06a0280132084fc07083501920be05e02ec16e0a004e0264109fc0f807203781a80d006682f81700b705902bc109f409a02d014808002200ecba55407001b80c003e01780b4040011cba17e07e021010007f03c81b80c805e01f6a02f815e0a004f826ba01c08d5e17e06a02000fe079032015007d9742e00f807282000e2030cbc6362fc839413a09901d00da000fd070836c17c0bc05d826bb51974aa8080038814006002d0100047581974aa811001800b4040011aa811e02f00ec06e02000f8012bf04780bc03e01d80dc04001f0088012e008003c81c40ce0500186b10b802000f207102800c005bf00e005c0280132085d405f027c13a0990427703841600af04f82138415e09f04c8212e8023c10801c00c55408f01fc07c037010007c03a01100276a35785f810007f032015007c03bcba0850260123941c00600260123fc1fa0ee070837817c0b7,0x1e3a1df01d491cc91c8d1bf31ba71b5b1b0f1a8f19ce1934188d184417901710164f15cf155c149b13e7135a12ea121c11c5112e10d710570ff10f300ec00e400d990d190c990c1c0bac0a900a2c099508f1089c081c078f074606b9066005fa0596051604b0044a03ca0373030d02c4027b023201f601b7013700c4009200560000) else (0xff07082dc1600a0bf20fd070835013202ed6208003f81f40f20710370140078030014eb032e9740aa80fc07c027810007103700c003a011e106a82dc15a09904855405d01b80a003e01d80dc05e02900e80475416c0a004f0267811ac0cba5d02aa03f813c06e02800f806001d008803bb585f81fc0fc07c021010006e017807f5815501fc0f807803841a8099038014406002f010007c023d58e0665d2aa04001c20d404c82000f207103200f806e030017803bfc1c20bc05c027f5016e0a004f82675784041c00ba05b01fc0dc06403001780a803e01d80dc03e01dd6065d0580264123ac0bf20e104f826405d7442020e4058821005c02c0145f907f83841a809904880bb8413e0980428060021ac4ba20f007082e816c09f04c82100fe07101b80bc058028f9070827c133c00d504c82440c0028bf40e104f026405801e0085fa070835014009904880b0051c20ad04c8247841aa09904880b0051fe0e105002640580280085f807080b0030010fd0708378132091cba55406a828013208003c81c405e029aa812e08f01c40bc03e01800bc04001f00880380095500e205e02800f805e02000f804401c0080026a03341520a004f82741320848003fc1f20e406a02fb981c80de06803281900af054828013a09904257e2aa03e419a0bb05c028013a09904200132e85e01fc08003c81c40b405802480df701b009a03001780b404201f006002e000e206c02800dc06002f013007e000e204d01d80bc05a01dcba55407002000f207103701800bc05002480c005202400700135783e010007102680b405201dd5e0f804001c40a004d01e00b4052011cba0e004001e40e206e03381800a004901800a4049abc1c00d0050024411c08003c81c40dc06002800f006e03001680a6000fe07903a01b80d003e01b807f4014009104702000f207103600f006002d014eaf07c02000e204d01e00c005a02900eeaf07c02000e204d01e00c005a02900e8032000fe07c832418e0b6fd07c83501760b704ff0232e955022206e02f014007c02000f804401ddc0e4070835015a09d04c8213f01f20e006a02f01500a004e826412008c0427f83ac17c0bb05b82b72f85f810007f01d80bfb583fc1fa0f907203781a80c9056f5638185c01c808003e81e40e205001870827c122085d6265f07703841a00a004f821010007f03c01c4061c0c1c808003f81c80e206402f014005e01f008f703901c20d4056828013a09904275638185c01fe0e4070835017c0710370140061ac4cbe17007083781a00a004001fc0e2030,0x1d0c1cd01c841bf71b501b071a7a1a3e198a190a1849176e173216f6162815e9159d153714de149513d413a5135c1303129d126e122511cf1190115410d4102d0f930f300ee60e4f0dc20d420cc60c560c000b320acc0a4c09a508ca085a07c3074306b6066c062305890526048f044603fa0387030702d8023101970127008d0000)) else (if page < 28 then (0xaa80f0072038415009e04c024407c03001780b403a018ff07203841a809c048823aaa03c01c80e106802ec16c0a8050027813003e01800bc05a01d00c55407f03c01c80e105b02a014009e04c021007c03001780b403a018ff07203841a80bbff07203841a80b7e407083501760b70520280138098cba55407803841aa0a004f00f806002f016ea02ec13e09904765c2aa02e816c0a803700f806002f0168077fc1c80e006a027c13206000c0042aa03801aa0b6050026412206e03000f806002fcba55407f03e01e00d404280f806e030017f082c413e09c04c8247e41760a40500278132085aa812e07001b80c003e01800bc05a029007554070035414809e04e026412206e03000f807803001780b7581974aa812c03881b807c03001780b405201dcba554078038010006001f00c005e02dcba0fc07c03c01ca0ac054027807c030017ff8384176099cba0fe07c03c01a80ac054027810a03e01800bf2e95501fc08003700f806e03001780a404c00fcbe554078039010006e01f00c005e02dcba10107f03f01f00f0070828012208e03880f807803b01800b4053fc0f407203841a80be05e02ec16e0ae05602a01380990488213b583f01f00d0050024411c08003880f006002d014f3f08083f81f00e1050024411c07e03880f006002d014e5d09783f81f80f80780210100030017807ffc1c80e104f02640215501e006001600740318d8bf20e105e02c006c02ed6265f2aa035007c03000f8074023c00a004f82600c003f0178063f813c09801f80dc05e018ff07082c013fac42fc0fe07c03500e206402a00fb2f17e41c20be05e027c074036fe06a028013e09803f00e8031fc0d4050027c13003f01d80bc031fc09e04c00fc07602f00c63507f83901c209f01d7f838416c09f04c00d80315501fe0e407082a013c09803881b80a00300178074030011ff072038413003a01b00623c0fe070018007c03b00f80740235500fe07903901c40dc06402f01500a003e01d80c0053974aa80ff07002b813c071030014006002e01000740238d01fc0e006a02f817809f04c81c40c005001780472e83c01c009f04c81c40c002f01600478185c01f80f807001c40dc06002800c0053d58e066b032e85c00fe07d03881b80a0030fd07c82f81700b0cba55407f83800e206e030014005e02000e8047581974aa8110018008003a01100765d2aa03fc1c00be03881b80c0050018008003a011cba17007f03e01c007103701800a0030017eb032e95502e206e02f014006002f01000740239741fc071037e5d07f838413e099038814006002ce406f034017c0b605802bc109dacd6065d07f03f01f006e01d80defc83fc1c20d4058026410802ebf20d505b82c010802e,0x1efc1e481df21d171c3c1c001bc41b541ac71a8b19fe198e18f41867181e17c8173b167a15e0156014d314a4140a137012f01215114a10a30fef0f620f190ecd0e740e010d9e0d480d190ca60c400bdd0b6d0b170acb0a7509b4095e08ed0839078506de065e05d105440508046e03fb035402c7022d01fb0188012500b2004c0000) else (0x35885fc2020f807203501a00b005002640e206e02800c005e02d007e5d2aa03c01c80e105d82c013c09903700f806002f0168042aa03f81e00e106a82c013c09903700f806002f0168042aa03c016206001f00bc03a018c680f007003501760b804f82640c002f008e5c2aa04b81a80a004f81b807c03701800bc05a011ba00e006a82e013e09903701800a003e01800bc05a0120088032aa03c01c00a904f018007c03001780b403a011cb8554078038017009e03000f806002f01680740239741e00e407003501760a904c82040e206001f00c32e15501740b603701900a003e01800bc05a01d008e5d2aa03f81f00f007280f806002f016803aaa03c01ca0e105c027813203e01800bc05a01d008f803940de02ff907082ec13f55025c11e07f03c017409e04c00f80740300178080030011aa80f007203841700a004f026010803e01800bc05a01d00c0046aa03c01c80e105d028013003e01d00c005e02d00c4b81a80bb05c02dc0dc03e01800bc023974aa80f0070835413c03e01800bc05a01100655407803901c20d906b035013e09904281b807c03001780b403a016008eaf0b803f010007103701980a0030016e5d2aa03e01e00e4070835013e08501f00c005e02d008f203841a80b104f826410955025c0fe07e03e010808003700f806e03001780b404001f008e5d09783f81f80f8078039010006e02800f806002dcbe0e105002040e35501e00e5054026007c03001780b403a018,0x10da0fff0f3e0e8a0e240d970cf00c220b880ae10a3a09930906085f083008010740067205cb054d04b303cb034b02970241017300cc008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1820 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6221 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000020100001000110000000100010200000000024000000100000001a00000008000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6222 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6222 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6222 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6222 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6222 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6222 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6222 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6222 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6222 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6222 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6222 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6222 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6222 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6222 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6222 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6222 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6222 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6222 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6222 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6222 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6222 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6222 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6222 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6222 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6222 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6222 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6222 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6222 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 28, refAt (1792+i.val)<6222 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1820) : refAt i<6222 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6222, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1820) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6222, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1820
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36502b0c23240ac3038302b0c055c0ac3001b02b0c1584175f0be305d7c055400c50665840281996104a06658546819961426066586b3819961aae066586dc81996182e0665859e8199615720665870581996119e0665859181996196a0665827081996031a066586e8819961c0a066582008199600760ade80bac2dd402eb084f00bac054402eb01750332c17ac0ccb03c50332c0f240ccb03cd0332c2fdc0ccb0bdd0332c1994175f08ff05d7c2e141c01066580a881996109e066582f581996078a066581e481996079a066585fb8199617ba06658004819961c220665855c81996175e066580ad819960cca0be5823b82f96004e0be5802682f9617ca0c0d86d3830361c320c0d86068334610820e128606c17ac181b03c50606c0f24181b03cd0606c213c181b04090606c0854181b023f0606c0f3c181b0c3d0606c29741a850bdd82f582f76078a0bdd81e482f76079a0bdd80ac82f7602920bdd850082f7613da0bdd859782f76079e0bdd821382f760a7a0bdd81e582f760a2e0bdd81e382f7600a20bdd82be82f760c060c0c85d7c0024175f05eb05d7c0f14175f03c905d7c0f34175f0e1105d7c2fdc175f0ab905d7c385c175f0b1505d7c1fec175f084105d7c37e4175f0dfb05d7c36a4175f0e1505d7c08fc175f0d750114405d60012017580b3805d602ca017580ac805d6104a0175841b805d6151a017580ba82ebe079a0baf81e482ebe078a0baf82f482ebe00560baf836482ebe0fea0baf86eb82ebe105a0baf83f182ebe182e0baf84d782ebe0fee0baf80c682ebe17560baf827082ebe1c0e0baf807482ebe009a0baf86b782ebe12fa0baf84ed82ebe109a067c80bac05d4175f083705d7c2094175f0a8d05d7c387c175f016505d7c2ebc17bb096705eec225417bb080105eec2eac17bb092505eec35fc17bb012505eec177c1ba90baf85fb82ebe15720baf80ba82ebe127a0baf841282ebe1c3e0baf841b82ebe109e0baf800482ebe196a0baf80c682ebe11020baf840c82ebe1ba20baf870282ebe079e0baf856f82ebe17ca0baf801d82ebe175e0bdd82f482f76078a0bdd81e482f7608120bdd870981002175f084f05d7c00ac175f0c3d05d7c1efc175f0d1905d7c0384175f0d6f0288405d6106e01758412805d6109e01758004805d602ea0baf84ec82ebe10d60baf843482ebe10ce0baf843b82ebe1be20baf850882ebe17c20baf822182ebe177a0baf81e682ebe10320baf80aa82ebe02960baf81e482ebe09160baf81e282ebe004e0baf82f482ebe00560baf8582825ea16eb016705bac056416eb0bdd05bac201416eb0a1305bac2ebc16eb0d5b05bac2d0416eb0b750668c380419a307fb062742dd6100a0b75850982dd61ab60b75859182dd61b720b7585b282dd61c2a0b7581c582dd603360b7580d082dd61252019e81c5c284c07170b1501c5c201407170b2301c5c24fc07170b3d01c5c290c0717044701c5c3014071706ab01c5c10b40717086d01c5c2dd40717038b0668c274419a30a15025642ebe1b720baf860b82ebe14260baf840282ebe02ce0baf841282ebe1aae0baf86b382ebe175e0cd1847f8334612020cd1845d83346189e0cd18591833461bda0cd1871083346183e09b485d7c2014175f0a1305d7c359c175f0b3f05d7c17b4175f043105d7c0f14175f03c905d7c0f34119f08050467c2094119f0a8d0467c355c119f0db90467c305c119f0a130467c233c175f0de705d7c2f94175f0cd105d7c03a4175f00b505d7c032c175f018d05d7c2f5c175f0c7105d7c2f4c175f0ac305d7c36dc175f03df05d7c0f84175f087b032742cfe14260b3f840282cfe10660b4c8467c355c119f0a130467c36e4119f08050467c2cfc119f09b50467c0524119f08cf05d7c2344175f09ef05d7c2c54175f042705d7c1774175f054505d7c2d34175f051105d7c36dc175f0baf06ecc0f7c1bb300ed03b042f7617ba0dd985fb83766182e0dd9870e83766079a0dd986e28376607920dd981e2817aa17bb016705eec056417bb087d05eec17ac17bb03c505eec0f2417bb03cd05eec2f741bb30dff06ecc37641c6708ff0719c24041c6708bb0719c22f41c6708970719c38041c670a530719c128c1c6707fb0719c313c1c6704270719c15141c670a8d0719c35fc1c6708f90719c14441c6703dd0719c10a41c67092901ef437fe02b60dff8417837fe14f20dff80ce837fe0afe0dff8450837fe0d2a0dff81e3837fe07960dff81e7837fe07a60dff84ff837fe146e0dff852e837fe07ae0dff8213837fe138a0dff828b837fe00a2056a86ecc21f41bb30bdd06ecc37641bff019b06ffc15fc1bff03c706ffc0f2c1bff03cf06ffc380c1ba10dd98521837fa17bb05eb05eec0f1417bb03c905eec0f3417bb086705eec21dc17bb0df105eec20bc1391087d80b3821f6104a087d841b821f610fa0bdd847f82f7612020bdd85ac82f7614aa0bdd81e682f7607920bdd81e282f760bda0bdd82f482f7610660bdd851682f7616d20bdd859482f7611420bdd80a782f7609ce0bdd822382f7606b60bdd832982f7602960bdd827182f760fea0bdd841682f760fee0bdd827082f7606e20bdc852ac240414ab08ff052ac2a3414ab0167052ac059414ab0dd9052ac307c14ab0c4f052ac26d414ab0d7f0710421f6106e087d86e2821f61c66087d843e82956079a0a5581e482956078a0a5582f68295610660b4c843ec371410fb0e33043ec26bc10fb0825043ec059410fb087d052ac259c14ab0895052ac200414ab05df06ea421f61b8a087d8719821f610fa0a55871a82956127a0a5584d782956104a0a55841b82956151a0a55858a82956196a0a5585a682956031a0a5582f6829561ba20a5581e282956079e0a5581e48295607960a55820082956078e0a55801d829560b020a5586e3811e210fb093d043ec26bc10fb0837043ec2cfc10fb08a1043ec26d410fb0149043ec295410fb087d071bc233c1c6f08d1071bc27bc1c6f0b15071bc32d41c6f0989071bc38dc1b6d) (ReplayFast.packedGroup 3 0x24183c1809060b9202418365809060842024185a88090606a20241803180906047e02418052809020ac30db902b0c305c0ac30a1302b0c20140ac3084f02b0c059c0ac3082502b0c355c0ac30d6702b0c15840b1f08bb02c7c38840b1f0c4f02c7c2c8c1bd905618402815861426056186b381586104a056186dc81586182e0561842781586001205618292815860cca056181e68158609c2056187168158600aa056180338158600e6056182b08163e124a058f84aa8163e162e058f80aa8383a0ac30d6702b0c0f340ac304e102b0c20940ac3016702b0c0ddc0ac3016502b0c24fc0ac30b2302b0c138c0ac305c102b0c16a40ac3066702b0c1b2c0ac3073b02b0c0d740ac3058f02b0c17dc0ac3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4270120c1514048308830120c386c048305110120c2a3404830e150120c0f7c0483092901ee400ee0bd6003b81e2800ee0792003b81e6800ee1572003b8509800ee100a003b8427800ee0012003b85a0800ee1646003b85b2800ee1c2a003b801d809060b520241856f8090606ca024181b0809061196024180268090600aa024180338090600e6) (ReplayFast.packedGroup 1 0x770b75001dc05d400770561001dc17ac007703c5001dc0f24007703cd001dc36e400770c17001dc284c00770805001dc00ec048309ed0120c382c0483))))
def a0 : List (Nat × Nat) := [(29,0x15501e00e407082c007c03001780b403a018), (186,0x15501e00e1058027807c03001780b403a018), (453,0x72038416009f04e0260122084), (688,0x2aa03c01c20b004f826407c03001780b403a011), (1086,0x2aa03c01c20b004f02640dc03e01800bc05a010), (1127,0x65d2aa03c01c80e1058027c13203e01b80c005e02d), (1322,0xcba55407c03c01ca0e105c02c014009e01f00c005e02d), (1439,0x1c80e1058027c132091), (1466,0x15501e00e105800f806002f0168074030010), (1518,0x55404f026012008503700f806002f016807403000e), (1791,0x554070835014209803700f806002f0168074030010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b70075c37340581004f848a8013e0ffa004f841b8013e127a004f865a8013e1122004f80c68013e02da004f85c88013e1b8a004f84d78013e0942004f81e88013e07aa004f820b8013e0a46004f80b38013e06ee004f80b28013e02b2004f8027803ae0a2200eb8638803ae084e00eb8058803ae016600eb81eb803ae07a600eb81e7803ae079600eb8075809061b9a024180e9809060bd2024183d6809060e0e024183908260a03a7008700e9c020403a70dc90174403ae079e00eb81e5803ae0ffa00eb8028803ae0bd200eb83d6803ae078a00eb86e4803ae079200eb803e8100200a300870028c01ec00a30dc901764013e122a004f841b8013e127a004f865a8013e031a004f858a8013e02da004f85c88013e135e004f82508013e02ce004f80b28013e07be004f86e58013e010e004f80418013e00fa004f81538013e1b9a02a8801dc20dc007709f7001dc2844007709eb001dc2fa4007703cf001dc063400770881001dc109c00770545001dc0f2c00770511001dc0f7c007703e1001dc021c00770d4503d64006e1b86001b87188006e0076001b800d8013e00b6004f802b8013e00b2004f80fd8013e04a6004f86aa8013e05de004f84138013e17f60a42800dc370c00370e31000dc00ec0037052f000dc0f5c003703d3000dc0f3c003703cb000dc0f1c00370c15000dc059c00370377000dc059400370159000dc013c00370151000dc213c00370c29000dc0144003705eb000dc094c003703c5000dc0f24003703cd000dc32b4003709eb000dc27b4003709f1000dc301c0037015b000dc180c00370b41000dc2c8c0037004d000dc015400370073000dc1d4400370247000dc17240037001b0075c1e9c01d7051b04c1401461852005184278014600120051860a801460a4a005184128014600a200eb8406803ae01d601d381e68074e079201d381e28074e1c5601d386b38074e1c5e01d382718074e1c4601d38464816a201d7080d0075c209401d7052f0075c376c01d709eb0075c27b401d7018d0075c291c01d707e30075c206c01d7088d056740146109e0051860a801460a5e00518713801461c52005186568014613e2005186038014600560051802a801460556005186ee80b32009f0dc30027c38c4009f003b0027c3054009f052f0027c013c00a305eb0028c066400a302530028c0f1400a303c90028c0f3400a303d10028c27ac00a309ed0028c27cc00a309f10028c27bc00a30a530028c0f5400a30aeb0028c26d400a30c070028c014401d700550075c377401d702270075c2d2401d70a430075c087401d7015b0075c2f6c01d704830075c120401d700190075c005401d705150075c00440841004f86e18013e1c62004f801d8013e182a004f82978013e02ce004f84128013e009e00eb80758074e03a60241845f80906117602418529809061ace0241859180906189e0dec80e9c305403a701d30120c0f34048303c90120c0f14048305ed0120c2ca404830b7b0120c2de404830de90120c2bac169901d384128074e1bb601d385988074e031a01d386f58074e0fc601d3844682b3a009f0dc30027c38c4009f003b0027c14bc009f03d70027c0f4c009f03cf0027c0f2c009f03c70027c3054009f015b0027c209c009f0b350027c17b4009f01fb0027c2284009f03c50027c0f24009f03cd0027c0f44009f0ddb0027c27ac009f09f30027c27c4009f0a530027c301c009f03d50027c013c03a7005100e9c015403a70cf700e9c377403a701ed00e9c389403a100eb860a803ae0a5e00eb80b2803ae02b200eb80758074e02f601d3847f8074e13a601d384808074e117601d385298074e082e01d3831a8074e161601d3857a8074e079a01d381ff8074e0d2a01d384da8074e079201d3828b8074e078a01d3802a8074e0bda01d385948074e17f601d383538074e09ce01d380a68074e0e4201d382108074e190601d380178074e013601d3800181bc201d70c150075c0ddc01d701590075c03ac03a703cd00e9c0f2403a703c500e9c17b403a70b7b00e9c05d403a70aeb05a6405d602ca017586ef805d617fa0a1e8075c209401d7052f0075c0f5c01d703d30075c305401d701670075c0ddc01d701650075c376c01d709eb0075c27c401d709ef0075c358c01d7018d0075c26d401d705ed0075c070c01d707e30075c301c01d707f50075c223401d700730075c07b401d70acf0075c005c01d70b3903a8400ee02ce003b80b2800ee007600eb802d803ae00ae00eb802c803ae0a8a00eb8102803ae104a00eb841b803ae02ea00eb80758074e151a01d386b38074e1b7201d386ab8074e182e01d380e98090610660241855280906145a0241859480906088e024185a480906029e024186f7809060296062280e9c151403a705ed00e9c081c03a701d30120c08240483020b0120c10c4048303c50120c2914048303c90120c2c8c048303cd0120c29ac03dd020582a2808160bd6020580cd808160452020581e280816105e020584198081616520205855e8081611ea020581e48081613c203cc8075c151401d700eb0102c294c040b03cd0102c0f24040b03c50102c139c040b0bfb02f6403ae106e00eb8412803ae1b8a00eb84d7803ae01d6020584b380816112a020584008081616f6020582ef8074a01d70dc50075c26bc01d70c170075c151401d701750075c24f401d708370075c209401d70a8d0075c0f5c01d703d30075c17f401d703d90075c2c5401d70cb50075c2d3401d7018d0075c17b401d701c50075c161401d702050075c081c01d701d30075c082401d7020b0075c0f1401d708a10075c227401d707630075c0f2401d700e30075c03ac048303cd0120c1694048303d10120c27cc048309ef0120c1004048303d50120c1fd40483082d0120c1fdc048304310120c19d4048307d50120c008409090175841b805d613d6017581e6805d60792017581e2805d609ce017583d2817b200770b75001dc054400770175001dc15840077003b0120c23fc048308bb0120c2e141c01) (ReplayFast.packedGroup 3 0xdc50075c26bc01d703d10075c0f5401d704170075c148c01d7016d0075c2e4401d709170075c32cc01d7039b0075c21b401d706510075c05c401d706150075c1cac01d701870075c03ac037f051100dfc109c037f03d700dfc27bc037f09f500dfc260c037f03d300dfc26d4037f03cf00dfc0f2c037f07ad00dfc021c037f07cb00dfc1624037f00a50330403ae07ba00eb81ef803ae07c200eb8052803ae071200eb8043803ae082600eb804b806fa009f08370027c24f4009f0cb50027c2244009f016d0027c2e44009f0dc50027c26bc009f04a10027c0f44009f03d50027c105c009f05230027c059c009f01650027c0564009f07fd0027c013c01d705870075c021c01d700830075c01f401d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d50075c105c01d705230075c2fdc01d701670075c0ddc01d701650075c056401d7004f0075c116c01d701f30075c071c01d704310075c03ac038b01c50120c021c0b0d01c780418071e010201c680f9c06fc03e701c700f9c01ec03e501bf8043806fe00fa01bc8075c24ac01d701610075c20dc01d7093d0075c32d401d708910075c063401d7) (ReplayFast.packedGroup 0 0x75c371401d7003b0075c0f4401d7))))
def a1 : List (Nat × Nat) := [(13,0x15501e006001f00bc03a018), (29,0x1974aa80f0070835416209e04c80fc05e010), (39,0x32e83c01c80e106a02c413c099048821007e03001780b403a010), (40,0x73f08083f81f00e105d02a014009104701c407e03c01800bc05a01f), (117,0x1974aa80f0072038416209e04c821007e03001780b403a010), (186,0x15501c00d5050027813809904881b80c003e01e00c005e02d), (223,0x2e813c09003f80fc05e010), (227,0x3f813c09001f80dc05e010), (233,0x73f08083f81f00e105b02a014009104701c407e03c01800bc05a01f), (249,0x3f817409e04800fc05e010), (258,0x78038416009803800a0030010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd783868035e13e600d781c48035e0a3600d784b58035e091600d780708035e01ae0331824c80cc6092e0331805e814aa065f05e90197c0f14065f03c90197c0f34065f02a90197c109c065f09830197c2f4c065f051b0197c02ac091502a9821b80aa60a2202a9831b80aa607ba02a981c48169a03f3061500fcc05b403f308e300fcc063403f3091700fcc305c03f30a5b00fcc2e4403f3084f00fcc002403f3037700fcc00ac03f3008700fcc0f7c03f3051100fcc109c03f301f90154c19f40553067f0154c1b140553032f0154c0d1c055303450154c35b4055309530154c2754055309230154c25fc055303890154c19b4055304fb0154c0f04055300890154c035c055303e90154c234c055308630154c12540553061f0154c0df407e901f98427807e6109a01f9823b807e6015601f9823d807e6014a01f981a4807e6149a033080c7c1444031f042700c7c00ac031f0c1700c7c2ae4031f0c3d00c7c363418e1004580b680116172200458427801160012004580b3801161032004586eb8011618ee004584d8801161442004585de80116008a018f82718063e0802018f831e8063e13c2018f81e48063e0ef2018f82708063e084e018f829e8063e0a8a018f81e28063e1bea018f85c98063e0a22018f82f48063e07ba018f83708063e0056018f866f8063e015604768022c2884008b03cf0022c2064008b00750022c0114031f007b00c7c17a4031f03c500c7c0f24031f040900c7c0f34031f0df500c7c2e4c031f0bf700c7c2784031f042700c7c1514031f043700c7c1444031f063700c7c0f74031f06e100c7c2c34031f00a500c7c02cc0899010f80b38043e02ca010f80a88043e08b6010f841b8043e104a010f84278043e13b2010f84358043e10d2010f84338043e10ee010f84328043e1422010f86b98043e0886010f85de8043e031a010f84408043e1032010f80a58043e021e018f82e48063e182e018f847c8063e0156018f80c7807e609c601f984f5807e617b2054480c7c01f4031f007b00c7c312c05ad00eb80b6803ae02ca00eb80ac803ae0d7a00eb80758063e05d2018f80c7807e6100a01f986dc807e6142601f986ad807e6136601f986d8807e6164601f986d9807e60106023880c7c07e4031f02a900c7c063c06a3008701a8c020406a3007b01a8c068406a3043101a8c065406a3081901a8c1fd4145d02a982f580aa6078a02a981e480aa602da02a9841780aa6107602a9840c80aa61b5e02a9812180aa6108202a9841680aa6073a02a983fa80aa60552035184fd8100205d3016d0174c0ba406a3080501a8c284c06a30d5b01a8c26cc06a3093f01a8c2c8c06a30b1f01a8c2a2c06a302ed01a8c10c406a3007500ca40bb6142602ed840280bb6164602ed849f80bb6167a02ed841980bb60ffa02ed860280bb60d5602ed850680bb6072602ed821c80bb6095a02ed84e88285205d301f90174c0ba405db057f0176c063c05db03c70176c021c05db00810176c01ec05db03cb0176c068405db0da70176c27ec079d02e982f580ba6078a02e981e480ba6084602e983fe80ba6143e02e9815480ba613f602e9845d80ba6117a02e981e780ba6094602e981e580ba6078e02e982f080ba6010202e9803d80ba6096602e9847c810020553082f0154c05b4055302a70154c36bc055302430154c37cc055302170154c021c0495024386dd8090e048602a9804380852054f08330153c20bc054f093d0153c2064054f090d0153c37f4054f0a3f0153c2464054f043f0153c2454054f08ab0363407e60bd601f981e2807e6079201f981e6807e6084601f984fb807e610ce01f9843b807e613d601f981e7807e6139201f98213807e6079601f98571807e60a2201f981e3807e607be01f980438178201d7016d0075c0ddc01d708250075c20dc01d700eb00fcc20b403f307f500fcc07d403f30a1300fcc359c03f307c100fcc339c03f303c500fcc280403f30d0b00fcc0f2403f3043100fcc01d4080101f5841b807d602da01f5841d807d6103201f58440807d6031a01f58412807d6105a01f583fa807d6073e01f585c8807d603e601f58419807d6165201f5838f807d60c2e01f58600807d6144201f585dd807d6079e01f5820b807d6079601f58291807d603ea01f984f0807e6084e01f982a2807e60a2201f98028807e61b9601f98201817a203eb081900fac220403eb03cd00fac138c03eb03c900fac01f403eb007b00fac139c03eb0dc9016b403ae106e00eb80b6803ae02b200eb8075807d6142601f586b3807d61bca01f583e0807d619ce01f58218807d6078a01f584b2807d612ce01f5845d807d6010601f5803a807d6079201f586d6807d603f201f58438807d201d7016d0075c2e4401d708370075c209401d701670075c0ddc01d701650075c056401d700eb0153c0f34054f03c90153c1de4054f04e10153c0f14054f05ed0153c17a4054f07fd0153c021c054f007b0153c139c054f04e30153c1fd4054f0dd70153c238c054f039b0153c26bc054f03df0153c2bb4054f09150153c0904054f09d30153c105c054f067d0153c37240a450241850f80906038a02418412809060fea024185c880906073602418576809061bae0241825083732038b086900e2c219411f100eb80b6803ae172200eb81bb803ae07a200eb80758071611fe01c584808071616b201c5852980716084e01c582a2807160a2201c583708071607ba01c581f080716194a01c5805280716071201c5805980716019a01c5806d807160f0a01c5820d8071609da01c583218071607ca01c58045807160e0a01c582c980716018601c581b2807160c9a0bf28075c00ec01d7016d0075c2e4401d708370075c209401d70dc50075c26bc01d700eb00e2c2804038b096500e2c259c038b0b1700e2c27b4038b0b2f00e2c0f3c038b0bc100e2c1374038b042700e2c14f4038b054500e2c0f2c038b051100e2c1b84038b03dd00e2c0f7c038b03e100e2c3134038b008700e2c02fc038b00cd00e2c1cb40f59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x159002ac24ac00ab039b002ac2bb400ab0651002ac32cc00ab0615002ac053400ab072b002ac061c00ab00d7002ac0ebc00ab03b1002ac240400ab04ab002ac2ef400ab03a3002ac153c00ab0411002ac058c00ab0a5f002ac057c00ab047f002ac013400ab005500fcc172403f3097d00fcc124403f3051b00fcc00ac03f3036d00fcc0b2403f305a701654035e0c2a00d780a68035e02da00d784718035e031a00d780228035e135e00d7860b8035e172200d784278035e001200d781bb8035e10da00d780b88035e03f200d782f48035e078a00d781e48035e079a00d781e88035e157200d781ea8035e082e00d782918035e065e00d782fe8035e0a8a00d782ba8035e0b0e00d7831c8035e0592) (ReplayFast.packedGroup 2 0x35e010e00d780408035e07be00d782708035e031e03cc802ac05b400ab08e3002ac063400ab07f5002ac245c00ab010f002ac011400ab09af002ac305c00ab0167002ac059400ab0151002ac116c00ab0b91002ac20dc00ab0825002ac213c00ab0009002ac0ddc00ab))))
def a2 : List (Nat × Nat) := [(34,0x7f83c01c20d404f026407e03001780b403a011), (42,0xaa80f007082ec16e0b104f026407e03001780b403a011), (107,0x55407f03f01f00f005b020007e030017807c03a011), (117,0xaa80f007080fc06002f0168074030010), (135,0x7803841aa0b104f026407e03001780b403a011), (226,0x6a82ec16e0a4), (250,0x3c01c20b004f026407e03c01800bc05a010), (288,0x7c03901c20be05d82dc15c0ac0540270132091), (289,0x3f816c09e04c00fc05e018), (339,0x7f83901c20d405f0270130091), (340,0x38183f01f009e04001e80e206e02800b403c011), (372,0x1c20b1056027013003f0178088030010), (374,0x1c20b1056027c13809b04c025c122084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb81e4803ae0ef200eb81e2803ae09c200eb82f6803ae038a00eb8413803ae17fa0a1e8022c05b4008b00450075c05a401d7005b0075c015c01d700590075c081401d708250075c20dc01d7082d0075c20ec01d707f50075c206401d700eb010ac082c042b007d00f7403ae02da00eb841b803ae107600eb840c803ae104a00eb8416803ae0fea00eb81cf803ae0a8a00eb8419803ae165200eb8552803ae0e3e00eb830b803ae09c600eb803e82bda008b016d0022c0594008b00eb0022c0544008b0045010ac17ac042b03c5010ac0f24042b02150110c201404430a130110c088404730db1011cc36cc04730083011cc092c04730401011cc08e404a30a0105a04092e1426024b84028092e0fea024b85918092e14020db48110c17ac044303c50110c0f24044301670110c36e40443045b0110c1fec04430d690110c1fd4044302170110c36ac044300750110c36b4044309fb02004085e1426021784028085e16820217845d837d2042b00eb010ac0114042b0159010ac051c042b0daf010ac0854042f024b010bc021c042d0215807580856008a021580ac80856028e021580c780856127a02158121808561082021582f580856078a021581e480856079a021585fb808561572021580048085606ee021583fa8085607360215860180856042a0221810f808860afa0221811080946078e025181e580946079e025181e9809461402025181eb80946162a02518213809460a22025181288098e07ba026384188098e0e6a0263850b8098e0f560cfa8128c0f4c04a303d70128c1fd404a308410128c0e6c04a30c030128c03cc04a300a50128c33ec04a305ad0128c056c04a3015d06f94085602ce021580b28085601d6021580a88085602da021580228085602b2021580a380856048602158420808560fea021584168085608b6021581cd808561806021580c780856127a021586dd808560bd6021581e2808560792021581e68085607a2021581ea8085617ee0215855c8085608460215838780856109e02158004808560056021580438085608ee021581308085607be02158055808560a220215833c80856193e0215821380856069a021580c68085613da0215855980856162a021580fc8085604ca0215839a8085604c602158556808560dde0215812880856030202158050808560b86021580a080faa03f30ab300fcc002403f3047700fcc02ac03f3079300fcc283c03f3059d00fcc16e403f3098300fcc024407f1018f82f58063e078a018f81e48063e079a018f84fb8063e13d6018f81e78063e084e018f81e58063e0a22018f81e38063e07be018f8043815f2028f05eb00a3c0f14028f03c900a3c051c031f00d700c7c27ec031f03cf00c7c1004031f03cb00c7c01ec031f03c702be4035e01ae018f840c8063e1672018f80be8063e042e018f803a8085202fb008100bec01ec1b4d0147806b8051e0bd6014781e28051e1bee014784fd8051e11760147845e8051e112e014781e78051e0946014781e58051e11f2014781e38051e081201478040815f201af09f7006bc22fc01af03cf006bc0f2c01af03c7006bc15f401af0081006bc01ec1b4d004580048011602a2004580b68011602ce004581bb8011602ca0045841280116106e004585c880116008a00d785098035e1aae00d786b38035e19ce00d784ac8035e140200d784b28035e12ce00d7844a8035e100200d7845d8035e124a00d7858b8035e082e00d785de8035e0d1a00d782918035e00aa00d7860b8035e021e00d7806b8051e021a014781ef8051e0c7e014782c48051e0a220147807b8051e014a014782138051e1896014784f68051e0166014783658138a021b01670086c01f4021b040102eb4035e142600d7859e8035e11d200d786f78035e021a00d780c68035e026600d7842d8035e08aa00d780c38035e028e00d7806b805f602fa068a8087c259c021f09650087c1514021f0af70087c27b4021f03cd02eb4035e0c8a00d787068035e0b5a00d780598035e06da00d784648035e089a00d782d38035e007a00d781ee8146200ab0b3d002ac36e400ab0819002ac243400ab045b002ac10fc00ab06b7002ac12bc00ab03b5022c4011602da004585c880116106e004584128011600120045802280156105a0055841d801560fea005584408015610320055806b80156182e005582f480156078a005581e480156079a0055855c80156031e0055816b8015600fa02c08022c05b4008b0b910022c0024008b010f0022c011400ab0c17002ac26bc00ab005500fcc035c03f305e900fcc0f1403f303c900fcc0f3403f303d100fcc2ae403f303d500fcc105c03f3052300fcc063c03f3058700fcc01f40581018f82f48063e078a018f81e48063e079a018f84d78063e02da018f85c88063e031e01f980c6807e60dc201f9859d807e60a22042680c7c17a4031f03c500c7c0f24031f037700c7c063c03f302c700fcc0b0c03f302c500fcc100403f304c100fcc1d7c03f303d300fcc28dc03f300b300fcc033403f300db00fcc339407ad018f82f48063e078a018f81e48063e079a018f81e88063e07aa018f803e8063e1a62018f81ef8063e05b6018f86298063e014a018f805981b2a01af002b006bc021c01af007b006bc0f7c01af0325006bc0c9c01af0323006bc138c01af00f7006bc2134193d0055808780156008a005584d78015602da005585c8801560012005581bb8015611c6005580c68015600aa00d7806b8063e0bd2018f81e28063e0792018f81e68063e1572018f80c7807e6057a01f9815b807e6057601f9815c807e6081201f98260807e60ebe01f981e7807e6016601f98066807e601b601f981e9807e6146e01f9867280f5a031f05e900c7c0f14031f03c900c7c0f34031f0ab900c7c213c031f037700c7c020c031f03df00c7c0b5c031f02d900c7c0b6c031f051100c7c31c4031f00a500c7c0e24031f042700c7c02ac031f00cd00c7c036c031f05d100c7c106c031f098300c7c1724031f008d00c7c20e41a6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb570102c0294040b08f10102c0aac040b060b0102c02640a8101ff83fa807fe104a01ff860a807fe02da01ff80b3807fe06ee01ff80ac807fe010201ff83b4807fe062a01ff818b807fe062601ff8218807fe014a01ff8006807fe0fda01ff8413807fe124201ff85ab807fe0be202e6808bc243c022f0159008bc2ecc022f07f5008bc245c022f0825008bc14bc022f0167008bc24ac022f039b008bc1c8c022f068d008bc0514022f054f008bc1cac022f04d1008bc12c4022f03b1008bc22b4022f0919008bc2bb4022f0615008bc0414022f0651008bc045c03ff06d700ffc14fc03ff087f00ffc2bac03ff05ed00ffc07ec03ff01c300ffc07fc040b01d10102c1f24078900eb84f5803ae079a) (ReplayFast.packedGroup 2 0x1d708250075c14bc01d703d70075c0f4c01d703cf0075c0f2c01d70c150075c05b401d701670075c059401d701590075c1fd401d70bb30075c03ac022f011700ffc07fc040b05e90102c070c040b02cd0102c0b4c040b02b50102c209c040b091b0102c2484040b))))
def a3 : List (Nat × Nat) := [(34,0x2aa03c01c203f01780b403a018), (42,0x7f83e01e00e407083641ac0be05c02d815c0ac052027c120088), (107,0xff072038417409e04c00fc05e018), (117,0x55407f83c01c00bb04f02640c003f01780b403a010), (134,0xcbc0ba05b01fc07e02f), (135,0x3f81e00b605702140e003f), (163,0x7f838413c09c04c00fc05e018), (190,0x7f83901c209801f80bc03e018), (199,0x3f81aa09e04c00fc05e018), (252,0x73f3961ac0cba0fe05f02dc1640a904081f40e206e02800d806002d010007402200e), (267,0x7f838416e09f), (293,0x17e41c20be05d827c074036)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4700ffc259403ff096700ffc15c403ff008305ce4050e101a014384358050e10ce0143843b8050e16620143837b8050e173a014381e68175a0003000100a1c00bc028702d500a1c01f4057d002f8043800be00f603208000c0514000308250000c14bc000303d70000c0f4c000303cf0000c30540003016d0000c059c000303770000c05940003002f0000c0544000300090000c30a4000301ff0000c17a4000302cd0000c0b54000303c50000c020c000303c90000c1024000303cd0000c0e6c000303d10000c294c000309f30000c0f54000309730000c105c000303f10000c0ffc000305110000c00040287018500a1c046c028703dd00a1c24cc028703bb00a1c365c0287045b00a1c1d1c028706e704f04046e0fea011b848b8046e01e6011b80528046e0982011b82d68046e0166011b81b68046e089a011b82d38046e02c6011b80c38046a0003052f0000c27bc000309ed0000c0e6c00030c290000c213c000301510000c1fd4000309170000c209400030c150000c05b4000301670000c363c000300ab0000c02ec00030d8d0000c172400030ae90000c285c0003045b0000c117c000306510000c1854000303c10000c1cac000303530000c0004028701430101c218c040709830101c236409ad01ff8614807fe109e01ff8004807fe0fea01ff848b807fe104a01ff860a807fe02da01ff80b3807fe02b201ff8015807fe010e01ff8040807fe0ed201ff823b807fe0d7601ff819e807fe063201ff819a807fe009201ff8055807fe086e01ff81cd807fe141e01ff8053807fe0e7201ff8226807fe153201ff81ff807fe068601ff80c6807fe02c601ff81a0807fe0a9e06e48017c1fd4005f08250017c14bc005f03d70017c0f4c005f03cf0017c0f2c005f0c150017c05b4005f01650017c07fc005f05e90017c0b34005f01c30017c0f14005f08270017c2484005f0b570017c0f24005f02ab0017c182c005f03cd0017c3084005f0c0f0017c27bc005f00b10017c02cc005f09830017c1cc4005f009b0017c1084005f002f0101c000c08a501ff83fa807fe104a01ff860a807fe02da01ff80b3807fe06ee01ff80ac807fe010e01ff83b4807fe040601ff819e807fe066a01ff8413807fe124201ff85ab807fe001a01ff8053807fe0fda01ff82f880bc2028b052f00a2c219c028b087700a2c27ac028b0b9d00a2c0f34028b008700a2c0f24028b03c502f44025e1b860097800d8025e008a0097860a8025e0a5e009780b68025e06ee0097804b805160bd6014581298051604aa014581e2805160d2a014581e480516079a014581e88051613d6014585298051613ea014581ea80516121e0145848c80516121a0145820b8051604ae014581ff805160a22014585cf80516014a0145807b805160712014582d880516019a0145806d805160ba20145820d80516092e014584c1805160e2e014580c3805160e0a014580c1828ca012f016d004bc2094012f009700a2c2034028b00eb00a2c01d4028b0a4700a2c22ec028b09190649401d6101a00758435801d610ce0075843b801d60dee00758215801d600ea056e8075c204401d7080d0075c209401d708e90075c277c01d7081306494025e182a009782978025e02da0097804b803ae001200eb8614803ae01d60145808b80516121e014580a2807fe0bd201ff8166807fe059e01ff815f807fe078a01ff834a807fe079201ff81e6807fe07a201ff8529807fe07aa01ff848c807fe121a01ff820b807fe05a201ff81ff807fe0a2201ff85cf807fe0b6201ff8052807fe016606ca80a2c30a4028b0c1500a2c00ac028b007b00a2c138c028b0d95018f403ae012e00eb8614803ae109e00eb8004803ae182a00eb8297803ae02da00eb80b3803ae02b200eb85d9803ae01d6014580a2807fe03fe0205816680816059e0205815a8081605a60205834a808160ef20205805280816079a020581e88081614a6020581ea808161232020585b080816082e0205816880816031a020581ff808160712020582d88081601660205806680816089a0205821a80816007a0acc80ffc30a403ff0c1500ffc00ac03ff008100ffc0c5403ff04e100ffc36540799014583fa80516122e014580048051602a2014584128051602ca0145849580516073601458391805160d1a014580a2807fe0a9e01ff8590807fe0e5601ff80b1807fe02ae01ff8258807fe076201ff848c807fe15da01ff830a807fe0ca201ff822d807fe15d201ff83d4811da01d70c290075c002401d701510075c14bc01d70b970075c219c01d708770075c27ac01d709370075c2bd401d703cd0075c029401d703c90075c1de401d703c50075c138401d705e90075c330c01d701c50075c11dc01d7015d0075c01240b41009784128025e182a009782978025e02da009781bb8025e02b2009780758025e022e009784878025e03fe009783688025e07a2009785298025e07aa0097848c8025e121a0097820b8025e0c6a009781ff8025e0d2a0097821b8025e0a22009782fe8025e0dd6009785cf8025e13ea0097807b8025e0712009782d88025e014a009780668025e01b6009782e88025e08360097824b8025e07de009784c18025e0e2e009780c38025e0ece0097804b8081601160205855f8081615f602b480ffc045c03ff052f00ffc0f5c03ff03d300ffc0f3c03ff03cb00ffc0ddc03ff01ff0102c17a4040b01c30102c0b34040b03c50102c209c040b03c90102c280c040b03cd0102c0b4c040b09ed0102c294c040b0d630102c0294040b09150102c2ce4040b0aeb0102c1eb4040b018d0102c348c11e101ff8412807fe0a5e01ff81eb807fe07a601ff80b6807fe02ce01ff81bb807fe02b201ff803d807fe0ed201ff80f6807fe085601ff8271807fe063e01ff8200807fe063a01ff847f807fe07a201ff86b1807fe079201ff859c807fe123201ff81ea807fe0ffa01ff80c6807fe1a4204e6808bc14bc022f0867008bc21dc022f09eb008bc10ac022f03cd008bc01ec022f03c9008bc0f140bd1) (ReplayFast.packedGroup 3 0x118011800460a16001180088195200030dc30000c006c000300450000c000400af0169002bc016c00af0057002cc0164012f01fb004bc094c012f0b6d004bc0bbc012f0827004bc3554012f0bfb05a6400061b860001800d80006008a000182978000607ae000181e980006079e000181e580006078e0001860a80006012e000180008050e0bd6014381298050e04b6014381e28050e010e014380418050e00fa014381e48050e043a0143811e8050e048e014381e68050e1b7a014381e88050e13d6014384f98050e13ea014380ad8050e100e0143859a8050e07aa014384b98050e1b1a014382608050e1b1e0143868d809620003016d0000c059c0003000100a1c20340287014300ffc359c03ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11850880046136200118510800461bae001181bb8004617220011841d800460f7a001181e68004608020011852980046183e001185e080046002e00118213800460a7a001184e280046169e001182888004607ba001181f0800460dc2001180528004607120011862680046015e001180598004601b6001182b580046090a0011824d800460836) (ReplayFast.packedGroup 0 0x4616b2001180bd8004610320011863b80046106e))))
def a4 : List (Nat × Nat) := [(0,0xaa80f003000bc03a018), (8,0xaa80ff072838417c09903880f806002e016807c03a010), (23,0x3f81c00ba03000fc05e01f), (58,0x70035417409f04c818007e02f), (117,0x1fe0e005f02ec13e099), (139,0x3801aa0ba04f018007e02f), (141,0x17c0bb05901fc0fa071037014007803001780b402200c), (162,0x3f81c00d504f018007e02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b004bc1514012f070d004bc161c012f067d004bc0f5c012f0b3b004bc27c4012f09ef004bc25bc012f03d3004bc20c4012f0b4f004bc0f3c012f009700a1c2224028708a500a1c2a94028705ed00a1c078c028703c500a1c1fe402870dc100a1c361403dd009782a28025e13e2009781e88025e07aa009783868025e082e009782918025e0b0e009784b78025e1676009784188025e14a6009780c68025e17ae009780788025e01de009780738025e01c60097833e8025e07ba009784f68025e162a0097831c8025e187a0097849e8025e02b20097804b8050e028601fb84db807ee03ee01fb85898361a03ef038900fbc151403ef03d700fbc0f4c03ef07bd00fbc1dac03ef040100fbc0dcc03ef06ed00fbc1dd415a5014381c48050e0a8a014384f98050e0bfa014381e88050e07aa014380f18050e05fa014386b18050e0ffa0143800b8050e0936014383b58050e090a0143826a8050e06e6049c804bc0f44012f03d5004bc19f4012f0545004bc2cec012f0831004bc0f74012f0a53004bc1284012f09ed004bc2c54012f018d004bc105c012f0523004bc18e4012f0587004bc24f4012f0825004bc1fd4012f082d004bc025c028709b700a1c21140287076b00a1c31ac028701f700a1c260c0287006d00a1c162c0861009784128025e0fea009784168025e07a2009781ea8025e0cfa009782a28025e1676009784188025e07ba009781c48025e07ae009781e98025e079e009780c68025e13da009785298025e082e009782918025e0b0e009780b28025e03c6009783fe8025e0ed6009786e68025e18d6009781b98025e09fa009784c18025e018204c6802dc004400b70d8b002dc016c012f009700a1c31dc028709b100a1c2cec02870b0f00a1c2f040287042700a1c36dc0287051100a1c03b4028707ab00a1c2c3407c1009786c58025e187a0097841b8025e031a009784188025e1112009784528025e00b2009785528025e07ae009785e98025e13de009782f68025e07a6009780578025e0172009785a78025e078a009781e78025e0792009782038025e1b82009784218025e0ff2009783428025e0802009783c18025e002e009782108025e001e0484802dc004400b70c3d002dc2e4400b7005b004bc2cec012f0427004bc0164012f06e102884016e1722005b80088016e1b16005b861e8016e07a2005b81ea8016e127a005b81bb8016e031a005b802c8016e07ae005b85298016e13da005b85e98016e13de005b81e98016e162a005b80578016e0162005b80598016e00b60097804b8050e11fa014384db8050e11f6014380a1807ee0d3e0d8680a1c0f3c028703cb00a1c2d3c028707bd00a1c21140287040100a1c17b40287001700a1c2b9c0287040300a1c12140287054900a1c154c02870b5100a1c10840287078f00a1c0d5408a5009781eb8025e07a6009781e78025e13da0097841b8025e09be009782038025e0802009781e28025e0bda009786b18025e122a009783fe8025e1b9e04e6802dc2e4400b7018d002dc016400b703d7002dc0f4c00b703cf002dc0f2c00b70d8b002dc2f4c00b700b1002dc27b400b70a53002dc2c5400b709f5002dc27bc00b703d1002dc0f5400b7093d002dc209400b70377002dc059400b70159002dc1fd400b7082d002dc016c012f0845004bc1ffc012f05ed004bc100c012f060b004bc34b4012f0983004bc0fbc012f009b004bc01b4012f0431004bc133c012f0733004bc1914012f0421004bc001c0be1006d81cd832c200b70825002dc1fd400b7082d002dc2e4400b7018d002dc016400b703d7002dc0f4c00b703cf002dc362c00b70bd3002dc03b400b70a53002dc128400b709ed002dc2c5400b709f1002dc0f4400b703d5002dc105c00b70523002dc20dc00b70165002dc101c00b703c5002dc17b400b70915002dc1ff400b70dcd002dc139c00b704fd002dc006c00b70dc9002dc151c00b70a9f002dc2e04090d005986c580166084e005982888016607be005981ee8016607c2005983e88016619aa00598076801660d5e099a802bc26bc00af0837002bc2e5c00af08bf002bc284400af0d73002bc063400af0831002bc011400af03cd002bc137c00af07bd05894011610ee004584338011613d60045858780116084e004582a2801160d4a004582888011607be004583e780f72002308370008c2094002301650008c0564002308190008c20fc00230a110008c0044008b0d570022c36e4008b02170022c35a4008b081b0022c339c008b0de50022c0e74008b08010022c22ec008b09250022c2554008b0b170022c2434008b00550022c1aa419510011840c8004618ee0011841b800461422001184d8800461442001181e780046107e001184128004606ee001180b28004600220045800480116177a004580228015e0bd2005781e28015e0792005786be8015e080e005781e68015e10460057840f8015e15120057863e8015e1676005785878015e087e005781cf8015e030e005782138015e0a7a005785278015e0a22005783468015e08de005780928015e0a8a005784988015e0dc202a88022c20dc008b08190022c2844008b0dd70022c0564008b089f0022c00ac008b07bf0022c009c008b006d0022c011400af04e3002bc1b2400af0017002bc159400af0363002bc01a400af081f002bc061c18f90045841b801161422004584d88011618ee0045859d80116183e004585e080116138a056a8008c206400230c770008c20dc00230a110008c26c400230a210008c0f3c002303cb0008c0f1c00230dc50008c008c002303cd0008c294c002305450008c0044008b05e90022c1604008b0d5d01e24008e09be002383de8008e103e083a8008c2d64002308bb0008c206400230c770008c20dc00230a110008c26c400230a210008c0f3c0023083f0008c0ddc002300110011c207c004704df0011c101c004703cd0011c0f1400470a530011c17b4004704270011c20cc00470d470011c2da4004709150011c144400470949000dc1b841b95) (ReplayFast.packedGroup 3 0x83300fdc209403f70a8d00fdc006c03f7051100fdc109c03f7015900fdc1d0c03f70bbb00fdc19e403f709ad00fdc105c03f7052300fdc1a2403f7082d00fdc20ec03f707f500fdc063403f70dc900fdc138c03f7001700fdc310c03f70a6d00fdc03b403f70ae501f14016e0022005b802b8016e135e005b802d807ee0bd201fb81e2807ee1afa01fb80a1807ee012e054480a1c17a4028703c500a1c0f5c028703d300a1c0f3c028703cb00a1c101c028703c700a1c16040287084506b14025e1b16009781bb8025e084e009782888025e07be009783d58025e07ba0097802c8025e014a009785818025e10f2009786708337200b703d1002dc0f5400b70417002dc148c00b70011002dc20dc00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3180a6800c60792003185fc800c609ce0031835e800c6078a003182f2800c6078600318412800c60e8600318546800c60022003181bb800c6003600318288800c6084e003185cd800c6161600318374800c603f600318421800c60ff2003184e5800c609c6003181ae800c60de60031801881d3203f7037700fdc20dc03f70b7b00fdc245403f7) (ReplayFast.packedGroup 1 0xc602f600318419800c6106e003185bd800c6122a00318223800c60296003180b2800c6079a0031826f800c61772003180ac800c60d4e))))
def a5 : List (Nat × Nat) := [(8,0xaa80ff078038413203e01800b805a01d), (13,0x3b583f01f00d0050024411c07101e00c005a029), (17,0xc6810007f828005c010), (24,0x32e15501f00f0072838416009904881c407c03001700b403e01d), (34,0x65d07f03f01f00f006a820007c030), (43,0x1fc0f0070835413c09901f00c005c010), (44,0x1ac4cba0fe07e03e010007102f00f806002d), (45,0x32e95501e00e104f026407c03001700b403a010), (54,0xfe07c03901bc0d4068033417c0bb05c02dc15e084), (75,0xd6265d07f03f01f007101f00c005a01d), (161,0x1ac0cba09e04c80b803c010), (251,0x19742f00f005d02c415008003f81f40f207001800b805a010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71826f801c609c200718646801c6186600718407801c61012007180a4801c612ca007184b3801c6112a00718400801c6117600718492801c609c60071834c801c60876007184b8801c61632007181ae801c60bf200718128801c61076007183ff801c609ce00718302801c6083e0071838d801c600e207828128c23f404a308090128c203c04a301390128c224404a30a730128c177c04a306b101df4088614260221841b808861ace022186ab8088607a2022186c58088600b6022181ea8088607ae0221862c8088613da022184f98088613e2022181e980886031a02218646808861646022181e78088617a60221826f8088609fa02218341808860802022180768088601660221805b80886019a02218385808861b0a0221828c80886190e02218475808860cd203108073c284c01cf014d0073c0f3401cf02210073c039c04a305450128c358404a30a530128c27b404a303c50128c382404a30b3f02f64088614260221859e808861062022185b8808861afa022181e2817b2029b0a1300a6c0f24029b04df00a6c0f14029b080903e04039e1aae00e785098039e106e00e7804b8039e1ac200e785298039e13da00e781e28039e1c1200e78552817b2006300110018c2094006309af0018c00c401cf01510073c015c01cf093d0073c053401cf03cd0073c0f2401cf04df0073c0f1401cf05e90073c08e401cf02210073c094401cf02570073c039c04c7018d0131c1df404c70c770131c26c404c7067d05dd4095e113a025781e68095e09be0257811c8095e00560257844f8095e00120257841b8095e06ee025783fc8095e1396025782718095e002e025782ad8095e0cb2025780138095e00de025780bc8095e12fe025784ad8095e12da0257806980cb201cf089d0073c00ac01cf089f0073c0f3401cf04df0073c0f2401cf00090073c0ddc01cf06bd0073c039c04af07bf012bc009c04af00e1012bc012404af055b012bc120404af0977012bc138c04af0157012bc005404af07f5012bc238404af04e7012bc0d6c04af05bb012bc124404af08c1012bc058c04af0385012bc12dc04af0a65012bc103404af0187012bc22cc090d00e782a28039e165600e784ed8039e18de00e784288039e0fde00e7820b8039e0e1a00e7833e8039e146a00e781f08039e07ba00e784db8039e0ec600e781c48039e09ce00e780738095e01de025782dd8095e06e6025783ba814aa04a3002b0128c227c04a303cd0128c137c04a3093d0128c296c04a300090128c0f7c04a303470128c19f404a3067f0128c283c04a309590128c274c04a309d50128c275c04a309db0128c248c04a303370128c2c5404a307bf0128c009c04a305bd0128c156c04a3031b0128c272c04a3006d027140886079a0221826f8088604720221801580886001202218008808860d7a02218426808860f7e0221801280886004e02218070808860092022180558088204730837011cc20940473088d011cc20c415110221801580886113e022181e68088609be0221841b80886104a02218110808e6031a02398370808e618ee023984d8808e6151202398288808e61776023983fa808e609c60239851d831520443084d0110c00ac044303cd0110c0f24044303c50110c1794044303c30110c137c044300090110c0ddc044302150110c088404730205011cc080c047307f9011cc272c0473085d011cc270404730c9902714088618ee022184d88088618960bba810ac2134042b09ab010ac00ac042b089b010ac25dc042b089d010ac29bc042b0911010ac121c042b0489010ac262c042b047d010ac0064042b0383010ac0e04042b00a5010ac103c0971020581018081617de020582dd8081615fa04e68101c0294040700a10101c288c040703490101c325c159501ff8213807fe0bba01ff8288807fe07be01ff83b080f82029b001100a6c00c4029b015100a6c015c029b09af00a6c0f44029b0ab900a6c0f54029b041700a6c148c029b014d00ffc17f403ff054500ffc1c3403ff058700ffc18e403ff03d700ffc2cec03ff09ed00ffc27cc03ff09f100ffc27bc03ff096f00ffc25ac03ff03d300ffc063403ff083100ffc25c403ff0cab00ffc0f3c03ff057500ffc35c403ff00e100ffc039c03ff03c500ffc364c03ff03c900ffc101c03ff002b00ffc23ec03ff01fb00ffc238403ff0b7300ffc100403ff0a6b0204407ee0a8a01fb81eb807ee07a601fb81e7807ee079601fb80b2807ee0c1601fb8201807ee0c9601fb866682622029b03d100a6c0f54029b000900a6c26bc029b0d8b00a6c016c029b03d700a6c2cec029b09ed00a6c27cc029b09f100a6c27bc029b03d300a6c0634029b083100a6c25c4029b03cf00a6c2f4c029b0d7900a6c03b4029b00ab00a6c02cc029b00b700a6c0334029b03c500a6c364c029b03c900a6c101c029b002b00a6c23ec029b00e500a6c2384029b0b7300a6c1004029b040900a6c1c2c029b0d8500a6c0d74029b051900a6c321c029b08ef00a6c19a411d900e581eb8039607a600e581e780396079600e581bb8039602ca00e5830580396080600e5839e80396199a0982802dc109c00b705dd002dc025c00b70511002dc30ac00b70b67002dc0f7c00b707ab002dc0f8400b70bc1002dc2c3c00b70c41002dc03b40ec1005784d78015e106e005784128015e172e0057845f8015e1422005786b98015e18ce005780c68015e1062005780228015e079a0057826f8015e0ffe0b128018c0044006309af0018c20dc006308250018c0564006300570018c016c006303cd0018c0f24006304df0018c1ef4006303c50018c2a34006305ed0018c17a4006308330018c2dec006309150018c2fe400630bb90018c1d0c006304470018c2d34006304e70018c2eec0063017b0018c0d6c006304170018c148c006300310072c151401cb070d0072c161c01cb0c1b0072c19f401cb06390072c15d401cb0b0b0072c25bc01cb077d0072c1d8c01cb06e90072c0394029b00e700a6c03c4029b05cf00a6c31ac0651) (ReplayFast.packedGroup 3 0xc8d0110c30cc0443080f0110c2024044309590110c2594044309670110c27f4044304e30110c10ec044304170110c1c340443067d0110c2bdc044301570110c25bc0443077d0580401c60a8a007181eb801c607a600718509801c6106e007186b3801c61aae007181e8801c613da007184f8801c607aa00718646801c616460071820b801c60e1a0071833e801c609be0071817c801c6061e00718200801c612de0d84802dc00c400b70d57002dc284c00b70011002dc213400b70071002dc20c400b70239002dc137c00b703cd002dc016c167500718426801c6001200718018801c614260071841b801c61ace007186ab801c6167a00718008801c6104a007180ac801c60442007181e6801c60792))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd830018c207c00630cb50018c137c00630c4f0018c0f34006304e70018c2cec0063005f02a2400460002001186e1800460022003180188016e01ce005b802d808860a8a022180388088610620221811c8088618b2022181e68137a00e305450038c284c00e308370038c359c00e30d570038c2cf400e300710110c0f34044304df0110c13840443) (ReplayFast.packedGroup 1 0x18c05a4006308370018c2094006308190018c20fc00630d7f0018c28440063083b0018c2eac0063))))
def a6 : List (Nat × Nat) := [(8,0x554078038413206001f00c003a018), (24,0x7f83c01c209e04c80c405c02d), (43,0x1fc0f0070835413c09904800f806002e), (56,0x7f03f01e00e104f82640e002e), (114,0xd6065d2e8844015008003881b80a0030016807402200e), (166,0xc680e104f80b8030010), (253,0xba212c08803c015009e03e81c006002d00f007402200e), (255,0x35885c01fc0f8038814006002d), (257,0x17008083f81f80f807082000fc071036814006002d), (258,0x17e02e012c08083f81f80f8078038417c0af04001f80e205001e00c005a00c), (266,0x17e0b8047810007f03880f806002d011007c03a011), (284,0x7e838415e099)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf00e5c1fd4039703cb00e5c1004039703c700e5c178403970017053640536127a014d82f580536078a014d81e480536079a014d81eb8053614a6014d84f68053607a6014d858a8053611f6014d81e7805360796014d81e3805360afe014d842280536186e014d851680536088e014d867c80536129a014d81c78053610de042c8064c17ac019303c50064c0f24019303cd0064c219c019308770064c27240193082f0064c28440193018d0064c20c4019308810022403160bd600c581e280316079200c581e680316032600c5820380316105e00c581e7803160f8600c581e98031613f600c585008031613ee00c581eb8031616ca00968018c00c4018b0a1b0062c208c018b081f0062c15fc018b019d0062c0f1c018b06950062c0f2c018b03cf0062c0f4c018b09fb0062c2804018b09ff0062c27dc018b0a870062c0f5c018b0df50062c37dc018b08fb0062c26e4018b04270062c10c4018b01950062c13dc018b07a10062c24c41a05003182f5800c6078a003180c9800c6080e00318571800c6079e003184fd800c614020031848a837f2002300010008c370c002301590008c2094002308370008c0044006301690018c2a34006300310062c284c018b0d570062c36e4018b0d670062c01c4018b005f0062c0184018b00470062c0534018b00e70062c0f34018b0d610062c362c018b04270062c1444018b03df0062c1eac018b03e10062c0f74018b008d0062c3234018b0c330062c079c018b0a010062c2494018b04010062c10c4018b017705f3402360712008d82038023609fe008d81e7802360182008d85008023604ae008d8591813c2006308250018c20dc006301690018c2a34006303770018c0594006301590018c00c4011b09af0046c072c011b01e30046c0544011b00090046c0794011b03cd0046c0f24011b04df0046c0f14011b062b0046c0884011b05e90046c138c011b089f0046c00ac011b00170046c07ac011b008d0062c29bc018b00290062c0194018b006f0062c1c64018b04750062c168c018b03670062c0d8c018b00690062c1e0c018b06b30062c034c018b04210062c058c018b05750062c2604018b0acb0062c1384018b00c5026940236127a008d852d8023609be008d841280236106e008d85468023607be008d81a280236068e008d833e802360cfe008d81c48023612b2008d84e98023613ae008d857e802361246008d865a802361626008d84e5802360cb2008d82ad80236031a008d81ae80236011a00c98032803260192020783a48141203d70b9700f5c22fc03d70b1306b9407960a8a01e581eb8079607a601e581e7807960bfa01e584d780796104a01e5841b80796151a01e581e880796167601e585298079613da01e584f98079613e201e585598079613de01e5855c8079607aa01e580c68079607b601e584b880796082e01e58386807960cfa01e582c3807960aea01e584b78079603ca01eb82f4807ae056601eb81e2807ae044201eb8589807ae058201eb86c28102203cb03d100f2c0f5403cb096b00f2c00ac198d01e384d78078e104a01e3841b8078e151a01e380e68078e079a01e381e48078e09be01e381e28078e044201e382f48078e0bda01e382718078e106601e385bd8078e17f201e385dc8078e0e8601e382738078e177601e385d28078e15ee01e3820b8078e0e1a01e3833e8078e113a01e384b78078e07c201e381ee8078e0efa01e383b18078e06e601e381c48078e01a601e380778078e01e201e383ba8078e0a56049680e6c1514039b082500e6c20dc039b0a8d00e6c0f44039b0aa500e6c294c039b09ed00e6c27c4039b03d500e6c082c039b01e300e6c081c039b020900e6c1614039b0b1300e6c105c039b022100e6c25bc039b043100e6c29ac03dd01cb80188072e02d201cb841b8072e00be01cb80308072e008e01cb802d8072e01ce01cb81e48072e079a01cb841b8072e00b601cb80738072e079201cb84d78072e104a01cb85468072e07a201cb86c58072e07aa01cb820b8072e0a4601cb80f28072e044201cb80e58073607ae01cd80a180736154a01cd859d8073614a601cd84f68073613e601cd84f88073613de01cd81e980736187a01cd82f680736031a01cd858980736169e01cd81e7807360d0a01cd820080736086201cd81e580736002e01cd86c280736080601cd8288807360cf201cd81ec807360faa01cd82428073600ca01cd803780736019201cd807180736150a01cd8621807360a3201cd8511807360cd2020c80e5c20940397022100e5c362c0397083700e5c016c039700e700e5c0f240397093d00e5c26bc03970a8d00e5c05640397042700e5c14f40397051100e5c0f7c039707ab00e5c0f84039703dd00e5c0e24039701e700e5c072c039b01bd00e6c2d1c175501bd81c4806f6039601bd80b2806f6039a01bd8421806f6086201bd8060806f604a201bd80f5806f6120201bd8429806f604ae01bd8200806f6037a026384ff8098e19b60d24812bc166404af00f102af4072e036e01cb84828072a039b038900e6c073404af0431012bc030404af0251012bc07ac04af0901012bc214c1b0d01eb80e0807ae120a01ea8128c003404a307ed06674073618d201cd84d480736189201cd80e78073610e201cc8110c1fd4044307f904164079e084e01e782888079e07c201e784128079e106e01e785468079e07ba01e781c48079e079201e784198079e19e201e785bd8079e177201e783a18079e079e01e785e08079e161e01e785ea8079e160601e780778079e01e201e7866a8079e0b3201e783408079e080201e783fa8370203cb09af00f2c209403cb083700f2c2a3403cb04f300f2c101c03cb03c700f2c0f3c03cb03d300f2c27fc03cb0a3700f2c297403cb0cf100f2c380c03cb03d700f2c36dc03cb058100f2c07a403cb01e700f2c079404430b4f03e94039e078a00e782738039e0bda00e785fd8290a00b70b97002dc219c00b708bf002dc21dc00b70d73002dc2c4c00b7095d002dc2ff41291) (ReplayFast.packedGroup 3 0x8310060c22340183093d0060c17ac018303c50060c0594018301590060c053401830a890060c109c018307fb0060c2104018308830060c1444018303df0060c1eac018303e10060c33a4018303cf0060c0f2c018304090060c0f1c018304030060c030403c7057f00f1c026403c7083300f1c335c03c7017702834072e0d7a01cb80e58078e02b601e384178078e14f201e382bf8078e034201e380cf8078e078e01e380798078e079601e381e78078e07a601e384ff8078e146e01e3852e8078e198203d680e5c17ac039703c500e5c0f24039703cd00e5c108c0397016500e5c05640397014d00e5c109c0397009700e5c14440397088300e5c2204039707c300e5c0f7c039703dd00e5c2a240397))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e381e38078e0d2a01e381e58078e079e01e381e98078e13f601e385008078e13fe01e3851b8078e14ba01e385438078e07ae01e3858a8078e11fa01e3847d8078e169e01e382138078e0ad601e381fb8078e015e01e380ff8078e110601e386718078e19b201e381dd8078e02fe01e382fd8078e088a01e382df8078e0d1e01e383ab821fa0183) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc980ac80326006200c986c580326018a00c9806480676127a019d80e580676111a019d8418806760182019d80ad80676105e019d853c806760afe019d80ce8078e187a) (ReplayFast.packedGroup 0 0x3260bd600c981e280326079200c981e68032606ee))))))
def a7 : List (Nat × Nat) := [(8,0x2aa03c01c209903000f803a018), (24,0x2aa03fc1c209c04c01c407803001700b4030010), (45,0x6a82c014009e04c80b8050010), (70,0xbf20d405b02b814009f04001fc0fa07903701b007c02e), (96,0x1fc0fd070835015e0a004c01c407c0300168074030010), (98,0x7f038415c09803880f806002e0168074030010), (100,0x554078038413c09803880f806002e0168074030010), (115,0x17e01a80b00500264050010), (166,0xd600e106a02bc1580a004e0260030010), (222,0x1d58e0663507083781740b0057827812008404001fc0fa07903881b80d803e01680a003a010), (230,0xcba0fe07c03c01c20b004c81c005c010), (245,0x1aa0b0057828013c099), (272,0xe105d82e01600af), (299,0x8003f81f40ec07403701b007c03b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d8500826da033705eb00cdc0f14033703c900cdc0f340337042300cdc2e5c033709f700cdc219c033708bf00cdc21dc033709eb00cdc3604033708fb00cdc0f3c033708fd00cdc30c4033709c900cdc2c3c0337042900cdc109c0337053d00cdc12d4033703cb00cdc20bc03370ae300cdc14440337093100cdc0f1c03370a1100cdc17840337018d00cdc20c40337088100cdc005c160100c182f580306078a00c180c980306080e00c1811180306105e00c1841980306165200c181e780306157a00c1847a82882002705eb0009c0f14002703c90009c0f34002700130060c201401830a130060c030403370ab900cdc03140337054500cdc08c403370a5300cdc27b40337080900cdc23f403370b15055340316142600c5840280316079200c581e680316018a019b81e78066e080e019b84048066e023a019b80cd8067614a6019d84f68067611fa019d858a82a9a03370d8b00cdc002403370a1300cdc0ddc0337020900cdc223403370957010540476101e011d8404804761516011d8402804761426011d865480476167a011d840c80476104606a88062c284c018b08050062c0f4c018b09fb0062c2804018b07c30062c0f5c018b0b650062c025c018b0819067540306002600c1850980306100a00c180b28030602b200c186ad80306168200c1806080316019202308060c17ac018303c50060c0f24018303cd0060c0ddc018301650060c0564018300310060c03140183014d0060c0304023b0097008ec220c023b0881008ec270c16dd001382f58004e078a001381e48004e079a001381e88004e07aa0013820b8004e02ca001380ac8004e0026011d82fe804760a8a011d81188047604ba011d838680476043e011d85298047613e6011d84f88047613de011d850280476169e011d8064804760012011d855c804760056011d84be80476004e011d868c8047618aa011d833a8047612de011d86d380982019305eb0064c0f14019303c90064c0f34019305450064c27ac0193019b0064c20bc0299001382f58004e078a001381e48004e079a001382118004e02b20013835e8004e0192001380048004e1572001380ce8004e0026011d86c5804760276011d8103804760312011d8446804761062011d81068047607ae011d85298047613da011d84f78047607a6011d85b28047612e2011d81e78047602b6011d81e58047612fa011d81e380476004e011d8070804760156011d82f1804760bc2011d81fd80476187a011d82ad804761a32011d84bd804760902011d8200804760a22011d80ab80476002a011d83fc804761762011d8650804760de6011d810a804760d1a011d8204804760f56011d808e81b8a041b04230106c17ac041b03c50106c0f24041b03cd0106c081c041b08310106c2234041b01590106c04ec041b00090106c0ddc041b020b0106c220c041b0a890106c056c041b097d0106c009c041b020d010cc259404330967010cc315c0433021b010cc21c40431020d8004808361062020d84468083606ee020d81e480836079a020d8105808361106020d85448083602b6020d84be808360156020d8013808360776020d85cc80836084e020d82888083607be020d829e80836127a020d86c58083611f6020d858a80836041a025181e98094613fe025186718094607ee0251866c8094602fe025182fd80946088a025182df809460d1e025183ab82532041b03c90106c1af4041b03cf0106c0f2c041b03c70106c1784041b0a6f0106c32f4041b04010106c31ec0811020b82138082e0a22020b81ef8082e03fe020b83d58082e07c2020b80768082e0156020b83af8082e1882020b84be8082e10ea020b84398082e15b6020b80ad8082e190a0b648103c0564040f013b0103c362c040f00090103c1af4040f02070105c2204041702090105c0f5c04170a530105c27b4041709ef0105c0f4c04170b6f0105c25c4041703cf0105c056c041703cb0105c25f4041703c70105c009c041700e10105c02ac041705e10105c30f404170d190105c1444041703df0105c0f74041700f3010a4082606ee02098213808260a22020981ef8082607ba0209807980826014a0209823d808260b5a020980768082601b602098464808260b220a7e8103c362c040f00090103c0544040f01590103c1af4040f00970103c0f5c040f09ef0103c0f4c040f09710103c0f3c040f03cb0103c0f1c040f05e10103c180c040f0c3d0103c25f4040f00ab0103c3464040f0bd30103c1eac0a21013b80a8804ee0d7a013b84fb804ee117e013b84f5804ee079e013b8213804ee0a7a013b81e5804ee0a22013b81e3804ee07be013b82f0804ee0c06013b867e804ee0f56013b8079804ee18ca03dc8009c17ac002703c50009c0f24002703cd0009c2ae4002700090009c0544002701590009c1af4002708190009c20fc002708230009c207c002701cb0009c004c0277088d009dc2fb402770b33009dc320402770a7b009dc27ec027708ff009dc2404027704b3009dc1004027703cf009dc307c027703cb009dc0f1c02770403009dc180c197d0013841f8004e10460013840c8004e103e0013821e8004e030e0013821f8004e0bd6001381e28004e0792001381e68004e0846001381bb8004e02b2001380f38004e084e001380f18004e0a22001385ae8004e134a0013809e8004e0276001381ee8004e13f60013856d8004e0966001382008004e09ba001380528004e079e001381e58004e078e001382f08004e0c06001384e28004e0026056880f3c20fc03cf082300f3c206403cf081f00f3c10f403cf0a5300f3c27b403cf0df700f3c2c5403cf0ab500f3c23ec03cf087f00f3c0ee403cf03ab025240796181201e581d48113a03c7042700f1c144403c703dd00f1c0f8403c706e100f1c029403c7038900f1c325403c700db024b4072e103e01cb85cb8072e117e01cb84f58072e172a01cb84db8072e19de01cb8441827e2033b05eb00cec0f14033b040700cec084c033b03cf00cec0f4c033b09f700cec36fc07ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2181e480086079a00218211800860d7a002181d78008602f6002184fd8008611fe002183f88008612020021845e8008615b6002181e78008613920021860f800860796002181e3800860806002182f080086182200218470800861982002182598008616b6002182008008600420b008103c2594040f09670103c2dec139101bd8213806f60a2201bd80de8081e07c20207844082dba037b08fd00dec23ec037b0c3100dec0674037b042700dec1444037b03df00dec03cc037b053d00dec17ac037b03c500dec0f24037b03cd00dec362c037b093d00dec0e24037b01bd0103c290c040f02250103c24140421019d850d80676103e019d82bf806760322019d81e3806760796019d81e78067613f6) (ReplayFast.packedGroup 2 0x2180ce80086084e002182888008607be002182f580086078a002181e480086079a002186c58008607ba0021807980086004201bd80de8082e105e020b853c8082e0322020b84708082e032a020b800b829b2037b020700de40086084e002182888008607ba002180ce8008607be002182f580086078a))))
def a8 : List (Nat × Nat) := [(9,0xaa80f0070826007c03001700b403a018), (16,0x6b12aa03f01c20d405802bc13c09803881b007c02d0140074030010), (96,0x7082c015c09801700a0030010), (98,0x2fc95501c209f038814007c03001700b403a011), (100,0xf007082bc15809c04c01c0030010), (142,0x7f838415e09f), (157,0x32e969caa80fe06a8278138098038814005a011), (205,0x7083541600af04f02600e202e0110074030010), (206,0x3fc1c20af04c00a0030010), (229,0x19742000ff078035415e07101800b403a011), (241,0x6b107e03e00f407102800f006002d), (242,0x1f80fb07203781ba0d406302bc138084), (243,0x1ac0cba0ff07e03841a80af), (259,0x1600a004c0214030010), (260,0x35883f81f80d403881b80a003e01800b403a00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780428001e03e200078036810c20007009b0001c0ddc000700a50001c1c54000705f10001c058c000700070001c267c000704210001c057c0007000302e94008e1032002380f38008e079a00228045c05b4011708370045c2ea401170c8d0045c083401170b910045c0ddc011704270045c14f40117034b0045c1444011703dd0045c0294011702190045c26bc011703df0045c1eac011703e10045c226c011700210045c0e24011700e70045c0f24011703cd0045c0f440117021b0045c05ec011708ff0045c240401170cdf0045c0334011700db0045c17440117041b0045c167c011704970045c13b4011706430045c150c011700df0045c0f940117008b0111c183c1309021b82138086e0a22021b86468086e06ee021b841b8086e041a021b829e8086e0696021b85c88086e07ba021b80528086e0432021b84d78086e07c2021b83d58086e07be021b849e8086e136e021b858a8086e0416021b81e78086e0796021b82018086e0bda021b842282d3204330b91010cc0f7404330837010cc206404330dc5010cc286c04330c7d010cc20ec043303af010cc0ec4043309fb010cc2d64043305ed010cc061c043307ff010cc268c043303cf010cc0f840433065d010cc0f2c0805020d84128083610d6020d84348083610ce020d845f808361ae6020d85f08083603d6020d822180836136e020d808280836108a094e802ac05b400ab0b91002ac20dc00ab0825002ac059400ab04df002ac0f3400ab020d002ac284c00ab0d57002ac359c00ab0ce7002ac280400ab0895002ac200400ab08bb002ac342c00ab0925002ac2c5c00ab09ed002ac0f3c00ab0177002ac015404330427010cc13f404330d8b010cc1444043303dd010cc0f84043303df010cc1b8404330c0b010cc03340c81020d826f80836079a020d80b6808361722020d81068086615720219810c8086e07ae021b859d8086e07a6021b80c68086e1102021b840c8086e079e021b86c58086e080e021b81e2835e204330427010cc1444043303dd010cc0864043709af010dc1eac043701ff010dc0f84043700b3010dc0334043700db03c040866084e021982888086607ba0219829e80866106e0219826f80866079a0219810c8086e0012021b840c8086e18ee021b84d88086e161e021b85108086e079e021b82038086e078a021b82f48086e19da021b80158086e0dc2021b84be8086e01560c4c810cc27ac04330a11010cc220419dd020d826f80836079a020d81e88083607aa020d820b808360a46020d841b8083602da020d81bb8083602ca020d80ac80836041a021981eb808660286021984f5808661676021985298086613da021981e98086611020219840c80866079e0219820380866078a02198073808660bda021980b080866122a021986e48086600fe0219804280866080202198120813f2041b04df0106c0f34041b016d0106c2e44041b08370106c0ddc041b04270106c1444041b00130106c0864041b0dc50106c0834043709af010dc362c043703df010dc1eac04370a01010dc0084043703cf010dc101c01cd021980b680866172202198213808660a22021981ee80866014a021981a5808660a7a0219826f80866079a0219841b8086606ee021981d7808660762021984fd8086611fe021984808086616b2021984d180866079e021981f0808660dc20219865280866080e021981c48086601b6021981e28086601ce021982e8808660bda021983ef80866004203008106c0ddc041b016d0106c2e44041b04270106c1444041b00130106c24f4041b03dd0106c137c041b03cd0106c20dc041b0dc50106c32d4041b0b150106c26bc041b0d8b0106c0f7c041b018d0106c0f84041b00210106c082c041b03cf0106c101c01cf01bd00734082e13fe020b851b8082e1a02020b80598082e019a020b806d83392037b03c500dec139c037b07fd02f64008607ba002181f0800860712002180528008618be0021832e800860132002181b980086019a0021806f81232002708370009c2e5c002708670009c21dc0027095d0009c2fa4002709150009c20cc00270bfd0009c26bc0027001b04a4400460002001186e18004602b2001180088004e0bd6001381e28004e0792001381e68004e0026002180b480086004201bd8023806f60a8a01bd8118806f614a601bd84f6806f611fa0c8e8023c05a4008f0db90023c284c008f08050023c17ac008f03c50023c0f24008f03cd0023c0594008f005f0023c0184008f0d8b0023c356c008f00c10023c0534008f0b410023c2c8c008f08090023c323c008f01290023c109c008f0ca90023c20ec008f0b2d0023c23f4008f05110023c055c008f08810023c27ec008f04b30023c2c040801002180098008602d2002182f580086078a002181e480086079a002181e88008607aa002180b28008602b2002180108011e0bfa004782a28011e04620047810f8011e07ae004784f58011e14a6004784f68011e13e6004784f78011e0192004785028011e169e004781e98011e127a0047847e8011e11f60047858a8011e1626004786188011e00120047802e8011e1572004780158011e08020047811f8011e0cb2004781148011e0e22004781ae8011e02f2004785e68011e004e004780378011e106a004784a68011e0b36004783c18011e114e0047828d8093a004301690010c0594004301590010c1af40043005f0010c0184004300470010c03040043019b0010c0084037b03d700dec0534037b03d300dec20bc037b03cf00dec15fc037b03cb01e340086033a0021849e8008602ca00218010806f6111a01bd8418806f6025201bd80ad806f6105e01bd853c806f60afe01bd80c8806f6078e01bd8470806f614f601bd81e5806f6108601bd81e7806f6086201bd84fd806f6140201bd84ff806f6146e01bd852e806f614ee01bd858a806f6179a01bd8071806f6129a01bd8679836da025308310094c2234025302070094c2d940253083b0094c0ec402530a4b0094c2b64025307f90094c04a40951) (ReplayFast.packedGroup 3 0x780458001e0046000784d78001e000e01f181e6807c6079201f183de807c6078a01f18073807c6107601f18110807c60bd201f182f6807c609c601f18419807c6177201f1841e807c600fe01f185dd807c61b9201f182918105a000f0ba90003c3234000f08370003c05b4000f0b910003c0834000f008b0003c008c000f09af0003c0f5c000f03d30003c0f3c000f03cb0003c24f4000f01430003c2cec000f0a530003c0634000f09b70003c2c54000f000700f8c100c03e305ed00f8c21141ac5000786c58001e17a6000780598001e07a2000781ea8001e13de000785298001e13ea000785d48001e104a000780b68001e1a5a000784c18001e07de000785dc8001e0006000781078001e00fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f181bb807c6084e01f18288807c607ba01f18045807c6135e01f180ff807c60f5601f181f0807c6016601f18066807c601b607808045c20dc01170c8d0045c08340117093d0045c2e44011708190045c31f401170cb50045c061c01170b5900f14001e02da0007841b8001e1752000786468001e041a0007847d8001e1722000784128001e06ee) (ReplayFast.packedGroup 0 0x7c6109a01f18646807c61722))))
def a9 : List (Nat × Nat) := [(1,0x554096039017c0af04202000fa071037014009203001680a403a004), (3,0x15501c20af04c81c407e03001700b403a010), (8,0x15501e00e103000f803a018), (9,0x76b07e03841aa0ae04f02640e203c01800b805a010), (16,0x3b583f01f008003f81c40dc03f01e00c005a029), (17,0x6b007f83f01c20d4057828005c010), (35,0xe104f827013007101880b805a018), (42,0x15501e00e105702640e203f01800b805a01d), (69,0x35883fc1c20be057826410807102800f006002d), (115,0xbf00d40500264050010), (148,0x1fc0fd07083501600af0500260030010), (222,0x2fc02c4050010), (248,0x1ac41c20be057826410807101800b403a011), (261,0xd6265f07083781a00a004001fc0fa07903880c005a01d), (262,0x35417c0af0500278132084), (268,0x1daceac71707f83841a80be057827813207103600f0060010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b002dc206400b70825002dc20b400b707f5002dc017c00b70061002dc016c03d300e700f4c02a403d303c900f4c2ea403d303cd00f4c323403d300c700f4c27ec03d308ff00f4c240403d30a5300f4c0f3c03d3040100f4c109c03d303cb00f4c144403d303c700f4c0f7c03d3007f00f4c2dfc03d305e900f4c160403d30c3902014031e127a00c785898031e162a0d868054c05b4015308370054c20ec015308190054c20940153082d0054c1fd4015304070054c0f3c015304f10054c280401530cf10054c339c015301bb0054c01fc03d1005b841b8016e1426005a8003c0044000f016d0003c2e44000f08370003c0004000f0dc30003c0594000f01590003c001c015305450054c031c01530ba90054c32340153020d0054c0384015300090054c07bc015309af0054c02a403e308ff00f8c1fc403e309d300f8c240403e3089700f8c294c03e30b0b00f8c19f403e30af700f8c2ef403e303cd00f8c25c403e303dd00f8c0f8403e306d300f8c0f2403e30a1900f8c0f1403e304e700f8c2dac03e3035b00f8c00ac03e3097d00f8c283c03e3003900f8c18bc146900a985d4802a6191a00a980f7802a6135e00a98004802a602da00a9841b802a6041a00a9849e802a6172200a98412802a602ca00a980ac802a6136e00a9865a802a6162a00a9850f802a6031a00a98054807c6079a01f181e4807c6078a01f18273807c616d601f181ad807c6005601f1806c807c607be01f181a2807c60cfa01f1859b807c6007201f18024807c60c5e01f181a3807c60c92098c806cc0f3401b3016d006cc20dc01b30ba9006cc323401b3020d006cc2c5401b309af006cc2e4401b304a1006cc24f401b30cb5006cc209401b306d3006cc01fc01b30b13006cc138c01b30891006cc01b401b308f9006cc32cc128d00a985d4802a602da00a984db802a60a8a00a981eb802a607a600a981e7802a607a200a98559802a613de00a9855c802a607b600a984b8802a60aea00a982c3802a60c7200a980f8802a6015200d981568036600fe00d9804280366005600d9817580366081200d985078036600da03ee8054c0e24015305450054c27bc015309710054c2ae4015300090054c332c0153097d0054c33340153002b0054c260c015305e90054c07ec015300a9006cc03640ba101f18004807c6078a01f18273807c616d601f18665807c60056097c80f7c002403df016d00f7c20dc03df0ba900f7c323403df020d00f7c24f403df08fb00f7c151403df0b9100f7c206403df0dd700f7c208c03df01e700f7c31dc03df09b100f7c32d403df06d100f7c26ec03df03cd00f7c2eec03df0bbd00f7c2c2c03df0b5900f7c0f2403df067d00f7c25c403df03c500f7c139c03df03dd00f7c0f8403df0b6b00f7c0d6c03df002b00f7c25f403df0a0f00f7c00e403df062f051a4038602da00e1841b80386175200e1864680386041a00e182a280386172200e1841280386004600e18070807be11fe01ef8480807be14a601ef857b807be079a01ef81e4807be0f7a01ef81e2807be044201ef85b5807be00fe04e28070c05b401c308370070c2ea401c30c8d0070c083401c3093d0070c26dc01c30b150070c287c01c300e100f7c0f3403df07bd00f7c2c4c1b0d00e180b680386106e00e185d480386191a00e1810680386162a00e185c8803860a8a00e1801180386135e00e1825080386127a00e1865a80386104a00e1855980386028600e180e68038607b600e1844880386108a00e182c38038600fe00e180428038603de00e182188038600da00e1847c80386196609468063c370c018f00010063c0044018f00070063c1514018f03d70063c0f4c018f03cf0063c05b4018f0b910063c20dc018f08250063c0594018f01590063c1af4018f04df0063c15cc018f030d0063c101c018f03cd0063c0f14018f03d10063c2cec018f0a530063c27cc018f09f10063c2acc018f09ef0063c27ac018f09ed0063c1794018f0b6b0063c0f54018f018d0063c2204018f08190063c23cc018f0b050063c0f6c018f03c30063c2d3c018f04170063c161c018f03890063c25bc018f007f0063c0214018f02fd0063c0be4018f07f50063c0e6c018f07e10063c0154018f05330063c116c018f00090063c2ae4018f002b0063c1944018f097d0063c19b4018f06150063c0384018f0ad30063c1cac018f00bd0063c061c09310055849380902000f016d0003c2e44000f00550003c2ea4000f0c8d0003c001c018f00090063c2134018f01f10063c031c040b09af0102c083c040b03cd0102c0f24040b03c50102c17a4040b002b0102c25f4040b00490102c02ac040b02050111c05ec044708ff0111c274c044709010111c105c044709ad0111c148c0447021b0111c0634044707930111c238c044705890111c01fc09c5021b823d8086e125a021b85728086e014a03388102c2ea4040b0c8d0102c0f34040b03c90102c0f14040b05e90102c26bc040b016d0102c20dc040b020d0102c24f4040b0b910102c2094040b03770102c26dc040b0cb50102c2c54040b04e70102c0634040b07210102c16ec040b0205010dc02940437089b010dc1b4c0437007f010dc1754043704e3010dc01b40671020f86468083e135e020f80f88083e109a020f85c88083e1b16020f859d8083e14a6020f84f78083e031a020f84db8083e12e2020f86bc8083e17a6020f805580392018f016d0063c2ea4018f01f10063c2134018f00090063c0544018f08370063c3234018f020d0063c24f4018f0b910063c2094018f03770063c0594018f08190063c375c018f08230063c079c018f0c770063c20ec018f0a890063c26c4018f0cb50063c10fc018f03cd0063c1b44018f04e30063c1ffc018f039f0063c2c2c018f0b590063c060c018f03c90063c2ffc018f09710063c0f14018f04e70063c05dc018f05e90063c0d6c018f002b0063c005c018f0cc90063c1594018f00490063c031c041f03670107c0dbc041f05a10107c1c84041f03bd0107c02940671) (ReplayFast.packedGroup 4 0x386175200e182f580386078a00e181e480386079a00e186c58038602da00e180b280386029a00e18213803860a2200e181ef8038600e200e184fd8038611fe00e1848080386079e00e184e480386079600e1841980386108a00e1863f80386078e00e1851680386025200e180c680386110200e182be80386087200e1801080386010a00e181ca80386080600e1849d812ca00e30ba90038c05b400e309b70038c031c00e30b650038c211400e307bb0038c064400e300f30038c008400e3088105b74017610ce005d843b801761426005d80cd80176108a09c8802dc17ac00b703c5002dc101c00b70193002dc08dc00b703cf002dc20bc00b70833002dc0f4c00b709fb002dc280400b709f7002dc380c00b707c3002dc0f5c00b70b65002dc24f400b70233002dc082c0469000780088001e02da000780008001e1b86000780b28001e02b2000784128001e106e000785c88001e000e005b80b48016e105a005b841d8016e073a005b83fa8016e1032005b802d801760a8a005d80388017601c2005d802e807a6039a01e985d4807a6041a01e98063807a611fe01e983f8807a6120201e98529807a615ee01e98368807a609c601e9803f807a6143202ac80e6c0bf4039b053b00e6c01fc056500e180b680386106e00e1841d80386103200e184408038601c201cd80e6807a6079a04de802dc05b400b70837002dc05a400b7))
def a10 : List (Nat × Nat) := [(3,0x15501e00e104c818003a018), (42,0x3e01c80e105f02ec16e0ae0560270132091), (45,0x3f81c20ae04c01c406002e0168074030010), (46,0x1c20d505782600e202e0110074030010), (56,0x76b07203841a80af05002600fe07103700fc07803001700b4030010), (84,0x5f907083501600ae04c80fc05c010), (99,0x3901c20d405f02c015e084), (108,0x19701fc0e407082bc14809c04c81fc07e01f), (112,0x7f03841a80af050027813809803880fc07803001700b4030010), (230,0x3f81e00ba05702b013c07001f80c405c011), (269,0x35805c01f80f80660320100071037014006002d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780238016e0a8a005b81188016e14a6005b84f58016e13da00c68023c05a4008f05eb0023c0f14008f03c90023c0f34008f016d0023c0564008f005f0023c0184008f0047002dc030400b7019b002dc2ea400b700c7002dc067400b709fb002dc23fc00b70901002dc294c00b703cf002dc272400b70427002dc0f2c00b70511002dc0f1c00b70403002dc0f7c00b7057d002dc304400b700850204400c60bd6003181e2800c60792003181e6800c607a2003181ea800c6084600318387800c602da003181bb800c602ca003180ac800c60062005b80048016e1572005b802d801c60a8a00718118801c60e1a007181eb801c614a600718559801c613de007184f5801c613da007181e9801c611fa007184db801c6018e007184b8801c6079e0071850f801c6045200718573801c600ba00718130801c600e2012f80ad804be100a012f8447804be12fa012f810f804be0072012f8024804be00fe012f8042804be0b76012f8248804be0492012f811f804be0302012f80b1804be0736012f82a7804be18c2012f8097804d6070a01358253804d604be013581f5804d6072e06008097c1514025f09ed0097c294c025f03d10097c0f54025f070d0097c105c025f0a0f0097c260c025f062f0097c14ac025f06390097c30bc025f00950097c057c0a1d007182f5801c6078a007181e4801c6079a007182a2801c613d6007184f6801c614a60071858a801c602da00718553801c6043e0071803f801c6010a00718124801c61be6023e802ec27ac00bb0819002ec318c03cd005b82f58016e078a005b81e48016e079a005b80188016e1572005b80048016e02a2005b81e88016e07aa005b81bb8016e00ba005b85d48016e00b6007186c5801c600e2012f84fd804be11fe012f8480804be14a6012f81e7804be084e012f81e5804be0a22012f81ef804be0192012f8201804be01c2012f81ee804be1732012f80ff804be0f56012f8695804be177e012f8058804be0e5e024c8070c029401c300f302f84032611fe00c983ff82e1200e301590038c108c00e305eb0038c0f1400e303c90038c0f3400e300710064c017401930ba90064c00240193016d0064c0ddc019309b70064c031c019300c90070c2d9401c3015b0070c25f401c300390070c012401c300ab0070c0384025f03d70097c0f4c025f03cf0097c0f2c025f0ae70097c100c025f07290097c1244025f09830097c058c025f009b0097c143c025f015f04cf40386100a00e185d48038602da00e184db80386084600e182f580386084e00e1829e8038603fe00e182888038607be00e18070804be0806012f8108804be0796012f803f804be010a012f8278804be18f6056c8070c0eec01c308310070c223401c303770070c0d6c01c307210070c16ec01c301810070c251401c3045d0070c133c01c306910070c04bc01c301350070c1b8c047500c9806380326162a00c984db8032611fa00c980048032602a200c981e280326079200c981e68032602b200c980648038607ae00e181e980386079e00e181e58038615ce00e181e380386080600e18070804f612fa013d80ad804f6154e06028070c002401c303d10070c0f5401c303770070c00e401c300490070c168401c307290070c124401c306450070c260c01c301630070c024401c3099f0070c057c0a1d00c981e280326079200c981e6803261b1600c980048032602a200c981bb8032602b200c98213803260a2200c981ef8032607ba00c980528032601e600c982f8803260b5a00c984c58032609ee00c9857380326015600c9805980326019a00c9806d80326079e00c984be803260f0200c980ad803261a1206028038c284c0275005b82f58016e078a005b81e48016e079a005b855c8016e0012005b80a88016e02da005b81bb8016e02b2005b840c8016e107e005b84118016e023a005b802d801c603960071821e801c6087e007181e7801c6030e007181e5801c6078e007182be801c60c06007184be801c6004e00718055801c600e200c980bd8032611fe00c984808032614a600c9856d80326183e00c98213803260a7a00c984e280326126200c9806480386127200e180f180386155a00e1859980386190200e1811d8038600ee02448064c0f3c019303c90064c26940193013d0064c1004019307110204401c6107e0071840c801c610460071821e801c6030e00718530801c61342007180f18079a00bb05eb002ec0f1400bb016d002ec0ddc00bb0407002ec0f3c00bb03d3002ec27ec00bb0a01002ec27dc00bb03d7002ec2c5400bb093d002ec109c00bb0511002ec016c00bb0237002ec017400e3015b0038c201400e30cfb0038c084c00e307ab0038c03cc00e3007f0038c021400e302350038c08b400e307350115401760bd6005d81e280176080e005d81e78017613ee005d849e801761402005d84fd80176162a005d81e98017607ae005d8701801760f86005d85b2801760466005d8105808d200b709f7002dc24f400b703d3002dc0f5c00b709fb002dc206400b70a61002dc243400b70d3d002dc10f400b7018700f1400c602ca003180ac800c60062005b8064808c2006305eb0018c0f14006303c90018c0f34006303770018c0594006301590018c1af400630031002dc362c00b7005b002ec2ea400bb005d0038c064400e3014d0038c038400e304270038c2d0400e30b230038c144400e303df0038c01c4032709fb00c9c12cc032700790200406461752019180ac8064609460191849e806460bd6019181e2806460792019181e6806461b16019181e88064607aa019180b680646105e0191853c806460afe019180d08064600fe0191804280646078e019180ca806460862019181e5806460fea019184708064607360191842080646079e019180c88064e155e019381e98064e162a019381eb8064e084e019382888064e0252019380cf8064e0e6a019383d58064e1a5a019380368065a0253035b0094c2a1c02530a5d0094c03cc02530a830094c303c025300b30094c000c137d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b85758016e1ac6005b848a8016e01ce005b83fe8016e143e005b80088016e103a005b840a8016e110a005b817b8016e0d06005b817d8016e0d32005b81b88016e0f42005b837f8016e0062005b81848016e008e005b81838016e0eca005b834b8016e0776005b81f78016e0742005b80538016e02a6077e8023c0d6c008f03d10023c0f54008f052f0023c27d4008f06ef0023c0274008f0aad0023c1e74008f079f0023c23541305003181ad800c60a5e003184fa800c60ef6003182ce800c601260acc8008c243c0023090d0008c246400230b9f0008c06240035000780008001e1b860007835e8001e0022000780b68001e000e003182f5800c6078a003181e4800c6079a003180188011e02d2) (ReplayFast.packedGroup 2 0x16e0a5e005b826f8016e079a005b84f58016e121e005b85298016e121a005b80c58016e060a005b834a8016e13e2005b81e88016e07aa005b820b8016e07fe005b84988016e0a22005b84fa8016e13da005b84f98016e07ae005b81e98016e079e005b82038016e104a005b81bb8016e02ca005b80f08016e104e))))
def a11 : List (Nat × Nat) := [(3,0xaa80f0070818003a018), (8,0xed60ff07203501a00be050024411c07101e00c005a029), (24,0xcba17007002e80fa071037018007c03b01900c005a029), (35,0x32e85c01c008103c81c40dc06001b80c005a029), (45,0x55407f838015c099038818007c03001700b403a010), (46,0xd6065d07f838417c0af), (100,0x1ca0af0548260120084), (112,0x7f03e81c40dc05001e00b405200c), (148,0xcbe55407202f815e08403f81f40e206e01800b405201d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x931002dc016c00e3016d0038c2dac00e307690038c2d3c00e3086d0038c0fbc00e300a70038c01a400e3030b0038c003400e303090038c01c4011f002b0047c1ce4011f07410047c0634011f07ab0047c0b94011f03bb0373401c60a5e0071826f801c6079a00718182801c60d2a007181e8801c607aa0071820b801c607fe007181eb801c607a6007181e7801c6080e007181e2801c613d6007184f6801c616d600718412801c602b2007183b4801c607de00718034801c6061600718006801c60612007180f0801c6104e007180388039a001b000d0047c27c4011f09310047c27d4011f03770047c03cc011f0d990047c023c013b05db004ec02b4013b036b0264401a6060a0069834a801a60a5e0069826f801a6079a006984f8801a607a2006981ea801a6082e006981ff801a6126200698288801a613ea006984f5801a614a600698486801a6121e0069848c801a6173e00698183801a60b62006981c4801a601ee0069806d81e1200b70007002dc000400b70305002dc1a5400b7052f002dc137c00b703cd002dc27c400b703d1002dc0f5400b70417002dc0ffc00b70931002dc144400b709f5002dc27bc00b709f3002dc209400b70dc3002dc016c00d30c510034c2b3c00d301890034c223400d30069004ec0544013b0009004ec25c4013b009d0060c03040243012100c5c0b940317012f00a9c226402a703bb00a9c061402a7088d00a9c062402a709ed00a9c27ac02a70a5300a9c1b9c02a70ba100a9c278402a7074700a9c252c02a7013f00a9c05340283061d00a0c0504171d014d823380536127e013c809fc224c027f086104f4404f6111a013d81dd804f61296013d8412804f60d42013d809a804f60d16013d8254804f60b7e013d83ab821fa026b088d009ac0eec026b094b009ac2094026b06a1009ac17d4026b013f009ac1c9c026b087f009ac0e9c0d19012f8297804be09be012f81e6804be13e6012f81e8804be07aa012f8628804be0616012f820b804be07fe012f8288804be13ea012f84f8804be14a6012f8182804be07ae012f81e9804be060e012f83d5804be0ec2012f8076804be184a012f854a804be147a02f68090c0594024301610090c02e40243045b03f140306061600c182978030609be00c181e68030613de00c181eb8030607a600c181e780306080e00c181e28030602b600c184c88030612fa00c18013803061b4a00c1864480306147a02f6805cc0d6c017303d1005cc0f5401730417005cc0ffc01730511005cc14bc017309f5005cc27bc0173018d005cc24cc01730c0f005cc34bc1305009d8182802760d2a009d82978027609be009d81e68027613e2009d81e88027607aa009d820b8027607fe009d84988027613ea009d84f68027613d6009d85298027607ae009d81e980276079e009d820380276078a009d84128027606ee009d80ac8027616d6009d83b4802760056009d81f780276014e009d8534802760e72009d83a08027605f6009d871280b9200d300010034c137c00d303cd0034c001c00d30dc30034c016c00d30acf0034c0c2c00d303050034c1a5400d3052f0034c27c400d303d10034c0f5400d304170034c0ffc00d309310034c27d400d309ed0034c27ac00d30a530034c0f5c00d303d30034c0f3c00d304070034c0f1400d308250034c0ddc00d301e10034c209c00d30aeb0034c358c00d309150034c039c00d307fd0034c01c400d308890034c027400d303bb0034c01a4017302f7005cc02e4018302fb0060c0304024302ff0090c23dc024304bd0090c18740a5900c184138030602e200c183d18030610da00c180bf81c92017304df005cc0f34017303d1005cc0f5401730417005cc0ffc01730305005cc1a5401730377005cc1e8401730121005cc0034018100698000801a609be006981e6801a6000e006986e1801a600b600698567801a606ee006980f0801a6104e00698297801a613d6006981eb801a607a6006981e7801a6080e00698073801a6104a006981e2801a607a2006984f6801a600e20069804e801a60776006986b1801a61112006981ad801a60ffa0069848a801a614a600698575801a6111a00698185801a612560069851e801a616ee006983fb801a6002e00698090801a6029e00698006801a6141a0069817f801a6130600698060801a60296006984a5801a6013600698058801a6017200698247801a6030e006981af801a2024301890090c137c024303cd0090c0f44024303d50090c105c024303ff0090c14440243052f0090c061402430ba10090c0eec024309eb0090c20940243088d0090c1a840243035b0090c294c024309f10090c0fdc024303050090c1a54024309310090c27b4024309ef0090c04bc024302ff0090c0304024308f70090c02cc0243052d0090c1c2c024305490090c0484026b03ed009ac2d5407cd012f81ad804be0a5e012f84fa804be0f46012f84cb804be01260acc8060c0eec0183052f0060c137c018303cd0060c294c018309f10060c0f44018303d50060c105c018303ff0060c0fdc018309f50060c0c14018306950060c2094018302ff0060c260c018308f70060c026c0183052d0060c25440183069b0060c188407d9009d82978027609be009d81e68027613da009d848a8027613d6009d85298027615d6009d84f98027607a2009d81ea8027618a2009d818580276060a009d834a8027613e2009d820b8027607fe009d8498802760a22009d84fa8027607ae009d81e980276060e009d83d5802761b46009d869380276147a02f68038c223400e303d50038c14bc00e303770038c056400e30b6b0038c1da400e3091b0038c0fbc00e3018d0038c226400e3000d068f4016e060a005b834a8016e0a5e005b826f8016e079a005b84f88016e07a2005b81ea8016e082e005b81ff8016e1262005b84fa8016e07ae005b81e98016e079e005b82038016e078a005b802d801c600e2009d840d802760562009d80158368200e3052f0038c27d400e309ed0038c27ac00e30b6b0038c00ac1b21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4870047c02fc011f00bd0047c1454011f00d50566401c613e200718498801c60a2200718529801c611fa007181e8801c607aa007184fa801c613da007184f5801c606ee0071840f801c6172a00718487801c61232007185cf801c607c200718370801c6014a007182d8801c6071200718066801c601b60071824b801c60836007182e8801c6030e0071838b801c6130600718519801c603060704802dc209400b70007002dc14bc00b703d7002dc0f4c00b703cf002dc000400b70dc3002dc0ddc00b70159002dc137c00b70407002dc0c1400b703cd002dc0f1400b70695002dc0f4400b70a53002dc27c400b709ef002dc27ac00b709ed002dc27d400b703d5002dc105c00b703ff002dc144400b7) (ReplayFast.packedGroup 2 0x276104a009d84368027607de009d8093802760f46009d80bf81112011f03d10047c0f54011f052f0047c27cc011f04170047c0ffc011f04370047c1aec011f09730047c18d4011f06950047c27c4011f09310047c1444011f09f50047c0f84011f07ab0047c1d84011f00ed0047c1224011f))))
def a12 : List (Nat × Nat) := [(6,0x3ab1c0cd6065d03f81f40e204d01800b403e01d), (45,0x55407802b813207103000c003a018), (52,0x1fe0e005f02b80e206002680c005c01d), (56,0x3ab1c0cd6065d07f83c01c00af03880c005a01d), (71,0x65d07f03e01c007103000f806002d), (78,0x6b034384001f20f4072035019809904201c40dc05001800b405201d), (92,0xcba55408083800f807103701800bc03001680a403a00e), (151,0x3f81f00e005f82b80e206001f00c005c02d), (154,0x2000fd07c83b81d60d4068033413208e), (158,0x8003f81fa0f907703901a80d006682e813208e), (159,0x76b06883340f8078), (160,0xfd07d83e4176099), (166,0x4001fc0fd07c83b81c80d4068033417e0ba05b02b8132084), (169,0xed66b032e83f81fa0f905f82b8152099)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18181bb8060602ca018180ac806061132018181dd8060610520181835c8060602b6018184c88060602f2018182288060608ee0181832c806060752018180248060609c60181823680606030205ba80f4c029403d300f300f4c311403d300ed04c54072e079201cb81e28072e0bda01cb83de8072e104e0b7a80b9c001c02e7019100b9c10dc02e706bb00b9c144402e70a9100b9c03dc02e703cd00b9c0f2402e703c500b9c016c02e7052f00b9c000402e70dc300b9c0ddc02e7019b00b9c05b402e7080900b9c210c02e707f900b9c211c02e709cb00b9c17a402e704e300b9c005c02e70a6d00b9c05cc0397000900e5c30a40397089f00e5c00ac03970da500e5c009c08ed01738288805ce07ba01738446805ce0792017381e2805ce0bd20173844e805ce11f601738297805ce0bda017380ca805ce104e017385fc805ce107a01738504805ce0c6a017386b9805ce01ce017380c6805ce12660173834a805ce0cd6017383d0805ce02e601cb85dc82b92033703cd00cdc0f24033703c500cdc05640337019b00e5c0f740397088d00e5c06740397000900e5c30a40397019f00e5c23fc0397090100e5c22fc03970c2300e5c2c2c03970b6b00e5c06340397093300e5c25c40397002b00e5c2b94039700ab023b4067e0012019f80a88067e079a019f81e48067e078a019f81bb8067e02ca019f84db8067e09ce019f80cf8072e16d601cb844f8072e005601cb823b8072e004e01cb80248072e015601cb85378072e0b7601cb82718072e030201cb80d08072e113201cb81dd8072e0282046c80d0c0f84034307ab02ea4067e136e019f847e8067e111a019f847d8067e104a019f842f8067e10d2019f843b8067e10ca019f86338067e0d72019f844382c6a033b03c900cec0f14033b082500cec17b4033b07bd00cec209c0fc1019b81e68066e0792019b84128066e06ee019b80528066e01e6019b80cb8066e0012019b86148066e1316019b82d68066e01c2019b80558066e1196019b82738066e12e2019b83ff8066e136e019b857f8066e0296048a80cbc0f34032f03c900cbc0f14032f082500cbc17b4032f07bd00cbc209c032f0bf900cbc2d8c032f07e100cbc17a4032f07f500cbc138c032f001705364064601ee019181e6806460792019181e28064600b601918003806460002019186e18064606ee019180ac80646103e019180c9806460322019781ff8065e082e019784ac8065e13a6019784ec8065e15fa019785b58065e1232019782738065e06b6019780ca8065e0012019780158065e166e0197801c8065e0092019783908065e0b76019784c68065e014a0197819f8065e000a055680cac2764032b09d300cac2564032b03c900cac0f14032b05ed00cac1ef4032b082700cac2bac16990193840f8064e111a019384108064e1846019385ca8064e118a0a6080c8c14440323005b00c8c207c032300f700c8c0f34032303c900c8c0f140323082500c8c001c0323052f00c8c000403230dc300c8c062c0323095900c8c25940323096700c8c2e5c032308bb00c8c27f40323063500c8c24640323069500c8c324c032303e100c8c1b840323093100c8c056c0323082700c8c264403230ae500c8c2b54032305ed00c8c02ac0323000903df4062e07ba018b80528062e103e018b81e48062e078a018b84128062e06ee018b80908062e02a2018b80048062e1852018b80c58064609ce019182dd806460092019184be8064602b6019180158064618ce0b6a80c5c23ec0317081f00c5c208c031707ff00c5c26dc03170aff00c5c12ec031708ff00c5c24040317014b00c5c058c03170b0b00c5c25c40c19017f81ad805fe013205fe8090c0f740243081f0090c0f24024303c50090c17b4024307bd0090c209c02430bf90090c2d8c02430a590090c08340243083b0090c039c024301630090c204c024307150090c02cc18bd00f7802d803de000e00f78297803de1b8600f781e8803de07aa00f7820b803de0c6a00f781ff803de0d2a00f78038803de017a00f780b6803de0a5e00f78060803de07a200f781ea803de082e00f781ff803de086e00f7835d803de0a2200f7831a803de13da00f7847d803de14a600f7847e803de13ea00f784f5803de13de00f781eb803de07a600f781e7803de079600f784db803de01aa00f781ee803de01ee012182018048609ce012180e88048616d6012181e4804860012012184b88048600560121803f80486010a0121823b804860802012182048048601560121863d804860ec203e0807bc0f4401ef03d5007bc18d401ef0695007bc14bc01ef09f1007bc105c01ef03ff007bc24c401ef0511007bc27d401ef09ed007bc27ac01ef0a53007bc00fc01ef0899007bc0eec01ef00ad004e400fe06b6003f81e8800fe07aa003f8297800fe13e6003f820b800fe07fe003f821b800fe0d76003f84b9800fe0c6a003f834a800fe13e2003f8498800fe0a22003f84fa800fe13de003f81bb800fe07c2003f83d5800fe1a42003f83b0800fe1306003f8058800fe0166003f8697800fe1a52003f82e7800fe1162003f8566800fe0f3a003f8210800fe007e00f7837a8131201ab052f006ac27b401ab0a53006ac26dc01ab03d1006ac0f5401ab0635006ac1a5401ab09f1006ac105c01ab03ff006ac24c401ab09f5006ac27ac01ab03d7006ac0f4c01ab03cf006ac0f2c01ab00f3006ac366401ab00ab006ac02cc01ab00bf006ac100c01ab01d1006ac2dac01ab0009006ac00ac12f900c184228358a017f09f5005fc27b4017f09ef005fc294c017f0721005fc000c130500bd81e8802f607aa00bd820b802f607fe00bd8288802f60a5e00bd84f6802f611f600bd8529802f611fa00bd84f5802f6104a00bd8567802f6031200bd8446802f6011e00bd80c2802f6113200bd81dd802f616be00bd8056802f610da00bd8093802f6150200bd83cb802f6088a00bd83f982532015b03bb0056c2264015b01850056c2234015b01890056c04fc015b094b0056c05040279) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c900b9c0f1402e7005b00b9c14bc02e7000100b9c370c02e7043700b9c144402e706bb00b9c05cc0303014900c0c25640303096500c0c259c030308bb00c0c2ea4030309fd00c0c2f0c0303097300c0c072c0303000900c0c30a40303097100c0c07a4030303dd00c0c060403df080900f7c1fe403df09cb00f7c17a403df04e300f7c00ac03df067700f7c009c08ed018185d48060611760181840080606112a018184b380606079a018181e480606104a018180c0807be09ce01ef83ff807be1b2e05de80c0c30a40303000900c0c22ec03030b9700c0c25940303082500c0c060403df0c9300f7c068403df015b00f7c02ac08ed018184468060618520181800480606079a018181e480606078a) (ReplayFast.packedGroup 2 0x26e0012009b84ec8026e13a6009b84ac8026e078a009b81bb8026e15fa009b85b58026e09ce009b80158026e06b6009b823b8026e0072009b80248026e0e42009b82488026e131a009b80b18026e0136018182878060602be099e80b9c001c02e7019100b9c2a4402e700f700b9c0f3402e7))))
def a13 : List (Nat × Nat) := [(31,0x1974aa80fe07c03800e206001800b405201d), (77,0x35717e017c0af038814006002d00e806002200e), (86,0xed60fe07e83e41dc0e406a033413208e), (94,0x19741fc0f007002bc13207103000f806002d), (95,0xd6065d2aa04b017c0af04001f40e206e01800b405201d), (96,0x6b032e82bc132091), (106,0xcba55407002f815e09003f81f40e206001800b403a018), (123,0x65d2aa03c013207103000c003a018), (144,0x1dacc680ff07e02bc13208403880b805a010), (185,0x7032aa03c013207103000c003a018), (191,0x10007903881b00a003c01800b405200c), (197,0x76b35818d0aa80ff07e03c01c00af04c82100e203001700b403a018), (201,0x1fe0fd078038015e09c), (202,0x6ae31a026405c010), (203,0x32e02f815e09904201fc0fa07101700b403a010), (205,0x1dacd6065c2aa03f81e00e005f02bc13208403f81c40dc03001700b403a018), (206,0xc680be05e026405c010), (207,0x1daccb80fe07e83c01c80be057826410807f03881b80a00300168074030011), (208,0x76b0b803f81f00710370140060029), (229,0x63404c821405c010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf86bd8003e01da000f80588003e019a000f85e28003e1ade000f839f8003e09de000f84b0815ea001305110004c245400130c350004c26bc001303e10004c2e44001303dd0004c0f7c001300f30004c2124001308370004c2094001305e70004c2b04001303990004c35bc001307c70004c152c0013071f0004c03b40013053d0004c2c3c18990007841b8001e104a000786a58001e1032000785f48001e18ee0007859d8001e1362000784e78001e1216000783ef8001e19fe0007809280f82000306bd0000c370c000303770000c0004000f00070004c14bc001303d70004c0f4c001303cf0004c0f2c001303c70004c178c0013000f0004c17ac001302530004c09540013022f0004c0fec001303c50004c1a54001303c90004c0f34001303d10004c294c001309f10004c27bc001309eb0004c27b4001303d50004c23f4001308fb0004c105c001303ff0004c24c400130009000ac05a4002b005f000ac0184002b0b13000ac30c4002b0227000ac0664002b023d000ac091c002b0bcb000ac2e8c002b0c37000ac295c002b035d000ac05b4002b021d000ac056c002b025b000ac2f6c002b0b4f000ac005c002b055b000ac00a4002b0065000ac01bc002b00e3000ac2c1c002b0a85000ac1e0c002b095b000ac1d3c002b0535000ac2b34002b06f3000ac0374002b003502e540026000e00098007800260bd6000981e2800260792000981e68002607a2000981ea80026082e000981ff8002604aa0009834a800260002000981178002604a600098297800261b86000980ac8002600e20009800a800260012002580b68009610120025856780096011e0025822080096111a002584418009611320a888004c14bc001305eb0004c0f14001303c90004c0f34001309ef0004c0664001309710004c0024004b03d10012c0f54004b09f30012c096c004b09730012c27c4004b02550012c1a54004b04170012c0ffc004b09310012c27d4004b09ed0012c294c004b03d70012c0f4c004b03cf0012c0f2c004b03770012c0594004b01590012c26dc004b00d50012c089c004b060b0012c0964004b003f0012c02e4004b088d0012c220c004b08290012c056c004b04410012c25f4004b00390012c0124004b07210012c16ec004b04910012c260c004b079d0012c058c004b00950012c057c13390015800380056001e001582f580056078a001581e480056079a001581e88005607aa001582978005613e6001586e18005604aa0015834a8005604a60015800080056045e0015820b8005607fe001580388005604b6001584b98005613e2001585298005607ee001584f68005611f6001580ac8005613d6001582518005611fa001584f78005602ca001584228005615d6001585898005618620015811e80056048e0015834c8005600f20015856780056011e001584468005611060015844c800560776001586cb800560d4200158544800560742001584048005602b6001580ae80056143e0015810e800561936001585e6800560096001584a6800560aa6001582a4800561a3a0015835a8005607da001585aa80f9a001f00070007c0004001f0dc30007c0ddc001f01650007c0564001f00150007c05a4001f000f0012c17f4004b03030012c0ffc004b04170012c0f54004b09590012c274c004b09d70012c0f44004b08fb0012c1d74004b08fd0012c2c4c004b03cd0012c30c4004b03150012c0f24004b01950012c138c004b03c50012c0544004b00090012c0d74004b062b0012c2bf4004b0ba30012c05b4004b081f0012c17a4004b0da50012c161c004b002b0012c005c004b00290012c0194004b006f0012c11d4004b06b30012c2a14004b0b7d0012c0d9c004b05350012c2fc4004b05050012c00d40a4d000f80b48003e00be000f80308003e0032000f800780096079a002581e480096078a00258273800960bda0025841382fe2001f00190007c2094001f052f0007c0f5c001f03d30007c0ddc001f03d10007c294c001f09f30007c27c4001f09ef0007c27b4001f00c10007c0f54001f08fd0007c2c4c001f08fb0007c07f4001f01d10007c105c001f04310007c30c4001f09b90007c2b74001f06950007c0ffc001f01ed0007c1a14001f016d0007c207c001f01430007c24c4001f05110007c005c001f03df0007c2f6c001f0b4f0007c29b4001f0d650007c0804001f088d0007c2734001f04810007c00a4001f00650007c01bc001f00e30007c2c1c001f0a850007c256c001f074f0007c14d4001f0acd0007c0374001f000f0012c00d40b95001982978006609be001980f0800661ac603cc800ac001c002b0001000ac370c002b06bd000ac03dc002b05fd000ac0c0c002b03ff000ac105c002b03d5000ac2754002b09d9000ac0f44002b0a5b000ac0f34002b03c9000ac0654002b03c5000ac0024002b0c29000ac25c4002b0015000cc20240033081f000cc1fe4003309cb000cc17a400330c19000cc138c0033002b000cc19dc00330027023b40056185200158004800560bfa001581ff80056082e001581ea8005607a2001581e6800560792001581e28005613a6001583ae8005613b2001584ac800560676001581bb8005602b20015857e8005616d6001581778005618e6001580158005606b60015823b80056004a0015801c80056009200158044800560b760015824880056070a001580b18005617e2001584cf8005602be001580b98005615220015804a80056131a0015846180056115200158431800560b8a001582398005611ae0015846d8005600320015800a8127a012b00950287405ce06b601738362805ce13b2017384e9805ce03260173848c805ce0aea017381f0805ce195e017383178263201ef0007007bc000401ef0dc3007bc016c01ef00f700b9c0f3402e703c900b9c0f1402e7017300c0c0ffc0303041700c0c27540303019500c0c002403030c2900c0c25c40303009b00c0c2024030307f900c0c272c030305e900c0c138c03030c7300c0c00ac0303067700c0c009c08ed) (ReplayFast.packedGroup 3 0x17800a8005e1aa6001780dc8005e0346001781e58005e0dfa001781e78005e10da001780e08005e13fe0017851b8005e150e001785418005e12da001780518005e1456001782ae8005e01b6001780bc8115a002b0511000ac0f84002b0099000ac0f74002b03df000ac03cc002b0849000ac2284002b0087000ac371c002b0d6f000ac29d4002b0479000ac03b4002b06ad06164003e1722000f82888003e07ba000f81ef8003e01e6000f84248003e106e000f84198003e1a9e000f848a8003e09f2000f861a8003e135e000f81f08003e1a8a000f804c8003e127a000f85a58003e196a000f84488003e0012000f82028003e0796000f81e78003e07a6000f851b8003e150e000f85418003e07ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb910007c1444001f03dd0007c2124001f00070007c0f7c001f00f30007c20dc001f08250007c003c004b0c670012c339c004b09af0012c0f84004b00170012c0f5c004b07c70012c0f4c004b0d530012c0f3c0795001782888005e135e001781f08005e06e60017804c8005e127a001781ee8005e07be001780798005e10920017841b8005e0a7a) (ReplayFast.packedGroup 0 0x1f))))
def a14 : List (Nat × Nat) := [(0,0x554078018003a018), (3,0x76b32e83fc1e00e105f02640e206e01800b0038010), (4,0x1c0ccba5d007f03841a80be05e026412208403880c005e01c), (7,0x70332e95501e00e407082f815009904201c406002f01600a4038010), (10,0xeac70332e83f81f80f8078039010807101800bc05201f), (11,0x3819ac4cba0fe07e03c01c80e106a027813209004201c406002f01600a4038010), (12,0x3801600ae04c818005c010), (74,0x4a00ce04901800a404c011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f81e5800fe1606003f805d800fe019a003f806d800fe07c2003f82cb800fe19a6003f81e3800fe1a0e003f82f780a32006b0b91001ac1444006b03dd001ac0544006b0017001ac00b4006b03df001ac03cc006b0849001ac339c006b09af001ac0f84006b0035001fc0f5c007f0bd3001fc1f1c007f03d3001fc02d4007f05e9001fc0f3c007f03c5001fc0f2c007f03c7001fc1014007f057b001fc239c007f06fd001fc100c007f0bf5001fc25e4081100358288800d602a20035800b800d619ce003584d7800d607c2003585c8800d607ba003581ef800d601e600358424800d6106e00358412800d60a7a003582d8800d601da00358058800d61ade003582f4800d6006a003f8445800fe0fc2003f801c800fe156e003f81e5800fe079e003f84ff800fe146e003f8688800fe1b6e003f8278800fe0106003f83ad813d200730389001cc03cc00730099001cc0dcc00730d7b001cc197c00730369001cc05dc0073048f001cc052c120d003585c8800d60a22003581ee800d610920035829e800d60b620035806d800d6019a0035805d800d6016a00358058800d601da003581c4800d602a20035800b800d6162a00358673800d601e600358427800d6106e00358212800d60af600358133800d6078e00358473800d60796003582bc800d6079e003586bd800d612f2003584ff800d6146e00358688800d6178a0035827a800d607ee00358581800d6196e04f08016c24f4005b08370016c2064005b0df50016c3624005b0bab065a4005e106e001784128005e13ee001786338005e079e001784738005e0796001782028005e143a05e68003c20dc000f0d490003c001c002f016d000bc005c005b04070016c0f3c005b03d30016c27ec005b09ff0016c28dc005b09f70016c2a1c005b07c30016c0f5c005b00250016c35f4005b04270016c14f4005b0d8b0016c36dc005b05110016c03b4005b03dd0016c16c407c1001780b68005e00120017841b8005e10920017800b800b6084e002d81eb800b614a6002d84f7800b613d6002d859d800b607a6002d84da800b6162a002d85b2800b6031a002d8440800b61112002d81e7800b617a6002d85a6800b60796002d805a800b60bda002d81e3800b60926002d8202800b60b06002d83ac800b60dfa002d829c800b617ea0430800bc2124002f016d000bc1444002f00170016c05ec005b08ff0016c2404005b08bf0016c2d64005b0a530016c2b6c005b03e10016c00b4006b07ab001ac36dc006b00ed0586400b6183e002d84da800b60a7a002d8288800b607c2002d849e800b61092002d80b6800b6106e002d86a5800b61032002d840e800b60fbe002d8218800b61216002d86b5800b61116002d85c381b82002f0511000bc05b4002f0009000bc20dc002f0025000bc0f7c002f0029000bc24f4002f0cb5000bc2224002f0b15000bc0634002f0881000bc2294002f0b4d000bc0f84002f05ed000bc005c005b0d670016c2c8c005b04310016c00ac005b0d5903ed400ae1092002b839b800ae005a0dd2800bc1444002f0009000bc00a4002f0837000bc24f4002f0cb5000bc2204002f03e1000bc2c54002f0b4d000bc0634002f0b65000bc0f74002f03df000bc2124002f00170015c354c005701b90015c068c005703cb0015c1bf4005703cf0015c0704005703d30015c27fc00570a370015c311c005703d70015c2c0c005700ed03084005e0052001780048005e162a0017841b8005e169a001782f68005e0a220017849e8005e196a001784408005e07c2001780c68005e16ca001781ef8005e1092001784508005e1b8e001783e38005e1ade0017823c8005e002e002b8076800ae02c6002b8680800ae079e002b81e5800ae078e002b8202800ae137a002b8201800ae0b06002b868b800ae0c5a067a8014c20dc00530a130014c2844005309af0014c06340053083100224009610360dc48003c0024000f08370003c1af4000f05250003c2e44000f00070012c13cc004b04070012c0f3c004b03d30012c27ec004b09ff0012c28dc004b09f70012c2a1c004b0e030012c0f5c004b0ce70012c109c004b053d0012c3714004b0d530012c1444004b09310012c30f4004b03dd0012c0f7c004b0a830012c03b4004b0cf50012c19cc004b04f10012c13fc004b075b0012c06a4004b0d4f013b4001e1722000780048001e10920007800380096084e002581eb8009614a6002584f78009613d60025859d8009607a6002584da8009619ce0025858a80096031a0025844080096079e002585e98009607960025805a80096078e002586a980096001e002582f6800960b0600258202800960dfa002583ac8009617ea00258201800960ab204308007c0f5c001f03d30007c0f3c001f03cb0007c2cec001f09eb0007c294c001f08370007c353c001f0d510007c2d34001f04050007c1564001f08910007c179c001f04090007c0e64001f054b05fa40026106e00098412800261402000984b28002612ce00098463800260fd60009858b80026079e00098538800260796000982f3800261216000986a781012000f0b910003c1444000f03dd0003c2124000f00070004c0f7c001300f30004c0024001f09fb0007c22fc001f0b590007c0f3c001f0ce70007c3294001f03cb0007c03b4001f0d6f06a9400261722000982888002607ba0009842480026000e000981ef8002601e60009841b80026104a0009835e800260012000f84738003e09f2000f8007800960a66002582c18009607860025850e80096139e00258547800961922002582f0800961102002580eb800961ade002581f08009601da0a4c8007c0584001f08370007c20cc001f0d4d0007c1ff41699000985c8800260a22000981ee800261092000980038002607be0009807980026106e0009841280026001e0009800480096034a00258633800960392002584e7800960dfa00258648800961102002580e780096036e002586238009601da0d6e8004c353c00130d4d0004c09bc001304db0004c222c0011) (ReplayFast.packedGroup 3 0x35841b800d6104a00358288800d6006a004980bd8012613f60049845d8012616b2004985298012615b6004981e78012619ce004983708012607960049865280126078e0049807680126007e0049840c8012607be004986b7801261b6e004982f4801260af6004980418012600fa0049865180f12007f09cf001fc20a4007f05e7001fc1f940809003585c8800d60a22003581ee800d6109e00358424800d602a20035800b800d6106e00358412800d6005a003581ef800d601e60035801a800fe1402003f84b2800fe12ce003f8463800fe0fd6003f84f6800fe165e003f8492800fe12aa003f858b800fe079e003f85e0800fe0a7a003f82ee800fe189a003f80bb800fe024a003f826e800fe14e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1510002c005c000b09ed0002c339c000b09ef0002c213c000b08370002c2094000b05e70002c15ec000b03c50002c1014000b07cb0002c239c000b04030002c1564000b00990002c1024000b06470002c0f04000b01050002c189c000b03e50002c0014009305950024c158c0093015f0024c060c022900358424800d602a20035800b800d61722) (ReplayFast.packedGroup 1 0xb03d70002c0f4c000b03cf0002c0f2c000b03c70002c2cec000b08810002c2e44000b08490002c0634000b0bd30002c0334000b00b50002c02c4000b))))
def a15 : List (Nat × Nat) := [(2,0x6b032e95501c20be04e02640e203001780b0038011), (3,0x32e95501e00e105702640e20300160070030010), (4,0x1c209904280b0038010), (7,0x1ac0cba5f909703841a009904881b806002f016007c03800e), (11,0x3841aa0be04c824005801c), (18,0x1fe0e407082fc132010), (20,0x32e83f81e00e106a826407c030), (21,0x32e95501fc08003f81e40e203e01b80c005e029), (22,0xcba0ff07203841a8099038814006002c), (26,0xe0665d2aa038417c099038814006002f0160070030011), (28,0x6b1094027413207f03e81e40e206e02800c0052011), (31,0x2fd04001c20be05c028005801c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb59000fc1fa4003f08bd000fc05ec003f03af000fc1444003f0849000fc05b4003f0837000fc2094003f0819000fc375c003f081b000fc2074003f0065000fc1b84003f088d000fc2e24003f0a8d000fc1a1c003f0a63000fc2e0c003f05e7000fc0ff4003f057b000fc061c003f04e5000fc05e4003f03c5000fc2adc003f09c5000fc0f24003f0409000fc1c0c003f0401000fc019c003f035d000fc007c00df07770037c1e6400df035902614019614a60065829e801960a22006585ac8019607c2006584808019611fe0065860f8019613f6006580bd80196194a006586b580196016a00658270801960c6604008025c1444009708370025c20940097002d0025c0f7c009700370025c2594009709670025c27b400970b2f0025c249400970bc10025c1774009701250025c2c0c009707ab04f2400de0a22003781ef800de109e00378424800de127a0037841b800de0a4a0037865a800de16ca003780c6800de1102003781ee800de07c20037801a800de13e6003785e9800de0f8e003783e2800de01da00378055800de016a0037845a800de116e003784bb800de15be00378249800de081600378389800de12fa00378513800de06ae0536801ac2124006b053d001ac16c4006b00ed001ac02d4006b00cd001ac036c006b0763001ac2b7c006b0b03001ac21ec006b0879001ac2334006b05af001ac0e14006b0387022b400a6106e00298508800a6103200288002c001c000b0ab90002c0544000b08370002c2094000b06bd0002c2e44000b00170002c0014006b04f3001ac00fc006b018d001ac2204006b0819001ac362c006b0035001bc109c006f03d7001bc294c006f09ef001bc27b4006f0bd3001bc0f4c006f04a1001bc02c4006f03cf001bc101c006f03c5001bc13a4006f05e7001bc1794006f07e5001bc239c006f06fd001bc0e64006f03c3001bc139c006f086d001bc2fd4006f0123001bc13f4006f0969001bc0f9c006f0745001bc1484006f015d001bc1a64074100358412800d6106e00358279800d6007e0035840c800d61b1600358440800d6031a003580a8800d6002e003585c8800d60a22003581ee800d607be003581f0800d6006e0035801a8012e13f6004b85298012e194a004b81e78012e0162004b82038012e078a004b82748012e0bce004b84738012e007204e6801bc20dc006f0825001bc0524006f0965001bc259c006f08c7001bc1fac006f09ed001bc2c5c006f0c0b001bc25c4006f0bc1001bc1374006f0a71001bc02ec006f00cd001bc036c006f0b03001bc334c051100358412800d6106e00358279800d6007e0035840c800d60a22003581ef800d61722003581ee800d61b1600358440800d6031a003580a8800d6002e0035835e800d60a4a0035801a800de07ae003784f9800de13e2003785e9800de07a600378076800de079e00378203800de078a00378274800de0bce00378560800de0dfa0037861e800de0ce6003785fa813f2006b0825001ac20dc006b04f3001ac00fc006b0881001ac1444006b03e1001ac2064006b03df001ac2e44006b03dd001ac362c006b018d001ac0544006b0017001ac1af4006b0525001ac14f4006b05b1001ac03b4006b00b1001ac00d4006f088b001bc00e4006f07e1001bc2b1c006f0d5f001bc101c006f0ac1001bc0f3c006f0c3d001bc240c006f09ff001bc28dc006f04f1001bc19cc006f075b027f400d6172200358288800d607ba00358412800d6106e00358279800d6007e0035840c800d61b1600358440800d607c20035829e800d60b620035806d800d6019a0035805d800d6016200358076800d602a20035800b800d6162a00358673800d60712003581ef800d6031a003582f3800d604d20035813b800d6078a0035861e800d6113e00358481800d611ce00358203800d60fa200358143800d604e2003581e7800d6010a003586bd800d613fe0035827f800d6178a0035865b80fda000b00070002c0544000b00170002c2e44000b0ab90002c0f44000b03d50002c105c000b05230002c20dc000b08250002c2124000b084f0002c00d4000b03d90002c109c000b03d70002c294c000b09f10002c27b4000b0b3b0002c0f4c000b002d0002c339c000b0b150002c0634000b08810002c0f3c000b0bd30002c0f2c000b00ed0002c02d4000b0005001bc222c006f07e1001bc0124006f0679001bc012c006f05e9001bc0f14006f0405001bc2adc006f08e7001bc1bf4006f0d05001bc21b4006f0bf5001bc0fbc006f0859001bc1b6c006f0123001bc1024006f0671001bc112c006f00370032c25e400cb014b0032c1e340c7d004b859d8012e1102004b84248012e031a004b85e98012e019a004b805a8012e0162004b81eb8012e07a6004b81e78012e0796004b84278012e02a2004b835e8012e0f96004b8025801960786006582f280196078a0065802f82ada009703d70025c0f4c009703cf0025c0f2c00970b3b0025c063400970a530025c27b400970b150025c2ae40097002d0025c27bc009709f30025c213c009708490025c24f4009701510025c0f44009703d50025c20dc0097004b0032c017c00cb00610032c05c400cb08f70032c1bf400cb01310032c1ec400cb0c130032c136400cb08350032c163400cb01770032c14c400cb04090032c0dec1a6d006181cc8018607ae006181e980186079e006184f68018613de0061852980186106e006184128018610da006185fa801860246006182048018612d200618040801860842006180198124a00bf03d7002fc0f4c00bf03cf002fc058400bf0559002fc116c00bf0409002fc1bf417e9004b81cc8012e106e004b84128012e09d2004b85638012e0dfa004b804c8012e10da004b83238012e0246004b84b481082009304270024c0f5c009303d30024c0f3c009303cb0024c2cec009308810024c0634009309ed0024c27cc009303d10024c0f54009303df0024c0f8400930d6f0024c25ac00930aa30024c17a4009303c50024c1014009304090024c1bf417e9) (ReplayFast.packedGroup 3 0x4382f38010e078a004384278010e1092004382498010e15be004382138010e07ae004381e98010e079e004384f78010e13e2004384f98010e07a2004381ea8010e0a260043820b8010e0a46004380258010e0cf2004385288010e194e0043814a8010e0b12004387098010e0712004382048010e086a004380198010e0a320043802181082009704270025c27cc009703d10025c0f54009703df0025c25ac0f89001f84278007e02da001f82888007e0096001f80bd8007e16b2001f85298007e15b6001f800f801be0f56006f86db801be01da0ca4800fc1af4003f09fb000fc0f3c003f03cb000fc0f1c003f05e3000fc294c003f0adb000fc0fcc003f053d000fc2404003f08ff000fc307c003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f84f7801be106e006f8274801be0eb2006f837e801be1a0a006f8273801be10da006f836d801be15c2006f8091801be153a03c08021c109c008708490021c2f4c008700cd0021c02d4008700ed0021c27c4008709f30021c0f44008703d50021c105c008705230021c1a24008700430037c0a8c00df03e10037c0f8c00df096b0037c19e40b69) (ReplayFast.packedGroup 0 0x6f859d801be1102006f8014801be14a6006f84f6801be162a))))
def a16 : List (Nat × Nat) := [(2,0x32e95501e00e105f02b813207101800b0038018), (15,0x3819974aa80e106a02fc132071030014006002f0160070030011), (20,0x19741e00e106a826407c030), (26,0xe066b1072021010007f03e81e40e205001f00c005e011), (27,0xe0665d2aa03f81c80e106a0264108071030014007c0300178070030011), (33,0x3811974aa80fe07e03e01a80b804e02000e203e01800bc038011), (36,0x76b38119742fc0fe07e038413c09d04c81b805e02c), (37,0x1dace0465d07f03f010007903881b807c030), (47,0x6b032e97e425c0f007082c415c09d04c82400dc03001780a403e00e), (48,0x3581974bf257e2aa04b81c20d4066027413206e01800bc03e00e), (50,0x3819974aa810007283841a80ba05b026410007101f00c005e00e), (55,0xd6065d2fc155025c0f0070827413206e01f00c005e02c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79002ac01bc00ab0d8b002ac2e4400ab0837002ac144400ab03dd002ac0f7c00ab03e1002ac1b8400ab00a5002ac0de400ab00a3002ac0154015309fb0054c2b6c015303cf0054c2c0c015304070054c01640153002100734028e071200a381eb8028e13da00a385e98028e07a600a380668028e01b600a381e78028e092e00a382038028e0e3a00a383968039a00ab0b91002ac144400ab03dd002ac01e400ab006f002ac0f8400ab0389002ac0de400ab06e1002ac0f7c00ab0d8b002ac20dc00ab0825002ac14f400ab00550051c2cbc014709250051c302c014701770051c0334014700db0051c167c0b5d005585c88015607ba005581bc8015600f200558037801560dc2005581f08015607be005586c58015602ca0055841b8015619ce0055858a8015601460055802c8015600420055807380156080e00558054801560f660055803f80156010a005582788015609fe005585a18015600aa01a88051c362c014708b90051c30f401470d7b0051c06ec014707b305a6401e6104a0079840c801e6139e007982f3801e60352007986ae80f12003f093d000fc2e44003f0165000fc0f44003f03d5000fc20dc003f0849000fc007c00f30427003cc0f5c00f30a53003cc27c400f309ef003cc27b400f30b3b003cc0f4c00f30013003cc26d400f30ce7003cc2c5400f3018d003cc220400f303cf003cc128400f30bd3003cc0f2c00f300b3003cc02d400f300cd003cc036c00f303c7003cc01e4014706dd0051c02240147007d0051c020c014700870051c2dac014705810051c15ec014703c50051c245401470b4d0051c1ff4014703990051c0f24014704090051c1e6c014708f9020040226084e0089859d802261102008980c68022613e2008981eb8022607a2008981ea80226082e0089829180226106e0089831f802260b12008981c480226014a008981bc8022608360089824b8022602f2008981bf8022612da0089841a80226158a008981f28022602ee00898382802260b26008980618022606ca0089837a8146200f30427003cc2cec00f3018d003cc212400f30881003cc2f4c00f300ed003cc0f5c00f303d3003cc0f3c00f303cb003cc27b400f303dd003cc0f7c00f303e1003cc35bc00f30379003cc012c00f301f5003cc00840f59001f84248007e127a001f85c88007e0a22001f81ee8007e014a001f81bc8007e003e007981eb801e614a6007984f8801e613da0079859d801e607a600798009801e619ce0079858a801e6031a00798440801e6079e007981ef801e617a2007981f0801e6079600798066801e601b6007981c4801e60f8e007981e3801e60a520079820d801e60b3e007982bd801e60d2a007980bc801e60b5e007980bb81422003f0b91000fc1444003f03dd000fc0de4003f00a5000fc2124003f0837000fc14f4003f001f003cc05ec00f309fb003cc23fc00f30901003cc22ec00f30b59003cc0f3c00f30c1f003cc339c00f306e1003cc0f8400f303cb003cc26d400f30ca5003cc0e2400f300ed003cc02d400f300db003cc145c00f3041b003cc125c00f301f5003cc05e400f30187003cc00ec00f303df003cc35bc00f3002103d6400ee1032003b85a9800ee10aa0abe800fc2e44003f03dd000fc0de4003f00a5000fc24f4003f0837000fc2094003f0013000fc01bc003f03df000fc1eac003f03e1000fc0e24003f001f001dc1304007701e3001dc0334007700db001dc033c0077041b001dc1abc00770179001dc21e40077073f001dc249400770b15041a4007e00de001f83d58007e07be001f85c88007e07ba001f81bc8007e1092001f845c8007e150e001f84258007e0fda001f802c8007e079e001f86428007e010e001f80108007e0796001f86738007e0f5a01f48009c24f4002708370009c2094002708190009c371400270c770009c26c4002709cf0009c32d400270d0b04854001e1426000784f58001e0052000782138001e0a22000781ee8001e06f2000780098001e007601f48002c20dc000b00010002c001c000b0ab90002c0014003f016d000fc00a4003f001f003cc01e4011304270044c0f5c01130a530044c27b401130b3b0044c0f4c0113002d0044c2c54011308810044c0f3c011304070044c0f14011304e90044c179c01130c8b0044c1d64011306fd0044c341401130bc70044c1b6c0113086d0044c2fd4011308570044c048c01130a9d0044c119c0113042f030a401e6127a007980b6801e6104a00798288801e600f2008980bd8022613f60089848080226117a0089844b8022616b2008985298022615b6008981e780226080e008981e28022609d2008982f3802260fca008981cc80226170e008981d0802260dc2008986528022601da008986db802261bae0089840e81a6200f30511003cc05b400f30837003cc00b400f30d8b003cc0f7c00f3006f003cc0f8400f307ab003cc012400f303d7003cc27b400f303d3003cc2d9400f303cf003cc1f1400f30407003cc30f400f303c5003cc179c00f30bc702f4401be1102006f862d826ba009305110024c05b4009303e10024c00cc009309650024c259c00930b2f0024c302c00930bc10024c03b4188100338288800ce07c20033829e800ce02da003385b2800ce07ba00338686800ce01da00338066800ce01b6003384c3800ce0ec60033845b800ce16060033851c800ce10f60033843c800ce0c9e003381e7800ce0c4a0033851e813f2003f016d000fc00a4003f093d000fc2ae4003f03d1000fc0f54003f0837000fc2094003f0001000fc2124003f084f000fc007c006704270019c144c006703d70019c294c006709f10019c27bc006709ed0019c2cec006703d30019c00b400670b150019c2d940067018d0019c2204006703cf0019c2f4c006700ed0019c02d4006704930019c010c006703990019c2f1c006700490019c29440067006f0019c0f24006704010019c384c006705770019c3314006704090019c1a34006708590019c00cc00f3011f003cc293c00f30465003cc041c0781) (ReplayFast.packedGroup 3 0x1ff003cc0f7c00f307ab003cc0f8400f301e3003cc033400f300db003cc0e2400f300cf003cc106c00f306af003cc05e400f30879003cc1cfc00f30925003cc2c5410690055840c80156121a0055848c80156157e005580c38078a003f0151000fc27dc003f0867000fc22fc003f0877000fc284c003f09eb000fc2844003f0a1d000fc0f3c003f0b0f000fc109c003f05dd000fc0634003f0819000fc179c003f0943000fc1444003f03c5000fc30f4003f03df000fc341c080d000785c88001e104a000780038007e003e0055802a801e6084e007981eb801e614a6007984f6801e607a6007981e7801e6080e007981e2801e60bce007982f6801e61116007981cc801e60a960079838f821b200ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9858a802a6031a00a98440802a6103200a981e7802a617a600a981f0802a607be00a981e5802a6019a00a9806d802a6071200a983e3802a6078e00a98294802a60b3e00a9820d802a60af600a9834a802a60b5e00a980bc802a602ee0508803cc2e4400f303dd003cc0de400f300a5003cc24f400f30837003cc209400f30055003cc01bc00f3) (ReplayFast.packedGroup 1 0xa985c8802a60a2200a981ee802a606f200a98052802a6109200a9849e802a600f200a981eb802a613e200a984f6802a6167600a981e9802a619ce))))
def a17 : List (Nat × Nat) := [(2,0x1974aa80f007082b813207103000c0058018), (3,0x65d2aa03c01c20be05702640e20300168070030010), (9,0x7f83901c20d405f0264038010), (15,0xcba0e106a82b81580a00388140038011), (25,0x70335883e01c80e106a02fc15c0a004202000fe071037014006002e), (29,0x3fc1f40e106e035017c0a0), (36,0x70335899741f00e4070835017e0ae05002000fe071037014006002e), (42,0x35883fc1f80e4070835017c07102800f006002d), (55,0x7f03e41c2099), (60,0x1dacd620e4070835017c099038814006002d), (68,0x3b51c08cba17c0bc04b01fc0fc07083781a009903f01c406002d), (81,0x1ac0cba0fc07c035015c0a004c82000fe07d03c81c40dc06c01e00c005c010), (84,0x70332e83901c20d405f02640e205001800bc05a01c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2980aa800a60c2a002983bc800a612ea002981b8800a60a420029803381b52004b084d0012c0e64004b08370012c0f7c004b03dd0012c0f84004b01a10012c0e24004b00990012c0334004b05510012c197c004b04e10012c05dc004b0bdf05ff4001e109a000782138001e0a22000781ef8001e07ba000781f08001e034200078058800e2000b08370002c0004000b03d10002c0f54000b00050003c001c004b016d0012c00a4004b093d0012c0094006f0ab9001bc0124006f03d7001bc294c006f09f3001bc27c4006f09ef001bc27b4006f0b3b001bc0f4c006f003b001bc2c54006f0b65001bc0634006f0881001bc0f3c006f0d8b001bc3814006f0bd3001bc03b4006f00b3001bc0334006f00db001bc00dc00ef0407003bc0f1400ef05e7003bc2f1c00ef05e9003bc30f400ef0065003bc144400ef0679003bc022400ef0ca7003bc16d411b9006586c58019607be006583e280f82006f0d8b001bc20dc006f0b65001bc25c4006f03d1001bc0f54006f06dd001bc00dc00cb004b01f04012600020049800280126004a0049855c8012602a2004980038012602da0049801480126127a004980b280126106e00498213801260a7a00498288801260092006580bd8019613f60065847f8019612020065845d8019616b2006581e780196183e006581f08019612e200658032801de080e007781e2801de0bce00778445801de0732007785c3801de0a9a007781ee801de0dc2007780bc801de014a007781bc801de071200778626801de01b6041a8032c144400cb0b590032c0f8400cb09010032c23fc00cb0c1f0032c0ebc00cb034b0032c0ec400cb09a30032c05ec00cb016d0032c00a400cb093d0032c20dc00cb08250032c388400cb05170032c206400cb0dd70032c206c00cb081d0032c02d400cb0a550032c019400ef0aad003bc1bbc00ef0885003bc1b8400ef04ed003bc251400ef0c79003bc0f9400ef09dd014740126084e004982888012602da0049841b80126007600498037801260f56004981ef8012600ee004986c58012200ef006f003bc07fc00ef00b5003bc14f400ef0427003bc212400ef084f003bc00dc00ef0149003bc2cbc0a2d003b849e800ee106e003b8412800ee1032003b840d800ee103a003b837d832d2004b00070012c05b4004b00290012c20dc004b003b0012c0f5c004b0a530012c27b4004b0b3b0012c0f4c004b0025003bc2c5400ef0889003bc0f3c00ef0d8b003bc2d3400ef03cb003bc17b400ef03c7003bc0f1400ef0583003bc101c00ef0bc7043e400ee000e003b80b6800ee0052003b849e800ee106e003b8213800ee0a7a003b81a5800ee0a22003b801d801de075e007781d8801de13f600778480801de1176007785ac801de1346007781e7801de00ee00a98203802a6078a00a98073802a60bce00a98645802a60bda00a98445802a6170e00a984198006e003600a981bc80f7200ef0901003bc23fc00ef0c1f003bc2d6400ef0511003bc05b400ef0029003bc24f400ef09b5003bc388400ef0819003bc375c00ef081b003bc207400ef087d003bc019400ef0885003bc1b8400ef0c79003bc2fac1215003b8213800ee0a22003b80b6800ee0052003b841b800ee004a003b86c5800ee00de003b83d5800ee07be003b801d801de00920077845c801de1096007783f6801de00b20077856882d920077006f001dc109c00770511001dc1eac00770d8b001dc00a40077093d001dc3744007703cf001dc0f2c007703c7001dc007c0077088d001dc20c400770b71001dc2d9c00770b8702c14007e084e001f82888007e07be001f83d58007e1b16001f829e8007e00b2001f84578007e1172001f85818007e1c0a001f84668007e11a205168003c0594000f08370003c2094000f0b910003c001c003f0151000fc2ae4003f001f001dc24f40077003b003bc137c00ef00a9003bc0f5c00ef0a53003bc27bc00ef09ed003bc2cec00ef03d3003bc25c400ef0b15003bc063400ef0881003bc206400ef03cf003bc362c00ef0407003bc2f4c00ef03c5003bc02bc00ef05e7003bc2b0400ef088b003bc30f400ef07e1003bc116c00ef0a8f003bc32e400ef0c13003bc244c00ef0835003bc163400ef00f9003bc055c00ef011f003bc13f400ef08df003bc1a3400ef0155003bc15dc00ef0485003bc01dc080100a985c8802a602ca00a9841b802a6084e00a9829e802a60a2200a981ee802a600f200a98052802a606f200a980bd802a613f600a9847f802a6120200a9845d802a616b200a981e7802a60dc200a981f0802a6080e00a98626802a6071200a981e2802a601b600a9820d802a60bce00a980bc802a6111600a981cc815320077093d001dc2e44007703d1001dc0f5400770837001dc21240077084f001dc00ec015304270054c0f5c01530a530054c27c4015309ef0054c27b401530b3b0054c0f4c01530ce70054c2c540153018d0054c2204015308190054c0f3c01530bd30054c0f2c015300b30054c02d4015300cd0054c036c015303c70054c02a4017306dd005cc022401730083005cc01f401730087005cc2dac0173057b005cc0f14017303c9005cc102401730b430200402a6084e00a981eb802a607a600a981e7802a6079600a981e3802a6109200a985e9802a601b600a98076802a613da00a981ee802a607c200a981ef802a61ade00a98052802a606f200a98025802a6071200a98494802a6010600a98010802a616d600a982bd802a6083600a981e2802a6080600a980bc802a6079200a98204802a60c360400801dc212400770b91001dc20dc00770511001dc0f74007700a5001dc0de4007700a9001dc05ec007709fb001dc23fc00770901001dc22ec00770b59001dc294c007703cf001dc307c00770ce7001dc0f84007706e1001dc078c0077053d001dc0e24007706ef001dc061c007700ed001dc02d4007700db001dc145c0077041b001dc05e40077003b005cc0f7c01730d6f005cc24a401730083005cc2dac01730943005cc328c0789) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2981e6800a6079200298274800a61a9e002981e2800a60bce0029801b800a6073200298445800a6106e00298412800a6139e002983f0800a611ce0029800b800a6103200298563800a6127a00298014800e6075e003981d8800e611fe00398557800e608c200398505800e6023e00398099800e6027200398346800e614e200398489800e60aee0039807d800e6075a0039834c800e60c2a0039843f800e6020a003981c78237a006f0399001bc20dc006f0825001bc1fac006f0b170538400a6104a002984e7800a6110200298473800a60dfa002981cc800a6079a0029826f800a6106e00298673800a6162a00298682800a610da0029836d800a60246002983b7800a6126a0029854e800a609c2) (ReplayFast.packedGroup 2 0xa98274802a609ce00a9856382b5a00ef0dd7003bc20740d310049801c80126127a0049837e80126006e004981cc80126106e0049801d8012610da004983c4801260ede004984c780126126a0049823380126020e004982908185200730d4f001cc20dc00730a13001cc35dc1ae5))))
def a18 : List (Nat × Nat) := [(2,0xcba554078038415c0990388180060018), (3,0x1ac41fc0fc07c027413207103700c0052011), (13,0x1dac1f80f8068028012208e03880c005a029), (15,0x6b132e95501fc0fc07c03c01c807101f00c005e02d), (18,0x3b598d01fc0fc07c038415009d04c824010007103700c0052011), (20,0x19701e00e105f02b813208e03700b0038011), (27,0x708274132085), (28,0x70835415a099), (29,0x1fe0e4070835017e099), (36,0x72038417e0ae056827413208e), (50,0x1dacd6065d07f03f01f0080038817807c030), (59,0xff07082fc166099), (84,0xbf00e505e02e0058028)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d834c800b6103e002d8037800b6108e002d80b6800b60472002d8412800b611fa002d8250800b6196a002d858a800b6031a002d8452800b61696002d8218800b6002e002d81cc800b61a2e002d81d0800b603ba002d80ed800b603be002d80ea800b6143e002d85f3800b61972002d80bb820d2002f0d8b000bc06bc002f01b1000bc068c002f01b5000bc06cc002f01ab000bc1a54002f0c3d000bc2a54002f0389000bc29ac002f0375000bc034c002f00ef000bc03c4002f0435000bc17cc084d0009811c80026106e000984128002611ca00098274800260792000981e68002600120017855c8005e002e002d80bd800b613f6002d85ac800b614a6002d81e7800b6084e002d829e800b60796002d8498800b6007e002d8202800b61032002d82f3800b61116002d8003800b60fc2002d83ff81362002f0009000bc0544002f00170016c2094005b08e50016c13a4005b03c90016c0f34005b02390016c20dc005b08fd0016c00b400ef0d8b003bc01bc00ef04a1003bc01dc015f088b0057c0e64015f00370057c2c94015f09cf0057c1f84015f09b70057c2c54015f018d0057c2aa4015f0cc50057c0e84015f06990057c2f7c015f0bcf0057c109c015f053d0057c001c015f02df0057c0b74015f02e30057c0b84015f02a50057c16cc015f00ed0481401de104a00778472801de09d2007781e4801de079a00778004801de02a20077800b801de005a00778037801de1b160077811c801de106e0077835e801de0a4a007782f3801de04fe00778142801de050200778141801de080a0077834a801de01ea007781c4801de0796007781e7801de07a600778500801de13fe0077851b801de14ba00778541801de07ae00778646801de136e0077858a801de1606007784b8801de01da00778058801de017600778066801de01b600778213801de04ce00778137801de19ea00778339801de07ee007786bd801de04f60077813c801de178a0cb68004c2094001308e50004c13a4001301670004c002400ef09fb003bc0f3c00ef03cb003bc1ebc00ef0405003bc20b400ef088b02f340026106e00098004801de191a00778106801de104a00778472801de09d2007781e4801de079a007780b3801de0d7a00778292801de11fa007784db801de00260077858a801de018e007786c5801de00de00778422801de0f5e007780ec801de034e007780ed801de03be007780dc801de0392007781e7801de198a0077804c801de113a007784ff801de146e00778543801de03aa0077803f81052000b08370002c2094000b00010002c1af4000b0005003bc0f3400ef03c9003bc137c00ef03c5003bc179c00ef088b003bc0e6400ef0037003bc322c00ef00af003bc059400ef00c3003bc05b400ef00dd003bc17b400ef0a1d003bc213400ef084f003bc032c00ef08ff003bc240400ef0b59003bc2abc00ef054d003bc01dc01f3012b007cc1a7401f30b11007cc047c01f3014b007cc2aec01f30103007cc042401f30467007cc046401f30b8b007cc122c01f3004d007cc02ac01f30c6d007cc07fc01f30b0b03314032e111600cb849e8032e18f200cb81e68032e09be00cb84278032e02da00cb80b28032e006e00cb84248032e079200cb801d8032e179200cb80378032e031a00cb807b8032e09c200cb806a8032e09ce00cb82db8032e06b600cb84ba8032e06e200cb85648032e00a600cb8065803e6099a00f98052803e6014200f98053803e60d8209e6806ac00dc01ab0837006ac2a3c01ab00d5007cc34fc10d900f78445803de127a00f7863c803de007600f78037803de094200f7801b803de073200f78412803de101600f78079803de01aa00f7850f80e8201e7016b0079c05b401e703cd0079c1fdc01e701110079c138c01e70a310079c055c0cdd00e384248038e079a00e381e48038e078a00e381ef8038e07ba00e382608038e0b5600e380768038e09c600e386b782ed2006b084d001ac109c006b0511001ac0f7c006b03dd001ac00d407c100dd801b80376106600dd836f8037611120c1c8061c0594018700370061c0e640187088b0061c0f34018704df0061c2124018703c90061c20dc018708250061c2e44018709cf0061c1f8401870c350061c2064018700c3006ec054401bb0a1d006ec116c01bb093d006ec035401bb03af006ec0ec401bb0901006ec2abc01bb0461006ec153401bb012b006ec1a7401bb0133006ec04dc01bb04ab006ec293c01bb0433006ec119401bb0a9b006ec042401bb04d1006ec1b6401bb0a65034c40356151e00d5849e80356079a00d581e480356078a00d582f480356114200d5801b80356111600d5841b80356162a00d5843680356197200d5825f80356140e00d5841a8035601fa00d580ab80356023e00d5830a803560d1a00d582c6803560aee00d582708035609c600d583688035606ba066e8061c0f14018700370061c30d4018705e90061c2284018708250061c273c018708190061c22040187018d0061c222c018708370061c1f8401870b910061c0e64018705ed0061c06f4018708330061c2bc40187054b0061c1c7c0187001b0061c2eec0187086d0061c0d3c018705110061c19e4018704170061c05ec018706cf0061c109c018705230061c2e6c01870b050061c02e4018700870061c16240187037906e4402e6161600b985dd802e6109200b983a9802e601d200b9805a802e6125e00b98625802e615ca00b982da80ce2015f03cd0057c0f24015f03c50057c179c015f00370057c322c015f03990057c222c015f04df0057c2124015f08370057c2094015f04e90057c3524015f0d4f0057c1bf4015f084d0057c213c015f00290057c05b4015f00390057c24f4015f0c790057c0124015f08ff0057c2d64015f0aaf0057c01dc015f00a90057c0584015f00070057c282c015f0b0b0057c047c015f068d0057c29c4015f05770057c053c015f00fb0057c138c015f06990057c0f9c015f00410057c0444015f0adf0057c237c015f004d0057c052c0915) (ReplayFast.packedGroup 3 0x9f3003bc27c400ef0bd3003bc0f4c00ef00ed003bc02dc00ef00cd003bc036c00ef03cf003bc100400ef0409003bc0d7400ef0d85003bc0d3c00ef0c87003bc1b3c00ef063f003bc162400ef0787003bc19a40a19003f86c5800fe084e003f829e800fe0a22003f81ee800fe07c2003f81ef800fe0b62003f8076800fe019a003f83e8800fe187a003f8581800fe04d6003f843d8193a005b08090016c20dc005b08430016c35cc005b081f0016c01bc005b016d0016c08e4005b0d490016c0f24005b03cd0016c00b4007f017b001fc294c007f0adb001fc36dc007f0427001fc03b4007f0511001fc1b841949002d8404800b6106e002d8421800b61ae6002d849e800b61756002d847d800b60ff2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf847e802be094200af865a802be162a00af80c6802be114a00af803b802be073200af868b802be074200af850f802be151e00af85e6802be197200af8436802be1a7600af84a6802be08c600af81d9802be076e00af807e818a200ef03d1003bc0f5400ef0417003bc148c00ef0d8b003bc179c00ef03c5003bc0f2400ef003f003bc0f5c00ef) (ReplayFast.packedGroup 1 0x2be101200af841b802be108600af86b9802be127a00af85d5802be11f600af83fc802be0d3200af840f802be00de00af8423802be02da00af811c802be104a))))
def a19 : List (Nat × Nat) := [(2,0x554078038415c0990388180060018), (4,0xaa80f007082f815e09903880c005801c), (11,0xcba0fe07e03e017409e04e024010007101f00dc038010), (22,0x1c20bf05782640e20300160070030010), (26,0x35883f81f80f8072021010007101f00c005e011), (31,0x1ac4cba0fe07e03e01c80b604f027010007102800f806001c), (59,0x19741fc0fc07c03901740b604f027010007102800f806001c), (87,0xcba0e407082fc15e099038814006001c), (92,0x3a01ac01fc0fc07c033019008003901c40c805e02a00f806002f01680a404400e), (106,0x19701c80e106a02b015209d04c81b806002f), (110,0x1c20bf04e826412208e), (113,0x1daccb80fe07e03e011c08404001c40a003e01780b403800e), (121,0xcb80e406a02fc16e0b3056027413208403700c005e00e), (123,0x65c07203841a80bf05b82b013a09903700c005e00e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6950004c24c4001304370004c27d4001309eb0004c27bc001303d70004c0f4c001303cf0004c0f2c001308250004c179c0013028b0004c09f4001307e50004c247c001301ad0004c36740013026d0004c1da4001302970004c0024011707cd0045c2464011708290045c20ac011706bb0045c056c01170ab70045c021c011706310045c01340a39000985ed80026123e000980d68002607a2000981ea80026082e000981ff800260a220009821b800260c6a000982978002613ea000984f58002613e2000980048022e0312008b80098022e0d76008b83d58022e010e09e48009c243c0027090d05cf400260536000982f380026078a000981e88002607aa0009820b8002607fe00098288800260c6a0009834a800260a5e000984f5800260dc2000983e3800260fae0009803d800260102000981498002605220009868980026073600098345800260e460009859381a32000b08250002c0004000b00050004c0024002700130045c210c011707f90045c1a64011700c30045c23fc011709d30045c2404011704170045c148c0117008b0067c0f34019f03c90067c0f14019f05e70067c222c019f039905574022e103e008b80378022e0472008b80578022e011600cf84258033e0fda00cf83c980caa018708090061c20dc018708430061c35cc0187093d0061c2eac018708fb0061c1fe4018706990061c207c0187006f0061c211c018701650061c08e4018708250061c23f401870b150061c128401870cb50061c0634018708a50061c022c018703cd0061c0f24018703c50061c179c018703990061c0e8401870a1f0061c2a3c01870bcd0061c32e40187086d0061c34ec0187094d0061c1db4018703b30061c0edc018700fd03144022e103e008b80378022e02da008b811c8022e015e008b845c8022e00b209f48009c0594002708370009c2094002700130045c05440117008b0061c0f34018703c90061c0f14018705e70061c222c018703990061c00dc018709cf0061c1f84018707ff0061c02ec018708ff0061c240401870a0b0061c04cc0a9900bb841b802ee104a00bb8445802ee0fc200bb8554802ee139e00bb8440802ee006e00bb81cc802ee005a00bb849e802ee047200bb847e802ee162a00bb8250802ee198a00bb81d0802ee0d3200bb8495802ee17be00bb8436802ee097e00bb85db802ee01fa00bb84a6802ee0c2a00bb81c8802ee071e08de8045c004c0117084d0045c00b4011702390045c030c0117017b0045c23fc011709010045c22ec01170b590045c294c01170adb0045c307c011704270045c14f4011709710045c1444011709310045c0f74011703e10045c1b84011703790045c337c0117008b005dc078c017700b3005dc02ec019f00cd0067c036c019f03df0067c0344019f00cf006fc2c0c01bf050b006fc1abc01bf0cd3006fc173401bf03e5006fc0d9401bf064b02764030e002600c384268030e005a00c3811c8030e104a00c3847e8030e016e00c384f68030e167600c380638030e162a00c384408030e155200c384488030e094200c380618037e18ea00df86628037e073200df834c80e820187002d0061c004c0187084d0061c02dc018703d70061c0f4c018703cf0061c0f2c018703c70061c2cec018708810061c08e40187005d0061c362c0187018d0061c2f4c018700db0061c0334018700b30061c27b4018700c70061c224401870b150061c26dc0187093d0061c059c018705e70061c0f14018703c90061c3584018704030061c15ec01870c3d0061c030c01bf00cb006fc144401bf0089006fc01fc01bf0401006fc034c01bf008502044034e005a00d3811c8034e094200d380638034e155200d3858a8034e127a00d3841b8034e104a00d3847c8034e00da00d386598251a019703dd0065c0f7c0197037900104030e167600c384408030e1b1600c380c68030e17a600c3806d8030e019a00c380598030e01da00c384f68030e13e200c384f98030e07a200c381ea8030e00ca00c382888030e0cf200c380448030e0b6a00c3865580a82016f0427005bc01e40a21001380b38004e002600b781e6802de079200b780ce802de078a00b784458179a0027002d0009c08e4002708370009c004c016f017b005bc27ec016f08ff005bc22ec016f0b59005bc294c016f0adb005bc0f3c016f0c8d005bc23ec016f0427005bc14f4016f034b005bc1444016f0931005bc0f74016f03e1005bc1b84016f00a5005bc0de4016f0389005bc337c016f0219005bc03b4016f00cd005bc036c016f03df005bc36dc016f041b005bc167c016f0497005bc1664016f0021005bc0dfc016f06af005bc1a04016f00e7005bc140c016f0613005bc1024016f0ca3005bc2dcc04e5001380168004e127a0013811c8004e106e001384128004e11fa00138009802de00de00b78250802de016e00c384458030e073200c3801b8030e0fc200c3858a8030e155200c386628030e074200c3834c8030e125600c385ef8030e10da00c3825f8030e176e00c3807e8030e129a00c3830a8030e072200c381c78237a016f0837005bc02dc018709650061c259c0187090b0061c211416f500b78016802de002600b786c5802de00de00b7849e802de047200b780b3802de106e00b78646802de018e00b784db802de196a00b78422802de0f6a00b780d2802de031a00b780d8802de034600b780da802de014a00b781bc802de071200b781b9802de144a00b7804c802de187a00b78209802de01da00b78066802de091a00b7806f81d8a005b08370016c2e5c005b0a13010640026106e00098412800260012002d8404800b61086002d83fc800b61756002d86b9800b60d32002d8016802de109a00b78057802de079a00b781e4802de078a00b78274802de0bce00b783f2802de073200b78557802de11fa0d168057c2024015f08370057c210c015f0d730057c207c015f006f0057c05b4015f02390057c02bc016f017b005bc294c016f0adb005bc36dc016f0427005bc03b4016f0511005bc1b841949) (ReplayFast.packedGroup 3 0x4208068c0f2401a308a30068c0f3c01a308250068c01ec01a300810068c100401a3077302044033e02a200cf81c48033e073200cf84518033e13ea00cf84f68033e09d200cf85638033e0fce00cf832f8033e02ee00cf84838033e141600cf80a58033e02de00cf85508260a0117088b0045c2094011708a30045c1f840117052f0045c0f5c011703d30045c0f3c011703cb0045c0f1c011707dd0045c101c011707d70045c022c019f04050067c247c019f05810067c01ec019f00810067c07b4019f077302184022e1146008b84128022e0bd2008b82f68022e00f6008b80408022e123e008b817a8022e0ee602f28004c14bc001309f10004c0f44001303d50004c105c001303ff0004c18d40013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b831a8022e0d2a008b84988022e0a22008b84fa8022e13de008b81eb8022e07a6008b81e78022e0796008b81e38022e0d7a008b81ee8022e17a2008b822f8022e0712008b80588022e011600ef8067803be080e00ef83eb803be01a200ef85b5803be0bc200ef81e1803be156e00df84128037e013200df832f8037e0c8e00df80bb8037e12d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8b820b8022e07fe008b821b8022e0dd6008b84458022e104a008b84518022e1052008b80c68022e0fc2008b82978022e13d6008b84f68022e1922008b81cc8022e13e2) (ReplayFast.packedGroup 0 0x22e000a008b81e88022e07aa))))))
def a20 : List (Nat × Nat) := [(2,0x2aa03c01c20990388180060018), (4,0xcba55407803901c00be057027013207103000c005801c), (9,0xed60ff072035017c07c), (22,0xe106a82f815e099), (69,0xcba55407e03e01e00be057027413207103000c0058018), (87,0x65d07082fc15e099038814006001c), (91,0xd620e4070835017c099038814006002d), (93,0x1c80e105f02bc13a099), (97,0x1c80e105f82bc13207101800b4038018), (101,0x1dac1fc0fc07c02000e206e01f80c005a029), (103,0xd6065d2fc155016209d04c82000fa07903881b8058011), (104,0x65e2fc83fc1a809d04c80fc05e01f), (105,0x7f03e01c80e105f02f01760b70578270132084), (111,0x2bf15502500a004c825010007903a01c40dc05001780a4022004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1852680f8a015708a30055c209401570c930055c0594015700a70055c250401570bad0055c222c015708290055c0634015707e10055c14bc015703d70055c0f4c015703cf0055c0f44015709f10055c0f54015704170055c18d4015703ff0055c1a54015704370055c1444015709310055c1bac01570a290055c02c4015700ab007ac101c01eb02b1007ac078401eb01bd007ac2bac01eb035b007ac0dcc01eb0099007ac006c01eb048f007ac062401eb0821007ac052c01eb0af9007ac023c01eb0657007ac021405ed00ab81e8802ae07aa00ab820b802ae07fe00ab8288802ae086e00ab8451802ae104a00ab8649802ae02ca00ab8053802ae128200ab8445802ae105200ab80c6802ae0a5e00ab81eb802ae07a600ab81e7802ae079600ab81e3802ae1bb600ab8055803d60bda00f582c0803d6078a00f58043803d601a206ba8055c228c015708250055c324c015701650055c029c015709410055c222c015708290055c2bac0157091d0055c02ac01eb0189007ac18ec01eb0af9007ac21b401eb0087007ac01f401eb0aef007ac2904057d00ab8451802ae104a00ab8649802ae175a00ab80b2802ae014e00ab8297802ae07ae00ab81e9802ae08be00ab800d802ae01ce00ab806880aaa014f08a30053c222c014f08250053c2bc41439000b80048002e02ca000b80028002e0a5e000b84128002e0002000b82f38002e12be000b81458002e078a000b81e48002e079a000b84f68002e0102000b83b48002e10da000b80058029e123200a783e68029e053e00a780438029e159e00a784468029e077600a786cb8029e123600a783738116a0017028b0005c20940017029b0005c03d40017000b00d6402060a5e008182f380206078a008181e480206079a008184f68020612be008181eb8020607a6008181e7802060796008181e380206132600818523809b20017052f0005c179c001703c50005c0f24001703cd0005c27c4001703d10005c0f54001704170005c0ffc001703f70005c0a2c001709ef0005c26d4001709ed0005c0a64001706950005c21240017095f0005c1da4001702970005c002c010300a70040c2ab4010300ab0040c02cc010300b50040c3274010306cb0040c113401030c070040c34d4010302930040c00f4010300870040c020401f303e7007cc0fb401f3029f007cc0a4401f3061f007cc2ac40d1900f582f3803d6078a00f581e4803d6079a00f581e8803d607aa00f5820b803d607fe00f58288803d60a5e00f584f6803d612be00f58413803d615d600f5848a803d6154a00f583fe803d6148e00f5813a803d604da00f5800d803d6031200f58009803d6053e00f580438023a001300050004c2094001300010004c002401eb03cd007ac0f2401eb04df007ac0f1401eb04e9007ac179c01eb0995007ac1f9401eb091f007ac1f8401eb0829007ac17b401eb0ac7007ac1f9c01eb0c29007ac319c01eb008b007ac226401eb0919007ac367c01eb009f007ac225401eb0de305334027e104a009f86338027e0732009f83f28027e1a2a009f80808027e01f6009f84368027e024e06188045c247c011708250045c1f94011707e10045c1f9c01170c670045c137c011703c90045c0f14011705ed0045c213c011708290045c0634011703990045c212401170c930045c2dac011709410045c03bc011705b70045c1384011705950045c1de4011706a30045c156401170d330045c02d4011700530045c022c013f04cd004fc1554013f0755004fc1754013f0791004fc132c013f041d01994022e09c2008b83518022e0792008b81e28022e0bda008b835e8022e0bca008b81e18022e0732008b84248022e0116009f81ff8027e082e009f835f8027e12a6009f84ea8027e01be009f83498027e0f6e009f83aa8027e013e05008077c209401df0c930077c247c01df07e50077c1f8401df07e70077c319c01df03990077c24ac01df076f0077c2ffc01df07090077c1dc401df03a50077c042c01df094f0077c0e34022900df84248037e07c200df81ee8037e0baa00df81c48037e016200de8045c209401170c930045c319c011703990045c2124011704370045c144401170d9b0045c1bac011703dd0045c02d4011700cd0045c0dcc011700990045c271c011705c70045c1384011701770045c1dbc17fd00098002800260a5e00098412800260002000981e88002613e6000984f88002613d6000984f68002613ea000981ea80026082e0009831a8002607fe0009834a80026086e00098288800261262000980048022e1116008b84518022e1922008b83f08022e1052008b80c68022e011600ef80c2803be113200ef848c803be126600ef835d803be159e00ef86cc803be12e600ef8076803be01de00f5807a803e6056200f98041803e600fa00f9815a803e6168602be807ac228c01eb0695007ac24c401eb0d07007ac106401eb0085007ac0bec01eb0b45017b403be0a5e00ef81eb803be07a600ef81e7803be0fba00ef8203803be0f9a00ef8157803be123e01c28045c0004011700050045c00240117088b0045c2094011708a30045c20a40117018d0045c14bc011703d70045c0f4c011703cf0045c27bc011709eb0045c27b401170c910045c2e9c011707e10045c0f44011703d50045c105c011703ff0045c1444011704370045c18d4011709f50045c27c4011709f30045c1bac0117008b0077c062401df0af90077c25cc01df00ef007ac03c401eb0407007ac1f6401eb0d07007ac020c01eb007d007ac0ad401eb0b43015f403c607a200f181ea803c60a5e00f184f9803c612e600f181cc803c6114600f1820b803c607fe00f1831a803c613ea00f184f6803c613d600f184f8803c6078a00f18274803c6158e00f182f4803c60f2200f18610803c61a0e00f18436803c601da00f183b7803c605ee00f18042830ea01df03d10077c0f5401df052f0077c27cc01df09730077c0f5c01df03d30077c0f3c01df07dd0077c101c01df07d90077c021c01df02af0077c247c0385) (ReplayFast.packedGroup 3 0x183007ac1c140f6100ab8005802ae114600ab8412802ae000a00ab8649802ae001200ab80b2802ae014e00ab8445802ae105200ab80c6802ae0fc200ab81cc802ae0eba00ab8344802ae015600f581e6803d6079200f5826f803d6078a00f580de803d6109200f585b5803d60bda00f58450803d615d600f5807a803e60c7600f98410803e610da00f98577803e6148200f9858e803e6005e00f98271803e6029e0652807ac212401eb03cd007ac228c01eb0825007ac324c01eb0bad007ac059401eb00a7007ac006c01eb0511007ac0ffc01eb0417007ac275401eb00b1007ac02d401eb09c7007ac317401eb04e1007ac01ec01eb0b430271402c6109200b184f1802c6125e00b18052802c60f6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d1007ac0f5401eb0417007ac0ffc01eb0437007ac1bac01eb0511007ac14bc01eb09f3007ac228c01eb0825007ac324c01eb0165007ac029c01eb088b007ac20a401eb018d007ac0e6401eb045f007ac0f7401eb00a5007ac0de401eb0389007ac106c01eb0497007ac05e401eb0187007ac0dfc01eb054d007ac28cc01eb0515007ac05c401eb) (ReplayFast.packedGroup 0 0x1eb))))
def a21 : List (Nat × Nat) := [(4,0x15501e00e405f02b813207103000c0058018), (5,0x15501e00e405f02b81380990388180060018), (64,0x7002f81380990300078038018), (69,0x31a15501f00e005f02b815a0a004e82640e206002800c0052018), (79,0x3f01f20e407002b41500a004e8264120084), (83,0x6a82b013a099), (85,0x2aa03e01e00e405f02b813207103000c0030010), (88,0x3b49ab82e00fc07c027413208003880c005e02d), (111,0x3b595f8aa80fc07c028013209404001c40a003001780a4022004), (119,0x7c038017c0b7056828013a099), (120,0xcba5f807e83901c00b1057027813a09904001fc0f207103000c0058011), (122,0x19742f817807e03e01e00e407002f813a09904801c40c002d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250035c049c00d7046b0035c111400d701130035c200c0891005381dd8014e08e2005380a08014e171e0053825e8014e024e086c8020c294c00830d0f0020c1a5c13c1003d8297800f60bce003d81e2800f60792003d81e6800f613ea003d8424800f602da003d814e800f6159e003d82ce800f6103a003d840a800f60126003d8148800f60526003d855582b32003b016d000ec205c003b089905674002e0a5e000b82f38002e078a000b81e48002e079a000b84f78002e136a000b84fa8002e1092000b813e8002e02da000b814d8002e0016001d853e80076035a001d86ce8007604da001d85ed80076003a003d8484800f602b6003d86a0800f60296003d85c6800f61492003d83df800f602be003d8026831b2003b026d000ec0a6c003b05e7000ec0f14003b03c9000ec0f34003b03d1000ec0f54003b0417000ec0ffc003b052f000ec27d4003b09ef000ec27c4003b0299000ec1a54003b0849000ec05b4003b03d7000ec0f4c003b03cf000ec09d4003b0631000ec0264003b00b5000ec014c003b0073000ec191c003b0d8f000ec366c003b0421000ec2ecc003b081d000ec0a4c003b0291000ec181c003b001d001ec0104007b035d001ec0da400d5000b82f38002e078a000b81e48002e079a000b81e88002e07aa000b82978002e13e6000b80b68002e031a000b840b8002e184e000b83ec80a7a001300050004c14bc001308250004c0004001300090005c05ec001708ff0005c274c001709010005c22fc001708bb0005c294c001704170005c18d400170b0b0005c0f34001703ff0005c1a54001703c90005c137c001705110005c24c4001703c50005c179c001709950005c2dac0017088b0005c2504001708290005c01ec0017018d0005c002c007b0701001ec02d4007b092f001ec2b94007b0c83001ec24cc007b084b02d94002e0002000b80028002e0a5e000b80048002e14a6000b81e68002e0792000b81e28002e0bce000b84458002e104a000b84ca8002e1052000b80c68002e0fc2000b845f8002e1176000b84a08002e16d6000b803d8002e02f6000b84e98002e082e000b81ff8002e0c6a000b834a8002e1262000b82888002e09be000b847f8002e1202000b85858002e09d2000b83ee8002e158e000b83f38002e1852000b83188002e0116000b805a8002e030a000b83c5824ca001300050004c2094001300090005c05940017000b001ec222c007b08a3001ec0e64007b07e1001ec20a4007b00a7001ec00f400fb0919003ec226400fb0a91003ec01f400ff03cd003fc0f2400ff04df003fc0f1400ff007f0041c054401070c290041c367c0107045b0041c17a4010706f90041c01ec010700830042c2254010b0de305334020e079a0083826f8020e109e0083835e8020e0792008381e28020e0bca008381e18020e1132008380b28020e014e008380c68020e1146008384128020e10da008380b88020e140e008380ab8020e0106008582888021607fe0085820b8021612a6008584ea802160f6e0085869c802160b8200858271802160e96008583bb8021613320085805a802160cb60085854981ee2010706bd0041c0f34010703c90041c0f14010705e50041c0f0c010701850041c228c010708250041c24cc010703df0041c0294010703790041c24a4010704c10041c138c010700b30041c27041a71007f81e6801fe0792007f81e2801fe09be007f80c2801fe02ca007f8053801fe14b6007f8445801fe104a007f8451801fe1052007f80c6801fe0fc2007f80de801fe0bda007f81ad801fe15e6007f84a0801fe16d6007f8450801fe00f6007f861f801fe1bc2007f8074801fe016a007f8497801fe00fe008382888020e07fe0083820b8020e09d6008384f38020e01fe06cc803fc063400ff0ac3003fc24cc00ff03df003fc029400ff0963003fc266c00ff09e3003fc024c0c11007d80b2801f6014e007d8445801f6104a007d8451801f61052007d80c6801f60a5e007d81e8801f61612007d8567801f607aa007d820b801f607fe007d821b801f60d76007d803e801fe0562007f8042801fe00fe0083817b8020e168602fa801ec0024007b0165001ec002c007b00a7001ec296c007b088b001ec2094007b08a3001ec20a4007b018d001ec1f84007b0005001ec1d74007b0689001ec324c007b0941001ec02ac007b0151001ec30a4007b045b001ec020c007b03cd001ec0f24007b04df001ec0f14007b0849001ec213c007b0b6b001ec01ec007b00cd001ec0624007b0821001ec30fc007b00ed001ec1444007b03ff001ec105c007b06bf001ec254c007b09d5001ec1a4c007b0091001ec02d4007b06c3001ec2b7c007b003d02804024612a60091842480246125e0091823d8024608fa0091854b802460f6e0091805080246012204ca8076c0f3401db04df0076c213c01db08490076c063401db01650076c0f8401db0af90076c159c01db00db0076c03b401f300b5007cc2a5401f305d9007cc384c09c100db823d8036e0f3a0a96803dc0f3400f704df003dc1de400f7007b006dc138401b70b43027140336109e00cd84248033602a200cd8043803360a2200cd81ff80336082e00cd835f8033612a600cd84ea80336016200cd834980336016a00cd83618033615be00cd801e81402010f08490043c228c010f08250043c324c010f01650043c029c010f03990043c222c010f03e10043c0f74010f00a50043c0de4010f03890043c16ac010f047b0043c138c010f00db0043c32ec010f041b0043c05e40a99008384518020e104a008386498020e02ca008380538020e1282008384458020e1052008380c68020e0a5e008381e88020e13e2008381ea8020e082e0083831a8020e07fe0083834a8020e0a22008384988020e1452008380668020e01b60083807a8020e0312008384108020e15f20083803e8020e011e008381588020e010a0083803f8020e05ee008385a180bea00fb0165003ec029c00fb0ddb003ec021c00fb0083003ec01f401f302b5007cc2d0c057d) (ReplayFast.packedGroup 3 0x3c90005c0f34001709ef0005c27d4001709b50005c002c004f001d0013c29f4004f01ad0013c3674004f026d0013c2f6c004f003d0013c056c004f0d410013c2e34004f07bf0013c009c009b004d06a1400f60bce003d81e2800f60792003d81e6800f6003a003d853e800f6035a003d80c2800f607a2003d81ea800f6082e003d81ff800f60a22003d8145800f60a5e003d84f7800f6136a003d84f6800f613e2003d8529800f60fca003d814c800f60d2a003d8424800f612be003d80b6800f6104a003d8484800f604ea003d8318800f6016a003d801e801ce0312007381dd801ce0d42007385d0801ce008200738029801ce08ce00738035801ce13c2007384d3801ce08d20073809681a6a00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81b001ec2ccc007b081d001ec1e44007b05e1001ec1024007b0685001ec21b4007b0539001ec1e5400c5002781e88009e07aa0027820b8009e07fe0027821b8009e0a5e002784f98009e02da002780c68009e102e0027800e8009e0d76002783758009e12e607d88005c05b40017052f0005c179c0017028b0005c09f4001703c50005c21240017) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d3001ec0f3c007b03cb001ec0f1c007b06bd001ec1f74007b05ed001ec14cc007b01d1001ec0f0c007b051f001ec0dcc007b00b5001ec019c007b0d8f001ec366c007b) (ReplayFast.packedGroup 0 0x7b016d001ec0f5c007b))))))
def a22 : List (Nat × Nat) := [(4,0x55407802f815c0990388180060018), (5,0x2aa03c01c00bf057027013207103000c005801c), (14,0x32e84041f20f007002fc0c0030), (19,0xcba101078038017e07103000c005e00e), (30,0x1d58e066b03579974aa80f807203801bc0d405f82c415c0ad054028013a09904a024010807903881b80c806002a014006002f016004001c004), (32,0x3b59ac0cba0ff07e83e41dc0de06a02fc15a099), (41,0x10007e83e41c80d405d82b4132084), (53,0x8003e41e80c905f82dc140099), (61,0x32e035015c09e04e826407e01f), (67,0x76b32e03f01f00e0054827413209004001c40a003e01800bc05a00e), (72,0x6ae0b803e01c009d04c82000e206002800c005e02d), (102,0xed265c2aa03f01f00e0054827413208003881800a003e01800bc05a011), (109,0x5c01c008003c81c40dc066030014006002d), (118,0x76b32e04041f00e006a02e015c07c03881800bc05001f00c005a011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1820 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1820 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1820 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1820 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1820 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1820 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1820 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1820 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1820 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1820 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1820 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1820 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1820 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1820 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1820 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1820 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1820 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1820 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1820 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1820 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1820 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1820 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1820 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1820 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1820 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1820 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1820 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1820 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1820 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1820 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1820 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1820 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1820 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1820 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1820 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1820 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1820 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1820 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1820 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1820 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1820 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1820 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1820 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1820 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1820 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1820 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1820 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1820 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1820 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1820 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1820 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1820 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1820 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1820 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1820 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1820 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1820 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1820 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1820 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1820 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1820 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1820 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1820 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1820 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1820 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1820 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1820 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1820 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1820 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1820 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1820 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1820 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1820 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1820 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1820 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1820 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1820 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1820 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1820 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1820 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1820 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1820 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1820 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1820 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1820 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1820 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1820 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1820 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1820 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1820 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1820 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1820 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1820 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1820 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1820 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1820 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1820 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6208) : outRef i%2≠0 → outRef i/2<1820 ∧ newAt (outRef i/2)=i := by
  by_cases he0_48 : i<3072
  · by_cases he0_24 : i<1536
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
  · by_cases he48_72 : i<4608
    · by_cases he48_60 : i<3840
      · by_cases he48_54 : i<3456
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
        · by_cases he54_57 : i<3648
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
      · by_cases he60_66 : i<4224
        · by_cases he60_63 : i<4032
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
        · by_cases he66_69 : i<4416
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
    · by_cases he72_84 : i<5376
      · by_cases he72_78 : i<4992
        · by_cases he72_75 : i<4800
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
        · by_cases he78_81 : i<5184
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
      · by_cases he84_90 : i<5760
        · by_cases he84_87 : i<5568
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
          · by_cases he93_95 : i<6080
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
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6208 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6208 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6208 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6208 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6208 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6208 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6208 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6208 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6208 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6208 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6208 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6208 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6208 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6208 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6208 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6208 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6208 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6208 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6208 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6208 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6208 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6208 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6208 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6208 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<6208 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<6208 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<6208 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<6208 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 28, newAt (1792+i.val)<6208 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1820) : newAt i<6208 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
