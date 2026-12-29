import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xadeeb6ead70f703dc4fbf3dcd5e65dfd5c157115c363b55cd5728eef3bf149c3c0d6c6adeab6dad6d308333ab7927f9179292d5d54b1d3df5236b7852303c74c883c3ada6b57468c22a465c226465ab68ad5ab5526e83b40ec8cc233043b12924219086021608545c707d038a11e832b else (if page < 2 then 0xafd2be2af06b9eae42b80adcab6053094c35315c1770653f650154024bd92f24bc6bc0adfeb71ad7cf1f3c78e153820e136d60c61313daf86fb5b4e6d36bbfadfab7016785a7168c5e0177dc0a6fd1bec6a05a7d69ec33569e42366aa423206581956a0019169e2bb4aebaba4ae6ab8c else 0x904e2fd8c067cb87ae1e99f221e89f161e79cda0b382c60b08dee35687521d0952e4be93020998f7a25c84ea2e98bb62e6898e25f898625b896a1a686961a485061438509fb0819e06681959c967299d7672d9d8afdebc4aeeabb3ae0eb75affabc360f6bfdaf0970e5c697195c71caf)) else (if page < 5 then (if page < 4 then 0x9e9e633a96a584963a583962e44a913644f912644c8b81c3570ddc3270e9c3989de276a7d29f189d21f387caa3d87be160a7ba15ea78a0bc82eea0b82e2a04a80da936a71a9b6a666966961a5a6975a599996846a31683c0006664a0fa8455f457d296de8d25a4569b5a523f7909e3fc else 0x2cf0b362cd0b2c2c68af12b159a0a77da6c7909e217811dbd76adda3765dd8b75c5cf97389cd6730dc91716db686c1992a5e2d62f53994074ce12f846d4f3a3370c6629789cd223c5e312303d10cec237066e9cea73e9d0ab9ab21a53a95aab2294da566ac7ab26b0ca3aaab1a05e7a9) else (if page < 6 then 0x7479d0f7435d086d0db3d6cf1b3a6cddb366cd1b326b79add6b71ad76b55ad36b01abe6af1ab45ea567259a9667518945d517145a51614475119443510544050f14394e8535f4d1d24d4909211481d2063ab8ea93a40e8f3a34e853a00d88360cd813588d5c3508d3734ccd20344cd12 else 0x7fa648387561ac86aa1a782da09d81b6068818e00f7fadfc47ee20707ee5faa77f164677c5b1d4cd5d9e46cdab046c5d847339b182974a5b729daac6a14e004fa97f35df8c424b516c145349c027149c44515644590d64144e509142409b4236c38b08681830598149b0f6c2f7745dcb))) else (if page < 10 then (if page < 8 then 0x3e709e23208ece520ea2191d0e4c51fd4820fe10288cb1aeeac767d5ac2eb0aabfe73e9c369ffa7fa9fdabcaaeeab12ac2935e4d6924a9fba7ea9f9aa62a947e8261fa01a608a5f261ea01692aa00292995be557a45e79a95928bb91ce495922e48f9c3270ba2a248d9c2a8a19c06486 else (if page < 9 then 0x7a39fde78413d456e558870490b1b0c0f225324c5340f4ec8004c01126756b351c13a749457e974d8b457601d5e7575cc8731dc7f71f9b4a7799d9b01c9ae87865e1aa6a1bcd78f5e33b0f2c36b0bac2db0aac29b0a2c27b09ac25b092c2201041748b2605b9a685178b2aa6ba996a33 else 0x97365ce83062c48b16647112e6cb9b0e13083aa0d383021fa82fe0c69b066c5a4260efa66e2a08a522af81761039b86a189d3ea1388da2329bb9e77863202b9a05c09346c40fb0e973391898564af5e466d89d4cb0ce4902cf5d207846147938683f7f8638600e9e5a3ef81b387e440e)) else (if page < 12 then (if page < 11 then 0x85ea5a7a4820498121f2faa4a9533e541ae3740b692fd958e25014b605ed59390a89633c4e7ba84ca28c156d02643b44360b54440633d8d113e451871055a656a056e0a4c28c8a0c3fa8a420e57f260f28a6620d990e6419916213a6ba82fa5d6105865a7bd9d0a250969297483a42df else 0xb0ed8c27189bff14bdbfa950dcb7a3866c40bbe03175d0dcd506db4b6d313a9494dcc95fad6b551c9aea7401cc4a555c6171ac40d08c602d82856857fb5101929e1f545a5cfa0a9d3c0104096e0ffc2d82d525a69b1920d8e8e1c5870e540839dffa843e94795a238da3a29c8a52217d) else (if page < 13 then 0x275840841e0a016cad193108c3aa14460f8a004b50776caa933d8a8851b9dd5439854041098bd9af05200b591185f9641e062e0d26fee9018365de25771d4b44305699ca2c345751c7346adc6574d1bfe6b19ac7290dc1195390e4b0e028b871c402100402c25048f771727bc24eddf5 else 0x96444e58ddeaa23db5bf2a7a2a1445e941c75c9bf6abe958306796a3641d7d480bd90a3c390069ba4fbd6fc042172523d8178a6974ce60e675b41a0aa80f1b13b0dcb02456348a3c4489e3580455b10020b11fca5ab4fff4b1115546dc1863b2e3a88ae57848051c1075403e13e5cfa8)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x109e01192aa9667791027065dd479c00db8707cb673228d9da38e3a403ac4f8abe19bc10154f03e30f833c508f114f4c548f0cf8663f98fc6cf8eb32d1dd263ae4d92423908f386de548f026809a6210e76de2de8cb5df7a4345978944270583a3e490b1c9e23d20c870bd0193c69610 else (if page < 16 then 0xa97229f799a33c3759a63966c2a35f25e648bade5b8811f1401a21353e9228d8a28b3780f21347b2e8ca87d9ecd7aec8c87b3228b79216e883de0d089c18b503029b013ed8b6a661580157e120382c98053d4566aa4e81b50ed14f25d1cfc583dfe7583054a4ff24723e6e7bb4b8dd04 else 0x8a444290f89e5d5b91e987be5f558d267450b165625a183e0a64a9911090b49905dc0e5a28db2379d2e19ffe98a7c6c9b998fcc1882f68269bc69c95be5bf98cc93ff6944b9f7451e18a09ddcd8d7ddce3ac0eaa3611d136b9dd183fb98bb06a8ee30ebd2a97f820a778ca3788db2372)) else (if page < 19 then (if page < 18 then 0x296117b72723385f8d69a890a08e836171777861cd724a98fa26cf2868f4ffb7a2956a3d91bf8406cff345c562b574a11788f16130a795be8e59d8375ede71b0c5d0392a62bcabb543808b9d750baa177023d277141008a4f65f2d01d80ff4b040fe3298f4840ad0103eae3489e84db9 else 0x7d69f927526a5998d658d915ea9195ca85b7af1f4d9a32a6f9cb9defa9c268da9f2855aa36aeab0fa3a5a5de23725796a75e193073be02900b2d404676a5824af9e9f53f98fb63bd5743d5a09e58c293c83396178df562d577d62e4b74cc6683c0456869a4f0b217ca684d785897a695) else (if page < 20 then 0x58655e00a755e3582a0e457794908b3d5ec8b7160d585693a71b53fd763ac212e792f03c2955c295de7081be2d77fe603b8ba1e4b7ac21fc54ea28e8dc628254ce28943b1fc679e5e947ca5eff5a1da2575b163102e8c9157403814f69f888b55f6b7ad5f5d9d8a9897b05f7a7b11ebf else 0x986d6572f951cb9c5cf19147c303373809b68329935b152a00a3ddf84386090749e077a2fcdd52e45bef702019d8f2644275c1c005b8556b3c843f77765d122768ecc45bccdb10d201c0b299d0687da1183b99ce6ee22c87b0130a64016e945d9f287a8df567a30454104a0cf81063b9))) else (if page < 24 then (if page < 22 then 0x93465c068a9f093d2cc032e0d783688ddd75d25a265785eb19c52a166495bf5807602e8431a8980658fda4bd8e968c8a24a0e933e338e3595a0261c239185c56f0e5ea1418ee8b605675519c897405d24724c44d89f1cf710d589a1659ec88eeea695ffd5e276f22b78a218a94d425f1 else (if page < 23 then 0x10a11481e40026688f943e58f93a8b0ffd5e222b27a24de29f8e55968419cc38345247781ddaa111ddc6790b4a959d55a74440c108bddd474c8db37c0df71626d20296fd2b5401655e95092b8759de9781e02e23868dca62b0f808e7dd1b4f358f98b448ab7f74fa53fe55863d28b4e else 0x5bdd58f53c4a2781da06055bd52b7085c0b3e48f917da265d810c0677ade0448215afc8cb9ef59152133822a49d0bac2d98e0defe799defd7f41e7c54b2173858a39b8cc173858e816f84997166d19b477a4de8b8d1dd308ffd7d06d2277a2e723689fa419c8061ea1605160b6789d1c)) else (if page < 26 then (if page < 25 then 0x225c5413b7cf2066eccd663d8b5d2d98df637dc0e88fd23f5905a3f801bc0f83dbcc69531c89d25b12e200ec896069c9f8594d7cca31905363059b167c1e844bb204c8e2060d4eb93b27a65f0067bd9f17b9e32f4a1d2ab9455ef082953b156da1f87fd65460d8e45e740a54487de36b else 0x2c0cb817c68b8a4a08b793ec4c0257698e64dc0c342ec1ab64b44baf3f664152f315c62e858ae57155c730d51c77da51c6476df9130b0c4831a19fb2e0951c7729ada03c40f4226cbc56808ef53c60c266800c27574cdf152f8c7a36689853d8947a522cdf2547519b8329d10026050e) else (if page < 27 then 0x557a39d97cd547566159963a98eb30c8c2b3ff0be9540d54d9a6d54f556caea66bdc0c54a4fde549d52862ad8d83b114e78f1d56370718c053dd5599381ee831e54c467b63c5565e3cb7f7df168235a090dfe8d8675a6aa0951524113cfb668e591057a15db643d5cc57256047b0d8ff else 0xb104c204f3954a5558bf44f3d59a5e04d2b3d1cfb43ecd3598f3159b67ad592561527d228928d8d123435555a3a55319d9544189768ecf9d0be55573ec95668e4cf883ec01047c3c16a3ed4546)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xb0391d03b00258621ac0e149567745f1e770b15e843c60da751bcde167845341044d8eb03a0d53b884325816c0e0418dab1492c0e629454a4068d983b551d178848a6552e18066ec35915cd2a93686c0e48d15fd3621a1b4a415f1b03ac0e5b3800062858a368a5a2a7b5d51d5489517 else (if page < 2 then 0xb038535b038f9759e8da02da58e4b03ac0eb03ac0eb03ac0eb03ac0eb03951bb03ac0eb038decb039521b03ac0eb03ac0eb0398e3b03ac0eb03ac0eb03ac0eb03ac0eb038c3302aec0eb03ac0eb03ac0eb03ac0eb03ac0e8102c0eb0396704f2ac0eb03a3406789996b039671b03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e54b9591b03ac0eb03ac0e545ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb0399c9b03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03834f89b6c0eb03950cb03ac0e3b86c0eb03ac0e)) else (if page < 5 then (if page < 4 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e7a918a0b039552b03ac0eb03ac0eb03ac0e5756c0eb03ac0e553ac0eb03ac0e2df6c0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e) else (if page < 6 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e53d52a5b03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e63aec0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e))) else (if page < 10 then (if page < 8 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else (if page < 9 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e)) else (if page < 12 then (if page < 11 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e) else (if page < 13 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else (if page < 16 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e)) else (if page < 19 then (if page < 18 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e) else (if page < 20 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e))) else (if page < 24 then (if page < 22 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else (if page < 23 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e)) else (if page < 26 then (if page < 25 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e) else (if page < 27 then 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e else 0xb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0eb03ac0e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x14108fd0423b4108cd0010004101f00f007003001050018004101f00f007003001050018008002080f807803801050018008002080f0070030010608204082031c104081040738204101c80c70408203d018c0810407a031c1040810407f8204101f80c60408203f018c101f80bc03f0407e03700fc101f80dc05f0407e03b00fc101f80ec06f3b08fcec23b3b08cce817407a01f00f00760320157b01d80ac0373708fcd816c03e01c00dc06402600b4d816c07601f00e006e0320137e037013805e040e2041018f102080c4053c4082031016f102080c405f2f08fc101f80c405fac05e02b005eb01780b4057780b405600b94847652119ce037017809f7017809c00f9c05e029013de029013801f701780a404f1f08ec7c2331d08cdd00e806c02bd807c03600bec03a01b005db00f8074037d807c03a01bf807403600bae03700f805eb807c02e007dc03e017003ee01900b801fe01900b801e780bc03e00f9e01f007801e7807c01e00b9a02d00e8036c8124032009,0xbbd0ba70b910b7b0b170ab30a4f09eb09bc098d095e092f090008d108a208730845081707e907bb078d07770761074b06e706b906a3063f05db05ae057f0551052304f504df04b1048304550428041203fc03ce03a1037303460319030302ed02d702a9027c024f022101f401c8019a016c013f011200e600b8008a005c002e0000) else (if page < 2 then (0xb88586e214fb88506e212db884a6e211fb88476e2119de06702780bf781ac09e02fe206f02780bf881bc0ce04fe206f035813f881b409a02dfa07103680b7881b40d602df207103480a7c81a40ce029e206903380a6c2141b0847ec211db08467f817c09e01fc205f027807fe81840ba01dc205d0268077081740b601dc205d02d8137c81840b2019c20590248067081640ae049e2061028813f8814409e04dc205102781369e141a7847e9e11da701b80bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de05f027e781bc0a204fcf02f814409fb40ba04d022dd028813408b7409a04b022d90248114013a40b2049022e7027811c00f9c0ae04f023cf024811c00f8a0650228017140aa045002e2815409a045c5024811400b8a05502481168213ba084de8212fa084b682129,0xa4c0a360a200a0a09f409de09c809b2099c096e0940091208e408b60888085a082c07fe07d007a2078c07760760074a071c06ee06c0069206640636060805da05ac057e05500522050c04f604e0047c041803b403850356032702f802c9029b026d023f021101e301b501870159012a00fb00cc009d006e00580042002c00160000) else (0xb105782b41237e0af053823efc15e0ab047df82ec15e0abeb05782ac117d60ad055822fac1760ad055dd82b415608beb05782b41575e0ad055822f9c16e0af053db82bc14e087b7054829c10f5e0a9053821f84142099048d08274132091db04f826c1173e09d04d822f641720a104cdc8284132097d705b826412f6e09904b821f441620a1048d8828412208db10488234113620a1048823f3c15e091047d7827c12208fd1066824411b620ad04882373415a091046e6827412208dad04e824411b9a091046822eb412208d045ce824411a08ba104c8244113920990488226a4132091044cc8244112085c9048822410f52091044821e64122089043c081c40c20418103c8184083020790388106040fa061020c081f40e2041bf8586fe141bf84eefe137bf847efe11dbe85c6fa141fe07b03580eef2171bc8507f81dc0ae037fe07703380dfc81dc0ce037fe07903b80dff81e40ee057,0xac00a910a620a330a0409d509a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f503c6039703680339030a02db02ac027d024e021f01f001da01c401ae01980182016c01560140011200fc00e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x1d20e706482a7841ba0d504ef083741b60cdf906c8324133f20e106c8267841b20c904cf083641ae099e10688324123c20d10668247841a20cf048e8833c192091d10678334123dc0de068033c1940c604777833c18e04fdf067832c09f9e0cb063813fbc1a20cf027ef834419e04fed066831411bba0cd0628237b41ba0cd062ee834419a0c5cd065831411bd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117d20c90628227a41b20c9062e8832418a089d1064831c18bce0cf063821f5c19e0c7043f3835c19e0c7cf064831c10fce0cf064831f5c19e0c9063f2831410a045e506a831408baa0cd0628117541920c5022c001820be05e02e01600a080830417204180830417a04180830417e041c105f82f4083fe0bf057827ffc17e0bb057ff82fc1760b7bf05d82dc15ffe0c105f82bf0417e0af04fe082fc16e0afc105f82ec15f7c0bc05d82c815409a01d7d02f01760b20550268075760b3055826ffc1ee0bf05bdf02e016e0b2053025806dec0be05c02dc16409601b7b02f81700b7053025806d620ad0548247041620af048d882bc152091,0xcd50ca60c770c480c190bea0bbb0b8c0b5d0b2e0aff0ad00aa10a4b0a1c09ed09be098f09600931090208d308a408750846081707e807b9078a075b072c06fd06ce069f06700641061205e305b405850556052704d004a004700440041103e203b303840355032602f702c80299024301ed01be018f013900e3008d005e002f0000) else (0x3f81f009803f01e0031fc0f004c01f80e0018f807802600f007000c7803801300700300063f819009803f0120031e00b604c01c006c018f005402600e002800c67831418204f02281078a0c4e2811202081fb03dfb81dfbc0dfda06deb035f481a79c0cfca065df02fee81776c0b7b2059d502ae881473409b92049bf01fdc80e6c40635e02fad016d580aea40534e0279f00fcd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083e41c20c18083f41c20c18083fc1c20c18083fc1f20e18083fc1fa0f9ff07d836c177fe0fb07582effc1f60eb06dfe83ec1b60bbfd07d83ac177fa0fb075836ffc1fa0fb06dff83f41f60ebff07c83dc16ffe0f907b835ff41da0cd056fc83a41920a9,0x8a20859081007c7077e073506ec06a3065a0644062e0618060305ee05d905c405af059a05850570055b05460531051c050704f204dd04c804b3049e04890474045f044a04350420040b03f603e103cc03b703a2038d03780363034e0339032402f402c4029402640234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x1fc0fc07001f80f8060fe07803800fc0700307c03c01c00780380183c01c00730380183f81f80cc03f01f0099fc0f006601f80e004cfc07803300f80700267c03c01980780380133f81c00cc03f0180099f80e006601f00c004cf807003300f00600267803801980700300133f81e00c803f01c0091f80f006401f00e0048f807803200f00700247f038019007e0300123e01c00c803c0180091e00e006401c00c0048fe06603200fc04c0247e033019007c0260123e01980c803c0130091c00cc0640180098048f007002e80e006001d78038016c07003000db801980b6030013006d980c805b0130090036fe07802b80fc0700177f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ee005701cc0c002efe06602b80fc04c0177e033015c07c02600bb801980ae030013005dfc0c805701f809002efc06402b80f804801770032015c06002400bb301900ae026012005dfc0f805601f80f002cc805b02b00900360167002b815806001700b3f81f00a803f01e0051fc0e005401f80c0028cc05d02a009803a0146602d815004c01b00a32016c0a802400d8051fc0f804f01f80f001efe07802780fc07000f7f033013c07e026007bf019809e03e013003d9809e039813003df00c804f01e009001ecc064027809804800f7f03e013807e03c0073f81e009c03f01c0039f00f004e01e00e001cfc06402700f804800e66032013804c0240073c016c09c03800d8039fc0ae04e01f805c01cf005702700e002e00e6402b013804801600733015009c02600a0039900a804e012005001c,0x121911d01187113e110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x132095042ce826412b5609b045e582341175608d045cd82341178e0a7043d3825c10f8e089043cb822410f1e089043e2829410b8a095042e2823410b8a089042c5821e2c10b0e085fa07903af3019f7039fb035812f681ac057ec0da06bee067013f7033811f4819c04fdc0d2067f605d02ddd02d812fb815c02f640ae017ee05902bd902b811ee815408b0407a01d8203d016c101e80efc81040730407201982039014c101c80dfa8096500af2015cc02b98097d019f2033ec06e033b40520259c0472808fa01900aec0275803c0173805c00f1404a0058a015002c50068017a01cb7611abff81f80f003f01f00e1fc0f807801f80f0070,0x7bd079b077907570735071306f106cf06ad068b066906470625060305e105bf05aa05950580055f054b0537051604f504d404b3049204710450042f040e03ed03cc03ab038a036903480327030602e502c402a30282026e025b024802350222020f01fc01dc01bc01a901960177016501450125010400e300c200aa009200490000)))) else (if page < 10 then (if page < 8 then (0x50018008002080f80600208f013c07c02000f806802d1e02c815c07c02000f806ac0080030817009e04d010007ee008003881b00c204f01800bf8a0cd064fa03041760b705202538a0ac04f021405801eb802000e2068027812406002fb802000e2068030813c06002fbc03e01d808003e01d00b00500196004001840bc05c0280082a414009904b0250123c50268127f41f20f5ef07582afec1de0ebfb07683afdc1de0e7e9073829f9418a0a5f50728317b41ca0c5e90728317ac1cbce0e5fb06e836f7c1ba0dbf706b825f7c1ae097d50628257d41aa0c5dd06a8317641aa0c5db06aeb8357901a80cc0640314109fa0bd04efe82f415b7a0ad04efe830417b820bd04ee082f415bfa0bd05dde82ec15b820bd05dfc82e4133720a904cfc8304173820b9054dc82dc133820b905bfa02f01700b20520253d412b4a095bd04ade8296e414bea0b3b304ad98296ec16e0b3ad054829754132095,0xad30a7c0a2509ce096a090608e3089a085007ec0788071906c2067906560634061205f005ce05ac058a056805460524050204ed04d804b6049404720450042e040c03ea03c803b3039e03550333031102ef02cd02ab0289026702450223020101df01bd019b01790157010e00f900e400cf00ba00a50090007b0066004400220000) else (if page < 9 then (0xcc056027011e08d0426803141600a00488217b5840418207c03c5c0100071037013c09a030016f803a01800b805702b01520a605200c2e008003881b80d004d01875638181c40de064027cb80dc03e01800bc047bb0d5fbb0d8605f027807fa01c5c0de04f017de00fa0790388124033c00d006002c013c09c0488238118020a0030010004101e00dc04001fe406a03301900440120050018009c80b405602a008802400a00300128207401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00305a82bf8260031cb0e2e0e603372c38183900c9c58dda0e403270236c83680b5bb0d860da02d6da35883500a9b60d5e0d402a6b03438330099d58e820f003875639683a80d55501140840050013441974190048ed20fe07c01f80f1dac1f0078e28338181c5060013bb583f80fddac1f807ce7c717e046dbd60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa808604200180091c02280f004001d00d0017b81760b0057829811dcc0d6064031c10dfc0fc07803841bc0dc06803001410006102f01600a003e010007c03400eee05f02c015e0a60477f03c01de0ea073033b8a0e5066f141ca0c9,0xe4c0e030dba0d7b0d170c9a0c430bf70bad0b950b560b170acd0a5009ec097d090e08b708850853082107ef07bd078b0759072706f506c30691065f062d05fb05c905970565052604f404b50490046d044a0425040003e803d003b803a003880370035803400328031002f802e002a1024a020101c5015500d8008f004600230000) else (0xe006e83681a80cc04e7e03741b40d406602734016009104702301117c0b005782a814c08eee05802bc1540a60477f037c1b40d6067027a5806c01800b405400c8003841bc0dc06c0282000e106e03601a00a0e806c03401920c60446c02e013209604a0223401600a00488238111a00a00488238118088d0058028012208e04658028012208e0460223401600a00488230111c20de06e03601a00a08003841bc0d80680282000f907a03a01b00b8d805c02801320940444001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f02f814009f04d023b1814c096047022010f700b00548298148088e805c02c01520a60527c03c01d20e60720323e01e00e90730390151e00e006883381980c8ec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149980ac04e0234114084ea05d02b015608ae2832410bfe0e106e036018209fd620d5030817c09fc506a82a013802800e47007601f00e8064019d00e07c505b80df5c18e0b80500264129c505d80efab1c0c2e0080038819009e04d01800a7201500980448218109c50328137a01bb40d4066032702358f203301900c504af141f00cc06402600f0018e283f01c00cc06401f00c1c507e03e01980c803e01e3901a80cc06282a41220898003e01c20dc06a03401900a004c6702fc16e0afb705782a41220858003841bc0c904c8246aa002800c004d006602801380910470228110084a003000e204101f00f0070020aa8085005001b241600a004882381197807603700f807403200c,0x11b01167111e10d5108c10430ffa0fb00f660f1c0ed30e8a0e410df80daf0d660d1d0cd40c8a0c400bf70bad0b640b1b0ad20a890a4009f709ae0965091c08d3088a084107f807bc07990750071106c7067d0665064205f905d60556050d04ea04ab04930457040003a9035202fc028b025c022001d601a4013400d0009e00550000))) else (if page < 12 then (if page < 11 then (0x17409e04e026c115b40ba04f0270137f80fb0750368175ac0b604f025c10dac0b604c025c10da809c04c0254109f80f807a83901a90007f83f41e80dc05de002000c205e02e014008203e0180083901680ac02200e8054014006b002000e206102f013404001dba03d013c07603700f80740336004001840bc04f02480800337006782000e206c02f813c0611802480e004001900b0052e0071034018409e041017c700fa061022808003a005b802000e206c034013c061fe0e106082f01700af048c600c205701b8080032014b001f40c204f026810403ffe0ec075833c1940bb0557c839c1b00d00678324111a00c906082a41400910474b80dc03e01800bc04c00eb002000c205e02c01400412803400e006002901300925803c01800b40540240064a00d003801800a40480089601b007803001680900197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c0340142e008003881b80d00500185c010007103701b00a00309701b807c03001780a801d1802c00e004001900a002230038010006402c0140046783241600a004c824411d1c01e008003a01a00a0033b419a0c5058028012208eb705782a41480910446803141400910470216e014009d04c8258111c20be04f826812c08edc05002741340940467f030017e0b6057027b0017e0ba05b02b813dfc0c005f82e816c09edc05e028013a0940464041fc0fc07c03c0181fc0f007783a81cc0ae8003f41e80ec06e02f3a01700a90530290111940aa04d023811808bfa07703b01d60ca0557803001620ae05602a3b01b80d00668328119f40de06e036c19409afd07d03d01d80dc05e5c028013209604a02225006801800a404c008,0x143113f513b9137d1341130512c9128d124311c611641100109d10390fd50f7e0f270ed00e790e230dcc0d750d1f0cc90c730c1c0bc50b6e0b170ac00a690a1209bb0964090d08b6085f080807b1075a070306ad0656060005b7056e052504dc0493044a040103b8036f032502dc02920249020001b7016e012500dc0093004a0000) else (0x3b51c0efc08003f81cc09e03ed6205a02b0153811abc0fe05f02a013e3c05b02780f807602000f803b811abc0c205f02a013f841bc0dc0678324140099e046af03c81840b4059ff07e83e41b00b7fd07083781b00d00504a00e206501c00c0052008d5c1c5042eae0e281975885801a8080030815009e04d01000771b02d815c03601768906601335703300997e015802cbf00a80146db06d016b2e02e80758d016c036c680ae01768606401238b03901c00640306d907003680c005aff07e83e41b80bbe046af02d01580a9c08d5e0d702d01523803c01000740340190064d816c07601f00e006e032003f1419a085ee06f034019e0ca04b821ef81700b205702a014e09604300db141700a004c825810b28038819c06e03001480938a0c105b82c815e0a604b70833c16009904882381192e02780f806002f015009be01c007803501980c80608c016006e02000f80640117004001c409e04d01780b63805c01e007c03a01900647009a03c01000740340148e017007801f00e80500192801b80c005a02901300223c04f02080dc03e01a00cfd03841b60cf066826be41c20de06e0340141980c805b02a006c028ec05782b414809d048dd82c015a0a4048822f401600a004d8244117c20c905e82a4140099b805682a414c0910446c03141700a004c82179c1700b005482901110007e83e81f20cd05dc001fe0f906a82dc133b80cd0608274134091ff07e83e41d00b7fd07c83a01b00c1ff07e83e419a0bbda05d027013608a,0x1142112a10e010ae10620ffe0fb20f5c0f100ed40e8b0e340e0f0dea0d6a0d2b0d060ce10cbc0c970c720c4d0c280c030bde0b9f0b600b240ae50aa60a4f09eb09c80972090208b90862080b07b5075e070806b1065a060305ac055504fe04a7045e041503cc0383033a02f102a8025f021601cd0183013900f000b40078003c0000)) else (if page < 13 then (0xe046af08c01840b403700e806402df40c205e028010403a0140067c03c01d40d406603201500453605b0104076037013005bc019807002d01580a804cb881d80e2067027812404d1c02e00ec04001f00e80323804d01d808003a019005c780bc04101b807c03200ee806c02a414c09904b0223fc1d60cf06682ec15b1c02e010403a01a00cf3f07f03c00fc070ba409e04c007803174813c09c00f0072e9027013001c00c55507f02b80fc02ee7e0fc07801f00e1c0c04780080037010407c030017809804000ee006c030017a09e04e026412c020bf02000fe07d035817809e03ee284041f20e106f037019a0a08f017807c03b010007c03a00e9401e409203001480900112c03881ac07603001680936c17c0bc05d82c815403a8003841820be05c02b41232c036011407803001680178419a0b0050024411c088d6206102f815009ffe0fd07c83d81920b8d805c02741320910446b107801c2fd02b015007102080c75881a80cc0649401c40ce04101b80a40492e03881b807c03701780a401d8e0ae054029fab9ac7f81e00ac05401f80e0041018f0234383380fe05f02a63405702a006e027db46af070836413205602a6b107001835783800fe05f02a013f58197438a04c0246ae0e28130091c08d5e16007002000fa05a02a008003a017ed46af03881bc0c804ff906482c01520a404cf40376808f9f1bb6300380100064026008bb056828013a094045c700c204d01e008003a0140064001840bc05002680f004001d00a0033500e805c02b009002800c0048003081780b005001c008003201600a4d816c03e01c00dc04c013d5e0e003001680ac054ee07603ac1b60cd05d82ab811abc027c08d5e073,0x137012fd129b123911e2118c113510de108710300fda0f910f470f080ec90e8a0e4b0e0c0dcd0db50d380cc80c640c000b9c0b450aee0a980a4109ea09940955090c08c3089e0852082007c907650736071e06bb066f063005d705b20566052704f50468041c03d303ae0396034c0303029f022201c0014300ec00a0004a00250000) else (0x34419a0c505e028013a09a8f00f804001f009803be41ea0c90500264123ab838a0d5a0030008203e01e00dc060020d5c1c5030814409f0007c83d81e80e807003581900c5d6065d0e283301913605b01d807c03b01c00dc04d8d01820bf01b00bb58197438a065d6065d0e281c40a204fd5c1c5072f5638185c01c808003c81c40dc04f02680c358197438a005ff06b82f81700b7059026406daa0b6057010407ff40be05d82a813403ad6065d0e282171b17e416c0ae02080ff1b02d815c04101f807f588580100079030815009e04901068832418a0b805802a41498008003f81d80dc05e02080f80780380106b032e87140c2051027c700b802000e8068019ac0cba1c502ac001c20dc06c0324140091e283000a200fff07e830417c0b805802832e02e815c0ac015f403041520a4048822358071410a065d5c1c5002eb032e87141abac40be054027807ef016008203e00f80740320160076b10b002000c2054027812408a02000eeec2aa04780bc05401f00dc04001f00700126c0b6037819c07c03801b80cb641920c5058028012208e9601b007803001680a40190007c83d81920c505c02c0153d00e046af0bf02000fe06e03201780a803e01ddc0100071032814008a030b002000c205e02a81140410006802080f80780300148098040008d006282c012208e042fc839c17c0b705902a406d6004001840aa0500228083ab1c0c2e008003e81c40dc05001800a65006502280e006002901363405b02b8150027940114070030014809800bc08d5e16004001840b0050022808003f0006082f81700af04e8247641ae0be050027c11daa0b604c01040738a0b805b02c015c0a9042eaf07f01c40de064027f5638183981c80660325e02e00f807802000f807403400e0066001fc0e206702f014008203e01800828208003881b80c205e0268114060020,0x153a14e4149a1451142c13c81389131812d912751236120411b81193110610d4107110350fec0fba0f6e0f220eaf0e590dcf0d830d390d070cb00c800c2a0beb0ba20b700b4b0b190ada0a6b09eb095e08fa08a4084d07e9074f06f806a1062405db0585052e04ae0457041803c1034102ea02a10265020f01c3017700fb007e0000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x23806102d80ec04001d0066282e01600a905302178a0f605c02dc1640a604b4001fa0e506e0314179c0c1e0070d6216007c02000c205e02d0140041c502680178181c80d40660327203141580a8052e5c09d02e80e603e01e007c03bd58e061c505702140e206f027cf024810407603700f80740333a05d00f807803b011806a3805502280ec04001f00ec001fe0fa077037816fc80d406783301920c505782a413a091d5e55407001800a803700f806c02e004d5e11e07003500a804f01f008003e0160076b032e87141cb800bf03081540831c02e010404001d00a0032800c0030810407c03b01c00c30010006102a814008a04101f00c0041e40c205e02c014008203e01e00c00417e04001fc0f406e027810403f8004f02080f8078038018008003e013c002080f807803801800bc0460200077030bc03f01f00f00390124033c5070835413e091a001e40c204101f00f0060020c680b604f010407f8d015c09e02080feaa83c019807002655507f02780fc01eba009800c55507f03800fc060ba009e00f5d004e0072e8169c045748b52022ba45a704f008803d7609f04d8218109c20dc06c033c13e091e106a830413ff20e106082f81780b00507c03c01c80c805c02c01520a40447141fc0d505701c40dffc0f807b835817c0b0057823b601700a90500264128091d620738003f41f20f606c02e32e04b81740ae05601b807c0300077e83b01b60d006783341197807c038010007c03201600a00380117e01580a802080c7901a80cc06283041520a60520247fc1bc0d0067832818c0af048eec0e281680ad1e02f00f804001f009e8033c15e0ad048823011100070835419e0c5050013ec008003081700b004f010702357817c0a804f00fe3405702a0082031,0x142213cb1382132b12e112bc1249122611e711ab114510df107d10260fcf0f850f080e880dfb0dc90d8d0d360cd20c550bd90b750af80a7b0a1509d80974093508f608b708780853081407ef07ca07a507800741070506bc068d063705c7057d051a04c404ac046203ef0399031d02de026e020b01d9018f013900e2008b003f0000) else (if page < 16 then (0x2000fd075836c19bb60be050027c12c08ee4066032018a0b80500264110084d606802c014009e04c025c123ac42c00f804001840bc05001000772f8714083c5075836c1780bb05902a813518030812408201d00c8023ac1b60be05d822c0759e0c9056828013a0910440212dc15e0a9048823f3c19a0a00488230110084d006783141600a00488233b81a00be05802bc1400910425d004c00dc04401700500132412208a044fe03e41e00c102080c0041a00c905802b41400910476802b41520a0048823ae915541e00980380062b412208d0436282a412208a044cf824411e0848003fc1c80d406782f816fa00cd054828012208e04667824411e084ee05f02bc15a0a90470212bf15540255e09104782134019a0b0054828012208e8a04302135885f810007f03701900bc05401f00df6014009904b0223c01a00c005702a01400910470223bc15c0ac05582375885f81a808003f81f40dc06402a013c07dac4ba009e042013c01e004fd07c83441920c5060c780c205e02080f803e0160076b10bf03901a808003f81e40c805402780fbfc1f40f9077037817d7004001c40d604f02680c25c06e01f00bc0540290077383241700b005782a41116004001840bc0580280076000c205e02d814007602000e8052800c0030810407c03c01c00c25c06702780f806002f014803b6107141a9fe0fd07c83b01b80add601c505702700c205d02400bafd17441580a8012c7009a03b010007c03a014d5e0e003501980c8060c6c5d105702a0082031c505e02e814009e04e825010bc507803941580a802080c65c03e01800bc04600eed46af03901c40da066016fe83e41760b805902901298008003f81d80dc05e02080f8060020fd07703b01d60ca05d82ab5881c40d406902280a7801980ac03e81c40da060,0x14921455140c139c133912c612a1123d11e6119d113a10fe10a810520fef0f960f670f110ebb0e720e260df70dbb0d8c0d350cdf0cb00c5a0c350c060bb00b8e0b0e0ad20a620a260999094008f70893080607bd0766070f06b9066205f2058e052a050504bc0456041703c00374032802c5026e022401cb017500f800a200560000) else (0x2000e106f032418a0c1058024411d0006102a814008a03c0100074019780b803e01d808003e01d00700334016e09d04c824411c0880425f810007f038815c09e03e01bed834019a09d04c824411c084cf066832c18a0a004c8244109dc0de05f02c015e0a004f82138a0dd06682c01500a004c0247b81da0eb05f02d81600af0546002000d004101680a4040008ff07e83e41c80db06002d8133a80b7057828013e08e04380dbe01e008003e01d00980380190007f83f41dc0e406f035017d0007f83e41dc0e406f035017d0006102d814007801f00e80327813408203700f8074034019cf064831c18a0af05682478a0fe07803800de060027df02dc1640a904c821c06dc509d01ac07603700f80765806c02680c005a02900edc00f20710370140082029e283fc1d60be05d82c815b0007f83f41c80d406782fbfc1c80c105782a41220849600c005a02a00e806c02b0007f03841aa0c5050027a5007102480c005a02900ce783341400910458222000ff07e83d01d60adec05d82c015e0ad0527f83f41e80ec06d8306e816c09e02080fc06fabc1fc06102f815009fb80ad0500274128091d5e0fc03881b40cc02dfa06082ec16e0aa020c700c205b01d8074033d041e00e003801839f83f81f007e03c7f83f41f20eb056d5507c03c00f0070fd0668274132091e7e0f807801e00e1d041f009e03c007aaa83c013c07000f55507802700e001caaa0f007001c00c15541fc0c803f01235783800e6060a002fc16208002080838185f81c808003f81f40cc06402f013c07d74005a025009002800d3a035816c07c03c01d80a803f3a05d00f807603201680680177809402000f206701b80c0053760af0568290122085e806c034019e0c904c821fb583e41820be05802800f90007c83c01aa0a004c8247f81f20f406783241520a004c824758197438a0cf0580280132091,0x156614f51485141613b3134f12ec1289122611c2115f10fc109910360fd50f710f0d0eaa0e480df20d9b0d450cee0c970c400be90b920b3c0ae50a8e0a3709ee09a4095b091208c9087d083407e8079f0755071606d7069b065c062005e105a20563052404e504a60474042a039d035102ed0289022501dc0186012d00d600660000))) else (if page < 19 then (if page < 18 then (0x5d004f026006e017cbc13605d02d813c09803b00f807003701370232e87140b4056e1064826412c091fa06082ec1640af05500eb9c17c0b805b82c812c036e506282f01600ad0465c02dc1600a9052024410fb00b704e8264122088d6217807c02000e8071035019006fda8d5e0f00387141f40be05d82bc13408bcba1c507281575707142000ff07e833c17dc5073831c17c0b805b82cb8019c07f02f815003fc506682ec15e0ad04881075785801fc08003081600a004f0228083b81ce0de067833418a09104702341097004001c40ca04f02280c3000fe076030813c08203e01800bc041fc0f003801840be054027d8019e08003781840b004f0106af0b003f01e00d404001c00c2054027812408a02097033c0a204f01f00c005e026e2833413e091018f8038015c0ac0300104063d00b00548298111d80b005682a81198d8ba20ae056010406374023009c04c00e004001600463605b02b815804101b00c73413e09d048fc0320150071034819f9f07140d4066c8054029c13008904276a3a09abf2e87141c006a03301838a0e706b82e016e0b2053025b041600af055029813e08ee2c6b032e87141c9c505702140980480174b80dc04f01f00c005e029003e5d0e283c00e006a0336af09403f81e007e03500e005e0290047503841bc0d406803301960c8050026011555023c05e01d80dc04001f0070012c014009104702000fa07103701a007803801800b4053c08d8611e06d03580bc04f01f007c03a01900774008f01c80bc05401f00dc04001f00e8038009d58e066b032e87142e008003881b809e030016f141ec0f407203041760b805b82bc15809404255402f017007c03c00f807403200e006001358955023c08402a013c07c037010007c009d58e066b032e87142e0080038813c060029e046af2aa04780c205401b80bc04001f00271410007f03e81b80bc03c01d80dc0350006102f013408a04101f00b4052020e0465d0e2858010007d03081780a0020d6216004001e40e206102f014009a020f207103701840bc05002480c0041c507083341600ad05402801300918003fc1fa0f907703781ae0c5054eae0e2858010007d030813c03e01d,0x18e318a4181717d8179c174616f016a71651160815951563150c14da1481142a13e1138a130a128d123611b9116310ff10580ff40fb70f610f250ee90e9d0e370dde0daf0d660d340ceb0cc60c7a0c160bc00b810b370ad30a870a07097d090a085907bf0725068b05f3056604d9044c03bf034102c4024401c4015500e400730000) else (0xd406782f816e0a004f82139019e0be05d82c015e084e065d02aa81a80cc064e106e835819bc20dd06b0277e41b40d904cef83501700a004d8264129fe0e106f8353fc1fa0f907703901bc0d406682fc133fe0ef07202bfb81c80be05802bc15208e0426a033c17c0a004f8274109c20df06a027f841be0d4067f5039016e0a9053f570397f837c1a80cfff06f835013ffe0ef072033fbc1c80cf057ed03581a9d40e607276839ff083341780b00548274123fa0fa07a03b01c20bcec06082c015a0a404670235782000fe06102d01500a00370100064029c506b82f81700b7059029806d8d8ba20af05381040737e8ba212c05602a009a03c01800aa6c0b603c815c07603801b807f0010004101e00dc03e01900a0022e804601780a004f026813008c01c00dc040008d0e0fc07803300e006d016fe03e01c00810388107681b20c904ceaf0b803e0100071037013c09a030014ff83841bc0d405d827c12208e0426340a082d815c0a804201b809e03e01c00c32f18d81740ae04f010407f8d81bc0d405b02b814008e042010407f7004001e40e206e0278124061978c6c5f905d02d810007a02080c0054020e805802a412e087ff077833c063fe0fd07a03b01820bbcf06482b414c0960488234111fe0ef0678104063d00b005682a4132091cbc1c507803301900c005702b00638d815c0ac03881040639701800ae05600c6e008003881b809e04902080a6e802f814009604700ec03a01bdda0f80780380102041ba411804f027013003801b808804001e0050020009cfc1f80f80780204083820ad0548106e80278138098040010407c03801b80c0040008e406082ec1600af0568238075da8dda0f00700204083f00b604c0104073700b705802b4152091046ff83841820bc05d82e01600a0,0x1474141e13c8137c134d131e12ef1299126a11ed11be115b110510d610a7106b105310240ff50fc60f970f750f530f3b0ee50e9c0e530db90d550d090c960c320bc20b280acf0a860a5709d7096708da08810801079d071006d406a5065c05f905bd0574050104b50476041203ac036002b9026d023e01a4014100f500b900630000)) else (if page < 20 then (0xe28138063820ae038810406374016c09c04c00f807003701900980400160045f806081c4082031c6c0ae05602a0082031d0062830416009f04882231b02b815007102080c6fc0304082031017f141de0e406082dc1600af054823afc03fc1c80c105782100820318003fc1f80f807202f81740b605802bc11d7e8ba20ac05401040637441820ae02080c78a0ff07e83781820bbe040ce03f81840be054ed40cc03881b40cc02dd6207903881a80d3ac4ba0555d6211c030816407601d00ceaf07c01c40d406903300a6fc08003f81cc0c203e00fff83e41e00c105f02c01400410185d006c030414009e04a00dc02f900a804c025c112084c105d02dc1600af0560238114087e283901820bb05802bc15a08ed706282e0140099042e2827412208d0436783141600a0048823f401900c105002741300910470218109bc0d405f028013e09d04702135017c0bc050027c13a09a0470233581974ba217006081e40e206e030814009e0410184001c80e106f03501a00c506082c01400910477203501a00cf06282c0140099048f203501a00c5058028013209104765d0e283f81f00f0072835019c08001f00c3901a80d006282c014009d048823bb51abc1e008003701a80a003801800a404c024c5058028012208e042ff83e01c20de06082f81740a004f827011c08a0426803141600a004d826012e0910470213901c20d40688314122084e283581a80c1057828013e09d04882131b17e41a80af050027c11c08701b76b2fc83841a80c105f028013e09d04c0238108041cba1c504281975884d816c05a02c811407c03801b80caaa013c03e00f00271427403e01e00ec06402a00d5f818207f03b01b80bc041018f400e285381c00ce03701900c005e028013c01c00bd6217004001e40e206e032014006002de406782f81600af0568213fc1c80be05802bc15408ee406782ec1600af04f8213781a80be05d828013e08e0426a033c17c0bb050027c109fa0f907202bc15a0a9ff07e83e41c80d406782fbb81c80be05b82c015e08e0427202dc15e0ab0538213b81c80be05d82c015e08e0427703901820be05782b411c084,0x186c1849180d1773173416e81692164616071596153014a51459141a13d01384133812f912d4127b122211cb115b10f510ac103c0fd80f8f0f530f0a0e8d0e2a0dba0d130c7b0c0b0b9b0b0e0a9e0a0409bb0917089a084407c6075306ac067a05fa05bb055704f3044c03cc0376032002ca0267021101c80172010f00c600630000) else (0x4001fe0fd07083501980c506082f013b9701ec0c104b00e806d40040010407c03c01800800337e018204101600a3441920c505802a414dabc1fc05f02a013c03fabc23c0e002a013c07c03b010007c03a00eaa804500b80280136003081780b0050026808003b55025c06e03380f806002f0168038009cfc1f80f006082040830007f83f41dc0ec075835017dc0c2fc08003f81c80dc06402f00f8076037d5e17007c02000e206e027813405e0298c00dc04001f00c8050011bb00e7550047b00c905c026412c094043f4107f03800fc060cf0648298132096047021ffc1ce0e406d835019e0be05d82df4385801f00cc04001840bc0500100076aa04701820bb050027c12c08e042010405a01d00cf80330190061028813f8a0d504f01840be04fd601c5066032000b0006082f81780a905002478a0ff0708354182091cba1c506603200cbac40fe05f02a013f5885f810007f03c81b80a804f01f00df5899742e00cc06402000f2071037013c08a030e046c3070017c09e01f8e00f004001d00980338a0fe078033019007e0387141e00e006603200e00608c015408a038010006402dc08d5e16004001840b8050022808003f978bf212e05d02b80dc03e01800b404d74013c09c02d806ee8027013008002e010407c0300100033141780ba05802b815a085ba009e04e02600b804101d80e006e0200047e03e01e00e407002040c8041ed60fc07c0204083bb41fc0f00700204083f00e006a03201700a004c8250111cfc1f00f00408184083c5057824409dc507f03e017c0b805b82c81600af053023bb817c0bb05b82c015e08e04265c09d02e813c09c01f00f006402acb80ba04f010407fac4cba1c50bf03f81980c804202000e2064030815007c037cb80c105f82d815e0980400104078038018009b901a80d10678314122084f4077039018a0c105f02f01700b0057825011c084ee06f03041600af050027c109fe0e406603041600af04e023811a084bf45d105602a0100079038818409a03c0180032000f2061028013407802000e80640199a0c5058028013e0910470222f816c0b005782a815008e04377039018a0c105b82bc13e091,0x18af183117e51781174216f916ad162015e1157d14fd14b1144d13c0134012e912d112b91263122411ce115e10de10370fee0fa40f650f0e0ec40e850e460dc60d2c0ce00c960c3f0be80b910b110a910a5209d2097c08ef088c084d0801079107450715068a062705b4057504b4041a03c4032002bd024001a6012900c600630000)))) else (if page < 24 then (if page < 22 then (0xe6064031c12fd40cc065826f901c20de06a031418209f0488210083bc0d406082dc13e0910426b10bf05c02c00fe078038010005002280f80600290106b132e85801980c804001fc0c205e02a0140040019b0033019008003081780a805001000740337e815009802080e7201820ad050026012e0910470230108041e7e0ef06782bc0fc070bc02000f206802a8114071fe0f807803941c20d4062830415009f04702100835541ca0c10388104063fe0d4060827c13a08e0427283141700b0054829b5707141980c8c1057821407f74016008e04602200e2051027fe03c01c80cc06283041600af05682178a0d5042fc03c01c80c806082bc1520a404465d066032018a055022e2830415e0ad05502172f02e816c09e02080fe000ff07703901bc0d405f02ef040fe04101fff038019c0c105f02ec16c0b0057827c12c08e04581070417c0bb05802bc14009f04c023811603a00b7141f60ef07202f81700b705902bf581978ba21c5060823807402e0165d00e2830417608e01d0078039c505d82dc13a099048ff83901bc0d4068033c19a0c605d82dc11c08401b7e83841a80d006082f013b1c02e00f004001d009d0410007f03e81d00d605e01f00f38a0f9078038419c0cd0187141c20cd060827808203100f7f83e41c80e106a030415fbc0d406782b814009f047021008203fe283b01820bb05802bc15a08ed5e12e07001b80da06403000f806002f014803bb583c01d80dc06081e0082030e283801980c803001578a0e006603200ca060e283f81c00cc06401f80c1ac038a0e502acb00d803b01800bc05a00cde06c034018a0c105f02c013e094048823b5787141fc0e0066032013c05fcb80ba05702b013c09c01f00c004000cbf40ac04e010407b9701740ae056027813806e01f00f00640300074001fe0fc07c039017c0b00578238109fe0fd06082e016009f048ff03801be0d50675f810007f035817809e03e01ddfa2e883040e2041018eb032e87141fc0f006701bee807141a80c105d827c13a08ec906082b414009d048823b3807b8d01d80c105d82b414802e0164001fa0db05e02ec14009d,0x1844181517e617691713165f15b8152d14ee1464141813c1131d12d1127b1232120011d1116b10ee10cb105b100f0fc60f7a0f160ee70e360d9f0d2e0cbb0c550c0b0b670b110ac70a5609ff099b094508c8086407ca0764071a06d00679064705f0056605000480044103a7032902d30297023301e7018e012800d200bd00570000) else (if page < 23 then (0x55404c82441120060025c02bc15a0a905302233c1920b7057826411c0879002200c004802000a0048018009c507c83c01980c005d82040e00610260107811abc1e00c004001fc0c8061028013c08203e0180083811abc18008003f81b80c205e028010407c0300106af078030010007f03681900c205e028013c08203e0180083fc1fa0f907603901b80d8064eaf0b003f810006102e014009e04501063605b02a00820398083e81dc0e106f036c19e0ca063026811ddc0ea07303841bc0d906a034019e0cc0640280138091047023410900071037013c09a03c01800b404801dfc07803b41980ac8003e41e80c905482677683f01e00e004081078a0ff07e83e41e00ee07283001600ae0408184083c08d606870e284001fe0fd07c83901a806102e815003babc23c0e002a013c08203b00f807401d55438a0f006a81c2aa87141fc0f007201f80e10007f83b81c80de06a02dc15f55438a0f004281c2040fe041b804f02080dc03e01d00d00677604001fa0f906d035016e099e284001fc0f907803841a20c10488104061c5078034419e09103801831b155015c09e027803c0092e03f813c07c03001780a400f740aaa0fc07801f00e1abcba05550700182aa02e810807a02f013c09a04101f00ec03e01df9077039019e0c505d02c015e0ad05482781220848003e41c80e106a033c18a0a00427141980c805d027008203de285c01f00cc06402a01000710278104060028dd06b0314137abc2e00f80660320100071037014009e04101800a75785801f00e006782000e206f03301900a004f0248083c01980b90570266000e106a033c1920a004ceaf0b803e01980c804001e00e206e0278104060029e283c01980c803801974016009d04c824411c084cf06482dc14c099047021efd17442500ac05400e00600260047142c00cc064027813808003881840bc02000f70235785800f206102f014008202000ed041e00c8060828013009103c81c00c205e027813009004101f79030817809e04902080f807803001072035019e0c5058028013a091ba055507c03800f0060ed46af0b802000e206e028012408a030016e3605b02b813c04101ff141820b705782a411d9702fc0c104202000fe07d03701900bc05402080880259e0c505802801220858083e418204101800835785801fc0f807802000e006102a014009a0450106af2fd05c01f00ac05402000e206e028013406197438a14107f03c010007103701840a004c02080f80600290104701d80d0066832808203c0100074034019,0x1cdb1c8f1c461bf01b811af61a42199b18da187717f717b8172d165515d8159c15521506146113ad132d12ee1295123111f211d0116e1108107d10260fcd0f690f1d0ede0e440da00d2f0cd80c400c110b6a0ab60a7a0a23097c093208dc08860813077b06fb062f05b3055005040477042b03e1032d02e4029a01f30159008b0000) else (0xcba1c50bf03f81e00e5070033010808001f00df2e87142e00f0070032010006a030013c061abc1fc0c004001c40d8064028013c08203e01e00e006197038a13605d02d80ec04100b6b832418c0a604f824411c087e283b81bc0db06783241520a6050027413409704a0244110087d5e170078038010006e03501980c004501871425c0e006a83301740ae042018009e03e0187560e283c01980c803f81bc09fc5078033019007f038017c09fabc1e00e006001fc0e407103681900a8050027810407c0300106af07003000fe07203881900c0054028013c08203e0180083b81c80c105782b413e084e283901820bb05782b413fc20d606282ec13a09104357e01b807c02e00a0026f03501820bb050027c11c084ec05d82c015a0910435b8280132094048821f7683e01e00e00380164093c20c905c0280132094048f0836c19e0c005d82c415c0ad054028013209104270836816e0a004c8258129320910450227c01a00cf06002b81500a004c824410faa0c505c0280132096c6a1c508083f01c20d9068033c19a0ca06002c415a09c04c823811808b04001c409e04101f00bc052008c6a1c507e033c18008003881b809e04c02080f806002f0148098011fa0e106a033c19a0ad04c82478a0ff06f034019e0c806302e815a0a004f0274122084e2833c1760ad050027412208b04482138a0d006783201740b7056828013c09d04882138a0f006602f015c0a004e8264122085e2839015a0a004f827412208a04265d0e283f81f80f0070018009e03e0187141c80cf056828013c09d04c8244115c5067833414009904882301159e0c505802b414009d048d6828013a09a04a0246e8050019e0c506002b413c091040010407c03c01c4e817406d03580f807803b01946008a037010007c032005e706c034019e0c90548222e8046013c09c04c016006fc80d006783301920b9057828013c09904882100995541c80cc06482c015e0990488210099d60cc05782ac13808d04272033c1920b705802bc13208e0468213901920c105782a413e098048eaf2aa87141c00cc06401830416e0af0548247041780bb05902bc15409a01d555067833015e0a904881339418a0b705802bc153ac4180080030814009e04101f00e003a019cf05782a4140099048f141fe0ee05d82c015e0adcba1c5066032000bd00c505c02c0152085ff07c83b819e0c505802bc15a0a90488238109abc2fc0fe07e03c00e006402a013c08203bbf41c507803301900ac0540104063fc0f8078038010207e020f4107c03800f0060,0x1cfc1c621bd51b211abb1a58198c18ff18671801179d16cf160e15b81561150b14bf145c141313ca1371131b1277122111f21175112c0fdc0f010e9e0dec0d6e0cd60c580be70b670ae90a850a2f09e6093f08db0884082e07d5073106b1065b05de057b052204e60483042a03e10354030b02b40275022c019501080095003f0000))) else (if page < 26 then (if page < 25 then (0x32e974038a09c00f806c0320170096b032e87142820e004001c40dc05e027812007c03001780a404000ed86170078038019e0c005d82dc10005f027810407c03601800bc05201fcba1c5070017c09e01fcba1c50b003800e205e02a81075885801c007102b015009e04100df141a00cf05782b015209e04e024408203fe283c01c20c005782a413c09c048821008203e018807003397438a0ba05b026009e04101f00ec07003700f807403397038a0f007083401800ba05782a013c098048810407c03100ee5c0e283c01c20d006002e815e0ac054827813009102080f806201de2850416c05402080f807603700e806c03201600267831416e0b005782b4152091cf06282ec1600af05682a4123c80d0067831417c0af0568247141760b705682a4123974aa81c508f022809e03e010007c03a00a00265d2aa071423c08502780f804001f00e8013f81e80dc05e02080f80780380180082fc87142820f0070830015004101f00c005e02900f807403597438a0f0037813c05f7e0ba01c50a083c01580a804e0260078038018008003e01a0097102680f006002d014808003a01a00a6b10e283c018008102080a6fc174038a14107802b015005d02600f007003000e805002400d00300132e974038a01f00e806c03201700965c2e807142820f005602a00b405601e00e80700360180074028012005001a6c0b601f00e006e02300b65c06783141600af0548210074036cb80cf06282bc15a0a904880ea000ff072035019e0bb05bc1010eb132e87142fc0cc06402000fe07d037013c07dc507803841a00cf0500264122081038013c083bb41e00e0067831416e0af04c8204083e00e1067830015c0ac0500244118084e006401c40d40690320180053ac0cba1c5070833c1900a004e826410dfe0fd070833c132091bc04a018008003c81c40c804c024011408203e01e00c005202400c00435887142820e106f03401800a004001e40e203e01800bc05bac0cba1c50b8038414009904882000e204f01800bc05bc20cf06482d814009e04c824411c084d006782bc1520a004e8244109bb41e00e0064831414009904a0204083bb41fe0f007703901c00de06a0334132081020f2036c1a00cf06302ec15e0a004e82501220848003e41920c5050026412809194038019807103681a80c806002080dc05a029eac70307003301900c004001c40c8060027810407c03c01c00c0053c20cd0568274133f20ee07203501a00cf064031414009d04c8244109b40d40648280132087d6065d0e285c0100079038813c06002f016f803841a00c506002b81580a004e826412208e04200c3c01a00c005702b01400910470232e016c0a004f026410bac0cba1c508003841bc0cf05002678a0f007003201140840380180015f20c90548280132094e283c01c007003501980c100070837819e0cd0500267401520a00488238119aa0c50548280132091,0x2102208f1fb41ecc1e801e1a1da71d1c1c5d1ba91adb1a00195b18f81895183217e9174f16c2164615851539146b13ef139612ae123b114610ef107c10160fbf0fab0f110e790df90d7c0d190c990c500b6a0aa909f509780915089507fb076407000668058d055104ad046403d7032602b6026d01fa0189014000e9009200490000) else (0x197817409e04c010407e018e046af0b002000c2054028013c04001d00cf7039019e0be05782a4122084d5e55409604a01c0071032018007603001680a403a019eac7030b80390100071032014009e03001680a7588580100061028013c08a0370100074033ac0cba1c50a083f8100071037018409e03001065d0e285801e00e004001c009e02000cf141760b705702440e2041018e3605702780fe04101fe3605702b013c04101f80b3b59c08d5e6342aa07142000ff07e83e41e00ee07203801800ba057827813a09103f018408203e01e00ec062019e284781e00e0038018009e03e010007c033c507802140e004c0247023579740aa809e04e026010006102f014009e04502080f0070029d6265d2e8071413808003081780b405001f00f007002000f8066e8027813809804001840bc05b02800f0041ac0cba1c507f830417c0af0568247579974ba01c50700338138071030013c08203e01c007c033abccba1c506002bc13e09c04c0244100071030810407c031d5e6340e283c01800b0057827c12208003f81c00c204101f0074033abccba5d00e283c013c09804001c00c204f02080fb5787141e00e006002bc13c09d04c0244118080038818408203e018eaf32e97e438a0fe072838015e09e04e824410007102080f8063ac4cba5f90e283fc1ca0e006002bc13c09d04882000e206102080f8062019d5e65c0e283801800b00578278130091040010407c02c01472033c16e0b0057827c109abccb81c507003001600af04e026012208003f81c40c004101f00b00517e038a0ff07702f81600af04700b0051fe0e406782dc1600af0426af07f03c0182080038818409e04502080f807803000ceaf31a07142820e006082bc13c09c04c02440c005e02080f803355028205e027811407c03c010007c03a01adda1c5078038019e0af04f8204083c08d5e16004001840bc050027808003a019e046af06002000c205f027811408203e0185550e284001e00e406a033c1760af03f01e00e1ac0cba5fa2e887141a00cf05782441180710368122aa047810806102780f807602000f8064009c08d5e55408f01840a804f02080f803e0190026af31a05041c00b604f026009e04502080f8032012aa8141042017809e04502080dc03e019dda0f0070033c18a0bb0578204083ab8bf01c50b8038019e0bb0578244100071030017c09a03000feaf070017c0a804f00ff141e00e006002e815c09f04e024411c04101f00c405e019dda0fd07c83c01c80e006f035019e0c9056820408397038a0f007003301800ba057027012208e02080f806202f00ceed0e283c01c00c005702b41520810380184082031d6065d2e895f838a0c004882000e206e030813c08203e01d80c005e01de283c01c006f030013c05f1e030813c07c02f010007c035abc23c0e002a013c07c03b017808003e01d8e01b40c204d02280f004001d00a65c0a082e813c09c037013c08a03e01e00c005e020cba1c50b804b81c009e04001c40c004f01f00c005fc507803801980c005d82b8138098048823810004f02080f806202fcba1c5078030017608003881840bc050027810407c030017807757174038a17004e0260100071037013c09004101f00c2fc07142e00e006782ec15209104001c40c005f027812006002f015809f58197438a0e406782c012208c0447141e00e006782c012208c04401c00c1d00aa812e07203800c806002780f806002f0168038009974ba01c508f02700bc03e010007c03200e,0x279d274426b7265425a02506247923df235f22fb22af225620ec206120171f3c1e6e1de11d6e1cad1bec1b111a6a198f18c117cc170b16b515cd154d14f71443137512e8127511e8115b10c1101a0f8d0ef30e4c0dcc0d590c8b0c3f0b800ad90a0b0964087c082507c1073406c3061c0575049c03ce031a023201bf0141008d0000)) else (if page < 27 then (0x7c83c01c20d406803041400410186803241820ad0500274123fe0e106a03401920c1050027758997438a0f007083501800ba057028013c09104001e4082030d6065d0e285c01f80f804001c40dc04f01876b358197438a17007e03e0100071037013c061c507802ec15c0a004f024410204101ff141e00d405d82b813c091040810407fda8cba1c507f03e01e00e006082000f204f02080c003397438a0fe07803841bc0c104c024410007e02080e0060019d6216004001840b0050027811404197438a0f806a82000e206102780c0040019cba1c507e03e01900c004282000e204101c00c38a0fe07803901c20c8060826012208102080c2000fe070835418a0c105073f0e283f81e00e106a03041400910408104061f20e507003501900c50608260082030e283f81e00d506703041300800278104060018e283f81c00d506082600be04f020ec307f03c01c009e038017c09f97438a14107803801900ae0560278100071037018009e03e01871423c0fe070027813007e030013c07c020e285041fc0e4070032015c0ac04f02000e206e030017c09e03e01871425c0fe07203801900ae05602780fc064030013c07c030fe07803801980ac05402000fc07002f011408203ee284b81fc0f0072033015c0ac05402780fc07003700fb81197438a14107002000e206e02400c004001fcb817e060821010007f037017808203e01e00e807003601872035019e0c505802a4140091f907803941c20c50608104061c507f03c019c0ae03801bc09f97438a17e07f03f01e00e404001c00dc04f01f6af0e285f82f017007f03e01c80d4066032015008003881b809e04101f00e0061f20f007083501920c10488104061fa0f807083501a00cd0640304140098f007703a81c20d406783301900c005702a014009804882123c05e02780f805e02000f806b8a0fe07801c00de04f017f141fc0f007203841800ae0560280122081020f141f20f007203841a80c906002c415c0a905002472e87142e00f806a82000e206e02780c38a0f0070837419a0c005702b0140091e283c01c00ce0580280122085e283fc1c80e106603041760a004882138a0d005f02ec1700b70580280122087dda1c507f83e01e00d406082ec102041e046af08f015009e03e010007c03200e005c001fe0f9072831416fc507803841bc0d4067828013a09104081c0083fe0e106a834018a0a0cba5d00e2847023009e04e0260078038010003001197438a0ff06a833c1800a004881c408203e01876b0be04b01f20e106f034014007102080bc05a00cd625d008f046013c098042013c08a03e01c00dc041c50780284130091020e350e283f81ca0ba02080fefc039019e0be0578238108041018df807202bc1560a703881040639701740b602080ff5898d81fc0f005b02b008203f018f141fe0ba057827c12207102080fc063c507f83c019e0cc05f02ec15e09102080c7fc1c80be05b82c015e08e0427141fc0e505d027808203f,0x21bf214f20f920961fc81f3b1ea11e231da51cf11c301bbd1b301a9619fe19a7190d189017f817871721165315c814ef1430138c12da1240117f111c10b910550fbb0eb90e490dcc0d0e0caa0c530bbb0b160a960a1809b4093608b8083807ab076106c9068005d9053f049803f103a7034e02db0275023601c3014500ba00570000) else (0x38a1700a083fc1e00e106a03301900c105802bc14009e04c0244100071032013c08a0410185f80e285c01fe0f806603201820b705802bc14008e04001c409e04101800b4033ac02e00f80660320100071037013c09804501800b72e04001fe0e406f035017c0b005782781000410187141e00c004c0244082030d5e160078033019008003801840bc04f0228080033abc2e00fe066032010007e038813c08a030016e5d0e285c02020e106a81c40dc04f0187141ca0af04c0244082039bf00ec057829012202c00e6870b805802580e40678330100071030813c08a03c01800b4052020cba1c50a083801980c804001c409e03001065d0e283e01ca0e004c02000e204f01800832e87142820f807803801580a804f0260100071027810406002ce406a033c18a0af0568280123da8cba1c50b803f01f0080038813c061c507c03c01c80e106a033c15e0980488204083d58e0665d0b8033019008003e81c40c804f0185c010007d03881b809e04d0185f025808003e81d009a04501e00c005a029bf01c50a083c01580a804e026007803b01c00c004001f00976b0b803f01f007102780b4053ca0e106a033c1980c505782a414009f04c02478a0ec070833c1980af056829014009f04c02478a0f005702601220410186ae0e283841a80c104f8244083c507803801a80cc0640304130084040810406197438a0f0070835019e0a004882040e2041c681c509703c01980c805701c009e03e01d80c38a0d505d028012204101eeb032e838418209f048810758197438a14107f03e01c008003881b809e03e0180082e8046013809802c0104011c507c83c01c20d4060828013e09102080c32e87142820e00660320100071037013c060020f907803541820410186a83141820ba050027813a091cb814106e02e815c0a004f025012206e027811407c03c01800835887142820e404001c40dc0610280134060020eac7032aa04b80dc06401f00c005e02d00f8013901a80cf06282c015a0a004882123004501c0080032016002eb032e871428208003881b80c205e02800c0041ac4ba011e04f02600a804f01f00ec04000e,0x1856172f162d158614df148813e1134712c712701217113c10af10220f540ef10e710dd90d3f0cdb0c500b8f0b290a9209fa09a3093d08a50818077e072706ce061a05c10536049c045303f00322028801ee017e0127008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1772 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11329 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000000000100000000000200000000000000008001000200101102000180014102000100020010000080220001000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11330 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11330 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11330 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11330 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11330 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11330 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11330 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11330 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11330 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11330 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11330 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11330 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11330 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11330 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11330 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11330 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11330 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11330 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11330 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11330 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11330 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11330 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11330 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11330 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11330 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11330 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11330 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 44, refAt (1728+i.val)<11330 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1772) : refAt i<11330 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11330, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1772) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11330, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1772
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db832480b6e0d8a02db806f80b6e0bba02db8450810b20547041f0151c285c054707430151c0e940547039904804063e1882018f81db8063e12da018f856f8063e16a6018f8482801e200df0dcf0037c344c00df026f0037c063c00df026b0037c049400df006f0151c2924054707290423401be04d6006f86d3801be1b9e006f80c1801be1a26006f8137801be00de02a380cc80a8e029202a384b380a8e1b2a02a386d280a8e136202a3823780a8e15f602a3830b80a8e14d602a386b080a8e075e02a3852582ba200df0b4f0037c09ac00df007d0037c369c00df0a1f0037c09b400df026f0037c373c00df02710037c2a1400df01830037c344c00df006f0151c1004054704b90151c0fd405470d3d0151c07c4054707c70151c26d4054704e50151c1abc0547022b0151c282c054706c90151c09fc054702950151c0a8c05b7025702d5401be04d6006f86d3801be1b9e006f80c1801be1a26006f8137801be00de02db820180b6e0b8202db80f780b6e1aca02db83e380b6e12e209bc8037c373c00df006f016dc019c05b7026b016dc01fc05b7007b016dc369c05b70183016dc287c05b70d13016dc09bc05b7026d016dc310405b70ae1016dc11bc05b70617016dc29ac05b70d61016dc0ebc05b70a7f016dc25c405b7019b016dc156c05b709e5016dc275405b70399016dc10d405b7049b016dc17fc05b7049f016dc1bc405b70a4d016dc107c05b705d7016dc106c05b705d5016dc105c05b708ff016dc1cdc05b70735016dc28dc05b70c6902d14063e023a018f807d8063e1b4e018f850f8063e04da018f81378063e1b9e018f81388063e0306018f86898063e11b2018f80c780b6e077202db81dd80b6e04a202db837c80b6e15b202db80d780b6e036202db81de80b6e078602db81e080b6e036602db81df80b6e1b2202db852480b6e0e5202db827a80b6e0d1202db83e380b6e1ac602db826f80b6e1a5e02db80d380b6e035602db80d480b6e049e02db820f80b6e141e02db859880b6e083602db859a80b6e082e02db853c80b6e13de02db839b80b6e1b9602db823c80b6e1ba602db82ea80b6e0e8602db853a81f02031f00fb00c7c01ec031f007d00c7c369c031f0a1f00c7c09b4031f026f00c7c373c031f027100c7c2a14031f018300c7c344c031f07f500c7c1084031f041d00c7c3104031f02db00c7c0fd4031f040300c7c1704031f0ab700c7c07bc031f0d3b00c7c1f1c031f09b500c7c13a4031f04e500c7c15cc031f07c500c7c15d4031f022700c7c22e4031f022b00c7c0764031f014300c7c04f4031f0af100c7c1dbc031f09d100c7c124c031f01a700c7c06ac031f01a900c7c1f94031f04f900c7c0e5c031f03e100c7c12ec031f018f01f9c255407e704a901f9c0fcc08f70523023dc0f6c08f703c7023dc346c08f70db9023dc116408f70dad022b40f1e188203c7820f80f1e14fa03c7820d80f1e0e8603c7820b8242a05b700fb016dc369c05b70a1f016dc09b405b7026f016dc373c05b70271016dc060c05b70d13016dc0b6c078f019901e3c0524078f096701e3c3654078f0da501e3c1354078f04d101e3c26c4078f098f01e3c26b4078f0a0d01e3c2bec078f0af901e3c270c078f024f01e3c07c4078f026501e3c0f34078f03cf01e3c0f44078f0b3101e3c1014078f0b3501e3c0874078f09af01e3c0e74078f092901e3c057c078f0a9301e3c15dc078f057b01e3c0f1c09ad02db807d80b6e1b4e02db850f80b6e04da02db846c80b6e010602db804080b6e00f602db803e80b6e04de02db86e780b6e04e202db854280b6e030602db868980b6e0fea02db821080b6e083a02db862080b6e05b6047b8125811ee0802047b825c811ee1a7a047b80f8811ee0f8e047b82a8811ee0fba047b84da811ee09d2047b8272811ee0d5e047b8578811ee0aea047b8113811ee0fc2047b8115811ee1416047b8114811ee0032047b8211811ee1a36047b8212811ee08b2047b83cc811ee08ae047b8344811ee0a8a047b82a3811ee126e047b8070811ee0f060622800cc1fd400330421000cc107400330af1000cc01ec00330c41000cc107c0033041b000cc105c0033073b000cc1cdc00330735000cc365c003308c3000cc185400330daf000cc315400330315000cc006408f70341023dc274c08f7000b062540b6e01f602db86d380b6e143e02db813680b6e11b202db86e780b6e1a2602db857080b6e1bae02db834480b6e05b6047b8378811ee093e047b8318811ee1482047b82ff811ee1b6a047b821a811ee08f6052985a4835fa05b70da7016dc287c05b70ae1016dc03ec05b7026d016dc236405b70dd7016dc1a2405b7007f016dc01ec05b7026f016dc373c05b70271016dc060c05b70243016dc344c05b70c41016dc107c05b7041b016dc105c05b7073b016dc1cdc05b70331016dc23cc05b70479016dc372c05b70acd016dc034405b702db0294c0f340a5303cf0294c06d40a530d450294c10140a530dd30294c127c0a530d150294c17fc0a5306ed0294c10d40a5307e50294c093c132d02db819880b6e083602db803f80b6e030602db850f80b6e04de02db81db80b6e05b6052981b4814a606c6052984d8814a60bb60529829482a0e045a0a8383378175211e703310479c107c11e7041b0479c01f411e701830479c287c11e7026f0479c29e411e707b90479c0edc11e70adf016d41ee6083e07b9820d81ee60bba07b981d581ee6030607b9812181ee607a607b981eb81ee611e607b9854181ee61b8a07b9811581ee6096205d6816dc09b405b70ae1016dc0b6405b7023d016dc03ec05b708d9016dc1a2405b7011d016dc042c05b7026f016dc0edc05b70d3f016dc2d2408f902d9807d80b6611b202d9834480b66122e02d982e880b66023a02d9808580b66044202d9810f80b66126e02d9859480b6605b202db816d81ee6088207b9806f81ee6159a07b9857581ee21baf00fb06ebc369c1baf0a1f06ebc09b41baf08d906ebc373c1baf018306ebc344c1bad) (ReplayFast.packedGroup 4 0x1f30d13007cc369c01f30dcf007cc060c01f3019b007cc275401f30971007cc087401f3006f007cc287c01f3026d007cc09bc01f30271007cc2a1401f307f5007cc108401f3041d007cc310401f3018f007cc096c01f301b5007cc0f5401f303d3007cc371c01f307c7007cc01e401f302a3007cc1bc401f3049f007cc18c401f305ff007cc11cc01f30435007cc290401f300f90086c043402270113014bc0b6c052f02a5014bc0a5c05630b0f0158c0e64056304570158c1924056306c50158c037c056304590158c228408590297820b80a5e03360297850f80a5e04da0297813780a5e04e20297854280a5e0306029783fa80a5e08420297820e80a5e08320297856880a5e08ba0297849280a5e155e029781d280a5e00be0297821680a5e08b20297852580a5e0cca029781ad80a5e08d20297822b80a5e1b6202968152c344c054b0da70152c373c054b01830152c066c054b09d50152c0a8c054b06f10152c127c054b05ff0152c10d4054b071d0152c0874054b0a1f0152c09b4054b026f0152c09c4054b0a850152c1fd4054b073b0152c1cdc054b005b0152c017c054b04550152c2494054b0aaf0152c0e94054b09010152c10b4054b07490152c292c054b03990152c0d6c054b02a50158c0b3405630db1015840b6e033602db810e80b6e143e02db813680b6e04de02db813880b6e150a02db80c180b6e083602db83a180b6e161e02db81cc80b6e0bb6))
def a0 : List (Nat × Nat) := [(12,0xcb81c50a083c01b00c105602a014009e04e026012804101e00c0014008), (55,0x1c50a083c01c209804881c4082030), (124,0x38a0ff07803841a80cc064027813009104001c4082030), (337,0x65c07f83841820b0050027808203f), (364,0x6af0a084041fc0e106a03301900c104001c409e04502080e0060029), (365,0x1dacc681c507f83841820af050027812208e04001e40e206e02080fc070030), (483,0xcb80f606082d813c09c04c025810004101d00e0060008), (988,0xcb811c07283141820af04880b003e019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1835f802c6147600b18237802c60c0200b18116802c6049e00b1805c802c6023a00b185f6802c612c200b1821f802c617de00b18058803e6015e00f982a0803e60a8600f981aa803e6069a04a08078c01bc01e3063d0078c369c01e30a1f0078c09b401e3026f0078c373c01e302710078c2a1401e301830078c344c01e30c410078c292401e309710078c066c01e309d50078c03c401f30149007cc366c01f304d5007cc26c401f3041f007cc08cc01f30af9007cc24d401f30afb007cc241401f305d5007cc342c01f305d7007cc2ba401f30079007cc0c7401f3039d007cc2b8c01f30087007cc08ec009500f18689803c61b4e00f186e7803c6030600f180cd803c613aa00f18524803c612e200f1810e803c600de00f1831e803c60eee00f1850f803c604da00f18137803c604e200f18542803c6188200f18078803e6080600f98200803e60dce00f986e3803e60eb600f98551803e6149a00f98237803e60c0200f98301803e6083e00f98151803e612c200f9820d803e600f200f9821f803e6082e00f9803f803e60c3200f9839d803e60e6e00f98399803e60e0600f9820a803e60f9200f984cf803e61a4600f9829f803e60016048a8078c25b401e30dd10078c2d4c01e308630078c2b3c01e306db0078c1f1c13d5006f86d3801be143e006f8136801be04de006f86e7801be04e2006f8542801be0306006f8689801be1882006f8037803c601e200f981dc803e6077600f9856c803e6035e00f981de803e6078600f981e0803e6036600f981df803e61b2200f98524803e60e5200f9827a803e60f8e00f986b2803e609e200f986ae803e6034e00f980d5803e6066200f9853d803e60e4200f98566803e61ada00f9820f803e6142e00f983a1803e6095200f984848226201e30da70078c287c01e3026d0078c09bc01e30dcf0078c09c401e301830078c344c01e300f1007cc09ac01f30121007cc049401f300f90089c0664022701490089c259c02270d950089c26c402270afb0089c21fc02270a0d0089c0f34022703cf0089c100c022704970089c1014022703af0089c292c15d100f98078803e6024a00f98090803e6169e00f98135803e60f3e00f986d3803e6143e00f98136803e604de00f986e7803e604e200f98542803e6030600f98689803e6188200f9807c8044e1ac2011382178044e08560113830b8044e0bfe011382378044e093e011383738044e0bd2011384578044e1aca011383e38044e13560113820f8044e04960113869e8044e0d5e0113843f8044e0aa2011383ee8044e136a0113820d8044e0c420113813f8044e09de011381568044e05660113814a8044e082e011381e48044e062a011386298044e14620446807cc09ac01f30da7007cc373c01f30183007cc287c01f30d13007cc09bc01f30971007cc066c01f309d5007cc10d401f305ff007cc127c01f300f3007cc100c01f30401007cc1b9c01f303d5007cc0f4c01f3075b007cc2a8c01f30497007cc126c01f3041f007cc110c01f303af007cc29fc01f306c5007cc1de401f3083d007cc106c01f30449007cc0e6401f30257007cc105c01f30a31007cc175401f30737007cc2d340e6900f380cd803ce04d600f380c1803ce12da00f385a9803ce10c600f38567803ce14d600f384f5803ce0c2e00f383e3803ce08de05e88078c01bc01e30da70078c287c01e3026d0078c09bc01e30dcf0078c09c401e30a850078c060c01e30d130078c043401e307c70078c03c401e701990079c259c01e70d950079c134401e708710079c263c01e704d50079c2bec01e70af90079c270c01e703cd0079c0f3c01e704030079c101401e709af0079c2ba401e703610079c057c01e7039d0079c15dc01e70a930079c1a3c01e704fd025b403c61b4e00f186e7803c6030600f1850f803c604da00f18137803c604e200f18542803c600de00f18086803c60f8e00f18689803c60fea00f18210803c6083a00f18620803c601f200f18089803c6049600f18200803c607ea00f1869e803c603e200f18241803c60aa200f183ee803c6136a00f18274803c6045600f18578803c6097a00f18113803c6025e00f1803c803c60b2e00f181bb803c6049200f18566803c609f200f183f2803c6140600f18217803c6047600f180b5803c604ca00f18202803c60bfe00f181ef803c6093e00f18474803c6142e00f18211803c60c4600f18374803c6084a00f18582803c601e600f180788063e01ee018f85908346a022700f90089c369c02270dcf0089c060c02270a1f0089c09b40227026f0089c09c402270a850089c01bc0227010d0089c1f1c02270c410089c044c031f03cd00c7c0f3c031f040300c7c371c031f040500c7c01e4031f024900c7c2b34031f0d0100c7c10bc031f0a1b00c7c17fc031f074300c7c127c031f06f1020f4044e01f2011386d38044e1b9e011380c18044e143e011381368044e04de011381388044e150a011380378044e021a011383e38044e1a26011383fa8044e08420113820e8044e1882011381db8044e1356011381268044e156e0113869d8044e0c8a011383e28044e136a011382728044e0ae6011381138044e1172011384e88044e15e2011384428044e10de011382ba8044e04560113809e8044e00f2011382498044e0492011385668044e0356011383f28044e09f2011382178044e04ca011381f08044e0bfe011384aa8044e09760113824f8044e07b6011382548044e1132011381e38044e1aee011383118044e115e011380798044e01e20113807b8044e08560113868d8044e105a0113822b8044e0f32064e8086c1fd4021b04210086c1074021b026f0086c3104021b0adf0086c01e4021b0a7b0086c091c021b0af10086c1cec021b094703be403e61b4e00f986e7803e6030600f98137803e6043a00f984b8803e601f2010d825c804360f8e087e807cc344c01f30da7007cc373c01f30183007cc066c01f309d5007cc087401f300f90086c100c021b05c10086c07bc021b0d3b0086c1f1c1529) (ReplayFast.packedGroup 3 0xa1f007cc09b401f30271007cc2a1401f307f5007cc108401f3041d007cc310401f303b7007cc34ec01f307c5007cc076401f30143007cc04f401f30573007cc2bc401f309d1007cc22e401f30493007cc1dbc01f301a7007cc06ac01f301a9007cc1f9401f304f9007cc0e5c01f303e1007cc255401f304bb007cc097401f303db007cc12a401f30385007cc0f1c01f30423007cc22bc01f306cb007cc22a401f3042b007cc199c01f30825007cc197401f30acd007cc18b401f3035b007cc2ae400f100b1831e802c60eee00b186d3802c6143e00b18136802c604de00b186e7802c604e200b18542802c6030600b18689802c60b8200b1825c802c60bd200b1856f802c6136200b1823e802c6021a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdd868d80376115e00dd83118037608ae00dd822c803760f3200dd84a280376085600dd8356803760a8e00dd84128037606a600dd806e822a201f30da7007cc373c01f30183007cc01bc01f300f1007cc02c401f307c7007cc344c01f3026f007cc26ac01f304e9007cc089c01f309b5007cc15d401f304e5007cc35fc01f3063d007cc1ddc01f3) (ReplayFast.packedGroup 1 0x660fea0019821080066083a00198578800660c7a001986208006600fa0019803d80066010200198041800660032))))
def a1 : List (Nat × Nat) := [(12,0x38a14107c03c01c80d806082b01500a004f0270130094038012008203c0180030014008), (55,0xe283c01c209804881c4082030), (88,0x38a0fe078026012208504001c0082030), (120,0x1c507f83c01c20980488200082030), (121,0xe283fc1f00f007203781a80c10578244102041), (124,0xe283c01c80e106a032013c0980488200082030), (134,0x7142800c105802bc1300850400104078030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf38058803ce150a00f38121803ce188200f38124803ce032a00f38248803ce034e00f380d2803ce01e6018f80af8063e0fbe018f81f18144a02bf0c4100afc241402bf00f9003c4044e03aa011380ec8139201f30423007cc109401f3026d007cc03ec01f308d9007cc1a2401f3011d007cc036401f30d99007cc127c01f30627007cc17fc01f300bf007cc1a7401f3042f007cc1ec4086900f380d2803ce049200f38136803ce04de00f38138803ce150a00f38620803ce083e00f382eb803ce083600f38376803ce082e00f38196803ce11fe00f3839d803ce0e6e00f3803c803ce00f600f3803f803ce175a00f3851b803ce0b4600f3811b803ce18d200f3839a803ce0dfe09b48058c369c01630d130058c287c0163026d0058c09bc01630dcf0058c09c4016301830058c006401630d2b0058c1f1c01630a850058c31040163019b0058c2754016300dd0058c02c401e707770079c18f401e700f10079c100c01e704010079c1b9c01e7075b0079c2a8c01e70a390079c131401e708eb0079c107c01e70a510079c17d401e704e90079c10d401e7041b0079c089c01e704170079c1cec01e70dcd0079c031401e700d30079c1d4401e70d970079c285c01e707430079c271401e703990693403c6016200f18689803c61b4e00f186e7803c6030600f180cd803c613aa00f1850f803c604da00f18137803c604e200f1800c803c61a5600f183e3803c6150a00f183fa803c6084200f1820e803c6188200f184b6803c6109600f18681803c6132600f183f2803c6080e00f184c1803c6130200f18578803c6047600f18033803c615a200f18241803c600f200f181bb803c6010200f18043803c601b200f18085803c6097600f18037803c619e200f18130803c6115200f1813d803c604e600f18406809d201bb019b006ec060c01bb0d2b006ec1f1c01bb026f006ec257401bb04d1006ec135401bb0a0d006ec26b401bb096d006ec100c01bb04010262402c61a2600b186d3802c61b9e00b180c1802c6033600b184ea802c6143e00b18136802c604de00b18138802c6003200b18695802c60f8e00b18542802c6188200b1805880376080600dd8200803761b8e00dd86df80376098a00dd820f8037609d200dd81138037601ba00f1803c803c6142e00f183a1803c6161e00f181cc803c61a4e04a4806ec310401bb0a1f006ec36fc01bb041f006ec106c01bb0417006ec1cdc01bb073b006ec371c01bb06e7006ec100401bb0403006ec060c01bb026f006ec09b401bb007d006ec01ec01bb00fb006ec1ee401bb0615006ec375401bb07430657402c61a2600b186d3802c61b9e00b180c1802c6033600b184ea802c6143e00b18136802c604de00b18138802c6003200b18695802c60f8e00b18542802c60fea00b18210802c6083a00b18620802c612da00b18425802c61a0600b184c9802c60fca00b18203802c6130600b184c0802c615e200b1811f802c6047600b18568802c600f200b18041802c6010e00b1807d802c6021600b1846c802c600ce00b181fa802c6090600b18115802c606ee00b1825d802c604c200b18037802c6084600b186de802c609e600b18072802c60a9200b18220802c6065600b1818d802c611da02a68037c107c00df05d70037c106c00df05d50037c19e400df0417047f4019e098a0067845c8019e028e04e2800cc373c00330d13000cc09bc003300190033c09ac00cf00670037c29241ac5006786e78019e003200678033801be169e006f8135801be00de00b186d3802c6143e00b18136802c604de00b18138802c6150a00b180c1802c61a2600b183cf802c6016200dd86b080376085e00dd813e803760c2e00dd8475803760d7a00dd8373803760bd200dd86d2803761aca00dd84d58037616aa00dd83e380376054200dd8241803760d5e00dd84da8037608da00dd84cf80376045600dd827780376052600dd812b8225a016300190058c09ac0163006f0058c18f401630da70058c373c016301830058c287c01630d130058c09bc0163026d0058c25c40163019b0058c2754016300f30058c100c016306e70058c06d4016303d50058c0f4c0163075b0058c11bc016308eb0058c1f1c0163041f0058c349401630a270058c106c016305d70058c0ebc01630a7f0058c1b140163094f0058c105c01630a4b0058c1cd4016303990058c09a40163073b0058c2ba4016305d50058c15a40e6d00198037800660c7a001983bb800661b4e0019850f8006604da00198137800661b9e0019813880066150a00198689800661882001980788006601620019800c8037604a200dd837c80376035e00dd80d88037616ae00dd835d803761aba00dd86b18037608de00dd8300803760c0600dd859380376147600dd852f80376066200dd810f803760c2e00dd84b080376159a00dd85f6803760cba00dd85f78037600f200dd808e82c32003300dd000cc01bc003300f1000cc02c400330dcf000cc09bc00330019007cc259c15f500dd80378037601e200dd8058803760c7a00dd83bb803761b4e00dd850f8037604da00dd8137803761b9e00dd813880376150a00dd86208037604b600dd820180376080200dd8373803761a8a00dd86e3803760eb600dd855180376147600dd8475803760c0200dd85668037617da00dd821a8037612c200dd803c80376087e00dd85f780376023a00dd8354803761a9200dd80818150a00330da7000cc01bc003300f1000cc02c4003307c7000cc18f400330a1f000cc09b40033026f000cc373c00330271000cc2a1400330183000cc344c003307f5000cc10840033041d000cc3104003309ab000cc35fc003309b5000cc13a4003304e5000cc15d400330227000cc08ac003300f9000cc092c003306af000cc1544003307dd000cc04bc003307e1000cc2bc400330229000cc0ddc00330019006ec01e401bb0249006ec2b3401bb07e5006ec13e401bb0a03006ec199c01bb02a1006ec05ac01bb042b006ec016c01bb0955006ec22bc01bb05d7006ec0f7c1065) (ReplayFast.packedGroup 3 0x18f800c8063e1a56018f81db8063e01e6018f83e38063e0226018f81268063e0162018f85428063e1882018f853d8063e00fe018f807d8063e0002018f85878063e130e018f82ed8063e04ca018f848b8063e0c42018f86618063e05be018f86aa8063e10a2018f80688063e049e018f84da8330200030c410000c09b40003026f0000c09c400030a850000c106c000304170000c1cec00030a7b0000c01fc0003007b0000c0cc4000307370000c0934000305d50000c168c000302370000c0c4c000305890000c32bc0003090b0000c2ea4000300010310403ce04de00f38689803ce1b4e00f386e7803ce030600f3850f803ce04da00f38138803ce003200f38695803ce0f8e00f38089803ce0a56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26f00c7c373c031f027100c7c060c031f001900c7c34ac031f03b700c7c03cc031f00b100c7c1f1c031f018f00d2c285c034b074300d2c016c034b098300d2c0e14034b039900d2c2874034b0ac700d2c261411ed018f820d8063e082e018f839b8063e0e76018f86898063e1b4e018f850f8063e04da018f81378063e1b9e018f81388063e0306) (ReplayFast.packedGroup 1 0x31f041f00c7c106c031f041700c7c1cdc031f0d1300c7c369c031f0a1f00c7c09b4031f))))
def a2 : List (Nat × Nat) := [(0,0x18d038a0e006e03341820b604f0260122080027810407c030), (12,0x7141e00e104c0244082030), (51,0xf0070034419c0c805802a014e0a004c024411c084), (55,0x32e04d81740b604f0260082026), (88,0x1c507f83c01a80980488200082030), (110,0xe283fc1e00e006a03381820af050027c130091), (120,0x38a0ff078039013c0980488200082030), (121,0x1c507803901a80cd05f827813009104001c4082030), (124,0xcba1c50a083f81f00e4070035010007102780f8060020), (137,0x37419a0c5058028012208e), (175,0x32e87141fc0f807203801a80b604c02000e204f02080f8078030), (199,0xcb81c507c03c01c80d4064027813009104001c4082030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd83e3800361882000d81db80036049a000d8006800c6084600318212800c608de0031830b800c6004200318566800c6085e00318333800c6105a003182ff800c61ade0031824f800c608a60031813b800c6151600318365800c60dd2003182fa8221a004304230010c10940043046f0010c185c0043026d0010c09bc004302710010c2a1400430c410010c057c004307770010c18f4004306670010c2094004304530010c188c004306cb0010c278c1631000d86d3800361a26000d850f8003604da000d8137800361b9e000d8138800360306000d800c800361a56000d83e38003601e6000d81db80036140a000d811380036117e000d80cc800360162000d862080036083e000d820d80036082e000d839d800360e6a000d80d380036095a000d800680086159a002186858008600b200218484800861306002185ef800860bba002181328008604b200218010800c605fa00318173800c60ace0031806981fc2004300590010c2b34004304170010c1cec004303150010c0cc4004302270010c0664004307c70010c060c00430c410010c00cc004305310010c2b24004300210018c00c4008f07c30023c1f54008f036d0023c176c008f0a530023c2114103500338566800ce044e003380cc800ce0f8e003380c1800ce046600338023800ce1596003383ea800ce0bb6003382d2800ce006600f7807b8072614a601c9848b8206a001b041f0006c106c001b04170006c1cec001b03310006c22fc001b07350006c369c001b0d130006c287c001b026d0006c09bc001b0dcf0006c09c4001b01830006c0064001b0d2b0006c1f1c001b0a050006c089c001b024d0006c0664001b0a850006c3104001b0a7b0006c01f4001b007b0006c230c001b06150006c08cc001b07fd0006c134c001b02370006c19a4001b05c50006c1044001901a782ea8069e161e01a7843381292001b02370006c0224001b041f0006c106c001b04170006c1cec001b07350006c0c54001b000d00d3c069c039305d700e4c16040393076700e4c08a40fc501a7820b8069e0f8e01a780c18069e095201a784848069e0e5a01a780968313a01e700b10079c369c01e70d130079c287c01e7026d0079c09bc01e70dcf0079c09c401e701830079c006401e70d2b0079c1f1c01e70a850079c310401e700f300d3c1ddc034f063d00d3c069c0393024b00e4c063c039301c900eac108c03ab062300eac22bc03ab06cb00eac109403ab042b00eac11bc03ab066700eac209403ab045300eac1b3c03ab0b0700eac036403ab0acd03a240726030601c983e380726090601c9850f8072604da01c981378072604e201c9854280726039201d5824880072034f00f300d3c18f4034f042700d3c02c4034f001900d3c1e7c034f0da700d3c287c034f0d5900d3c1ddc034f0d1300d3c09b4034f026f00d3c373c034f027100d3c060c034f0d2b00d3c1f1c034f0a8500d3c3104034f03b700d3c14ac034f011300d3c069c03ab042300eac10e403ab08af00eac109403ab042b00eac11bc03ab08eb00eac199c03ab045300eac2aac03ab0acd058c4069e04de01a786898069e1b4e01a786e78069e030601a7850f8069e04da01a781388069e003201a786958069e0f8e01a780898069e049a01a7820f8069e083601a7820b8069e0e7601a7839b8069e034e01d580d28075603aa01d9850b807660356074280eac006403ab0da700eac287c03ab026d00eac09bc03ab0dcf00eac09c403ab0a8500eac344c03ab0c4100eac29ec03ab007f00eac036403ab0ce700eac159c03ab0b1b01714069e143e01a781368069e04de01a781388069e049201a782488000201e700b10079c369c01e70d130079c287c01e7026d0079c09bc01e70dcf0079c09c401e701830079c006401e70d2b0079c1f1c01e707f50079c108401e7041d0079c106401e700f300d3c120c034f018f00d3c069c03ab01c900eac108c03ab015f00eac109403ab0acd00eac11bc03ab042f00eac185c03ab082d00eac35bc03ab073b00eac33fc03ab066500eac105c03ab01ab00eac017c08b901c983e380726030601c9820f80726039201d5850b807560356074280e4c107c0393041b00e4c105c0393073700e4c1cec0393018300e4c1f1c0393048300e4c08ac03930a1f00e4c09b40393026f00e4c09c403930a8500e4c310403930a7b00e4c01f4039301a900e4c06ac039305d700e4c12c40393073500e4c2a1c039309c900e4c04e4139d01ab84c3806ae073201ab8254806ae070a01ab850e806ae158e01ab84c2823da0353008700d4c01fc0353007b00d4c106c0353041700d4c1cec0353033100d4c1cdc0353026d00d4c3104035305d500d4c23fc035305a300d4c312403530a3700d4c0c4c0353073300d4c1054035307c900d4c32b4035300cf00d4c23841aa901a783e38069e143e01a781368069e04de01a781388069e150a01a781248069e092201a780af80072031f06af00c7c3104031f07df00c7c1ed4031f058500c7c072409d1001d80ca800760492001d8115800760486001d862080076083e001d82eb800760836001d837680076082e001d8196800760e76001d839b8007600f2001d85098007600fa001d803d8007600fe001d818c800760962001d85d6800760b46001d8399800760e6a001d818980076003a018f820a8063e0272018f83e4810ea01e700b10079c369c01e70d130079c287c01e7026d0079c09bc01e70dcf0079c09c401e701830079c006401e70d2b0079c1f1c01e707f50079c108401e7041d0079c106401e70c410079c0edc01e700f300c7c0694031f018f00d3c108c034f042500d3c11bc034f061700d3c057c034f0acd00d3c10bc034f082d00d3c17fc034f0d6f00d3c127c034f045300d3c1994034f027700d3c1ba4034f0a8b00d3c033c110d015f81368057e04de015f81388057e150a015f83fa8057e0842015f820e8057e1882015f80af8069e01f201a785878069e15e2007880d2c3104034b0b0900d2c1f7c034b039f00d2c0ebc0359) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5980cc801660baa00598018801660fc2005983e18016613ea0059811280166038600598019801660bae0059818e80166008e005984d480166150e005984e18016617ee005981e2801660bba0059811d8016609a60059818d80166009200598304801660d2a0059811b801660c9a005982dc8016606ae00598407801660ece04628023c1cec008f0c410023c01e4008f007b0023c01f4008f026d0023c28bc008f07350023c0cec008f05c50023c2454008f02330023c361418d100338254800ce121200338544812f2006303610018c0ddc1405000d8689800361b9e000d86d3800360306000d8079800360332000d80d2800360162000d850f8003604da000d81378003604e2000d800c800361a56) (ReplayFast.packedGroup 2 0x1660fea0059821080166083a005985cf8016615e20059850f8016604da005981378016604e2005985428016618820059803c8016601f60059846c80166083e0059820d801660bb60059820b8016601120059804380166010600598040801660306005983e3801660906005981158016607ea))))
def a3 : List (Nat × Nat) := [(6,0x38a0f007203501900980488200082030), (14,0x32e030417e0b60578278130091046821010004f0228104078030), (16,0xcba1c507f03e01e00e407003501820af04c023810004f026010407c030), (24,0x5f02d81600af054023811a08b), (25,0xba01c507203501980c105d82c015e09f0470234114084), (35,0x5d00e282f816c0a004e026011c08002080f807803b01c00dc06000c), (44,0xcb81c507203501920c105b02bc14009f04c0244108080038810407c030), (121,0x38a0f0072035013c0980488200082030), (175,0x65d0e283f81f00e407003501820af04c0238100071027810407c030), (199,0x3e41e00c906283041600a00488238082030), (210,0x7c83c01820be0580280082030), (212,0x6340e285041fc0e006702d813c098042013c08203e), (213,0xe283f81f00e406082f81760b705802bc11c084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb108023c0034008f02450023c344c008f026f0023c10cc008f09c70023c27fc008f041f0023c106c008f05d30023c1d04008f04170023c323c008f0ca1039d400860fea00218210800860e02002184f980086083e0021831e81aea00330245000cc09bc00330b0b000cc1fd400330421000cc361c00330d4704fb400361a26000d81378003604da000d86d380036143e000d86e7800360306000d8138800360032000d869580036001a00218019800860042004782018011e08020da28019c1be400670d910019c244c08dd002185a78008604d6002183e380086030600218010800ce0906003380c7800ce1706003380cd800ce12da00338425800ce1a06003384c9800ce13020033854a800ce130600338018800ce097600338436829a200430b4f0010c09ac004307c70010c060c00430c410010c0edc0043052b0010c044c0043001d0010c2e0c004307df0010c0f8c004303af0289400760f8e001d80c1800760336001d84b6800761096001d82038007600ce07e48006c369c001b0d130006c287c001b026d0006c09bc001b0dcf0006c09c4001b01830006c0064001b0d2b0006c1f1c001b000d000ec06bc003b01b1000ec0ef4003b03c3000ec06cc003b04c5000ec0074004301990010c1f9400430a9f0010c25b41521001d86d3800761b9e001d80c1800761a26001d850f8007604da001d81378007604e2001d800c800761a56001d83e380076001a001d80d7800760362001d82628007609d2001d86c8800760366001d81dc800761882001d8078800760ff2001d86ae80076003a00218010800ce159a003383a1800ce154a0033851d800ce1ad2041e8010c0cc400430a850010c3104004300790010c0364004301a90010c107c00430dc1067840076032e001d825680076161e001d81cc800760e42001d845c8061a001b0da70006c344c001b0a1f0006c09b4001b026f0006c373c001b02710006c060c001b00190006c34ac001b07c70006c2a14001b00b10006c0034003b03cd000ec0f3c003b0403000ec1004003b0d5f000ec1014003b04c5000ec1394003b07e5000ec0924003b0491000ec0664003b09b7000e400360162000d86d3800361a26000d850f8003604da000d8137800361b9e000d8138800360306000d800c800361a56000d83e380036150a000d83fa800360842000d820e800360832000d86208003601e6000d80cc80036034a000d8006800860496002185cf8008609060021811580086004200338566800ce085e003382ff800ce093e003380198011e0846004783118011e1516004784578011e0d96004782128011e0856004782378011e11d6004784168011e08a6004783748011e1ade004782fa8011e0e76004784df8011e14120047807f8011e150e0047858e8198200670dcf0019c008400670acd0019c369c006701830019c344c00670a1f0019c09b40067026f0019c09c4006700190019c34ac006707c70019c0034006704830019c08ac006707f50019c10840067041d0019c03cc00670b9f0019c2bc4006703f50019c0664006701a50019c02c400670a850019c31040067041f0019c106c006704170019c176c0067073b0019c00cc008f04ad0023c2804008f08670023c0994008f07d70023c1f0c008f09c90023c1774008f03770023c1cd4008f08b10023c08ec008f016b0023c2554008f02610023c011c009f02f50027c0bf4009f03010027c02ec140d0047818d8011e085e004785b28011e0bbe004781778011e017e09b28019c107c0067041b0019c105c006701990019c00c4006700330685400860fea0021821080086083a002186e78008601e6002186d380086001a002185cf8008615e200218689800860306002180cc80086034a0021805880086143e002181368008604de0021813880086003200218695800860f8e002185428008618820021803c8008601b200218023800860846002180108013e02be004f86788013e084a004f80478013e0c7a004f813c8013e0d9e0b068023c1fd4008f04210023c1074008f0dcf0023c03cc008f0da70023c0034008f0b9f0023c2bc4008f0a1f0023c09b4008f026f0023c09c4008f0a850023c3104008f00790023c020c008f007d0023c060c008f0d130023c0064008f0d2b0023c1f1c008f04830023c08ac008f03f50023c0664008f01a50023c02c4008f041f0023c106c008f04170023c176c008f073b0023c0164008f00470027c12b4009f0a010027c2be4009f08670027c06ac009f02650027c0964009f07d70027c2724009f05d70027c353c009f05dd0027c1cd4009f0c5b0027c0c6c009f05c50027c013c0a910047802c8011e1b9e004780798011e1b4e004780068011e173e0047820f8011e0836004782ed8011e082e004783fa8011e08420047820e8011e15e20047850f8011e04da004781378011e04e2004785428011e18820047803c8011e023a004780448011e010e004780418011e0102004780c18011e1a260047800c8011e1a56004783e38011e0906004781158011e07ea004780cc8011e0162004782ea8011e0062004783f08011e0f86004780198011e13ea004781128011e0bae004780e18011e063a00478023803de135200f78543803de138600f785fb803de078a00f782ee803de04b200f7811d803de09a600f78356803de1a9e00f78024803de0c1200f7834a803de0d3200f7811b803de175e00f782fe803de020e00f78407803de0ece0462802cc107c00b3041b002cc105c00b3073b002cc373c00b300f3002cc369c00b3000d002cc2e7c00b305db002cc1fd400b30421002cc107400b30af1002cc287c00b3026d002cc09bc00b30271002cc2a1400b30c41002cc01e400b300fb002cc020c00b30081002cc060c00b30d13002cc006400b30d2b002cc1f1c00b30483002cc092c00b30199002cc069400b300b1002cc236400b30059007bc12b401ef0a01007bc219c01ef01ab007bc099401ef07d7007bc272401ef05d7007bc322c01ef05dd007bc1cd401ef0cc3007bc2cfc19f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x798313801e6096a0079801f801e608b60079820b801e60e760079839a801e606620079818a801e615e6007985c9801e601aa00798124801e60dbe0079826a801e619de00798119801e608aa007984ed8182a00b3000d002cc091400b30d13002cc09bc00b30433002cc271c00b309ff002cc106c00b305d3002cc105c00b3003b002cc1cec00b30c8f06524013e0866004f80068013e04da004f81378013e035e004f83fa8013e0362004f848e8013e1a26004f81228013e138e004f80108013e0fb6004f80f68013e049e004f85da8013e13fe004f82108013e008e004f835d8013e0c7a004f83138013e007e004f822d8013e082e004f839d8013e0e6a004f81988013e1726004f84988013e18c2) (ReplayFast.packedGroup 2 0x4f82198013e001a004f84ff8013e04da004f81378013e035e004f83fa8013e0362004f848e8013e1a26004f81228013e138e004f80108013e0fb6004f80ee8013e03da004f81278013e176a004f81288013e0842004f86208013e009e0079802c801e6083e0079835d801e60c7a))))
def a4 : List (Nat × Nat) := [(6,0x38a0f004c0244082030), (12,0x1c5072035019e0ae0500244082031), (14,0x7f83c01c80e006703201820af0500260122084), (16,0x7141e00d505702a0082031), (25,0xe283c01c00d50608204082030), (35,0x65c0e283c01c00cc06002b813c09c04c0244100041), (39,0x1c507803541800ae04c0244100041), (44,0x6340e283c01c00cc06002b813e09c04c0244100041)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x197831e8065e017e019780208065e093e019782ff8065e096a019781368065e04de019780d88065e035e0197837c8065e04a2019782198065e009e019784ac8065e048a019786898065e1616019783fa8065e08420197820e8065e1882019780cd8065e19f6019780cb8069e034601a784c88069e199601a7866c8069e085e01a786ce8069e0d1a01a785da8069e00ea01a7822c8069e01b201a7857a81cea0337000d00cdc27fc0337063d00cdc02fc0337004300cdc09b40337026f00cdc06c4033701af00cdc10cc0337024500cdc344c033707f500cdc10840337041d00cdc2bc403370b8500cdc115c03370bb500cdc1cec03370b9302594065e01e60197803d8065e02d60197835d8065e0c4e019780068065e13fe0197831e8065e017e019780208065e04da019781378065e035e019780d88065e171a0197837c8065e0866019780278065e12b2019781228065e1a26019784e38065e1616019783fa8065e08420197820e8065e1882019780cb8066e0bba019b822c8066e0836019b839d8066e13ba019b839b8066e0662019b85c98066e0e6a019b86698066e1392019b80b28066e081e019b86ce8066e08aa019b803a8066e00fe0cb280cbc02fc032f049f00cbc17fc032f04b500cbc09b4032f026f00cbc06c4032f01af00cbc0944032f043300cbc2564032f0b0b00cbc3104032f0bb500cbc319c032f0c6500cbc2cec032f068d00cbc3674032f043500cbc01d4032f00d900cbc1fdc032f06d500cbc22240519016b8079805ae00f6016b837c805ae08de016b830b805ae04da016b8137805ae0362016b80d7805ae04a2016b8027805ae001a016b8122805ae1a26016b8219805ae138e016b8585805ae083e016b820d805ae082e016b8687805ae0e76016b8124805ae02d6019780d18065e0336019782ee8065e176a019780cb8069e0e6a01a782ed8069e008601a7851c8069e19ae066680cdc27fc0337004100cdc03dc033708d5051c4065e047a0197820f8065e08360197820b8065e0e76019781988065e1882019780068065e048a019786898065e04de019782198065e138e019785858065e009e019786878065e04920197803d8065e02d6019784c88065e1b3a0197803a8065e01b2019780d18065e01e6019781368065e0362019780d78065e0df2019781288065e13fe019781208065e176a019783ed8065e0e6a019781278065e030e019785a38065e19920aa480c3c20e415e50183866482a9202d7041f00b5c106c02d7041700b5c1cec02d7033100b5c003402d7024500b5c344c02d7026f00b5c10cc02d709c700b5c2c2c02d7004f00b5c343c02d7024900b5c03cc02d7026d00b5c01ec02d701b100b5c06bc02d706f900b5c094402d709ff00b5c1cdc02d70ca700b5c03dc02d705dd00b5c333402d70bb500b5c010c02d7073500b5c1ddc02d70b5700b5c28e402d7033900b5c294419c500f78198803de13fe00f78136803de188200f7819b803de008200f7803a803de147200f7806c8373201e7026f0079c01ec01e703bf0079c0ef401e7026d0079c06c401e701af0079c10cc01e7004f0079c256401e7000d0079c091401e70d130079c271c01e70b0b0079c27fc01e707f50079c108401e7041d0079c07b401e707470079c1c1c01e704df0079c1f9c01e704e90079c1f9401e7026b0079c096401e7022b0079c089c01e702490079c03cc01ef06bb007bc2e3401ef063d007bc010c01ef0041007bc03dc02d70af100b5c2e1402d708b900b5c115c02d70bb500b5c103c02d70d9d00b5c01e4176100f78113803de0fea00f78210803de083a00f78137803de188200f783ed803de185200f783ea803de08b200f7839a803de045200f7839d803de0e6e00f784ee803de0f6e00f7818a803de091600f78198803de001607148079c003401e702450079c013c01e70d130079c09bc01e704330079c2c2c01e709590079c07b401e707e50079c092401e7007b0079c27fc01e707070079c09ac01e709c70079c13a401e707470079c09b401e701b10079c06bc01e707f50079c108401e7041d0079c107c01e7041b0079c105c01e700f10079c2e1401e708b90079c2ed401e7040f0079c31b40e6900f1820f803c6083600f1820b803c60e6e00f1839d803c6001a00f18122803c61a2600f18137803c6086600f184e3803c603da00f18274803c6044e00f18585803c60fea00f18210803c6083a00f183ed803c6185200f18638803c6153200f1818a803c618d600f184a0803c609520c46803dc10cc00f7004f003dc256400f7000d003dc091400f70d13003dc09bc00f709c7003dc2c2c00f709ff003dc1fd400f70421003dc107400f70c41003dc2c5c00f70d87003dc351c00f70a11003dc1c4c00f709e9003dc2a6400f70af1003dc18ec00f707e7003dc13a400f707e5003dc106c00f7073b003dc1cd400f70777003dc18f400f7022b003dc089c00f70249003dc107c00f70315003dc108c00f708af003dc1b2c00f70425003dc10ac00f7046f003dc01ec01e304530078c1b3c01e305f50078c19f401e3065d0078c02c401e3026b0078c289401e309130078c32ac01e30cbd0078c331401e30b5b0078c115401e30a2b022e402c6188200b1803a802c601b20cf0803dc003400f70245003dc10cc00f7026f003dc344c00f70d47003dc2c2c00f70d87003dc1c4c00f7041b003dc107c00f7004f003dc256400f70a11003dc1f9400f70249003dc271c00f704e9003dc089c00f707e7003dc08ac00f707f5003dc108400f7041d003dc2bc400f70b17003dc2a6400f709e9003dc310400f70079003dc01d400f7026b003dc2ce41b6d0079839d801e60e6a0079818a801e618820079803e801e600f6007983ab801e61a3600798299801e604ae0079812981caa009f000d0027c0914009f0d130027c09bc009f04330027c271c009f07f50027c09b4009f00190027c1be4009f01af0027c06c4009f046f0027c2474009f00210027c1f6c009f01ed0027c013c00f30045003cc327c168d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f81378013e0866004f84e38013e1616004f84ff8013e04da004f8027801ee12b2007b803d803ce04a200f3837c803ce035e00f380d8803ce08de00f38079805ae032e016b8124805ae02d6019b81358066e169e019b80228066e00d2019b85128066e1226019b84838066e16be019b86558066e197a019b83bb8066e0c7a019b85ab8066e1472019b86628066e0d76019b85268066e083e019b82eb8066e0836019b82ea8066e082e019b847f8066e0e76019b839b8066e19d2019b86588066e0e6a019b80128066e0046019b8418819fa032f095900cbc0914032f07f500cbc1084032f041d00cbc2654032f096b05c2405ae01e6016b803d805ae02d60197835d8065e0c4e019780068065e13fe) (ReplayFast.packedGroup 2 0x8f0d130023c10cc008f000d0023c0914008f026f0023c2c2c008f09c70023c013c008f03cf0023c100c008f04010023c09b4008f01b30023c1fd4008f091d0023c0f34008f007b0023c03cc008f0bb50023c107c008f00590023403ce03da00f383ed834e200f70921028a4013e001a004f81228013e1a26))))
def a5 : List (Nat × Nat) := [(35,0x65c0e283c01800ae04c0244100041), (39,0x7141e00e40600260122041), (60,0xcba5d00e285041c20cf04e026012204101e00e0018008), (61,0x7803bc1d40e606782b8082031), (88,0x65d0e283c01c00c004001c009e04101f00f0070019), (120,0x65c0e283c01c20c005782a413c098048820008203e), (121,0x7803b81d40e106a033c1980c806002b815a0a004c024411c084), (123,0xd5e1c507803801980c806002000bc04101f00c405a019), (193,0x357997038a0fe07003301900c005802bc13809804882000e206002080f8058028), (195,0x6af0b003f81980c804001840a8050027808003a019), (203,0xe283c01c80cf066032017c0af0470210082031)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8026801ee00ae007b8037801ee17f2007b811d801ee069e007b8133801ee09ee007b8250801ee0de6007b811f801ee102205c6802dc011c00b7026d002dc09bc00b7004f002dc06cc00b70403002dc003400b70245002dc344c00b70433002dc271c00b70b0b002dc1fd400b70421002dc016c00f7078f003dc08f400f70b95003dc01ec01e702490079c031401e7075b0079c18f401e70d090079c010401e709270079c331c01e70d050079c341c01e7083b022e40316049200c5820f803161a1600c584c681d0a00f70047003dc013c00f7026f003dc003400f70245003dc016c00f7078f003dc2e5400f70059003dc371c00f7026d003dc06cc00f70401003dc100c00f70d13003dc10cc00f70b0b003dc27fc00f707f5003dc108400f7041d003dc310400f7007b0062c106c018b045d0062c107c018b075b0062c239c018b049f0062c18f4018b06270062c190c018b05ff0062c0104018b00bf0062c1164018b073b0062c2e4c018b07350062c031401e709690079c068c01e70bff0079c10bc01e7011f057a40316083600c5820f803160eb600c58313803160dce00c586678334200f706e7003dc100400f70403003dc27fc00f70417003dc177400f7073b003dc010400f700f7003dc1ddc00f7063d003dc28e400f70aa302fa4016e008e005b81378016e009e005b81eb8016e07a6005b81368016e0366005b80068016e048a005b86898016e0866005b84e38016e1616005b84ff8016e0fea005b82108016e083a005b841f8016e00f6005b81248016e018a005b80788016e0eb6005b831e8016e0086005b82ed8016e08ae005b820d8016e08aa005b86888016e00b600f3868381cda01e302490078c285c01e3097f0685403160fb600c580ef81f2a00f7004f003dc100c00f7026f003dc003400f70245003dc344c00f70433003dc2ed400f70401003dc011c00f703d7003dc0f4c00f7083f003dc2cdc00f70241003dc016400f70dc7003dc1b9c00f70b0b003dc27fc00f707f5003dc108400f7041d003dc310400f70075003dc01fc00f700d9003dc01ec018b00c50078c106c01e3041f0078c115401e3075b0078c239c01e30b8d0078c18f401e306270078c010c01e30cd90078c115c01e307b706c04031600b200c580238031604de00c580278031607ae00c581e9803160dce00c5820080316080600c580068031613fe00c5862080316082e00c586e2803160bb600c5839d80316008600c583bb803160c7a00c5851c80316154600c58528833f200f7004f003dc011c00f70dc7003dc310400f70403003dc09bc00f7000d003dc091400f70d13003dc10cc00f70bb5003dc100400f703d7003dc0f4c00f7083f003dc2cdc00f70075003dc036400f70059003dc1b9c00f709c7003dc2c2c00f709ff003dc1fd400f70421003dc107400f70419003dc09b400f70b95003dc1f6c00f7024f003dc077c00f707cb003dc01ec018b04230062c1d6c018b08e70062c127c018b063d0062c189c018b06430062c35ac018b05ff0062c3364018b051b0062c2e24018b04350062c2954018b00c50330401ee001a007b8122801ee1a26007b8137801ee0866007b8585801ee138e007b8023801ee13fe007b83ed801ee03be007b83e5801ee049e007b811e801ee009e007b86e3801ee1882007b8201801ee176a007b8200801ee07ae007b81e9801ee107e007b859b801ee00ea007b806c801ee0482007b802c801ee0dce007b820f801ee199a007b820d801ee0346007b820b801ee1b8a007b839d801ee00f600f180c182d1a00f70c41003dc1d6400f70839057940166008e00598027801660dce00598237801660c2e005981368016604de005980d98016608020059820180166079e005981e680166001a00598122801661a260059821980166138e005985858016603da005984b2801660fce0059802c801ee04d6007b85a7801ee008a007b826e801ee15da007b868f82d9a00b3000d002cc091400b30d13002cc09bc00b30433002cc271c00b301ed002cc13a400b30227002cc1f9c00b3022b002cc013c00b30047002cc371c00b3026d002cc06cc00b30403002cc2c2c00b307f5002cc108400b3041d002cc310400b30059003dc1e3c00f70dab003dc30a400f70a99003dc31cc00f70075003dc03c400f7075b003dc01e400f7063d003dc010408b10059800680166048a005986898016604de0059821980166138e005980f68016609d200598113801660fce005981158016604da00598027801660366005984b280166008e005986e38016607ae005981e98016608020059820180166079e005983fa8016608420059820e801661882005985da80166107e005986d4801660fb60059809d801660fae0059859b80166114a005981b7801660e1e005986808016600ea0059802c801ee0eb6007b803c801ee0c7a007b80218115a00b3004f002cc011c00b3026f002cc0f5c00b303d3002cc003400b30245002cc20fc00b30d13002cc10cc00b30403002cc36a400b301ed002cc09b400b301b3002cc259400b303cf002cc100400b307e7002cc04ec00b308a5002cc271c00b304e9002cc1f5c00b3036f002cc1c3c00b30d01002cc1f6c00b30241002cc107c00b30c6d002cc106c1b89004780278011e0dce004782378011e04da004781378011e0366004782008011e0806004781e78011e079a004780068011e048a004786898011e0866004784e38011e1616004783fa8011e123a0047803d8011e01e60047802380166008a00598512801661226005985af8016616ba0a388023c344c008f04330023c0034008f02450023c09bc008f0b0b0023c271c008f004f0023c0f3c008f04030023c1004008f026d0023c06cc008f07f50023c2474008f03cd0023c01ec008f00f30023c2ed4008f09ff0023c1084008f0047002cc1d6c00b3063d002cc189c00b3003f002cc27cc00b300bf002cc116c00b307db002cc105c00b301dd002cc1cec00b30735002cc0cc400b30b93002cc24bc00b30ab1002cc33bc1261) (ReplayFast.packedGroup 3 0x59851880166189a005986948016611f60059835b80166085e005986a180166067e05428027c106c009f09f102e94011e001a004784ff8011e048a004786898011e04de004782198011e138e004780278011e04b6004782018011e0802004783738011e07a2004781ea8011e08de0047830b8011e008e0059802c8016e00b6006381358018e169e006380228018e00c600698034801ee144a007b8489801ee1956007b865e801ee15da007b83bb801ee0c7a007b851c801ee1a42007b8300801ee0c06007b83ad801ee1546007b8526801ee12c2007b820f801ee0bae007b821f801ee0836007b82ea801ee0c32007b820b801ee11fe007b839d801ee0e66007b839b801ee082a007b83e4801ee1962))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59836d801660d760059839d8016613fe005981368016604de005981388016600d6005980388016600ca00598122801661a26005983fa80166084200598620801661356005986cd80166110a0059839b80166168a005981db80166088200598381801661afa0059839a8016619020059818a80166004a0059808b801660f2e005982d48016608aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59821180166084a005983018016613ce00598237801660c02005984b080166087e0059830c801660e660059820a801660f9200598475801660c7a00598365801660dc6) (ReplayFast.packedGroup 0 0x166008e0059848680166001a005984fe801660eee0059802780166083e))))))
def a6 : List (Nat × Nat) := [(35,0x38a0f00600260122041), (39,0x63406082b8082031), (44,0x1c507803901c20ae0568260122041), (98,0x32e035019e0b6050021008203f), (120,0x32e035019e0ba050021008203f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90d0029c0eac00a701430029c237c00a7094d0029c139400a704e30029c2bbc00a708c70029c175c00a703870029c0e4c00a700670029c089c00a7023f0029c05b400a708370029c16dc00a7057f0029c1cd400a705d50029c005c00a7031d0029c24fc00a7005304ce401ee083e007b820d801ee082e007b839b801ee00b2007b8023801ee001a007b8689801ee13fe007b8136801ee04de007b8138801ee048a007b8031801ee1a56007b84f6801ee13f2007b831e801ee0eee007b839d801ee00e2007b8032801ee1882007b803d803de0e2600f7807b8040e04a20103837c8040e035e010385ab8040e1ab6010385268040e1472010386e68040e01ae0cb0807bc107c01ef0b9b007bc175401ef039d007bc106c01ef0417007bc1cdc01ef07c7007bc09bc01ef079f007bc0edc01ef0495007bc356401ef0551007bc29dc01ef0483007bc1ea401ef06d3007bc059401ef022b007bc255401ef038f007bc0e1c01ef07c3007bc272401ef0ba3007bc0dd401ef0735007bc120401ef0b9902eb401ee083e007b820d801ee00b2007b8023801ee001a007b8689801ee13fe007b8136801ee04de007b8138801ee048a007b8031801ee1a56007b84f6801ee0f8e007b84fc801ee0eee007b820b801ee0e76007b8036801ee00d6007b8038801ee00ca007b8620801ee0482007b84e6801ee14f2007b82eb801ee00f600f7837c803de035e00f785ab803de1ab600f786c7803de147200f785288338a00f7041b003dc105c00f70737003dc1f1c00f7026f003dc1e7c00f703b7003dc356400f707dd003dc2a1c00f70483003dc071400f701c3003dc1cd400f7022b003dc1f5c00f70315003dc120400f703eb003dc175400f70233003dc05a4099d0063820f8018e08360063802c8018e008e006380068018e048a006386898018e04de0063803d8018e00c600f780a4803de0e8e00f784b3803de13620afa803dc091400f705c1003dc07bc00f707c7003dc139400f707c5003dc050c0e250063820f8018e08360063820b8018e0e6e006380068018e008e006384fc8018e0c7a006383bb8018e0e760063802c8018e00d6006380388018e13fe006381228018e1a26006381378018e04da00638031801ee0e26007b85cd801ee0baa007b803d803de0f8e00f784f6803de01e600f78128803de0df200f780d7803de16ae00f78423803de0e0600f78237803de0c0200f78526803de147600f784cf803de044200f78337803de0c2e00f784b0803de17de00f78412803de022e00f780818266a01e709ab0079c125409d1007b820f801ee1736007b82ea801ee073a007b83bb801ee0836007b820b801ee04de007b825c801ee15b2007b82f4801ee06d2007b81b1801ee1362007b83be801ee08de007b8475801ee0c02007b856b801ee02fa007b830b801ee12c2007b8110801ee1566007b8403801ee0e4e007b8333801ee0d22007b81d2801ee17da007b85f7801ee0e6a007b82eb801ee002e088e8031c107c00c7041b0031c105c00c707370031c003400c700470031c27e400c7063d0031c1ddc00c7073b0031c016400c700650031c27fc00c702450031c344c00c7026f0031c09b400c70063003dc1f1c00f709ed003dc273400f705d7003dc01a400f703b9003dc0eec00f70251003dc1be400f701af003dc2d5c00f70847003dc1c0c00f70305003dc293400f70b27003dc267c00f7021f003dc2e1c00f70117003dc363c00f7089f039a401a61356006983ee80eda00c700470031c0eac00c7041f0031c106c00c704170031c1cdc00c7073b0031c003400c709f90031c016400c709ff0031c091400c70d130031c09bc00c703670031c0da400c709b10031c2b6c00c7080b0031c2b4c00c707910031c087c00c705d70031c05ec00c707350031c005c00c706490031c0e6400c705d50031c217400c70769067240166008e005980068016613fa0059831e80166009e0059820f801660eb60059802380166001a005984fe801660eee0059802780166083e0059821180166084a005983008016612c20059821f8016611d600598237801660c7a00598365801660dd60059836d801660d76005984f3801660e76005984ff8016604da005981378016604e2005980358016600e20059803280166048a00598689801660fea005986208016600b2006382298018e19e2006383678018e19aa006382fa8018e023e006384668018e0fa6006381db8018e0882006382418018e04560063802d8018e0e6a006385448018e15ca0063822a8018e085e006386a181aa200b70315030740166001a005983fa8016608420059802c8016e13ee005b80238016e13fa005b83bb8016e009e005b820f8016e0846005b82128016e0c06005b84f38016e08de005b83008016e12c2005b821f8016e0c32005b83998016e082a005b83e48016e0c7a005b83658016e0dc6005b836d8016e0d76005b839d8016e13fe005b81368016e04de005b81388016e00da005b80358016e00e2005b80328016e048a005b86898016e1882005b84d58016e1b36005b839b8016e168a005b83818016e00b6006381268018e0f8a006383118018e00c6006981d68254200c707350031c320400c703150031c009400c700230031c158c00c70c7f0031c002c00c705c50031c104c00c7022b0031c0dac09c1005b831e8016e0d76005b836d8016e04de005b84d58016e0846005b82128016e0d96005b83718016e0eee005b81db8016e092a005b82a88016e09c2005b823f8016e0272005b81d68016e1af6005b855e8016e0876005b86a18016e1a82005b808b8348a00b3000d002cc011c00b3004f002cc107c00b30423002cc109400b3046f002cc27f400b3063d002cc1b6c00b306bb002cc1ddc00b309e7002cc1cec00b3006b002cc01c400b30065002cc27fc00b30245002cc344c00b3026f002cc310400b30059002dc114c00b70cf1002dc335400b700d5002dc233400b707d3002dc0edc00b70441002dc120c00b70a87002dc08ac00b70735002dc0c540c21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4170029c1cec00a709f90029c01b400a700710029c019400a70c410029c1cdc00a7007b0029c093400a701b10029c044c00a7079f0029c356400a70053007bc1c4c01ef0b9b007bc1f1401ef05d5007bc093c01ef0147007bc23fc01ef04e3007bc089c01ef00f70081c0eb4020706ff0081c1464020702370081c08c4020705a30081c008c14c500f783bb803de0e7600f7839a803de118600f78011803de01a600f78673803de0ace00f7865d8188200a7026f0029c344c00a7000d0029c091400a700590029c27fc00a7026d0029c011c00a702710029c34ac00a707c70029c044c00a7052b0029c0fd400a7041f0029c106c00a704170029c1cdc00a7006d0029c01ac00a700650029c310400a7) (ReplayFast.packedGroup 2 0x1ee0332007b83e3801ee15f2007b8268801ee09aa007b82ea801ee046e007b81b8801ee063a007b82e2801ee1162007b802a801ee047e099c8029c107c00a7041b0029c016400a700470029c003400a70d130029c27fc00a7026d0029c09bc00a702710029c091400a700630029c34ac00a709ed0029c1f1c00a7))))
def a7 : List (Nat × Nat) := [(41,0x32e07141e00e404f0260122041), (44,0x38a0f00570260122041), (45,0x10006102f014009a03c010007403200c), (49,0x32e07141e00e40708260122041), (52,0x3901c20d406603141600ad050024411c084), (61,0x18d038a0de06a03041600af050027c12208704200f807803b010007403200c), (121,0x3901c20d406603141600a9050024411c084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f005ac33c4016b03e9005ac032c0cc1007b8211801ee084a007b8237801ee1882007b839d801ee0e6e007b863c801ee00a6007b8229801ee19b607768029c1cd400a707370029c1cec00a704230029c337c00a7005b0029c33840881000b800d8002e00b2000b80068002e008e000b80388002e00ca000b84ff8002e1a26000b83fa8002e0842000b820e8002e04de000b81368002e1882000b80298002e00f6000b8005802d604a200b580d7802d6036200b58524802d60d7600b58423802d6171a00b58523802d6170a00b5824f802d60c6200b5831e802d6044200b585cd802d60bfe00b58239802d613f200b58546802d6086a00b5822e802d6085e00b5839b802d613ba00b58521802d6022e08948005c01640017007b0005c1f1c001700530005c006c001704230005c10940017046f0005c0034001700470005c01ac001700650005c27fc001702450005c344c001707f50005c10840017041d0005c09bc00170c410005c26ac001709b50005c13940017000b005ac2ad4016b052b005ac1f14016b013d005ac074c016b063b005ac27a4016b0777005ac18f4016b073b005ac1cd4016b0601005ac180c016b06e3005ac1b2c016b0961005ac10fc016b0619005ac1ccc016b0415005ac1f24016b043b005ac267c016b0015005ac348c016b002505804002e001a000b81228002e00b2000b803d8002e0f8e000b86898002e04de000b84d58002e09d2000b81138002e09ca000b84da8002e00a6000b800d8002e0846000b82128002e08de000b80238002e00da000b80328002e13fe000b83fa8002e0842000b820e8002e1882000b80798002e076e000b85058002e0c76000b84f48002e025e000b83178002e0eee000b831e8002e0e76000b839b8002e0e6a000b80688002e0c02000b83018002e0dc6000b818a8002e12c2000b821f8002e0c32000b83998002e082a000b83e48002e0826000b84cf8002e00160714803dc014c00f7001b003dc016400f7000d003dc011c00f7006d003dc019400f709ff003dc091400f70d13003dc1fd400f70421003dc107400f7026f003dc170400f704b9003dc2b6400f70369003dc0d8c00f709b1003dc1b6c00f70b85003dc2b5c00f707eb003dc18f400f7039d003dc1c4400f70221003dc010400f709f9003dc2a3400f7017d003dc1a4400f701ad003dc0fc400f7041b003dc117400f7073b003dc1cd400f703a5003dc31bc08a90053800d8014e00b2005380068014e008e005380388014e00ca005384ff8014e048a005386898014e0fea005382108014e083a005381378014e04da005386208014e121a005384428014e00a6007b83e3801ee00d2007b84e6801ee04a2007b80d7801ee1492007b835d801ee108e007b86c7801ee171a007b8523801ee093e007b8318801ee0c7a007b810f801ee0bfe007b8239801ee151a007b8216801ee085e007b839d801ee0e6e007b83db801ee187e007b8522801ee022e0c808029c344c00a7000d0029c091400a700470029c243400a708850029c0eac00a7001b0029c016400a7006d0029c019400a709ff0029c1fd400a704210029c107400a7026f0029c12e400a703670029c0da400a709b10029c1b6c00a70adb0029c202c00a70ad30029c1e4400a7063d0029c087c00a7017b0029c010c00a709f90029c2a3400a706490029c106c00a7073b0029c1cdc00a707350029c0e6400a704550029c31bc0b39001b802c8006e001a001b84ff8006e04da001b81378006e008e001b81388006e048a001b86898006e0036005381e68014e079e005382018014e0802005380da8014e036600538029801ee0332007b803d802d601ba00b58262802d6080a07e4803dc011c00f70059003dc014c00f70199003dc09b400f7026f003dc006c00f701b5003dc1f1c00f703d7003dc0f4400f701b3003dc0f3c00f703cd003dc107c00f7041b003dc105c00f7000d003dc27fc00f70271003dc01b400f70065003dc091400f70d13003dc310400f70967003dc270c00f70af9003dc2f7c00f70a0d003dc135400f705d5003dc175c00f70405003dc08cc00f7031d003dc018c00f7078f003dc0e7400f706c1003dc132c00f70227003dc08ec13f5006384868018e07560063839382ba200a7000d0029c011c00a7041f0029c106c00a709f90029c1ddc00a7001b0029c1b9c00a706030029c105c00a7046f0029c180400a709610029c10fc00a706190029c1ccc00a704150029c1f2400a7063d0029c100c00a704010029c293400a70aa30029c09bc00a703d70029c0f4400a7073b0029c016400a7006d0029c019400a709ff0029c091400a70c410029c1cdc00a707030029c267c00a700530031c1e3c00c70b950031c0e7400c706c10031c132c00c705d50031c089c00c7023b0031c23fc00c7066f0031c1c5400c7004d0031c0c940095005381368014e04de005380da8014e0f8e005381eb8014e07a60053820f8014e0836005381208014e155e005383dc8014e1b8a005382eb8014e004a0650800dc107c0037041b000dc105c0037073b000dc003400370047000dc27e400370059000dc27fc0037026d000dc09bc00370271000dc01ac00370071000dc019400370245000dc344c00370c41000dc018c00370d2b000dc1f1c003709ed000dc014c00370199000dc233400370055000dc0edc00370b9f000dc1c4c003709cd000dc006c0bad005581378015604da005580d780156077a005581e18015615220055826282a7a00370d2b000dc2f9c00370265000dc1f1c0037041b000dc105c0037026f000dc09b4003703b7000dc092c003707dd000dc2a1c00370483000dc093c00370735000dc08ac003707d7000dc08940037007b000dc0964003700f7000dc0c7400370103000dc179c003706bd000dc18840037005b000dc20740037082f000dc122c00370671000dc006c00ab0055005ac02d40273099d009cc0c4413310103818a8040e0eee010382378040e11d6010382298040e085e010383d28040e10fa094a807bc219c0ba9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5186898014613fe005181368014604de0051813880146001600518695801460f8e005184e6801460756005184868014600360051821180146084a00518237801460c2e005181828014600d6005180388014600ca005183fa8014608420051820e8014607ea00518295801460226005180a180146003a005182618014609ca0051857780146118e005181c38014607260051803380146047e005180b7801460b6e0051841b8014612aa0051812e8014602060051820b80146151a0051820d8014608ba00518333801461ab2005184548014608aa0051818e80146021e0051854780146023600508081c108c020704250081c11bc0207006d0081c01c4020700650081c27fc0207073b0081c1cdc020707350081c03cc020709f90081c1ddc02070cd50229403ce0fea00f38210803ce083600f3822e803ce18de0454805ac0164016b000d005ac0914016b0047005ac344c016b09ff005ac09b4016b026f005ac09c4016b000b005ac34ac016b07c7005ac2734016b001b005ac108c016b0425005ac11bc016b0617005ac0c14016b006d005ac01ac016b0071005ac0194016b07f5005ac1084016b041d005ac1064016b0c41005ac0edc016b0483005ac1f74016b0a87005ac08ac016b0a0b005ac093c016b007b005ac105c016b0a8d005ac106c016b0777005ac18f4016b0667005ac3564016b0455005ac1804016b0453005ac1bac016b06cb005ac1104016b0a8b005ac2584016b043f005ac1aa4016b) (ReplayFast.packedGroup 0 0x51802c80146001a0051812280146008e))))
def a8 : List (Nat × Nat) := [(5,0xe283c01c80e104f0260122041), (13,0xcb81c50780260122041), (40,0x1c5078039019a0ad04f0260122041), (41,0x32e974038a0cc04f027013008003081780a003e01e00e004000c), (42,0x1c507f03c01c00d506703301820be058027c12208e), (49,0x3fc1e00e5070835018a0c105f02c015a0a004f8238108041), (61,0xcba5d00e283c01c00ce0660278138098040014009e04101f00f007000c), (90,0x38a0f007203501980ad04f0260122041), (121,0x65d2fc87141740b604c013c08203e01c007c03a019), (123,0x31a035015e0a004f823810e036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53844a8014e0e2a005380268014e064a004a8028c2abc00a3094d0028c166c00a304550028c08ac00a307350028c320400a3002502584002e0036000b82118002e084a000b82378002e0c2e000b802c8002e0486000b80068002e13fe000b81368002e04de000b80238002e04e2000b80388002e00ca000b81228002e1a26000b83fa8002e0842000b820e8002e0832000b86208002e0016005180cc801460292005184668014613620051800e8014600a60051802880156151a005584f4801560eee0055831e801560482005585f38015619ba005583008015608a600558375801560d9600558378801560882005585628015604ca005583338015612c200558367801560bea0055854380156087e0055835480156023e005586788015607d2005580658198200a3000d0028c091400a300470028c27fc00a3026d0028c09bc00a302710028c016400a3000b0028c233400a30d130028c052400a309b10028c007400a300530028c08e400a3001b0028c108c00a304250028c11bc00a306170028c01ac00a300710028c019400a307f50028c310400a3073b0028c014400ab0777002ac18f400ab0cf1002ac180400ab0453002ac1aec00ab06eb002ac1b2c00ab06f1002ac110400ab011f002ac258400ab06cf002ac037400ab05f5002ac120c00ab043f002ac199c00ab0a8b002ac08ac00ab06a9002ac016c00ab0ac3002ac1cd400ab0455002ac2a1c00ab041b038940146001a0051812280146008e005184ff8014604da005181378014604e20051802c80146001600518466801461a26005180a48014613620051800e8014600a6005180cc801460fea0051821080146083a0051831d801460756005185f38014600a2005584b6801560e6a0055802a8019e027e006785de8019e02ba09c08029c052400a701990029c09bc00a70b9f0029c212c00a7005501db401460e760051818a80146001a005180238014613f20051820d801460086005180058014604de00518122801461a260051802c801460292005184d880146003a005184668014603320051800d8014613fe005181368014604e2005180358014600e200518032801460fea00518210801461882005184868014617ce005185f28014604ca005184b68014608aa0051802a80146076e00518241801460fba00518115801460fae0051812780146044a005184d38014600a2005383138014e19ea0053843e8014e01aa005380698014e0efe005382ac817ea00a304230028c109400a3046f0028c1bac00a306e30028c1b2c00a304410028c008c00a3005b0028c206400a304530028c2cfc00a302ab0028c122c00a30a670028c04540ce10023841c8008e0c4a02aa800ec09bc003b0747000ec259c15f5000b800d8002e0846000b82128002e08de000b81828002e00b2000b80068002e13fe000b81368002e04de000b80238002e04e2000b80368002e00e2000b80328002e048a000b86898002e0fea000b82108002e083a000b820c8002e1882000b8005800761a56001d83e380076003a0023801180146082e005185468014613d2005183bb801460c7a0051847580146173600518425801460c0200518229801460dc60051854580146085e0051822e801461ab2005184b0801460d9e0051821f80146060e0051830c801460e62005180288014e049a005380898014e0f8a005383118014e028e005382718014e044e005383ea8014e025a005381148014e00ce005386788014e018600538029801ee01a6007b81d6801ee0a32007b8118814ca00cf07d90033c199400cf04510033c267c00cf04130033c2f8400cf07b30033c025400cf00b700574014e0846005382128014e08de005383bb8014e0c02005384b08014e087e0053830c8014e0c7a005383718014e08a6005386788014e0186005380698014e0b5e09108028c22bc00a306bb0028c2e6c00a3039d0028c1f1c00a3006d0028c019400a302450028c1fd400a3026f0028c1bc400a304950028c154400a30a770028c120c00a306d30028c1ea400a3023b0028c059400a309c90028c12f400a3038f0028c0e1c00a3044f0028c0dd400a303770028c041c00a3099b0028c046400a308fd0028c1bbc00a3019500c94008e00160023800d8008e0846002382128008e08de002380068008e008e002380388008e00ca002384ff8008e0046005183bb8014619aa04528011c1cdc0047073b0011c0074004700590011c344c0047000d0011c27fc0047026d0011c09bc004700470011c09c4004702450011c002c00470d2b0011c1f1c0047001b0011c01b40047006b0011c01c4004700650011c1fd4004704210011c107400470c410011c27e40047063b0011c2e6c0047084b0011c1174004708ff0011c01440047024d0011c044c004707c50011c093c004701470011c138c004702270011c014c004703ad0011c1bfc004705190011c08dc004702310011c168c0047002305314014e0e6e0053863c8014e0e76005382118014e084a005386208014e19b60053866f8014e1186005386708014e01a6005382b38188a00a307f50028c108400a3000d0028c011c00a309f90028c016400a30b9b0028c117400a307370028c344c00a309ff0028c09b400a3026f0028c09c400a302450028c34ac00a307c70028c006c00a3006d0028c01ac00a300710028c019400a30c410028c014400a705510029c29dc00a704830029c093c00a701650029c08ac00a709c9003d4014604de00518136801460de2005185c680146148e0051856a801460c4e005184ee80146142a0051808b82252003b0059000ec344c003b000d000ec27fc003b026d000ec09bc003b0047000ec09c4003b0245000ec002c003b0d2b000ec1f1c003b001b000ec108c003b0425000ec01b4003b006b000ec01c4003b0065000ec1fd4003b0421000ec1074003b0c41000ec2734003b0051000ec02d4003b01af000ec1aec003b0d8f000ec1314003b001d0029c2a7400a7063d0029c189c00a704e50029c02fc00a70a8d0029c08ac00a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd130029c310400a709670029c269400a70af90029c2f7c00a70a0d0029c135400a7045d0029c115400a704050029c08cc00a7031d0029c018c00a7078f0029c0e7400a706c10029c132c00a702270029c08ec13f500518023801460fea0051821080146083a0051800680146003600518005801460eb60051831e80146151a0051839d8014613f20051820d8014615ce0051802c8014604da0051813780146036a005183e38014608060051820080146171a005184738014607ae005181e98014607a2005180368014600ca005184ff80146048a00518620801460f6e0051839b801460d72005180288014e0f1e005385ca8014e073a005383608014e09960053822e8014e044e0053811d8014e11fe) (ReplayFast.packedGroup 2 0xdc011c00370059000dc014400370199000dc00340037001b0029c002c00a7075b0029c18f400a709f90029c106c00a707f50029c108400a7041d0029c2a3400a7049f0029c17fc00a7026d0029c09bc00a701b50029c1f1c00a703d70029c0f4400a701b30029c0f3c00a703cd0029c27fc00a702710029c01b400a700650029c091400a7))))
def a9 : List (Nat × Nat) := [(5,0x38a0f00720260122041), (13,0x38a0f00708260122041), (14,0xe283901c20c104f8244108041), (17,0x35783f81c00a802f815009e028), (40,0x38a0f004f0260122041)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f0029c021400a706fd0029c1e3400a707330029c105400a707c90029c014c00cf0c390033c142c00cf05dd0033c304c00cf022b0033c300400cf03370033c1cd400cf0a9b0033c259400cf00510033c0fd400cf0d2d0033c04f400cf04df0033c167c00cf01f30033c255c00cf00650033c099400cf095b0033c14d400cf040b0033c00d400cf02110033c10ec00cf05a10033c08dc0821006580b18019618720065809e801960f8600658439801961802006584b2801960742006583e68019603da006580f38019611b6006582df8019606e6006582648019607ce006581c9811da00a7041f0029c1d0400a704310029c1cdc00a705d30029c002400a70c410029c002c00a701630029c10cc00a701ed0029c011c00a70c3d0029c0ffc00a7007f0029c1bf400a700850029c1e3400a707330029c105400a707c90029c106c00a7000d0029c1f3400a7026f0029c09b400a701850029c051400a707bd0029c176c00a700530032c21cc00cb0c1b0031c2f4400c707370031c002400c70c410031c01fc00c706fd0031c021400c7078d0031c1ccc00c704150031c1f2400c7007d0031c1cd400c703390031c016400c701710031c143c00c702370031c34dc00c704110031c02a400c708ab05bf4016600fe00598004801660bae005986498016601520650802ac061400ab0163002ac2f5400ab066b002ac255c00ab01bd04aa4014e026a0053831e8014e02c6005381378014e076e005385268014e1a3a005385bf8014e16860a3a8023c10c4008f07370023c107c008f05d30023c0024008f07410023c106c008f04330023c0034008f07cd0023c002c008f01630023c07b4008f026f0023c09b4008f0c410023c03ac008f00470029c30e400a7050b0029c177400a70c130029c08ac00a70c010029c0cdc00a707350029c2a6c00a708650029c259400a700510029c21cc00a70d2d0029c04f400a70c050029c137c00a7026b0029c07cc00a703ff0029c196400a709570029c01f400a700850029c0c6400a705350029c1ccc00a700350029c105400a707c90029c10ec00a704110029c08dc00a705070029c085c00a702110205401460952005182198014602c600518137801460a16005186008014612ca005181d0801461872005180a78014603da005183fd80146097a005180fa8014617ae005182ca80146091a005186988014606ea005181bb801461756005182f6801460712005180c88014612aa0051810a8145a008f041f0023c1d04008f05d30023c106c008f04330023c0034008f07cd0023c002c008f01630023c07b4008f026f0023c0614008f01450023c1ef4008f05db0023c04d4008f001b0023c0df4008f0c1b0023c20dc008f01fd01db4006e065e001b809a8006e17a2001b81138006e0862001b80758006e0e6e001b80048006e0866001b83e68006e02c6001b80f68006e04de001b81368006e1882001b839a8006e0672001b82438006e0e96001b83a68006e00fa001b80408006e010a001b86498006e0e66001b84558006e02e2001b820a8006e0f92001b85bf8006e0ee6001b81848006e061a001b80468006e0616001b82088006e0a8e001b82d38006e046e001b806f8006e04ae001b82878006e03c6001b84398006e0b3e02d68006c002c001b01630006c10cc001b04310006c09bc001b026d0006c3104001b035d0006c1704001b04b90006c2b64001b01310006c0dfc001b0b2d0006c1364001b09cb0006c07dc001b000d000dc1b6c003709a3000dc127c00370631000dc18f4003705ff000dc11cc00370da1000dc10d400370333000dc35e400370a41000dc2f8c003700fb000dc1cd40037033900394003615b2000d80058003602c6000d8137800360b82000d8596800361396000d84ab800360262000d81bf800360a06000d811980036181e000d82198003603da000d829380036045a000d82f48003608de000d825c800360446000d839b800360862000d862080036083e000d820d800360ba6000d83a080036001a001b82858006e0bba001b800d8011e0eee0047861e8011e11d6004785a88011e164e004783008011e07fe004782258011e12c20047803f8011e010a0047821f8011e0a7e004786cf8011e060e004782358011e01a2004782eb8011e14da004782178011e033e0047852b8113a0037041f000dc106c003705dd000dc0cdc00370741000dc174c0037000b000dc04c4003705c1000dc2cb400370163000dc0dfc003704d9000dc07dc003705e9000dc11bc00370617000dc09bc003709cb000dc303c00370433000dc10c40037026d000dc3104003700eb000dc011c00370c33000dc006c00a3090f0028c2b0400a309770028c363407fd004780058011e02c6004782e08011e165a004780988011e06fe004782818011e0466004781378011e0866004780f68011e0a4e004781168011e0bd20047825c8011e0862004781368011e1882004786998011e07fe0047803f8011e01f60047829f8011e01a20dca800dc107c0037041b000dc177400370337000dc1d04003705d3000dc2b640037000b000dc058c0037026f000dc170400370b2d000dc272c00370957000dc04c40037037f000dc1364003701f7000dc17a40037046f000dc185c00370c0f000dc10cc003701ed000dc149c0037022d000dc0da4003704b9000dc10c40037026d000dc310400370c33000dc243c00370659000dc0ffc0037023b000dc324c00370477000dc067c00370a5702644003606be000d839b800360866000d8218800361882000d80c2800361772000d82ed800360e6a000d8197800360672000d83a58003600ee000d83a6800360e66000d803f80036010a000d820a8003607fa000d829f800360f92000d800a800360152000d8455812120017026f0005c09b400170d130005c0034001702450005c27fc001700470005c09c4001700590005c002c003703cd000dc0f3c00370403000dc1004003701b5000dc06cc00370051000dc06640037001b0029c131400a700dd0029c10140fc9) (ReplayFast.packedGroup 3 0xfb0033c01fc00cf09650033c301400cf0c1b0033c1cd400cf0bc70033c21cc00cf07370033c10c400cf07f50033c086c00cf095b0033c36e400cf01e70033c10d400cf00550033c35e400cf0d750033c02a400cf00ad0033c03ac00cf06510033c11540ba50053839b8014e0866005382188014e04de005381368014e165a005381db8014e171a005383788014e15aa005385e68014e0e0e0053868e8014e0e46005383db8014e0d72005381198014e1b920053807a814fa008f04330023c0034008f07cd0023c1cdc008f000b0023c058c008f01ed0023c10c4008f026f0023c09b4008f0c410023c107c008f041b0023c174c008f07410023c0024008f00470029c30f400a703ff0029c01f400a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b808e801ae065e006b848b801ae0c46006b824f801ae0bfe006b8217801ae085a006b8068801ae0da2006b832a801ae102a006b83c1801ae069e06a28033c310400cf000b0033c058c00cf04330033c011c00cf026d0033c09bc00cf01ed0033c003400cf07cd0033c061400cf07bd0033c04d400cf00530033c06c400cf0da10033c0ffc00cf) (ReplayFast.packedGroup 1 0x1ae0862006b8211801ae084a006b8136801ae1882006b81ff801ae01f6006b846c801ae0d12))))
def a10 : List (Nat × Nat) := [(5,0x1c50780260122041), (6,0x5d00e283c01c80e106002c415c09e0488214082030), (13,0x1970ba01c5070830015a09e04e026412208c04482100e204101f00c005e029), (35,0x65c2e807141e00e407083001620ae04f0244082030), (40,0x38a0f007203841980c005d82c415c0ac04e0264122084), (41,0x1974ba01c507803901c20d006603201800ae050027813208403880f8060020), (42,0x3fc1c80e106a033c19a0c706002ec1620ae0568264122084), (44,0x19702820cf05d027813804f02280f8078030017808003e01d), (49,0x32e17402820cf06502b413c09c04c824411c08c044813c08a04101f00c005e029), (50,0xf807803b81c80e106783341900c506002b81580a904c8244108030), (51,0x2e807141fe0f007203841800b105702b413c091038810407c030), (53,0x32e87141fc0fc0720300100071026010407c03c01800a403e008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65826f8019600ca00958412802560c52009584ad80256066600958333802560bf20095808081b4200cf050b0033c0e8400cf01630033c10cc00cf0c390033c053c00cf022b0033c1f3400cf01ed0033c09bc00cf0c130033c107c00cf063d0033c1aec00cf09650033c108c00cf07fb0033c014400cf01f50033c115400cf05ed0033c24f41541002b8620800ae0016002b80b1800ae0862002b8219800ae03da002b8006800ae082e002b820d800ae083e002b83fa800ae0842002b822d800ae18ae002b8023800ae004e002b861e800ae07fe002b8042800ae0c7a002b8371800ae0d76002b83e6800ae083a002b8137800ae030a002b80a2800ae0f7a002b85e7800ae08ae002b85e8800ae026a002b861a800ae1156002b81db800ae16fe002b8439800ae1042002b840f800ae0012002b862c800ae0f56002b811b800ae047e050e8013c105c004f041b0013c107c004f07f50013c1084004f045b0013c002c004f01630013c10cc004f01ed0013c10c4004f041d0013c09bc004f0c410013c009c00570c390015c142c005704590015c08ac00570c010015c259400570da10015c0ffc005700830015c03ec005701110015c30b40057049f0015c30bc005705ff0015c345c0869002782198009e0f9a002782188009e082e0027820d8009e083e002783fa8009e08420027822d8009e18ae002780058009e02c6002780f68009e083a002781378009e04da002786208009e030a002780a28009e0f7a0027822b8009e044e002785e88009e026a002781978009e00be002781268009e1836002780d88009e10e6002785e38009e12ca002786d08009e180a002781ff8009e1792002785e58009e01020027807d8009e0476002780158009e004e0067826f8019e0bd60067848b8019e08ba006784bc8019e03f6006783118019e0736006780ab8019e093e006783188019e17a6006783438019e071208b2802fc09bc00bf0c41002fc0edc00bf06f1002fc01b400bf0c51002fc03ec07fd004780058011e02c6004782198011e0862004783fa8011e0842004781368011e1882004782e08011e09720047856c8011e0262004781bf8011e0db6004785968011e09b20047824f8011e0c7a004780fb8011e0bfe004786d08011e086a004781998011e1482004786b38011e01f6004786198011e07fe00478676810ba001b000b0006c058c001b04330006c07b4001b04310006c1fd4001b04210006c1074001b026f0006c1cdc001b000d0023c1f34008f0047002fc108c00bf0425002fc11bc00bf0067002fc30e400bf050b002fc304c00bf0a99002fc025400bf0777002fc18f400bf0c3d002fc180400bf0603002fc1b8c00bf06cb002fc258400bf0703002fc10fc00bf0619002fc1ccc00bf0415002fc1f2400bf0b45002fc02bc00bf0249002fc1b5c00bf0931002fc017c016b0385005ac0144016b0857005ac04f40f8500af839a802be0e6e00af8218802be04da00af8620802be07fe00af865f802be00fe00af8518802be002a00af829f802be11f600af80088122a012b0067004ac1fd4012b0421004ac1074012b000b004ac058c012b0433004ac0034012b07cd004ac07b4012b026f004ac304c012b0a99004ac1cd4012b050b004ac3004012b0c39004ac053c012b0047004ac1cdc012b0c41004ac3684012b00950057c0ffc015f04650057c205c015f06d70057c24c4015f03850057c0144015f08570057c04f40f85009580058025602c60095813780256180200958219802561b42009584b2802560fea0095821080256083a009583e68025603da00958609802561532009581d080256187200958115802560846009582128025608de0095830b8025608620095803e8025601f60095808e8025600f6009583fd80256049a00958439802561a5a009580ed80256027a00958602802560ca60095826f802560f86009580328025603e6009581328025612b6009583dd8025612ae0095820580256012a00af82bf802be0a0e00af8134802be0e9e00af8416802be125a00af86bc8188a012b04a9004ac0ea4012b0211004ac1414012b0395004ac0e2c012b0bdb004ac147c0c95007b80b1801ee17ae007b82f9801ee0462007b812b8169a00cf00470033c10cc00cf000d0033c1f3400cf07370033c002c00cf01630033c07b400cf07f50033c108400cf0c410033c061400cf07bd0033c2f3c00cf0bd10033c019c00f70249003dc1b5c00f70061003dc24c400f7005f003dc0e1400f7045b003dc35cc00f70bc3003dc2f5400f705db003dc1cd400f7032f003dc0ce400f70073003dc03ec00f70071003dc255c00f706bb003dc01b40c79007181cd801c61292007180ab816f200db04330036c10c400db026f0036c1c1c00db0d1d0036c1c8c1b91006780058019e0866006780068019e0f9a006780b18019e03da006780c28019e0f7a0067809a8019e179e006780238019e0846006782128019e08de0067839b8019e0862006783fa8019e0842006781368019e188200678033801b60eee006d831e801b6187a006d8300801b60c06006d8371801b60d96006d861a801b607fe006d84b0801b60e06006d839a801b600fe006d821f801b60672006d830c801b60e66006d820a801b60f92006d85a2801b616fe006d865f801b60a7e006d8008801b6146208fa8033c002c00cf04330033c003400cf07cd0033c058c00cf01ed0033c061400cf07bd0033c04d400cf0bd10033c089c00cf01450033c011c00cf04230033c109400cf07370033c10c400cf07f50033c108400cf026f0033c09b400cf0c410033c014c00cf024d0033c306c00cf01b10033c21cc00cf0bc70033c1cd400cf09650033c368400cf03390033c0ffc00cf007d0033c01fc00cf00850033c03ec00cf08d90033c019c00db06890036c102c00db02570036c2aec00db006b0036c176c00db045b0036c002400db06590036c1e3400db05350036c1ccc00db023f0036c105400db050f0036c1f2400db02370036c0ff400db04110036c0c3c16fd) (ReplayFast.packedGroup 3 0x7c28015c0e14005704170015c106c0057041f0015c002c005701630015c10cc005701ed0015c1fd4005704210015c107400570c410015c061400570bcf0015c115c00570bd50015c01c40057032f0015c255c005700730015c03ec00d9002782198009e001a0027820b8009e08360027820f8009e0862002783fa8009e08420027822d8009e18ae002780238009e0f9a002782118009e084a002782378009e0c2e002780058009e02c6002780f68009e083a002781378009e188200278013800ae0eee002b831e800ae187a002b8214800ae0d76002b8365800ae07fe002b84b2800ae0106002b8606800ae0056006582858019618260065822c801961532006580338019607ea00658696801960ca6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cd0013c009c005702490015c1b64005700610015c24c400570ced0015c017400570d730015c2b04005706630015c0ce4005700510015c06140057002b002ac1ef400ab063d002ac0a8400ab0135002ac1aec00ab06f1002ac257c00ab0055055f40146070a005185608014602c600518219801461872005182858014600a20065842b80196027a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4330006c10c4001b000b0006c1fd4001b04210006c1074001b04190006c07b4001b01630006c0034004f04170013c106c004f045b0013c107c004f0c570013c011c004f) (ReplayFast.packedGroup 0 0x1b))))))
def a11 : List (Nat × Nat) := [(6,0x7141e00e407083001620ae04f0244082030), (47,0x65d0e283c01c80e106803301900c0057028010807102080f8060029), (56,0x38a0d705f02dc1640ae054026410c036), (61,0x8e03841bc0cf06482e013209101e007c03a00c), (87,0x3811974ba05540e2830013c09c040017808203e01e00c001c004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3780a6800de026e00378006800de086600378620800de07fe0037832c800de00fe00378040800de010a0037807d800de023a0037802c800de04760037818c800de0dfa0037829a800de095200378399800de047e0037820a800de0f920037801b802d60a1600b582ed802d60d2e00b58315802d6074e00b58197802d6122e00b581cd802d618f600b581c2802d6012a00b58310802d6197e00b5829f802d6046e00b5800a802d614e200b580c8802d604d200b583a7802d605c200b58453802d606a603f6801bc10c4006f026d001bc3104006f03ff001bc03ec006f08d9001bc174c006f00eb001bc0024006f0085001bc14d4006f0659001bc08ec006f011d001bc0364006f007f001bc0fd4006f041b001bc10cc006f03a1001bc0614006f0065001bc1774006f0035001bc00dc016b002d005ac1754016b0385005ac0254016b0d53005ac3544016b053f005ac150c016b0233005ac099c0ef5009581c28025604da00958137802560362009581fa8025612be0095855f80256033e009584718025615fe018a802ac10c400ab0737002ac107c00ab05d3002ac002400ab00eb002ac106c00ab000b002ac058400ab0735002ac0ce400ab0051002ac053400ab0137002ac003400ab0433002ac09bc00ab026d002ac310400ab0b2d002ac0154012b026b004ac2d3c012b0121004ac04a4012b0095005ac176c016b032f005ac01dc016b0933005ac01fc016b0085005ac0164016b005d005ac153c016b08ab005ac310c016b03b7005ac08ec016b0739005ac0bbc016b0b23005ac1dcc082500958006802560c4e0095800580256165a00958218802560e6e0095820f802560ba6009580048025608360095802880256026e009580b08025604de00958136802561882009580c2802560bba00958049802560df2009580d78025600ba009582378025610320095859f80256154e0095852680256007a009582298025612c20d888049c107c0127041b0049c17740127026b0049c10c4012707370049c174c012700090049c1cd4012703390049c10cc0127026f0049c3104012703b70049c00bc0127006d0049c1bdc012700770049c17540127031f0049c310c152d006d8218801b60e6e006d8004801b6083e006d839a801b60866006d8136801b600fe006d8042801b600b2006d837e801b608e2006d82a7801b60a6a006d8621801b60e66006d801a801b6006e006d82ea801b6082a006d83e4800b2005f0b4f0017c09ac005f0b830017c0bfc005f03e305b0400b604de002d8136800b6005a002f8017801b60916006d835e801b601260794802ac002c00ab0b2d002ac10c400ab0737002ac107c00ab05d3002ac002400ab00eb002ac106c00ab0161002ac1cd400ab0339002ac014400ab0153002ac053400ab0151002ac04dc00ab000d002ac10cc00ab026f002ac09b400ab0c41002ac0ffc00ab0659002ac01fc00ab0085002ac016400ab023b002ac0c6400ab06fd002ac14d400ab0733002ac08fc00ab0415002ac1f2400ab005d002ac0edc00ab024b002ac019c00ab05db002ac1a5c00ab062b002ac00a400a9006782188019e01d6006780048019e1882006781ff8019e010a0067829a8019e0cb20067811d8019e01f60067806c8019e00fe006782198019e0016006781368019e030a006782ee8019e0b5a0067801b8019e0bbe006782378019e00ca006782298019e17e6006786448019e095e006780178019e069e0067829f8019e059e006783c38019e0466006781c28019e14b6006780cf8062a00cb00090032c02fc00cb00cf0032c1e9c00cb05610032c1ecc00cb02530032c097c00cb023303364017604de005d8128801760df2005d81c080176077a005d86538017609d6005d8119814fa00ab032f002ac310400ab03ff002ac03ec00ab0081002ac01fc00ab0431002ac002400ab0339002ac10cc00ab026f002ac09b400ab079f002ac0edc00ab0c7b002ac2c8c00ab0cbf002ac14fc00ab07c3002ac104c00ab0237002ac005400ab0a71002ac0c3400ab050f002ac151c00ab01e1002ac073c00ab025f002ac24e409d9005180a980146029a0051800680146086600518218801460016005183fa801460842005186208014606ba005182e08014609720051856c80146165a0051802880156083e0055836d80156093e0055831e801560c4e005582ff801560252005586e08015607fe0055840b801561262005585888015619da0055825680156070a00558217801560dc2005584af8015612b6005584ab8015614ae005584aa80156081a005580e68079a00a305e90028c11bc00a30ad90028c1e7c00a3000b0028c170400a30b2d0028c12e400a301370028c058400a3000d0028c10cc00a304310028c09bc00a3026d0028c106c00a305d30028c1d0400a304170028c1cdc00a307350028c002400a300390028c1ddc00a30a390028c2c9c00a30a3f0028c180400a30a510028c112c00a309610028c10fc00a3046b0028c009c00a305db0028c011c00a3026b0028c289400a309130028c2d7c00a3095f0028c256c00a308830028c255c00a308690028c082c0ec5004786208011e07fe004783a98011e0ade0047803f8011e01b2004780648011e0eba004783498011e068205c8801cc10c400730009001cc105c007305e9001cc11bc0073026f001cc0da400730ad9001cc12e4007305c1001cc10cc0073000b001cc03ac00730027001cc176c00730185001cc17740073002b001cc09ac00730a25001cc244c00730b5f001cc257c0073095b001cc220c00730957001cc21a40073020b03b1400ae01d6002b8620800ae07fe002b832c800ae01f6002b811d800ae0b5a002b8288800ae04be002b81f6800ae07de02d48013c0ce4004f04310013c0024004f05e90013c12e4004f05c10013c088c004f0c410013c0cbc004f00770013c1d2c004f074d0013c01fc004f00850013c1ccc004f08ab0013c1e84004f05350013c1054004f07c90013c122c004f00150013c00e4004f0c990013c2a9c0f29) (ReplayFast.packedGroup 3 0x21105a5402d6169e00b58135802d604da00b58137802d6036200b581fa802d6086200b5839b802d6083e00b582e9802d6001200b5839a802d6067200b58219802d6188200b58036802d60dee00b5803b802d60baa00b5818f802d6152e00b58621802d6144a00b585c1802d605fe00b582c6802d604220b4a8036c107c00db041b0036c177400db0b4f0036c09ac00db05d30036c1cd400db03390036c10c400db0c410036c021400db006d005ac2894016b0d51005ac11bc0bcd00378136800de04de0037802a800de0362003783cf800de07ea00378126800de08620037839b800de083e003782e9800de001200378075800de083600378005800de02c20037839a800de067200378028800de02a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x339001bc1cdc006f0051001bc0034006f0433001bc10c4006f026f001bc09b4006f0c41001bc107c006f041b001bc174c006f00eb001bc0154006f01b1001bc00dc0187026b0061c2d3c018701210061c04a4018700b50061c0614018705db0061c0cbc018700770061c24cc018700590061c310c01870a250061c2e0c018702ff0061c16340187) (ReplayFast.packedGroup 0 0x1bc002c006f0161001bc1cd4006f))))
def a12 : List (Nat × Nat) := [(19,0x5d00e28380180085037010407c03001780a403e01d), (21,0xe006603201800b80548290110080038813c08203e01800bc05a00e), (22,0x5540e283800d406001b80bc04e00a), (23,0x1fc0f0070032415209904081f00c0041), (27,0x1970ba01c507803901800b1057028413c091038810407c030), (28,0xbf01c507803901c00c005c02c412208804281c408203e01800bc03e01d), (35,0x70235783801a80c004001840bc050027811408203e018007c03a00e), (40,0xe283c01c80c005882b814209e0488214082030), (46,0xe284781c00d505c026411004f01f008003e00e), (50,0xb8058023c0a90530264110080038818409e04101f00bc03e01d), (51,0x5f80e283c01c00cc06002ec1700b10548244110080038812008203e01800bc03e01d), (54,0x32e174038a14107803901c00d4064030015c0ac04f027010206e030010407c030), (73,0x1970ba01c507803901c00d4066030015c0ac054827813809904202040f806e030010407c030), (74,0x1c507f83901a00cf06682ec1700b70530238108036), (90,0x32e174038a0f0072038019a0c005702b013c09c04c82040f806e030010407c030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f805f8043e04da010f846c8043e010a010f820d8043e083e010f862b8043e1b06010f86468043e0c72010f81a5828ca01c704310071c310401c703ff0071c03ec01c703f70071c038c021f07f50087c1084021f041d0087c1064021f00850087c11c4021f072f0087c1054021f00d90087c09b4021f00bf0087c1a74021f04170087c106c021f041f0087c108c021f04250087c190c021f0cb90087c3054021f0c9d0087c12bc021f05ff0087c1154021f08230087c160c08590107806c8041e04da0107805f8041e18820107834e8041e00fe010780048041e18f20107869b8041e0a7e010782a68041e1b06010781a0831d201bb0c41006ec0ffc01bb00d9006ec09b401bb0431006ec105c01bb041b006ec107c01bb0085006ec1fd401bb0421006ec116c01bb00fb006ec324401bb00bf006ec1a7401bb08d9006ec047401bb0c57006ec107401bb0419006ec364c01bb024b006ec034c01bb0459006ec061401bb0457006ec0374020f06630083c02ac020f0af70679402ae086200ab8620802ae07fe00ab807d802ae07ee00ab8131802ae017e00ab806c802ae083600ab820f802ae084600ab8136802ae0156010783408041e07d20107852a8041e04ae010780668041e0f3a029c8055c3104015703ff0055c03ec015704310055c15840157025f0055c03640157026d0055c02fc0157069d0055c02140157041b0055c107c015704230055c1094015704330055c1fd4015704210055c02ac020f06430083c32e4020f06350083c1104020f05ff0083c1174020f0a650083c36cc020f058702164037601b200dd813680376017e00dd8620803760d3a00dd803f80376001200dd863c803761a6e00dd829f8037618fa00dd82a68037606820c748069c108401a7045b0069c310401a703ff0069c03ec01a703f70069c158401a700bf0069c036401a700850069c106c01a7041f0069c108c01a704250069c16b401a700e30069c038401a704410069c277c01a7049f0069c1c7401a706390069c190c01a705ff0069c2fac01a7034b0069c0fa401a7042d0069c10d401a7042f0069c28cc01a7025702e5400de001a00378219800de001600378137800de04da0037801b8034e084600d382128034e08de00d3806980376036200dd806e8041e144a010784ad8041e12be0c24806ec0fd401bb024d006ec108c01bb0425006ec1cdc01bb0431006ec31e401bb000b006ec058401bb0735006ec10cc01bb07f5006ec108401bb026d006ec310401bb03ff006ec01fc01bb00d9006ec03ec01bb0c77006ec236401bb00dd0083c142c020f01010083c116c020f05d30083c176c020f01030083c02b4020f00a70083c039c020f00e90083c1a24020f061d0083c1944020f0bfd0083c18e4020f04550083c0fa4020f00cd0083c188c020f02570083c10b4020f05cb05974040e01f60103806c8040e18820103848b8040e056e010383118040e017e010381f48040e019a010385818040e0fee0103829b8040e04ae0103815c8040e04c6079c8080c03ec020300d90080c02140203007f0080c1cdc02030c790080c1cd402030c570080c002402030d370080c32440203053f0080c28c4020300bf0080c1e9c02030d830080c0d040bf500dd82188037604da00dd86208037607fe00dd807d8037611b200dd863c8037601b200dd863b8037600fe00dd81fa80376049a00dd821180376084a00dd80a98037602a200dd800580376026e00dd8219803760fea00dd80c28037600aa00dd82e98037601ba0101805680406014e010180738040601d201018344804060c3a010183288040617fa0101831c8040608aa010181f480406019a010183118040604ae01018216804060b960b2e806ec03ec01bb00d9006ec09b401bb026f006ec06c401bb03f5006ec10cc01bb0431006ec355c01bb00bf006ec0fa401bb00cd006ec360c01bb0537006ec032401bb06b5006ec111401bb0263006ec0ae401bb071702ec4034e006e00d382118034e084a00d382378034e001a00d382198034e001600d380698037604d600dd809480376144a00dd84898037616be00dd83138037607c600dd835d803760de200dd85b08037612be00dd86518142a01a707370069c10c401a7000d0069c00dc01a70c790069c002c01a701610069c1cd401a704330069c1fd401a704210069c09b401a70c410069c0ffc01a700d90069c03ec01a70dc10069c236401a7024b0069c034c01bb00dd0080c116c020305db0080c03d4020300a70080c039c020300e90080c18e4020308b50080c1e6c07d100f582e9803d6188200f586e0803d6049600f5863c803d600fe00f58385803d601f600f5806c803d6084600f5819c803d60fea00f58136803d61a9600f5832d803d60e6600f5820a803d60f9200f5865f803d6002e00f5822a803d601be00f5805f803d60d0200f581f4803d6019a00f5852a803d6160600f5812b803d60b9602be806fc189c01bf02c3006fc2584112500dd82188037618f200dd86208037607fe00dd806c8037618ee00dd807d80376010a00dd803f80376084600dd82128037604da00dd862b80376001200dd864880376192e00dd829a80376017e00dd8646803760d0200dd82b08037607ee00dd86c180376055200dd81a981e0a01a70c410069c10c401a7000d0069c00dc01a703ff0069c370401a7024b0069c09b401a700fb0069c236401a700d90069c1cdc01a70c790069c108c01a7000b0069c058401a707350069c04dc01a704330069c1fd401a704210069c061401a700550069c116c01a705dd0069c030c01a700a70069c039c01a700e90069c22d401a706390069c1e6c07d100c386208030e07fe00c3807d8030e01b200c382128030e08f200c3815e8030e017e00c383d38030e07d200c380668030e14aa00c3829b8030e04a600c3812b8030e057e00c381318030e16e200c385b780b0200ab0c41002ac0ffc00ab00fb002ac036400ab0085002ac01fc00ab0431002ac315c00ab0009002ac324400ab0659002ac08ec00c9) (ReplayFast.packedGroup 3 0xdd80428037601b200dd807d80376192200dd805f803760d3a00dd82b08037607ee00dd806e8043e049a010f81fa8043e020e010f83318043e01c6010f822c8043e030a010f822b8043e122e010f84288043e1606010f83118043e0532010f824f8043e0c62010f83c18043e0c86010f86b58043e0bfe010f834d8043e06a6010f81a88043e191a010f81298043e085a010f82f7824aa01c70c410071c0ffc01c700d90071c09b401c704310071c02fc01c7069d0071c105c01c7041b0071c107c01c704230071c109401c707f50071c108401c7045b0071c315c01c7010f0071c038c1071010f83fa8043e0842010f822d8043e0862010f86208043e07fe010f807d8043e07ee010f80708043e0ac2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41f0087c108c021f04250087c11bc021f00dd0087c09ac021f01290087c2894021f09130087c2d7c021f06270087c256c021f03e30087c1aec021f095f0087c3094021f06f10087c328c021f0b61028540376086200dd820b80376083600dd820f803760fea00dd82108037608b600dd862b80376083a00dd820c8037604da00dd86208037607fe) (ReplayFast.packedGroup 0 0x1bc002c006f0161001bc0034006f0433001bc00dc021f04170087c106c021f))))
def a13 : List (Nat × Nat) := [(27,0x1c507803901800b1057028413c091038810407c030), (42,0x65d0e283c01c00c0054827813208804001c408203e01800bc03e01d), (85,0xbf21c507f83301800ad04f02000e206e030810407c03001780a403c01d), (97,0x34383c01c80e006603241800ae04001c40dc06402f013c08203e01800b805a01d), (105,0xcbc5f907803801980c005702000e206e03201840a804f02080f806002d), (110,0x174438a0f007003001620ae04f0270122080038810407c030), (111,0x70332e87142e00e005702000e206002780c005c029), (113,0x5d10e283c019a0c00570278122080038818408203e01800b403c01d), (122,0x1974ba01c50a083c01c00cc05702000e206e027810407c03001700a403e01d), (128,0x32e974038a141078038013c09c04001c40a804f01f00c005e020), (129,0x32e87142820f0070032015c0ad04001c40dc05e027813008203e01800b805201d), (131,0xcba1c50a08380100071037018409e04101f00c005e01f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54d00a6c222c029b095b00a6c257c029b065d00a6c0524029b024d00a6c188c029b0bd900a6c25bc13110149821180526084a01498365805260bea014983678052604da01498378805260882014981258052601960149806380526013e014983cd805260cc60149847d8052618ae0149800480526067a00b28097c00dc025f07770097c0144025f014d0097c0544025f000b0097c04dc025f01610097c0034025f04330097c10c4025f026f0097c09b4025f0c410097c107c025f041b0097c174c025f04170097c1cdc025f07350097c0024025f03390097c0444025f026b0097c2d3c025f012f00a4c0fd4029301b100a4c1e7c02930a3f00a4c022c0293012300a4c049c0293014900aec1bdc02bb007700aec175402bb031f00aec0cbc02bb05db00aec061402bb015300aec175c02bb06c300aec194402bb0057050c4054e169e015381358054e1886015385128054e1706015381818054e0b1a0153810882d2a0293026d00a4c09bc029301b100a4c0fd40293043100a4c00240293043300a4c01f40293007f00a4c0214029306fd00a4c14f40293053f00a4c1e340293023700a4c00540293073300a4c1054029307c900a4c051c0293043b00a4c122c029301cb00a4c0c3c0293050f00a4c08fc0b650147831e8051e0eee014781378051e04da014781848051e011a014781858051e0122014782d38051e0ba2014781738051e05ca014785ad80b8a0117041f0045c106c011704170045c1cdc011707770045c10c40117000d0045c1e7c01170a3f0045c1cd4011703390045c174c011700090045c10cc0117026f0045c09b401170c410045c0b7401170c9b0045c0bf40117008d0045c022c028f011900a3c1bdc028f007700a3c0b44028f031f00a3c0cbc028f0c4300a3c176c028f0185054b404be0016012f8006804be02c2012f809b804be02a2012f80a6804be00a2012f801b804be0222012f85a7804be04d6012f820f804be0836012f820b804be0e6a012f819c804be0ba6012f8218804be1882012f8596804be0236012f8091804be025e014780768051e01de0147869a8051e1176014785108051e0cba0147809c8051e0dee014782ea8051e025a014780fc817ba02730431009cc107c0273041b009cc105c02730737009cc002402730735009cc10cc0273026d009cc01fc02730059009cc0174027305cb009cc310c02730869027f404be0016012f8006804be02c2012f809b804be02a2012f80a6804be00a2012f801b804be0222012f8135804be169e012f808d804be0246012f8596804be083e012f820d804be082e012f839a804be0672012f8218804be0ba6012f839b804be0012012f8219804be04de012f8136804be1882012f808f804be0dee012f803b804be0baa012f818f804be065e012f82ed804be030a012f854b804be025a012f80d7804be1886012f85c1804be0606012f81f182d82025b0b4f0096c09ac025b026f0096c0edc025b0ae10096c28ec025b058b0096c244c08dd011f80938047e083e011f820d8047e082e011f839b8047e0862011f80678047e0e6a011f819c8047e0012011f82198047e04de011f81368047e1882011f803f8047e010a011f802c8047e0dfa011f802e8047e0a7e011f83c68047e0a9e011f81db8047e0466011f83998047e0476011f81878047e082a011f852c8047e0f92011f82098047e0ee6011f85bb80bc20237041f008dc106c02370417008dc1cd402370339008dc10c4023705d3008dc1cdc02370009008dc1ddc0237000d008dc10cc0237026f008dc09b402370c41008dc28e4023702e9008dc326c023702fd008dc06bc02370773008dc023c0237079f008dc28fc02370119008dc1bdc02370077008dc0b440237031f008dc0cbc02370c43008dc176c02370185054b40466105e0119817c80466083e0119820d80466082e0119839b8046600120119839a8046600fe0119802c80466113a0119862180b420223041f0088c106c022304170088c1cd4022303390088c10c4022305d30088c1cdc022300090088c1ddc022304330088c09bc0223026d0088c3104022303ff0088c01fc022300850088c0364022300590088c1bf40223078d0088c1ccc022304150088c1f2402230111008cc0934023303f5008cc06c40233079f008cc28fc0233053d008cc14fc02330237008cc28c402330015008cc0454023306a5008cc045c023300a7008cc03b4023300ef008cc34d4023308d3008cc011c023303e9008cc22ec02330341008cc188402330881008cc095c0233065d008cc1c34023305cb05ec4045e0862011780048045e1882011781ff8045e00fe0117837e8045e08360117820b8045e010a011783c68045e0e660117820a8045e0f92011782548045e00fa011783bb8045e04de011781368045e0cb20117829a8045e061e0117811f8045e09160117835e8045e011a011782af8045e0b92011782218045e05ca011780098045e0892011781d48045e0422011782ea8045e070a0190808ac1ddc022b026f008ac09b4022b0453008ac302c022b02dd008ac1c34022b0361008ac0234022b001102094044608360111820b804460e6e01118218804460ba601118004804461882011181ff8044600fe0111837e80446010a011183c6804460e660111820a804460f920111839a804460eee011181378044604da011185968044600ba011183cf80446076e0111851f804460a7a0111829f80446046e0111851880446002a0111808a8044605d20111864d80446011e0110808ac3104022b0431008ac0024022b03ff008ac01fc022b079f008ac28fc022b053d008ac0054022b0237008ac14fc022b024b008ac0364022b0433008ac09b4022b06a5008ac0444022b00a7008ac011c022b03e9008ac032c0c4101118119804461882011181ff80446010a01118219804460cb20111829a8044604760111818780446047e0111852c804460916011183e1804460d7a01118287804460886011180e781122021f02e90087c20bc021f07730087c128c1905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6270097c114c025f06bb0097c12bc025f0a5b0097c1b84025f09570097c295c025f09550097c213c025f07ef0097c142c025f085703e1400de0016003780b0800de001a00378219800de006e012f831e804be025e01518211805460d76015182128054608de015180a68054604d601518512805461226015185af80546109a015184ad8054612be015181f18054612de01518378805461946015185b08142a029b043100a6c108c029b042500a6c1ddc029b063d00a6c1b2c029b046f00a6c114c029b05f500a6c1b3c029b08af00a6c10ac029b06eb00a6c1aec029b043300a6c1fd4029b042100a6c1074029b041900a6c3104029b03ff00a6c15bc029b0b7500a6c02e4029b00d900a6c199c029b) (ReplayFast.packedGroup 2 0xaec02fc02bb012900aec310402bb0c5700aec018402bb0cf300aec362c053d015181cd80546095a015181c280546095201518219805460dc2015184ab8054614ae015184aa80546109e015183f7805460a160151842b81f0a025f04230097c1094025f046f0097c0e6c025f04ad0097c0e14025f04a90097c10cc025f))))
def a14 : List (Nat × Nat) := [(27,0xe283c01c80c005882b814209e048810407c030), (69,0x197038a10007803901a80c806002c415c09e04e02440fc070030010407c030), (135,0x155038a12e07803901c00cc038018009e03e01800bc05a00e), (136,0x197038a0f007203801800ae04f027013208e0460220108080038010407c030), (138,0x2aa07141e00e006402100e006002d007c02e00a), (139,0xc681c507803501900c005d826810007003701840b405402080f806002f00f807402e00a), (140,0x197028210007f83c01c80e006a033c13c09c03801800bc054027811407c03c01800bc040004), (141,0xcb81c508003c01c80cc06002c415c09e04e02440fc070030010407c030), (143,0x197038a14107803901c00cc06002e013c09c04c823811008404081c00dc06102080f806002f), (150,0xe283c01c80e0066032016e09904202040e0041), (151,0x197438a0f007203801800be05d82dc1620ae04c82100fc060), (156,0x65c0e285042000ff07e83e41c80e0066030017009e04e026411003e01e00c005e020), (163,0xe284702000f0072035019007e03e01e00e006101e007c03a005), (164,0x1c08d6065d2e9071429c0f006602b813c09c03081740b204f), (166,0x197438a0f007203801800ae04f0270132080038010407c030), (168,0x1c507f83c01c80d406002f81760b705882b8132084), (169,0xf007203801a80cf06682ec16e09904081f00e0041), (174,0x32e87142820fe078039019809e03f01c40c204f02080fc06002f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf0046c033c011b03f70046c1534011b056f0046c1ecc011b02630046c094c011b02570046c08cc011b07bf0046c053c0a110051820b801460e6a0051839b80146086200518004801460dfa0051818c801460e660051820a801460f92005181368014604de005180d8801460f3e005181fa8014601d6005180288023600ce008d869b802360a7e008d851880236002a008d8187802360916008d835e80236011a009980488026605c20099830380266068605428033c034400cf0a3f0033c10bc0bfd0051820b801460e6a0051839b80146086200518004801460dfa0051818c801460e660051820a801460f92005181368014611b200518137801460362005182e08014607ea00518075801460866005184af8014600a20067869b8019e0a7e0067811b8019e14620067800a8019e061e006782458019e0d7a006781848019e0616006780488019e0886006782d38019e0b9a0067812b8019e042e05068028c256c00a3023f0028c1f3400a301e90028c029400a305650028c14e400a302630028c0d4c00a305550028c30dc00a309550028c176c00a308db0601400e6006e00398006800e6001600398028800e604d60039801c8019e0df2006784028019e1226046e801cc014400730129001cc048400730b4f001cc09ac0073000b001cc2cb400730037001cc003400730433001cc09bc007300390033c0df400cf0067004cc1f3401330a11004cc0edc01330135004cc309c01330c21004cc18fc01330879004cc11bc0133093b004cc2e0c01330939004cc0ed4013308e5004cc2a040a390067825c8019e177e006781da8126200730051001cc04a400730121001cc002c00730b2d001cc107c007305d3001cc10c4007300eb001cc106c00730417001cc1cdc00730037001cc003400730433001cc09bc00730735001cc00e400cf07cd0033c284400cf03b70033c04d400cf07bd0033c061401250051800580146165a0051820f801460ba6005182188014601d60051820d80146082e0051839b8014600120051801b80146001a005182198014604de005186208014607fe0051803f80146010a0051807e8014600a20067804c8019e00ce016f8067805be076e016f83d9805be026a016f81198149201fb026f007ec094401fb06f9007ec2f3401fb0ca7007ec08cc0a7d0099820f802660ba6009982188026608360099820b802660e6e009980048026601d6009986208026607fe00998042802660a6a0099807d8026600fe0099832c8026600160099859680266006e00998006802660866009981378026600a200998033802660f9a0099850880266076e0099812580266026a009983f6802660a4a009983de802660e3200998119802661912053e8033c0d7c00cf0c0f0033c2ee400cf0ac1038c401461882005181ff8014600160051859680146083e0051820d80146082e0051839b801460ba60051801b80146001a00518219801460862005181378014604da0051839a8014606720051802c801460072005183e6801461422005181db8014604960051809a8014600ce07bc801cc002c00730131001c400de0016003783fa800de084200378028800de006e00998124802661262009985888026619da009983a080266083e0099821180266084a00998237802660c2e0099804c803f60c7a00fd8333803f60d760150804cc002c0133000d004cc014401330037004cc0924013307f5004cc108401330931004cc2c4401330ced004cc1d040133041f004cc04bc01330423004cc10940133046f004cc185c01330953004cc12b401330385004cc12a401330161004cc10c40133026f004cc09b401330c41004cc04a4013300bf004cc05740133024d004cc06c401330151004cc10bc013305ff004cc22dc0133049f004cc0c1c013306eb004cc22bc013306e3004cc1b2c01330623004cc1a2401330443004cc20e401330887004cc33cc01330437004cc05b401330061004cc116c0133065f004cc0a2401330b45004cc0ce401330073004cc0cbc013305db004cc061401330857004cc1a7c01330ceb004cc1f0c01330413004cc25540133044f004cc2c4c01330099007ec1fbc01fb00fd00b7c03fc02df00b300b7c112402df034501f4405b619da016d83a0805b6083e016d8211805b6084a016d8237805b60c2e016d84a9805b6017e016d8620805b6110e016d821b805b6085e016d845b805b6060e016d82ff805b60252016d8588805b6070a016d8124805b6083a016d820c805b60e6e016d8331805b60e7a016d819c805b6168a016d8039805b6065e016d822b805b6030a016d842b805b60d3e016d8675805b60f86016d8209805b612aa016d8227805b61626016d804c805b60fde016d807e805b601fe016d8059805b60892016d81a280fa202bb043100aec092402bb07f500aec108402bb093100aec2c4402bb0ced00aec1d0402bb041f00aec04bc02bb00bf00aec108c02bb042500aec107402bb041900aec09bc02bb026d00aec057402db016b00b6c06bc02db015100b6c10bc02db05ff00b6c127c02db06eb00b6c1b2c02db044100b6c1a2402db083900b6c035402db066300b6c0184051100d5809480356188200d5819c803560ad600d580398035601aa016d807f805b6064e016d864a814da02d7012900b5c1d0402d7041f00b5c1fd402d7042100b5c33b402d7093100b5c09bc02d7026d00b5c310402d703b700b5c1bc402d70ad500b5c293c02d7049f00b5c17fc02d7042f00b5c05a402d700ff00b5c2c7c02d7006100b5c116c02d7041700b5c1cd402d7056b00b5c1ad4056901698378805a6093e01698523805a60c6201698239805a60bfe01698137805a6077e01698697805a61b6a016982e5810b202bb043100aec092402bb07f500aec108402bb093100aec2c4402bb0ced00aec1d0402bb041f00aec04bc02bb00bf00aec04a402bb042300aec109402bb026f00aec09b402bb0c4100aec036402bb0dc100aec1a7402bb01af00aec054402bb083900aec057402d3028900b4c15ac0581) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6380a28018e0bb6006383de8018e065e00638031801da00a304330028c00e400a305c10028c1f3400a3026f0028c002c00a300370028c21cc00a301e90028c0fd400a3041f0028c174c00a304310028c03ac00a3041b0028c105c00a307370028c002400a3000d0028c310400a306590028c023400a30051004cc0df401330141004cc300c01330c11004cc2edc01330697004cc184c17810051821880146083e0051820d80146082e0051839b80146001200518075801461882005181ff80146010a0051829a80146023a0051807d8014600fe0051803e801460cb2005182198014604da0051839a8014606720051802880162011b0c410046c0ffc011b00fb0046c0364011b007f0046c0024011b) (ReplayFast.packedGroup 2 0x18e00a2006380948018e0242006382198018e0072006382e08018e0f9a006381378018e00160063801b8018e10e6006380f48018e083e006382e98018e0862006380758018e08360063820b8018e001a006381368018e18820063839a8018e016a0063819c8018e030a))))
def a15 : List (Nat × Nat) := [(27,0x7141e00e406002c415c0a104f0244082030), (28,0xcb81c507803901980c005882b813c091038810407c030), (40,0xcb81c507803901800b10570278122080038810407c030), (49,0xcb81c507803901800b10570278138091038810407c030), (51,0xd860fe070017c09e01f), (106,0xa003000e206e03081780a004d022810406001d), (126,0xe284781c00d505c028013204f01f008003e00e), (174,0xe283c01c80e006603001620ae04f0270132084038810407e030), (180,0x32e87142e00ff06a83301900bb04001c409e030), (181,0x38a0e4066032015c09e04e02100e2061027810407e030), (182,0x71736c98d82800fe07203001760b1057027813809904882100e206e030817809e049022810407e03a01b00c003c004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b80668022e04a6008b8045802660a16009982ed80266028a00998081802660a120099830e802660406042c8045c04cc011703a10045c1c7c011708430045c1efc011703930045c1f0c011702330045c0dc40117075d0045c1444011700ad0045c097c0a710055807d801560846005582128015608de005582298015617fa0055806f8015601ce005582ed80156030a0d568028c00e400a304230028c109400a3046f0028c00dc00a3000d0028c10cc00a3000b0028c09bc00a30b2d0028c014400ab063d002ac1b6c00ab06bb002ac1bc400ab07cd002ac284400ab0135002ac1ef400ab00550045c09ac011709130045c1bec16c10055821880156084600558212801560eee0055831e801560d96005582378015608a6005582fa801560d9e00558005801561882005581ff80156029a0055806c801560c7e005581298153200a300390028c108c00a304250028c11bc00a300370028c003400a304330028c002c00a3026f0028c014400ab026b002ac04a400ab0a25002ac244c00ab0b5f002ac189c00ab0d19002ac0f8c00ab06db002ac1bc400ab0a11002ac1f3400ab0135002ac2d840f790051800580146165a0051801c80146006e00518006801460866005182188014604de00518136801461882005181ff801461b820051825c80146026a005180f580146035e005183e6801460f7a005182738014600a2005581be801560a4a0055831f80156139200558604801561272005581b88015601f2005584ad8015612be005582df8015617ea005580e682bf200a304330028c310400a304310028c003400a300390028c0ffc00a30dc10028c12e400a307cd0028c00dc00a301eb0028c002c00a301350028c1ef400a301850028c09b400a300fb0028c236400a300d90028c108c00a304250028c1fd400a304210028c037400a307370028c1cd400a30c790028c015400a3045b0028c177400a300c30028c039c00a300e90028c18e400a307950028c15ac08810039801b800e6001a00398219800e6086200398005800e604de00398136800e618820039820f800e60836003982e9800e6082e0039839b800e600120039801c8014600a2008b82e08022e0362008b80f48022e0f9a008b83cf8022e0132008b80458046e0282011b84138046e10ea011b83f48046e176e011b86018046e1822011b85af8046e1786011b82ed8046e088e011b82eb8046e065e011b819a8046e0bee011b803f801da0117000d0045c00dc011700390045c0144011700990045c2d3c0117026b0045c10cc011705c10045c1f34011701e90045c09b40117026f0045c06c4011703f50045c107c0117041b0045c105c011705d30045c002c01170c410045c1cd40117008b008dc0ce402370123008dc045c023707a3008dc1bdc0237032f008dc1754023705db008dc054c02370185008dc1f3c0237022b054d4045e024e011780918045e083e0117820d8045e082e0117839a8045e0672011785a78045e04d60117839b8045e0eee011782188045e04da011781378045e0362011783cf8045e147e011781fa8045e0012011782198045e18820117803e8045e00fe011780428045e00b2011780a38045e1a6e0117829f8045e0f1a011780a98045e002a011783998045e0baa0117820a82f820133041f004cc106c01330417004cc1cdc01330777004cc10c40133026d004cc09bc013301b1004cc1e7c01330a3f004cc10cc013305c1004cc1f34013301e9004cc0fd40133024d004cc174c0133000b004cc3104013303ff004cc01fc01330d37004cc08dc01330063004cc0df401330141004cc2ecc18210063820f8018e08360063820b8018e0e6e006382188018e0012006386208018e07fe0063803f8018e0dfa006380428018e0f1a006383998018e082a006383e48018e0eee006383cf8018e147e0063869b8018e046e0063829f8018e01b2006382198018e04da0063839a8018e14620063819c8018e00b20063800a8018e022a006383528018e022e006380538018e01da006380778018e1a6a006384698018e0ade006380238018e1176006381a08018e04ae006380668018e0c420063832e8018e0e1a006382e582f6200a300390028c107c00a300370028c003400a304330028c002c00a3026f0028c310400a30b2d0028c014400c703ff0031c026400c7037d0031c018c023700d1008dc3004023703bf008dc20dc0a1500d183e680346083600d1862080346142200d181db80346026a00d1843c803460fda00d182ea803460bba00d1819b81bda00c70ad90031c018c181d009986208026600a2009981ff80266169e00998135802660016009985968026600720099820f8026608360099820b80266006e0099800680266086600998137802660e6a0099808d802660672009983d1802660dee00998197802660baa009982ed8026602660099860080266030a00998031802660f9a0099850880266076e009982738026604560099854d802661886009985c1802360df608028031c2d3c00c7026b0031c09bc00c704b90031c17a400c709cb0031c28ec00c7046f0031c255c00c7095b0031c257c00c70b5f0031c082c0ec50051800580146165a0051801c801460eee0051821880146083e005182e98014608360051820b801460e6e0051800480146006e00518006801460866005181378014604da005186208014600fe0051807e801460f3e0051851f801461a6e0051829f80146046e00518119801460b76005183e6801461422005181db80146026a0051829280146091200518281801460f7a00518273801460f7e0051839a8014606ee005181c8801460726005181c480146030a0051849c80146038e0051819c8014600b200518328801460326005180c8801460fe60051823b80146042e005184b18147a00730037001cc003400730433001cc002c0073026f001cc09b4007300390028c0fd400a305c10028c06c400a301e90028c014400c70b4f0031c048400c701290031c018c011b08270046c24ec011b02ff0046c256c1831) (ReplayFast.packedGroup 3 0x3f5002ac108c00ab0425002ac10c400ab000b002ac310400ab03ff002ac036400ab00550045c0df4011701410045c209c011708750045c1fa401170bb70045c3044011709570045c2f0c011708370045c2ecc011703b10045c095c011701d70045c0dec011704c10045c0e34011704ab0045c25cc01170bc50045c2eec011700bf05b640156086200558136801561882005581ff8015601f60055846c8015601b20055803f8015604de00558005801560b82005582198015610e6005580f4801560362005581fa80156049a0055821180156084a005583fa8015608420055806e801560e6e0055839a8015618f20055863b8015602020055822d8015600aa008b805f8022e0ade008b82a68022e04ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4230028c109400a3046f0028c014400ab024d002ac06c400ab008b002ac0ffc00ab0055004cc036401330777004cc18f40133014d004cc114c013306cb004cc188c0133082704684022e04d6008b85128022e1226008b85af8022e12b6008b84af8022e12de0860802ac10cc00ab05c1002ac1f3400ab01e9002ac09b400ab026f002ac06c400ab) (ReplayFast.packedGroup 1 0x1cc00dc0073000d001cc10cc00730431001cc002c0073026f001cc09b400730c41001cc00e400a3))))
def a16 : List (Nat × Nat) := [(28,0x7141e00e406002c415c09e048810407c030), (49,0x65c0e283c01c00d4064030013c09c04202000e004c02080f806002f), (69,0xdda0f007203801a80cf0668264102041), (70,0x7f03e419e0c90548280132091), (104,0x31a05001c80d4067833018a0c00500274132091042010407c030), (139,0xcb81c50a083c01c80e0066830013c09c04c82040e006102080f806002f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51800580146001a005182e98014600120051859680146006e005183cf80146147e005180b0801460e6a0051819c80146026e005182198014604de00518136801461882005181ff8014600fe005180428014601b20051802c801460dfa0051829f801460a7a00518328801460f1a0051811980146046e0051851880146002a0051839980146082a005183e480146007a005183e680146076e00518088801460496005180288024e0d4a009380398024e0dea009380538024e0176009384678024e08860093830f8024e0b920093829a8024e05e60093811d8024e0892009380098024e06860093811f8024e12460093802a8024e0422009382ea8024e11ae009386a68024e033e06dc8039c10c400e7079f0039c28fc00e7026d0039c310400e700470039c15bc00e700cb03104015611920055826680156038e005581c9813aa00a302e90028c043c00a307730028c177400a3013b021d400f60eee003d8218800f60f3e003d851f800f604da003d825c800f60bd2003d851c800f614a200468014c002c0053000d0014c107c0053041b0014c105c005307370014c10c4005305d30014c002400530b2d0014c00dc005304330014c09bc005300510014c09ac00530029001ec2c2c007b09c7001ec14bc007b03b7001ec2b84007b0805001ec244c08dd00298028800a6025200298090800a6169e00298135800a6001600298006800a6083e0029820d800a6082e0029839b800a60862002982e9800a6001200298596800a6006e00298137800a604da00298620800a6026e00298014800f615b2003d80d7800f60782003d81df800f600ba003d8552800f60932003d801e801560ae20bf08014c107c0053041b0014c105c0053000b0014c0584005307350014c0ce4005300510014c04a4005301210014c174c005304310014c03ac0053000d0014c1cdc005300090014c2cb4005300370014c10cc0053026f0014c3104005300550014c1f3400530a110014c119c005300290039c1bdc00e700770039c175400e7032f0039c176c00e709030049400a608620029820f800a60ba60029820d800a6082e0029839b800a6001200298005800a602c20029839a800a6067200298620800a6086600298006800a6165a0029801b800a601d600298028800a6024200298094800a600aa002983e6800a604de00298508800a608ce00298115800a610ca002981db800a6169e00298135800a604da00298042800a600b2002983c6800a60a9e00298399800a604760029820a800a60f9200298039800a60bb60029834b800a600520099859180266188600998209802660ee602ee8039c003400e7041f0039c106c00e705d30039c105c00e707370039c002c00e70b2d0039c10c400e700090039c00dc00e700eb0039c014400e701210039c04a400e701610039c1cd400e700550039c04dc00e70593004940156169e0055813580156082e005582198015604de0055825c801560bd20055801380156154a0055824c8015608de005582ed8015612b6005584af80156122600558345801561106005583b180156041609568028c002c00a3000d0028c107c00a3041b0028c105c00a307370028c10c400a305d30028c002400a30b2d0028c00dc00a304330028c09bc00a30c410028c0ffc00a3007f0028c014400ab0b0b002ac271c00ab00fd002ac14bc076d0051821880146083e005182e98014608360051820b801460e6e00518004801461882005181ff8014600fe0051837e8014601d60051832c8014604760051807d8014601b2005180428014601060051800580146001a0051859680146006e005182198014604de005181368014602c20051809b801460e6a0051802e8014606720051802c8014609520051801c801460f9a0051850880146076e005182338014604560051802880156017e005580328015607ee00558067801561932005583d9801560a9a0055842f801560bb60055834b801560c5600558131801560ade0055800a80156061e005581a080156065e005585918015617ba0055800f8312a00a304330028c1f3400a304310028c174c00a300090028c1bf400a3041b0028c105c00a303190028c1ccc00a304150028c1f2400a3026d0028c236400a300eb0028c14d400a3023b0028c014400ab05db002ac1a5c00ab0029002ac2c8c00ab07d7002ac104c00ab05dd002ac1af400ab0aad03234014604960051811d80146086200518004801460866005181378014611920051864480146099a005180e3801460a7e005181c980146046604ea801cc105c0073026f001cc1df40073002702ed400de086600378218800de04de00378620800de03da003780b1800de137600378128800de0df2003785e6800de0e0e0037868e800de14ea00378119800de04d60037829f800de00fe03fe8006c10cc001b04310006c002c001b07f50006c1084001b026f0006c09b4001b0c410006c0034006f0037001cc00e400a302490028c24c400a30b110028c33b400a307410028c12a400a30d730028c12b400a30ac10028c0e1400a3041f0028c108c00a304250028c015400a300510039c093400e705c10039c06c400e701510039c04bc00e7042f0039c17fc00e7049f0039c1bac00e708af0039c1b8c00e706cb0039c188c00e706890039c20e400e704430039c33cc00e7016d0039c018400e7045b0039c0a2400e703390039c01cc0133032f004cc176c01330133004cc215c0133084303e1401560846005582128015608de0055830b801560c7a00558333801560db60055835d8054200a300390028c1d0400a3041f0028c1fd400a304210028c24c400a30b110028c0e1400a3000b0028c2b0400a3039b0028c00dc00a30d730028c003400a304310028c09bc00a3026d0028c310400a3015d0028c12e400a30ad90028c04c400a3037f0028c0da400a305910028c1b6c00a309a30028c2b5400a30a230028c1e2400a302530028c127c00a306310028c189c00a306430028c17fc00a300bf0028c153400a3042d0028c03fc1b69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9381368024e1882009381748024e05fa009383b98024e011e0093808c8024e0dee0093803b8024e05a2009381998024e065e009383e88024e031a0093817d8024e0d5605da801cc2d3c0073026b001cc107c0073041b001cc105c00730735001cc0ce40073063d001cc1ddc00730b2d001cc10c4007305d3001cc1cdc00730009001cc10cc00730c41001cc12e4007305e9001cc1afc00730a39001cc28ec0073046f001cc18040073044b001cc244c00730b5f001cc258400730139001cc10fc007307a3001cc1bdc0073046b001cc0c7c0073032f001cc1754007300390049c176c01270c430049c258c0127082b054b40146083e0051820d80146082e0051839b801460052005183bb801460862) (ReplayFast.packedGroup 2 0x1330123004cc09ac0133041f004cc106c01330417004cc1cd401330339004cc10c401330c41004cc047c013300ed004cc03bc01330d35004cc22ec01330a21004cc04e40cb90093820f8024e08360093820b8024e0e6e009383bb8024e0862009383cf8024e147e0093839a8024e0672009382198024e04de))))
def a17 : List (Nat × Nat) := [(6,0x38a0f007203001620ae04f0244082030), (20,0x65c0e283c01c80cc06002b813c091038810407c030), (27,0x1c507203841800b8058026412204101f00c003e00e), (28,0x32e07141e00e407003501980c005802b813c09c04c822010a081038010407c030), (30,0x7141e00e006a033018008504001c008203e018007c03a00e), (40,0x197038a0f007203501980c0057028413c091040010407c030), (42,0xc906282e01600a9053026412c088), (57,0x1c0838a0e006a0300100061028012008203e018007c03a00e), (73,0x65c0e284001e00e407003501980c906002e016009e04e01f80e006002080f806002f), (76,0xcb81c50a083c01c80e0066030017009e04e026411c08804202040e006102080f806002f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3784dd800de093e0037868e800de085e05fe8014c0034005304330014c10c40053000b0014c1fd4005304210014c1074005304190014c09bc0053026d0014c310400530029001bc108c006f0425001bc11bc006f00370028c0fd400a305c10028c06c400a301e90028c1f3400a309b90028c2c9400a301630028c022c00a304670028c0ffc00a3014d0028c08ac00a301430028c04f400a300510036c01b4010b07370042c198c010b00e3022c401b60862006d805f801b604da006d8620801b607fe006d807d801b611b2006d83fa801b60842006d820e801b61532006d803f801b604de006d80d8801b60846006d8212801b60866006d863c801b600a6006d822d801b6082e006d82ee801b60e6a006d842f801b600da008580568021601ce00858074802160a7a008580238021612f60085831c80216002a008583718317a00db0c410036c10c400db00bf0036c15bc00db00cd0036c0ffc00db00d90036c153400db026d0036c1d4c00db00fb0036c236400db026f0036c06c400db03f50036c108c00db04250036c14e400db05370036c360c00db009b0036c2dc400db00e10036c127c00db06310036c111400db07f70036c0ae400db02bb0036c113400db05d90036c086400db07ff021e4014601f6005186ab8014601ce0bfc801bc00a4006f0423001bc1094006f046f001bc0034006f0433001bc002c006f0b2d001bc00dc00a300510036c18f400db08010036c1aec00db06f10036c058400db005f00a640146006e00518014801460862005181378014604da005186208014600a2006d80d7801b60d76006d8523801b6093e006d8318801b60c4e006d8239801b60252006d86c980ffa00a304330028c00a400a300370028c00e400a307cd0028c002c00a30b2d0028c108c00a304250028c11bc00a3000d0028c09bc00a30a110028c0edc00a3005f0028c2c9400a1005f85128017e1226005f85af8017e0c82005f81038017e040a005f84348255a00a304330028c00a400a300370028c00e400a307cd0028c310400a3000d0028c09bc00a30a110028c119c00a303b70028c108c00a304250028c10c400a3000b0028c1fd400a304210028c107400a304190028c09b400a303ff0028c021400a300d90028c03ec00a308d90028c014400bf0737002fc198c00bf0417002fc116c00bf0c57002fc324400bf0561002fc02fc00bf025f002fc1d4c00bf00d3002fc116400bf07d7002fc247c00bf0809002fc115c00bf0253002fc02ac11b9005182188014604da005186208014607fe0051807d8014611b20051806c8014604960051801b8014600520051821180146001a00518005801460fea005182108014618f20051863b8014600a2005f805f8017e0ade005f80298017e08b6005f83cd8017e082e005f824f8017e0c62005f839a8017e08e6005f80618017e0a72005f807a8017e0bba005f812f8017e123e05da8029c315c020d005182188014604da005186208014607fe0051807d8014611b200518042801460846005182128014608de005183138014608a60051840c80146192200518374801460c46005182268014612c2005185f4801460f5a005182398014611360051816480146087a005186d9801460dca0051815780146058e0051841580b1200730431001cc3104007304b9001cc1b6c007309a3001cc127c00730631001cc189c00730473001cc04a400730d9301ff400de005200378006800de086600378005800de0fea00378210800de083a00378137800de1882003780f6800de02c60037823e800de1002003784e3800de13760037831e800de0a5e00378600800de00be0037822b8014a0053000d0014c10cc005304310014c002c0053026f0014c09b400530c410014c107c0053041b0014c174c005304170014c1cdc005300090014c00a4006f024d001bc0fd4006f05c1001bc06c4006f01e9001bc1f34006f09b9001bc2c94006f0163001bc04dc006f0735001bc119c006f0339001bc08ac006f0143001bc076c006f013d001bc2194006f0a9b001bc1f0c006f0037001cc018c0073026b001cc2d3c007300390028c1bdc00a305d50028c054c00a30c430028c048c05f90039820f800e60ba600398126800e604da00398137800e60362003982e0800e607ea00398031800e608360039820b800e608620039808b800e61936006c801bc107c006f041b001bc1774006f0417001bc1cdc006f05d3001bc10c4006f00eb001bc00d4006f0121001bc04a4016900358112800d604da00358137800d6036200358218800d6001200358219800d61882003581ff800d60cb20035803f800d6010a0035811d800d606320035829a800d60e660035811f800d6006a0037820a800de0f9200378245800de0d7a00378048800de0eba00378119800de099e003780f2800de0382003780df800de12aa003783028255a005304310014c107c005305d30014c106c005304170014c1cdc005300090014c0034005304330014c002c0053026f0014c310400530b2d0014c00dc00530029001cc00e400a30b0b0028c271c00a3052f0028c0edc00a307fb0028c0ee400a30bcd0028c03f400a3012b0028c01fc00a305790028c04b407fd00398014800e6001600398006800e6083e0039820d800e6082e0039839b800e60862003982e9800e6001200398596800e6006e00398137800e604da00398620800e602c20039809b800e60e6a0039819c800e600720051856c80146035e0051802e8014600fe005181ff801460dee00518096817520073041f001cc106c00730417001cc002c00730161001cc1cd400730339001cc04dc00730029001cc003400730737001cc10c4007305d3001cc002400730b2d001cc00dc00730433001cc09bc00730c41001cc01440073026b001cc2d3c007300390049c1f3401270a110049c0edc012704670049c08ac01270093004cc048c013300990053c1e8c014f06f70053c0cbc014f05d50053c176c014f09030053c2a6c014f0c430053c2e0c014f03030053c0f8c16c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x42f0030c17fc00c3049f0030c114c00c306eb0030c1b2c00c306e90030c110400c306890030c20e400c306810030c035400c306630030c01840511006d81c2801b60736006d8256801b60952006d8370801b612ae006d852b801b612aa006d8427801b60fde04bc8028c10cc00a300370028c0e1400a3039b0028c12b400a304310028c09bc00a3026d0028c0edc00a306f10028c291c00a30ad50028c04c400a303690028c127c00a306310028c189c00a306430028c17fc00a3076b0028c02fc00a3042f0028c256c00a3095f0028c1b8400a309570028c095400a30a570028c085c00a306870028c1ebc00a307250028c22f400a307750028c03fc0a7100378137800de03da003780b1800de1002) (ReplayFast.packedGroup 2 0x28c002c00a304330028c003400a307f50028c108400a300290028c33b400a307410028c107c00a300370028c108c00a304250028c11bc00a30b110028c24c400a30ac10028c092400a304310028c107400a304190028c09b400a30c410028c35c400a300510030c12e400c301eb0030c1f3400c304670030c01b400c3))))
def a18 : List (Nat × Nat) := [(20,0x38a0f0072030015c09e048810407c030), (26,0x2e807141d80e407003341800bb047022010e080037010407c03001780b403e012), (27,0x65d0e283901c20cf058026412207e), (28,0xcba1c50700330180085038810407c030), (40,0xe283c01c80d4066030015c09e04881c4082030), (41,0xcba1c50a083c01c0080038818409e04101f00c005e01f), (47,0x1bb41e00e407003501920c005c0264102041), (54,0x1c507f83901a80cf06602f81760b704e026411a084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb910006c36ec001b03b70006c176c001b05dd0006c04d4001b01f50006c30ac001b032f0006c0cdc001b08ef0006c139c001b039b0006c01dc001b07350006c08ac001b007d003d40026086600098218800260016000983fa8002608420009820e8002604de000981368002618820009800680026048a00098004800a6049a002982e0800a60362002980f4800a60f9a0029800c800a6164a002980b1800a608ce00298115800a602860029809e800a6118a002984fb800a612360029848c800a611960029854c800a60f860029839b800a60e6a002981d0800a60eee0029831e800a6084600298367800a618f200298371800a60c4600298212800a608de00298301800a60c0200298045800a612c20029842f800a6087e0029847d800a60c3200298060800a60e6600298349800a6082a0029806c800a60f9200298232800a6168a0029821d800a611820029800a800a602aa00298478800a602ce00298204800a6070e002981248062a0013000d0004c0914001304330004c002c001307f50004c1084001300290004c006400130009001dc058400770137001dc09240077003b0024c24c400930b110024c33b4009307410024c33bc0093041f0024c18f4009302cb0024c1b6c0093006d0643400a6001600298596800a6001a00298122800a60866002983fa800a604de00298136800a607760029856c800a60702002980d7800a6077a00298010800a60f9a0029848e800a602660029848f800a60b26002981c1800a60c7e00298275800a607b2002981b8800a612aa002983e1800a60fae002980ba800a603a2002982cc800a60afa050e8004c002c00130b2d0004c0034001302450004c10cc001304310004c1fd4001304210004c1074001304190004c3104001300190004c0584001301630004c04dc001300090014c108c005304250014c11bc005300290024c1ddc0093063d0024c1804009304530024c22bc009306e30024c1b2c009306f10024c321c009304410024c2584009306cf0024c17d40093005f0024c08ac0093043f0024c0c1c0093003f0024c0144009307350024c207c009302870024c1e4c009308c50024c247c009305930024c240c009301ff0024c08040093023b0024c0a2c0093044f0024c0a44009301050024c198c0093032d0024c3104009304650024c2244009303210024c01340091005186208014606720051830780146064e0074801fc108c007f0425001fc1b2c007f05f5001fc1b3c007f00b9001fc0364007f03e9001fc05240a9900298219800a600320029809b800a602c6002980b0800a6048a00298218800a60fea00298210800a604de00298620800a6007e0029848d800a613e600298022800a608b6002982e9800a607060029848f800a60b26002982c7800a6082e002984aa800a60e6e0029839a800a6067200298014801460972005180f580146038e005183e68014608ce00518115801460fae005184818014606e2005182f18014614ba0051832b8014608ca005181188014607120051803e801460a5a0051811b80146002e0051822a8014602e60051825f8014607ba01908014c31e40053026f0014c09b4005303b70014c2e34005306f10014c2b54005306270014c277400530c5d0014c035c0053056b0014c1ad411590009800580026001a000982198002600320009809b8002602c6000980b0800260f3e0009859680026048a000982188002604de0009862080026083e0009848c80026083600098380800260ba6000981c180026082e0009848f800260b26000982c780026007e0009839b800260e6a000984aa800260eee0009851f8002600120029819c800a600520051825c8014603d60051830d80146038e005183e68014608ce00518115801460fae005184818014606e2005182ea8014614ba00518196801460462005181ca8014600a20061803a8018604d6006185a7801861226006185c18018608de00618420801860bce0a288028c1ddc00a307350028c1cdc00a3026d0028c01f400a3007f0028c14b400a305a70028c14fc00a30a310028c0cec00a300130028c19dc00a3070d0028c032c08a500298218800a6083e002982e9800a600120029801f800a60eee002983cf800a6001600298219800a60032002980b1800a6147e002980b0800a608360029820b800a60e6a00298380800a6123200298596800a6048a00298137800a61882002981db800a615c20029851c800a60d1600298237800a614a200298630800a60c2e0029864f800a60bae00298516800a60ca2002981d9800a601ae0029832e800a6019a03e88006c10cc001b04310006c002c001b07f50006c1084001b026f0006c09b4001b0c410006c0034005300290028c092400a309310028c2c4400a30ced0028c1d0400a30ac10028c12b400a3039b0028c0e1400a3041f0028c108c00a304250028c11bc00a306170028c00dc00a300510030c093400c303f50030c170400c301b10030c07a400c307cd0030c35c400c304670030c050c00c3013d0030c33ac00c307c30030c055400c308570030c23d400c301890030c062c00c309550030c099c00c3023b0030c18cc00c302610030c021400c3042f0030c17fc00c308b70030c127c00c303070030c22bc00c3044f0030c199c00c305ff0030c127c00c306230030c1bac00c304230030c109400c3026d0030c0184012700bf0049c1a240127067505894021612be0abe8030c189c00c30bfd0030c22d400c306750311401460052005183a080146083e0051821180146084a00518237801460c2e005183fa8014608420051858880146001600518498801461582005186768014604920051800680146086600518028801860c7a006183338018610020061836d801860d760061803680186026e0c868028c002c00a304330028c003400a307f50028c108400a300290028c33b400a307410028c107c00a300370028c2c4400a309310028c2b0400a304310028c09bc00a3026d0028c014400c30ad90030c06bc00c306bb0030c05ac0c4d) (ReplayFast.packedGroup 4 0xb03390002c09bc000b03690002c04c4000b02230002c1274000b0ae10002c107c000b041b0002c10cc000b04310002c09b4000b0c410002c0ffc000b007f0002c0224000b00d90002c03ec000b06a70002c0184000b00cf0002c1534000b06a50002c15bc000b056b0002c1c2c000b02530002c0324000b007b0002c176c000b003b0002c1774000b080b0002c175c000b076d0002c005c000b0a730002c1d9c000b03fb0002c0014000f00070230401ee0742007b85cb801ee09d6007b84cf801ee0466053e8030c310400c303ff0030c01fc00c302230030c2b8400c3041b0030c10c400c30b9d0030c2aa400c300290030c267c00c30ca70030c176c00c3053f0030c14f400c3048f0030c1d7c0ba90049819c8012615c20049823780126083e0049820d80126086600498218801260016004981378012604da004986208012602fe004980c0801260bba004982ed80126065e0049818d8012600ee00498040801260106004980448012600760049861d80126195600498094801260baa004982eb801260eda0049822980126154e0049831b801260c9a0770801dc31040077032f001dc01dc007700fb001dc036400770083001dc236400770029001dc02fc007700cf001dc370c0077054d001dc17440077009b001dc027410d500298197800a608de00298229800a61032002984b083072001b04170006c1cdc001b014b0006c3104001b01ed0006c058c001b09650006c149c001b))
def a19 : List (Nat × Nat) := [(2,0x197038a0e407003301900c0057826412208504001c40a004101f00c003e01d), (4,0xe283c01c80c00570278122041), (6,0x17e01c80e106a033c1980c506002bc13c099048810407c030), (20,0x1abc1c00cc0640300100071032018009e04101f00f0060029), (29,0xd5e0e4070033c1980c806002000e204f022810407c03c01800b405201f), (31,0x1c08d6065d2e907142820f006602b813c09c040018409e020), (36,0x65c0e283c01c80e006603201800b105782440e204101f00c003e01d), (40,0x50018008003081780a004d02080f803a00c), (61,0x11e06c033c1980af0548264128091044017809e04c01f008003e004), (66,0x7f83901a80d0067833418c0bb05b8238108036)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f003bc020c00ed008982ef8022605d600898237802260746005e8003c10cc000f00050003c07ac000f000b0003c04d4000f04b90003c09bc000f00090003c107c000f041b0003c0034000f04170003c1cdc000f014b0003c10c4000f026d0003c3104000f03ff0003c0204000f00830003c0364000f00fb0003c2364000f00070044c1d84011301610044c1fb4011308790044c176c011304e70044c1774011305d50044c08ac011303370044c1ab4011300e10044c039401130c1f0044c2e9c011300bf0044c033c0113054d0044c094c0c7d000782188001e04da000786208001e07fe0007807d8001e11b20007806c8001e0866000780028001e03d6000780058001e026a0007825c8001e04de000780048001e083e0007820d8001e001a0007820b8001e0e6e000783cf8001e12b2000780a58001e0e6a0007819c8001e01320007827d8001e1742000782ea8001e065a0007800380226017e00898067802260a9a008982b7802260ad60089812980226019a008982ef80226174a0089865f80226002e008982eb8022612fa008980d08022602f2008983448022617f60089829c8022604c6008985b88022604be0089817b8022609da008980f0802260372008983c282552000f041f0003c10cc000f00090003c052c000f000b0003c12e4000f01eb0003c04d4000f04fb0003c2e84000f05d50003c3104000f03ff0003c01f4000f041b0003c105c000f07350003c0ce4000f022b0003c28f4000f04310003c09b4000f00fb0003c2364000f00890003c020c000f007f0003c092c000f07370003c090c000f026f0003c001c012306bd0048c1884012300bd0048c1eb401230091004ec0d84013b04bd004ec318c013b009b004ec176c013b009d0053c029c015700ad0055c2164015706510055c06840bad00a7823a8029e10a200a7812f8029e01b600a784048029e03f205b08052c07ac014b01350052c0e8c014b015b0052c0564014b04ed0052c248c014b03d902634027604da009d846c80276083e009d820d80276147e009d865480276094e009d83b682582013703a1004dc059416f9009183d6802460456009183e1802460fae00918114802460bba0091823c8024601ca0091805480246015a00918279802460a7e0091832880246001e060c8003c107c000f04330003c052c000f04b90003c07ac000f01350003c13ec000f0ba10003c1754000f032d0003c08ac000f041b0003c105c000f07350003c0ce4000f04310003c09b4000f0c410003c0ffc000f00fb0003c2364000f00870003c01fc000f007d0003c1cdc000f022f0003c11bc000f08190003c2cfc000f04530003c2584000f0a5f0003c11cc000f00910003c176c000f0007004dc129c013705dd004dc1f5c01370225004dc026c013b06c7004ec0294013b053f004ec14f4013b0013004ec28c4013b0015004ec15b4013b0607004ec0cec0b4d009b829c8026e10a2009b812f8026e05d6009b80fc820220123041f0048c106c012304170048c2cfc01230a5f0048c1ccc012304150048c11bc012304530048c10c40123026d0048c2364012308190048c2584012304730048c10cc0123014b0048c12e4012301eb0048c04d4012304fb0048c2e84012305d50048c1cdc012309590048c09bc012303a10048c1ea4012309550048c1a1c01230ba30048c13dc0123023b0048c0594012307c30048c1f5c012302290048c0de4012305dd0048c11e40123009b0048c1b1c012300a50048c14fc0123053d0048c004c01230be10048c28c40123009103034026e083e009b82ea8026e0a72009b829b8026e0692009b81318026e0f02009b83778026e0a1a009b81768026e041e05d6804cc0ce401330431004cc09b401330c41004cc0ffc013300fb004cc23640133011d004cc042c013300d9004cc020c01330081004cc10cc013301eb004cc002c01330135004cc092c0133041b004cc105c01330235004cc08bc0133017f004cc0604013305dd004cc176c0133031b004cc0184013305df004cc30c401330007004cc02fc013300cf004cc1534013306a5004cc15bc01330253004cc110c013300cd004cc02640137009b004ec1804013b0047004ec2dd4013b00ad004ec14e4013b0537004ec097c013b00db004ec0384013b078b004ec20d4013b09d9004ec161c085d009b805f8026e0bfe009b867b8026e086a009b82168026e12c2009b82f78026e13ae042e804cc3104013300bf004cc033c0133056f004cc0334013300c9004cc0ffc013300d9004cc153401330253004cc1a9401330083004cc0184013305df004cc0cbc0133031b004cc0ce4013300fb004cc236401330081004cc106c01330417004cc175401330637004cc024c01330435004cc10b401330553004cc255401330261004cc007c01330b75004cc11240133086902174007e0cb6001f84bd8007e0ee2001f833d8007e197e001f81ac8007e003e045e8049c1874012709e1029b4018601ca08528003c0c6c000f03390003c10c4000f026d0003c3104000f03ff0003c03ec000f08d90003c042c000f00810003c01fc000f024b0003c10cc000f02350003c11bc000f08190003c2cfc000f04530003c2584000f04a70003c33dc000f0c310003c1b1c000f00a50003c0bac000f053f0003c14f4000f01f90003c154c000f00150003c1a1c000f0a710003c036c10d500058137800160016000582198001600120005820f8001608360005800680016082e0005839b8001608620005813680016076e000585708001606be0005823780016000a0007839a8001e02c2000785dc8001e1722000782ee8001e0bb60007819b8001e00760007861d8001e1226000781d18303a000b0ae10002c11bc000b026f0002c0d94000b000b0002c04c4000b041f0002c106c000b04170002c10cc000b014b0002c10c4000b026d0002c3104000b03390002c0124000b0add0002c0014000f0c3b0003c32ac000f01290003c1754000f05d70003c2e74000f0aa90003c1bdc000f00170003c329c197d) (ReplayFast.packedGroup 3 0x7350040c0ce401030c410040c1bdc010300810048c01fc0123007d0048c10c40123032d0048c1d34012304330048c052c012301eb0048c002c012301350048c13ec0123022b0048c13a40123026f0048c09b4012300890048c023c012307730048c12e40123024b0048c1e7c012309590048c08d40123022f0048c216c012307d70048c026c012302250048c176c012300a50048c017c01230a610048c11b401230091004cc07e401330553004cc202401330955004cc097c01330ba3004cc13dc0133023b004cc152c01330501004cc0ca401330317004cc2de40133001502964024617020091858a80246133e089c803bc0ce400ef0c41003bc05fc00ef0181003bc177400ef05db003bc018400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf820d8003e082e000f84ac8003e0296000f82188003e1882000f839a8003e0672000f803b8003e09f6000f81158003e1742000f82ea8003e065a000f837b8003e0e9a000f80418003e010e000f80408003e0bba000f825e8003e01ca000f81148003e06ee000f82a28003e09ee000f81918003e1026000f811d8003e001e004a8040c105c0103) (ReplayFast.packedGroup 0 0xf80058003e024a000f80948003e0112000f82198003e03d6000f809a8003e0972))))
def a20 : List (Nat × Nat) := [(2,0xcb81c507803901a80cc064030013c091038810407c030), (3,0xcb81c507803901a80cc0600278122080038810407c030), (7,0xc681c507803901c00d406603241800af04e024410207102080f806001f), (15,0x381974028207c03c01a80cc06402f01740a804f02280f8078038012008003e01d), (48,0x4b00e204d01800b405201d), (68,0xf007203801a80cc064830013208103c0180098041), (73,0x3b51abc2e00cc04001c40cc064028013c06002d), (77,0x15e0ad0548264110087)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d0025c097c009702370025c13b4009701e10025c06e4009701b70025c2554009709570025c08240a0d00398006800e604da00398620800e608620039805f800e60ea6003981ff800e601f60039846c800e601b20039803f800e6049600398211800e608660039839b800e60e6a0039863c800e614aa0039801e800e60a9a003982b7800e603f2003982a9800e60c460039812b800e6019200398066800e612aa0039824f800e60c6200398222800e60bf6003982ec800e60bfe00398343800e607f6003980e6800e6085a00398341800e6046e00398106800e6085e003984af8141a001b04310006c09b4001b0c410006c0ffc001b00fb0006c2364001b024b0006c108c001b04250006c11bc001b06270006c114c001b08190006c1b2c001b06e90006c188c001b04af0006c17fc001b09610006c2fa4001b0a5b0006c11cc001b0db30006c11d4001b06e50006c10b4001b025f0006c2e04001b02190006c0e8c001b01f90006c0f8c09b5000781db8001e026a000785088001e12b2000780a58001e02c6000784b28001e11f2000780fa8001e0be6000786158001e1656000786dd8001e09ce000780ab8001e0bda000785998001e10f20007825e8001e12ae000785b18001e039e000781bb8001e0796000785b48001e0a1a000780dc82552000b04330002c09bc000b00390002c07b4000b016302934000e0f3e000382198000e0012000380a58000e0862000380058000e04de000381368000e18820003820f8000e08360003820b8000e0e6e000380068000e000a000383bb8000e147e000380038000e09720003809a8000e03d6000380258000e04d6000380408000e024e000380088000e0ee6000380478000e01220003803f8000e0006009981be8026602c20099843c80266184e00998610802660baa0099841480266133e06b28048c106c012301350048c07ac012300770048c052c01230c410048c1e8c012306f70048c0cbc012305d50048c176c012301810048c2e8409f5001182ef8004605e200118237800460746005e8001c31040007041f0001c106c000704170001c1cdc0007079f0001c10c4000707770001c28fc0007007f0001c1c2c000700830001c01f4000707350001c049c000704330001c0024000700770001c2d3c0007026b0001c090c0007026f0001c1dcc000700cb0001c0244000705dd0001c000c002306110008c1b34002306730008c0ca4002308490008c28c4002300150008c175c002305450008c0d4c00230cab0008c32dc0023060d0008c1c340023099f0008c00440a7d009183848024604560091809d802460d9a0091833980246002a009182eb80246196e043a8040c10cc010300090040c107c0103041b0040c002c010304170040c1cdc0103026f0040c0034010300050040c001c010301350040c07ac010300770040c012c01030b4f0040c09ac0103079f0040c10c4010307770040c28fc010309590040c31040103000f0040c0bf40103007f0040c257c010306f70040c2d4c0ba90077820b801de066e0077819c801de0bba0077839a801de027e07088025c10cc009700090025c107c0097041b0025c105c009707370025c09bc0097000b0025c0034009700050025c001c009701eb0025c04d4009704b90025c1e7c009704310025c1ddc00970a3f0025c052c009707f50025c10840097026d0025c3104009703ff0025c01fc009700870025c03640097000f0025c1a940097004b003bc0df400ef0761003bc058400ef07ed003bc21e400ef05db003bc139c00ef05dd003bc175400ef0b6b003bc272400ef088d003bc305c00ef01bb003bc177c00ef0ba7003bc095400ef0c23003bc11bc00ef063f003bc19dc00ef05d7003bc185c00ef01f9003bc250c1049004b820f8012e0836004b820b8012e0e6e004b83cf8012e0862004b81378012e0016004b82198012e0012004b80068012e000a004b83bb8012e147e004b86208012e07fe004b806c8012e04da004b80038012e00fe004b80078012e0d4a004b84ac8012e0296004b839a8012e0672004b801e8012e0bbe004b839f8012e0886004b865f8012e046e004b85188012e002e004b82248012e0bae004b803b8012e0f66004b83638012e015a004b80258020616e6008182ee8020605ea008180bf82e3a00ef0677003bc177c00ef04b9003bc1ddc00ef0013003bc187c00ef05d5003bc0bcc00ef0b7b003bc067400ef0211003bc23a40f85004b86208012e0862004b81ff8012e01b2004b801e8012e0e7e004b82ef8012e0672004b80418012e00fa004b83bb8012e0866004b81368012e0d8e004b80568012e133e004b851a8012e0a9a004b858e8012e16e6004b82af8012e0c8e004b812b8012e04a6004b81788012e05ea004b81798012e04c60b6e801ec032c07f1000f80f58003e026a000f825c8003e0eee000f820d8003e082e000f839b8003e0296000f81378003e04da000f81748003e103a000f82298003e0ee6000f80478003e133e000f83598003e0a7e000f829e8003e0baa000f843c8003e16f6000f85188003e0826000f800881c32000f079f0003c10c4000f07770003c28fc000f063d0003c107c000f041b0003c105c000f04330003c002c000f026f0003c3104000f03b70003c2b84000f049d0003c28e4000f0a4d0003c2d44000f046f0003c2944000f099f0003c001c001f0c3b0007c32ac001f05d50007c175c001f032d0007c1d54001f007f04514001e04de000781b28001e0f3e000782188001e0eee0007851f8001e0016000786208001e07fe0007801e8001e0ade0007803f8001e0e6a0007812b8001e0a7a000780b08001e046e05208002c09bc000b000b0002c10cc000b00090002c107c000b041b0002c0034000b04170002c1cdc000b014b0002c0014000f04b90003c04d4000f01eb0003c001c001f01250007c04a4001f00890007c003c009707610025c0584009700d10025c1fb4009705db0025c139c009700830025c17740097031b0025c08ac009703370025c03940a89) (ReplayFast.packedGroup 4 0x398137800e6001600398219800e60012003980a5800e6000600398002800e6000e003981db800e6026a00398125800e6142200398211800e6084a00398218800e60fea00398210800e6083a0039820c800e604da00398620800e607fe0039806c800e601f60039846c800e6001a0039805f800e60ea60039801c80206009600818331802060102008f83118023e0536008f824f8023e0c62008f86b58023e0c86008f83fb8023e0bfe008f82398023e04a6008f82b78023e0a6e008f812b8023e019a008f81318023e17d6008f82168023e16de042e8040c092c0103056b0040c032c010305e50040c02a4010305650040c1c14010304790040c11d401030cb50040c094c010304590040c097c0103080903eb4012e001a004b81368012e1882004b82188012e017e004b83a98012e07fe004b807d8012e11b2004b806c8012e0496004b82118012e084a004b82198012e12b2004b863c8012e0a9a004b82b78012e04a6004b8025802060c460081824f802060c620081838e802060bfe00818239802060a720081829b8020604be008181318020617d6008184048020609da00818217802060f86008180f0802060372008180db8020612aa008184ab8020602ee0081810981432009702570025c0364009700bf0025c31040097054d0025c094c009700fb0025c23640097007f0025c155c009706810025c028c009700ad0025c1a240097061d0025c15740097053d0025c257c0097))
def a21 : List (Nat × Nat) := [(1,0x32e07141e00e406a033018009e048810407c030), (2,0x32e87141980c004c824411c085038810407c030), (3,0x7803901c20d4067833018a0af04f0264122084), (6,0x65d0e283901c00c90600264100071030010407c030), (7,0xc681c508f03c01c00cf066032415e09e04c82440e006002f013c07c020), (8,0xf007203801a80cc064830013208103c01c0098041), (28,0x38a0f007203501980c004f0270122080038810407c030), (30,0xb002000c204f026808003e01d), (37,0x197438a0f007203801a80d0064830015e099044021010007102080f806001f), (59,0x2fc034019e0af048822008203d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2570041c03340107049f0041c21dc0107031d0041c17fc0107042f0041c1154010705cb02164020618f20081821180206084a00818136802060c4e008183718012a00fb0457003ec116400fb009b03eb4012e00fe004b82378012e08a6004b832d8012e1882004b839a8012e167e004b83998012e0672004b84cf8012e082a004b865f8012e0a7e004b800a82f82007305db001cc17740073009b03eb40036008a000d8020800360086000d8122800360866000d80a5800360862000d83fa800360842000d820e800360832000d81378003604da000d862080036076e000d85708003606ca000d8585800360d42000d82da8003602c2000d812780036001a00398378800e60c4e00398025800e60072007d839b801f60cc6007d822b801f60672007d81d0801f60efa007d84a38121a007306f1001cc09bc0073026d001cc2b5400730433001cc052c007303b7001cc1a840073024f001cc10c400730c41001cc01f400730735001cc01ec007300d7001cc00e4010306b50040c17840871007d8219801f60fea007d8210801f6083a007d8137801f61882007d820b801f608ae007d822c801f6091e007d8632801f608ba007d859b8119200f70223003dc1cd400f709dd062e4012e04de004b81368012e15aa004b83788012e0c86004b81db8012e0262004b81118012e093a004b86208012e00fe004b806c8012e1ad6004b858f8012e04a6004b801c8012e0bc2004b803d8012e0872004b835a80a0a0073049f001cc17fc00730643001cc3104007303e5001cc179400730557001cc222400730281001cc0a140073028f001cc262c0869000d80a580036048a000d835080036049e000d85858003602c2000d81b2800360b6a000d8022800360082000d8021800361882000d820f800360836000d820b800360bb6000d82ee800360e6e000d839a800360742000d8247800361716000d83be80036188a000d819c800360baa000d812f800361a1a000d823280036118e000d803e8003600fe000d807d8003604c6000d83b28003616b2000d8056814ea000700090001c10cc000704310001c002c0007026f0001c09b400070c410001c000c001b04230006c1094001b046f0006c185c001b000d001cc1ddc0073063d001cc1b6c007306eb001cc1b2c007306f1001cc110400730007001cc110c0073005f001cc114c007303ff001cc1b3c00730cb9001cc036400730b75001cc15340073056f001cc222c00730667001cc094c007300c7001cc197400730449001cc17c400730825001cc17bc10d1000d8001800360846000d82128003608de000d8219800360012000d80a5800360862000d8005800360fea000d821080036083a000d81378003604da000d862080036000a000d850880036076e000d809a80036000e000d802f8003607fe000d8006800e600960039801c8020601060081806c8020601f60081839b802060ec2008180b0802060fda0081822b8020608b20081819b8370a00bf005f0040c0e8c1225) (ReplayFast.packedGroup 4 0xa10022c027c008b0c070022c1c34008b06b10022c025c0165004380068010e0c7a004383bb8010e0006004381228010e0f3e004382198010e0012004380a58010e0862004380058010e04de004381368010e076e004385708010e0de2004385268010e0262004381b28010e16a2004385858010e0d42004382378010e083e004382da8010e190a004380b08010e049e0043820d8010e082e0043839b8010e147e004384cf8010e008600458135801161876004584898011616be00458512801160746004584348011612ae004584ba80116040a071a8021c106c008704170021c1cd4008703390021c1cdc00870c410021c0104008704650021c01d4008705d50021c0cbc0087048f02ed401060e6a0041839b801060eee0041803f8010601b20041865f801060a7e0041835280106007a00418349801061462004181a0819da001b00030006c0914001b04330006c0024001b014b0006c10c4001b000b0006c1fd4001b04210006c1074001b026f0006c09b4001b0c410006c010c001b00410006c0114001b000d0040c092c010304b90040c04d4010301eb0040c001c01030b250040c13ec0103022b0040c2e84010300390040c106c0103045d0040c107c0103032d0040c108c0103007d0040c1cdc010307350040c31e4010303390040c01d4010300870040c03640103011d0040c31dc010300810041c02fc0107003d0041c217c010707a70041c2954010703e90041c188c010705fb0041c26840107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13800b8004e0cee001382eb8004e0026004580d0801160eba0045833380116015a004580848150a001f000d0007c1ddc001f079f0007c10c4001f026f0007c002c001f04330007c0024001f00430007c12e4001f00070007c106c001f04170007c1cdc001f0a3f0007c052c001f00030007c0914001f01eb0007c2c94001f07350007c04d4001f04fb0007c2e84001f05d50007c0cb4001f0d0f0007c01dc001f022b0007c09b4001f0c410007c0ba4001f081d0007c114c001f000f0022c1dcc008b04a30022c01fc008b004d0022c015c008b00b70022c267c008b05cf0022c1194008b042b0022c2d3c008b06670022c0684008b02d30022c0c74008b0b3d0022c21ec008b08550022c0d1c008b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4583088011614de004583868011609160045819280116067e05c2800bc2d04002f0b55000bc20a4002f03a3000bc1904002f0205000bc21a412ad001383ac8004e083e0013820d8004e082e0013839a8004e0e6e001386208004e08ca0013803f8004e01b20013808e8004e007a001382ef8004e0e7e001382378004e197e0013830b8004e1462) (ReplayFast.packedGroup 1 0x46024e001182378004600220015835e800560dea0015806580056002e001584cf800560d660015834280056004a001580268005601ae0015851880056002a))))))
def a22 : List (Nat × Nat) := [(1,0x7141e00e406a033018009e048810407c030), (6,0x7141e00e406a033018009e04881c408203e), (7,0x31a07141e00e406a033018009e048818008203e), (8,0x1bb0ba01c507803901c00d406603241800b604f027013208103f01f00e006102f015009e04101f00f0070037010007c03a00c), (9,0x65c07803801a80cf066030017e0af04f0270100070030817809e04502080f8078037), (28,0x2fc02bc1320910468220058028), (32,0x1abcba05540a083c019809e04e02000e006102f014009e04501f00f004000e), (33,0x7141e00e406a03301900c004f024408203e), (37,0xd5e5d00a0838013806002f013c08a04101f00dc03e004), (47,0xdda0f007203801a80c90600264102041), (61,0x1ac4cba5d00e2847813808502780f804001f), (62,0x5fa2e882bc1320910468220058028)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1772 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1772 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1772 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1772 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1772 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1772 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1772 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1772 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1772 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1772 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1772 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1772 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1772 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1772 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1772 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1772 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1772 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1772 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1772 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1772 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1772 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1772 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1772 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1772 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1772 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1772 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1772 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1772 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1772 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1772 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1772 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1772 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1772 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1772 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1772 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1772 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1772 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1772 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1772 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1772 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1772 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1772 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1772 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1772 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1772 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1772 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1772 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1772 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1772 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1772 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1772 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1772 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1772 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1772 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1772 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1772 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1772 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1772 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1772 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1772 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1772 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1772 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1772 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1772 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1772 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1772 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1772 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1772 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1772 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1772 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1772 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1772 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1772 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1772 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1772 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1772 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1772 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1772 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1772 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1772 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1772 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1772 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1772 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1772 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1772 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1772 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1772 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1772 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1772 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1772 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1772 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1772 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1772 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1772 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1772 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1772 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1772 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1772 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1772 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1772 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1772 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1772 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1772 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1772 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1772 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1772 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1772 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1772 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1772 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1772 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1772 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1772 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1772 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1772 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1772 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1772 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1772 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1772 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1772 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1772 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1772 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1772 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1772 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1772 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1772 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1772 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1772 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1772 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1772 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1772 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1772 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1772 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1772 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1772 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1772 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1772 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1772 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1772 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1772 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1772 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1772 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1772 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1772 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1772 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1772 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1772 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1772 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1772 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1772 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1772 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1772 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1772 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1772 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1772 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1772 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1772 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1772 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1772 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1772 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1772 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1772 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1772 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1772 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1772 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1772 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1772 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1772 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1772 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1772 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1772 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1772 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1772 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1772 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1772 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1772 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1772 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 14, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1772 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11278) : outRef i%2≠0 → outRef i/2<1772 ∧ newAt (outRef i/2)=i := by
  by_cases he0_88 : i<5632
  · by_cases he0_44 : i<2816
    · by_cases he0_22 : i<1408
      · by_cases he0_11 : i<704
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
          · by_cases he5_8 : i<512
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · by_cases he6_7 : i<448
                · have h := routePg6 ⟨i-384,by omega⟩
                  rw [show 384+(i-384)=i by omega] at h
                  exact h
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · by_cases he9_10 : i<640
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
                · have h := routePg10 ⟨i-640,by omega⟩
                  rw [show 640+(i-640)=i by omega] at h
                  exact h
        · by_cases he11_16 : i<1024
          · by_cases he11_13 : i<832
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · by_cases he14_15 : i<960
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
          · by_cases he16_19 : i<1216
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
            · by_cases he19_20 : i<1280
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
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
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
          · by_cases he27_30 : i<1920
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
        · by_cases he33_38 : i<2432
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
    · by_cases he44_66 : i<4224
      · by_cases he44_55 : i<3520
        · by_cases he44_49 : i<3136
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · by_cases he47_48 : i<3072
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
          · by_cases he49_52 : i<3328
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
        · by_cases he55_60 : i<3840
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
      · by_cases he66_77 : i<4928
        · by_cases he66_71 : i<4544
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
          · by_cases he71_74 : i<4736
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
        · by_cases he77_82 : i<5248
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
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
          · by_cases he82_85 : i<5440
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
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
  · by_cases he88_132 : i<8448
    · by_cases he88_110 : i<7040
      · by_cases he88_99 : i<6336
        · by_cases he88_93 : i<5952
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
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
          · by_cases he93_96 : i<6144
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
        · by_cases he99_104 : i<6656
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
              · by_cases he102_103 : i<6592
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
          · by_cases he104_107 : i<6848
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
      · by_cases he110_121 : i<7744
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
          · by_cases he115_118 : i<7552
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
            · by_cases he118_119 : i<7616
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
        · by_cases he121_126 : i<8064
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
          · by_cases he126_129 : i<8256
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
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
    · by_cases he132_154 : i<9856
      · by_cases he132_143 : i<9152
        · by_cases he132_137 : i<8768
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
          · by_cases he137_140 : i<8960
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
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
        · by_cases he143_148 : i<9472
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
          · by_cases he148_151 : i<9664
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
      · by_cases he154_165 : i<10560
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
        · by_cases he165_171 : i<10944
          · by_cases he165_168 : i<10752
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
          · by_cases he171_174 : i<11136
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
            · by_cases he174_175 : i<11200
              · have h := routePg174 ⟨i-11136,by omega⟩
                rw [show 11136+(i-11136)=i by omega] at h
                exact h
              · by_cases he175_176 : i<11264
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11278 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11278 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11278 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11278 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11278 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11278 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11278 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11278 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11278 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11278 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11278 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11278 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11278 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11278 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11278 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11278 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11278 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11278 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11278 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11278 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11278 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11278 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11278 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11278 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11278 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11278 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11278 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 44, newAt (1728+i.val)<11278 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1772) : newAt i<11278 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
