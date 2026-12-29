import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3314cd9331cd0a4d18d04340cd0228eca912a255c522d486e22288944f0aad7aa9ead6aae2aa6116845d4cf6ad5aadeaa50c6031547111bb46e421c46e2ac7aadaaa4aad6aa333e439333daaa229e420b08282f40bcc2f80bc45a9168059f07a4367111444405083550bfc2fe04dc1db else (if page < 2 then 0x6ec4f7d6eb4e5a3928e533924e58ac8cc883264c873244c943218c9323a88d723688d923808dd6e608d8aab5b951648593174dbb41745ba06b34466690022d0642b12ac32b02abe2aebab6aacdaaf2aaa3ec8fb33fd8fb55735764632d5c056f17ee3d354b35a92af7abaaad9ab32aa9 else 0x9b727b19bb27659d926cd858e73a9cde03b9a6a03980e2696927e5b88536412808a264667d9a066ad9a166b19b0ad3eb46ac8ab18ab8ab21ab85c857219819ac82ae0ab05c675ba56f65be5c56ac7eac0aabd4d853c5bc874f94134c29305748eb1eab7aad0aafeaae7181bf3717cf6c)) else (if page < 4 then 0xa51aa54aa22a5aa3268d8a8eea7ca19e86aa9ca7d39f4a7d9a7ca78f9e8278d9e7271d9c7272799165f897fe5f7a8fa9d1a82e9cb93ce99ca66e9caa6569e0a666998a70216aa5eda526971a5b69666046831a166821a0a68565cf976a5cb97967c3973a8509edd82d8fc966a5c32775 else (if page < 5 then 0x1b8c6de1b586d41b4c6d11b206c31b006bc1ae46b81a206871a1067a190863c65fa95568b1def77adddf7711dc07689d9e7629d5a7525d377449ce6727dc8971f5c6a70e1c056c85ac0642160853e54154d3530c47591713e20e5d3448c9e2a645d611a83b20c8c19aa50e945a526a53 else 0x260897c25e9c2d70a0126390976331f92e95a78a0545a561d45a161845790dd43210be27d8936249c36e0d70354084420f07ac1dc052014004f41340e081df0582b8dae1ab7d75b1cbb596165451b5468518d4615085267441d0fe43f10e24350ee93ba0ed53b14e973a24e751b94000))) else (if page < 9 then (if page < 7 then 0xadd2b73adcab71adc1dd801058a305ccca43e5a871332a9d9a6a299762d63ea5ff2a10a9a2a8ca9e2a717cd677ea3d677da29a7789c3e894933270ea0ce706a0ca67ca3de896a08666e7de21317d35f4e7cfdd9a7639d8d4d31d3f4749d2244151013439c722a60a972a59a44690dc29 else (if page < 8 then 0x18803a1be42486d701ae56c88aa5b41bbc2e515ab436dd5262e2b7e6ef50a55374006003c0b29ff890b00590b5005091e009401f278568f51ed3b749c9cd86e3dd1973f9c267095b03760dd3901b9aa276c5dbda47db77a28e8305a5ddea776ab89ae12b7cadeeb7aade2b77addab75 else 0x56904d4158823c0a2898c0a0c3df26d43e7092a099a33a20a9e92633a7ce276a4960818712533882623710ae63798be62d98c627389d2911a44e210881a2228a4e1a9a8f1de97ee6b875bd16eb616d1a55c44695a08983514c8ccc48827e720198f073b6b807cf4f1073127b888e1070)) else (if page < 11 then (if page < 10 then 0x71c569151f5aa4704d20272982ae0ab4765702dc4270543ee336c3aba709fbb7df1a200e7029c46349b2605c15529c09ba27201f586d5f8982390050a6dc6c0d020f683ddbe8a33cfcc30c498a05e558e26981f40e149cb0fa8ed43b4d74c6a458b9617054f41784180b044fc56b55a2 else 0x7046e86a4136b735989722a1ba922b80dd1e582e99eeda876a218656eec983747875424d40303108bbfae1428202ac3e573ac6f66f000a970184800f2e6e4442c14f2615d93ae218a27ea91487031baa6e94032092580d325ca2808d9ae662d1fbf7455c0d6ea14296c153b949d1b91) else (if page < 12 then 0x32d89a49c1c7312850ba8820e7797089dd775d86e0190c60c25fdaa051e527151c29d6443c0d7541c03d3414bda27589b10a8c6fb1be850815f81a606952f240d07019858c7909647509729ba627b42af62a6428722c38a5b2a8bd75fcc602a2e53873b0f79ae0510c261825041911cb else 0x1da46f8411c4faa43c8e8563ea14a62a7e550a9c3d1cf1d136e848e7a9b0258267819d7ef58e65fc0ff41cbdb9c70ec2060a6660527b9d0e067ea121cc0e015f8956945e1cf36ee8c67309c99d0be846f4fb07640cc0a135208bca05dc79f4c585a337f802c0a347404594be41c0038b)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x27154476e4c9b872895ec3f1540a5b1027f8881060615804a1f0dfa12e2dd81a879ce837b075506c499732f8dcf0ac67c4a9a827e055213637e19920fa035e23e06a2979e91e487d4d43f11d731ba4ef34ed0ee44991c0a7329b003be10bc42f4e5f3978e6097b54a076544981341c46 else (if page < 15 then 0x7b88e460f389d1269619a29456653259ba486a8fc6a1a62410dd8bdd72e1db975a0eea72ddaa172f08fa41e95de578d2c39b98c46806e20fa3910213845a230a69023a8440653f60ef24ed54696cf5e6779a2849a1228fa7f3092579a9df55b14ff384aa927629a91255e97e109460df else 0x92d5b657255dd06de1b95facc777601d7e05581ac576dc3976bc572003899140a956376d9ba34079195adfea5f7b8472517713e903eda85014c5702f3cc26030457430404902e34c740b54ba70b483cd5ac17da5b01edea1343603064471a43246e527471c6ee0c9d26d92f5329449c)) else (if page < 18 then (if page < 17 then 0x6dbde50a80a7d69f565faa78e78ca7b9d8c762ea5da7925fba7bea169f425f4a7faa5c481c703941474a587eb8ba9568f13255eeb51889879df071a1e987fc20ec7fa4318e505da0ffb9a0a84c4db26fb22714c982611e613645ac6800c533049ee56371e2233e827967899ec1a4dc44 else 0x2f70c9c0692b6e444003762dc11c11b846c1dac2986675f884b35e3d93211a159840b074365ef83a00b31b99e541b34cc693f872073d9eea7c5aa8b9b45b48a152080a8567957cbe76e7c408f723da15e6d79e51793df0a7b8ea87730e7c996e9cea62f2a57a7350665f9ea599be802f) else (if page < 19 then 0x5d2c5050bb0230053a8dd67799d85a8c94d1c6d2221c7cc5e104d59c17e110a1b9e250732c9d09d2419c74449bb9bcc3dba2b5cb68278cbb3f0db9210583e36cf99f267cd9ea67919e867d206967a67ed67b58e17b7c3f457cc2945781f175761f3c571d5e42f1dd2eadbc6ee4831c74 else 0x67fde5c2f7c2700aec26c79d5d7294c55439a0298c641070e7ef1a485c058d4a1298de773e7b609d1ce929c55ed6efcc2ea385ef824f4bba2f867ca3a81d941bbdd5c25a46ed67e472c10b5adc796a83b731cbc03bea90e11b66025a59727a0017dd5729f0b3d0dd5976091ee30891ef))) else (if page < 23 then (if page < 21 then 0x3d0e5c143dd755f299b61d4e28397a1ed11689ef6994cf9f1d44645579c9950ced5e84ec88bb1e39dac1b5ea69735117376c1cd51c8a23233cddd6701cce300ee5d226f60f86aa59838909b6524d1b711d69f3323c88f12680996085c1c30af9daa7bb0fd90f28a602e317ec30542da else (if page < 22 then 0x54fa22d0488ce055a08e257595d77bc0a4307e88299e5a3e6828517a9ba8bd9066c5be55e49c371042b96bc08d097e432f01688c01ca0b892e659d782420d127b25bc8251063408832b207671740b1bfc1ca49b40cf101b1c90e1f510a2622ed4324a6928bb1bdd75692d46ea37a0ca0 else 0x402d2d62ead6626342609553d5be63b9e5563058e06308bc339f8bbe63ad8ec30f8bb647a5f23327d9c901fa5d430f40e8570cc8405ac06730ec0e65340dcc2e7c5042e809310e241bb3d8cf6f2e9406143700f2084cfb101802120ce4a35283d083734e7bc5409fe356456005add9ba)) else (if page < 25 then (if page < 24 then 0x27a87906808bbd41e65a29eadde56e04c3f62490167c3588f97601ba7974e47573c5102f88bbb03b8d072ef0c284368dd524c8e243dc55cb7649d6a317cbdb26f89eb31992c026b8bd82ee0ce45232864529cc337021dd5320cbad3194cd44b38bcb3851480775171c5335d7c92c8402 else 0x1ec854d1f2c7990031d7d22cd1e757be7bd1e14de63739dc769d168b6b888a41f507c192ec7c056fc7782b3d0f237d805f1fa07b94d4087743c676818a07b318a86df1ed45e967ac6b218a4a273f9d3d75711485479443076e08cd24314b938c97cc387a05306807b61edd1e44835206) else (if page < 26 then 0x1f19551229449e89f22927c7df2797aa6ff9dc08bd22e078494bcdfb1e4a7be1e71f0c02aa5dd23465dc38e98fc223972837d5dbc97047eb6614e0e9eaa47d9b308e322ca75d37b87a3141878b89025c596fdb021ed21b003d40987b548be96fa28296f43d93bd95452330e371f6d7e5 else 0x2b8e60f0acc3360ac8141d8372b2c6a02b29ecc37f57232b39848972462b18b19ca2b257ef548d4161839de32b3554438d26d802ec68f672e4dd77900bd1c499c28a22287a4ae7cb554c86b7b2d9fb89fd9e7680c7dd)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x30ab61ad86b611c92b61ad86b61ad847201bc472a5ca41ae7edc7272eb9a31668d998267995e96450376690ac422cc0e562dc27d67190395ed078aa3826d31a7159453654cc385c3711bec7c8581c49d62719711db07c01c987b81c9462511ca585039800038361843868e0e0534e19 else (if page < 2 then 0x38407e45b8eb61ad8471ead84769ad86b6196429bf1bf2b61ad840b83a6cba7ad859d6ad86b41ad0eb61759d980ad849acad848b1ad859a27546b61ad85990312eb61ad86b61ad86b61ad86b61ad86b61ad8472b015ab616d20fbf22717ffad86b61ad86b61ad847220cb2b6122d0276 else 0xad86b611c7eb61ad86b61ad86b61ad86b61ad86b61ad86b6103b2b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad84729ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad859abad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b611f42b61)) else (if page < 4 then 0xad86b615ea6b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b615eaab6156e6b61ad84c53ad86b61ad86b61ad86b61ad86b612796b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else (if page < 5 then 0xad85456ad86b61ad86b61ad86b61ad86b61ad8472ead86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad84ddfad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61544eb61ad86b61ad86b61ad86b61ad86b610696b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61))) else (if page < 9 then (if page < 7 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b617d76b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else (if page < 8 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61)) else (if page < 11 then (if page < 10 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61) else (if page < 12 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else (if page < 15 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b613b8eb61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61)) else (if page < 18 then (if page < 17 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad8567fad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61) else (if page < 19 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61))) else (if page < 23 then (if page < 21 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else (if page < 22 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61)) else (if page < 25 then (if page < 24 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61) else (if page < 26 then 0xad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61 else 0x2b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61ad86b61)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4e817403e01e00ec06402a00d4e817407a01f00f007603200d4e817407a01e00ec06402a00d5d81ec07601bbb03d80ec0577603b015806fd80ec05601bfc07602b00dcd80ec03e01c00dc06402600b5b81dc06e017b701b809c02f0207102080c788104062011820310148046080c405a011820310178046080c405e02d97847e5e11196847e5a119968446d015809401b880b405600dd603b01780ae5211f94846652111d20290138026901380940139c06e02f013e701b80a404f9c05e029013de029013801f701780a404f1f08ec7c2331f088c742331d088db01d8074037d807403600bec03e01d00dc642235c06e01900bee01900b801fe01900b801e8804401a009c402200d004d1008803c013100780340133c05e011007cf00f804401f7807c02200f9e011007801e7804401e00b9a01d0088036d00e804401bd008803400bd008803401724032011004d201900880272011004801648064012007,0xaf70a930a2f09cb099c096d093e091008e3087f0850082107f207c407960768073a070c06f606e006ca06b4069e067106440616060005ea05d405a60579054b051d04ef04c20495047f04690453043d042703f903cc039f0389035b032e030202d402a70279024d021f01f101c401960168013a010d00e100b50087005a002e0000) else (if page < 2 then (0x3f81840be04fc205f02b807f0817c0ae04ffa06102e80770817409a01dc205d02a8076e816c09a01dc205d02d8076b2145f20590248067c81840b2019c20590248067081640aa019f205902b8066c815c092019c205902b8067881840a2011e205102480478814409a011c205102680478814409e011c20510278047881840a204fa204f02680469e111c205f028813e9c0ce02f014009e04a023003a9c0ce037014009e04a023003b3c0de04f007e781bc0be04fde05f027803f3c0de051027e7814409e04bda04d02280376817409a045ae04f023801f14092045002d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e004140060020008203c01c00c00418208102080c70410204101ce0820408203fc102080fc0630204101f80c7f810407e03b8203f01d807e080fc07602f8203f01d80de7612d9d84a67611f9d847676111,0xb4e0b200af20ac40a960a680a3a0a0c09de09c8099a096c093e091008e208b408860858082a07fc07ce07a0077207440716070006d2066e060a05db05ac057e054f052004f204c4049604670451043b0425040f03f903e303cd03b703a1033d02d90275021101e201b301840155012600f800ca009c006e00580042002c00160000) else (0xf105882b4153e20c105882bf041620af054f882c415e0adc105882bc15b620af05682a7ac15a0ab045f582ec15a0abbb05782b41576e0af053821f9c16e0a9053db82a414e087af054829c10f6e0af054829f841820a104cf0830414209fdb04f826c117ae0b704f825edc13e097043e782bc13e08f810388184083020790308106040f2071020c081f40c20418103e81c40830207d03c8106fe179bf8586fe141bf84eefe11fbe8506fa11f8103e81b40bbf40f607502eff03d81ac077790a0de423f7908cf903b81d40b3fc0ee05701bff03b819c06ffc0f207701bff03c81dc0af710a0dc423371088f1037813c05ffc0e206f017ff03881bc09ffc0e206f035fd03881b405be40e2069014f1034819c053e40e2069033d842836108fd8423b6108cd842230206102e8167081740b2051c205f02e81670817c09e01f,0x9ec09bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b3058405550526051004fa04e404ce04b804a2048c045d042f040103eb03d503bf039103630335030702d902c302ad02970269023b020d01df01b1018301550127011100fb00e500cf00b9008a005c002e0000))) else (if page < 4 then (0x2020ff0708306020ff0788386020ff07c83c6020ff07e8387f41f60db05dff83f41f60bbff07e83ec1b7fe0fd07d83affc1ee0e705bff83e41ee0b7ff07c83dc1cffe0ef06782bfc41de0cf057ff83c41de0afff07883bc19ffa0ed06682b7f41e20ed056f683ac19a0adf107683ac15bf20e906482a7c41d20c9054fc83c41d20a98083841a20a1ff06f833c13ffe0e106f827f841be0cf04fc041fa0e106efe83841ba0cdfd07083741abc20dd06a8337e41c20d904cf083641aa0c9f10708344193e20e10688337841a20cd064f883841a20cff1068833c193c20d10678327841a20cf066e7833419608be7067832418fca0c50428117941aa0c5022ea833418a045d5064831408b0006082f81780b80580282020c10508106020c10588107041620a1020e082f4142041c105f82c4083fe0bf057827ffc17e0b704fdf82dc15e09fff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc15ff60bb04d80efd817c0b805b82c814c096be05c02dc1640a604b00dbdc16e0a701bf883041620ad,0xc3e0c0e0bde0bae0b7e0b4f0b200af10ac20a930a640a350a0609d709a80979094a091b08ec08bd088e085f0830080007d107a207730743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f5039e036e033e030f02e002b102820253022401f501c6019701680139010a00b4005e002f0000) else (if page < 5 then (0x1fc09003f01cc021fc0f004801f80e0010fe07002400fc0600087c03801200780300043801200730300043c01c00900380180021f00ce04801e009c010f806602400f004c0087003301200600260043e019009003c0120021c00c80480180090010ce064024009c0480087e02b812007c0170043e015c09003c00b8021c00ae048018005c010f805602400f002c0087f027812007e00f00438013c09003000780219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd2069e5032f081877c0bfba05ddb02dec8167540aba2051cd026e48126fc07f62031af017d680b6ac05752029a7013d280967c03f3a01d9b00dcc80665c02f1e00f8d006c5802e240130a0058083c41c20c18083f41c20c18083f41e20c18083f41e20e1,0x971093508ec08a3085a081e07d5078c074306fa06b10668061f05d6058d054404fb04b204690420040a03f403de03c903b4039f038a03750360034b03360321030c02f702e202cd02b802a3028e02790264024f023a0225021001fb01e601d101bc01a70192017d01680153013e0129011400ff00ea00d500c00090006000300000) else (0x1cc0276c027540276c0ab5c0ab4403201500980480228012080f403be40820398203900cc101c80a6080e406fc80579012f5019e6025ec06e033ca029012e6023ac0472808fa01900aec0277009d600f005d600d005f80340171c02e0079c02e007b803c00f3802400f2803400b1401200594012005d0048016600bb003cc00bda8eafc58e07b08d5ffc0fc07801f80f8070fe07001f80e6060fe07e02d80fc07c01b7f03c016c07e03800dbf81e00ae03f01c005dfc0e005701f80c002ee005701cc0c002ef007002b80e00600177002d815c06001b00bbf81e00a803f01c0051fc0fc03f01f0047fc0e003f0180047f00e003c0180047f80b603e00d8047c00ae03000b8047fc0f004f01f80e001efc07802780f807000f70033813c060027007b8019009e030012003dc00ae04f018005c01ef005602780e002c00f7802a013c070014007bf81f809003f01f0021fc0f804801f80f0010,0xac10aad0a990a850a710a5d0a0609e509c409a309820961094e093b0927091408f408d308c008ad089a087b086908570837081707f907d807b80799077907590738071806fa06e806d706c506ad0695067d063405f805af0566051d04d40498044f040603bd03810345030902cd0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0xc685f9bf45d3bf05d1ba05a9b4c57fed20fe07e01f80f955010c0840030012fc08003f81e80ec04f01f47008a03c0100074034005be04700fe07d03080ec04001d00d5000e206102080f80780290104001f20e506c03141713a03d00f807803b015006b8a0e5066f141ca0c9e283341937e04001fc0f407602f00fb7817c0a004f826812d820bb02080eff41ea0d5fd07a8397f41f20f5ef07683afdc1de0e7e406a03301900c50427e82f415bfa0c105ee082f415bfa0bd05dde82ec15bf20b9054fc8304173820b904ce082e4153f20b905bdc82dc153820b905bfa8297d417bea0b9f5059d682a414b32095042cd823c1178a089042c582161c10bf40f2075ee073ea073f606b015fb03781af4819c04fbc0d2067e6023d6023ba05b00ddf02e816fb815c02f7c0ae017b205700bdd02a8116c815408b740b2055,0x9e009c809b0099809800968092908ea0893083c07cb0767071d06c606a30680065d060605bd058e056c054a0528050604e4049b047904570435041303f103cf03ad038b036903470325030302ee02d902c402af028d026b02490227021201fd01dc01c801b40193017201510130011c010800e700c600a500840063004200210000) else (if page < 8 then (0x1c80b405401b80880320170050012aa002800c0048c018409203800c8050023c402781040600200088030011dc0de067833418c08e027554042802800de00e806002e015c0ac0548298148030b802000e206e0358134060011bf02000fe07a038819c07c037eac70303881bc0c804fe204780bc04100f80680337004001d40e206e03280c25c06e01f00c005e023eac71707281fc0e206fbf02000fe07303700fb761abfab1c0c1c807f037819009fe00e406a03481980c8048014008ba01c5c0de04f017cc0160088024010006802800c004e407103501a4052022009002800c004aa8084027807c01e004f907883b81d80d00587203501980c805a02b0150044012e406a033019004401200500180095903901a80cc0640117202d01580a8022009002800c004af81c80b405602a004abe022009002800c00495808802400a00300128207401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801470237683800c1ac0d0e0ce02774038a83a81cc06a03371637683900c9b68d620d402a6d835783500a9ac0d0e0cc0267563a083c00e1d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e38a0ce06071418004ee202eb880b6e200dbb583f80fddac1f807ce7c717e286edd60689d5c687d1065fd0c65dcbc637cb8635c6c5fb,0xf910f220ef00e990e350ddf0dad0d300ccc0c680c1c0bc50b6e0b240ad80a8e0a760a1d09ae096f09000884083807ef0780071106c70658060e05c4057a052304f104bf048d045b042903f703ab03790347031502e302b1027f0240020e01cf01aa01870164014e0138012200fd00d800c000a80090007800600048003000180000) else (0x17004001c40dc06c02800c23c03e010007c0340160074b80dc03e01800bc05400e8800c004001100700300111802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008f106482e015a0a90444001fa0fa07a0370177c20be04f826812c08ef007783a81cc0ce0574001c20de06e03401410007083781b80d806870030014209c04c0242020fe07e03e01e00c0e805c02a414c0a40447603701a00cd0620233f01ba0da06a0330139bc0be04f826812c08eee05802bc1540a60474b00d803001680a80190007083781b80d80504001c20dc06c0340141c20de06e03601a00a08003841bc0d806802830014209e04e0260121c00a104f02701300908003fc1ec0ee06f02fa000ff07d03b81bc0bede05f028013e0960476f028013e09a04b023b7817c0a004f826811dc00d10670330190090ec05e02b41540a40464001fa0fa0760373b584001f40f607703780fdc50648217a01c0ef008003c81d00e206701bde0100079038819c0b0037be02000fa07302e00f38813602c815c082026e282dc06f6c09001b0043880b3e282ec0778004101f00f007003001780a804c0200074e817407a01f00ec05401ae283301900ae05400b80510007883b81ca0c50585000f207102080ec03e011e2010407fd00dda06a0330193811ac7c41c80d4068833c18a084b002000c2058027812404001fe283f01c00cc06401f00c19c0bf05b82bfb817c0af055029811dc00de06002f813e09c04d026012c020,0x1271121a11c3116c111510be106710100fb90f620f0b0eb40e6b0e210dd80d8f0d450cfb0cb20c680c1f0bd60b8d0b440afb0ab10a670a1d09d4098a094108f808ae0864081b07d20789074006f706ba0661063e062605cf0578052e04e404c10492047c045903cf0378032102d70280025d021e020601b0014c00f500c6007d0000))) else (if page < 11 then (if page < 10 then (0x36d83680b58d016c036c680ae01768606401235883581a805602a5fa05602a0058028e2c0e407001900c1bb023006102d00dc04001900470235784600c205a01b8080032008e204a023005802080a4032011e046af02d01580a9c08d860d502d015b811abc1ae05a02a47007802000e806803200ce284e80f403e01e00ec06e01a9d02e80fe06b01f00f0076032005c001fa0e106f036019e0cde2833410b8a0b8050026412c085e203040834101d80c005a02000e802e30079030810403a0190044b809e03e01800bc0540268e013407802000e80680297c04001f40e807103580ee3803c0100074034011002dfc0ec05e02c015c08c0168e017007602000f80740291c03e816c07602000e80523005800f8064022007e506682f015a0aa0466c03141700a004c82179c1920b705482901114005d820008203b0104600b004100e80640117a03f01f00f606a02d4a80d402e01600ac015be09e04e026c115b40ba04e026c115c4067813e000ff07e83d01b80bbc004001840bc05c028010407c03001058010006102f013c09202000cc60092038010006402c0148e01f40c2045010007400b7004001c40d806802780c23006102b80dc04001900a46006e02000c80500220078e017007802000e80500171c03d816c07802000e80523807d030808003a0140065780fc05f02d015809c01eaf01800be05a02b013803d7804001e40ec07402c00e2b007803001640ac0540245f810007f03d01d80dc03ebe02000fa07a03a01700792e03700f806002f013003ac008003081780b80580104b007803001680a804800c9400e006002901300900111e02f00f804001f00d003ae008003881b80d80680185c010007103701a00a0030,0x13a2137d13581333130e12cf1290125111eb1178111410d51096105710000f9c0f2b0ed40eb10e680e450dee0d970d400ce90c920c3b0be40b8d0b360aec0aa30a5a0a1109c7097d093308e908ad0871084e08040787072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x55408e00ec05a02b0100074034006afc09000865d07883841a204e02463406082c405c02cd620e00305f810007f033815c09e03eb802000e206e0338124060011d5e0e003f817c0a804fb802000fe071036013c060011e406402d01580a804c0240114024004aa8110027812406002000e8046aa006402200a004fc839c19e0c905b82bf58197438a04c0246ae0e281300917c04001f40e606c01e76a35781c40de064027d54009f6a35781f40e206d033554088013c09a03001000640231802c00e0040019009f4003901680ac054009002800c004b002000fe06102b81400400198e01f40b603b0100074033cf8ddb1801c0080032013004554027804401e0048e018409a03c010007402800ced46af03501980c91802c012407002000c8050023d00dda07f037819009f55005e01100780135783800c005a02b01522004f02480c0040019008803ac013c06002901000640280110067c83c41dc0d006682b4153da8d5e023880140060020008803800bc08d5e013e046af039f6a381df810007f039813c07dd80c505e02b4154085a081740aa03c01c00c8049ac40b405602a70235781fc0be054027f0235781840be054027d601b008803c01700500180091002780c00400110060022f808003e81c40d605c01df0235781e40b405900cc780bc03e01d808003e01d00b7803001000740340140088038018008d5c0e106881380997e04001fc0e605e01f6ae0e282175707140cbbb00b405602a6b106a01fc0be054027e3605b02b806c02ed5c0cc0265f805600b2fc02a0051ab819c04e,0x11ff118c1167111b10dc10b710600ffc0fb00f4c0ed00e6a0e2b0de20da30d710d270cdb0cc30c770c110bc70b540af00a990a810a3709f80994095508f108a50866081a07b6074706f106cc06750650062b061305c90580052904f704ab045f03fd03a6034f0303029f022401e5019b01760151011f00d30094006f004a00250000)) else (if page < 12 then (0x4780fe05701b808003e01a8c01600ae0370100064029ec0ee073833c1920b7054c700fa04d00e80640231802c010403a01900b4600b003700f8074033f20c90548298148088ff075833c19a0bb056dec0f807803a81900a9cfc1fc0fc03f01f39f83f81e007e03874107802400e0010ba409e048007802174813009000c0043b501a80cc064009da707e03200f8048aaa0fe05701f805d5541fc0a803f00a3a083c015c0700177e83e81e20e1066f03011d0417407f03901780a803c01d80dc04402000f8068024004c004001c40dc06c028010407c03c01c00c23010801c00a004001d00c80580200060025f02580bb04001f40e203b01800b40374105d82000fa06c026810407601d00cf403601a00ca04401e00e006402400a4001fc0b804101b80c004001d00d00525011805b81a006e03001480800320088002080f807002d00e80680280118e016c09a02000e80680280118f017807c03b010007c03a00e9701c40d603e01d80c005e00ee406a03300b404a012005001b901a80cc0290128048014006b802000e206e0280124082029b002000fe06102c013c09202080030816009a03c00e80500230007083781b00cd0628282f008003e81e40ae03700cee02800f806002f013008002200e00444009e04901800bc040019008c001c20c105e02e01600af04feb1030817c0a804fa081a40ca03c01c00c802918030815407002000c8023811abc38817e04001fc0dc05e02a00fa000f907b03d01c00df06a02e0131d58e061c40bf02000fe071032017a3803b016808003a019005df810007f038819c0bc03e01bfe83d01d60dc06682ef5883c00e1da8d5e14103501980b405601e00e006402d00cf1028208003f81c406002f00bf101fe0fd07c8380139ac40d40660326b103f817c0a801feae6b1d62023d62013a0038018008003201600a004401c008e201fc0fa020c6c5d105702a006e027,0x15bf1568151114bb1471142713dd1394134b130112c212831244120511c611871148110910ca108b104f10370f780eee0e630de50d670ceb0c6e0bf00b800b1c0ab80a5409f20990092c08c80865080e07b7073b06d70673063405dd058605060495042203cb0367031e02f9025f01fb01b1017f01400128011000f8007c004c0000) else (0x5800c205c02b813c03201180030817809203800c80500236004001840b805802780823c06102780f804001f00d003bfc1f20f107703781ae0bed5c1c5028813c023ab838a17004001c40dc06c02780c35707141abac0cba1c50660322000f1072834018a0b0c680c105f80d805dab838a055d5c1c5088013c05e02900f8064023ac0cba1c5032eb032e87140e2051027eb032e87140a204f008eae0e2839620050018007402200e0044600b00490148080032014d6065d0e2801758197438a085ba05b02b808203fc6c0b6057010407e03bc004001fc0ec06e02f010407c03c01c0082000c205e02680f003a019008eb032e87140c2051027eb032e87140ab1802c00e004001900a001f000b004101f00c003a0190047f83f41820be05c02c0141410368194078038019005358071410a065d5c1c5002eb032e87141ab1802c012408201d00c804758858010006102a013c0920450100077a01c08d5e17e04001fc0dc06402f015007c03bb802000e206e0328114061280328114070030014809bb51abc0fe07103781935783f80e206f032013f0010006102f013c09204101e00bc0337808c02dc100079034016006e02000cf0235784600c205a01b807c032014aa805002780ec06001d00c8044013f40a004d018008003a014008803bab1c0c38814104001f40cc030016f0235784600c205a01b80a4032011aa812801c00c00520260120044015c08d5e118030816806e01d00c805adc10007f035810407603701800bf000e804101f00c806002400e80678812c08e00c005a02000e80178814104001f409a02000e80465c07103380f806e03001780aaaa044009e045018008002200fbe047010007d02d80ec04001dc802c014009402400a00300130008203e018007403201600444009e049018007c032011b801fc0e206502080bc04b6004001840aa05000e80663807d026808003a014008c7009a03b010007403200b,0x160715b0154d14f61492143c13fd138a1365132612dc129d1278120511d31187113b111610bf1068103610040fc80f7c0ef20e8f0e430e110dba0d570d010caa0c780c530c210bca0b4a0ab00a590a0209b6096a08ed086f07fc0789071a06a7063405c1054e04de046e040a03a6034202dc0278021601b3015c010500ae00570000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x8003081780b605001d808003a014d601c505702700c205d02400bb8a0ff07c813a3804d01d808003e01d00a6af07001a80cc0640306362e882b8150041018f1028004101e00c0041da8d5e07203881b40cc02dbf02000fe07a03c813c07c0379400dc05e0290120044011bc0b7050027c13408ed621c403e81e00c0020be02000fa0710328170079550220050018008002e0110040013581974aa81c5060020008203801800740238a0b805802a414c0858e013407602000e8068033c0c1e0070e204001fe0fd06f035f8181c80d406603265c09d02e80e603e01e007c03bab8aa81c5088013c06002000c8046aa011403a011006801a3004901b808003e01900a4e817403e01e00ec04601a8e015408a03b010007c03b1104001e40e20490100064011c405f82bf58197438a0e5d6065d2aa071422004f018008002200894046016e03701800a40400190088017880fa05f02f011e08be20504100079030815407803801000770017e06102a81063805c020808003a0140064e817403e01e00ec06400d005ff03e41ea0c0008dd208e02781380900308154076010e202fc13fc407f82ff1b17441dc0cf05f02a813e02e01475638181bc0c804f017d000f206102080f80780300106b108083040fc070ba009000855507f02780fc01eaaa0fc05601f00595541c009e030007aaa838015006001476a2d381680ac054aaa0fe07001f80c15541fc0cc03f0132e8027803d740b4e022ba45a90115a904f008803d748b4e09e011007ae8027804401ee106a830413f7e815809002080c405fac40e710027813406002000e804401d780b803e01d808003e01d00a003b7607140b4056,0x130c129c1236120611af1163111710cd107410100fb90f700f240ecd0e5a0dcd0d840d2d0d080cbe0c7f0c190ba60b5a0b030aac0a5509f109ce099c091c089e085407d6079a074306df06a30630060d05ea0577052b04c704880463042403e503a60367032802e902aa02850260023b020901ca01980169011d010500a100320000) else (if page < 15 then (0xde06782ec16e0a004f8212f807d03a01c409a04100ec400a0041014806402200ce201fc0f206502080800291802f815c06e02000c8053880fd076037015a09b04671026c07f03380e005e016f605b82bc13e08701b6af07001e40b405900ceaf07f01840be054027fe833415a0aa05202338814002080f0060020ff07e83ec1f20f105bf7030416e0af054823a3803b00e806402200b8e01840b603b00e8067a083c01c007003073f07f03e00fc078aaa0f807801e00e15541e009e038007aaa83c01c007003055507f03200fc048d5e0e00398182020f90788047b587101fc0fc0105f80560240082031c680ae04801040637809402000f206701b80c0053c407882b4153c40bc04601000790340184040019e10648280132096043ed82f814009f04b023bf41f40e506e0334179ac438808102080835885801f008003081780a002000ee5f0e2810630061024810403a01900465f0e28240082020ed45550e28356e8026006e02200b8028009f80f9078030408203001055507e02780f801eaaa0fe05601f80595541c00ae03000bb5815541fc0ce03f013abc13e08f04267827c11e0848003fc1fa0f506782f816f0007f83901a80cf05f02dffc1f20ee07203781a80c105f6682b411a086afc5550096782bc11e0848a04302135885f810007f03701900bc05401f00de800c004001fc08203b01c0083781b60b7050027c11c08bfd07c83441920c5060eb10bf035010007f03c81b80c805e02a00fbfc1f40f9077037817d7004001c40d604f02680c31a04001fe0ee06f02d813c09c04c024009e03e01dd802800e006002000c805002200e0045e02e81600ae056829011808a,0x131412be1267121011b91162110b10b4106b101f0fd30f8a0f400ef70eae0e640e1a0ddb0d9c0d5d0d1e0cdf0ca00c6e0c3e0bff0bc00b810b1d0aed0a7c0a3309ea09a1096208ef08ca08730834080207a90753071406d50696064a061b05ec0595053e04db04ac04870458043603b6035202fc02b3022601dd018600df00630000) else (0x19701740ae04f027013009001e00c004000c00463605b02b812004101b00c71b02b812007102080c71b02b815809002080c6aa04700b604501e008003a01900a004400dca0c505e02c015a08cbf02000fe07603881ac07c03bbc02000fe07902a80dc033da8dda0f003876a35783c00e11c01d808003e01d0088016aa071025011801c00c005202000c802800d7e015009002080c72e87141ca055ed61c407881f00f17e09702ec16e08003f81b807c03b01b80c005e00e9d02e80b405602a00f807803b00d00480140060026102f015c07c038010007c03401900a6af0b003f810006102c014009e0450105c0100071032813c08a030ed610007703901bc0d405f01f80f1fc0f003801840be054027eaf0b003f81800bf04001840b005002781040412e067814409e03e01800bc04dda8e826afe2c6b032e87141c9a80cf05d82dc14009f0424700b804d01d808003a019008da82aa8240024010eac703358197438a17004001c40dc04f01800b758955023c08402a013c07c037010007c00997438a10007f83f41f20f106782a4098048aa805e01f00e003e01900a004401c00a00275638184b80e206401f00ec06e030017803b811abcaa81c408e04600c203c01480740338008003c815c08203e01e00dc040019aa805001e00e006001f00e8064022004eac70309701c40c803b01b80c005e00ebc046016e08003c816006e02501000677014007c03b01780b404001d008803a000b804101f00f006001d00d00678a14105b01e40ae04101d80dc03380080034010407603701780a4011ac0cba1c502f00ec06e01f00e8066000fa07103701a007002d0148023000a004101f00f00520190088032fc08003f81e40bc05b01d80defc08003f81c40b604f01f00eefc08003f81c40ae04f01f00dfb81bc0be05802bc14009f0424001fe0fd07703901bc0be05bd001d80c003a01900880380175008003c81240600290100066800c005a01d00d006402200e8003fc1fa0ee07203781a80befe07c838419e0c50608278133c40bf04b810007f03380c005fc4060010403e01d00c80478a0fe07803800de060027de010007903b01d00c20198e01f40c202000e80680297003c81c40dc05002080a63806102a80f004001d00d4400a0041016807402200e,0x19f1195718fe18b2186617d91790172c16d516a31671161a158d154e151c14dd1438139313171297124011cd117710dd1079105410150fbf0f5b0f1c0e820df50d680cdb0c4e0bc10b440ac40a4409c6094a08da086907f90786071606a6064205de057a051704b3045103ee038c032802c50261020a01b3015c010500ae00570000))) else (if page < 18 then (if page < 17 then (0x3b81a80cf066832415e09f02778839017c0af0548238109fe0e106f8353fc1de0e4057f883bc1c80afe106f835013fc20df06a033fb41cc0cd056f883bc1c80cfeae072ed47410397f83c41de0e4ff06f835019ffe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea0730392fd17443880af01600a38814104001c40ca06101c00c0028011e203fc1d60bc057826b8814107c83d81e80300148080032011e200cfb41cff880ff07e83d81c3fa0fa07a03b01c20bced45a703081680b2019e203fc19e0a004f8212aa83801820b1038018005dbb0027fa0fa07a037019a0bc056c7007802d0100074034019008cb0078030016808c03a0119700f806002f011807c0232e038813c07c02f01180463c05b02780f807602000f80465004901c00c0052023d5e0e003e81740ac05400ee362e882bc14e04101ceb10e2050018004101f00e0041e20e505c02c01520a68003fc1f40e106b82f816f8d8ba21c407880b8059c407882bc1537004001fc0e206502800bc023c406002000fe07102f010405fd40e106803341920b705682a41118d038802e01600a23c03e01d808003e01d00b003b57033813c011007dd00e2030013c09c04c0240083ac42f012807c03800e203801800a404c019e2030010007902c010404e02000cff835019e0b7050027c109978c6c0ba057027808203fde06782f816e09f04d022810974017c0a004b023807601d00dc400a0030016808003a0110046ed07c03c01c0081020f3f07e03e01e0081020e5e05d02d812003300870232e87140b4056,0x122a11c711711142111310e410b510861057102810100feb0fbc0f8d0f5e0f2f0f000ed10ea20e800e5e0e120d940d4a0ccc0cb60c9e0c610c180bcc0b820b290b110abb0a570a0009a9095208ee08a4084b07ff0799075006f906ad067d061905b50545050604a2046303fd037002ff02a9025001ed0187012300d7008b003f0000) else (0x1ac423806102c80ec03a019d5e5d02aa83800f205900cd5408801c40c203000e806402200a00376a3579740aabcf8047da8aaa06a033019004400a00300138817e04001fc0f207103580fbab1c0caa812e05702100c804f01f00ec06002f00261026810406002000e805002200ec204901c00c0032014008803ae807c03b01800bc05a02000e8068023e40c204101f00f006002000e8064011aa0c104f82600c0041d706282e0140099042eae0e285c010007103701ac0a004101800a7fc1a80c1050027c13208e0427c83941c20c506082e0133dac1fc0f805b01b80c205e01d80dc04d8d8bf20d4057828013e08e04380dad4024009e02f009003c00997438a085032f0837c18209fc105d02dc14009f04e025811c08aaa804f00f803c009ac4ba45550480043c41c80be05b82c015e08e0427141c00d5048014409e010e284e807c03c01d80c805401ae203781ae0cf057827c135c40c204d01d80c005202000e80640237e41fc0ae03881bc0c9dc0d4068033c17c0a004f82139019e0be05802bc15a084e203fc1fa0f1fd07c839015e0ad054d5407203781a80d0067831415e0840277141fe0f907203781a80c105bf503241700b70548298148088ed45550e283681addac2000ff07e83e81f20ee06f02b7f41f20f106a034019e0c50580213880f105782b6000f107703501a00c505802a4109c407c83c4180011e203e41c20c0008f2033c1600af0568298117dc0e406f03501a00cf064823809ddc0e406082f815e0ad0470213b81c80c105f02bc15208e04272033c1820be05782a4109a80cf05f02dc14009f0427101fa0f9078eed0e203f81f207e03e0183fc1f20e406f03501820afe406782f815e0aa053027f819740aaa06a0330193ab9a1c2fc0ce04001fc07dc407e83e41c3c20dd06b0337880f907081f4041c0c2fc17c03f81f40e205e01f00ef880ff07c83878810007882bc153e007203801680ac054009002800c004,0x163515dc1583150314d114b9144613e2133b12cc126a11ed1171112810df10520fef0f990f190ea60e4d0e1b0dec0d7c0d3d0cfe0c9b0c440be00b890b0d0ac10a5e0a0809d8098f090f08ab084808090796072606f606850648060b05b5054504e2047f042903d303a3034a02f4029e025201f901c9019a015d00ea00ba007d0000)) else (if page < 19 then (0x2f008003c81cc0b0038d5e11e070015009e03e01d808003e01d007554022805c014009ba0555003c4008a030010004401c0058003f41f20f1068833418a0bce7e0fc0780304102041dda0ff07e83901c00de06a02f81780b804081078185f810007f03901b80c805e01f00ec06fc50a0047808203e01e00e004001f009d540e2050404001d00d00640238d8ba21c405800b8051c409400c005a0290100074032011bf01c40bc04a012008003c81c4052019e046af0e204700c205c02b008003a00ce0617004001fc0f207203881a80c80500185d2060828412001e00c0042aa008fb51554120010e203b81bc0d0067831811dd041fc0e003f0182e8047013c09c02680ec0400148003fc1f80f807883901bc0d606602f816c0b00566b00e28330190005cba1c506603200cb978bf20ba05701780b804f010007c03a014d6065d0e2833c1820be05782a63803c010007402600c8003fc1fa0ee06f02f8177c507803801980c803801839418a0b805802a41119701740a804001e808203e01e00c806002000d5f8054027013009003c818408203e01e00c0041c507f83f41c204eba009c04c02000b804101f00c004000c8002e010407c038018008003a01400671410204ee7e0fe07e03e0102041ed60fc07c0204083bb41fc0fc0700204083bb41fc0f00700204083bb41fc0f80700204083dac1fc0f80408107e01c00d406402e014009904a02235883e01c0081020c001fa0f1072033c19a0b0e7e0fe07c03c0102041cb80ba04f010407fdc0de06082c015e0a004f8212000f2061028013407802000e8064019c502700c6e802d813809801f00e006e032013008002c008c105702400820318003c41c80e106a03141820b005782b41097e81580a80480104063c80e106a034419e0c50425fa05402400e2041018df80608240082031d621c40bf05f023808003c81c00b602000e80675881e40e206a034eb12e815563c03e017808003e013008dfa2e887101e202c0147102fc08003f81e40ba05b,0x16e6169c160f15d015ab155414f014a4140a137d12ff1299124d11dc115c10dc104f0ff60fde0fac0f550f160eb00e0b0dcc0d8d0d000c9a0c500bf90ba20b590abf0a2509e8096808eb08c8087c083d07f107a50759071a06aa066b061405c80589052604a9048603ec03b0032502d90283023701f8015e011f00fa00a300570000) else (0xff07203501820b7057827c11c041f1072030417c0b705782381091803081440920450208074033840a004d01e00c004001d00a00440117e02200ac04e02400a00300100022fd1744b500ac0540270100050022810407c0300100048022008e506403141820b00548260120084e7e0ef06782bc0fc070e283fc1fa0e5070035018209ced60ff07803941a80c506082700f00410187283141700b0054829b5707141980c8c1057821407f74023009c04c00e0052016008f141aa085cba0cc06403140aa045ff07b839017c0bb05b82bc11c037c1057821408203f8003fc1dc0e406f035017c0b7cbc0ba05b027808203fed60ff07703901bc0d406082f80fc07ce283fc1f60f807883901a80c105f02dc15f74013809802800e006002d0100058022008d5e5d02bf15540d40660325fc0fe06702f01600ae04f00b4001fa0f907882e4150041018eb103f81bc0c804fbc046010007903b012408a02000cc001fa0f4073037018a0bcfd07203841a80cf06283041400848e017007802000e804eaa044418a05502280f007002000e80663805b025810403a019ff07c83901c20d406082befd030413c09002080c403dd58d5e073e200b4026011e821c403e01e00e4070e205c026c080038819c0a003e01c00c00271c01e00b404001d0098047fc1dc0d406082f815e0a004f82100838409204101800b403a019008cb00d803b01800bc05a00cff067030413004e0264001fe0fc07c039017c0b005782381090007f83b81bc0d405f02ec16fac43880ff03e01835887102f008003e81e407802000e8066e803fc1fa0e406a030415e01e8003fc1f40f807383781ac0bea0813408a041018008003a014008803bc41c20c105f02f01700af0506362fc84001fe0f907703901a80c105f00dbb59ac42f00ff07d03c41dc0e406a030417c0b704001140820388003f41f20f107703401617e04001fc0d605e02780f80777e8ba20c103881040630007883901c20d4062830415e0a904271427407f02d80f807803b01b807f58197438a0fe07803380dfda8e7e0f00385fa2e8830408202c01450010004101f00f006002000cdf80608104058028,0x1888181817b5175116d516621594152414d8147413e7139e136c133d12d712b4126811f811bc1158110c108c10010f740f1b0eb70e530e140da30d4c0cdc0c920c120bc80b720b190af40ac40a7809ed0996091908b7086008170799073506f60676061005ac052e04cb043e0370031902b5026901eb017a012100ef00a3003f0000)))) else (if page < 23 then (if page < 21 then (0x1c5cd606870e283f41e20e406a021010206403081500a004101d807c03a004e046d93581a1c38a10007e83e41e20e4030817403babc23c0e002a013c08203b00f807401d55438a0fe07803900fc070ba055509d02e80f403e01e00ee040fe041d5c5540e2830009e04101f00f006002000c80478a0e5066030415e0ad04e0242000fd07883841920c5060827e000f907a03c41d00e40660314132084e045540e283040c004f01c00c0040011007c001e20e4068030415e09f0427883a81c80b705802a4149c4036019408202f0168083b518d8aa81c40a083c41c209f04e00e006002000c80471b15503880f8078827013009003c010407c0200086362e887101e209002080c71b1744aa81c409704a023811807880f8070030014808003a01900a5540e204a023003801800a40400190056340e20240082031bf455507c02b00f002cc6c0ae0540240082031008f100b804101800b404001d008f6b358197438a10007e83e41de0c103e01e2e915541c00900300043b51ac0aaa1c5072eaf2e815541c0060c6c5d10e204b81e204f01f00c0050026ba055507e03e00f8078ed45d02aa83800c155018005802080f807603001000740320118003fc1f00ee07203781a80ba05b02c015e09f04771028208003f81d80d601aed61c407a03840fc07cae81c80d406603201680ac054e205f827408003f81d80d603e00d71027410903f81f00c005d02a013004401d0068018009c407f83c419e0af04fcb023804d022810406002d015008003a014dd05d027013608ae28138093e20e407083781a80cf066032018209e048022810c04e020f141820b705782a411ddc0e4070835019e0cd047013a3004901c0080032013e2827c09d4104001e40e20490100064023c80e106f03701b00d40678314182084d5c1c5038814402397438a0e003881440234104001c40dc0500248114070030010006402955028203e01d80e006002f016808003a01900a71426c04101d80dc05e019003d540a080ec06002d015008003a006ba011806f035017c0a004f826011c08401c0080011dac1be0d406082e00f8078ee072030417c0af054827c1090107c83040820300105d208e027013009001e00800340100065f808c02a013809804800e002d1c076034019a0ca02080f004001d00d00672e87142fc0ef072038019e08003801b807c03bb804a023008003881b809204502080c005202000cca00ca04501c00c0052008,0x1bc51ad01a2919a9195018ea18c8182e17ca176616e8165b15f715a1154a149613ef139612bb123b11fc11b0115710f31066101a0fdb0f9c0f1c0ed00e910e040d5f0d080cbc0c580be70b350aeb0a600a240a01094308f90896084c082907c50748070906bd0625058b052704b4040d03b40351030702870221019600fc00570000) else (if page < 22 then (0x76b0e205f81e20c004001fc0dc05e02080c3880e106a028013e08eeac70332f18d8bf2554097035019e0b7050027c10806402780c000997038a13a05d02d80f403e01e006b5785c01e00e004001b80d40660300114061ac01980c8028813c023c5078839415e0a804f0240082031e2833815009f0480104063dc0e406082bc15a09f04276b0e204d81fc0f801f009802d100388184060027010004400fc40bc8104040011e203fc1fa0e1056f0835416e0a004c825b9c1b00d00678324152088bc04a01000790388160070030014809b9418a0b705802bc153ac4180080030814009e04101f00e003a019cba1c5066032000bc5066032012004f00f803ee007903881b80d604f02680c38814103e81e40c20380100074029b0c1be0cf04f81f80b4056e202000f207102080c00520200045d02aa83b41c00ad03e0180099c40568204082011e204001fe0e4067827efc1740250118054026007003701800980400110055f82e807101c20a804f810402200a002710082031008d540e205040b602000e8064023c40a0838418007902080c004602000e8068033abcba05550e205040f20410100074036019dda1c407c03c01ca0b70408106e015e0ad05482981119e0cd06482ec15a0a904f82268208003881940a003c01c00c8060014ff06782f815e0aa053027f941920b805b82a414c088ed61c407e03c40f0020c681c40a00240082020ba055408c0270130038010005802200aa0833c100071030814009e04d02280c0040011f907b03d01b00c9054eaf0b003f810006102e014009e0450107101f20cc04801840a3c08d5e5540e2047023006101000740320118003e81840bc05001e008003a01a00a5fa2e8955038814105781c407002c0100064015dac38817e0ae03f81f006002e81500980410105540e205041bc09f04700e004001d00c804757871027407f02b015004601dc685d02aa8710258118060027013009002080bbf81c20cf050827c11fc08d5e17c0bc04702300c005b82000fa07902080f807603701900c004001d00cdf80540260120009e106d03641930007e83b01c20de06e03401920bb8c01e40920380100064028011ed61c40bc03f41c208003c81d00d00388003e41e80c9054826757071428204f01f00c005e02000e804802397438a0f0040818408203b00f8076d80ec06102b80f8070037019007c03a01a,0x1b031a761a2c195118de185118051794173d16e71681161d15e015a3155a15041486143d13b01371131a12b6124511ec117b111510d8108e0fe70f670f370ed10e390dac0d460cfd0c9a0c1c0bc60b700b240ad80a5809c0097708f708ad082007a30709066f05e2057c04e2049903970358032902b8025401d4018a00fd008a0000) else (0xcba5d00e285041c009e04e01800a804f01f00f004197438a17007002000e206002780c0053974bf21c505d02d813004f02080f807001f00e80671a035015e0a004f823810e036cb80d406782e814008402080fe000fe070835418a0c10507c83941c00d4064031418209802080c38a0fe07803901740af047010407e031cb80ba05b010407ffe0e405f02dc1600af0470213f81e00e005d01c00c004101ff141fc0e505d027808203ffe07002e813c06002080ff811abc2c008003081500a004f0100074033740aa812c094047023009c04c018408203f01800b805a02900f6b10b002000c2050027811407602000e80672f17e41740ae02080ff2e02e815c04101fe5d0e285801e00e004001c009e02000ceb032e87142820cf04001c40c204f01e00e006002000e8066fc07141fe0cf057827c11c03101600a3fc1c80cf05b82c015e084aa814102f013c08a03e01e008003e01d00d6ed0e283c01c00cf057827c102041c6855406002e816c04a02080f807603000e806401c0048003fc1f20ee07203781a80af04fe5d0e285801e0080038018409e02000cd5408f02100c204f01f00ec04001f00c80137687141e00e006002b815a0a904081c00c2041018f0235781840b40590228066380c0040818408a04101f00c003a019002f142820b6039015008203e01d80dc04401d00d8064014004e046b032e87142c0080030814009e02000cd5406002000dc04f02080f806002f00e8064009c507803800de06002780bf5784781c005402780f807602f010007c03bac423806102280f8076038010007c03a019d6211e08e018408a03e01d808003e01d00747009a03b010007c03a019d5c1c508e046007803801000740320138e00f005602000e806401755038a11c030813407802000e805000d97438a078030817c09c01fcba1c5070017c09e01fcba1c505d02d813004f02080f807603801b807c03a019bf45d12aa04a02300ac05400e006002000c8050014004bf45d10e284b02500ac05400f0070030011e5d2aa071423c08502780f804001f00e80130016c04101f00ec06e03000e806400ffc0f406e02f010407c03c01c00c0041550230038014808003e01900a00280098004101f00c004e01d00c801efc955038a0c005b016808203e01d80c005e01d00c802a6c0b601f00e006e02300b6b032e871428203c01c008003a01a00c805a080872e87141e20d10678183fc1f20f1072035019e0b7057eaf2e885e025c12807002b815008003c81c40c004101f00ec06e030cf06282e016e0af05682a410dac4cba1c50b8021410007903881b809e030ff06f033c15e0a004f8210063fe0f106a02f81760b7050027c076037ed61c40788240102041,0x1ecc1e251da51cfe1c981c321bdb1b5e1ae01aa11a3e19db1984192e18a117d3174616fa16bb163b157a14fa14a4141713a412f0127f11ff117210cb10720fe70f280e9b0e010daa0d1d0c900c030bac0b2c0ad50a5509fc09b008fc084807bb072e06b1063505b50552049e044703ba03a6035a02f7021c01b9012c00c9004c0000))) else (if page < 25 then (if page < 24 then (0x6af0e205f825c0e004001fc0f206002080ec06002f00a6342e807102820f101e00ec070030017008003a01191020f6b3a09abc38814107c03c41c00c004001e40ac04f01f00e004001d00cf6b0e204041e20e10104001c20d5068031414009eff078839418a0c105802bf2e87142000f907a035416e07ecba1c5067032009dc08dda65d0e285801c00800278080033abc2fc0e407002000fe07d03201800a804f01f6af32e871428210107c03c41c00d406402b813807802780f80410007883501a00cf06282c0152084d6217e06a02000fe07903201780a804f01f7f83c41c80d406082f816e09fe405a02b015006c01e00b804800de20e406082dc15e08e04265d0e283d01e20c105681840ba04800edfa2e883c41c80c1057827c11c08402080c757974023c0e004f02600c005402780f804402000e803b2e955038a0e00660320100079027810403a019aa81c50a081e40c204d01e00e004001d00ce5d2aa071426c0fe05b01e407c03b01c00dc03a01b0025d02aa84d81bc0b6050027c11c03e01c00dc037abccba5d02aa87142820e006002000780380100074033abcba057e2aa84601c007901c00800332e02780f806002f011e5d2aa071423c08502780f804001f00ee5d0e285040780380100074032013aa812c09404001e20ee06802c007803801800b405201dcba1c507f017c09e01fe201c4082031ba0555039f3f0e203f41e00e105781f80f8070d5e1c407001e40e205a02080c005a019d6211c07001580a803b00e80678817c096047010007d038818406002d0100074029da8d5e1c404001fc0e204101800bc029abc3880e003c81c40b404101800bc033c0c28207903881a80c804101b80c0053c407c03c01c009f03c81c40ca05a02a010406002f00c8053b587101c20d005002000fa07902080c003a019a082dc10007902a80f0070037019008003a019e2050410007d03c81ac07c01aed46af0e202000fe06402080c005fc407f83f41ca0e105bdf810007f03c81c40b603e01d80dc05fc40a082000f207102480800335f03901a80cc06402d01580a9dac3880e507081f80f9c08d5e1c40a082000f205a02080678814102d810403e01d00ceaf0e2038010007903881840b404101800bc0333a035816c07c03c01d80bc03555038808003c81c40d406602d01580a804101800a78814102b810404c01d00cf1028208003e815404001ded46362e8850416e0ae05402000f207101f00ec06e030017f6b0e203901c20cf03f01f3ab1c0c2820ff07703901bc0be05b82000fa0790388198078038ba21c40a083e01e00e407082040e2041017eaf2e815541e00708003f41f20e406a03341700b705482678a14101f00f007602a010007403400c,0x1eef1e3b1d941d7f1c971c4b1bf41b9e1b381af91a7919df191118a0181317b0174116eb166b15de152a14901403134f12b512011181113710b710440f900f440f140eef0e7c0dfc0d960cf10c710bf10b710ab20a180980091c08a9085f07e1077d071906cd065a060305690505045e040703b002ef029601c8013b00fc007e0000) else (0x76b35797e0aaa0fd06002000f6071030813c09804502080f805801d008cb80e204f01f00c005e026007678300100061028013c09a04101f00c003a011d5e55508f04701c009e030013c08a03e01d808003a011ed66af2fc07142020fd078838018008003d81c80c204101f00ec06001d008802800c004ed455507801c3b59abccba1c507e83c4180080030010407c03c01d80c402397038a0ff05d027c08203f01880b0051c507e83e41e20d505c01040630007f83901bc0d405b82bf811abcaa81c50a0820008203e01d80c003e01d008c7017408002f816c08203e01d80c003e01dd625540a0813c08a03e01e00ec04001f00ef6b07883901a80c104f81f80f9c507003540c004c0244001fe0fd07883901a80be05c02dc15e036cba1c5067030409c04cbf055408803041380500278114082030008eb032e955038a110027810406001d008eae2aa0714220080027810407c0380180074023fa0f1070830417c0b80578267811abcaa81c50a0830013c08002080f807603801800740239701e20cf05d027c08203f018eb00e2818409c03e00f0074023c402080ec03a018d5e1c40bc04d810007d03c81680a8041011eaf2aa87102820fc07002000f207103000ec07002000eeaf0e2050410007d03c81980c803e011004c014004d621c407c02000e20600208074023c404001d408203b01680740237e8ba25550e205f82e013a07e8380100079038818008203001700b3b597e8ba21c40bc05042000fe07c03c418009004001a80c003e01800bc058011d5e1c40b004d80c205c02d0150082023e203f41f20e606c033c19a0c905782b6aa871010007f038818408203b0178074021abcaaa1c407f01c40c204101d80b805a01d008dd12aa87101f0070030810407601d0085d22aa83c01200700086af0e203f81f0070030810407602f0168074023abc3880fe07e03e410007102080bc028010dda1c40700204083cfcaa81c407c81c00c00410086af0e203f01c0079038818008203b00e80435884780c205401f00ec04001f00e805bb59c08d5e17e0bc05801fc0fd06002f0100079030815007c03b01c00dc0412c06482e016e0a905302200e206b01d80c005bda8ba21c40380104063c0c38817e0bc04b810007f03c81c407c03801800bf1b174438802e01600a25807103580ec06002d0065d02aa83f81f007e03c5800e206102f0170082011ba05550e203c010007003081680a004101e004bb51740aaa1c404001c40c205a02080f005fbb4c685d02aa87101fc0fd07a03c00e004101d80bc03babcba05550e201e00c205a02080f0077abc38814103c81840b4050020808c03bc407e83341920ad0548230111740aaa005aa81c402080ec05e02d00e8046e8155438812c01e00c005a01d008e360e203c405c02c0145f80e203c4058028bf41c407882bc058028,0x203b1f531eef1e581da41c881c561b951b151ab11a5a19b31928189b183517eb1760171416871607156d150a144913e3137d134012b311ff115810e510810fa60ea40e240da60d190c7f0bff0bb30b190a8c0a4d09e7095a08da07e5074d0701065a060e05b7056b0514047a03ed033902b9023901d501b0014a00d7008b004c0000)) else (if page < 26 then (0xed45f90e2830415c04f02080f807603000e80478a10007f83f01f20f1072038418209902080c3b51abcbf0110070030413804f0228104060011cba1c50880380182060027810406001d008803b8a0d505c02a01400990484001fa0f9078838019c0c506082bc1210007e83c41dc0e406a03141820ad0424001fa0f907883901a80c506082bc109ac0cba1c508003f41e20e1067030413f0007c83c419e0c505c02c0153ac0cba1c508003fc1e20cf05802b758197438a10007f83c419e0af02080c402397438a0fe078830010204101880472e071418004f02080f8076038018007c03a011e284001fa0e507002f0139740afc55509d04702000fd07602e807c03c01d808003bbb038a14102780f806002f0100074023c508003fc1fa0ee06f02dc15fda8d5e5d22aa847813c05402780f807602000e8046000f106a034019e0c505782a4109fc09e03f013c02200f0024001fe0ee07203781a80b704ff3f07f03f018008102080478a0ff07e83c419e0b704ff6b35818d8bf21c50be05e01fe0f106082f81700b705802bc10007d01c00778a0f1072830415e09c04801f807fac0cba6362e887142580c105f02dc15e084038813807803001700472e87142f00f106082f81700b705782000fc04e02080e358850410007d03c81a008a03b01c008003b97438a0f106082e016c0af054827c0f1ac0cba1c5078830415e0a904fdfa2e884b01dc0e406082c015e09f047021008201d008eb032e87141e20c105781380836004001f40c2058028008003bc506783241820b705802bf8a0c105b82bc13e099f1067831416e0b005782b4153c507803800a204f008f141e20cf05782b013e04101b00c4023ac0cba1c506782f81600af056eaf2e815542380e003e80f004402000ef02358197438a160070020009e02000e8047811abc23c05402780f807602000f807401d7402820b6027811407c03c01d80e006e030016808003a011d6065d0e283c419e0c805782b415208ee283c419e0b705782b413fe20cf06282dc15e0a904feb032e87141e20b705682a411604c97044019e04f02080f807602f0168074023e20b705682a815208caa813a078839019e0cd05d02b415208401f00f007603700e8013ab1c0caa812e032013c07c03b01800bc01c004e283f41e20c105b82bc13e09c0425fa2e88304082031008f141820b705782a413fc507e83c419e0b005782b415209c04867831416e0b005782a413f74438a0c105f02dc15e08003881340820280088033b51abcba455504f007b2e87141e00d506081e0082030cba5d12aa87142e00e006082f815e08e04001c40c004f026810402397438a14107f0304100071030815009e041018007776955438a1410700278100071030013408203e01d8074023dace066362fc85f817e0af04f82000e406e032017807c03b,0x20201f861eee1e541dba1d631ce51c671be91b691b051a921a05199218f818a117ed176d1709166215f1159b153714de1487139213211246119211051085101f0f6b0f050ea10e4a0e000d9d0d530cd50c6f0bef0b620ad50a140994093d08e7087407e907a006d2063805c7057b053104b3045d03b6036a03040229018200c10000) else (0x3581abccba5fa2e887141fc0f8078038419c0c1050024010007803701900bc054027810407c03c01d80c005002400e8042fd17442800f107203841a80c506082bc10808002080f8079ac01c008002080ec03a018e284e81fe0f1072035019c0c105c02d81600af01f00f0076037019006bb81c00b702a013c08203b01c807c03a018d6065d0e285f82c00fe078838019c0c1057820009e03e01d808003e01d0076b02e887142800c1057820009c04101f00f358027c10004101d8074031c5060826408203f01d804358050410004101f00ec03a018e106a030415e09f04c821358197438a17e0b0038010007f03c813c07c03b01000772f17441e20e406082e816c0af050027c138084040010407c038c002080ec03a018ba21c50a003c41800b7057827c10004101e4001fe0e406f035019e0ba05b02c015e09fe285801c00d504001840bc04f024010403a010d621c50b0021410006102a013c08201d0086b032e87141f00e006782bc13e081020d041c004f02080f807601f00e80631b17e41c80cf05802bc10804101f80efb59abc1fc0f0070030010007103201500a004f02080f806174438a17007203801800be047021010007103001040700300177022d405040a804f022810407c01f00e8068021dac1f20f107703901bc0d4057827c0fd5c04101d8074031daccba1c5078038419c0c105001e0082030d620f807002000a004f022810407c03000eeb032e83f41f20e405802b415374825c0e00570240108064030013c07c03b01800bc020004ed46b00e2838019c0ae02781040760300086ed07c03901c00d406082e013e081020eb032e87141e20e106f0304133dac1f20f1072035018209f03f76a09702400c804f01f00ec06002f0080012080ec03a018008eed078038018a0c105c02bc138081020f142000ff07c83c41c00ce06082bc13e090e284001e20e4070035419c0c1057827c1210007e83e41aa0c5060c001fe0fd07203841a80c1057f141f20f0070835019c0c10500104061ab8ba01c5088027813804f02080c0052011de06a030415e09f04c8212000ff07e83e41c80de06a03141820be04201078a10007f83e01e20e106a830415e0990486ed07e03e01c0081020f142000ff07883801a80c1057827c132041cba1c507f83f41e20e006082bc13c08102080ec03a011,0x1a8218fe183d17e416fe1674157f14f21499144213dc138612d2120411c8113b10b010180f8b0f0b0e9a0e1a0d590c8b0bf10b710b350aa80a1b09b508f4086707e70781071b068e065305d3054804bd0473040f0391030402ae0216018b013f00b40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1713 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11150 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x180000000000000000000200000000000000000000000040000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000004101000200004002000000010001000101004010401080025801011020010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11151 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11151 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11151 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11151 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11151 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11151 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11151 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11151 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11151 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11151 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11151 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11151 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11151 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11151 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11151 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11151 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11151 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11151 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11151 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11151 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11151 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11151 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11151 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11151 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11151 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11151 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 49, refAt (1664+i.val)<11151 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1713) : refAt i<11151 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11151, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1713) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11151, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1713
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d0354c09f40d53040d0354c14bc0d5305770354c0b440d5305a90354c0cac0d5305ff0354c346c0d530bfb0354c1ce40d5303850354c0e040d53037d0354c17940d530d510354c1cec0d53036d0354c0e540d530bf30354c07940d5301910354c091c0d5306a90415c1a9c1057037b0415c0dfc105703830415c0e1c1057038b0415c095c10570b110415c108c10570b6d0415c084410570a7b0415c043c105701350415c18e410570d410415c265c105709d504ca41cee0e72073b81c281cee0702073b81be81cee17f6073b846781cee0d4e073b81bd81cee06fe073b81c181cee1622073b810481cee1a7e073b808782c820bff0d4702ffc34bc0bff017d02ffc2fec0bff0c4f02ffc1ce40bff038502ffc0e040bff037d02ffc346c0bff05e502ffc0cfc0bff06a702ffc0dec0bff02eb02ffc0bb40bff082f02ffc0f040bff03bb02ffc20ac0bff087706ac40db604fa036d82bb80db605a2036d82d480db60656036d801580db605ce036d862780db60e72036d81c280db60702036d81be80db61a36036d85fd80db6119e036d82f280db61a8e036d86a880db6083a036d817980db61622036d805180db606da05ff8210817fe100605ff82ff81cee010a073b84c581cee0a4e073b809782a020bff002b02ffc095c0bff05ff039dc1f0c0e770527039dc0dbc0e77008304c541c4e0b160713820681c4e04b20713812b81c4e0352071380d381c4e129e0713856d81c4e07be071383e181c4e0286071281b6c09f406db057701b6c0b4406db05a901b6c0cac06db021b01b6c351c06db0d2f01b6c05f406db0c4f01b6c096406db0bfb01b6c0db40e770adf057940db604fa036d82bb80db605a2036d82d480db60656036d801580db61a8e036d869780db602fa036d820680db60a5e036d85fd80db61a36036d835380db606f6036d81bf80db60706036d81c380db60716036d862780db60e72036d81c280db60702036d812c80db604ae036d858880db610ee036d85ef80db60422036d853d80db60072036d808780db6027e036d831c80db606da073b86a081cee0726073b810181cee19e2073b867981cee0e7608dd848982376046208aa8195c351c06570d2f0195c05f4065702e70195c313c065702570195c09640657027d0195c15dc065702d10195c096c06570d1b0195c2fec065707390195c0e14065703810195c0df4065705e50195c35440657033f0195c1a9c0657037b0195c0dfc065703830195c1074065702f30195c086406570b110195c257c065705e70195c32e4065704210195c0bac065700a30195c2bc406570cc50195c0934065703270195c352406570bf3044e40c9e04b20327821780c9e13c60327819580c9e064e0928844ec1034113b052f044ec0e54113b023f044ec20ac113b09cb044ec087c11b902e7813e80b9e0aee02e7816880b9e189e02e7868d80b9e17f602e7839c80b9e070a02e781c080b9e06fa02e782f280b9e1a8e02e786a880b9e1a5e02e7835380b9e06f602e781bf80b9e070602e7812b80b9e162202e7808880b9e1a7602e784af80b9e0bce02e7817480b9e1a7e02e782d480b9e0c7202e78173822760e4a089d86a0822760b2e089d847082276131e0c848174c03d405d30303033d40b9e17f602e7868d80b9e189e02e786a380b9e1a5e02e7839c80b9e070a02e781c080b9e06fa02e782f280b9e04fa02e782bb80b9e05a202e786a880b9e1a7602e782f380b9e197202e7821080b9e05d602e784af80b9e028e02e7808880b9e081a02e7829780b9e0d0e02e7835380b9e083a02e7812b80b9e043202e7858880b9e1a7e02e782d480b9e0c7202e7839280b9e1a9202e786a080b9e11c202e7811f80b9e072a02e784e5825ba05a30c4f0168c1ce405a303850168c0e0405a3037d0168c346c05a30bfb0168c09f405a308cf0168c179405a30d470168c354405a3033f0168c34bc05a306a70168c0dec05a3037f0168c0e0c05a302590168c0bcc05a30b110168c289405a3091b0168c179c05a302cd0168c028c05a306ab0168c0ba405a302eb0168c0bb405a3082f0168c2cac05a303c10168c0eec05a3018b0168c05ec05a30a2b0168c1b8405a30adf0168c227405a302110168c317c05a300f7034140b36005602cd812b80b36015202cd805580b360d9a02cd81b780b36166a02cd861480b36058e02cd81fe80b36059a02d1816882e0204fb0c4f013ec346c04fb0bfb013ec1ce404fb0385013ec0e0404fb037d013ec179404fb0d47013ec354404fb0d2f013ec1a9c04fb037b013ec0dfc04fb0383013ec0e1c04fb038b013ec096404fb02f3013ec2c4404fb063d013ec1b1c04fb0657013ec192c04fb0d4f013ec354c04fb05e7013ec00ac04fb0d55013ec357404fb0d5f013ec09f405cf01910173c26f405cf01ff0173c21e405cf087b0173c344405cf0c6d0173c10fc05cf04210173c093c05cf02eb0173c138c05cf00a30173c021405cf02290173c263c05cf09a70173c1b7405cf02110655409f605e6027d8627809f604b2027d839c809f6070a027d81c0809f617f6027d868d809f60d4e027d8697809f61a8e027d81be809f60bca027d86a8809f606f6027d81bf809f60706027d831e809f60d8e027d832b809f61a9e027d86ae809f61abe027d812b809f61aaa027d812d809f61aa6027d82f3809f60c96027d8332809f60cb2027d81c3809f60716027d8588809f61786027d84c4809f605ce027d84c7809f6186a027d836e809f60bd2027d813e8358607aa0d61831b8358602860caa8173c313c05cf0d470173c095c05cf02590173c0bcc05cf0bfb0173c346c05cf06a70173c34bc05cf07390173c0e1405cf03810173c0df405cf05e50173c354405cf0d4f0173c355405cf025b0173c0dec05cf037f0173c0e0c05cf063d0173c1b1c05cf06570173c357405cf0d5f0173c262405cf0d530173c179c05cf0bc30173c058c05cf064b0173c199405cf03870173c0e2c05cf0b110173c028c05cf0d0f0173c0b9c1ac302f106b0c0bb41ac1) (ReplayFast.packedGroup 4 0x2de04fa00b782bb802de05a200b78206802de0a5e00b785fd802de189e00b7839c802de070a00b781c0802de06fa00b7868d802de0bca00b786a3802de067e00b78697802de0d4e00b781bd802de06fe00b781c1802de04ae00b7810c802de162200b7805b803fe046600ff83f2803fe05d200ff843b803fe021a00ff8366803fe0d6a00ff84af803fe065600ff811d803fe01fe036d868580db61a620326805bc351c016f0d2f005bc05f4016f0c4f005bc095c016f0259005bc09f4016f0577005bc0b44016f025b005bc1034016f052f005bc1ce4016f0385005bc0e04016f037d005bc346c016f0bfb005bc233c016f05e5005bc3544016f033f005bc1074016f02f3005bc2c44016f05a9005bc0cac016f002b005bc17fc016f073b005bc0db4016f0395005bc2fcc016f06a9005bc1084016f0803005bc02dc0c7307c3031cc02140c73010f031cc356c0c73063906a0402de189e00b7820e802de17f600b7839c802de1a3600b78354802de100600b78210802de04b200b786a3802de1a5e00b780be802de04fa00b78206802de0a5e00b782bb802de05a200b782d4802de065600b782ff802de070a00b781c0802de06fa00b782f2802de1aa200b7839d802de06da00b781ca802de17e600b78015802de04ae00b7812d802de067e00b78179802de162200b781b7802de016e082b8041820ae021a082b86a08356a0d530c4f0354c09640d530d470354c34bc0d53))
def a0 : List (Nat × Nat) := [(91,0x3c41c008002080ec03a018), (318,0xd6008002080ec03a018), (358,0x1ac4aa81c50a0818407c03c01d808003e01d), (360,0x2000c204e02080ec03a018), (371,0x5041c008002080ec03a018), (372,0xb002000c2055027811404001d), (403,0x7141f00e005c0280132085), (905,0x3589974aa81c5072035410808003f81780a804f01f00dc04001f), (1102,0xd620fe07c03c41ca0b805b02c015206102f013c076037)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bf0044c06f40cdd008786a38021e189e0087812b8021e04b20087805b8021e126e0087812d8021e04aa008785fd8021e0e72008781c28021e0702008781be8021e1a36008782f28021e067e008786978021e0d4e008781bd8021e06fe008781c18021e070e008781c58021e07c20087810c8021e1a320087804380226081a008982bb80226124e008982978022602a20089867a80e4a010f0d470043c34bc010f02190043c313c010f02590043c2fec010f07390043c0e14010f03810043c0df4010f0d1b0043c1794010f033f0043c1a9c010f037b0043c0dfc010f03830043c0e1c010f038b0043c0f84010f00b70043c3464010f017d0043c095c010f09370043c096c010f009b0043c0264010f02550043c3544010f041d0043c0bcc010f0b110043c18f4010f06c70043c195c010f06590043c192c010f08770043c02e4010f0d030043c0644010f05e70043c00ac010f0d3b0043c04a4010f04210043c200c010f0d5b0043c0214010f00870044c0224028b096d00a2c25f4028b021100a2c2344028b089f00a2c2284028b07c700a2c2c8c0d250129812c804a606fe012981c1804a6070e012981c5804a607c20129831e804a60d8e0129832b804a60172012980c8804a610ee0129812a804a60e72012981c2804a60846012984cb804a618c20d04805cc095401730931005cc33c4125900b78627802de1a3600b785fd802de0e7200b781c2802de070200b781be802de0bca00b786a3802de1aa200b78697802de0d4e00b781bd802de06fe00b781c1802de04b200b7812b802de05e600b78588802de04fa00b78206802de0b1600b78467802de0a5e00b7805b802e602c600b980bd802e604b600b9805c804a60b2e012984c7804a61a5a01298178804a6014601298093804a618ce012983ec804a60bce012981f6804a6160e02b2805cc05ec01730d47005cc2fec01730c4f005cc1ce401730385005cc0e040173037d005cc346c017305e5005cc02dc01730163005cc09f40173040d005cc14bc017308cf005cc35440173033f005cc34bc017306a7005cc0dec0173037f005cc0e0c0173041d005cc096401730257005cc0bcc0173017d005cc081c017301d5005cc0824017304dd005cc10bc017309e3005cc06b4017308d7005cc136c017304c1005cc2394017309e1005cc21dc01730213005cc08d4017301c3005cc13dc017303a1005cc0bc4017300b90094c0e54025301910094c19140253087b0094c2664025309db0094c0d2412a500b98285802e6025200b985f2802e6028a00b980a5802e6099600b984e7802e6092a00b9805c809a60b1e02698172809a609c203fc80eac351c03ab00b700eac081c03ab0d2f00eac05f403ab017b00eac2fec03ab0c4f00eac1ce403ab038500eac0e0403ab037d00eac346c03ab05e500eac058c03ab027d00eac233c03ab0d5100eac0cfc03ab06a700eac096403ab025700eac0bcc03ab0b1100eac09a403ab019100eac2fcc03ab099900eac0ccc03ab02b300eac179c03ab0c6700eac357c03ab01a900eac341c03ab0cf700eac075414d902b383458353204d30d470134c02dc04d302070134c05ec04d30bfb0134c313c04d307390134c0e1404d303810134c0df404d30d1b0134c179404d301630134c09f404d3040d0134c14bc04d308cf0134c354404d3033f0134c34bc04d306a70134c0dec04d3037f0134c0e0c04d302590134c095c04d302f30134c2c4404d303950134c2dd404d30d4d0134c179c04d30c670134c2f0c04d30d5f0134c08fc04d303650134c0d8c04d308df0134c1f9404d30ad90134c0e8404d305c10134c050c17c9017b86a3805ee17f6017b8627805ee0e72017b81c2805ee0702017b81be805ee1a36017b82f2805ee016e017b80b1805ee04fa017b8206805ee0a5e017b8467805ee0d0e017b82c4805ee0b0e017b86a8805ee067e017b8697805ee0d4e017b81bd805ee06fe017b81c1805ee083a017b812c805ee04ae017b8179805ee1622017b8512805ee1236017b82f3805ee0056017b80bd809a60b2e02698168809a6072a02698163809a605e202698051809a6015202698055809a6028e02698366809a606de026982c6809a60baa0269828c809a6078202698159809a604260269826d809a20567040d0159c0acc05cf058b0173c08fc05cf01ab0173c0f940e1502d1813e80b46189e02d1868d80b461a5e02d186a380b4617f602d1839c80b46070a02d181c080b4606fa02d182f280b461aa202d1846780b46016e02d180b180b4602f602d182cb80b46123602d1820680b460a5e02d1812b80b4605e602d1858880b46127a02d1837d80b46072602d181d080b46064202d1817880b46014602d180a080b46198e02d1826782422058f01630163c0964058f0d2d0163c1e44074102698015809a602c602698297809a604b20269812b809a6015202698055809a60282026980a3809a606de02698242809a60a3202698443809a6042602698163809a6072602698572809a606e6026984e2809a60e860bee80bdc28bc02f7091b00bdc289402f70bfb00bdc1a9c02f7037b00bdc0dfc02f7038300bdc1ce402f7038500bdc0e0402f7025900bdc05f402f7020700bdc15ec02f7066d00bdc2fd402f700ff00bdc0c8c02f7032500bdc137402f7042f00bdc09a402f708730516403fe02fa00ff8103803fe0cda00ff843b803fe05e600ff86af803fe115600ff848a803fe015a00ff8057803fe077600ff81de803fe05da0bc4805bc09f4016f0c4f005bc346c016f0bfb005bc1ce4016f0385005bc0e04016f037d005bc1794016f0d47005bc3544016f033f005bc34bc016f06a7005bc0dec016f037f005bc0e0c016f0259005bc095c016f02f3005bc2c44016f0577005bc0b44016f02e7005bc02dc01ff0597007fc034c01ff098f007fc0dac01ff00a3007fc1aac01ff0d2b007fc0eec01ff02eb007fc20bc01ff0c89007fc283401ff072f007fc05ec01ff03c1007fc27ac01ff06e1007fc0d5401ff0b83007fc2a1c069d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d81bd8013606fe004d81c180136070e004d81c58013607c2004d82a7801360c7a004d836380136009a005984b9801661a1e005986888248a009b0c4f0026c1ce4009b03850026c0e04009b037d0026c346c009b0bfb0026c1794009b0d2f0026c351c009b00870026c1a9c009b037b0026c0dfc009b03830026c195c009b02b30026c179c009b064b0026c1964009b06c70026c18f4009b00b70026c026c009b00990026c24dc009b0a750026c0954009b0d510026c0e1c009b038b0026c0964009b02f30026c2c44009b017d0026c3484009b098d0026c2454009b08770026c21ec009b03bb0026c0ef4009b03950026c14bc009b095b0026c0f54009b0cab0026c013400b300590044c2f140113) (ReplayFast.packedGroup 2 0x2cc29d400b30395002cc064400b3009b002cc095400b3033f002cc096400b3017d002cc315c00b30bf3002cc33f41265004d86a38013617f6004d8627801360e72004d81c2801360702004d81be801361a36004d82f280136010e004d80b18013604ae004d812c80136016e004d849b8013604b6004d804d8013604aa004d8697801360d4e))))
def a1 : List (Nat × Nat) := [(38,0x6b002080ec03a018), (44,0x76b0e283c41c20c10578264102041), (67,0xe002080ec03a018), (91,0x8002080ec03a018), (92,0x37683f81e20e4070035018a0c10578210102041), (127,0x2fd1744aa80f107083501a00c506082bc10808002080f806001d), (148,0x1ac0bf21c507883801820b805b82bc102041), (355,0x3b5997438a0fe078038418209e04c81e0082030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8785fd8021e048e0087804380226115a0089841280226122600898044806b60d4e01ad81dd806b614ba01ad84ad806b6149e01ad861b806b6049a01ad844c82ac201130bfb0044c0e04011308ad0044c2094011309130044c089c011300af0044c02b4011300a70044c02a40113004d0044c0bbc011302f30044c2c44011308a90044c052c011303830044c0e1c0113038b0044c0514011303a10044c0224035b017b00d6c301c035b08fd00d6c13b41801017b81c0805ee104e017b84b380eea0297037f00a5c0dec17f90145829780516072e014581f0805160772014583b08051615460145831080516077608f88043c2c44010f039b0043c12f4010f01370043c02a4010f03970043c0e34010f03890043c0e14010f03810043c0134010f02d70043c0bbc010f0bfb0043c021c028b06a700a2c0dec028b0a5f00a2c0dfc028b03bf00a2c0e0c028b038700a2c0e2c028b014500a5c052c02f708bd00bdc0e4c02f70ab100bdc154402f705b100bdc2e3c02f70ad5029f4052e1622014b81cd8052e097a014b80a38052e026e014b80888052e0162014b82088052e109e014b81cc8052e072e014b80268052e05ae014b81778052e05e6014b83a78052e072a014b81288052e068e014b830d8052e0f1e014b83f18052e1756014b85ff8052e01d6014b83bc8052e0132014b84bf81b62028b0bfb00a2c1a9c028b037b00a2c0dfc028b038300a2c0e1c028b038b00a2c0f84028b00a700a2c02a4028b041100a2c0134028b02d700a2c0bbc028b02f300a2c2c44028b052f00a2c256c028b03b900a2c1eec028b0a1904814021e1622008781cd8021e097a008780a08021e026e008780578021e015a008780538021e0152008782088021e109e008781cc8021e072e0087810c8021e17f6008780268021e042a0087822e8021e071a008781c48021e070a008781c08021e06fa008781778021e05e6008785628021e0f1a008783b18021e11520087801d8021e0706008781c38021e07160087804380516028a014b845e8052e0296017b81d0805ee0726017b83dc805ee1526017b85fc810b2029706b100a5c0f840297039b00a5c0e640297039700a5c14bc0297017b00a5c2a8c0771014585888051607360145825e80516014e0145805680516015e0145805480516009a014583b1805160076014581c180516070e014581c58051611520145856280516028e0145809b8051602220145820880516072e0145816b8051605de014580a28052e0e9e014b81ca8052e0742014b81a38052e0fe2014b82b88052e0ef2014b805b80262028b03e100a2c0134028b0b1100a2c14bc028b014b00a2c2a8c0771008785888021e07360087825e8021e014e008780568021e015e008780548021e009a008783b18021e0076008781c18021e070e008781c58021e1152008781cb8021e05ae008782508021e0f1a008782088021e109e008781cc8021e0432008785fd8021e042a0087822e8021e071a008781c48021e070a008781c08021e06fa008781778021e05e6008781db8021e028a008783588021e117a00878043806b607ea01ad80bd806b6074201ad81c9806b60f7201ad85d5806b60aa201ad856a814fa02f703e100bdc0ac402f702d700bdc14bc02f70c8b00bdc0ee402f70b0300bdc1d8402f704a302744021e009a008783c68021e014e008780548021e0432008785fd8021e042a0087822e8021e05ae008781778021e1622008784228021e010e017b81d0805ee0726017b8044805ee15aa06a080a2c2c44028b039b00a2c12f4028b00a700a2c02b4028b00af00a2c02a4028b004d00a2c1d8c028b003b00a2c0e0c028b038700a2c0e2c028b08a900a2c0e5c028b02d700a2c1284028b0ac500a2c051c028b013700a2c0444028b00b500a2c02c4028b041100a2c0e64028b038d00a2c0e24028b038500a2c0bbc028b02f300a2c051402f7020900bdc0fd402f7014b00bdc1d3c02f7039500bdc0e8402f7034700bdc1fc402f7077900bdc1ee402f7012b00bdc026402f70a9900bdc058c02f7037b00bdc0efc02f7061b00bdc1e3c02f70bff00bdc1b6402f7031d03c44058e042a0163847e8058e0e6205f680a5c0f840297024700a5c0e5c0297038100a5c01340297052f00a5c23e4029703b900a5c0dec0297076100a5c0efc0297062100a5c30cc1205003b8562800ee072e003b8026800ee05de003b810a800ee05e6003b8588800ee06fe003b827d800ee06f6003b80a5800ee180e003b8282800ee1806003b83a3800ee00760ac880a5c2b140297004d00a5c0bbc02970b1100a5c296c02970c09060140516115201458026805160f1a01458562805161622014581cd80516097a014580a380516026e0145808880516016a0145805380516015201458208805160732014581cb805160432014585fd80516042a0145822e80516071a014581c480516070a014581c08051606fa0145816b8051605de01458179805160716014581db80516010e014583a780516072a014581d080516068e014583f8805160ef2014583dc805161532014580448051601320145805b805160476014583bf805160d1e014583508051606ee01458075805160aae0718805bc0e5c016f012b005bc2c44016f039b005bc12f4016f0147005bc04dc016f00a7005bc1044016f0399005bc2bfc016f0513005bc1e8c016f035f005bc0c64016f076f005bc1b64016f031503154026607c20099861380ee201130ac50044c10440113004d0044c2c4401130a430044c2b0c0edd008781f08021e0562008781cd8021e0732008781cb8021e05ae008782978021e0772008783b08021e0946008785518021e09d2008783e58322a009b0bfb0026c313c009b02570026c0964009b07390026c0e14009b03810026c0df4009b0d1b0026c1a9c009b05e50026c0dec009b037f0026c0e0c009b0d2f0026c351c009b00b70026c24dc009b009b0026c096c009b00870026c058c009b004d0044c10340113052f0044c0164011305970044c054c1a59) (ReplayFast.packedGroup 3 0x21500e1c1174038702f300e1c02240387038b00e1c0e1c0387038300e1c0dfc038704fb00e1c0dec038701ad00e1c31d403870a4500e1c1d84182901ad85fd806b6009a01ad810a806b6043201ad840b806b60d6601ad8054806b60ec601ad8562806b6014e01ad8208806b6073601ad81cc806b6072e01ad8177806b605e601ad8588806b612d601ad8556806b600ea01ad8109806b600d601ad8405806b60422041a8044c14bc011302d70044c0f84011307ed0044c0ee4011307610044c037c011304a30044c181409d5008785888021e07360087825e8021e0162008780568021e014e008780548021e0822008781c68021e0712008781c28021e0702008781be8021e009a0087816b8021e05de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d581cb80756014e01d5816b80756094201d58054807560ec601d5856280756014a01d582088075605de01d5852180756158601d582b48075607fa01d5823980756001601d580138075608d601d5835d80756060201d58082814fa03870b1100e1c0e6c038704bd00e1c0444038700a700e1c02a40387039700e1c086403870bfb00e1c01340387) (ReplayFast.packedGroup 0 0x1d58026807561622))))
def a2 : List (Nat × Nat) := [(29,0x31a071025812808c03c415c04101d807402200a), (38,0x2080ec03a018), (67,0x6b00e203c41c00c0040010407601d), (68,0xed46af0b004702300f007002000760370100074032011), (76,0x1dace046af0bf05e02c00fe07e83801800bc04001e40a803e01d80e006e020), (91,0x3b59c0cd5e1c4078838018008003f81e40c805e02080ec060019), (162,0x76a35797e838811c08c038015003b0100074032011), (165,0x31a07102820f101e00ec070030017008003a011), (177,0x6af2e815542300e003c810406e02200e8064014004), (189,0x31b174438812807882a006002e0100074032011), (214,0x1740aa81c40a0830014004101d80bc03a011), (225,0x1da83880f0070030015c08002080ec03a011), (234,0xd5e5540e205041c00c002080ec03a011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3c80b4c2b1402d300eb00b4c2eec02d304ed042b4006e158a001b80438006e1622001b81cd8006e097a001b805a8006e015e001b80548006e0822001b810c8006e17f6001b80268006e042a001b822e8006e05ae001b81798006e0386001b81598006e0716001b81c38006e0706001b81bf8006e09f6001b81bd8006e035a001b86038006e0a0a001b80b48006e0eae001b81688006e0742001b81728006e05ce001b800d80bae05fa02eb801780bae093a02eb838c80bae06ce02eb81bb80bae05b606948173c02c405cf02190173c0bec05cf0b8f0173c1c6405cf03930173c0ddc05cf05910173c1a5405cf03950173c047c07cd001b810c8006e17f6001b80268006e042a001b822e8006e1622001b81cd8006e097a001b80d68006e177e001b84368006e1816001b81cb8006e014e001b816b8006e0942001b80548006e0ec6001b85628006e0162001b82088006e109e001b81778006e05e6001b82868006e0772001b82eb8006e0e62001b81e58006e0c16001b84a48006e0042001b800d80b9e156e07bc8172c0e1c05cb03830172c0dfc05cb00a70172c104405cb03970172c0b5c05cb02ef0172c085405cb02190172c2fec05cb0b110172c009c05cb0b910172c17f405cb00e30172c282405cb060b0172c087c05cb04f90172c0cb405cb020b02f940b46043202d185fd80b46009a02d1810a80b4608ba02d1858880b46073602d1825e80b4606f602d180d680b460eae02d1817980b46015e02d1856280b46180e02d1828280b46068a02d1860580b46177e02d181cb80b46014e02d1816b80b46094202d1809b80b46016a02d1805880b46015a02d1805480b46082202d1842780b46073202d1817780b460f7202d185d580b4612ca02d1834f80b46065a02d1816880b960aa202e5801780b96093a02e582e180b9609ca02e581b380b96159e02e5810780b96044604348168c093405a3086d0168c2fec05a3004d0168c085405a302190168c205c05a307630168c2b1405a304110168c0e5c05a302d70168c0bcc05a30b110168c2ebc05a3050d0168c0ee405a305d70168c1ed405a307310168c0f2c05a3060b0168c006c1291016981c5805a6070e016981c1805a606fe01698179805a60432016985fd805a6009a0169810a805a608ba01698588805a607360169825e805a606f6016980d6805a6015e01698562805a6180e01698282805a61816016985df805a6072e01698053805a605ae01698250805a60152016983b1805a60f1a01698088805a6016201698208805a60ec201698251805a602d202d181d080b4605a202e5812980b960b2202e581c980b96171e02e5807c80b96138602e5844080b96079202e581e580b96183202e5841b8126205a303a10168c013405a302ef0168c2c4405a3039b0168c12f405a300a70168c0b5c05a303fb0168c0dfc05a3037b0168c2efc05a30ac50168c051c05a301270168c02c405a304110168c0e6405a303970168c085405a302190168c1d3c05a303950168c1adc05a3061b0168c1e3c05a302d10172c037c05cb08550172c164c05cb011f0172c279405cb03e70172c0f74090102d1858880b46072e02d1802680b4605ae02d181cd80b46097a02d1805380b46094602d1805480b460ec202d181bf80b4606f602d1856280b46082202d1810a80b4605e602d1810c80b46182602d1842080b4609e202d1828680b46182e02d1807a80b460042093a80b4c0e2c02d302ef00b4c029c02d302d700b4c0fec02d304f900b4c0e1c02d3038300b4c0dfc02d30ac500b4c04dc02d3041100b4c0e6402d3021500b4c0bcc02d3021900b4c2fec02d30b1100b4c2b5402d300eb00b4c23a402d3074500b4c24fc02d3039300b4c16d402d3020b00b4c090402d3033900b4c0cb402d3050700b4c303402d3045900b4c05a40e3502b3804380ace038602b3856280ace162202b381cd80ace097a02b3805380ace015202b3820880ace073202b381cb80ace071a02b381c480ace070a02b3802680ace05ae02b3817780ace05e602b3810c80ace03aa02b3815980b46149602d1839480b460eae02d181bd80b4606fe02d181c180b4605a202e5817280b9e074202e782c880b9e03da02e781c980b9e0aa202e785c780b9e0a7e02e7801380b9e172202e782fe80b9e01c602e7830580b9e043e02e782c080b9e046a02e781d280b9e041602e782f980b9e066a0aa88172c292c05cb037b0172c0dfc05cb03830172c0e1c05cb07290172c2b1405cb0b110172c0e6c05cb04bd0172c04dc05cb00b50172c02c405cb00ad0172c02a405cb04110172c0e5c05cb038d0172c0e2405cb03850172c0e0405cb004d0172c0b5c05cb02ef0172c0bcc05cb0c4b0172c2ecc05cb0b0b0172c0d1c05cb002f0172c127405cb05c30172c20f405cb04e50172c0d9c05cb03ad0172c0ef405cb020f0172c088c05cb032d0172c0784086902d181f080b46077202d1858880b46073602d1825e80b46028e02d1809380b46016202d1842780b46073202d181cb80b46072a02d1813e80b460c3602d183c780b46023e02d1832180b460b4e02d1830380b4615ee02d181f48172a0567004d0159c2c44056703970159c0e6c056704bd0159c029c056702d70159c1284056700a90159c1d8c05670ac50159c0504056701110159c0bbc056702f30159c0864056707610159c128c056701630159c0dec056703bf0159c0824056703a10159c09a4056705d70159c1b74056700df0159c2154056706050159c09f4056705910159c0e4c056708310159c109c0567049b0159c270c0567000b01e5409f61622027d81cd809f6097a027d80a3809f60162027d8208809f60732027d81cb809f6072a027d8461809f60c36027d83c7809f607c606d88134c0e5c04d302d70134c128c04d304eb0134c13bc04d306050134c03d404d3002104b1408261736020985cb81b7202c7004d00b1c02a402c7076100b1c1d8c02c700a700b1c0e5c02c702f300b1c2e1402c70c1100b1c302c02c700df00b1c303c02c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26900b4c175c02d306dd00b4c037c02d3060500b4c05a4038703a100e1c070c056705910159c0e4c056700f90159c126c056709c30159c109c0567000b01e54070e162201c380268070e072e01c381cd8070e097a01c380548070e014e01c380888070e010e01c380448070e071a01c381c48070e070a01c381c08070e015a01c3800d8070e0ec201c380ea8070e02c601c381348070e0dba01c380b48070e074201c381778070e05ae01c381fd8070e06f601c381bf8070e070601c381d28070e070e01c3806f8070e0c0a01c385628070e10aa01c381138070e082201c381cc8070e187201c383a78070e1a6e01c3842b8070e077a01c381db8070e118a01c382768070e0ace01c381d68070e046a) (ReplayFast.packedGroup 2 0x2c70b1100b1c0e6c02c704bd00b1c075402c7004d00b1c0e5c02c700a900b1c029c02c7011100b1c021c02c7008900b1c006c02c702d700b1c128402c7076300b1c050402c700ad00b1c0e3402c7038900b1c0e1402c7038100b1c0bcc02c7021900b1c1d8402c704a300b1c058c02d3))))
def a3 : List (Nat × Nat) := [(13,0xd601c4070030015c08002080ec03a011), (177,0x1ac0d5e1c4070030010006102080ec03a011), (260,0x6af0e205041e00e004001e40c205a02080c005e019), (308,0x70235787102c011c08c02000c205a0100074032011), (318,0x76b38197e43880fe05702000e206402080ec06002f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38700ecc02d403b300a900ecc0e6c03b3038d00ecc0e2403b3038500ecc0e0403b302d700ecc2a7c03b303bd00ecc2cbc03b3060100ecc00b403b3049f00ecc0d1403b3036700ecc0eb403b3078700ecc08e403b3024f00ecc0e4c03b30355041f405a61622016981cb805a6009a0169816b805a607360169825e805a6014e01698251805a60152016983b0805a617f601698353805a606f6016981bf805a60706016981c3805a6071601698088805a605e601698275805a60c3a016980b4807660f0601d980128076600ea0a1480eac0dec03ab037f00eac0e0c03ab038700eac0e2c03ab013700eac02b403ab02ef00eac2c4403ab00eb00eac2e6c03ab081300eac1b7403ab0ae100eac2eec10ad005f85fd8017e0036005f83538017e06f6005f81bf8017e0706005f81c38017e0716005f80438017e1622005f81cd8017e097a005f80888017e0166005f80548017e071a005f81c48017e070a005f81c08017e06fa005f80268017e05e6005f810c8017e077e005f802f8075612b601d5852780756186a01d583b080756178201d5861d80756176601d581ca80756074201d582c880756072601d585c78075601f201d5861f80756138601d5834981f1a00bf038d002fc0e2400bf0385002fc2fec00bf001b002fc1a9c00bf037b002fc0efc00bf037f002fc0e0c00bf0387002fc0e2c00bf03e1002fc021c00bf0b11002fc0e6c00bf04bd002fc029c00bf00a9002fc104400bf0399002fc0e5c00bf0381002fc0df400bf004d002fc0b5c00bf02ef002fc0bcc00bf0219002fc017c03ab03b900eac09d403ab052f00eac2f0403ab01c300eac286403ab03bd00eac075403b3027900ecc0cec03b3059100ecc0e4c03b3055100ecc2e3c03b3053f00ecc009c03b30b9100ecc17f403b300e300ecc182c03b3021f00ecc160403b3026b00ecc082c03b3032d00ecc076408b101d585e080756071a01d581c480756070a01d585fd807560d4e01d581bd80756077e01d581bf80756070601d581c380756071601d5858880756073601d5825e80756026e01d5805a80756016201d5805680756015201d5820880756072e01d581c08075606fa01d580268075605ae01d5810a8075605e601d5810c80756185601d585d980756161601d5801780756093a01d5819680756141601d5836f8075606ce01d5810780756075a01d5811181daa00bf0bfb002fc1a9c00bf037b002fc0dfc00bf0383002fc0e1c00bf038b002fc2c4400bf039b002fc12f400bf0111002fc029c00bf00a9002fc0e5c00bf004d002fc1d8400bf0163002fc075400bf0bc1002fc017c041306dd0104c2e6c0413016901d040756162201d581cb80756009a01d5816b80756073601d5825e80756014e01d5825180756015201d583b08075612ba01d582ae8075617f601d583538075606f601d581bf80756070601d581c380756071601d580a080756022201d5805880756082201d581778075605e601d5810c80756143201d5810480756074201d580b4807560dba01d580e1807560b2201d581c98075601f201d583c3807560dce01d5828e80756084e01d5803a807560c2601d585c780f4203870b1100e1c0e6c038704bd00e1c049c0387084f00e1c0e540387027d00e1c047c0387064300e1c169c0387060700e1c18d4038703e902e5405a61622016981cb805a605ae01698251805a612ba016982ae805a617f601698353805a606f6016981bf805a60706016981c3805a6071601698179805a609d601698277805a60c3a01698302805a601ea01698012805a6154a016984b1805a6093e01698117805a6057a03d880b1c2c4402c7004d00b1c0b5c02c704a300b1c1d8402c70bfb00b1c1a9c02c7037b00b1c0dfc02c7038300b1c0e1c02c7038b00b1c15f402c7037700b1c085402c702f300b1c086402c7052f00b1c1a7402c7084700b1c187402c706bd00b1c03d402c706b500b1c1e0c02c7048b00b1c084c02c7021700b1c08ec0801001b85888006e0736001b825e8006e015e001b80568006e014e001b80548006e072e001b80268006e05ae001b81778006e042a001b810c8006e17f6001b85628006e0ec6001b82508006e0036016381138058e02c6016981c5805a6070e016981c1805a606fe016981bd805a6152e016983f4805a607fa0169830b8207202c7001b00b1c089c02c7004d00b1c2c4402c7039700b1c0e6c02c704bd00b1c029c02c702d700b1c128402c700a900b1c1d8c02c70ac500b1c021c02c7011100b1c104402c7038d00b1c0e2402c7038500b1c0e0402c702f300b1c086402c703e100b1c022402c701d500b1c058c02d30a4b00b4c1d4c02d3075700b4c0ee402d305d700b4c05a4038703a100e1c070c05a302d10172c14fc05cb02fd0172c154405cb002f0172c0e4c05cb083d0172c164405cb03550172c215c05cb02b301ca40b46009a02d1858880b46072e02d181cd80b46097a02d1805380b4605ae02d1825080b46015202d183b180b46158a02d180a380b46015e02d1820880b46109e02d1817780b4605e602d1810c80b4605f602d185c780b46072602d182c880b4606aa02d181ca80b46056602d1842b80b4614a602d1800680b46107a02d1829480b46183a02d1803c80b4607de05bc8159c051c056700ad0159c029c056703990159c0e5c056700050159c1b0c056708510159c171c0567024b0159c1fcc07ad01c381bd8070e06fe01c381c18070e158a01c385888070e073601c3825e8070e014e01c382088070e109e01c381cb8070e071201c381c28070e070201c380268070e05ae01c380138070e172201c382fe8070e01c601c383058070e043e01c381d28070e041601c380028070e0d3e01c3842b8070e0be601c386228070e043a061880b4c2c4402d3039b00b4c12f402d301d500b4c292c02d30ac500b4c051c02d3012700b4c02d402d300a900b4c104402d3084f00b4c0e6402d3039700b4c013402d302ef00b4c0bcc02d307b900b4c312c02d30bab00b4c310c02d3053f00b4c00bc1079) (ReplayFast.packedGroup 3 0x4d00b4c0bcc02d3016900ecc08a403b30bc100ecc25a403b306dd03dd405a6071a016981c4805a6070a016981c0805a606fa016981cb805a61622016981cd805a6097a01698054805a6014e01698088805a60036016980b1805a6009a016983b0805a600be016985fd805a60d4e016981bd805a606fe016981c1805a6010e016980a0805a6016601698057805a6015a01698208805a6109e0169816b805a605de01698179805a603aa016981d0805a602d201d9836e8076603b202098112808260b3a020985db808260c2e020981c98082607fa020985928082606aa0209858c80826004a020983248082600de0209825480826046a0209812580826155203a480ecc0dec03b3037f00ecc0e0c03b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe7810c8039e0c5200e782758039e0c3a00e782f38039e01ea00e78073807660f0601d9810980766091601d9810b807660476040080b4c017c02d3022700b4c2fec02d3001b00b4c1a9c02d3037b00b4c0dfc02d3038300b4c0e1c02d3038b00b4c021c02d30b1100b4c0e6c02d304bd00b4c029c02d300a900b4c0e3402d3038900b4c0e1402d3) (ReplayFast.packedGroup 1 0xe785888039e05ae00e782518039e17f600e783538039e06f600e781bf8039e070600e781c38039e071600e7810a8039e05e6))))
def a4 : List (Nat × Nat) := [(13,0x6b00e2038018008002080ec03a011), (47,0x6b00e203801800ae040010407601d), (115,0x38117482c011c08c03801800be04001840b404101b8074032010), (177,0xed45d20b004702300e006002000c204101d80dc03a010), (180,0xd605540e20380180080030810407601d), (225,0x1dace065f90e203f815c080038810407803b01c00c005e014), (234,0x17e8ba21c40a083c01c00c005782000f206102d0104060019), (345,0x7102820f907a02000fe07203880f807603001480880400190090044014006)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1810c8000616be000181df80006018a00018114800060d12000183fd800060dea0001836e8000610de000182058000617ce000180b4800060aca000181d680006045a0001839b8000601d200018254800060c5a0001864d800060a72000185f480006000200fb84bf803ee01f60be080b4c044402d3025700b4c2f5402d300f700b4c0e8402d301fb05534058e16220163804782d22020703870081c0e2c0207039d0081c1934020706570081c18f40207039f0081c095c02070b110081c2304020701990081c1f4c02070aa70081c03a4020700f702b240316073a00c581bf80316070600c58326803160cb200c581cf80316071a00c581c480316070a00c585888031616be00c581df80316167a00c580628040e095a010382558040e01ee0564802fc2c4400bf001b002fc0e7400bf0257002fc044400bf02e9002fc050400bf00a7002fc02a400bf039f002fc107400bf0259002fc013400bf02d7002fc0bbc00bf02f3002fc086400bf0bfb002fc1d8c00bf00d5002fc0fec00bf005f0081c039c020705650081c0e0c0207037f0081c040c02c7056300b1c08a402c7006700b1c1d3402c707e700b1c2d9402c706dd00b1c324402c705d700b1c14bc02c70cb700b1c0e4c02c70b6f00b1c13f402c700f900b1c1e1c02c704a700b1c109c1681010381bd8040e05de010380538040e05ae010381fd8040e073a0103806a8040e16220103812b8040e0222010381748040e014a010380548040e04b20103810c8040e17f60103810a8040e08ba010381798040e010e010380818058e16ca016382eb8058e0a5e016386578058e0d2a016381c98058e06ee016385e68058e0e32016381d08058e05a6016382a68058e1362016385048058e0416016382828058e02ea0163845d8058e068609428073c003c0a91005f80268017e05de005f80538017e05ae005f81fd8017e0036005f81ce8017e01aa005f80548017e0ec6005f85888017e04ae005f80888017e05d2005f805a8017e0162005f80528017e073e005f820e8017e0432005f85fd8017e042a005f822e8017e05e6005f802f8039e010e00e780818039e16ca00e782eb8039e0a5e00e780b18039e06f600e78073805a6179e01698657805a6170a016981c1805a616ba016981c9805a615560169827d805a614ee0169864f831fa02c7039d00b1c035402c7039f00b1c0e3402c7038900b1c0dfc02c70b5f00b1c0e0c02c70c7b02b24040e073a0103806a8040e073e010381c58040e0ce2010382888040e0ac6010381c38040e16ee0c7a8073c2c4401cf004d0073c095c01cf039d0073c029401cf00a90073c1d8c01cf00d50073c021c01cf0c0b0073c2efc01cf09790073c044401cf02e90073c02d401cf00b10073c0e7c01cf041d0073c0bbc01cf02f30073c2f3c01cf0b650073c23e401cf03830073c2d7401cf05d70073c0dfc01cf04fb0073c29dc01cf0caf0073c1a5401cf0c9f0073c0e4c01cf03770073c141401cf0c770073c077c19c1008782b48011200bf004d002fc086400bf0bfb002fc2c4400bf0061002fc1d2c00bf06fd002fc0e0c00bf07c902b2401160c22065c800dc0e3400370389000dc0e1400370381000dc0df40037004d000dc0b5c003702ef000dc0854003702f3000dc086400370bfb000dc2c4400370397000dc0e6c0037084f000dc1044003704bd000dc02a4003700a7000dc02b4003700b3000dc02d400370087000dc006c008b06a70022c017c008b00e70022c293c008b02750022c2f04008b00450081c00bc0207049d0081c282c020703670081c0b3c02070a5b0081c2a7c020703bb0081c15fc020700530081c2c64020700250081c1924020706190081c01bc020704a90081c08d4020702490081c092c020701310081c09ac02070aa9013c401161622004581cd80116097a004585fd801160036004583538011600be004581c6801160712004581c2801160702004581be8011601ce0045852780116010e0045813a8011606f6004581bf801160706004581c3801160716004581f08011607720045829780116008a010385e08040e0166010380578040e015a010380538040e0152010382088040e109e010381cc8040e072e010380268040e05ae010381778040e05e6010380818058e04f20163829f8058e171e016381c98058e06aa016380828058e044a016382ce8058e0c2e016381fe8058e164a0163858c8058e004a016383248058e00de016382548058e046a016381258058e1552026a8082c0e6c020b03470082c0dec020b037f0082c0e0c020b03870082c02d4020b00a90082c0e34020b03890082c0e14020b03810082c0b5c020b0a9f0082c0ef4020b0b2f0082c1804020b002d0082c127c020b03670082c0eb4020b02390082c093c107d004585e080116015e0045805480116082200458026801161622004585c880116163200458022804160b3a0105830b80ff2008b0bc10022c0134008b04110022c0e5c008b00270022c182c008b0b910022c0dec008b037f0022c0e0c008b03870022c02d4008b00a90022c213c008b039b0022c0e34008b03890022c0e14008b03810022c0b5c008b02ef0022c0bcc008b0b110022c215c008b0a9f0022c0ef4008b00450082c2cbc020b06010082c00b4020b049f0082c0d14020b06190082c0d9c020b03ad0082c08e4020b02490082c093c020b013b0082c20fc0725010381778040e05e6010385888040e0f72010385d5814fa01cf005f0073c1b2401cf0bfb0073c006c01cf06a70073c021c01cf0b110073c0e6c01cf04bd0073c051c01cf01110073c029c01cf00a90073c213c01cf03970073c0e3401cf03890073c0e1401cf03810073c0df401cf004d0073c0b5c01cf02ef0073c0bcc01cf02190073c1d8401cf01630073c05a401cf0c350073c2f0401cf01d50073c0e8401cf00e70081c175c020706930081c1f1c020702d50081c0bfc020705570081c270c020707870081c21b4020701050081c040c03b3039300ecc2adc03b3059100ecc167c0729) (ReplayFast.packedGroup 3 0x52f0000c1a4c000307c70000c058c000305e70000c2174000300010062c217c018b01030062c102c018b0b5b0062c2d64018b02290062c2c14018b0d390062c1e74018b03950062c18bc018b076d0062c14b4190100018026800060036000181ce800060156000185fd8000600be000183538000606f6000181bf8000607060001832b800060cb2000185888000605de0001817980006178e000181c6800060712000181c2800060702000181be800060c9a0001808880006167e000182eb800060d26000183e38000602c60001829780006070e000181c5800060d8e0001831e8000604ae00018174800060152000183b080006026e0001805a80006014e000181cf80006083a0001812c8000605ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbfb0000c0134000302150000c11740003038d0000c0e24000303850000c0e040003037d0000c0bbc000302f30000c2c44000300ab0000c0444000301470000c0ba40003005f0000c1a9c0003037b0000c0dfc000303830000c0e1c00030bc70000c18f4000306c70000c195c000306590000c19940003064d0000c2cfc0003038b0000c175c0003) (ReplayFast.packedGroup 0 0x3001b0000c0e7c0003039d0000c0964000302570000c08640003))))
def a5 : List (Nat × Nat) := [(0,0x6b00a08380180080030810407601d), (13,0x35807101c00c0040010407601d), (34,0xaa8110028013c08a0300100074022008), (67,0x1550220050027811406002000e806402200a), (115,0x8e018409a03c0100074028011), (130,0x6b02e8955038814107e83d015e07101f00f0076038016008003a019), (177,0xaa811e042018409e04101d807c032004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ef0116c0bcc045b0b110116c0824045b025d0116c077c045b01fb0116c34d4045b0b0f013a4082604ae020980158082616520b5280fdc217c03f701df04604076617f601d983538076606f601d981bf80766070601d981c380766071601d981f080766077201d98332807660cb201d9832b8076604ee01d9843680766071a01d981c480766070a01d981c08076606fa01d985278076600be01d984788098a02d302f300b4c013402d302ef00b4c086402d30bfb00b4c085402d3045d00b4c006c02d300fb00b4c044402d300a900b4c0e7c02d3039d00b4c0e3402d3038900b4c0e1402d3038100b4c2c4402d3016900ecc076403f7022900fdc019c03f7006500fdc018c03f700c500fdc07ec0413037b0104c0eec041303bd0104c0dfc041303830104c195c04130cad0104c2d6c041307170104c14bc04130ca70104c32440413022d0104c0e4c041305f902b240316083a00c5804780316011600c580488031203f701d900fdc019c03f7022900fdc05a403f702f300fdc013403f702ef00fdc086403f70bfb00fdc085403f7045d00fdc006c03f700fb00fdc000403f700b500fdc02ac03f700a700fdc02a403f7039f00fdc0e7403f7025900fdc0b5c03f70b1100fdc07ec041303830104c0dfc0413074d0104c1f9c041302090117c292c045f0a450117c1d5c045f065f0117c19c4045f05110117c3244045f040b0117c0e4c045f0cd90117c17e4045f07510117c158c045f0a8b01d0408260706020983b18082604ae0209816b80826042a0209810c8082612ba020982b480826155a0209823b80826060602098183808260412022f831f808be0cbe022f8288808be07fa022f8398808be117e022f8011808be09fa022f80ca81a5a0413041d0104c0f840413053f0104c0ee40413002f0104c1274041308350104c1b7404130af90104c32940d2d01fb80ec807ee00ce01fb80b4807ee05e601fb8026807ee05de01fb810c807ee17f601fb810a807ee08ba01fb800d807ee01f601fb8000807ee028e01fb8088807ee073e01fb81ce807ee162201fb81c3807ee0c7a01fb8363807ee0cae01fb8332807ee0c9601fb85bf807ee195a01fb85ad807ee071601fb842e807ee0a5e01fb8582807ee18e601fb81ca807ee17d6039280ecc05a403b302f300ecc013403b302ef00ecc086403b30bfb00ecc085403b3045d00ecc006c03b300fb00ecc000403b3014700ecc049c03b3011100ecc02d403b300b300ecc02ac03b300a700ecc029403b300a900ecc0e7c03b3039d00ecc0e3403b3038900ecc0e1403b30b1100ecc076403f7037b00fdc0dfc03f7038300fdc18f403f706c700fdc195c03f7066500fdc192c03f70cad00fdc316c03f701fb0104c08ac0413008f0104c022c041306a10104c226c078101fb81bd807ee06fe01fb81c1807ee070e01fb81c5807ee0ea601fb8216807ee073e01fb838b807ee10be01fb8113807ee073a01fb812b807ee043201fb85fd807ee009a01fb810a807ee08ba01fb8177807ee162201fb863c807ee03be01fb869a807ee118201fb858781d7a03bf086d00efc14bc03bf037f00efc0e0c03bf038700efc0e2c03bf019900efc065403bf039500efc0f0403bf057100efc0f7c12dd01d98026807660ec601d981cf80766073a01d9820e80766043201d985fd80766042a01d9822e8076605de01d9858880766020601d9805f80766045601d9804880766124201d985b78076602b201d980ec8077e149601df834d8077e0ce201df82888204203b3021500ecc086403b3056b00ecc2ab403b3055900ecc084c03b30c6300ecc2174087900bf81c1802fe009a00bf83b1802fe073e00bf81ce802fe083a00bf810c802fe17f600bf810a802fe08ba00bf8177802fe05e600bf8588802fe19ca00bf834b802fe02b200bf805f80766149601d9833880766166201d9842e807660e3201d981bb807660d2a01d9836780766042e01d983758076617a204fc805fc0dfc017f039f005fc0e74017f041d005fc095c017f004d005fc2c44017f0569005fc021c017f0611005fc147c017f0cb5005fc02fc03b3097700ecc003403b30b4f00ecc32940a0901698179805a6009a01698177805a60432016985fd805a6042a0169822e805a600360169807d805a60152016983b1805a6000201698053805a6014a016981cf805a6073a016981c6805a60712016981c2805a605ae01698588805a600be016980b48076600c201d98033807660ff201d983a58076614aa01d9815080766077e01d98149807660e5201d981c18076606f601d982b480766155a01d981c3807660c7a01d9832b807660cb201d983258076616fe01d9823b80766042601d98183807660e6201d981c58076610ba01d9839180766074e01d9821d807660a7e01d9814f80766042e01d982e18328202d3039d00b4c0e3402d3038900b4c0e1402d30b1100b4c05a403b3037b00ecc0dfc03b303bf00ecc0e0c03b305ad00ecc006403b3068502b2405a6073e016981ce805a604ae01698588805a60206016981c1805a609f6016982d6805a60032016984bb805a60d0a016982b1805a6149601698043805a601820b3c8081c0e1c02070c5b0081c292c071500fb81cf803ee083a00fb812c803ee071a00fb81c4803ee070a00fb81c0803ee06fa00fb85fd803ee162200fb804f803ee0e2200fb804e803ee045600fb8047803ee011600fb8114803ee00be00fb8062803ee0d4e00fb82f3803ee084200fb81bd803ee191e00fb81bf803ee122600fb865880e0a018b02290062c08ac018b038d0062c0e24018b03850062c0e04018b00630062c031401f70921007dc1a5c01f70cb101de4031600ca00c5803380316045200c5812c8031602b200c58062803ee01f6010385b88040e05520103856f80a7201f70063007dc019401f701d1007dc31c401f70657058240316045200c581158031618a600c58658832ca00bf022b002fc107400bf038d002fc0e2400bf0385002fc2d7400bf080f002fc194c00bf063d002fc195c1135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1db80b48076e0d4e01db81bd8076e06fe01db81c18076e070e01db81c58076e07c201db81dc8076e0a5e01db83328076e0cb201db832b8076e0d8e01db831e8076e04ee01db84368076e071a01db81c48076e070a01db81c08076e06fa01db85278076e028e01db80888076e016a01db80598076e015201db81cf8076e073a01db85888076e00be01db81318076e0dea01db83fd8076e0ff201db81048076e0d5a01db81968076e04ea01db812e8076e140a01db85878076e118201db81178076e0ffa01db80cb8076e14ce01db81ca8076e03b6026b86a5809ae07a602788117c1074045f004d0117c0bcc045f0bfb0117c2c44045f0a170117c326c045f03fd0117c180404dd022d8179808b6009a022d8177808b60432022d85fd808b6042a022d822e808b60036022d807d808b60002022d80b4808b60d4e022d81bd808b606fe022d81c1808b6070e022d81c5808b607c2022d81dc808b60c96022d8332808b60cb2022d832b808b60d8e022d831e808b604ee022d8436808b6071a022d81c4808b6070a022d81c0808b606fa022d8527808b60162022d81cf808b6073a022d80ec808b6045a022f8047808be0116022f812e808be15f603c08116c0e7c045b07170116c089c045b0bfb0116c1a9c045b037b0116c0dfc045b03830116c0e1c045b038b0116c0f84045b03b90116c0e04045b037d0116c293c045b02770116c051c045b01270116c0e74045b02190116c0134045b02150116c1174045b) (ReplayFast.packedGroup 1 0x1db81168076e045201db81798076e009a01db81778076e043201db85fd8076e042a01db822e8076e003601db807d8076e0002))))
def a6 : List (Nat × Nat) := [(47,0x358071419e0ae050010407e03b), (95,0xcb85d00e284e826c11c08c04401c00c0057818008203e01d80c003a011), (98,0xd601c506782bc14004101f80ec062011), (125,0xd601c50a0030014008002080f0076038), (129,0x3581974ba01c508803800c004f02080c003a011), (180,0x358038018008002080ec03a011), (236,0x6b00e284b81c00cf05702800c004f02080ec060010), (237,0x35803801800ae040010407601d), (239,0x38198d8bf217e072038017e0af04f82000e406402a013c07c03b), (253,0x38198d8bf217e07203801a80d006782bc14009f04202000e406402a013c07c03b), (260,0x32e955038a141070013c07c03c01d808003e01d), (278,0x358038018008002080ec06001d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf03bd4001e05de000785888001e000e022d8404808b6106609808110c1364044303830110c0dfc0443037b0110c0bcc04430b110110c0134044309830110c02a4044300a70110c02d40443003d0110c1a5c04430a250110c1d8c044300ad0110c0294044302570110c0d6c044302d70110c0bbc044302150110c08640443095d0110c1b54044306110110c15a404430aad0110c25dc044304770110c147c044307310110c0ff4044303030110c0c1c0443000d0110c13f4044302c90110c14fc044309810110c324c0443061f0110c00bc0443049d0110c0b8c128101db81798076e162201db80268076e130601db80938076e022201db80578076e015601db80528076e015201db80008076e002a01db80b48076e044e01db826c8076e04ae01db81c68076e071201db81c28076e070201db81c38076e0d8e01db832b8076e0cb201db83258076e071601db80ed8088602060221862d8088619f20221863c8088604220221800b808860026022180c7808860442022d82b2808b6190e022d8421808b616b6022d843b83302044303e10110c0ee4044305d70110c0134044300a90110c1d8c044300b50110c029c044302d70110c0bbc044302f30110c2c44044304a90110c18ec044303070110c14fc044305210110c00bc0443049d02714076e000201db800a8076e02d201db81c38076e071601db81f08076e077201db80268076e05e601db85888076e130601db80548076e0ec601db80528076e09b201db85128076e145e01db865f8076e0aca01db836e8076e001e01db86418076e143a01db82b4811aa02d304d900b4c0e3402d3038900b4c0e1402d3038100b4c013402d302f300b4c2fec02d30b1100b4c05a403b7091b00edc243403b700d500edc0dfc03b7038300edc0e1c03b7063d00edc1b1c03b7064b00edc0e2c03b701db0110c15940443000f0110c193c0443091d0110c08ec044305230110c1db4044308950110c0e840a5d01db85fd8076e121a01db81bf8076e070601db81c38076e071601db826c8076e123601db806a8076e00ce01db816b8076e05de01db85888076e07f601db80748076e0cfa01db80858076e197a01db82db8076e081201db82918076e169601db84dd8076e18ca052e80b4c136402d3025700b4c013402d302d700b4c0bbc02d3021500b4c0bcc02d3021900b4c2c4402d3098300b4c02a402d300a500b4c029c02d300b500b4c044402d3001b00b4c1d8c02d300e700b4c0fec02d3038300b4c158c02d3037f00b4c0dec02d3003d00b4c314402d302e900b4c035402d3008700b4c2d9402d305d700b4c1a5402d3037700b4c1c6402d302d300b4c26c402d309e504c0400f606f6003d8026800f60ec6003d81ad800f605ae003d8177800f6042a003d8179800f60432003d8588800f60056003d83f5800f6107a003d8367800f61302003d834a800f613ca003d858d800f606ee003d816981c62002b0001000ac0d6c002b04d9000ac0e34002b0389000ac0e14002b004d000ac2fec002b0917000ac0054007b022b001ec0234007b0091001ec2d7c007b0b5d001ec203c007b0653001ec0e1c007b063d001ec1b1c007b0665001ec2894007b038b001ec0f84007b003d00b4c0a8c02d302a500b4c03f402d303b900b4c21b402d30be300b4c048c02d3042d00b4c176c02d30b7d00b4c0fb402d307c504c0400f609b2003d8330800f6070e003d81c5800f60c96003d8363800f60c7a003d8179800f61622003d801e805a60aca01698007805a60c9e0169848e805a6047601698291805a60eda0169845b805a60742052e801ec1364007b0257001ec0b5c007b02ef001ec0864007b0b11001ec0fec007b09ad001ec03a4007b067d001ec00a4007b010b001ec2604007b07db001ec08ec007b0cfb001ec0884007b0797001ec22dc0741001b816b8006e0152001b80538006e01ce001b81fd81592002b0bfb000ac0004002b0917000ac1364002b0257000ac0134002b02d7000ac0bbc002b02f3000ac2c44002b0983000ac02a4002b00a5000ac029c002b00ab000ac02b4002b00b1000ac02d4002b0763000ac006c002b0015001ec03f4007b0383001ec0dfc007b04fb001ec0dec007b05ad001ec337c007b0019001ec0ee4007b0977001ec1a14007b0563001ec1d4c007b0a4b001ec21b4007b0a19001ec0ff4007b0c99001ec2604007b003d0319403f617f600fd848b803f609b200fd867c803f618b600fd800c81ca2002b0001000ac0bcc002b0b11000ac2fec002b0917000ac0134002b0983000ac02a4002b00a5000ac029c002b00ab000ac02c4002b00b5000ac006c002b0763000ac1364002b0257000ac0d6c002b0a25000ac03f4002b0383000ac0dfc002b04fb000ac0dec002b0697000ac00ac002b001500b4c1b3402d305c100b4c1fac02d3090500b4c20e402d306d700b4c11f402d3030900b4c31a402d3002301e5403f6145e00fd8512803f6015200fd812b803f6009a00fd816b803f6162200fd832c803f60aca00fd8599803f6133600fd8144803f60d420540800dc2fec00370917000dc136400370257000dc0d6c0037004d000dc0b5c003702ef000dc0bcc00370b11000dc039c003703fb000dc159400370383000dc0dfc003704fb000dc006c01fb0c51007ec035401fb0019007ec197401fb0781007ec00141301001b83b08006e0ec6001b80158006e002a001b83668006e0b82001b83f58006e120a001b841c8006e0dae001b823e8006e01fa001b801180f2a0003038d0000c0e24000303850000c0e040003037d0000c0134000302ef0000c0854000302f30000c086400030bfb0000c2c440003045d0000c006c0003039d0000c0e7c000300fb0000c051c0003000100b4c05a403b706a700edc09dc03b70a4f00edc0dec03b7037f00edc0e0c03b7038700edc18f403b706c700edc195c03b7066500edc192c03b7038b00edc0f8403b703b900edc08b403b7022900edc076c045f085f0117c34e4045f02090117c0974045f085d0117c077c0f39) (ReplayFast.packedGroup 3 0x90d0110c019c0443037f0110c0e0c044303870110c19640443064b0110c0e2c044303e10110c292c044303b90110c25740443054b0110c1b74044301db0110c26ec04430bd90110c2ca4044300390110c1d8c0f7d01db85fd8076e121a01db81bf8076e070601db826c8076e04ae01db812c8076e123601db812d8076e19860af08003c0004000f00150003c05a4000f04d90003c0134000f02ef0003c0bcc000f0b110003c260c000f00a90003c0294000f00a70003c02b4000f00af0003c02d4000f01db0003c0e0c000f037f0003c0dec000f003d0003c1a5c000f0a250003c0884000f0a4b0003c2cc4000f06750003c1c64000f03770003c1a54000f00070116c20ec045b05630116c2604045b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd981c680366071200d981c280366070200d9816b80366144a00d9851780366076e00d9834b803660aca00d984a58036601b2016984fc805a6000a03ba8003c0054000f00010003c1364000f038d0003c0e24000f03850003c0e04000f004d0003c0b5c000f02ef0003c0854000f0bfb0003c2c44000f01690003c001c0443091b0110c32540443) (ReplayFast.packedGroup 0 0x366070e))))
def a7 : List (Nat × Nat) := [(0,0x1ac01c00c0040010407601d), (3,0x358038010004101f00ec03a011), (10,0x358038015c08002080ec03a011), (13,0x1ac0cba1c50a081840780380100074032011), (30,0x17e027411c08c030408203e01d807c03a011), (108,0x1ac0cba1c506082f815e06102700f006002000f0074032011), (126,0x1ac0cba110070030415c060027810403a011), (237,0x1ac01e20c1057827c082031)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfb0074c1a9c01d3098f0074c136401d302570074c096401d3025b0074c0dec01d3037f0074c0e0c01d303870074c0e2c01d303e10074c192c01d306650074c195c01d306c70074c18f401d3035b0074c2c4401d3018f0074c076c01d300d90074c1b7401d305e90074c2d2c01d309890074c1fbc01d303950074c1db401d30149031b4038609b200e185fd803860d4e00e181bd8038606fe00e181c180386018600e1832680386070e00e181c5803860c9600e18332803860cb200e1832b803860d8e00e1831e8038604ae00e181ad80386071a00e181c480386070a00e181c08038606fa00e180268038605de00e1817980386162200e1805480386015600e1808880386028e00e185e3803860ec200e1859f803860bae00e18297803860d2600e183e380386169200e182f380386031e00e1806c80386072a00e183b680386154e00e18296803860aa600e182558038601ee056c8061c2fec018706a70061c1364018702f30061c3554018700a9000a4015617f600558003801560d4e005581bd8015606fe005581c180156070e005581c58015600020055826c801560c9600558332801560cb20055832b801560d8e0055831e801560afa005581bb8015604b20055812b80156071a005581c480156070a005581c08015606fa005580268015605de005581798015616220055848b80156077e005584c1801560152005580558015601620055808880156026e005580a380156178e0055800a8015604b6005583268015617960055868e8015616720055859f801560d2600558347801560f8e005584788015610da0055844780156063a0055818f8015604fe005583c48015610ca005580c980156074200558506801561a3e0055868481cba002b0bfb000ac1a9c002b037b000ac0dfc002b0383000ac0e34002b0389000ac0e14002b0381000ac0df4002b004d000ac2c44002b0a25000ac28bc002b05e7000ac2ccc0ac9000780008001e09b20007812b8001e06b6000780268001e05ae000781778001e042a0007810c8001e17f6000785888001e002a00078003801560456005580478015601220055804a8015613ce0055802a8030e018600e1806580386070600e184908038616de00e181bf8038611ce00e1839280386192600e1828180386152200e18070803a60a1e00e9831f803a60cbe00e98334803a60cea00e9806c803a613fa00e985b5803a60f1600e9834d803a6053200e98156803a60daa00e982a5803a6005200e98024803a6024600e98381803a60b0a00e98501803a60f0a00e98240803a611c600e98183803a6092600e9808a80f3201c309e70070c025401c3022b0070c136401c302590070c2fec01c303e10070c1d4c01c303b90070c21b401c3042d0070c14bc01c309570070c036401c3023f0070c0d9401c303630070c333401c309ef0070c29c401c309450070c101c01c309ed0070c141401c303ed0070c045c0f4d00cb826c8032e04ae00cb812c8032e04b600cb81ad8032e009a00cb816b8032e05de00cb85888032e070e00cb831e8032e0d8e00cb832c8032e0c9600cb83308032e071600cb81f08032e077200cb82168032e0a5e00cb84ab8032e10f200cb806c8032e0d4200cb862d8032e0a9600cb83138032e006200cb80678032e0f3200cb83818032e0b0a00cb81fe8032e060e00cb81658032e0a7e00cb84df8032e0aa200cb806580386047609d6806cc21e401b30725006cc27fc01b30865006cc26bc01b30895006cc067c01b301a305204030e045600c3826c8030e071a00c381c48030e144a00c385178030e051a00c384908030e16ce00c384ec8030e051600c3865d8030e0c7a00c383638030e0342071e802ac000400ab0015002ac001c00ab09e7002ac025400ab008f002ac08ac00ab035b002ac136400ab004d002ac0b5c00ab02ef002ac085400ab02f3002ac2fec00ab0b11002ac036400ab0383002ac248400ab0b6f002ac0dfc00ab0a25002ac1c9400ab0c93002ac035400ab0503002ac2a4400ab09f9002ac01540187065f0061c19a4018706710061c158c018709fd0061c27fc018703fb0061c23b40187067d0061c0494018707d50061c030c0b71005585fd8015606fe0055802680156042a00558548801560a060055806a8015613ce0055804a801560122005581158015609b20055812b8015604320055802a80386006200e1867d8038601d20394802ac2fec00ab037f002ac013400ab0215002ac2a4400ab0503002ac035400ab037b002ac279c00ab0095002ac024400ab008b002ac023c00ab022b002ac0b5c00ab02ef002ac086400ab0b11002ac1d8400ab00550070c25e401c30bbf0070c23e401c303950070c03a401c300290070c169401c100e981bf803a6044e00e9826c803a604b200e9810c803a617f600e98588803a60ef600e98404803a613ee00e98107803a60af200e981a4803a60fea0b6c8070c2fec01c302150070c2a4401c302ef0070c2c4401c30a090070c11dc01c3054d0070c038417c10055806a8015606fe005581bd80156066e005584f380156012a0055811580156044e0055826c8015604b20055812b8015605ae0055817780156042a00558179801560432005585888015618ba005580148015600920055802a803a6021200e984e0803a608ee00e9826a803a616c600e985b2803a6046a00e982bc803a60a5e00e981ca803a6074200e985b6803a6141a0368806cc136401b30257006cc0e3401b30389006cc0e1401b30381006cc0b5c01b302ef006cc0bcc01b30b11006cc0e1c01b3063d006cc1b1c01b30659006cc192c01b3038b006cc036401d300d50074c088401d305650074c0fec01d308ed0074c26b401d300e900b4c05a4045b010b0116c0ef4045b07db0116c21e4045b021104504088601aa02218007808860c9e0221848e80886047602218291808860eda0221829780886112a03a080b4c035402d302d700b4c0fec02d308ed00b4c03a402d3010b00b4c152c02d30cbd00b4c1f6c02d308f900b4c267c0725) (ReplayFast.packedGroup 3 0xe1813180386122e00e1869380386016209828061c0134018702f30061c2c440187091b0061c0054018700a904c14015600020055826c8015617f600558003801560d4e005581bd8015606fe005581c1801560c96005582be8015606ee005581ad80156071a005581c480156070a005581c08015606fa005580268015605ae0055817780156042a00558179801560432005585888015600aa00c38061803860c9a00e18070803a6014600e98114803a6131e00e98074803de0bce00f78221803de005600f785bd803de165200f78550803de066e00f780c5803de0fba00f7837f803de0d3a00f78400803de072600f7836e803de069600f781018069201d3038d0074c0e2401d303850074c0e0401d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3870074c0e2c01d303e10074c0ee401d3052f0074c09dc01d3086d0074c293c01d3064b0074c1b1c01d3063d0074c0d6c01d302d70074c0bbc01d30b110074c260c01d300a90074c051c01d302090074c097401d3018f0074c036401d303950074c15c401d309910074c0f7c01d306f70074c2c7401d305750074c12740a7d00e185fd803861622) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3810074c0df401d300010074c001c01d304d90074c2fec01d306a70074c0dec01d3037f0074c0e0c01d306570074c196401d306650074c015401d300c30074c038401d3) (ReplayFast.packedGroup 0 0x74c0bcc01d3004d0074c0e3401d303890074c0e1401d3))))))
def a8 : List (Nat × Nat) := [(3,0x1ac01c008002080ec03a011), (10,0x358071423804e02080ec03a010), (42,0x358038010006102080f807601d), (97,0x6b00e2820009c04101f00ec03a010), (101,0x35819741c00c105f02bc10807e030013c08203b018007803a011), (108,0x1fe0e406a030417c0ba057827c108041), (112,0x2e903801820ae04202000c8060027810407c03c01d8064020004), (116,0x358038010004101f00ec06001d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7250060c2f6c0183036304f94027e09ba009f821782f5a012b0001004ac15dc012b0007004ac012c012b0055004ac2fec012b06a7004ac0dec012b037f004ac0e0c012b0739004ac0e14012b0381004ac0df4012b08cf004ac007c012b041d004ac095c012b040d004ac14bc012b004d004ac0b5c012b02f3004ac0864012b0b11004ac02a4012b00a7004ac0444012b0067004ac319c012b08ff004ac12ec012b0b61004ac0ba4012b067b004ac179c012b097b004ac27ec012b00d3004ac2ee4012b0d3f004ac03e4012b020d004ac1674012b0b2f004ac00b4012b0597004ac128c012b0393004ac0ef4012b0b81004ac1084012b034b004ac2f74012b0181004ac083c012b0c97004ac0cd40e010055839c80156070a005581c08015606fa005585fd80156119e005580268015605e60055858880156144a0055848d801560bce005581668260a0097001f0025c001c009707390025c0e14009703810025c0df40097041d0025c095c009700010025c15dc009705890025c161c0097004d0025c2c44009700550025c023c0097008b0025c02540097004b004fc0354013f0b61004fc0434013f010b004fc0424013f08ff004fc1d8c013f04bb004fc021c013f0005004fc241c013f0719004fc0eec013f037b004fc0ddc013f0b5f004fc0f04013f0c9303474012e0002004b82068012e0a5e004b82bb8012e000e004b800f8012e00aa004b80488012e072a004b804a8012e011e004b81158012e0e72004b81c28012e0702004b81be8012e083a004b82c48012e0b0e004b80268012e05ae004b81778012e042a004b81798012e1622004b85128012e0df6004b84078012e1242004b84ec8012e0d1e004b834b8012e0742004b84f38012e066e004b81bb8012e01d6004b838c8012e0b6a004b84d48012e03d2004b838b8012e0eca004b81dd8012e000a004b823b8012e0066004b80148012e0096009f80998027e0ec6009f86648027e0b2e009f840a8027e15d608fa802ac1ce400ab0385002ac0e0400ab0257002ac013400ab02ef002ac0bcc00ab0b11002ac0154013f00d5004fc2d84013f010d004fc0444013f010b004fc23fc013f0763004fc028c013f04bb004fc3254013f090702b4401560e72005581c2801560702005581be8015604ae005582c4801560b0e005580268015605de0055817980156162200558512801561236005584c1801560152005580538015611fe005583b180156166e0055825d801560d1e005582b48015606ee0718800fc001c003f0739000fc0e14003f0381000fc0df4003f041d000fc0964003f0001000fc1034003f052f000fc15dc003f004d000fc0bbc003f0215000fc0bcc003f0219000fc2fec003f0b11000fc1174003f039f000fc007c00ab06a7002ac0dec00ab0055004fc08ac013f008f004fc022c013f0091004fc2d7c013f05e7004fc1084013f0395004fc0564013f01d1004fc10f4013f0213004fc019c013f009d004fc3514013f0229004fc165c013f0c8f04874019e009a006780548019e014e0067847f817da00ab0007002ac1ce400ab0385002ac0e0400ab037d002ac000400ab0bfb002ac15dc00ab001f002ac233c00ab039f002ac0e7400ab0219002ac013400ab0215002ac117400ab0257002ac103400ab052f002ac0b5c00ab02ef002ac0bcc00ab0b11002ac027c00ab02cd002ac2b7400ab00a9002ac029c00ab0111002ac179c00ab08cb002ac033400ab00c1002ac1d8400ab08ff002ac0ba400ab03b1002ac17dc00ab0bb9002ac34fc00ab04ff002ac084c00ab04a3002ac0c2c00ab0723002ac1d0400ab0421002ac194400ab019701ca4007e073e001f81ce8007e0e72001f81c28007e0702001f81be8007e04ae001f82068007e0a5e001f82c48007e0b0e001f80268007e05ae001f81778007e05e6001f85888007e01aa001f856e8007e16c2001f80478007e0116001f80488007e021a001f80888007e0216001f81ca8007e11fe001f83b18007e013a001f82fb8007e0976001f84bd8007e00ce001f800f80156120e0055838c801560b2e0055824d8015606f6005581bb801560726005581e08015619a2068e8003c0004000f040d0003c10b4000f05770003c1a1c000f05890003c161c000f004d0003c0b5c000f02ef0003c0854000f02f30003c0864000f0bfb0003c2c44000f03970003c1364000f04110003c20b4000f045d0003c02a4000f00a70003c0444000f08ff0003c128c000f05f70003c12ec000f06490003c17d4000f0bb90003c084c000f06bd0003c1afc000f0b8f0003c1814000f00f50003c1e0c000f09b50003c1aec000f049f0003c122c000f02170003c037c000f02bd0003c0ff4000f023b0003c0d74000f069103e340006009a0001816b8000605de000181798000617f60001858880006071a000181c480006070a000181c08000606fa000180008001e09b2000781ad8001e04ae00078003801560d4e005581bd8015606fe005581c180156070e0055831e801560d8e0055832b801560c96005581c58015607c20055802a803a6045600e98047803a6011600e98048803a616be00e982f3803a6084200e98512803a601b200e98649803a6072a00e9813d803a60eda00e981dd803a60a5e00e984ad803a60c9a00e9837f803a617da00e985a2803a6021a00e98085803a60c9200e9832d803a6165a0564802ac2fec00ab0007002ac1a9c00ab037b002ac0dfc00ab0383002ac0e1c00ab038b002ac0f8400ab0001002ac136400ab064b002ac199400ab0659002ac195c00ab0259002ac095c00ab035b002ac0e3400ab0389002ac0e1400ab0381002ac0df400ab004d002ac0bbc00ab0215002ac0bcc00ab0219002ac2c4400ab00550074c293c01d303b90074c14bc01d300c30074c096c01d300e10074c03a401ef0229007bc263c01ef0275007bc076c01ef05e7007bc110c01ef0b7b007bc0f5401ef0337007bc062c01ef097d007bc043c01ef0135007bc04fc01ef0143007bc355c01ef0645007bc333c0725) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f839c8007e083a001f81c28007e0702001f81be8007e003e004b8025801560d4e005584678015606f60055802a80256045600958047802560116009580488025616be009582f3802560842009581ca8025613ce0095851280256066e0095839280256012a009f85b08027e021a009f80858027e11fe009f82fb8027e0976009f83248027e0426009f81608027e12f6009f81b98027e041a009f80168027e093e009f83b88027e02da009f84698027e0f0e009f811c8027e03de009f80c28027e033a009f80d18027e0726009f81978271a012b0a25004ac1ce4012b0bfb004ac1a9c012b037b004ac2d7c012b09e7004ac1034012b052f004ac0e54012b022b004ac15dc012b08cb004ac034c012b00d9004ac33340b2d005585fd801560096005583538015606f6005581bf80156070600558003801560e72005581c2801560702005581be8015600020055846780156003e0055820e8015604b20055812b801560aee005580268015605de0055810a8015605e6005585888015600aa0095812d80256012a009f80518027e0452009f848b8027e131e009f82cb8027e013e00c182f380306166e00c185bd80306165200c1801c80306080a00c182e080306179200c1810880306119a00c1851582bca013f0bfb004fc245c013f0229004fc095c013f0259004fc096c013f037b004fc0dfc013f0383004fc1ce4013f0385004fc0e04013f0215004fc2bc4013f033d004fc324c013f0cc5004fc027c0183) (ReplayFast.packedGroup 1 0x180268000605ae000181778000605e60001810c8000617f600018588800060002000782068001e0aee000782978001e000e001f812b8007e04b2))))
def a9 : List (Nat × Nat) := [(0,0xe0040010407601d), (51,0x1ac428206102080ec03a016)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f3002ac2c4400ab00a1002ac029400ab0c5b002ac1ca400ab0019002ac16b400ab099b02b24007e1622001f81ca8007e054a001f834d8007e0a5e001f80308007e14e6001f81dc80f820023038d0008c0e24002303850008c0004002300070008c24dc0023041d0008c095c00230a750008c0134002302ef0008c0bcc00230b110008c055c002301510008c02140023001f0008c026c00230011002ac1a5c00ab037b002ac0dfc00ab0383002ac196400ab0013002ac006400ab0cd7002ac152c00ab03bf002ac1cb400ab0d0103ac4004e05ae001381778004e1622001384778004e11da05648008c007c00230b110008c0bcc0023004d0008c0bbc002300010008c001c002302570008c1074002309370008c0214002300d50008c0544002301550008c055c002302190008c0154002303830008c0dfc0023037b0008c0304002302110008c0064002300130008c004401a704fb0069c063c01a700d30075c037c01d703e10075c197c01d706710075c144401b100df812c8037e04aa00df80748037e03ca00df80be8037e082a00de8074c201c01d30341068c4037e126e00df812b8037e04b200df812d8037e04aa00df85fd8037e1a2e00df868a8037e133e0d048069c063c01a7037b0069c24dc01a702570069c096401a7025b0069c026c01a70a750069c095401a702ef0069c085401a70bfb0069c2c4401a700cd0069c18fc01a7065f0069c19c401a705110069c0ff401a70a790069c306c01a708770069c21f401a70cf10069c2f7c01a70aef0069c2a4401a702ab0069c0a6c01a705050069c1cc413a500cd853a80336072a00cd812a8033617f600cd81f0803360fda00cd84988033619ea092c8060c00040183009b0060c0544018301550060c001c018302590060c29d4018302550060c0134018302d70060c0bbc018302190060c2c44018308ef0060c23b4018305630060c0f84018300c10066c0e54019b03a10066c0e4c019b01930066c0d04019b0d130066c0d2c019b09ef0066c284412e100c1858880306000200c1804d80306009a00c1816b8030611de00c180038030605de00c18476803060ac600c181bd80306126e00c1806a8030604ae00c1810c803060a5e00c1867d8030611f200c18018803060c4e00c183b080306168a0702802ac007c00ab0001002ac054400ab0155002ac055c00ab0007002ac096400ab0a75002ac0e1c00ab063d002ac1b1c00ab0657002ac1f3400ab038b002ac0e4400ab03e1002ac025400ab05eb002ac02e400a9009581c3802560716009581f0802560d8e0095831e8025614ea0095812a8025603260095843280256012a00c183f68030610d200c183c9803060e3a0d04804ac1b1c012b063d004ac0e84012b0393004ac29440fad00558003801560c960055831e80156070e005581c580156075e00558363801560f9a005581c88015600020055800f801560136005580a88015602aa005580ab80156126e0055812b8015614ea0055812a80156009a0055810c80156072a005582f5801560eba005582f6801560a5e0055867f8015614fa0055867d80156006200558084801560ec20055833f82002003f0b11000fc0bcc003f004d000fc0bbc003f0001000fc001c003f0257000fc1074003f0937000fc0214003f001f002ac0154012b0697004ac02540183037b0060c0e0c06fd0085816b8021600560085800b80216020200858341802160fba0085833c80216060a008580838021601e20085801c80216006e00858042803060aae00c18262803060ec600c183f581f7a012b0001004ac001c012b004b004ac018c012b0065004ac08a4012b039f004ac0544012b0157004ac0954012b0387004ac1b1c012b07cd004ac0e2c012b0391004ac0f84012b0083004ac33a4012b0807004ac2a0c012b028f004ac0a1c012b0d2901424020e14ea00838673817aa00ab001f002ac000400ab0007002ac24dc00ab004d002ac0bbc00ab02f3002ac2c4400ab00a1002ac006c00ab0383002ac339400ab037f002ac0dec0d2d001f80038007e073e001f80008007e02ae001f820e8007e04b2001f853a8007e04aa001f80268007e05de001f81798007e0432001f85fd8007e1622001f800f801560452005580328015600c6005580258015602b20055802a8020e0706008381bf8020e06f6008383a68020e0fce008385ab8020e191e0083827e8020e012a0083831f8020e0cbe008383388020e0a220083842f8020e00fe0083853c8020e081608aa803fc217c00ff02e1003fc086400ff009f003fc0ae400ff0763003fc00b400ff0373003fc020c00ff007f0060c059c0183022302284027e12ba009f810a8027e0ad2009f83988027e074e009f848c8027e043e08a4804ac29d4012b0395004ac2fec012b03e1004ac1fb4012b0c91049840156073e0055812a80156070e0055831e801560d8e0055869e8015607160055842e8015610be005585a68015607c200558673824ba009700610025c08a40097039f0025c055c0097038d0025c0e24009703850025c095400970bfb0025c13ec009707f90025c2954009703830025c0e1c0097038b0025c0f8400970b470025c33ac19cd001f80038007e073e001f80008007e126e001f806a8007e02a2001f80aa8007e02ae001f820e8007e04ae001f853a8007e04aa001f80268007e05ae001f81778007e05e6001f85888007e0142001f80548007e014a001f80538007e016a001f800d8007e0ec6001f80738007e07f6001f81c18007e010e001f82b18007e06fe001f81bd8007e14ee001f847c8007e170a001f81278007e072a001f81d08007e0726001f80f18007e03a2001f86688007e1162001f827e8007e195205048003c0004000f004d0003c0b5c000f02f30003c2fec000f0b110003c0e5c000f039b0003c30bc000f03e10003c0e2c000f03870003c0e0c000f037f0003c2964000f0aaf0003c0dec000f00a90003c029c000f00af0003c1a9c000f0acd0003c1284000f05050003c20f4000f0c070003c01d41429) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc1831e8030610ce00c183638030610be00c1812a80306169a0d3c802ac001c00ab039f002ac004400ab0001002ac24dc00ab0257002ac013400ab02d7002ac0bbc00ab02f3002ac2fec00ab0b11002ac0154018303830060c0dfc0183074b0060c13ec0183037b0060c0284018300190060c02a4018300a50060c02c40183099b0060c14f4018307630060c25dc018305630060c292c018303fd0060c021c01830b1903e84015605e60055853a80156126e0055800f80156073e005581c6801560712005581c28015604aa005585fd80156070e005581c58015607c2005581dc80156085a0055802a80306045200c180308030600d200c183fc8030619d605da802ac095c00ab02d7002ac0bbc00ab) (ReplayFast.packedGroup 2 0x1a700010069c001c01a7039f0069c015401a700110069c29d401a703870069c0e2c01a703e10069c0ee401a7042d0069c255c01a700c10069c24dc01a702570069c013401a702ef0069c0bcc01a70b110069c028401a700a90069c029401a700ab0069c31e418b5))))
def a10 : List (Nat × Nat) := [(3,0x1c4070010407601d), (8,0x35803800c204101f00ec03a011), (9,0xd6065d0e2818408203000e806402200e), (15,0x1c507f03801800ae03f018009e04101f00f0032011), (37,0xd601c5070030015c0810308104062011), (42,0x6b0070030015c04101f00ec03a011), (63,0xba0554072033c1740b605802bc15a0a9047021007c03c01d80e006e02000e8064022004), (65,0xe7e65d0e283f81800810380104062011), (66,0x174081030813c08a03e01e00ec07002000f8074032011), (74,0x358197438a0ff070030413e08103e01e00e0041), (79,0x1740aa80e406782d81600af056827010803e01c00dc06402000c8044014004), (96,0xd6065d0e283fc1c00cf057827c102041), (102,0xd5e0fe070033818a0c105782040e0041), (105,0xd6065d070030008203e01d80c003a011), (111,0x376974038a0ff070030415e09f04e020408201e), (116,0x6ed078038018a0c10578270102041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17804b8005e08ba001780038005e073e0017802f8005e14ea001781f08005e0a9e001784f88005e05620017849b8005e01aa001780498005e04560017820e8005e04b20017816b8005e05de001785888005e02b2001785a88005e0022001781c18005e16de001781bf8005e194a001786518005e06f6001782828005e0a06001785488005e001a001784e98005e13ee0017829d8005e0426001781838005e00620017821e8005e0ec20ad28008c09640023063d0008c1b1c002306570008c102c11810009800080026000e0009849b8002604b20009812b8002614ea0009812a80026009a0009817780026042a00098179800260432000985fd800261622000980088002600aa0009804d8002604b6000980048005e0046001781c18005e06fe001781bd8005e002e0035831f800d60cbe00358338800d60cea0035801b800d610320035834b800d60056003583db800d60f2a0035834d800d613020035801f800d61a1a0035811d800d6006a05c0801bc0004006f0007001bc24dc006f0675001bc1444006f0671001bc197c006f063f001bc0dfc006f037b001bc095c006f0259001bc096c006f009b001bc1074006f0a75001bc0134006f02d7001bc0bbc006f0215001bc0864006f0b11001bc1c94006f0063001bc063c006f00d9001bc0a64006f069b001bc1b54006f054b001bc189c006f0031001bc033c006f0799001bc1c0c006f0585001bc0ff4006f0731001bc0c1c006f02cb001bc13f4006f0681001bc27f4006f09bf001bc1e2c0191001780118005e0706001781bf8005e06f6001780048005e00020017802a8005e0136001780088005e000e0017849b8005e04b20017853a8005e04aa001780268005e05ae001781778005e042a001781798005e0432001785fd8005e1622001781f08005e1496001781dc8005e01d2001780318005e085a001780be8005e0d2e001784ab8005e17e6001780158005e002e0037801b800e600060039801f800e60476003982e0800e60f7e0039801c81d8a007f0879001fc31b40e090003816b8000e0006003f80058145a006f0259001bc095c006f01a7001bc06a4006f0951001bc2bd40f6d002380048008e00020023802a8008e0136002380088008e000e0023849b8008e04b20023853a8008e0432002381c38008e0c7a002383638008e0cae002383258008e0716002381f08008e01d20023805c8008e0322002380658008e002e0023853d8008e006a0cf88004c0004001300550004c026c001300110004c001c001309370004c10740013004d0004c2c440013003f0004c0e0c0013037f0004c13ec0013037b0004c002400470023001bc1a5c006f002b001bc23ac006f0981001bc199c006f0031001bc00a4006f0081001e4008e1622002380268008e05de002380008008e14ea002380038008e126e0023804d8008e0c7e0023833a8008e0a1e0023832f8008e09e600238011800de072200378288800de0ce2003781bf800de06f60037812c800de04aa0037810a800de043200378432800de032600378031800de10820037801b802fe148a00bf838c802fe009e00bf81bb802fe12e600bf83ab802fe0d2a00bf8684802fe02a60296801bc064c006f0019001bc19d4006f0799001bc19c4006f065f001bc18fc006f02d7001bc1b54006f0627001bc0ff4006f0029001bc1614006f02c9001bc1284006f05af001bc13f4006f0be3059d4008e0032002383cc8008e05ae002384ab8008e0d36002381ed8008e0c4e002381fe8008e0b5e0023816481612001300010004c001c001309370004c0e0c001304fb0004c00640013037f0004c0dec0013009b0004c1074001302570004c0134001302d70004c0bbc001302150004c0bcc001302190004c2fec00130b110004c0f8400130a4b0004c018c001306970004c00ac001308eb0004c2604001300050004c1ffc001300090011c002c004706d30011c2c6c00470023001bc00dc10350063853a8018e0772006382168018e12ae006382978018e01360063812c8018e11ce0063802d8018e06c6006384f78018e16e60d04802dc064c00b70865002dc153c00b7004f002dc201c00b70973002dc0d0400b7034b04b84013e0326004f84328013e14ea004f812a8013e10d2004f86328013e029a07d6801fc0154007f0011001fc0e34007f0389001fc0e14007f0381001fc0004007f0007001fc24dc007f0a75001fc0134007f02ef001fc0854007f0219001fc2c44007f0387001fc18f4007f06c7001fc195c007f0659001fc1994007f064b001fc1984007f00fd001fc0e2c007f0031001fc00a4007f0035001fc016c007f03e1001fc1d8c007f03b9001fc10b4007f05d7001fc255c007f003f0027c0efc009f07290027c0dec009f054b0027c2ab4009f07310027c1424009f0bd90027c0cdc009f08650027c22dc1a45003f83a9800fe10da003f81f0800fe0772003f8000800fe0136003f8003800fe126e003f8588800fe0032003f8478800fe0d5a003f8525800fe0f62003f823d800fe091a003f84c2800fe009e003f801f81bda00ab0011002ac000400ab0007002ac24dc00ab0255002ac013400ab0215002ac086400ab0bfb002ac0e7c00ab00550031c034c00c703830031c0dfc00c700bf0031c08a400c700690031c019400c700630075c1d3401d707e70075c03ac01ef03e1007bc143c01ef065f007bc19c401ef0511007bc13cc01ef085f007bc1c5c01ef0391007bc03dc01f30867007cc2d5401f30b570382403de073e00f7853a803de17f600f78669803de192205ea8075c096401d702550075c2fec01d703b90075c1b7401d70c910075c341401d703430676402fe070600bf81bf802fe06f600bf8003802fe009a00bf8177802fe05e600bf8588802fe014200bf8054802fe014a00bf8053802fe016600bf805a802fa01a700550069c001c01a7039f0069c004401a700010069c29d401a702550069c0e1c01a7038b0069c0f8401a703b90069c10b401a709570069c034c01d700690075c33a40db9) (ReplayFast.packedGroup 4 0x1785888005e000e001780268005e05de001781798005e17f6001780048005e0d4e001781bd8005e06fe001781c18005e0142001785e38005e016a001780588005e0152001781cf8005e04320017810a8005e08ba001783328005e0cb20017832b8005e0c7a001781c68005e0712001781c28005e0702001781be8005e00020017849b8005e083a0017853a8005e1a3a001785e58005e072a001783498005e1022001783e38005e10060017858b8005e165e001780168005e0d720b808004c0e34001303890004c001c0013041d0004c000400130a750004c09540013004d0004c0854001302190004c2fec00130009000bc025c002f045d000bc0e7c002f005f000bc00d4002f03e1000bc005c006f03b9001bc10b4006f0957001bc008c006f0921001bc2764006f063d001bc1b1c006f086706364008e012e002381cf8008e03d2002381158008e04aa002380608008e03a2002385b78008e19ba002382208008e03da0d04800bc001c002f041d000bc0024002f0219000bc2fec002f004d000bc0854002f0001000bc025c002f045d000bc0e7c002f0035000bc024c002f0937000bc29d4002f0255000bc005c0045003581c5800d60ce200358288800d6070e0b768011c08ac0047038d0011c0e24004709210011c27640047063d0011c1b1c004706590011c004c0047071f066b4005e0002001780ab8005e0432001785fd8005e009a0017810a8005e0012))
def a11 : List (Nat × Nat) := [(1,0x3c018008003a01a00c804401c005), (4,0xd600e002080ec03a011), (8,0x6b032e87141e20ee06782f814009f), (11,0x1ac01c00c004f816808203e01d80c005e01d), (17,0x1bb4d601c507f83801740af04f820408203f), (31,0xc6810007f83901bc0d40578278138098048013c07c03b), (39,0x76b07f83c41c80d4060827c102041), (45,0xed66ed07f83901c00d4060827c102041), (49,0xdda1c5070030413e09c04c02040c0041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a7002ec0e7c00bb01e3002ec0e4c00bb0739002ec0e1400bb041d002ec096400bb01d1002ec334400bb005d002fc08a400bf0415002fc00e400bf09cd002fc1bd400bf0c6f06a14017617f6005d810c801760002005d812a80176000e005d849b801760012005d849380176081a005d8297801760aee005d80aa8017602a2005d853a80176072a005d80ab801760b2e005d802a80176002e005d8210801760e72005d81c2801760702005d81be80176119e005d812b80176009a005d816b8017605de005d8179801761622005d805080176163e005d805480176014e005d85a1801760946005d81fe801761772005d807a8127a00ab0393002ac096400ab0257002ac2fec00ab025b002ac0d0400ab034b002ac344c00ab0a11002ac338c00ab0869002ac1c7400ab019b002ac264c00ab070d002ac25d4086d001785888005e05e6001780268005e05de001780008005e000e0017812b8005e083a0017849b8005e0012001782bb8005e010a001780ab8005e0b2e0017839c8005e070a001781c08005e124e0017812c8005e04aa001781cf8005e00aa0017834b8005e06f6001781bf8005e07060017800b801760452005d803280176007203ba802ac001c00ab039f002ac002400ab040d002ac14bc00ab0001002ac15dc00ab0151002ac0e4c00ab0157002ac165c00ab0a75002ac0e5400ab0927002ac162400ab041d002ac095c00ab0255002ac013400ab02ef002ac085400ab02f3002ac2c4400ab0cd1002ac015400bb00a1002ec005c00bb00a9002ec019c00bb0383002ec1d8c00bb0b43002ec0dfc00bb04fd002ec0dec0e61005586688015603a2005580f18015604b2005581148015600c20055803280156082a005584928015613260055801c80156036e0055820b80156139a005586378350a0073034306764005e000e001781cf8005e00020017849b8005e0012001782bb8005e01aa001782068005e0a5e001780a88005e0726001780ab8005e0b2e0017853a8005e072a0017839c8005e070a001781c08005e124e0017812b8005e04aa001780268005e05ae001781778005e05e6001785888005e0142001780548005e014a001780538005e0ec60017847f8005e01ce001781fd8005e010e001783238005e0f82001784838005e000a03ba8004c0004001300070004c24dc0013041d0004c09640013004d0004c0bbc001302150004c086400130bfb0004c2c440013038d0004c0e24001303850004c0e040013037d0004c0024002f06a7000bc0dec002f037f000bc0e0c002f0387000bc18f4002f0657000bc1964002f0665000bc0e2c002f03e1000bc00e4002f0017002ac09dc00ab0a4f002ac0ee400ab086d002ac015400bb009b002ec018c00bb05e7002ec2ca400bb0b7b002ec0f5400bb05c1002ec0cdc00bb005d002fc326400bf0263002fc04a401d1005580048015600020055853a8015617f60055810c80156009a0055810a80156000e005581c6801560712005581c2801560702005581be801560d4e005581bd8015606fe005581c1801560c7a0055832b8015600720055800b8015604f60055836380156126e0055820e8015604aa005581778015605e60055822e80156073e005584338015600aa005f80608017e18da005f82f38017e164e0420802ac0e7c00ab0a75002ac2fec00ab027b002ac1a9c00ab037b002ac0dfc00ab0383002ac0e3400ab0389002ac0e1400ab0937002ac095400ab0055002fc08a400bf0069002fc1fe400bf0ceb013a40156073e00558588801560142005580588076200730bfb001cc08ac00730097001cc023c0073008b001cc11740073039f001cc179c0073089b02104005e17f6001780048005e0d4e001781bd8005e06fe001781c18005e000e001780008005e126e001783268005e02a2001780aa8005e02ae001781c38005e0716001781f08005e0d8e001783e68005e0c96001783328005e0cb20017832b8005e0c7a001781c68005e0712001781c28005e0702001781be8005e083a0017812a8005e009a001781778005e042a0017800b800e6006e0039804a800e60bce00398541800e616520039853f800e616f600398434800e60f5200398682800e6031a0996801bc24dc006f0257001bc0964006f025b001bc026c006f0bfb001bc1a9c006f037b001bc0dfc006f0383001bc0e1c006f038b001bc29d4006f0395001bc03341a49001785fd8005e0012001783538005e06f6001781bf8005e0706001780038005e00020017849b8005e0c9a001780a88005e070e001781c58005e07c2001783638005e0f9a001783258005e0cca0017832c8005e0cae0017831e8005e0afa001781bb8005e071a001781c48005e070a001781c08005e06fa0017820e8005e009a0017816b8005e05de0017810a8005e1622001781cf8005e002e003782f3800de005600378541800de16520037853f800de16f6003783ee800de1a0a00378498800de072600378586800de0d3a0037807882532002f0007000bc0e7c002f0001000bc0544002f0bfb000bc0024002f06a7000bc0dec002f037f000bc0e0c002f0387000bc0e2c002f03e1000bc195c002f06c7000bc18f4002f038d000bc0e24002f0385000bc0964002f0a75000bc005c006f0229001bc00d4006f0b51001bc0304006f0d3d001bc102c006f08af0141400d60452003581cf800d602ae003581bd800d606fe003581c1800d6070e003581c5800d607c20035812c800d604aa003585fd800d60ff20035837a800d6168e0035820582f9a002f0007000bc0e7c002f0219000bc2fec002f004d000bc0854002f045d000bc0024002f06a7000bc0dec002f037f000bc0e0c002f0387000bc0e2c002f03e1000bc192c002f06c7000bc15f4002f0377000bc0e34002f0389000bc0e14002f0001000bc29d4002f02d7000bc0bbc002f02f3000bc2c44002f00a1000bc02a4002f00a7000bc1d84002f0017001ac0efc006b085f001ac2d44006b00c1001ac0044006b0395001ac0654006b069d001ac128c0841) (ReplayFast.packedGroup 3 0x1ab042d4005e00020017853a8005e0012001782068005e0a5e001781ca8005e0aee001780ab8005e0b2e001780038005e04320017812a8005e126e001784938005e02aa001780a88005e00aa001781cf8005e03c6001781c98005e06aa0017839c8005e070a001781c08005e06fa0017820e8005e009a001781778005e042a001785fd8005e002e005d83538017606f6005d81bf801760706005d802e8017e0bce005f85bd8017e0676005f80f68017e0ece005f85f88017e0b420430802ec2fec00bb0219002ec000400bb0255002ec001c00bb0937002ec002400bb0927002ec103400bb052f002ec15dc00bb0155002ec054400bb0a75002ec0e5400bb0157002ec165c00bb0055002ec005c00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9849b8002600120017839c8005e081a001782bb8005e124e001782978005e02ae001780aa8005e02a2001781ca8005e0b2e001781c98005e06aa0017802a8005e073e001780f18005e002e005f81158017e00ba005f80e88017e10ce005f84908017e17e209d8802ec110400bb0709002ec19dc00bb01eb002ec07c400bb01f3002ec216400bb) (ReplayFast.packedGroup 0 0x1810c8000600020007812a8001e14ea000780038002604ae0009812c80026083a))))
def a12 : List (Nat × Nat) := [(0,0x70010407601d), (26,0x6362e887141c80e006a030015c0840408184082031), (27,0xd601c507f03801820810380104076010), (28,0x4001f20f106783141600a9), (42,0x76b0e284001fe0f9078838018209c03e01e009e041), (46,0x2000ff07e83e41e20ee06f031417c045)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf836e8033e11e600cf85d88033e10ae00cf84db8033e188a00cf830b8033e085600cf81e78033e078e00cf824b8144a01970b110065c0bcc019706f30065c051c0197004d0065c00bc0197090103d740326162200c983bc8032607c200c9837980326028e00c9805880326073200c981cb8032605de00c981df803260c3600c983c780326081e00c9805f80326038600c985d182e6a017f06dd005fc0eac017f0531043640186072e006180958018605ae00618588801860ef20061817980186158a0061837980186024e006180538018601520061817780186042a0061834a80186177e0061860580186157e006185c28018606ee006183988018609ca0061851f8018600c200bf8239802fe004209608050c0004014301cb0050c0e6c014303470050c0e1c0143038b0050c2c440143004d0050c0bbc014302f30050c2b14014306f30050c02a4014307630050c0734014300690050c12c4014301270050c0e34014303890050c0e14014304d90050c213c014302d70050c14bc014307ed0050c23e4014305330050c2ed40143037b0050c1c64014303bf0050c0ddc014301590050c024c01430afd0050c074c014300950050c026c0143023f0050c2adc0143085f0050c28a4014300db01d64026e070e009b81c58026e071a009b83188026e012e009b842f8026e1452009b84518026e075a009b81d28026e07e2009b82b98151a012f0357004bc1cfc012f0849004bc0eb4012f0243004bc036c0ba5009581cd802560312009580fb80256118e085a8049c0e1c0127038b0049c1f3c0127052f0049c0f840127038f0049c12c401270b110049c0bcc01270ac50049c1bcc012701470049c029c0127038d0049c213c0127039b0049c0e5c0127004d0049c0b5c012702ef0049c08cc012703590049c0214012705a30049c166c012702450049c18c40127011b0049c2adc012700dd0049c036c012703a50049c0eb4012705990049c0ed4012701af01fb40216009a0085816b8021605e600858588802160eee0085834e80216005e0085818681eba0103052f0040c051c010300a90040c0e5c010302d70040c0bcc01030b110040c1de40103012b0040c2e6c010306310040c12740921006981cb801a605ae00698053801a60942006981fa801a60e460a9a8033c000400cf04d90033c229c00cf00630033c116c00cf01cb0033c0e6c00cf03470033c0e1c00cf038b0033c0f8400cf054f0033c073400cf0b110033c0bcc00cf0ac50033c1bcc00cf00b50033c029c00cf00a90033c1acc00cf038d0033c0e6400cf004d0033c0b5c00cf02ef0033c0e5400cf075d0033c14bc00cf0a8b0033c2e6c00cf03a50033c2b0c00cf002f0033c127400cf05c30033c06d400cf05c50033c139400cf03670033c0eb400cf072b0033c083c00cf02230033c078400cf07750033c115c00cf0a070033c14ac00cf01b104064018e070e006381c58018e0002006380e68018e1622006381798018e158a006383798018e014e006380548018e09b2006384538018e071a006381c48018e070a006380268018e05ae006381778018e0372006380048018e002e006380038018e00be006381d08018e1516006381d28018e00ce0063803181d3a00cf038b0033c000400cf01cd0033c12c400cf0b110033c0bcc00cf0ac50033c1bcc00cf00ad0033c02a400cf038d0033c0e2400cf03850033c013400cf02ef0033c089c00cf08830033c056400cf01e70033c21fc00cf017b0033c2a6c00cf03ad0033c2afc0dbd006385888018e05e6006385628018e0de60063805a8018e109e006381cc8018e009a006381778018e072e0063826c8018e0002006384538018e00be006381d08018e1756006383dc8018e1532006380048018e0372006380e68018e015e006385748018e0702006381cd8018e047a006385fd8018e00c6006781bd8019e077e0067830d8019e1882006785298019e001a0067811c8019e13560067812182a3200c7004d0031c0b5c00c70b110031c136400c700010031c229c00c7005f0031c0e8400c707790031c0e5c00c702f30031c2b1400c706f30031c029c00c704a10031c02a400c707630031c02bc00c700ad0031c0bbc00c702150031c086400c706950031c0ddc00c700630033c0efc00cf00650033c1c6400cf0c070033c0b4c00cf09e506024019614b6006581fe801960c2e0c028031c000400c701cd0031c2c4400c702f30031c2b1400c706f30031c051c00c700b10031c136400c703990031c0e5c00c7004d0031c0bbc00c7061b0031c1e3c00c709d10031c06b400c70a95054d4018616220061817980186158a00618379801860a66006185cd801860e320ac2802fc2c4400bf02f3002fc2b1400bf06f3002fc02b400bf0381002fc000400bf004d002fc0b5c00bf02ef002fc086400bf0a63002fc23e400bf037b002fc017c00c3017b0030c2094077d005f85888017e158a005f83798017e09b2005f84278017e072e005f81778017e174e005f83218017e0b4e005f85328017e1206005f800281eaa000f03870003c0e2c000f03e10003c153c000f0b110003c0bcc000f0ac50003c1bcc000f00a70003c02a4000f04d90003c0004000f08a70003c0e34000f004d0003c0b5c000f02ef0003c0e54000f075d0003c14bc000f0a8b0003c2e6c000f0007002fc0e9400bf0237002fc00bc00bf05c3002fc2a3c00bf04df01d64005e070e001781c68005e05ae0017800b8017e08be005f811c8017e038a005f83e480eb2002f0235000bc0704002f054501d24002607c2000982a780026109a000985888002605e600098562800260de6000980a38002609b20009800080026114e000980268002617ee00098100800260a5e00098003800260b06000981d18002617360009801780026120207ae8003c0f84000f054f0003c2c44000f02f30003c2b14000f06f30003c0504000f00a70003c02a4000f04d90003c0004000f08a70003c2ba4000f084f0003c0e64000f03970003c0134000f075d0003c2a4c0bd9) (ReplayFast.packedGroup 4 0x24e1622009382c18024e070e009381c58024e07c2009382a78024e109a009380268024e05de009381798024e158a009383798024e0152009383b18024e0002009380e68024e00d2009382588024e024e0093826c8024e114e009381c68024e0712009381c28024e109e009381cd8024e05ae009382978024e0fda0093847c8024e0a66009385da8024e0102009381bd8024e0e32009381d18024e077e009381bb8024e068e009380ac8024e0126009b804a8026e0142009b82338026e013600cf81ab8033e156e00cf842f8033e145200cf806d80eb2014302390050c0724014307c901d64026e070e009b81c58026e0c62009b82198026e013600a1812180286046205d28049c0e1c0127038b0049c0f840127054f0049c2134012704d90049c0004012708a70049c2c44012705830049c0134012702f30049c2b14012706f30049c0204012703a30049c071c0125006781c38019e0716006780318019e1622006780268019e05de006781798019e158a006783798019e0152006783b18019e0002006780e68019e00d2006782588019e072e0067816b8019e014e006782508019e028e0067805a8019e015e0067826c8019e114e006785748019e0436006781c68019e0712006781c28019e0702006784278019e07320067811e8019e08b60067803380286014200cf81d08033e0f7200cf85d58033e0ef200cf854c8033e00c200cf81bd8033e019200cf80658033e1736))
def a13 : List (Nat × Nat) := [(3,0xd6065d0e204001fc0de06782000fc04101f00ec03a011), (4,0x1abc38810107f03c410004101f00ec03a011), (11,0x1ac0cba11c08c04001c20de06a83400760380100074032011), (47,0x3b51abcc6c1c4078827c10007f02080ec03a011), (48,0xd5e5d02aa87101e008003f81e408202200e806402200a), (49,0x6b032e87101fc0f1067827c10004101f00ec03a011), (50,0x17e0aa81c409604a023811807880e006002000e8064014006), (51,0x6b032e87102020fe067827c10004101f00ec03a011), (52,0x2aa07102820de067827c07002000e806402200a), (64,0x3b51abc38814104001fc0f207102080f803a019), (66,0x3b5169c23008002f815008203e01d80dc06001d), (73,0x1da8d6065d0e204001e00cf04f82000fe04101f00ec03a011), (74,0x1c407e83ec1bc0d406782bc13e03b), (75,0xd6068707e83e81ca0e106e030017808003881b808203e01e00e0060011), (80,0x1ac0d0e11c07e83841ba03b0100074032011), (95,0x3a09abc1e0070), (100,0xed66af31b17e43880fe07802b810007f03c810407c03c01d80c0032014), (101,0x38808003f81e40b604101f00ec06001d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe981bf803a606f600e9847c803a6180e00e98605803a6177e00e981c5803a60a0a00e98563803a610d600e98573803a601d200f18523803c60c0600f185c7803c6098e00f18283803c60a2a00f182f8803c601d600f1827c803c60a8a00f18513803c601c605548075c0e6c01d703990075c2ae4103d00e981c5803a6162200e98179803a6158a00e983b4803a6014e00e98054803a609b200e98208803a6109e00e981cd803a6073200e981cb803a6009a00e9816b803a605de00e98000803a6144600e983dc803a6175600e9827c803a600ce00e980da803a605aa00e982a6803a609a200e98105803a60a0e00e982f88207a01270b110049c0bcc0127004d0049c00040127023d0049c2ba4012700070049c0374012706b30049c2b14012707690049c02a4012704110049c0e6c012703990049c0e1c012700930074c028401d301f90074c1c84095d00dd84d180376134206e88003c2c44000f004d0003c0bbc000f02f30003c2b14000f07690003c02a4000f07630003c0004000f01cd0003c01a4000f00d50003c02bc000f00a70003c1364000f08a70003c0e6c000f02d70003c001c01bb0255006ec29d401bb0923006ec24d401bb0acd006ec1d7401bb01b9006ec1cac01bb0a8b006ec003401bb0a53006ec20f401bb0755006ec08e401bb0075006ec2a3401bb024302274001e1622000781798001e158a000783b48001e028e000780a08001e01520007826c8001e0002000784538001e0822000784278001e0732000781cb8001e047a000780268001e05de0007800380376081a00dd8623803760a5e00dd81d0803760f7200dd85d580376121605268067c0de4019f037b0067c0dfc019f03830067c0e1c019f038b0067c033c137100d580698035606ee00d582a780356108207188069c153c01a703e10069c0e2c01a703870069c0e0c01a7037f0069c0dec01a708f7034a4033e0b1600cf81c68033e071200cf81c28033e070200cf81be8033e10da00cf818981a4a01370a2503594008616220021817980086158a0021837980086014e0021805480086109e002181cb8008605ae0021817780086042a0021860580086157e00218448800860e620021827280086156e00218010811ca012703870049c0e2c012703e10049c153c0127084d0049c001c012700630049c2c440127004d0049c0bbc012702f30049c2b14012706f30049c02a4012707630049c0004012701cd0049c01a4012701410049c02bc012700a70049c1364012708a70049c0e34012703890049c0e14012703810049c0e6c012703990049c0e5c012702d70049c14bc01270c750049c23e4012705330049c1c64012703770049c024c013703a3004dc185401370b8f004dc183c013703ad004dc1a74013701b3004dc2e4401370027004dc17f40137021f004dc11cc013704a9004dc08d40137020b004dc0014013703a5004dc0eec01370339004dc2b8c01370ab3004dc2164013705f1004dc295c013705cf02e24024e070e009381c58024e1622009380268024e05de009381798024e158a009383798024e0152009383b18024e0002009380e68024e00d20093847c8024e06f6009380038024e00c60093863a8024e0a5e0093805a8024e014e009381c68024e0712009381c28024e0702009381cd8024e0732009381cb8024e05ae009385458024e1736009381d28024e005e0093824e8024e0b86009380da8024e0b8a009382728024e06ce009381d68024e077a009381078024e0446009382f88024e068a009382618024e10b2009384318024e035e009380f78024e12b2009382fd8024e02b2009385c680efa00c700010031c073400c7004d0031c2c4400c702f30031c2b1400c706f30031c02a400c707630031c02bc00c700ad0031c029c00c706b30031c0e6c00c703990031c0bbc00c70a350031c06e400c701e30031c07f400c7003b0031c269400c7001701c14001e1622000780268001e05de000781798001e158a000783798001e0152000783b18001e0002000780e68001e00d2000782588001e028e000780588001e015e000780538001e09b2000784538001e0436000784278001e0732000781cb8001e047a0007816b8001e042a0007810c8001e17f6000780038018e0706006381bf8018e06f6006385df8018e180e006386058018e152e006384368018e0a0a006385638018e0e8e006380318024e0c36009383c78024e003a009381d08024e0f72009385d58024e0ef2009380658024e173e009382868024e092e009382078024e104203aa800ec02c4003b0147000ec1e3c003b0397000ec029c003b04a1000ec049c003b039b000ec0e64003b0c75000ec164c003b011f000ec11cc003b03e7000ec1f84003b08f5000ec00741045006383a38018e177e006385888018e05e6006385628018e0de6006380538018e01520063826c8018e0002006384538018e109e006381cc8018e072e006380268018e05ae006381778018e072a0063860d8018e10d6006383dc8018e1516006385d58018e0eaa006380da8018e00ce006382ab8018e1386006380318024e046a0093811c8024e08b6045e8033c302c00cf0bbf0033c013400cf0b110033c0e5c00cf02d70033c0bcc00cf0ac50033c1bcc00cf00a70033c128400cf00a90033c1d8c00cf04d90033c000400cf07190033c155400cf03770033c00bc00cf0ac1034a4018e014e006380548018e05aa006382a68018e12920063836f8018e0416006381078018e181a06988003c0004000f01cd0003c2c44000f02f30003c2b14000f06f30003c051c000f00b50003c029c000f00a90003c1364000f08a70003c2ba4000f038d0003c213c000f03990003c0e5c000f004d0003c0b5c000f02ef0003c0e1c000f00630003c0e2c000f00670003c001c01270093004dc0e840137074f004dc1ee401370a8b004dc2eac01370779004dc032c013700a1004dc2a64013703a5004dc2e6c013701b5004dc1b740137045f004dc23cc01370235004dc155c0137097f004dc10a407a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf780e6803de00d200f780a0803de015e00f78208803de109e00f781cd803de073200f781cb803de070e00f781d2803de071600f780da803de152600f782eb803de0dba00f78267803de085600f781d6803de004200f78078803de077600f7807a803de077a00f782f8803aa01eb05cf041e403c6158a00f18588803c6000a0ad08074c094c01d303990074c094401d30ba505c54024e000e009385888024e05e6009380268024e00020093811e8024e15d20093806e8024e00c6009381778024e158a009383b48024e0152009383b18024e039a009380348024e01aa009382588024e072e0093816b8024e014e009382508024e015e0093826c8024e114e009381cd8024e130e00938049803a60706) (ReplayFast.packedGroup 2 0x3de009a00f7816b803de162200f78179803de158a00f783b4803de015200f78049803de000200f78003803de01d200f781c9803de0c0600f7826c803de114e00f781d0803de064200f78053803de05de00f78545803de047a00f78574803de01ba00f781c6803de071200f781c2803de070200f78031803de0ec6))))
def a14 : List (Nat × Nat) := [(3,0xe203f819e09f02080ec03a011), (14,0x1da8aaa1c40a083c010007f03500f807603801800bc04001900a0044014004), (16,0x3819abcba05550e202000f2071035019808202200e806402200a), (49,0xd601c407f83c419e09f02080ec03a011), (51,0x3a01740aaa1c403c81580a804101d8074024011), (73,0x76a0e2033c13e08002080ec03a011), (77,0x2fc13e04e), (103,0xb52073), (105,0xe7c5a7), (106,0xe7c555), (110,0xd621c40bc03fc10006001e008003a019), (116,0xed61c407f83f41c20cf), (117,0x3880ea070834019e0cd06482b415209f), (120,0xe202000f207102080a4032011), (122,0x5f025811c05d82000fa07101e00ec06002d0100074032011), (123,0x65d0e2033c13e08002080ec03a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f0034c172400d304d10034c2b0400d304cd0034c0dec00d30a9d0034c0ffc00d30a970034c1dcc14750061858880186109e006181cc8018605e6006180268018605de006181cb80186158a006183b48018617560061826c801860822006183dc8018601960061829380186071a006181c480186070a0061816b80186014e00618250801860152006183b180186028e0061805a801860162006180578018615d2006183c68018600020061811e8018617360061854c801860dba006186108018600c200698078801a6183e0069830b801a6136e006981e5801a6078e00698289801a60a5a0496800ec017c003b0081000ec0354003b0007000ec0134003b0b11000ec0bcc003b0ac5000ec1da4003b00a9000ec1d8c003b00af000ec029c003b04d9000ec0004003b08a7000ec1044003b0399000ec0e5c003b02d7000ec0bbc003b0215000ec0864003b0bfb000ec01a4003b0c75000ec1d74003b006d000ec0e2c003b0387000ec0e0c003b037f000ec0dec003b0c0b000ec2a5c003b061b000e401b60a5e006d8206801b6071a006d81c4801b6070a006d815a801b60102006d8003801b61622006d8179801b6158a006d83b4801b6028e006d8093801b60152006d8208801b60736006d81cb801b6009a006d816b801b611f2006d829b801b61372006d8299801b6176a006d81bd801b606fe006d81c1801b6070e006d81db801b601ae006d82b7801b6023a006d8240801b600da0093860f8024e107a009383788024e00f203ee8036c013400db0b110036c0e5c00db02d70036c0bcc00db0ac50036c1da400db00a70036c128400db00a90036c1d8c00db01470036c02b400db04d90036c104400db03990036c001400db06c30036c0f5c00db060b0036c01b40fe50081835980206009a0081858880206072e0081816b8020605e600818562802060ed20081805380206094200818054802060ec6008180528020609b200818208802060002008184b5802060ad2008181fe80206042e00818305802060016008181098020608f2008181088119200d3052f0034c013400d30b110034c0e5c00d302d70034c0bcc00d30ac50034c1da400d300a70034c128400d300a90034c1d8c00d301270034c02cc00d300b10034c02bc00d304d90034c104400d3084f0034c0e6400d302ef0034c085400d302190034c2fec00d307b90034c2eac00d300690040c31d4010300810049c0e2c012705010049c0e1c012700d70049c0e0c01270ab70049c0dfc0127037b0049c302c01270bbf0049c2a5c0127086b0049c006401270bcb0049c019c012705bf0049c26cc11e9008180268020601e20081806a80206109a0081829780206081a008181c6802060712008181c2802060702008185888020605e600818562802060ed2008180a080206016a00818053802060152008185748020609b20081820880206109e008181cc80206072e0081816b8020605de0081847c802061526008185cd802060102009381dd8024e06ea0093824e8024e005e009381b38024e08e2009382688024e0b8a009381118024e041e0093834c8024e0e560093819681daa00d30b110034c0e5c00d302d70034c0bcc00d30ac50034c1da400d300a70034c128400d30ac30034c15a400d303fd0034c2e6c00d3000b0034c0fe40a01005f85888017e05e6005f85628017e0ed2005f80a38017e0282005f80548017e09b2005f80008017e114e005f82088017e109e005f81cc8017e072e005f80268017e05de005f81238017e00be00698206801a60a5e006981d0801a60f72006985d5801a612160526802fc00ec00bf0383002fc0e1c00bf0007002fc2c4400bf02f3002fc2b1400bf0769002fc051c00bf00a9002fc136400bf0001002fc229c00bf0411002fc0e6c00bf0397002fc013400bf02d7002fc0e3400bf0389002fc0e1400bf03b7002fc017c00d3074f0034c0e8400d303950034c04ac00d303710034c093c00d300790034c176400d304d101d64017e0076005f81c18017e070e005f81c58017e1622005f81798017e158a005f83b48017e09b2005f80008017e114e005f80268017e05de005f810c8017e14c6005f806a8017e00be0069803181d720077004d001dc2c44007702f3001dc2b1400770769001dc02a400770763001dc02bc007700ad001dc029c007702ef001dc00ec00d3022700a54018e0a5e0063815a8018e0702006380268018e1622006381cb8018e05ae006381798018e158a006383b48018e014e006382508018e0152006383b18018e016a006380568018e15d2006382088018e05de0063847c8018e1736006382998018e1372006380178018e0b8a006384818018e104e006380028018e0e92006383768018e172a05ba8003c0134000f0b110003c0bcc000f0ac50003c1da4000f00a90003c1d8c000f04d90003c0004000f08a70003c0e64000f02ef0003c0734000f00690003c0354000f00070031c024c00c702550031c1cf400c70acb0031c018c01ef0ba504024024e000e009385888024e009a009381778024e05e6009385628024e0ed2009380548024e0ec6009380008024e039a009380348024e0962009380578024e014e009385748024e09b2009384538024e0822009384278024e0736009381cc8024e072e0093811e8024e05ae0093810a8024e01ba009380318024e012600f781d0803de151600f78074803de072600f78190803de0c0600f7830c803de01ee00f9816c803e6070600f981bf803e606f600f98603803e6181600f98282803e6158e00f98398803e608e600f98105803e6004200f981c5803e60a0e00f9828a803e609f200f982f88207a004304110010c2c44004302f30010c2b14004307690010c0134004300a90010c1d8c004304d90010c213c004303210010c1864004302d90010c0e64004302ef0010c0e5c00430bab0010c0b5c004300a70010c1284004307b90010c131c00430c0b0010c2efc004303cb0010c0b5400430ba90010c050400430ae90010c2a4c00430b850010c10ac0041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f83958017e1516005f81c48017e12ce005f80068017e107a005f86038017e0eaa005f81c28017e0bba005f81fc8017e00ea005f85248017e0672005f80eb8017e0416005f82448017e043e005f810e81162003b0081000ec001c003b004d000ec2c44003b02f3000ec2b14003b0769000ec02a4003b0763000ec051c003b00b3000ec02bc003b00a7000ec1364003b0001000ec229c003b0411000ec213c003b039b000ec0e64003b0397000ec08f4003b02d7000ec0bbc003b0215000ec0864003b0bfb000ec017c003b001d0034c0e8400d303950034c1ee400d30bab0034c1de400d300cb0034c018400d3038b0034c140400d303870034c1bbc00d3052d0034c0e0c00d300790034c04e400d3) (ReplayFast.packedGroup 2 0x760102001d806a80076000e001d85888007605e6001d8562800760ed2001d805880076015e001d805680076014e001d80548007609b2001d800080076114e001d8208800760736001d81cc80076009a001d816b8007605de001d800e8017e14ea005f84918017e0e7a005f85668017e0eba005f83938017e071a))))
def a15 : List (Nat × Nat) := [(3,0x71019e09f02080ec03a011), (14,0x7101fc09f02080ec03a011), (16,0x3579740aaa1c407802000fa07902080ec03a011), (29,0x18d03880f102080ec03a011), (48,0x1abcaaa1c407802000fe07902080ec03a011), (49,0x3b51abcc6c5550e203c410007902080ec03a011), (64,0x155038809f02080ec03a011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b80a9800ee1622003b839e800ee071a003b81c4800ee070a003b8566800ee003a003b8040800ee000e003b8179800ee158a003b83b4800ee0162003b8057800ee015a003b8053800ee0152003b8208800ee0732003b81cb800ee009a003b816b800ee05de003b8297800ee18ea003b845e800ee0076005f83518017e0706005f84b38017e14a6005f841e8017e180e005f81c38017e061e005f81c58017e076e005f828d8017e1492005f8035811d2004300810010c001c0043004d0010c2c44004303970010c0b5c004302f30010c2b14004307690010c029c004304a10010c02a4004307630010c02c4004300af0010c1364004300010010c229c004304110010c213c004302ef0010c0854004302190010c2fec0043005f0010c008400c703a10031c1d6c00c700630033c0e2c00cf05010033c0e1c00cf00d70033c0e0c00cf0ab70033c0dfc00cf037b0033c302c00cf0a970033c2f2c00cf00190033c16fc00cf0c7d0033c010c11e90063826c8018e0002006384538018e0042006381d08018e0a5e0063802f8018e0102006383ad8018e1622006381798018e009a0063811e8018e15d20063800e8018e01ba006380e78018e01aa006384268018e000e006383598018e158a006383b48018e024e006380598018e014e006380548018e109e006381cb8018e05ae006381778018e11f2006381bd8018e06fe006381c18018e070e006381db8018e00d20063806b8018e07460063855b8018e171e006382638018e0abe006382758018e08fe006382408018e0bfa006382128018e062e055a8010c0204004300070010c013400430b110010c0bcc00430ac50010c1da4004300a90010c1d8c004300b10010c02bc004300a70010c0294004304d90010c10440043039b0010c0e64004303970010c0b5c004302ef0010c0854004300010010c086400430bfb0010c2a2c004300210031c0e2c00c705010031c0e1c00c704f90031c0e0c00c7037f0031c0dec00c70c070031c302c00c70a970031c141400c70ac70031c2f2c00c700190031c0d1400c7032d0031c1a5400c707310031c1a1400c703770031c11cc00c705070031c1c6400c7020b0031c06ec00c709490031c207c00c7020f0031c077400c70171021a4008600c60021802f8008616220021817980086009a0021800080086047a0021857480086003a0021806e80086071a002181c480086070a002180e780086000e0021835980086072e0021816b80086158a002183b480086014e00218250800860152002183b18008602820021805780086014a0021826c8008608220021842780086073600218177800860042006781bd8019e06fe006781c18019e070e006781db8019e00ce006d836e801b601e2006d806b801b6156e006d8034801b60726006d8190801b601ea006d830c801b6099e006d8215801b6183e006d836c801b60032006d817f801b60a6a060c8034c0e6c00d303990034c07d400d301f90034c212c00d30ba50034c028400d3043f0034c0d4400d304330034c0d4c10b1006780318019e003a006781298019e0d66006785888019e05e6006785628019e0ed2006780a08019e014e006780548019e15d20067826c8019e0822006784278019e0736006781cc8019e072e006780008019e009a006785498019e1736006781c98019e147a0067811b8019e03ea006780fc8019e06b2006784148216a004300630010c017c00430b110010c0bcc0043004d0010c00040043023d0010c2ba40043001d0010c03740043038d0010c0e24004303850010c0e04004301cf0010c094c004300810010c1acc00430ac50010c1da4004300af0010c1364004303990010c0e5c004302ef0010c301c004300210033c2e1400cf03930033c2e7400cf0a3d0033c03c400cf0ae70033c07e400cf084b0033c1e6c00cf03350033c0cc400cf02490033c13d400cf01830033c21e400cf0a890033c090407e5006385888018e109e006381cc8018e05e6006380268018e05de006381cb8018e158a006383b48018e17560063826c8018e0822006383dc8018e00be006380408018e000e006380938018e0166006380588018e015e006380538018e05ae0063810a8018e0432006385fd8018e18ea006380318019e0716006782808019e070e0067806b8019e07060067855b8019e06fe006781bd8019e177e0067854b8019e10d60067800c8019e00ce006982df801a6136605e28031c013400c7005f0031c020400c70c750031c03c400c7052f0031c2c4400c702f30031c000400c7023d0031c2ba400c7001d0031c037400c7038d0031c0e2400c703850031c0e0400c700070031c2b1400c707690031c049c00c700b50031c02a400c704110031c0e6c00c702d70031c0bbc00c708f90031c2e6c00c7037b0031c0eec00c7049d0031c00bc00c7037f0031c0d9c00c704710031c171400c703830031c088c00c7020f0031c0ef400c70c1f0031c0e1c00c703450031c0cb400c703b70031c10d400c700d70031c048400c70243023f4017e1622005f81798017e009a005f80008017e047a005f85748017e003a005f806e8017e039e005f80408017e01aa005f84268017e158a005f83b48017e014e005f80548017e09b2005f84538017e072e005f816b8017e117a005f80fe8017e0076005f81c18017e070e005f81c58017e00be006381d08018e0746006382978018e0c06006385c78018e098e006382738018e075a006382758018e1116006380de8018e0bfa0063811a8117a00bf003b002fc0e0c00bf0387002fc0e2c00bf001d002fc000400bf01fd002fc22f400bf0b11002fc0bcc00bf004d002fc08f400bf0ae9002fc037400bf038d002fc0e2400bf0385002fc073c00bf0081002fc2b1400bf0769002fc050400bf00a7002fc136400bf0411002fc213c00bf039b002fc0e6400bf0397002fc0b5c00bf02ef002fc2a2c00bf0063002fc0e9400bf0393002fc06fc00bf0321002fc186400bf07b3002fc08d400bf045f002fc08e400bf07af002fc01e4091d) (ReplayFast.packedGroup 4 0x21858880086109e002181cc8008605e6002180268008605de002181cb80086158a002183b48008617560021826c800860822002183dc80086003a0021829380086071a002181c480086070a002181c0800860f1a00218003800860d2e002181bd8008606fe002181c180086070e002181c58008617360021829780086072a0021816b80086014e00218250800860152002183b180086015e002180568008614b6002181fe800860c2e002184818008610ae00c8800ec001c003b0b11000ec0bcc003b0ac5000ec1da4003b04d9000ec0134003b078d000ec1044003b0ac3000ec032c0d49000785888001e05e6000785628001e0ed2000780578001e01520007826c8001e0002000784538001e0736000780268001e0d66000780408001e01aa000784268001e003a000780e78001e00420007839e8001e159a000781c68001e0712000781c28001e070200078003800ee14ae003b8006800ee14a6003b841e800ee180e003b803a800ee06f6003b8227800ee06fe003b809e800ee0706003b81d1800ee00d203868003c0084000f02550003c0004000f001d0003c073c000f02530003c0204000f00d50003c001c007706b3001dc1364007708a7001dc0e6c00770bfb001dc054c0077014d001dc00ec00bf0b01002fc24cc00bf01f5002fc2ef400bf06db002fc251c00bf099d002fc218400bf0463002fc0d4c0865003b8010800ee029a))
def a16 : List (Nat × Nat) := [(3,0x38809f02080ec03a011), (14,0x1c407f02000f205b02080ec03a011), (16,0x5540e203f810007902080ec03a011), (52,0xd606870e204701fe0fd070837817c03b0100074032011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f3000ec0134003b0001000ec08f4003b039b000ec12f4003b0137000ec1acc003b000b000ec0084003b00dd000ec0e34003b0389000ec0e14003b01cf000ec213c003b0399000ec0bbc003b0397000ec2eac003b04d9000ec1044003b07b9000ec0934003b0141000ec029c003b00a9000ec2fec003b0007000ec1a9c003b037b000ec0dfc003b0383000ec0e1c003b038b000ec0b5c003b001d002fc00ec00bf0393002fc0c8400bf04c7002fc2a4c00bf0619002fc1b7400bf0ba1002fc10ac00bf04cf002fc1df400bf03a5002fc2e4c00bf03ad002fc017c00c306230030c046400c3056104364017e1622005f81798017e009a005f80008017e047a005f81cd8017e097a005f809b8017e01ba005f81c68017e0712005f81c28017e0702005f85fd8017e000e005f83538017e0776005f80588017e0152005f81bd8017e06fe005f81c18017e070e005f826c8017e0822005f81cc8017e072e005f816b8017e077a005f860f8017e00a6005f81db8017e0242005f859e8017e0586005f815f8017e08e2005f83058017e00ea005f80358134a00a701bb0029c0e6c00a705f10075400ee0736003b81cc800ee03ea003b80fc800ee174a003b8074800ee1052003b821f800ee133a003b8430800ee10f2003b8231800ee06a604328010c2c440043084f0010c0e64004302f30010c0134004302ef0010c0e5c0043039b0010c12f400430bab0010c1364004304110010c1ee40043024d0010c051c004300b50010c02cc004300a70010c02a400430bfb0010c001c004306a70010c0dec0043037f0010c0e0c004303870010c0e2c004300010010c08f4004302d70010c1d3c004303950010c09440043012b0010c1de4004300cb0010c2a64004305270010c2e6c0043038d0010c0e24004303850010c0e040043037d0010c1a4c00430021001dc00ec00a707c70029c0b4c00a702b70029c0b5400a702ff0029c270c00a709490029c2bb400a704d10029c28e400a706d90029c28dc00a7004102e8400ee009a003b8588800ee0736003b825e800ee0166003b8126800ee0042003b8427800ee0732003b8179800ee05de003b81cb800ee1756003b826c800ee0822003b83dc800ee072a003b8065800ee0a4e003b81c6800ee0712003b81c2800ee17f6003b8003800ee0d4e003b81bd800ee06fe003b81c1800ee070e003b81c5800ee1736003b8216800ee05ae003b83bc800ee028e003b809b800ee0162003b8057800ee0152003b8000800ee003a003b82f4800ee11e6003b8610800ee1762003b860f800ee0c2e003b826b80ff2004304d90010c1044004303970010c2c64004300250576400760702001d805880076015a001d8053800760152001d81bd8007605ae001d85fb8007614ba001d8481800760776001d850c80076110603be8005c2c440017084f0005c0e64001702f30005c0134001702ef0005c0e5c0017039b0005c12f400170bab0005c1364001704110005c1ee4001701410005c04dc001700b50005c02b4001700a70005c02a400170bfb0005c001c001706a70005c0dec0017037f0005c0e0c001703870005c0e2c0017057d0005c0ddc001700d30005c21340017041f0005c0b5c0017052f0005c256c0017069d0005c103400170a930005c12740017002f0005c032c0017038d0005c0d9c001704710005c1344001703890005c088c001702cf0005c083c001703ad0005c0e1400170a5b0005c0e04001703bb0005c0ce40017000b000ec240c003b03bd000ec261c003b0345000ec0cb4003b0435000ec0024003b0ba1000ec21c4003b0375000ec1784003b01ef000ec05ac003b04bf000ec061c003b020b000ec084c0c15000b85888002e0152000b81798002e009a000b816b8002e08e2000b80598002e014e000b826c8002e0822000b84278002e072e000b81778002e0afe000b80298002e1632000b80128002e0c92000b830c8002e0262006e8004c0cb40ed50007826c8001e0002000780268001e05e6000785888001e158a000783c68001e114e000783b48001e015200078003800260d2e000981bd8002606fe000981c180026070e0009800580026074200098004800761256001d839e80076004209328005c13640017004d0005c1e34001700070005c1a5c0017037b0005c0dfc001703830005c0e1c0017038b0005c2c44001703970005c0b5c001702f30005c2b14001707690005c029c001704a10005c02a4001707630005c10440017052f0005c10340017038d0005c0e24001703850005c0e040017037d0005c322c00170a430005c2b0c001705690005c0ff40017060b0005c002c003b0027000ec11b4003b030102754002609b200098026800260f1a00098003800260d2e000981bd8002606fe000981c180026070e0009810c8002617f60009810a80026088a000985888002605e600098562800260ed200098053800260152000985748002600020009811e8002605ae00098177800261516000980048007601ba001d81c6800760712001d81d280076070a001d81c08007606fa001d800e800ee0042003b81c9800ee0c06003b85d6800ee037603ac8010c1ac4004302530010c0944004300690010c28f400430359043d4007609b2001d83c6800760d2e001d81bd8007606fe001d81c180076070e001d81c5800761622001d817980076158a001d83b4800760a5e001d86458007615860b9a8004c2c440013084f0004c0e64001302f30004c0134001302ef0004c0e5c00130ac50004c1da400130bab0004c1364001304110004c1ee4001300a70004c0b5c00130a8b0004c1e34001300070004c1a5c0013037b0004c0dfc001303830004c0e1c0013038b0004c086400130bfb0004c0854001304450004c02a4001300010004c0074001305270004c2e6c0013038d0004c175c0013052f0004c0e24001303a50004c1d3c001303950004c0e14001300a10004c0e040013037d0004c1a3c001303770004c0084001300610004c1c6400130009001dc06fc00770557001dc08d40895) (ReplayFast.packedGroup 3 0x6930030c1f1c00c302bb0030c0adc00c302ff0030c312400c3086d0030c08fc00c305a70030c190c00c30b890030c09140905005f85888017e05e6005f80268017e0002005f811e8017e0736005f825e8017e026e005f80108017e01ba005f81c68017e0712005f81c28017e0702005f81be8017e109e005f81cc8017e05de005f81cb8017e1756005f80598017e014e005f80548017e17f6005f80038017e0d4e005f81bd8017e06fe005f81c18017e070e005f81c58017e09b2005f82088017e05ae005f845e8017e03fa005f81c98017e0642005f82638017e189a005f830c8017e0d26005f83d98017e0f8e005f811a8017e01da005f84e18017e074a005f811c8017e037e045e800ec2c44003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbfb000ec001c003b06a7000ec0dec003b037f000ec0e0c003b0387000ec0e2c003b04d9000ec1044003b0001000ec08f4003b02d7000ec002c003b0021000ec073c003b00dd000ec0e34003b0389000ec0e14003b0381000ec0df4003b001d002fc017c00c30c350030c00ec00c303930030c0c8400c304c70030c2a4c00c30c4d0030c10ac00c3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x84f000ec0e64003b02f3000ec0134003b02ef000ec0e5c003b039b000ec12f4003b0bab000ec0934003b0141000ec04dc003b0127000ec02cc003b00a7000ec02a4003b) (ReplayFast.packedGroup 0 0x3b06b3000ec2c44003b))))))
def a17 : List (Nat × Nat) := [(3,0x1c402080ec03a011), (4,0x1fa0cd05682a815208c), (5,0x76a0e202f810007902080ec06001d), (14,0xe2027c10007902080ec06001d), (16,0x76b0e203f810007902080ec06001d), (29,0x76b0e203fc1fa0f807803841bc0be), (41,0x1c407f838419e0cd06482b415209f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61824e80186005e0061826380186010a006181b3801860446006185978018614b6006180308018e111a0063844b8018e1862006383d08018e163a006381db8018e048a06ae8030c14bc00c3040d0030c0e3400c303890030c0e1400c306b30030c2c4400c3039b0030c12f400c301470030c2fec00c306a70030c0dec00c3037f0030c0e0c00c303870030c0e2c00c304110030c0a0400c30bb50030c1e8400c30b1d0030c09cc00c3024503574008617f600218003800860afa002181bb8008601a60021810c80086009a0021810a8008600020021811e8008600160021800e80086130e0021829780086081a002181c6800860712002181c2800860702002184ad800861622002181cd80086097a0021805980086015e0021805680086014e00218054800860d4e002181bd8008606fe002181c180086070e002181c580086109a0021826c80086082200218427800860732002181cb8008605ae002181778008605e6002180108018600a2006182c180186176a006181338018607460061819d8018600c2006381128018e0c2e0063826b8018e164a006381fe8018e02ca0063858c8018e004a006383248018e084a006380378018e08e6006382548018e025a006381058018e074a006386128165200c3004d0030c0b5c00c30bfb0030c001c00c306a70030c0dec00c3037f0030c0e0c00c303870030c0e2c00c3057d0030c0ddc00c300d30030c086400c302150030c000400c3023d0030c002c00c3001d0030c261c00c30bb50030c14bc00c3040d0030c0e3400c303890030c0e1400c303810030c1f3c00c3095b0030c2c4400c3039b0030c12f400c300b50030c02a400c303e10030c104400c3084f0030c0bbc00c302f30030c0ef400c303450030c307c00c30a9f0030c05bc00c300610031c2cbc00c7002d0031c127c00c706010031c0d9c00c704710031c14a400c703ad0031c04e400c7020f0031c087400c702df0031c10d400c704c30031c0ecc00c701dd01d44018617f600618003801860afa006181bb8018601a60061810c80186009a0061810a8018600020061811e8018600160061800e80186130e0061829780186081a00618359801861622006181cd80186097a006180a380186016600618053801860d4e006181bd8018606fe006181c180186070e006181c5801860822006181cb8018605ae006180428018609d6006182fe80186084a0061810f801860b46006183cf80186048a006181db8018602b204028028c213400a3075d0028c222406e9002185fd80086000e002182be8008606ee002180698008604320021802680086042a0021800080086047a0021800580086003a002184c3800860a5e0021820680086071a002181c480086070a002181c08008612b6002185888008607360021825e8008601660021805780086015a00218053800860152002183538008606f6002181bf800860706002181c38008607160021826c80086082200218427800860732002181cb8008605ae002181778008605e600218446800860502002185da8008604ca002180108014605ee0051802880186044a0061830b8018609ae006185928018607fa0061819c8018602ca0061858c80186004a006180378018608e60061825480186025a006181058018604da006186128165200a300010028c223400a30bfb0028c001c00a3057d0028c0ddc00a300d30028c086400a3004d0028c085400a3023d0028c002c00a3001d0028c261c00a3052f0028c103400a3038d0028c0e2400a303850028c0e0400a3095b0028c2c4400a3039b0028c12f400a300a90028c1a9c00a304110028c0b5c00a302ef0028c0bcc00a302610028c2a7c00a301050028c05bc00a3002d0028c180400a303350028c11c400a302710028c083c0ed5002180058008617f60021800380086009a0021816b800860d4e002181bd8008606fe002181c180086070e002181c5800860afa002181bb8008601a60021810c80086042a0021800080086047a0021800e80086130e002185da8008604ca002184ad800860a5e00218359800861622002181cd80086097a002180a380086016600218053800860822002181cb8008605de002180428008609d6002182d180086025e00218013800860bfa00218212800860f3e002183188008606be0021823980086043e002181628008604e60021811f8008600ee0021844980086142a002180b780982003b052f000ec1034003b038d000ec0e24003b0385000ec2fec003b095b000ec15f4003b0377000ec034c003b0411000ec2c44003b0247000ec30b414c1000b85888002e0736000b825e8002e026e000b80558002e014e000b80548002e17f6000b80038002e0d4e000b81bd8002e06fe000b81c18002e070e000b826c8002e072e000b80008002e047a000b80268002e05ae000b810a8002e05e6000b810c8002e00a2000b800e8002e088a000b80058008600420061806e80186071a006181c480186070a006181c08018606fa006182f3801860056006181f5801860bea006183688018609920061837c8018604760061811a80186074a0061811c80186075a006180dd81122001700510005c007400170b110005c213c001703990005c0bcc0017004d0005c0bbc001703970005c0e6c001704bd0005c2eac001704d90005c1044001707b90005c2fec001700070005c15f4001703770005c1a740017000b0030c2e6400c300cb0030c1ac404bd0051858880146109e005181cc8014605e6005180268014605de005181cb8014607360051825e8014617560051826c801460822005183dc80146028e005180a080146016a005180548014617f600518003801460d4e005181bd8014606fe005181c180146070e005181c58014605ae00518000801461782005186118014600be005181c6801460712005181c28014607020051852f801460dba005185cd80146093a005180178014608e20051823780146098e005181b3801461202005181c98014600a2006181ca8018615ce03bc802fc242c0a4d) (ReplayFast.packedGroup 4 0x10e009a004381778010e1622004381cd8010e097a004380538010e05ae004381cb8010e17f6004380038010e0d4e004381bd8010e06fe004381c18010e070e004381c58010e0a5e004380548010e098e004385c78010e09d6004380138010e08e6004381058010e081a004381c68010e0bfa004380718010e074a004380598010e084a0043810f8010e0002004384428010e0afa004381bb8010e01a60043810c8010e042a0043811e8010e00160043800e8010e130e004381c48010e070a004380938010e0732004381138010e0086006382c08018e0ab60063819c8018e065a006382e68018e116a0063822c8018e075a006382f88018e048200638252809ca00c300010030c221400c3000b0030c2c4400c3039b0030c12f400c300070030c104400c303990030c013400c302d70030c0bbc00c30bfb0030c2b9c00c301f90030c2e9400c302610030c251c00c30a190030c21e404c9002185fd80086000e002182be8008606ee002180698008604320021802680086042a0021800080086047a0021800580086003a002184c3800860a5e0021820680086071a002181c480086070a002184ad800860d66002185888008607360021825e80086028e0021805a80086015a00218053800860152002183538008606f6002181bf800860706002181c3800860716002181f0800860822002181cb8008605ae002181778008605e6002180108018605f2))
def a18 : List (Nat × Nat) := [(5,0x38808003c810407601d), (14,0x76a0e203c413809803c0180082010), (16,0x76a0e203f813e08002080ec06001d), (33,0x1da83880ff05682000fa04101d80c005e01d), (40,0x39f87101fc0fc07081f80f0020), (47,0x6b10e205f82f811c04001e40e005602a008003a019), (48,0x15503880ff07e837817c08002080ec06001d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6270035c1e6400d700290035c012400d701770035c2c941425006781028019e0696006780b08019e144a0067812b8019e04b20067812d8019e0456006786778019e16de006785ae8019e066e09988031c024400c700070031c289400c7052f0031c103400c7041d0031c095c00c7004d0031c0b5c00c702ef0031c000400c70b110031c02a400c700a50031c029c00c707630031c1b5400c70c5b0031c184400c705690031c0f8400c707ed0031c0e0c00c70b6f0031c2d7400c704790031c11dc00c7054f0031c0dfc00c7000d0031c146c00c7084d0031c141400c704c70031c329400c701790031c0dd400c7039f0031c080400c7034d0031c0cdc0b550061800380186144a0061829780186081a006180268018605ae006181778018605e6006185888018601460061805480186014a0061805380186015e0061805a80186028e006185458018600160061806a8018618ea0061842680186003a006180238018606f6006181bf801860706006181c3801860cca00618325801860aca006181c5801860c06006181f0801860f9e006181ba801860a8600618292818da008f0b110023c0134008f02ef0023c0b5c008f0a8b0023c1d8c008f00070023c1074008f02570023c0bcc008f08f90023c302c008f0bbf0023c25e4008f0a770023c0e2c008f06690023c19d4008f0b310023c158c008f086b0023c1274008f03870023c13e4008f07190023c003c008f04d10023c180c008f05550023c0e0c008f03770023c1dec008f051f0023c01cc008f00e50023c0dfc008f06950023c140c008f020b0023c28cc008f05fd0023c0a54008f03390023c11a40a09001d8003800760e66001d8512800760a5e001d820680076071a001d85fd800761622001d839a80076070a001d81c08007606fa001d812c8007604ae001d80268007605ae001d80008007605e6001d810080076003a0047847c8011e0a6e004782998011e06f6004783498011e06fe004781c18011e0cb20047832b8011e0cc2004782b28011e074a004784cd8011e001e004780df8011e14de0047846c8011e0f4a004781cf8011e077e0047866c80eea003b0001000ec0804003b00a7000ec02a4003b0007000ec2894003b0259000ec0134003b02ef000ec0bcc003b0b11000ec0e2c003b0511000ec19d4003b0b31000ec158c003b0387000ec13e4003b0a85000ec003c003b0383000ec06fc003b0a6f000ec13ec003b07a5000ec0dfc003b039f000ec33640a05000b80268002e05de000b81798002e1622000b80518002e0152000b83b18002e016a000b80568002e014e000b80528002e0a5e000b82068002e000e000b820e8002e04ae000b816b8002e18b2000b862d8002e0c22000b82b48002e0fda000b81c18002e08f2000b82398002e08ee000b81bf8002e041e000b80068002e0da6000b81648002e0a36000b82828002e004a000b824e8002e005e000b827e8002e0832000b803e8002e0446000b81718002e193a000b82438140a000f00010003c2fec000f00070005c15f4001706a70005c0ddc001700d30005c002c003b0043000ec0074008f0bc106114010e14ea004385fd8010e1622004380208010e1602004381ca8010e049a004380a68010e0d62004384028010e147a0043801d8010e06b2087a800ec2c44003b02f3000ec1da4003b000b000ec1cf4003b038d000ec0e24003b0385000ec0954003b0bfb000ec001c003b06a7000ec0dec003b037f000ec0e0c003b0387000ec0e2c003b03e1000ec15f4003b0377000ec034c003b0411000ec0e6c003b0399000ec0e5c003b0001000ec08f4003b004d000ec0bbc003b0219000ec256c003b001d0021c261c0087014f0021c054c008700210021c2214008708050021c2af4008701f50021c0d1c0087084b0021c2e1c008702650021c1ac4008701ef0021c21e4008709df0021c2164008709470021c1b04008708530021c073c09690021853a80086112e0922800ec02c4003b00ad000ec029c003b00a9000ec0e04003b037b000ec0b5c003b0a5d000ec0eec003b0903000ec220c003b0a1901df4002e17f6000b80038002e0afa000b81bb8002e01a6000b80008002e047a000b80268002e042a000b810c8002e1622000b8005800760082001d800e80086130e002185e08008616220021800080086001600218020800860a5e0021820680086071a002181c480086070a002181c08008606fa002181cd80086097a0021805580086014e002180548008617f600218003800860afa002181bb800860822002181cb80086009a0021816b800860042004382f38010e0056004381f58010e0bea004382648010e060200848020c0e84008308850020c22340e9d00218359800860016002185888008607360021825e8008602820021805980086015e00218053800860152002185fd80086000e002183538008606f6002181bf800860706002181c3800860716002182be8008606ee0021806980086109a002181cb8008600020021811e80086009a0021816b8008605de0021810a800860432002182978008612b60021800e80086130e0021801080106110a004180e78010600c2004181d180106171e004182638010609d600418013801060bfa004182128010608e600418162801060082004382e78010e0afe0a148020c2c440083039b0020c12f4008300b30020c0e5c008300a70020c0134008302d70020c2fec008300070020c1a9c0083037b0020c0dfc008303830020c0e1c0083038b0020c14bc008300a90020c15f4008303770020c034c0083084d0020c0004008300210020c22140083000b0020c1acc0083095b0020c073c008300610020c0e8c008304c70020c2e3c008304eb0020c17f4008304250020c087c008302ef0020c009c008304730020c0864008302150020c08f40083001d0020c261c0083040d0020c0e34008303890020c0e14008303810020c049c008303bd0020c010c008302650020c307c0083016f0020c0104008f00470031c2ad400c7055b0031c129404e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2570019c0134006702190019c2fec00670b110019c00cc00df00290037c1d8c00df0c5b0037c021c00df0b5d0037c08c400df0ccd0037c277414d1006d816b801b60432006d823a801b608ee006d8109801b60ad2006d8313801b606ba006d8106801b60462006d85188118200d700010035c08f400d7004d0035c0bbc00d70b110035c001c00d70a250035c14bc00d70a6b0035c058400d708d50035c1a2c00d700910035c022c00d7008d0035c08ac00d7040d0035c2fec00d707350035c0e1400d703810035c107400d702d70035c085400d7034b0035c081400d700670035c0aa400d707ed0035c0a9c00d703370035c18fc00d705110035c19d400d706d50035c324c00d705ab0035c1c9400d7) (ReplayFast.packedGroup 2 0x338000800ce02c20033846a800ce0d1600338115800ce000e00338512800ce081a0033820e800ce04b200338026800ce05de0033810c800ce162200338103800ce0066006f8036801be046a006f8226801be088e006f82d9801be08aa006f80df801be046e006f828d827a2006700010019c081c006700910019c001c00670a250019c10740067))))
def a19 : List (Nat × Nat) := [(3,0xe2010407601d), (5,0x3b51550100079038013c08203e01d80c003a011), (14,0x76a2aa85041fa0f104f812008203e01d80c003a011), (16,0x73f37687101fc0f004081f00c0041), (25,0x7022aa03f01e20c104f81e408203f01d80c003a011), (32,0x76b0e203840f0020), (33,0xed673f0e20384102041), (35,0xed45d02aa84e825811c08c04401f80f103c813c08203e01d80c003a011), (48,0x3b503f813e08003c81c008203e01d80c003a011), (49,0x76a2aa05041fc09f03c81c008203f01d80c003a011), (51,0xd601c507e83c41c20c105d027c08203f), (53,0x76a2aa03f81fa0c104f81c008203f01d80c003a011), (54,0xaa811808003841bc0be05d028013e05802780ec0700300100074032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa50024c029c009307630024c021c009306d50024c15a4009302310024c035c009307ed0024c11dc009301fd0024c08d40093051b0024c117c0093002f0024c08e408dd00318297800c6081a003185fd800c6162200318003800c60e6a003181c2800c6083a00318026800c605ae00318177800c605e600318030800c600f200318024800c600e600318051800c6013a00318209800c6045600318046800c6101e00318490800c613b2003184ee800c60d2e0031802b800c61516003182b2800c6001e0031806d800c6191a00318002800c60ef6003180188020200af0bfb002bc2c4400af0735002bc0e1400af02f3002bc00a400af00570042c316c1995008181c3802060716008182068020605ae008185458020608ee008182b2802060a36008180178134200e7040d0039c001c00e7041d0039c013400e702d70039c0bbc00e70b110039c02a400e700a50039c029c00e70a230039c1d8c00e705690039c11cc00e704770039c020400e7051b0039c01cc010b002f0042c170c010b05650490402060c7e0081850f81b9200e700070039c013400e702ef0039c01cc18a900798030801e617f600798588801e6000e0079839a801e6070a007981c0801e606fa00798026801e605de00798179801e600ee00798051801e6011e0079804881a9200ef02d7003bc086400ef00a9003bc029c00ef0a8b003bc01d400ef038b003bc158c00ef0387003bc255400ef0383003bc0dfc06f500758297801d6081a0075847c801d61916007581bd801d60df2007581bf801d60aca03828024c01840093052f0024c103400930bfb0024c2c44009300070024c1cd4009303850024c0e040093041d0024c09640093004d0024c0b5c009302ef0024c0004009302f30024c01d4009300a30024c02740093080f0024c023c009309210024c024400930b690024c2774009302910024c1a5c009306590024c18f400930cbf0024c081c0093098d0024c05f40093054b0024c316c009306610024c2454009307990024c00a4009300490592401d600c200758297801d6081a007585fd801d6162200758003801d60e6a007581c2801d6083a00758026801d605de00758054801d6014a007583b1801d60ad200758005801d6101e00758047801d6124200758048801d6052200758371801d60d8a0cbe8005c2c44001700a70005c0134001702d70005c0bbc001700a90005c1d8c001705690005c11dc001702350005c2a2c0017052f0005c001c001702590005c00040017000b003ac0e7400eb0073003ac140400eb065f003ac19c400eb0511003ac158c00eb0873003ac288400eb023903e4401ce162200738053801ce009a0073816b801ce05de00738054801ce0ec6007382b4801ce08ee00738239801ce016a00738056801ce17f600738003801ce0e6a007381c2801ce07020073820e801ce04ae00738179801ce18d60073828d801ce0d2e0073824e801ce005e007383fb801ce0b8a0073803e801ce0592007384c2801ce05c6061e8030c14bc00c30bfb0030c2c4400c300070030c1cd400c303850030c107400c3004d0030c0bbc00c300010030c0bcc00c300610039c01ac00e7022b0039c023400e7008b0039c024400e7006f0039c1ccc00e705df0039c21d400e70073003ac027400eb0161003ac277400eb0725003ac10f400eb0439003ac01d400ef037b003bc23e400ef038b003bc0e1c00ef0383003bc2dbc00ef0b79003bc057400ef0715003bc057c116500758392801d60e66007581e0801d611b6007580ae801d60e2a007580af822ca00e700610039c01ac00e7008d0039c024400e7052f0039c08ac00e7006f0039c177c00e700070039c289400e700d70039c107400e702570039c013400e702d70039c0bcc00e70b110039c02a400e700a50039c02bc00e701270039c288c00e700630039c0e2c00e705630039c0e1c00e7000f0039c134400e703830039c2dbc00e7077b0039c147c00e700710039c0dfc00e705dd0039c082c00e70a330039c141400e703390039c05941575006f8003801be144a006f806b801be083a006f812c801be04ae006f8026801be05ae006f8177801be0002006f8179801be0432006f8588801be0c4e006f8022801be0062006f8052801be0052006f84e0801be0d96006f804e801be08e6006f823b801be11aa006f80b0801be0426006f8183801be087a006f81ae801be042e006f8194801be09a2006f8259801be0ac6006f811b813aa00d700070035c289400d700d70035c14bc00d7040d0035c095c00d7004d0035c0b5c00d702ef0035c085400d702f30035c2fec00d70b110035c028c00d700a90035c029400d700a70035c049c00d70a230035c1d8c00d700870035c293400d700630035c0e2c00d706690035c144400d70b310035c158c00d703870035c1c6400d70a850035c266c00d7000f0035c134400d707c90035c0e0c00d703770035c147c00d7030f0035c02ec00d7037f0035c13ec00d7069d0035c19cc00d70a910035c039400d702450035c031c00d705fd0035c0e7c00d7066b05074018e04ae006383ec8018e0a5e006382068018e11f2006382af8018e06f6006382408018e06fe006380898018e0706006382a38018e15ae05648030c14bc00c3040d0030c001c00c3004d0030c0bbc00c300010030c0bcc00c30b110030c018400c7022b0031c023400c700910031c018c00d707330035c293400d70c750035c177c00d708750035c21dc00d7006b0037c027400df01610037c277400df017d048f401ae000e006b8512801ae009a006b816b801ae05de006b8588801ae014a006b8053801ae1516006b83aa801ae085e006b81b0801ae0e4a006b834c801ae10fa006b8007801ae01a2006b83bd8177200c700610031c024400c700070031c289400c7052f0031c000400c7023d0031c013400c702d70031c0bbc00c702f30031c2c4400c700630035c027400d70a6b0035c01ac00df00330037c1fb400df02af0037c19d400df06d50037c189400df00290037c2a2c0ac5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf80198003e149a000f806a8003e144a000f80188003e083a000f812b8003e009a000f816b8003e05de000f810a8003e05e6000f85fd8003e1622000f80548003e014a000f80538003e015e000f80938003e1516000f80238003e130e000f80358003e01ae000f81158003e00c6000f81c58003e0a22000f82b18003e070e000f84cd8003e001e00498268801260706004985b78012616ba00498108801260a3e004980388012606fe004985b6801261522004985198012602ea05048023c2c44008f004d0023c0bbc008f02d70023c029c008f0a8b0023c02d4008f00af0023c0294008f00a90023c001c008f052f0023c1034008f0a4d0023c1ccc008f00010023c073c008f0a250023c1074008f01fd0023c21a4008f0cd50023c00bc008f037b0023c23e4008f038b0023c0e1c008f0b6f0023c0074008d002f8054800be081a002f85fd800be1622002f8003800be0e6a002f81c2800be009a002f816b800be05e6002f81bf800be0782002f81c1800be0f5a002f82b2800be1002002f801781342006700310019c14bc0067040d0019c001c0067041d0019c0134006702ef0019c0004006702f30019c2c44006700490019c028c0067009d0019c08ac0067068b0019c01bc00670033002bc261c00af07ed002bc0e4400af065f002bc144400af07cd002bc036416b900338206800ce000e0033820e800ce000200338033800ca009301cf0024c28940093052f0024c095c009302d70024c02a40093) (ReplayFast.packedGroup 0 0x3e000e000f82978003e081a))))
def a20 : List (Nat × Nat) := [(5,0x76a2aa050413c08003c81c008203e01d80c003a011), (7,0xed414104f82000f204101d80c003a011), (23,0x7022fc850416c079024010407601d), (24,0x76a07f02000f204101d80c003a011), (25,0xed455404f82000f204101d80c003a011), (57,0x381155028209e04001e40e204101d80c003a011), (58,0x3b51abcba45550e2847013c04801d808003a014), (59,0x76a2e9155438a14104f01e40760380100074032011), (64,0xe0465d0e2847023007901e00ec07002000e8064022008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd70030c02a400c3052f0030c103400c302d70030c0e1c00c3038b0030c157c00c30a1b0030c11fc00c305650030c02ec0f9100318003800c60a5e00318206800c6001600318512800c6001a00318526800c6015200318026800c60ec60031805a800c6016600318057800c6014e0031820e800c605ae00318177800c605e600318588800c60062006181c18018606fe006181bd8018611f20061860580186177e006184bc8018614ee00618334801860a220061859880186150a0061843580186093a0061838c8018609f6006182aa8018606ee0061843b801860d2a0061841d801860a0a0061857780186073e006186528018609fa0061801382c52006300070018c14bc0063040d0018c002c00630a250018c003400630a4d0018c02a40063004d0018c1d8c006300b50018c029c006302b50018c2fec00630b110018c1cd4006303850018c0e040063037d0018c1074006302570018c0b5c006302ef0018c0bcc006302190018c0e1c00630bc70018c192c006306590018c195c006306610018c0e2c006308f90018c14dc006309b90018c0dec006306930018c0064006303bf0018c00c400c303c10030c0b8400c304a10030c2d0400c3007d0030c232400c303c50030c171400c3031b025b400c60e4a00318588800c6032a0031843e800c6119a003181dd800c602f200318002827d2003300a5000cc001c00330257000cc0134003302d7000cc2c44003300190018c16b40063099b02b2400360152000d8026800360ec6000d805680036014e000d8052800360a5e000d820680036000e000d812b800360002000d811e8003605ae000d8177800361622000d862d800360ab2000d8308800360ad6000d836a800360ad2000d8043800360706000d84bb8003608f2000d81f08003608e6000d823b8003601ae000d81bf8003607fa000d810780036001a003182a7800c6060e00318181800c6130e00318012800c60a0a00318249800c609fa00318077800c605ea0031811f800c60c8200318500800c6074e00318281800c602fe00318196800c6193a003180b98299a0017052f0005c103400170bfb0005c2c44001700070005c1cd4001703850005c0e040017037d0005c095c0017004d0005c0bbc001702f30005c002c006306a70018c256c0063037b0018c25740063037f0018c1a4c006303830018c192c006300310030c179c00c3002b0030c023c00c300a30030c34cc018500318003800c60a5e00318206800c617f600318005800c60d4e003181bd800c606fe003181c1800c60cae0031831e800c616220031839a800c6070a0031820e800c6009a00318177800c6000200318179800c610ea003180188018601460061804e801860456006180458018616be006180b0801860842006183928018611b60061821e8018608720061838a8018602ba006180af8216a006300070018c28940063052f0018c103400630bfb0018c002c006306a70018c0dec0063037f0018c0e0c006306570018c1b1c006306590018c15f4006303770018c034c0063095b0018c2c44006307350018c0e14006303810018c10740063004d0018c0b5c006302ef0018c015c006309870018c00c400c3008b0030c2d7c00c300490210400c617f600318005800c60afa003181bb800c601a600318588800c6009a00318177800c605ae00318003800c60d4e003181bd800c606fe003181c1800c6144a0031802b800c6130e0031809b800c6016200318053800c6000200318297800c6081a0031831e800c610ea0031832b800c60d8e0031832c800c60cca003184ad800c60e6a003181c2800c607020031812b800c61a3a0031801880186077e006180fe8018610d2006180cc8018600920061822080186005e006181258272200af0127002bc0e1c00af038b002bc14bc00af040d002bc199400af0257002bc198c00af055f002bc286c00af0481002bc159400af0113002bc1c1c0a8d004983928012617be0049800780e7a006301270018c02c4006300070018c289400630bfb0018c002c006306a70018c0dec0063037f0018c0e0c006303870018c0e2c0063052f0018c1034006306570018c1b1c006306590018c19940063057d0018c0ddc006300d30018c256c00630b110018c1cd4006303850018c095c0063004d0018c0b5c006302ef0018c3474006303bf0018c00c4009309870024c198c0093055f0024c286c0093047f0024c1594009300bb0024c02f4127100318392800c617f600318353800c6000e0031820e800c616220031839a800c6009a00318177800c600020031810c800c60062004980b080126031e004984fe83522006300b50018c02cc006300a90018c2fec006306a70018c0dec0063037f0018c0e0c00630b110018c001c006307350018c0e14006303810018c0df40063041d0018c0134006302ef0018c0854006302f30018c08640063039f0018c003c006304210018c200c00630b1f0018c2f4c006303fd0018c1ae41415000f80568003e014e000f812c8003e05ae000f86528003e1946000f81de8003e09ae0b248005c14bc0017040d0005c2fec00170b110005c001c001707350005c0e14001703810005c0df40017041d0005c0134001702ef0005c0004001702f30005c00c40017000f0005c00cc001700770005400ce17f600338588800ce0e6a003381c2800ce01460033804e800ce101e00338490800ce13b2003380ff800ce0d8e0033831e800ce10f60c6c8005c003c0017052f0005c001c0017041d0005c0134001702ef0005c0bcc00170b110005c02a4001700a70005c01cc001707630005c002c006705690019c02041241000f80188003e0a5e000f82068003e17f6000f85888003e000e000f839a8003e070a000f820e8003e009a000f81778003e0002000f81798003e039e000f80198003e0e66000f85268003e001e0049805180126013a004980468012603fe004980238012618da004981df8012616ba004981bd80126070e0049847c80e2a008f022b0023c2dbc008f06550023c195c01b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa250013c0034004f07330013c21d4004f00d50013c02a4004f004d0013c1d8c004f00b50013c02cc004f00af0013c029c004f041d0013c0b5c004f02ef0013c0854004f02f30013c0864004f0bfb0013c2c44004f00310013c261c004f00610013c0e0c004f037f0013c0dec004f08f90013c302c004f0bbf0013c25e4004f0a770013c19a4004f05110013c2cc4004f0a850013c21ac004f049d0013c1c64004f04fb0013c1554004f03770013c1c94004f06950013c1b3c004f083b0013c085c004f05050013c019c004f04fd0013c009c16290067812c8019e032a006783758019e08a6006780b08019e0426006780ad8019e073e006785048018e06720b088030c095c00c301270030c1f6400c3) (ReplayFast.packedGroup 2 0x160a5e0005820680016149a0005805280016144a000581c080016070e0005832b800160cc2000580308001607160005863a8001611f2000581bd80016077e000581e0800160e4a0005843e80016119a000581dd8001602f200058002800c6101203bc8013c0004004f00070013c002c004f))))
def a21 : List (Nat × Nat) := [(2,0xed465d31b155438a14105f027c10003b01c00d806002e0100074032011), (5,0x1da810007902080ec06001d), (6,0xed45540a081e009e04101d80c003a011), (7,0x5fa2e8955038a141078833c16e0af04f80ec0700300100074032004), (12,0xd6065d0a0813c08203b01800bc03a011), (19,0xed414104f820008203e01d80c003a011), (25,0x35807142800ff07082e813c08002080f0070030), (35,0x1ac038a0ff07203501820ba05b027c08203f), (36,0xbf45d12aa07142820f107202dc15e09f04200ec0700300100074032004), (43,0x76a32e871428208003c81c409e0380180080032014), (49,0x33c18a0b705782b4152086), (51,0x17e038a118070837816e0af056827c13809a04c024011c038)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x61846a8018602c20061801380186070e00618363801860cae006183e6801860716006181c8801860062006181bd8018611f2006183538018614d600248018c2894006302570018c09640063025b0018c05840063068b0018c08ac00630bfb0018c2c44006307350018c0e1400630b5f0018c0f04006300d90018c1c940063075d0018c2f7c1a1d00298000800a602c20029846a800a6000e00298512800a6081a0029811e800a6009a00298177800a616220029853580092004f022b0013c0e0c004f0b6f0013c2d74004f09dd0013c1c94004f043d0013c2de4004f015d0013c1c54004f070f042d40096000e0025851280096009a0025816b8009605de00258588800960cb20025832b8009618b60025833080096005200258313800960f320025823980096074e0025810980096087a0025819480d72000b00070002c2894000b052f0002c1034000b0bfb0002c2c44000b07350002c0e14000b03810002c1074000b02570002c0134000b02d70002c0bbc000b02f30002c02a4000b01270002c0014004b057d0012c1a9c004b095b0012c0ddc004b037b0012c034c004b037f0012c0e0c004b03870012c1994004b06590012c1b1c004b06570012c0e2c004b00250013c022c004f0b5f0013c1084004f00490013c261c004f06630013c157c004f0a1b0013c11fc004f05650013c02f4004f00bb023640096056a002585fd80096000a002583538009606f6002581bf800960706002581c3800960716002584dc80096000e0025829780096081a0025832b800960d8e0025832c800960c9600258332800960afa002581bb8009601a6002584ad8009612ba0025805a8009601620025805480096144a00258588800960e6a002581c28009607020025820e80096009a002581778009605e60025868e80096077e0025801380096130e002580248009608420025840180096005a002581fe8009616820025801282c4a005b0bfb0016c2c44005b00070016c1cd4005b03850016c0e04005b037d0016c1074005b004d0016c0854005b02f30016c0864005b06b90016c00b41415002781c38009e0716002782978009e081a002780038009e0cca002780938009e04ae002780268009e05ae002781778009e1622002783318009e0abe0027850d8009e08fe002782b28009e017a0027805d824e2000b00b50002c02bc000b00a70002c02a4000b00070002c2894000b000b0002c2fec000b0b110002c1cd4000b03850002c1074000b004d0002c0b5c000b02ef0002c0854000b00010002c0bcc000b02190002c0034000b07330002c21d4000b00270002c08ac000b008d0002c022c000b00910002c0014006303830018c2dbc00630b5d0018c0dfc0063037b0018c23e40063050f0018c19a4006305110018c2cc4006307250018c1c64006303770018c1a54006302d90018c0b6c006302dd0018c0c440063083b0018c0f0c006305050018c019c006302170018c11bc0063007b0018c04ec0063049d0018c17bc0971) (ReplayFast.packedGroup 3 0x70015c1cd4005703850015c0e040057037d0015c2574005706930015c02a40057052f0015c1034005702570015c01ac005705e70015c00540057002b0037c1b341a65006b84ae801ae016a006b8053801ae0152006b8297801ae000e006b8026801ae05ae006b8177801ae1622006b8006801ae0ec6006b81ce801ae145e006b82b4801ae08e6006b823b801ae060e006b8030801ae0706006b81bf801ae06f6006b801e81a3200c3040d0030c159400c308010030c03cc0f9100058005800160a5e0005820680016000e0005820e8001600020005811e80016009a000581778001605e6000585fd8001616220005851280016000a0061805180186013a0061811580186011600618048801860d16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64b0015c0e2c00570cdb0015c28bc00e9000d829780036081a000d85fd800361622000d8003800360e6a000d81c2800360702000d81be80036083a000d812c800360002000d801580036101e000d8047800361242000d82f380036070e000d8363800360c7a000d832b80036001a006b81db801ae10e6006b8488822e200570bfb0015c2c440057) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37b0037c0dfc00df03830037c0e1c00df002b0037c0e2c00df008f0645401ae11f2006b84aa801ae0d2e006b82b1801ae0c120a2e8015c14bc0057040d0015c0e1c0057) (ReplayFast.packedGroup 0 0x1b00a90006c0294001b00ab0006c003400df095b0037c01ac00df))))))
def a22 : List (Nat × Nat) := [(2,0x1da813e08002080ec06001d), (6,0x1da8ba41c50a0827813809003c01040760300100074032014), (18,0x6b032e95501bc0be050027c08203b018007402200e), (19,0xcb80de06a03041740a004f810407e036), (20,0x1c08cba55406082f813e04101d80c003a011), (21,0xed465d2e9155438a11e08e027807c03b0100074028011), (22,0x13a08e010407c03b019007402000b), (24,0x1cfcbf21c507203841820ba04f82100fc07802080fc06c030), (48,0x1c08cba1c508e015809003b0100074032011), (53,0xed45d02aa871423811004f02700760300100064028011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1713 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1713 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1713 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1713 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1713 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1713 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1713 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1713 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1713 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1713 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1713 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1713 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1713 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1713 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1713 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1713 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1713 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1713 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1713 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1713 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1713 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1713 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1713 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1713 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1713 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1713 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1713 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1713 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1713 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1713 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1713 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1713 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1713 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1713 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1713 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1713 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1713 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1713 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1713 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1713 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1713 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1713 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1713 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1713 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1713 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1713 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1713 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1713 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1713 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1713 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1713 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1713 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1713 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1713 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1713 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1713 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1713 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1713 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1713 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1713 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1713 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1713 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1713 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1713 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1713 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1713 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1713 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1713 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1713 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1713 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1713 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1713 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1713 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1713 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1713 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1713 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1713 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1713 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1713 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1713 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1713 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1713 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1713 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1713 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1713 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1713 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1713 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1713 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1713 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1713 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1713 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1713 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1713 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1713 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1713 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1713 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1713 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1713 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1713 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1713 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1713 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1713 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1713 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1713 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1713 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1713 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1713 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1713 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1713 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1713 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1713 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1713 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1713 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1713 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1713 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1713 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1713 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1713 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1713 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1713 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1713 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1713 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1713 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1713 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1713 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1713 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1713 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1713 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1713 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1713 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1713 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1713 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1713 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1713 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1713 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1713 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1713 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1713 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1713 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1713 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1713 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1713 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1713 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1713 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1713 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1713 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1713 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1713 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1713 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1713 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1713 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1713 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1713 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1713 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1713 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1713 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1713 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1713 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1713 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1713 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1713 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1713 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1713 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1713 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1713 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1713 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1713 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1713 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1713 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1713 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1713 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1713 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1713 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 33, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1713 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11105) : outRef i%2≠0 → outRef i/2<1713 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he87_130 : i<8320
    · by_cases he87_108 : i<6912
      · by_cases he87_97 : i<6208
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
          · by_cases he102_105 : i<6720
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
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
      · by_cases he108_119 : i<7616
        · by_cases he108_113 : i<7232
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
          · by_cases he113_116 : i<7424
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
            · by_cases he116_117 : i<7488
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
        · by_cases he119_124 : i<7936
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
          · by_cases he124_127 : i<8128
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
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
    · by_cases he130_152 : i<9728
      · by_cases he130_141 : i<9024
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
          · by_cases he135_138 : i<8832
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
        · by_cases he141_146 : i<9344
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
          · by_cases he146_149 : i<9536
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
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
      · by_cases he152_163 : i<10432
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
          · by_cases he157_160 : i<10240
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
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
        · by_cases he163_168 : i<10752
          · by_cases he163_165 : i<10560
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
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
          · by_cases he168_171 : i<10944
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11105 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11105 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11105 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11105 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11105 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11105 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11105 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11105 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11105 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11105 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11105 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11105 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11105 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11105 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11105 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11105 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11105 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11105 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11105 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11105 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11105 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11105 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11105 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11105 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11105 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11105 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 49, newAt (1664+i.val)<11105 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1713) : newAt i<11105 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
