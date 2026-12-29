import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27d108728391599c8a7179c266fe9bbe6df9c5a7089b791fd481436a480436847fc36747fa7079bb66dd08110ab428820042801ff427c6e71d207a11c4e6fb9bb26dc9b6cc600d64358316c35631626da28e41f628e81f428a41f0159c55e154454910984190c8831b0b842d60b441c8 else (if page < 2 then 0x9c0a6f49b94fab3b0cec45ead8693684db0368174336b973e613cbf8300d6eb9cc67279b9053c5eb856b15be7269c0443059e042e59cc3705bfd6fe0ba9671083d69b5a5818159f56703a8134f3a74eb24d5ce9f52b534b9cba7249c2e6e130b51e53100c649cb67239c6270a9bc26e0 else 0x8049c32776dcc37981e557945dd87769ccd733dc0c7025c079b518cb633d8d19d9e7619d0a73c9cda72c9c827139c1a6f89ba56499d827359c1593166b15c3574d86257495d69d027349caa711647d98b538d4e553d584253d13704db536e4ae51bf473a7559d4a7389cca7289c7270f)) else (if page < 4 then 0x96a1d7575d25f475ca5f197c1ce973a25a79679c5871565be5a1d6865a456905a3e22a88ce3ff889a23b88a247d88c63fb93d158755e957792554935219f677df233000063438bddd6e75b5d6c8e51d6a8d762f9714a2fa7ad1f247afdef6779e14184e5d5984fa01e8045c3670ce013 else (if page < 5 then 0x60a174c5c356fa5a8965e50993954b2d21647590bc4198fcd3b80c723038a4923c057410cc3740bb821106126929b0a6c4957a679943e51b99e267a9aea66392924ad92c66649ac2455915e3ea987e3e698766b78e025ee97b26ac89421e984161129789fac79297d95f29df377c9df0 else 0x64956a142d969f643d0615a1168231c0c6d31b8a4659f167b36712b1364d5954aad1b72f6d4a92f9d1b04181546417d54450ec9bc417943850dd4364154ff826c491a0d6c3240c78206072413504aa7a09e7659a59959df67659cc66b59ab663597364cd92b648191561b98656159844))) else (if page < 9 then (if page < 7 then 0x8e865fb8e7e6b88c0e5cb8c066ad9aba15397e215180b65c880b266180ae65d996e5b596d25b3997a6496d161cb8f3e1af93a21ba8f260ea8d960d491e20e08d7dfee8b4dfe594ee2cf936e2ce91a22cd9189fdd74a9c0f7035bb86e29b6a6d75c106d7db4f50e997765d970c484d70a else (if page < 8 then 0x9e4d4296d351563441cd38b91e3a00adb7e3cd58df3ada7915edcf88911e1617460917007801b527532a49bd14c630580864318ee616d81b6069732649192301616dd66a19d6671e7969e3e78e9e3678b9e227879e1a7859e080317dccc328eae41d3104e739764f663d856369b2239d else 0x72aa51d762a1f687ce3ed87e5e7087e1e7280b9ca0746a3897a39dd3933a1339a12538810203b0a8e15d97f5e117171e3598e43fc72edc6a716e4469335c7f79f9e0e6ffe30e8ea9db46825a0899edbcf5eb42834b0df520121033543e607585d5ec6d1d9e38f78c34140d1d08dd58de)) else (if page < 11 then (if page < 10 then 0x47c11ef286c98d8db65b08f724d48ba1d4666a9d4255483f8919e4718baa38d6fde67293864e08035be994554072ec15a205a4d859820348700111f0ae160c140803e3d90f7140690350a6829754c040b088563758e849712544a112fc4fb145423a0e08269089de087e41b6e6f0a51a else 0xd89c707a898dd0afa794404c95225b16070d812ae42c520f62fd7a203262e35afd61f9e6135b01cc08c0e8d8dc01d97fe404907d254679b1a323466361803137979f137d5c860312dd5b7973349c514e630185c527d32c60250e5615e1c20830375454a38e6e301e741e829d405d095) else (if page < 12 then 0x40c03f93d01b6f41b50be05d1e4803c98e20dec2ce0bfc717454423e08547744a3c7c72158702356827b30e41f9215d024408cbcd1a3496e36a5f5188d249d91bd1610a9dc992a48cf7405806712b421a0d955a43474fd209f44b335d84d00f0c4e60a6d03f56181788515a5976717a0 else 0x744882d12be52901e148160b00ff042536b5684cc54db1f3119a4b1f394a49e34448f93f80fe136d482049d19817750983594823d3b8c47f939200c4598f5612f4c0057c448b2d7508827dd8ff0621bd49959bd36f8d7960f4182b7b303f664019860aa93699954ec250c96690251598)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x650e97507c93173d2381683dc9807bcfb27b2dece67e947c56aa4cf55c63d391060ec68340517305a123ee5a509235a4d2461a52679418974d66595e5c09558c180f08b45040880da4262850d7d2db4b8e29906419d88680f44f041101cb3ed9e238e218331f4650311f646b84e214b else (if page < 15 then 0x680e79262361b3081c57667d9b4803b8c4314a40d703a03c512dc4ae3db04aa149c38b67fcd44395044011159f4456da758c2115a0e2654c0fc8b3f8a18d869518c3d40e10276ba846c0fe9358753a6095d0579e76d4b3707951608778b5592c0faf66923e95658061240d62112f082a else 0x9829b3b951652d6b05eb66cf1b1a67a5a8f6c3a542690db09636df017e15f847e0dfbc844c02768fa6b190ea2e66ce662680aa2f198cd975989e24d990a69b3f025474095f6c7e44e9825b4797478c47c840daed0418a4360c83635214fc16cb4bb115fc4fe966d423729637809c9ef9)) else (if page < 17 then 0x7055d027c00075804214f51ec2910c9903c8e916515a0248f91817b914ec2c951cc23f5a0598040b43ff60de19205e48d004513840af4d6576010113b358fd74e030531c63a810764bb6c7a7802d8a77f0799bdf7b29df901ec08f63e451a276db9c50a26060244c2e3ec149c6bee4b3 else (if page < 18 then 0x420c19348e24115984b513545173b202f40d2df750d6851627ba4806c95a710201c406db408579b02b47b220936a04409782d0420141c6c72fc2403f24fbb3f2cfba0a3dcea50c54ed0619a653cee5e40bbc2a0789ddfe564a5e37a6047013a9f80025808640de2aa62f631e6c11ec2 else 0x4e699d05e544f57ac1a7d67f9ef17be1d7f7331ccb66741111418a2f2ee9a6e7805a775f140f7877d6186a39f1a8c313c17b9ce86043002f0435ef77319f5604480f66df1a9087d5ec06a24ff6040136a0158ecb39b248265f8b6113661296a35a1a03d44ee91d8f3a7c80efa93acbf5))) else (if page < 22 then (if page < 20 then 0x2e24eaa84288836e5a4427b3508c5281c45887dc4398624490d0cfae36b0b5e8dea1079464bf3584e7688b10b32927ca0a03610e721b8f555018a676a8205276b40b31e564f01cbc8f13b9095f03287546b340686c5004c5af22043990d2e6c5e22f6b2cb1c2398d5d223e4038c49c80 else (if page < 21 then 0x28c8f382eb148c68894be6cd8057142c50c0365d312d95a96146ce9258704f30d7db135a3850958743466d3897b011404a0135b026a45b286c14252148cc441c6915e1eb235a05d97cf7c5e4a188c1eb759641fa3aa1a939896437950096714222370d85f6a7ca9cae709d5707488e99 else 0x7a2c76a1da438a3955a693a90eb787c8af21f7928348b6211813927388f19dd43fa3777a5e38b4ad5b016aedb273d49b432064e6255fd41b788881d11c47e50971c811fd214d2e9c7f37a1634d9025ae369ae35b69625285125b3e03a80e354500636984079467445d01c405f0429626)) else (if page < 24 then (if page < 23 then 0x629526c496d24e452197d65f19794c6cb162c0cd08253894a4bdd56451b9322392d5624c80e3662445b518805d2193c662198c59c4c34df0489ccc64400aca2500f9e02b0f3391353263e7d3247cad16b0318fb54d893633e893613a4ceff41f80fd3ed0fa33eb63113458fac3e800f1 else 0x114d65c58b1ab42998a7512244e512947ec1df5af3203c488881480e6c8964895a656226ec6656719812452d3283430e5015a4b184c9d14a62e19c5988e56b95aa56c5e4158c5634a5e44452394b68e05490111944dd4534b99558519100b40119476280c8851552f162a99b762bd994) else (if page < 25 then 0x5954f874e4d99e7e65c7768e564f5951a372e899dc3219f884d7df3869e04f67cf1a743484ee2041c0dd7af80fe3e91c6e71b564787dc0d5535cf133f28fbd53614d667681103da8f693cf87f91e380b402c5b411fdc7f056d84c6506839276e0ebb3af06e21ad873e11a44ed0175b1c else 0x9e84beb4ba12e7)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6dc9a8f9dfe77f9dfe77f9dfd3a56a4a77f9dfe77f9dfda3e4d8a77f9dfd02702ba77f9dfcb8e2d700bc677677f9dfc10a9dfc0e820a677f9dfe77f9dfd3344ba277f097c4dd12e05123c259de4a4d9e19dfe77f00019df3bf59db01d103e634d3af59710f56781b422e2848d6d0da98 else (if page < 2 then 0x1f6277f9dfd65741bc0fc9dfe77f9dfdead9dfc3859dfe77f9dfd8174d6677f9dfe77f369a77f68ec05e159964c9dfc446676277f031a77f9dfc39339845459dfe77f9dfe77f507c4e178661817159d119dfe526687564d9dfe77f9dfe77f9dfe77f58e677f9dfd8d59dfe77f13d8f06 else 0x9dfe77f3cac9079dfe77f9dfe77f9dfd5ea9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfca029dfe77f05dc27a9dfe77f9dfe77f3f8e77f3e9a77f9dfe77f9dfc0e79dfc054137e77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfceee9dfe77f59198d44cd53a69dfe77f9dfe77f)) else (if page < 4 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfc0e99dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfdb3e9dfe77f9dfe77f9dfda762d1677f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else (if page < 5 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe4689dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f693277f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f68ba77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f))) else (if page < 9 then (if page < 7 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else (if page < 8 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfcbce9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfcf3b9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f)) else (if page < 11 then (if page < 10 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f) else (if page < 12 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x9dfe77f9dfe77f9dfe77f9dfe77f4d9a77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else (if page < 15 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f4d9e77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f)) else (if page < 17 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else (if page < 18 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f))) else (if page < 22 then (if page < 20 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else (if page < 21 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f)) else (if page < 24 then (if page < 23 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f) else (if page < 25 then 0x9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f9dfe77f else 0x9dfe77f9dfe77f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4d816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b6202f01680a65e12d9784a65e11f9784765e1199784465a12996847e5a111c405e02d015eb01d80bc057d80bc05600bd603b01680afb01680ac017ac05e02d015de02d015802fb01780b40572908fca423329088e7017809c00f9c06e02f013e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027c202100c80470808403a011c202100f8046100f80740231f08ec7c2331f088c742236c07601f00ddb00f806c017d807c03600bb603b00e806fb00e806c017d807c03a01b8c8447f01b807c02f5c06e017003d701b807c02f5c03e017003ee01f00c805fe01900b801f7813c05e00f9e02f00f803e780bc02200f9e01f008803e680b403a00d9a02d0088036680b401a00bb402200d005c9014806401324052011004d20190088026480a4012007,0xa770a1309af094b091e090808f208dc08c608b0089a0884086e0858082b07fd07d007a207750747071a06ed06d706c106ab067d064f062105f405c60599056c053e051004e204b5049f04890473045d042f040103d403a60379034c0336030902db02ad027f0252022601f801ca019c016e0140011200e400b70089005b002e0000) else (if page < 2 then (0x2c211db08466c21118103081740437c0ae04f00fdf02d813c03ffc0c205f027c081f40c205dfa05d0268077e81840ba01dc205d0268077e81840ba04dc205d02d8077081740b604d8103c81840b3840b204900ce102c815c033840b2057024d3c25f4f096d3c2234e03701780a004f025011801d9e06f02f813f3c09e047007e7814409e00fa684b69a11dba04d02280376817409a0459a04b0228036e81340960459e04d025802f5813c09a04bb604f026812ec812408a009d20590248116b813c08e007ce057027811f3813c092047c5032811400b8a06502a8117140aa049022ff01f80bc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b80be7612f9d84b67611f9d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006bd80ec05601b9b84be6e12d9b84a66e11f9b84666e111,0xaae0a980a820a6c0a3d0a0f09e109b309840956092808fa08cc089e08700841081307e507b707a1078b0775071106e206b30684066e0658062a05fc05ce05a005720544051604e804ba048c045e0430040103d203a303750347031a02ec02be0291026302360220020a01f401de017a011600b20084006e00580042002c00160000) else (0x2dc13e09904bcf826412e087b1050824411b4209104682273c15e09f047e782bc12208fcf04f824411f4209d04882373413a091046d08264122089c904c824411392099044821f24122089043cc8244112087c08436040fa079030c081fc0f20618103f81f40c37f0bedfc2c37f09ddfc26f7f097dfc25b7f094dfc23f7f08edfc2337f088c081fc0de03fbe8586fa12fbe8476040fa07b036c081fc0fa07bf606b02d80eff81ec0d603bfe07b035816fe81ec0d603bfe07d03d80eef213bbc84bef212dbc847e040f2077034c081fc0f2077ee06702b80dff81dc0ae037fe07703380dff81dc0ce057f207703380dff81bc09e02fde06702780bf781ac09e02ffa06d02680b74819c092029f206903380a6c214fb08536c2137b084bec212db084a6c211f,0x92608f708c80899086a083b080c07dd07ae077f0750072106f206c30694067e064f062005f105db05c505af05990583056d05570541052b051504ff04d004ba04a4048e045f0430040203d403a60378034a0334031e030802f202c3029402660238020a01dc01ae01800152012400f600c8009a0084006e00580042002c00160000))) else (if page < 4 then (0x6e83341960c5eb067832c117b60cf065822fac1b60cf065e7833419608beb0678334197b60cf066832fa41920c5044ec832418a089e906c832418bd20c906383179c19e0c7043e7832418e087e7067832418faa0c504281173418a085022ea833418a045d5064831408b9a0c90628117fc17e0af04fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fdf82ec15e09fff05f82ec16f7e0bb05b827efc1760b7057ff83ec17e0bbfa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebfc1ee0bf05bfb02f81700b7059029806dec0be05c02dc16409601b7882c4152091f105882b4123e20b105682a7c41620af048f882c415e0a9bf05882bc14fd60bb055822fac15e0ab045dd82bc15608beb05d82b4157760ad055822fc41d20b1054df82dc15e0a7e705b829c10fce0b7057829e8413a099048f0828413e091a104f82641234209f04e82477414209d046df82ec13e09ba104f8274137b60bb04d822f6c17609d04ddf82dc13e097a104f826412fae09f04b821edc132097043eb827c132097,0xc830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f073006da0684062e05ff05a90553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0xd502ae681372c09792049c7023df80fec40635e02fad016d580aea40534e027a5012d080867c03f3601b9900ccb805e440231e00f8d006c5802e240130e00785002c041f20f1070c041fa0f9078c041fe0f9078ff83ec1ee0bfff07d83ac1b7fa0fb06d82eff41f60eb05dfe83ec1d60dbff07e83ec1b7fe0fd07d83affc1ee0e706bfc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bff83e41ee0e7f10768344163e20ed07482c7f41e20ed056fe83c41da0cdf107683ac15be20ed0758337f41e20ed075fc83c41d20a9f907883a4193e20e90738327e41e20e9073ff837c19e09ffd06e836c13bf20d90648267e41b20d704cfc83641ae0c9f1068833c123dc0de068033c1940c60476f833c18e04fcf065823c09fda0cd06282377419a0c5046e6832c18a08d,0x960094b09360921090c08f708e208cd08b808a3088e08790864084f083a0825081007fb07e607d107bc07a70792077d07680753072306f306c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0xde06d035f7033811f4819c04fa40ce047ee069033e50228097a819408ba40ca045f605b00ddb025806ee816c037640ae017ba055022d902a8117e80f403bf407a02df405a01dfa03d01dfa03b016f901c80a790148067c80e406fc80dc033c80dc053e8097a80e79012fa039ea033cc02b98097d019f2033ec06e033b4052025cc047d00c8056e013ac03600b9600d005ec01a00b8e027003c7004801e2803400b14012005ed4757e8072de283138a044808207fc0fffa07dfb03dfc81e7dc0efe2071ed036f581afa40d3ce067dd02eed816f640b3ae057,0x6c0069f067e065d063c061b05fa05d905b80597057605550534051304f204d104b00490046f044f042e040e03ed03cd03ad039a038603730360034c033903260313030002e002c002ad028e027c025c023b021c01fb01da01b90198018001680152013c0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x7d83ac157f60eb065f683ac157f60ed075fb839c14fee0e7063f4839c14fee0e9073f5839fec1b609bfb06d832f741b609bf706b825fdc1ae0c7df06b825fdc1be0d7d906b825fdc1b20d7df06c835fd41aa0c5dd06a8317641aa0c5db06beb8357901a80cc0640314109fa0bd04efe82f415b7a0ad04efe82f41777a0bb04ede82ec15bf20b904cfc82e4153720a904cfc82e416f720b704cdc82dc153ea095f5052d28257d417b7a0a5f505cdc8297d4167660a5bb05b82ce741320959b046822f1c112087a7044821f1414a085c504a82171411a085c504482162c10f1608587042f3019f7039f5039fb035812f781ac057b40d604b,0x7b7079507730751072f070d06eb06c906a706920670064e062c060a05e805c605a405820560053e051c04fa04d804c304ae04650443042103ff03dd03bb0399037703550333031102ef02cd02b802a3028e02790264024f023a0225021001ee01cc01aa0188016601440122010000de00c900b4009f008b00770063004200210000) else (if page < 8 then (0xe046b19b02d80ae04701f00e006e032f107203501a20cf06282125c06e01f00dc06002f01500a6d30270039c80d40660314152091044f703a01ce0d706782dc14dda0eb05802bc14c08eaa800a00300134018a0b0050024410b6004001840bc05c0248114041d58e0606a0330192fc08003f81f40dc05e01d807f761abfab1c0c1c807f037819009fc00d006002c013c09c0488238118020f907883b81d80d00587e03801ba0da06a0273a81b40cc065822b0207202d01580a8012bd808802400a0030012d2022009002800c004c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028e046ed07001836d1abc1ac0d402b0153961c5c1cc066e587030720193811b641b405adb46b106a01536c1abc1a8054d606870660133ab1cb41d406ae8071707501aaaa022810800a00268832e8320091dac1f0078ed60fe03f76b07e01f3811b6f581a27571a1f44197f4319771b17ef1a17e6fd174efc1746d315feaa021810800600278833c17c0af05502467407a01f00f007602a00d7e03b41ce0cc0564001e20ec074034015f3a07f83ec1d603e01e00ec06401ab002000c205c027813404001fe283341936004001840bc05c0280082c006102f01700b00500105f80fe07a03b01b80bc03efd07c83d7ac1960ab,0xeb80ea00e3c0de60d820d5d0d070cb10c680c360bed0b890b4a0ae60ace0a7509f809af0966092a08e00896084c081a07e807b607840752070606d406a20670063e060c05da05a805760537050504e004bb0496047e0466044e0436041e040603ee03d603be03a60367031e02c7028b024101d0016c014900f2009b004400220000) else (0x7883241700ad0548222000fd07d03d01d80bbdc05002741340940467f030017e0b6057027b0017e0ba05b02b813dfc0c005f82e816c0aefe06002fc1740b604f70030014209c04c0243f81800bf05d02b813dc00c00508278130090e0060028413c09c04c7402e01600a905202232815409a0470230117f40ee07603ac1940aac005882b81580a80487603701a00cd0650232000f907b03a01b00b8fa06f03701b60ca04d4001fe0fa07b03b81bd0007e83e81e80ec05e7c03801b20d606a0263801b20d606a03201312803400c00520260047003741b40d40660273f01c00dd06d0350199bc0be04f826812c08ed0058024411c08c0447702c015e0aa053023a000f107703b01d00d09601b006002d0150033a01b00d00648318111a00b0050024411c088d0050024411c08c0444001e20ee07403401610007c83d01d00d805c6c02e014009904a0223801800a104f0270121bc0a004f826812c08ec6053025811c088043fc03a41cc0e406402a3f01da0ea0720330159d80bc05682a814808ccc056027011a08a0426602b012008d0450212000fd07d03b01b9c506482175883540c205f027c600c205701b8080032008eac70303e81b40cc02df106782f815e0a6048f2035019006e029013804801400496013407803001680a8049c505b80dff41f20f107703a019e0cd8003f81f40dc06c02f016c09a03ee282ec077fa0f5066032018a084c805402601120860424001fa0f4078837015b3a05d01e807c03b015006a5c03e01b80c005e02a014803bab1c0c1c807903501a40530007883b81d80d0054f4037681a80cc064,0x126b122211d8118f114610fd10b4106b10220fd90f900f470efe0eb50e6c0e230dda0d900d470cfd0cb30c6a0c210bd70b8e0b450afc0ab30a6a0a2009d6098d094408fb08b10867081e07d5078c074306fa06b10668061f05d605990576053704e00494044b03dc03850362030c029c0279023001e7019d014600e20089003f0000))) else (if page < 11 then (if page < 10 then (0x25e07a03701b00d604a0154b40f406e03601ac09402a9681d80bc05802b811802d1c03e816c07602000e8052000f907a03601920a9ff07883841aa0cf062c001e20ee074034015bfa0f907b03c41d00b8f6078839c19e0c90535d82c015a0a4048822ff81c00c004081f40f3760a004e825012208bbd01f80f807b02d00ea5803b01780b405200cf9073835c1920b3fe07b83981ac0b6e605b02b81500a7ea05d02b81580abe605b02b814e086fe07e03ec1d40dafe07d83a81b40bafc07d83a81b40bad605b0278130097d605b026012e0868003fc1fa0f406e02ee000f107703a01a00c005702a0120030b002000c205e0278124040019bf01fc0ec06e02d813c07c03b8e01f40c2045010007400b2c02680ec05e02d0148076000fd07883b81d00cf066c700b803c010007402800bcf064829812c08e044021ed007803801a40c80480145200d0058028012408c008be02000fa07a03a01b00792e03700f806002f013003a1804c00e004001a00a00258010006102f01600a0020b002000c205e02e01600412803400e006002901300925806c01e00c005a02a0124a00d003801800a40480089400e006002901300900117803c81d80e806802c00e29806c02e014009a04a0064400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044400a00300100044018008ed06683141600a0048823a000f1076033c15e091d0062828012208e042e282f01600ad0550216000fd07a03c41d60bb,0x142613cf1378132112ca1280123711ed11a4115b111210c9108010360fec0fb00f740f380efc0ec00e840e480e0c0dd00d940d4a0ccc0c680c040bad0b560aff0aa80a5209fb09a4094d08f6089f084807f1079a074306ec0695063e05e70590053904e2048b043403dd0386032f02d80281022a01d3017c012600dc0093004a0000) else (0x12c01d80c005a02400e802f6017009d04c8244111b80bc04e8268128091d6206a0330192aa00a403200a004f57358eb1011eb1009c001840bc05702800dc04001900a5f00fa07a03a01b00c203cf405c01f00ec05a02000e802ef807f03e818409a03b016e362e882b8150037013e3405702b007602bd620e00306af07001fc0be054027f203201680ac054026012008a0120027c83b81ce0cf06482dc14dac0cba1c50260122fc08003f81f40dc05b02780fb9f1bb6fc08003f81f40dc05e01d80bfab1c0caa812e037019007c03001780a401c004aa804f008803c00955022005002781140600200088033b51abc0d4066032756381955025c06e03200f806002f0168038009abc1c006002d01580a9da8d5e02397013c07c03b01800bc05a026e046af009f6a381c780bc04f01f008003e016008fc83c41dc0d005b82bc153da8d5e07203501980c9ac40b405602a4780b604f01f00ec04001f00770235781840be054027c780c205b01f00ec04001f0075f010007f03e81b00b803bd620d702d01531b02d815c03601765f06401234483300997e015802cbf00a80146db07001836d83680b58d016c036c680ae0176b106b03500ac054bf40ac05400b0051b641c00da030016a000fd07a036c17609d9b02d80ec03e01c00dc064007afc0d806282e014009904a002e5804d01e00bc05a02a014e582b81580abc505c0280132096042ca00d006701800a402200797013c07c03001780a804d2801b80c005a02901300225004901c00c00520260124bc0ec06e034019c08c026,0x11d5117e113510ec10ba107b1063104b10330fc30f6c0f0a0eb30e670e280e030db70d3b0ce50ca60c420c2a0bc60b2c0aed0a7a0a3b09a10955093008cc08a7088f082b07d50789075706f306a7064305ec05ba057b05560531050c04e704c2049d04780453041403d50396034c02e80282022b01fc01b3015c010500ae00570000)) else (if page < 12 then (0x9401bc0ce03801800a40492c03600f006002d0148032c008003081780aa04501068031416009104702165006502280e006002901363405b02b8150027940114070030014809800bee0e705f02c015e08eaa812e03700f805e02d014807c009d58e060e607201980c92407803001680a804802000880380195500a004f01d80c003a0190088026aa04a007003001480980480110057a01f00ec06002d015007c03a011dc06c01f00f006e02f01680a8053780b003e010007c0320160070022800ec06002d012004401c00b00444009e04901800a404001f008df025808003e81ac076030016d54088014009e02d01480800232e037013c07c03701780a4023840b805802780f803e01a008df023808003e816c07602000ecbc0b003001480980400190044e80fe06b01f00ec05a01a9400dc060029012006400f28034012406e02f01480465006801b80c005e0290124a009203701800bc05202494019c09203001480900331e030813c07c01f00b00463005802b80dc04001900a5f010007d036015403be20cf05d82bc14c091f906b833c1920b704ffc83d01ce0d806482dfdc1e20e906b032416d2803400dc05e02d014ca006e02f01680a4011f20c90548298148088ba409e04c00780317401c009c030007381808f58955023c0d402f015007c02000f807401c004b602f016007c037013008003e01900770030014809804802000880380180089d04b00f403e01d80c005a024005c001fc0fa076036017009e03e01dff03e813c07602f016808003e01dfc07803b81bc0d406402b008a9206802c00c005202000c80223c05702780f804001f00c803ac008003e81840bc05801000763c05e01f00ec04001f00e803a000fa06102f014003a0190064b80dc03701800bc05201f0074a00f204901800a40480089601f40d603b01800b4049b60be05e02ec1640aa01d4b00d804501e00c005a005ba05702b015609bdc06602f01580a004e8250120084dc05e028013a0990466b1030817c0a804f,0x16e01689163215db1592153b14fc14a5145c13e9139d132112ae123b11cc115d10ee107f101b0fb70f510eed0e8b0e270dc30d6c0d150cbe0c670c100bb90b620b0b0ac10a780a2f09e6099d0953090908c008810842082a079007130698062705b7054804e60482041e03ba035602f3028f023801e1018b013400f80088003f0000) else (0x3b41620ae055822a5806c01e00b4054024008c780bc037017808003e0190074001fa0f4075832c179d58e0655409701b80c803e01b80c005e00e0027b02f816e0a604b00db2f87140abd58e06554097019009e03e01780b4052004ed46af2aa04b80e406402780f80760300178013b51abc0de06402780bee8027813809003081700b004f01f00ef1a037819e0be04f825805c01ceac703037819009e02fe283841aa09f048dd00480042e8026003174013c01e8003e41e20e806c033c19a0b7ba009c00e7f03f01f20c0008dd02d3808ae916a4045748b4e09e011007ae80270130021008c001f40f406501d80c005e02dd62073fd076036c1a00cf0668232e013407602f01680a404001d00a63405b02b80fe03fbc03e01c008003e01900b005001c008b004b010006102f013408a03c01800b405202088018409a030016808002200efe07d83a81be0baf907b03781ae0cf064825a5807d03580bc05a029b002000c205c02c013c0411e030813c07c02000f806801d6004001840bc05c0280066f808003e81940b804501e47807c02000f804c01d0006102f014009a02d00e80666c0b603b00f807603801b809a6c0b603b00f806e02600b6b032e87140cbac0cba1c5002e5f0e282172f87141abac0cba1c5042f683ac16c0b005782a011c086d6065d0e281840a204f8e017004001d00d003358197438a055f506c0324140099048ee01f00f006e02f01680a805200ccbe1c5032f6b08003e81d80bb03c81d7381600a004f02480c005e0290046b103781a40c804f017eb032e87141abac40be054027807e740ba03781ac07c03c01d80cb2f8314098048022d5402780bc01e0048003f81f40e806e02f013407c03b,0x138a134e12f71293124911af1166114110b4101a0fce0f4e0ee80e9c0e5f0e3a0e150df00d8c0d670d2b0d060ce10ca20c630c000be80b920b230ae40a6809d0096c093008da0890083907d5077e072706dd067a061605bf058d055b0536051104df047c043003e603b4036b02fc02d7027e020f01c30191015200ee00af00700000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x5d0016809402400a0034e80d605b01f00f007602a00fdf805602a0120031b602f00f8070037013008003e013ee07502c015e0ac0530238115fa0f907b03c4153d00d8068033c1920a90450213c41700a9053029011118030812404001900b001ee80278120061010eb032e871419e0b005002641230007c83c41920a004c8247901980c806282e01400990440213e41dc0e706782dc1600a90530278122036cbe1c50bf02000fe04f01f00efe41ec0f40788360171d60db05f02ec11603afd07c83c41dc0d006482b72f87142000f9078833c161fa0fb07c8364176099e806282dc1600a90488228109740130037011005c014004c90488228113a00cf058028012208c0425d004e02600c2021cf04f823c1090007f83901a80cf05f02df3c12208f04257e2aa804b3c15e08f04245021810997c38a005de06d82dc14009f047022fb584001fe0fa07c03b81cc0de06b65f0e281840a204fd625d004f021009e00f0026b10bf02000fe07d03701900bc05401f6b10e283e40c205f02a5802800e006002000c805002200e0044b80dc03e01780a805200ed805001800b405401100700300116004001840bc0580280076000c205e02d814007602000e80525c06702780f806002f014803be41e20e406a033018a0a90520247e41e20e906a033018a084fa07703b01d60cf06682ab2f87140d4066bf45d105602a004babc1c006a03301900c1c00df06c83501900989700f806002f011803b1b17442500b605401a006002f0125001b80b4052011007003000f74813c09c04c0184043bc0b7050027c13408efd07703b01d60ca05d82ab2f87140b4056d6065d2aa071422004f01800a4040011ff07e83c41b80cd05dc400a004d01800b40400110074001fc0f907a03a01cc0b805b6582e813809bfe07e03ec17409b,0x14ab145f13fb13bc134c12e912ad124a120111aa116b110510ae103e0fb40f4e0f050ebc0e660e0d0dc40d610d080cd90c830c440c150bbe0b8f0b6a0b3b0b190af40a9e0a2b09ec0993091308c7084b07f40785072e06be065a05ea0594053e050c04cd0481043803ee037b031902cd0284022e01fc017c013300cf006b003c0000) else (if page < 15 then (0x3201500a704c0224109da8e826afcba1c507001a80cc060fd06803341940ad04ecb80dc04f01f00c005e029003da82aa8240024010de06b03401980b6050027c1380980488220109fa0f907883b81d00d4068033c1900c50426b12aa047810805402780f806e02000f8012740ee07603ac1940ba01f00f007603700d63405b02b015004902280f8076030017803aaa04440dc05e01f00c005e02000f8064009c08d5e55408f01840a8037017808003e004ba01f00ec05e02d014808003a01a0066e030817806e03001780a403e0190076e02f00dc06002f014808003e01900770232e87142c008003e81840bc0500106e02f00dc06002f013007c03a01900763405b02b015006801d80e006002f0075d01e80dc03e01d80c005e02d00700336c1940c705882a813e0910448212000fa07a03081780a003b00f8076e804001fe0f907703901a80be00f6802800c005202400f806402200ed005001800a404802000c804401da00b704e826412208e0440213f81a009e03b01b80bc05a029cf066832c18a0a004c8244109dc0ed07582f816c0b005782a37013408a03b01b80bc05a029dc03e01d80bc05a0290070032000ff07c83b81c80de06a02fbf81ac09e04d01d80b404800cfa05b01f00ec05402000e80672f87141f20f1070833c1412c036013406002d0148076000ff07e83901a80cf05f4e80fe06b01e00ec05e01a9601f40d603001780b40492803c819c06002f01480937819e0bb05b828013e08488018409a03000e804401d2c03e813406002d0148032fc07f03e818409e03b017ed833414009d04c822ffc1fa0f1074033c19b7c04001f40d605b026eaf07f01840be054027fe833415a0aa05202323805c01d807c03a0199401a005e029008801e5004901b80bc05a0298003f41e80f106682763006102480a403a019ff07e83ec1f20f105be0027813009003080879f83f81f007e03c7f83f41f20eb056e002b013803d01dcb80e406e03200f806e03001780b402400e0025f810007f03e81b80c805e02a00f806e0220097030bf039010007f03e81980c805e02780fa3c05e01b808003e01a0074a00f204901800a4048011,0x189a1851182c17e01797173316f4165d15d3154614bb142e13a113141297121b119f111f10a310230fa60f360ec60e530de40d750d120cb00c4d0bea0b880b260ac20a6009fe09a5094e08f708a0084907f2079c074506ee0697064e060505bb056f052604dc0492044803fe03b4036b032202e302a7026b01d3013b00ae00570000) else (0xfd07c83c41dc0ea0678336000f9078835019e0c906282c0109fe0fd07c83901a80cf05f4001fa0f406f83581a80bcd406782f814009f04c8213501760b704e8264123fa0f907883501a00cf06282c01090007883b81a80d006282c0152084d605c028013e09b04c825810c084f1072033c17c0b70578244109c80b705782ac14e084ff07c83901c20d406782fbb81c80be05d82c015e08e04272033c17c0af0550298109c0cba055503501980c9ac0cd05d828013a0918003e41e20ee06802b41230007c83c419e0ad048fc83c41c20cf0568247e41b40d405b8280132094f906d0364133abc0e406a033019004400a0030013c41c80be05782a411c084f907883a81d30007c83c41dc0e40680334161d58e5a0f607703a81d00e4063029b901bc0d0067832818c0af04270837c1a80cfdf06e835012fd40e405b82a414fe20ef072033fab81cbfc1be0d4067ef835019e09fda06b0353a81cc0e4e00600278130090010c001fe0fa077035019e0bed5e12807f03e00fc06a03200c005e0290124001f20f10770340152091fd07c83c419e0af048ce80fa05b01f00ec05401f8003f81840ae05001b80800320148f016c09e03e01d808003e011bf45d109602b015004d01e00c005510027813406002d010004401db40d90648267fc1a80cf05b828013e084d6255409701b80c804f01f00dc06002f0025d004f026006e017e0465d0e281680ad1e02d813c06e02000f802f9c17c0b805b82c812c036cbc0c004f0260120021e406782f816e0b00578212c006102f01700a00490100066e9027013009000a8042d80ec06e01f00e006e03201800bc04c00e8003e41e80e7070033c1900c7062f1419a09f04880c7a01600a90530223e41ec0f4074036015374023009c04c00e004001600466827c13a091,0x1488143213c1136b131412be127512051194112410c1107810220fbf0f690f1d0ed40e7d0e330dea0d940d650cf20c9c0c6d0c090b960b330b040ad50a990a6a0a520a2309f409d209b0096709100883082c07e3078c071c06b8064505e105b2055c04cf0490045103fa03a403580302029e025201c80157011a00de0095002f0000))) else (if page < 17 then (0xcf06482dc14c099047021f7417409c04d822b901a80cf06282c014009d048f6a357955025c06e03200f806002f01680380098e0b604c025fa81980cb04ddf02e016e0b205702a012c08f01b5f808802b013809002800c00400089403b01680a403a011007002f58871425806602680ec06002d0127883b81d40e807203401980b005663405b02780fe03fcba0cc06403140aa0458003fc1dc0e406f035017c0b7e2837c1ac0d405f02f01760b2d6207f037819009f4e03701780b204f025012408a00ea701b80bc04f025012408a00e004f2035019e0cd06582f816e08401b5e02c015c07c02000f806401c008d6207d03081740ac045eac6af039ca00f206701b80c00520249601b007603001780b4019da8cba1c503f81ec0cc06402b4001fa0db05e02ec14009dcba1c50bf03f810006e02f00f806e005cba1c5070014409e011f007003481980a804c0240114009ac438a0f9037819005f55008a0170050026c006102f01600a004d0100077c41a00af050027c12208caa8023b002000c205c02c014003f97438a0cc0640197b81d60de06b034019e0c8047022eaa04a023003701800a404c02000c802ae8027813805b00dc001fe0fc07c03b81da0e406f036c1980acba010007e83c419a0a0016804401b0007c83d01ae0c705c7b03a01c80cf05f82bc15a0ab0426b12e815575884700c205901d8074033da8d5e5d02aaca00d003701800a4022007c504e824411a086e406a034019e0c50580280132091e406a034018a0b0050026412208ee806ed2aa04b80dc06401f00ec06002f0070012d4024009e02f009003c00997438a085032db01b80ce05701f00e006e03201800bc01dabc23c0e006a015009e03e017807c034016f906c0314140099042eb109b02d80b405902280f80700370197e83e41e20e406d833c19b55009e01f00780138a13a01f00f0076032015006ae902781380900308086000f907883a81c80be05b82bc06dc80cf05d82c015e09f0424001fa0f906f83501780b8,0x16e4168e165215ef1555152614f71487141413b2133f12cf1290124411e0117c113d10cc105b0feb0f7c0f300f0b0eb40e5d0df70da00d200cd40c650c190bda0b760b200b080ab10a720a020982094308b8084507fb078b0766070d06db0684064805d8056804ce0475044303b9032c02e30263020d01ce016a011e00ad00570000) else (if page < 18 then (0x740376955025c06e032013c07c03b01800bc0091e030813c07c02f010007c035abc23c0e002a013c07c03b017808003e01d8003fc1c80d406782ec13f974ba01c5070018009e02f007e5d2e8071423c09c02f00f804001f00c803b1a02d813005e01f00e006402f014808003e00ecba5540e284b81c006e032018007c03001780b401d97438a0e002f813c03fabcaa81c508f04601c008502780f807002000f806401c00aec06002d012008003a019005f2034019e0c505f02bc15a0919600f006002d012006c017974aa81c509701b807c03701800bc05a00e9b02d807c03801b808c02d0007f83901a80cf05d82de000ff07883901a80cf06282bc15a084f907703901a80d0067832018a0a004e8264122084eac7032fd155025c0ac054019009e03e01800bc01c004da06a0324140099043f8833c18a0a0048823810bd58e066342aa04b816c0ae037019007c0300070012000fd07c83c41b40c50500264128090c6c5d109402b81580a801b80c0011c507883501a00c005782801320918003e41ae0c7050027c133e20e406a033c18a0a905002441098d8ba212c05702b015003b0066783141700a004f82681320960474b00f606b01e00c005a024afc03700f805c014004c005c02b81580a90530290120088990488228113b80d003e01800bc05202600700238a0ad0488086e80278138061010dd004f0270130021ba009e04c01840438d016c0ae05401b809e03e01c00c004801f00471419e0cd050026412208c0454e817406d03580f807803b0195d008c027813809802c00df2e87141980c8002e783241800be05d82dc15e0ac0530264120084d5e16007f02000c205c028013c08a0208003fc1f20e806b8326fc02a0130090004cbc16c07601f00dc0600290130023f81ee0de06b034019e0ca050027c13408eff07203781b20d4068033c1980c5050027012208eba055509d02e80f403e01e00ee000f9073835c1930007883b81d80d006002b8158090d004f02480e0060029012008002200eba011e04f02600ae04f01f008804000e8003f41e20cf06282b41238d8aa80ae04f013c01e004c6855409702b81580a803f813c07c00e00275639684b01fa0f107680f006002f0168093c41d40e405b82c01520a4d5e5d02aa83800c1e20ee07383401980b005602a6000f907203841a80cf0628280109800be05b827c132091,0x1af71a5d19f9196c191518af1822178816e1169515d41573151014b9142c13d5137e1300125c11a8115f110910620fe40f710f000ea90e390dd30d630d0c0cc00c500c210bb20b820b430b040ac50a2b09c70963090a08cb083407b4076a072b06ba0630058c052604e9047803fc037c032502cc023f01b2015c011d00ba00490000) else (0xc6c5d109702b81580a802780f807603701865d0e284001f20f406a82dc0fd9741980c8030814409fa00ce04f01f00e006002f014809001df20f407883601ac0cf066032018a0af050027c130091ff078839019e0af04f82441090007c83c41c80cf066032015e0980488224109f20f1070835419e0cc064031415e09e04e0247c41a80cf06282bc13e09d048f141fc0fc07883b41800bb05b02bc13c09d0488233fc1f20f106a033c18a0af04c024411300078835019e0c806282e815e09804882272e87141e20d505c02a40fc078d626342fd04b815c0ac054019009e03e01800132e955038a12e037013c07c03001780b405200eed46af32e955038a14e070019009e02f00f806c02fc08dda65d0e285801c008002780800330007c83c41c80d406783301920c005702b013e09d04c0244109e20cf06482a413a0910477c83c41c80e006f035019e0cc06483141580a904e0244109f20f107203841a80cf0648314122084027eb12e8047813c098042015c09e03e0100013f41f20f106682775785f81c80e004001fc0fa064030015009e03ef907883b81a80d0064031415a0910427c83c41c20d40678274123f00e9072032018e0a8c6c5d109402d815c0ac0540124061f20f1070835019e099048f6a357997438a12e02780f806002f01680a404401fd625fa09702b015009e032013c07c03001780135797401c006002b015003e01b0030013ab1c0cbf455409702b015006402780f806002f0026783141600ad04f8274123fe0e406a034019e0c9062825812208e044c001fa0f107703901a00ac0548247b51c5cd5e63409702b81580a802780f8009da8d5e65d31b174038a11e07f02b813c09802a013c07c02000270834019e0c504f824410b0007883901a80c806282f815e0910424001ec0ee06f030017e0b6057027bc419e0ad04f8264123e20e406282ec15a0a904882125c04f01f00c005e023aa812e037013c07c02f01680a4009abc1fc06f032013c05f55023c05e02780f806e02000f802800997438a0fe02f813c03f974ba01c508f027010a04f01f008003fc507f83c41c20cf05d82dee815540e7ac42380e002b015007601d00cf0232e955038a16107003500dc054028013c07c02f010007c01dc505f02f01760b7055026b9019e0be05782b4122084ee06f03501a00cf066032418a0ac050027c1380980488234109d58e0655409701b80c803e01800bc05a01f0026b12e8047813c09802a013c07c03b010003b8a0df06a02f81780bb05c02df58858010006102c014009e0450107703501a00cf06282f814009f048eaf2e804781c00d404f02600a804f01f00dc05e0208003fc1c80d406782f8177c08d5e06102d016408a019,0x1ec81e3b1dd51d891d0d1c5c1bf91b611aca1a6719c2194518ba185417ba1720167915f9152d14d71419138f130212c6122c11af11591110109d10470fa00f060e860ddf0d890cff0c8e0c010b330add0a5f09ee09a5094208f80885083907b9076d06ed06960671060b053d04e6049003c5032b029e023a01c7015700b000590000)))) else (if page < 22 then (if page < 20 then (0xb001f40c204f024807c0333605b01e40ae03b01b807e000fd07c83d81d60cd04ccb00d604d01d80c005a011c505c02d814009e04c82172f87142000fd078833c1610007c83a01920a004c82466c0b603f81e40760370134001f20e806b82f816e036f9078833c192099043f8833c16e0af056827f3c1920b7057826410fc507e83e41e20e1066fe83e41e20ee06802c25803b01680a402200bc004e0260120061010eaf07001f40ba05600ec700c204d01680740330007c83d01e20d8054c001f20f40788324133fa0f907883a4177800b605400e4033f80c0056027007bc58d6065d0e2e282b01500a5ba02780ec06e01f00e8066000ff07d03b81a80cf05bf563819abc1c80e005b02000fe06402b813c07c03801b80c802d7402c20ba04201e80c204f01f00f007602000f80640097e81e20b105780b00512c03e813406002d01500472e87142c00e004001840aa04f0104001e20ee068032418a0c005702641200890186b032e97401dc0d4068033c1980c9062827c11c08c0440070031a80cf05f02ec13e09d04b02130017c0b704f82741330007e83c419a0a004e8232aa04780bc03b01b808003e0110024780ae04f01f00dc04001f008c001fe0f907703901bc0be05ddd02aa84b023803c01800b404001d008ff03e41800bb05b8290128011d6065d0e285e00fa079030817809e02d0148083581974aa81c508e01f407803801b80c005a029012008003a01900a55408e012408a03c01c00dc06002d014809004001d00c80500097e025810007883b81d00d005780c005201d008c001fa0f907883a01c80cf0628264109ac4ba011e06a02780fe05401f008003a00e0024001e20ee06a034018a0ad0548212fd1744aa811d05602a0070030010006402800a00265d0e28354098048d6065d0e283c41dc0cf05f028013fac4cba5540e283901aa08404001fc0bc05402780f806e02000ff02358197438a16007f038010004f010007c03b0007883501a00cf06282bc152084d6065d0e284001fe0fd06782bc13f0007f83f41f20f1072035018a0c005b0264109ac4ba455504c00639f83f81f80c003f01e0023ac42c00fc07002000a004f022808003bac425c066032013c07c03b01800bc0230007f83901bc0d405b82bfe01d60e906402a3681a80c905b8264128088,0x1a4019e91992193b18e4188e183517de1787173016e7169e1655160b15c21578152f14e31499144f140513c9138d1351131f12f0129a1243117510c11075101e0fab0f130e450de20d990d420ccf0c6b0c070b870b240a8a09af08e1084707c9072f06be061705d80565049703fd038c03190281024201e9016900e9009200560000) else (if page < 21 then (0xe0465d2aa071429c06e028013c03e01b00be5f0b003140fe07d03081500a004f02280832f858018a08003f81840a004f02280800330007c83d81bc0da06a02dc15c0a804c80db5019e0c705b028013e09d04c0238109ac42fc0e404001fc0c805402780f806ffa0f907883901a80cf06282ec15e084ba055408c02701300370148080014004d621c509703e40c803e01780b405200ed625540e284b80dc03e01780b405200eaa811e042018409e03e01d807c032004ff07203601a80d0067831812c08e045d801980c804001840bc05402800740330007e83c41dc0d406683141600910425b01e40dc06701f00dc064030017803b5884b80dc06402780f805e02d014807f5885f81a808003f81f40c805402780fb1a01b809a03b01800bc05a026012003b7013c07c03b01800bc05a02000e802e000f1072035019e0c505682a4109fe0fd07c83c41dc0de06282f808b2e09601ac07c03c01780b405200ed6217e04001fc0fa06402a013c07d2c08e00c005a024010007402800bff07e83e41e20e406c035018a0848003e81840bc0500100074034014aa812801b80c00520240088028009550230029010007c03201400500132e974038a05a00f806402e00a0027f83b81bc0d0065031817e09f0427883b81c80de06782f815e0910424001fe0f106a033c18a0b00568213e41e20e407083781a80c505002134014007002d014808003a0110047140fa06e03580ec06e030017803b8a08003f81f40dc05e01d80dc0357809e04d01f00ec06001f00e804758197438a06e01d80dc05e02d014d540880184092030016807c0230007e83c41dc0e406802c015397438a12803500e0060029002fc83c41c20dc067826412204ff907883841aa0cf0628274123fa0f907883b81d00e406802de000ff07c83b81c80d4057827f5819741e20cf05b8274132091c6c5f907f03001740ae04f00fe6c0b601f00dc06402900c801f8a13a03f816c07803b01b807fe41e20e4070835015e0910427f83f41f20ee075835c1a80cfe284001fa0f106a033c1920b08003fc1c80de06a033c18e0bec205c02b814007001f00c8052b80d003b01b80bc05a0290074001fe0ee072035016e09f9600c005e02d01200740170007e83c419e0c505482478a0e106782f817609f048f503a01c80b705802a4111ae0c9063029813e091043fd02f81780bb059022c075fa0f1067833413a08c045ce80fa05b01f00ec05401f,0x1bb01b231a961a09197e190118811804178417041684160415871509148b140e138e130e128e121211a1113110c0104d0fdc0f6c0efc0e890e160da30d330cc30c520be20b730b020a910a2209af094908e5087f081c07b9075606f2068c062605c2055e04fb0498043403d0036e030b02b4025d020601af0159010300ad00570000) else (0x65f0e284001fe0fd07c03c41c80de06a03001740ae054027c121c08cba57e0e281b80bc04f01f00c005e029010007c023c08cba5540e281b80bc04f01f00c005e029010007c023fc0d804f01f00c005e02d0150038019c508003841aa0d0060007b8a0ff07e83c41c80d406002e816e0ae04e8240109ac038a0ff07e83c41c80e006a03001740a804800bc03fac038a10007e83e81f00f707883901800bb05b02b815009002f00f803fac038a0ff07e83c41c80c005d02b815209eff07e83dc1e20e406a033c18a0c005c02b81580a904e824010804c00c6b032e955038a11002780bc05a020008f141fe0fd07883901c00c0054027c12007901f00bc05bc507f83f41e20e4070030015009f04801e407c02f0167142000fd07c03c41c80de06682e815c0ad054027f8a0fd07c03c41c80e006a02a413e09d04ceb00e284001fa0f107203801bc0cc06002e816c0a904f82400fc07c01f00ec06002f016ff83f41e20e4067831417609fe203c41c80c00407882c412202e0147c83c41c20d5054c001fa0f1072034019e0c9063830015c0ac0487d03c41dc0eb06783341557c04001f40f406102680b78a0fd07703901a80d005d82dc13e084e283901a80d005d82dc15e09d04c82138a10007e83c41c80af05682132f974038a16007e83e41e20e404f823810007f030814009e020e284001fa0f907883901b00d405b82138a11007f03c41800b105781f8040011eac65f2aa071425e0e404001fc0c204f017808003ffa0db05f02ec16409d01d6340e284001e20d406802b8120084018e5f0e283f41f20f1072037813208ed6065d2e8169838a0fd07703901a009f03080840234009a03c01800b4054024010004401dac0cba5540e2844009e030016808002355022005002781140600200088023e41b40d405b8264128088ed46b032e974038a0e004f026009e03e01800800230007e83d01b60bc04df6a32e87141c008003f81900a804f01f00ec040019ed465d31b174038a0fe057027813004f01f00c0040011eac70332e87142000ff07e83e41e20e4070030013a0908003e41e20cf06282bc1530007f83901a80cf05d82be000ff07e83e41e20e406a031413a084e284001f80fb07b03c41c80d006783001740b705882b81580900427883a81c80d706782dc1620a9fd06d83301780ac05002741280900424001fa0f406d832c179fa0f1072035019e0c505d82dc13e08401d00dbe41e20ee070835019e0c50580212aa04780bc04f01d80dc04001f00255409604a023c05e027811407c03c01c00c005a029012008003e004eac70331a155018a0b605702b015009803f81b00cc04f02280f0071c0cc6c5d109702b8158072032013c07c037018004801c004fd07203781a80d0067832415e0ac0500274132090042756381955010007f037019c0c805e01b80c005e00e00263409b04b82500b605702a00dc04501f00e0060029ba009802780fc06e03001680a404001d008803b5784b80e406e03200f805e02d014808801c004e406e034019007c03701780b40520120070013ab1c0caa812e032013c07c03b01800bc00997438a17e066032010007f03e81b809e03e,0x23df2311225d21a9212d20d620311f7d1e951e081d231ca31bf11b3f1a9a1a0f18f318901853181717db174316ed16961618159a1536146813ea136c12c5126f11ef117c10d510590fd90f660f100e690e1f0d780cc40c100bb90b620ae40a0b09a8092b08e1084a07da0767068c05b104f0043f038b02e4024a01b0011a008d0000))) else (if page < 24 then (if page < 23 then (0xf807003000f0060fe06002b00fc02ce006002b00c002ccc06002b009802cfe06002a00fc028fe06001f80e7f80c003e01cfe0180078039e002b80e602efe06002600fc018e006002600c0018fe06002700fc01cf806001e0027c00c0030004f301800ae02600bbf81800ba03f00ebf81800b603f00dbf81800ae03f00bbf818009e03f007be01800ba03c00ebf01800ae03e00bb8018009e030007b0008103f01e00e0060c004e0240038010c0057024005c010c004f024003c010e006002400c0010fc06002400f8010fe06002400fc010c004c0240030010e006002b80c002ec0057027805c01ec005702b005c02cc0057027005c01cc005702a005c028c0057026005c018c005700b8027ac038a0ff07e83c41c80e006a030015009e04800b804397caa8110062813c08a030014808003e0110026b132f07141c00c005d02d81580a804f024007c020d6065d0e284001fa0f107702c35807142000f107203501800a90177141fe0fd07883901c00d4060027c12002e010f141fe0fd07c03c41c80d406002a013e0900176b032e87141e20ee07082f813e091e283fc1f80c0050027c0f802f01680a72e974038a12e04e013c07c03001780b405202000f8064024004cbe5d00e283fc1fa0f105b82440c2021d6265e0e283fc1fa0f107703401800ba05602a00f203e017eb132f071425c0ff07e83c41dc0c005d02b015003e017eb00e283fc1fa0f107203801800ba05402440f202f010eb00e283f81a00c005d02b01500a004881e407c02fd625540e284b82000ff07703001740b705602a007c02f01680a403fac4c6a5d00e283fc1fa0f107703001740b705602a007c02f010756381955038a12e06002e81580a801f00c005e02d0135d009682e80dc04f01f00f007603001780a8052004ba010007e83dc1a80bb04f02440c2021d601c507f83f41e20e407003501800bb05402440f202f010dd008003f41a80c905d8278122084030808758197438a0ff07e83e01ee0f107203201516c08003b01840bc050027813407c03801b80b404c02000f8076e802ec16e09e04882100c2021d601c507f03f41f00ee07003501a00c005d82a012207e01f00e005e021d5e16104001fc0dc06402780f806002f01680a403e004,0x1998195c192018e418a8186c183d180e17df17b01774173816fc16cd169e1662162615ea15ae1572153614fa14be1474143813fc13c013841348130c12d012941258121c11e011a41168113910850feb0f440ede0e6b0dd30d3b0cc80c4a0b7c0afc0a3b098708d3082c0751068305cf052804a803e7035a02cd0202019c00b40000) else (0x5f80e284001e20e406a034015a08402c014006002000c804401dc507f03541800b604f00ff2f04001fe0ee06f03001740b604f027013009002780fb8a0f8070035019a0bb054828013a0990425d007f83b81c80d4068033c18a0bf056828013e08400e00638a0ff07883901800af050027c038018e284b82000f107203801800ae04801b80c003e008803b5897e423c0c005d02d80a804f010007c01dac4ba011e06002e816c09e04c015009e03e010005c01d974ba01c50b0838013c03e01800bc040011eac7033581974aa81c501f00bc05a02000f80478a0f1072035017c0a004f82135897e02200ac054014009e020008dd006f035019e0be050827c132084030813406001100765f0e283c41c80be050027efc15502200ac054014009e020008f8839019e0be05782b4109c507883901c00c004f02400fe07903000ffb5155418155438a0d50606002b813809801700572f0300120010aaa0fc06001f2aa838018006002a55506002a00515541800ae017555060027003955418009e00f60027812004f017803f8a0c004c0214031c506603201800ae0177141980c806002a0051c507003301900c00307141f80cc06403000f9c506763706065e31a83032e03038a04ec6a0c005d00eb2f030017403ae0050827c0c001c00c6002d81500360146002d81580360166002d815c0360176002d813c03600f6002e815803a0166002e815003a0147003001500600146002e816c03a01b6002e815c03a01770030017406001d70030016c06001b7c03000f0023e006001800478004081f80f80780387003000e6060c004f027003c01cc806002d8090036c806002b809002efc07003000f8060fe07e03000fc07cfe07003000fc060fc07c03000f8078,0x13eb131d12c61212118710c610480f960f090e550dc80d2e0cca0c570ba30b4a0ad70a8109f609d1099f0956092408f208b30881084f081d07eb07a20765071b06d10687063d0627060f05ea05d205bc058a0558050f04d30497045b041f03e303a7036b032f02f302b7027b024c021d01d301a40168012c00f000b40078003c0000)) else (if page < 25 then (0xf107203801800b704000ffe41e20ee070035019e0c506002b413c09c04c8244108020e806b032e97e0ba05540e284b01f20f1072038017c0bb05b826412207d017f6b07883901a80cf05f01f80f197c38a0f907883901bc0c805f02dc164091f907883b81c80d006682dc1520910447141dc0e406f03501a00c805f02e016e0b205702a011c084f1072038018008003e00ff5803c41c80c005b02bc10003fe283e41dc0e406a034017c0bb05b827c11c084e283c41900c005882b812206a034018405c02000cfc03c41c80c00405d0050824403c01cf1072033c18a0be05b82bc123c50a704781f00e0060027813807801f00bfc41c80d406783141520a0048fa03901a80cf06282fc16e0a4050027c13a09104279033813c07c03801800bc0520240077883901a80cf06282b4140091f1072033c1980c505b02bc1400990488213589974aa81c508f03800ac03e01b80bc04001f00ec7c19e08003081780b804f01f00c005e0260106b12fd17e023e0ac05402780f204f01f00dc06002f00265d2aa071423c0e001f00dc05e02000f8074009c507883501800af04f026412374038a0e006002b015007d03301900c005401f00c005e02d0148013801800b604f026006c021d601c507003401800b004f0260122088f1070033c1800af04f0260122088d6063407f83c41c80d406002d815c09f04e82000fa03e8003fc1ec0ee06f030016c0ae04f65d2e8155038a09c037017807c03c01780a404001f00e80640098d015c09e01f80df5818d01fe0f107203841a80c005b02b813c09804000f806e020e00600278138098010ff038018009e04c01f8043fc0c005d02d813c03f01bff030015c09e01f80dfc41c80c00480202aa07142740ff07883901a80c005f82e81620ae050027c13a099048021007803b01900bc009ac42c00cc064030010007d03081780a0020d6265d0e2858010a08003e81840bc0500106b132f858018a08003e81840bc05002280835807142200f8078830016e09903c00c0040011d6065d2aa07142c20e003080f806002000f8047811abcaa811e030815009e03e01b808003e0110025540e285840c205e02800f806e030010007c022004e284001fe0f907883901a80b00426b12e8071422009c04c0140060020008eb00e284001e20ee068030015c0a804c024006e03001000471b02d815c07f01f80eee80f406e01f00ec06002f015006801d7e01e20e406782f815e0900470210063ac038a0fe06001f807c03701800bc05a0190088033f41e20af0568290119fc0c005d02d813c03f00fe5e06002e816c03f00fe5f2aa0714220030010006402397caa81c508800c004001f00c80472f955038a110018008003a01188013c092030014807402200ed625d00bf827813008003f81f409e04501f00ec04000ecbe5540a7044018a084037017809e045018008002200e00277039019e0b705802bc154084,0x20f0209a1fdc1ee71e811df41d771cb81c621bfc1b641abf1a831a4419e1195618f3184f17d3177016e6163f15a714f3145913f5131a12c4124411d4112010af0fe10fa20ed40e8b0e350ddf0d960d5a0c310ba40b170a8a09f0095608af0808079707170656060a058d050d0466041d03c7037b031502a2023c01d8012400630000) else (0x3c41c80cf05f02ec15e09104265f2e807142fc0a104882000fe07d037018407e03700cf141fc0f106a030016c0a104c824407e02efe07883b81a80cf062830016c0a0048821007e02e,0x24601e3012f00a40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1604 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10145 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x2001000008000480080000002001000000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10146 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10146 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10146 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10146 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10146 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10146 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10146 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10146 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10146 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10146 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10146 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10146 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10146 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10146 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10146 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10146 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10146 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10146 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10146 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10146 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10146 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10146 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10146 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10146 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10146 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 4, refAt (1600+i.val)<10146 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1604) : refAt i<10146 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10146, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1604) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10146, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1604
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783856481e0e0d4a0783840681f5a0557051d0155c2edc055703a70155c0eac05570add0155c2ecc055706bb0155c19cc055706250155c184c05570bb90155c0f440557039d0155c043405570c690155c2eec05570c330155c0834055707c30155c0a840557029f0155c2c14055702510155c2d5c05570a530155c056414f9025184eb828a2021b0c690086c2b74021b0bbb0086c30cc021b020d0086c1f0c021b02a10086c043404a302510155c0aac0f07078303f3c19940fcf04f505fe41e0e04ea078383f481e0e0e46078380cc8241a0e4702710391c30d40e470ba50391c02ac16bd02ab812880aae04ea02ab863480aae186602ab856e80aae177602ab815080aae053e02ab815581c8e03ba072380ef81c8e11d2072383d782f0a0557010d0155c31a405570add0155c2eec05570c330155c0834055702a10155c0aac0e470bb70391c14740e4701b30391c05d40e4705f9050e40aae15ba02ab85dd80aae021a02ab83e480aae18d202ab813a80aae0fd202ab812880aae186602ab83e180aae177202ab831280aae0e7602ab852180aae033202ab861a814b204a30c690128c043404a3024d0128c30cc04a30add0128c0a8404a30bb50128c0944055702ab0391c0d640e4706230391c1bbc12f902ab812880aae15ba02ab815080aae177602ab861980aae04ea02ab863280aae18d202ab819d80aae041a02ab83e180aae021a02ab812680aae0f6202ab814a80aae176602ab85da80aae0f9202ab815581c8e176e072381d081c8e073a0723837781c8e18f2072382a081c8e07fe0723831081c8e164e0723836481c8e12ae0723832f81c8e18e60723805081c8e06460bae8377c2edc0ddf03a10377c0e740ddf02750377c2eec0ddf00ab0377c028c0ddf065f0377c282c175d02ab856e80aae177602ab808680aae0f9202ab863480aae04ea02ab83f480aae04a202ab815080aae186602ab863280aae052a02ab85d980aae177202ab81d380aae0c4a02ab839d80aae075602ab84ab80aae033202ab81ff80aae18ee02ab82a080aae064602ab863c80aae144602ab805580aae073a065e8128c2b7404a302a10128c2eec04a30c330128c09d404a30c650128c043404a30c690128c2ecc04a30bb90128c147404a303d10128c2edc04a3039d0128c188c04a306250128c1cec04a307e90128c1f2404a309570128c066404a30b5d0128c31dc04a3065f0128c0c8c04a300a505d84043604ea010d86348043615ba010d85dd804360f86010d85da8043618fe010d83f38043604e2010d8086809460c16025183118094607fe025185db809460a820251828f809460c8e0251861f80946013a025181d880946175e0251812480946042e09b08086c1f9c021b02710086c31fc021b0c710086c09d4021b0c690086c0a54021b0c330086c2b74021b0bbb0086c1f0c021b0bb30086c2ed4021b03a50086c0ea4021b03e50086c0944021b03ab0086c189c021b06290086c1864021b03a70086c2edc021b03a10086c147c021b06470086c30fc021b039d0086c029c021b0c790086c2664021b01950086c065c021b05410086c151c021b0bdb0086c19b4021b02650086c319c021b06610086c0f2c021b06030086c257c021b02b70086c0b8c021b00ed0086c0b4c021b061d0086c14d4021b00ff0086c03f4021b010d0155c15bc05570a4d0155c13040557079b0155c1b54055703ef0155c0bb4055707830155c0aac01a9025183f38094604e20251863f8094618e20251813a8094618d20251814a8094615ba025185dd80946186602518106809460f86025185d98094605420251814f809461772025181ff809460aea025182b1809460a820251863c80946015202518079809460156025183238094607a6025185d280946176e025181ce8094602e6025185f1809460f7a025180cb809460c2602518312809460ce602518360809460d76025184148094604ca02518633809460cc2025181e28094618560251815b8094605c6025180768094601fe0251807e80946028602518526809460982025181308094607de025181db80946089a0251812881bbe04ba06ef843b81bbe09a206ef837781c8e04160723829781c8e0c0a072380fe81c8e0e4603ba83f3c31fc0fcf07e70401c0eac10070c6f0401c0e9c10070bb7028e41f9e04ea07e7863881f9e053207e7863f81f9e11d207e7863481f9e052a07e7861981f9e15ba07e785dd81f9e0f8607e785dc81f9e07fe07e782a081f9e18f207e7840181f9e073a07e781d081f9e07a607e781e881f9e176e07e7804f81f9e036607e780ba81f9e0c4a07e783f382ec211d30c690474c2b7411d30bbb0474c30cc11d3020d0474c1f0c11d302a10474c0a7c11d301dd0474c077c11d301e30474c2f0c11d306c90474c06cc11d308e90640c1f4c190303df0640c1d1c085d080381ff8200e0a820803863f8200e04ea080386348200e052a0803856e8200e17760803863c8200e10060c8186408320e176e0c8385d78320e013e051e8640c200c19030add0640c2ecc190305630640c2eec19030c690640c0a54190302750640c0ffc190305410640c31e4190300f30640c0a6c19030c7f0640c31c419030c330640c1f0c190302a10640c0a7c190306130640c1894190306bb0640c218419030c810641c099419070c830642c30ac190b06610642c0564190b0c850643c2e9c190f0b9d0643c290c190f00a50643c1ef417490803856e8200e1776080386348200e052a0803813a8200e07fe080382a08200e18f20803863f8200e1866080381068200e0542080386438200e176e0803828e8200e10d2080380d98200e02ee080382fc8200a190f0add0643c2ecc190f05630643c2eec190f0c690643c0a54190f02750643c0ffc190f05410643c31e4190f00f30643c0a6c190f0c7f0643c31c4190f0c330643c1f0c190f02a10643c0a7c190f06130643c1894190f06bb0643c2184190f0c810643c0994190f0c2b0643c0564190f0c830643c1984190f0c850643c321c174d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74d813281d361736074d853d81d3602b206e28155c30cc05570add0155c2eec0557051d0155c2edc055706250155c1b2405570bb30155c1aec055706c10155c19cc05570bb90155c0f440557039d0155c2f340557010d0155c31a40557020d0155c0a840557029f0155c2d04055702ab03a6c2e6c0e9b06e303a6c05340e9b015903a6c29ac0e9b066103a6c1e0c0e9b0b5703a6c29f40e9b08b903a6c1d340fcf016d03f3c2b740fcf010d03f3c14740fcf0bb703f3c2ecc0fcf06e303f3c056c0fcf062503f3c31a40fcf0bbb03f3c30cc0fcf020d03f3c1f0c0fcf02a103f3c0a7c0fcf0c5b03f3c2cfc0fcf056903f3c2d8c0fcf01db046e41e0e1776078383e181e0e05420783812581e0e1452) (ReplayFast.packedGroup 2 0x74d808681d3618d2074d814a81d3615ba074d85dd81d361866074d810681d360f86074d85d981d360542074d814f81d3618ca074d828e81d361686074d85db81d36074e074d831281d360d76074d81d581d360d92074d81ff81d360a82074d863c81d360556074d844081d36120e074d863681d361672))))
def a0 : List (Nat × Nat) := [(134,0xf1072030010003f), (296,0x7e83e41e20ee07203401760b7), (341,0x3c41c80d406002dc15c09e04001fc0c202e), (887,0x32f07141c20c004881fc07e02f), (913,0x1fc0c005b027807e02f), (934,0xf107203801a80c005f02dc10002e), (961,0x38a0fd07c83c41c80d406802dc132084)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f180d080fc6021a03f1863480fc6186603f1856e80fc6176603f185dc80fc60a5a03f1828e80fc607a203f185a180fc6176e03f181ce80fc6074e03f1830980fc60ce603f1835d80fc6075603f1835a80fc607e204498224814f604c6053d829e815a604ca056980ca815a6032e05698633815a617ae0569859c815a60b9e056982b7815a6173605698346815a603a205698073815a616ba0569831a815a602b20a74829ec11240a7b03f1029ec2b740a7b0039029ec2d0c0a7b0c69029ec14740a7b0bb7029ec19cc0a7b03a7029ec0eac0a7b06b5029ec18940a7b01a1029ec2ee40a7b052d029ec30cc0a7b0bbb029ec0a840a7b0c5b029ec14f40ad30b5d02b4c09240ad301d102b4c2e6c0ad3056902edc173c0bb7078102edc2574069d05cf859c8173e176605cf828e8173e176e05cf835d8173e177205cf81e88173e073a05cf83678173e17ae05cf859e8173e0ade05cf835581a320ad3044902b4c0fc40ad3053d02b4c2d740ad301d102b4c2e6c0ad30add02b4c14740ad30bb702b4c18940ad30c6902b4c09240ad30c2102b4c09cc0ad302a102b4c2eec0ad30c3302b4c316c0ad30b3f02b4c31840ad30b3b02b4c0aec0ad3003902b4c06840ad30bb902b4c14b40ad302d102b4c1ef40ad30b4302b4c19cc0ad303a702b4c0eac0ad306b502b4c2ecc0ad306bb02b4c1b040ad3061302b4c2dbc0ad30b3702b4c08340ad307c302b4c263c0ad306e902b4c1f9c0ad30b5702b4c0d3c0ad30b8902b4c2cf40ad3074902b4c29140ad308cd02b4c146c0ad300dd02b4c1ab40ad3010302b4c04140ad3014302b4c140c0ad305db02b4c15fc0835053d856e814f60542053d85dd814f61866053d8630814f61676053d862d814f60892053d83de814f607e2053d801c814f61686053d8634814f60a3a053d85db814f60ce6053d81d3814f60756053d835a814f60c4a053d8364814f61766053d835d814f60d82053d8309814f61772053d81e8814f6073a053d85e6814f60342053d8296814f6021a053d814f814f60536053d853a814f608ea053d80aa814f602b2053d80c8814f6086a053d8024814f61672053d853d814f60c6a053d8367814f60f02053d81a7814f616c6053d84ae814f601d2053d812582d5a0093025d0024c05f4009301810024c0e640093051b0024c01240a7b012103154112607e20449828e81126176e044981d3811260756044981ff8112615ba04498360811260ce604498312811260c26044985b7811260f820449801c811261686044980d08112617720449829681126021a044986348112617760449861981126041a044983e181126176604498150811261682044981558112608f204498042811260492044983df811261842044986218112615b60449814981126046204498117811260a36044982f681126003e04498025818aa07e3051d01f8c2edc07e303a701f8c0eac07e303ff01f8c150407e30c3301f8c2b7407e30bbb01f8c189407e306c901f8c2ecc07e3003901f8c2d0c07e306bb01f8c1b0407e3067301f8c184c07e30bb901f8c0f4407e3039d01f8c068407e3052d01f8c043407e30c6901f8c0a5407e3020d01f8c1f0c07e302a101f8c0a7c07e30c7901f8c29d407e3014d01f8c056407e302ab01f8c098c07e3090701f8c099407e30c6701f8c2b2c131102ab828e80aae176e02ab81d380aae075602ab85dc80aae07a202ab81ce80aae179a02ab85a080aae0ede02ab813280aae116a02ab845c80aae068202ab846e80aae042602ab80b5815f20073010d001cc31a400730add001cc2eec00730c33001cc0834007307c3001cc0a840073024d001cc1ec400730037001cc06cc00730175001cc17e41439003785dd800de128e003784a6800de0fb600378126800de1766003785dc800de0a3a003785e6800de167e003785eb800de167a0037859c800de1676003785db800de0576003781d3800de0ce600378360800de0e760037836d800de075600378132800de033200378139800de168200378447800de0c12003782d4800de00720037801b80aae00d202ab85288292203430c6900d0c2b7403430bbb00d0c30cc0343020d00d0c1f0c034302a100d0c1d34034302ab00d0c06cc0343053d00d0c05d4034301d300d0c068407e303df01f8c17e407e30c4f01f8c311c07e3044901f8c0fc40ad307b902b4c1f440ad3055d02b4c08d40ad3082b02b4c10340ad30311037b40aae0e9a02ab808680aae186602ab856e80aae176602ab815080aae053e02ab828e80aae168602ab85db80aae0d7602ab8155815a603ae056980e5815a616ba056985cd815a60dc6056980ac815a60ad205cf81328173e032e05cf853d82ce20ad30add02b4c0aac0ad301d702b4c2d740ad3010d02b4c14740ad30bb702b4c2ecc0ad301cb02b4c2e6c0ad306e302b4c056c0ad3015902b4c055c0ad30bbb02b4c1ef40ad3061302b4c0e9c0ad303ab02b4c0ffc0ad303c502b4c30cc0ad3062502b4c1b240ad30bb902b4c0f440ad3039d02b4c2dbc0ad307c102b4c31a40ad307c302b4c0a840ad30c5b02b4c1a440ad30b3f02b4c09840ad3058702b4c173c0ad303bb02b4c1c4c0ad30b5702b4c1a040ad3056903aac2b5416c50713815081c4e17760713862d81c4e18c2071384e781c4e0f7a0713831281c4e0d92071385d981c4e0d76071381c181c4e15960713855f81c4e18be06ce8155c2b7405570c690155c147405570bb70155c19cc055703a70155c0eac055706b50155c2ecc055706bb0155c1b04055706250155c043405570bbb0155c30cc0557020d0155c1f0c055702a10155c0a7c05570b410155c0aac0e270b5d0389c09240e2709cb0389c07340e2707df0389c0a5c0e27071303aac2e6c0eab0b3f03aac2d5c0eab02db03aac1d540fd30b3d03f4c1fa41007019b0401c1ba411b907e985cd81fa6168207e9828e81fa6176e07e981d381fa6075607e985dc81fa607a207e981ce81fa6167207e9845a81fa6138e0c2a83f3c08340fcf07c303f3c1ba411b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31b81ef80c6e18b6031b846780c6e107e031b824480c6e1222034e80bcc0e5c02f30c6900bcc2b7402f30bbb00bcc30cc02f3020d00bcc1f0c02f301b300bcc0f7c02f307af00bcc0a8402f30c4f00bcc311c02f3096b00bcc11cc02f305bd00bcc0c6c02f3041d00bcc11ac02f3017904b64107602ea041d8106810760366041d82fc810760f86041d81ef8107618b6041d8630810760912041d830f810760d4a086a81cbc2b74072f02a101cbc30cc072f0bbb01cbc05d4072f020d01cbc06cc072f05f901cbc31a4072f07c301cbc0f7c072f07af01cbc0a7c072f0a4301cbc244c072f0397020ec1074089307d30224c1ef40893037b0224c313c08930c470224c10bc089301db03bf40fc60072) (ReplayFast.packedGroup 2 0x20ec2ecc083b02a1020ec0a7c083b03a7020ec184c083b0673020ec0eac083b03ff020ec158c083b0541020ec1aec083b03af020ec0ec4083b0a7d020ec056414a5031b856e80c6e1776031b83de80c6e0542031b861980c6e12de031b80ba80c6e041a031b80d980c6e0bf2031b863480c6e0f86))))
def a1 : List (Nat × Nat) := [(27,0x7141f20f107083501800ae054024407c02e), (28,0x3c41c80e106a030010002e), (36,0x1ac4aa813606a02d813e09904b82100fe05401f00dc052004), (188,0xf107203801a80c005b02bc13c080), (208,0x7883901c00d406002dc10002e), (341,0x8f03e41dc0e406a034019e0c506002b813c09104201840a804f01f00dc05c004), (397,0x7883901a80c0057828013e080), (459,0x7883901c00d406002f815e080), (504,0x3c41c80d406002b810002e), (526,0x32f87141fc0fc070020007c020), (1011,0x8003e41e20e406a033c18a0a004e8264122084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31b85dc80c6e0746031b85da80c6e0536031b808c80c6e0636038d801c80e36176e038d81d080e36073a038d829380e360a4a038d832f80e361052038d845a80e36002a038d84b180e3600e6038d80a980e36020e038d844980e360ab2038d84e0814e206370bbb018dc0a8406370273018dc21ec06370c3b018dc107406370bb7018dc0e8406370527018dc01e40a490235819d808d61776023583e1808d6054202358125808d6070602358514808d615920235810e808d60fa202358352808d608aa0235834d808d603ea023584168082a02eb0c3300bac2b7402eb0bbb00bac1b2402eb02a100bac318402eb0c5b00bac00a402eb027100bac043402eb0c6900bac083402eb07c300bac2ecc02eb0bb500bac0e9402eb03a900bac207402eb078300bac09cc02eb0175011ac0eac046b0629011ac1864046b061d011ac2894046b03a7011ac2edc046b03a1011ac0e74046b0527011ac1494046b065f011ac22e4046b065b011ac05e4046b01a1011ac06ec046b0249011ac272c046b01cd011ac0a5c046b0baf011ac23ec046b0565011ac009c046b00970204406ee176601bb85da806ee11de01bb800a806ee074a01bb81d4806ee076201bb8492806ee170a01bb82a0806ee17b601bb848b81d7a0343002900d0c2b7403430bb300d0c005403430bb500d0c18640343062900d0c043403430c6900d0c0a5403430bbb00d0c0e94034303a900d0c31e40343054100d0c2f6c0343066d00d0c245c0343099500d0c09240d95017985d9805e60c3a01798314805e60c4e0179814f805e6074a017981d4805e605360179808c805e6160201798453805e6132a01798076805e6075e054080bac30cc02eb0add00bac0a8402eb0bbb00bac1b2402eb020d00bac207402eb027300bac31a402eb078300bac318402eb0c5b00bac105c02eb002900bac09c402eb010d00bac1f0c02eb03ff00bac150402eb03af00bac05d402f3017900d0c0ec40343024900d0c08cc034307bf00d0c272c034301cd00d0c1ba403430a7900d0c0db40343024500d0c0dac0343034f00d0c1ee4034307d100d0c13740343020b00d0c07a40343044700d0c1b0c034302050233405e607fe017982a0805e6075e01798326805e60ae201798138805e617660179814f805e61772017981d1805e6176a0179814d805e601e60179808c805e6007201798237805e6176e017983fa805e60742017984e9805e6073a01798293805e60a4a0179832f805e6105201798582805e60cb60179800a805e612c601798076805e600e201798039805e602a601798083805e60282017981c6805e607d601798258805e60c6601798263805e60932017982ac805e61382017981748157a02eb03ff00bac150402eb0add00bac0a8402eb0bbb00bac30cc02eb0c6100bac316c02eb0c6900bac0cec02eb041700bac00a402eb010d00bac0a5402eb0bb300bac2ee402eb03a300bac2ed402eb0c7900bac03cc02eb011900bac00e402eb0bb700bac0e8402eb039d00bac149c02eb052500bac197c02eb082900bac005402eb096300bac01cc02eb015300bac128402eb055500bac0a4c02eb0baf00bac0c8c02eb0b0500bac06ec02eb025d024c400e6176600398309800e60ce600398360800e614be003980a98250a0053010d0014c31a400530add0014c2eec00530c330014c0834005307c30014c2ecc005302a10014c0a7c00530bb50014c00a400730351001cc09fc00730359001cc077400730355001cc077c007301e3001cc182c00730839001cc2f0c007303ff001cc06cc007307af001cc1504007303df001cc2ef40073003900bac05d402f3066500bcc25d402f30bbf00bcc0ec402f3042300bcc25ec02f30a5300bcc056402f30c2f00bcc099402f30c5904bb405d615ba0175814f805d6054201758014805d603ba017580ef805d61786017585da805d60c1601758634805d61866017585dd805d602ea017982b1805e61456097080bac00a402eb027f00bac2b7402eb0bb500bac182c02eb0bb300bac188c02eb0bb700bac0e8402eb039d00bac197c02eb060900bac2eec02eb0c6900bac0a8402eb035900bac0d5402eb029f00bac078c02eb01dd00bac077c02eb0bc300bac30cc02eb01b300bac083402eb07c300bac0f7c02eb003900bac147c02eb07af00bac2ef402eb08ab00bac2f6402eb010d00bac25ec02eb017500bcc099402f30c2f00bcc04040edd0175813f805d60c16017585d9805d60cbe01758304805d6177601758150805d606b2017581aa805d6053e017580f1805d6036601758106805d60f86017581ef805d60072017581ff805d60a8201758364805d603be017580ee805d618b201758220805d6116a017584b9805d6132e0175812480ec2007307c3001cc0cec00730c01001cc1b840073037b001cc08d40f7100298086800a618d20029856e800a6177600298619800a6041a002983e1800a6176600298150800a6176a002981d2800a60752002981f2800a60072002980d0800a607e2002980d9800a602ea002983d7800a607be002982fc800a6051e002981cb800a602f2002984b7800a612ea002980e7800a6063600298132800a6032e0029820e800a6176e002985d7800a607420029828f800a6057a002981ce800a60cc20029832d800a605a60029815b800a6027e002982b1800a6170e002981e5800a6171e002985c9800a6170600298313800a60c520029830c800a60f82002982b0800a612a2002981f1800a602960029851c800a609f200298014811260a920449836a82722027f02b7009fc2ecc027f03a5009fc0ea4027f013f0224c0ec4089305410224c0ffc089306190224c1874089307210224c15bc089306ab03cd404fe056e013f85d9804fe074a013f81d4804fe01e6013f809f811260c520449830c811260c3a04498557811260f56044981d78112613be044982988112602860634809fc2ecc027f03ff009fc1504027f03af009fc03b4027f05a1009fc14c4027f0121009fc04fc089301430224c27041231) (ReplayFast.packedGroup 3 0x27301f1c0e5c07c7061301f1c19cc07c706c101f1c0e3407c7094301f1c0f1407c703c101f1c22d407c7007501f1c01dc07c7009b01f1c050407c7039d01f1c0f3c07c7069f01f1c0f3407c7063b01f1c2b4c07c703a101f1c0eec07c706a101f1c181407c70bb101f1c091407c705c501f1c015c07c7052101f1c1eb40b5d039785d980e5e053e039785db80e5e175e039781d080e5e073a0397829380e5e0a4a0397832f80e5e10520397833080e5e0c9e0397800a80e5e162e0397842280e5e0e860397803980e5e05520a6a81c6c2ecc071b02a101c6c0a7c071b061301c6c19cc071b06c101c6c1aec071b094301c6c1ad4071b0107061540c6e07fe031b82a080c6e075e031b82b980c6e1766))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xadd018dc2eec06370c33018dc083406370c69018dc1b2406370175018dc08d4063702a1018dc318406370c5b018dc00a40637010d018dc0a54063707c3018dc2ecc0637029f018dc2ee4063703a3018dc0e7c063703ff018dc15d406370541018dc0ebc0637031b01f1c31e407c703b101f1c092407c709cb01f1c073407c70c2101f1c0a5c07c7) (ReplayFast.packedGroup 0 0x637))))
def a2 : List (Nat × Nat) := [(20,0xf1072030010002e), (28,0xd6265f2fd07141a80ac054027810007f03e80f806002f), (159,0xcba1c507f03f01c0080036018407c03b01b808003a019), (186,0x7883901c00d406002dc14009e04c8210100061), (188,0x358197438a0fc07002000fe06101f00c005e02d014808003e01d), (208,0xd600f107203801a80c005f02dc10007e028008003e01d), (221,0xe283f81f80e006a030010007e03201840a805001f00bc04001f), (282,0xe283f41f20f107203801a80d005b826011c084), (397,0x35883c41c80e006a030016e0a004f0210100061), (454,0x1ac4cbe5fa0e283e41580a804f02000fa06101f00c005e020), (459,0xd6265e0e284001fe0f907703001740b705602a013c09804202000fa07a03080f806002f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17500d0c05ec0343046b00d0c06b40343017100d0c0834034306c900d0c08d40343026500d0c00a40343010d00d0c1f0c03430bb300d0c0a7c034303ff00d0c068403d3054100f4c06dc03d307dd00f4c253c03d303af00f4c0f7c03d3044b00f4c092403d301ef00f4c1b4c03d3022500f4c0ec403d3041d00f4c1ee403d300f300f4c046403d30bb700f4c16e403d303a100f4c0ccc03d3039d00f4c13b403d3065f00f4c2ebc03d3001500f4c301407cd01ad8364806b6041a01ad83e1806b6037201ad84ad806b607be01ad81a7806b6044601ad83dc806b60f8a06e480d0c2b7403430bbb00d0c30cc0343020d00d0c31a4034306c900d0c05ec0343023500d0c0ffc0343054100d0c0ebc0343017500d0c09940343002900d0c04340343029500d0c1f0c03430bb900d0c0e8c034301a100d6c31e4035b03b100d6c0924035b09cb00d6c0734035b0c2100d6c0a5c035b027300d6c0e34072d01a181ff806860a8201a181d780686176601a185da80686053601a1808c80686083a01a185db80686074201a181ce806860a4e01a18292806860cbe01a18414806860cc201a1800a8068614da01a180398068602a601a18083806860b3201a182ac806861382053880bdc05d402f7026500bdc00a402f7010d00bdc31a402f70c3300bdc2b7402f70bbb00bdc1f0c02f70bb300bdc0a8402f70bb500bdc0e9402f703a900bdc0f9402f7019b00bdc05b402f70c7d00bdc06b402f7017b00d0c158c034303cb00d0c2e3c03430b5500d0c2dec03430b9f00d0c189c0343062900d0c1864034307c100d0c01e403430bd100d0c199c0343090f00d0c054c03430077018d405ee15ba017b8150805ee1766017b85dd805ee1866017b8634805ee02ea017b80cd805ee02da017b83e1805ee04ca017b863e805ee035a017b8106805ee0f06017b8014805ee04e2017b8086805ee176a017b80bd80686075601a18314806860c3201a1830e80686074e01a185db80686074201a181ce806860a4e01a1832f806860cb601a1800a8068611de01a182928068602f201a180d0807a6037601e98124807a6139601e980e6807a6052e01e985d7807a60aca01e982ca807a6004e01e9804b81022035b020d00d6c1f0c035b021f00d6c31d4035b034f00d6c084c035b095900d6c082408850179803c805e202f70add00bdc0a8402f70bbb00bdc1f0c02f70c3300bdc31a402f7017500bdc066c02f7026500bdc31f402f706c900bdc105c02f7002900bdc09c402f7029500bdc083402f703ff00bdc150402f701ad00bdc31e402f703b100bdc092402f7023300bdc1efc02f709cb00bdc073402f707b100bdc308402f70a7900bdc0db402f7017b00f4c0dac03d3024500f4c082c03d307b900f4c137403d301e9018fc119c0d8501ad856e806b6177601ad8619806b6041a01ad8634806b60f0601ad81ff806b60a8201ad81d7806b6054201ad83e1806b602ea01ad80cd806b604ca01ad863e806b602da01ad8364806b6067601ad8014806b6021a01ad85d9806b6176a01ad814d806b6023201ad820e806b6176e01ad81d0806b6073a01ad8293806b60cbe01ad8414806b60cb601ad800a806b60b3e01ad85d7806b6064601ad81f1806b614da01ad8292806b6037201ad810f806b60dae01ad8504806b608d201ad81ef806b607c201ad80d680c7e065a031f81bc80c7e063e01c081f1c2ecc07c7029f01f1c01c407c7007301f1c041c07c704c701f1c2704134101758634805d6067601758014805d604e201758086805d615ba017585dd805d6186601758106805d6176601758150805d6053e017585da805d6074a017581d4805d61772017581d1805d618b601758630805d602ea03e3812780f8e03c203e3821280f8e0c4203e3831280f8e102e03e381f680f8e090a03e3843380f8e177e03e382b980f8e176e03e3813980f8e04b203e3835a80f8e12f603e381d080f8e12ca03e381ce80f8e00e603e3808380f8e0cbe03e381f180fae0cc203eb845a80fae0c6a03eb831b80fae112603eb8175814e207c7065f01f1c0c5c07c7031501f1c204407c7050b01f1c0a0c07c7025d01f1c242407c7083b01f1c204c07c708b901f1c0a1c07c70261023d405d615ba01758150805d6177601758619805d618c20175862d805d6005201758086805d618d20175814a805d6041a017585d9805d6176a017581d2805d60752017581f2805d61772017581d1805d60d92017580ba80f8e0ac603e381e580f8e171e03e385aa80f8e16f603e385cf80f8e075603e3831380f8e0c5203e3830c80f8e0a8203e383e080f8e002a03e3815d80f8e00f203e381d380f8e17a203e3833380f8e176e03e3849f80f8e074203e380a980f8e00ea03e3803b80f8e073a03e3818d80f8e16d603e3811a80f8e170e03e384a880f8e189a03e3863c80f8e170603e3802380f8e0b8a03e380e680f8e0ab603e3852e82e6206370b8f018dc1f0406370bb5018dc2b7406370563018dc18a4063703a5018dc0ea4063703e5018dc0f2c063703c5018dc186406370b9f018dc105c06370029018dc09c40637010d018dc31a406370bbb018dc30cc0637020d018dc1f0c06370bb3018dc1e0c06370b87018dc18ec06370951018dc0eec06370b83018dc092406370233018dc1efc063709cb018dc091414f101758619805d615ba017585dd805d60d9201758150805d618c20175862d805d6005201758086805d618d201758106805d617660175814f805d6176a017581d2805d60752017580ba80c6e046a031b818d80f8e075603e3831380f8e074e03e385db80f8e074203e381ce80f8e0a4e03e3829280f8e0cbe03e3833080f8e116a03e3815d80f8e00f203e3800a80f8e11de03e3816b80f8e071203e3808080f8e020603e3808280f8e020e03e3831880f8e0d3203e384a280f8e0cae03e381d780f8e073603e3817080f8e0d8e0a9481c4c2ecc0713061d01c4c0e94071303a901c4c0f940713095f01c4c0e2407c704cb01f1c150407c7055b01f1c03a4075d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbb900d0c068403d303ab00f4c189c03d3062900f4c186403d309d100f4c187403d303a700f4c2edc03d303a100f4c0e7403d3052500f4c197c03d3066100f4c005403d308ef00f4c0b5c03d3038900f4c040403d3010300f4c041403d3010700f4c126403d301e9018dc06dc063707dd018dc253c063703df018dc312406370249018dc09e4063706d3018dc0a3c063701bb018dc249406370935018dc156c06370255018dc0ebc063704130523407a6002a01e98318807a6074201e98292807a6073a01e98138807a60a4e01e9849b807a600f201e9815d807a6075e01e9834c807a605c201e9832b807a6152a01e981cd81b1a03430add00d0c0a8403430bbb00d0c30cc03430c6900d0c105c0343) (ReplayFast.packedGroup 2 0x7a600f201e9815d807a60ce201e98170807a600e601e9803a807a600ee0a9480d0c2b74034302a100d0c2eec03430c3300d0c31a40343041700d0c05d40343017b00d0c11ac034301ad00d0c0834034306c900d0c08d40343026500d0c00a40343027100d0c0434034307c300d0c2ecc0343029f00d0c2ed4034303a500d0c0ea40343))))
def a3 : List (Nat × Nat) := [(186,0xf107203801a80c005b828013c080), (188,0x1ac0cba1c507e038010007f03080f805e02d014808003e01d), (189,0x1e20e407003501800b704f0264108080), (208,0x1e20e407003501800b704f0210100061), (214,0xf907883901a80cf06282dc15209e04e8244108036), (244,0x3ab1c0caa807d032017809e04501f00e005e02d014808003e004), (452,0x1ac0cba1c50b003f01c00800308178040019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179800a805e611de017981d3805e617a201798333805e6176e017981d0805e6073a017980bc806ee04ca01bb80cd806ee0b5a01bb8628806ee00e601bb80a6806ee11aa01bb8383806ee04e601bb85c1806b604920c2080bcc2e4c02f3056300bcc0eac02f303a700bcc2edc02f303a100bcc0e7402f3065700bcc0e6c02f3002900bcc2ed402f30add00bcc18a402f30bb300bcc0e9402f303a900bcc0f9402f303cb00bcc2e3c02f307c100bcc199c02f3061900bcc2f4402f3001500bcc189c02f302a100bcc2eec02f30c3300bcc083402f30c6900bcc1b2402f3021300bcc2e1c02f30b9700bcc2d9402f3027100bcc043402f307c300bcc316c02f30c6100bcc207402f301a100bcc2dec02f305f500bcc149402f3027300bcc16b402f308f100bcc2a1402f302bb00bcc313402f3007700bcc022c02f302f700bcc283c02f308c30315405b615ba016d8150805b61776016d8619805b6041a016d8634805b60d92016d8109805b60032016d8014805b604e2016d83e1805b6035a016d81d5805b6074e016d85db805b60742016d81ce805b60636016d8132805b60336016d80b6805e618fa0179832d805e60a4e017980bc806ee037201bb810f806ee0f0e01bb81ef806ee07c201bb8102806ee085601bb8442806ee062204da80bcc2b7402f30bb300bcc2ed402f303ab00bcc0e9c02f30bb700bcc0e8402f3039d00bcc197c02f308ef00bcc00a402f3001500bcc006402f3051f00bcc187402f3061900bcc18a402f3027100bcc043402f30c6900bcc2eec02f307c300bcc0e9402f305f500bcc149402f302d100bcc01e402f3017900ddc06ec063f0249018fc1efc063f0c43018fc1d04063f0293018fc091c063f022f018fc2c1c063f07b9018fc0ef4063f055b018fc088c063f06a3018fc1c64063f026d018fc01d4080d031b801480c6e15ba031b85d980c6e035a031b81d580c6e074e031b85db80c6e0742031b81ce80c6e0cbe031b800a80c6e0032031b828f80c6e176a031b830e80c6e0c32031b831480c6e0542031b85dd80c6e1866031b810680c6e18d2031b836480c6e0426031b813880c6e021a031b83e180c6e18b6031b863080c6e103a031b80d080c6e0a4e031b829280c6e04e6031b832d80c6e1172031b80bc80c6e0376031b812480c6e0f7e031b862180c6e0e82031b837480c6e048e031b811780c6e069e031b81da80c6e0f72031b838c80c6e0446031b835180c6e00ea031b81368101a035b0add00d6c0a84035b0bbb00d6c30cc035b020d00d6c31a4035b06c900d6c084c035b001900d6c00a4035b027100d6c1f0c035b01ad018dc09940637019b018dc05b406370c7d018dc05ec063701b9018dc087c06370787018dc0f7c063703e1018dc08140637042b018dc221406370311026d405ee07fe017b82a0805ee075e017b800c805ee0052017b8086805ee18d2017b856e805ee1772017b81d1805ee02f6031b81d080c6e176e031b820e80c6e071a031b812480c6e04e60c2080bdc09c402f70bb900bdc0e8c02f70bb500bdc0e7402f7052500bdc149c02f7065f00bdc20a402f7065b00bdc01e402f7038d00bdc2edc02f705f500bdc05ec0a3d01ad856e806b6054201ad85dd806b6186601ad8106806b618d201ad8364806b6042601ad81ff806b60a8201ad81d7806b6003201ad8014806b604e201ad8086806b60f8601ad85d9806b6177201ad81d1806b618b601ad8630806b6103a01ad80d0806b6035a031b813980c6e1172031b81ce80c6e0742031b85db80c6e0c26031b836080c6e0072031b84a180c6e0762031b803a80c6e0492031b84a480c6e0dd2052a8109c1f0c0427024b0109c268c042707d10109c1a940427080d0109c27ec042701f50109c1eec042703650109c0d84041501ad81ff806b60a8201ad8619806b615ba01ad85dd806b60d9201ad800c806b6005201ad8138806b6021a01ad8634806b6041a01ad83e1806b6054201ad85dc806b6074601ad85da806b6103a01ad8139806b602ea01ad81d7806b6071a01ad85db806b60bea01ad828f806b6034201ad81d0806b6073a01ad8414806b60cb601ad80bd8197a0343034100d0c23740343021300d0c05ac0af9017b85d9805ee11de017b800a805ee1776017b8076805ee18aa017b862b805ee003e049880bac1b2402eb020d00bac1f0c02eb024b00bac268c02eb07d100bac1a9402eb080d00bac1d2402eb09fb00bac1eec02eb036500bac0d8404150019801480066021a001986348006615ba001985dd80066186600198106800660f86001985d98006605420019814f80066176a001981d2800660752001980ba8006604ca0019800c805ee049e017b80f0805ee0632017b8212805ee0c42017b8312805ee102e017b8433805ee0d4e017b85df805ee12f6017b81ff805ee0aea017b85db805ee108a017b85e0805ee0742017b81ce805ee0cbe017b8414805ee002a017b80b3805ee0336017b85e2805ee05ae017b8017805ee14c2017b82a9805ee0d62017b8293805ee04e6017b8136805ee069204828017c2ecc005f006f0017c01cc005f08ed0017c18dc005f05990017c00bc0a71016785d98059e002a016783108059e10520167840b8059e108a016782ba8059e07fe016781278059e053e0167848f8059e0cb6016780398059e0202016782a98059e1312016781398279200330175000cc099400330add000cc105c00330029000cc043400330c69000cc2eec00330c33000cc0834003307c3000cc2ecc003302a1000cc0a7c00330bb5000cc0e94003303a9000cc0f94003306c9000cc05ec0033046b000cc08d4003301ad000cc068400330563000cc0f2c00330b8f000cc2d5400330b9f000cc2e1c00330b6b000cc0eac00330627000cc18a400330619000cc1f0400330015000cc23bc003302d7000cc0e9c00330bd1000cc2edc003303a1000cc07a400330527000cc06dc003307dd000cc253c00330c49000cc092400330167000cc2e0c00330399000cc254400330019018dc05340931) (ReplayFast.packedGroup 3 0x7bf018dc310c06370477018dc08c40637022f018dc134c063707e1018dc137c0637034f018dc24ec063704bf018dc2084087d01bb85d9806ee002a01bb803c806ee0aea01bb808c806ee0ec201bb8536806ee0a3e01bb856282eda02f30bb300bcc005402f3007900bcc23d402f3065b00bcc015402f3006900bcc01cc02f302df00bcc295402f30a2f0591405b61866016d856e805b61776016d8364805b60032016d8014805b604e2016d8086805b618d2016d8106805b61766016d8150805b6176a016d81d2805b60752016d81f2805b60426016d80b6805e60ac6017981e5805e616ca017985c7805e61726017985cb805e616aa017985c3805e6075601798313805e60c520179830c805e60f82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x571018dc2b74063702a1018dc2eec06370c33018dc318406370c5b018dc05b4063706c9018dc006406370029018dc09c40637010d018dc31a406370295018dc0834063707c3018dc2ecc06370bb5018dc0e7406370527018dc14940637065f018dc20a406370661018dc23bc063709d5018dc05e4063701bb018dc0ec406370c79018dc09240637) (ReplayFast.packedGroup 0 0x63703ff018dc15040637))))
def a4 : List (Nat × Nat) := [(12,0x7883901c00d406002dc13c080), (23,0x1ac4d5e5540e284bc1c0085030815007c038010007c03200e), (179,0x65d2e807141f20f107703801a009c04282000a003e01780a404001f), (182,0xf107203801a80c004f0264108080), (186,0x3f41f20f1072035019e0c50500264122084), (188,0xcba5d00e282700bc03e01c00bc05a029010007c032012), (189,0x1ac41f80f107203801a80c005602a013c09c04202000c2020), (208,0x7c83b81c80d4068033c18a0a004e8264122084), (214,0xe283fc1f20f10720350160084), (221,0x6b12aa07141c80c005b02000fe06102f00f805e02d014808003e019), (265,0x3f41f20f107203501a00cf062826411c084), (397,0x6b12fc03c41c80e006a030014009e04202000c2020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b832d8006e0cc2001b816b8006e02f2001b800a8006e01a6001b807a8006e01ee001b84908006e0c12001b84b18006e0d1a001b848e8006e05ce001b80388006e0e3a0bae800cc00a40033010d000cc31a400330c33000cc2b7400330bbb000cc1f0c003302a1000cc0a7c00330019000dc006c029b01e100a6c0c64029b042500a6c1894029b06a700a6c2efc029b0bb700a6c2f04029b03a100a6c0e74029b014d00b3c099402cf08b500b3c0d0413ed014d85d9805360c4a014d85db805360742014d81ce805360cbe014d800a805360a3e014d85da805360c42014d81ff805360a82014d815080536053e014d80f080536084a014d85df8053610ce014d835a80536102e014d84228053612f6014d85dd80536041a014d81d2805360752014d80b38053600fe014d85e280536120a014d83b1805360202014d813980536185a014d84f280eba00ff0341003fc066c13ed001b800c8006e0052001b81388006e021a001b86198006e15ba001b85dd8006e1766001b81508006e176a001b81d28006e0752001b81f28006e02da001b80b88006e0ac6001b81e58006e171e001b85cb8006e16aa001b85b58006e0756001b83138006e0c52001b830c8006e0f82001b800a8006e05a6001b800d801fe074e007f85e8801fe0cce007f85db801fe0742007f81ce801fe029a007f8482801fe1026007f8132801fe1176007f861d801fe18c2007f85bd801fe10f6007f85cf801fe0bea007f815d801fe04e6007f82f7801fe1166007f803b801fe0116007f82bb801fe00fe017b81608239a029b002900a6c2ed4029b0add00a6c158c029b062900a6c2ecc029b03a500a6c0ea4029b03e500a6c0f2c029b0b8f00a6c1f04029b066700a6c1864029b0bd100a6c1504029b062700a6c0434029b0c6900a6c2eec029b0c3300a6c0834029b07c300a6c01cc029b014d00bdc19dc02f7027300bdc279402f701ad00bdc0ebc02f7095105c1405c602da0171800c805c6005201718086805c618d20171856e805c6177601718619805c6041a017183e1805c6176601718150805c6176a017181d2805c60752017180bd805c604ca01718235805c602e201bb81d5806ee0c5201bb830c806ee074e01bb85db806ee074201bb828f806ee073a01bb832f806ee0cc201bb8482806ee002a01bb8477806ee00e601bb8080806ee071201bb8125806ee13ca01bb8506806ee154a01bb8139806ee0a4a01bb84928164202e30c3300b8c05ec02e3016d00b8c11ac02e3017100ddc099403770add00ddc2eec037706c900ddc00640377002900ddc043403770c6900ddc0834037707c300ddc2ecc0377029f00ddc0ffc0377054100ddc06ec048f01b90123c2794048f01ad0123c112c048f03af0123c1074048f03b10123c094c048f0bb70123c03cc048f01190123c0e84048f051f0123c0e74048f065f0123c1984048f079d0123c0054048f05e10123c1264048f02e50123c037c048f014d0123c15640a7101bb80bd806ee04ca01bb800c806ee005201bb8086806ee18d201bb856e806ee177601bb8619806ee041a01bb83e1806ee177201bb81d1806ee0376024781d08091e07a6024785db8091e048e02c580db80b1613ca02c580d681072048f06730123c1ad4048f0bb30123c1aec048f06c10123c184c048f03ff0123c1504048f0bbb0123c1f0c048f02a10123c0c7c048f03af0123c1074048f038d0123c09cc035901bb8619806ee02f601bb80b6806ee08d601bb80b8806ee04ca01bb856e806ee177601bb8364806ee003201bb8014806ee021a01bb8634806ee041a01bb83e1806ee176601bb85da806ee073a01bb8292806ee0cbe01bb8330806ee002a01bb8477806ee13aa01bb80dd8091e036e024784f28091e035a024782258091e083a024781298091e176e0247828f8091e11e6024783ce8091e058a064480ddc00a403770add00ddc2ecc0377039d00ddc197c0377001500ddc20a40377052500ddc0ffc0377054100ddc09c40377010d00ddc31a40377029500ddc2eec037707c300ddc0a8403770bb900ddc0e8c0377052700ddc01e4037701bb0123c0ec4048f0c790123c0924048f07bf0123c310c048f0aa50123c11dc048f02310123c091c0637022f018dc0ebc063707bb018dc1ee40637038d018dc062c063701f9018dc2edc0637045d018dc147c063705f5018dc0a1c06370c55033d405ee02da017b800c805ee0052017b8138805ee021a017b8634805ee052a017b8619805ee15ba017b85dd805ee1766017b8150805ee176a017b81d2805ee0752017b862d805ee18c2017b80bd80c6e0756031b831480c6e0c32031b81d380c6e176e031b81d080c6e0a3e031b82fa80c6e073a031b829380c6e0a4a031b832f80c6e0cc2031b845a80c6e120a031b83ce80c6e00f2031b816880c6e002a031b847780c6e0ec2031b82d380c6e010a031b847180c6e0c56031b808c80c6e022a031b806f8167202f70add00bdc0a8402f70bbb00bdc30cc02f70c6100bdc316c02f7016d00bdc1b2402f7001900bdc00a402f7027100bdc043402f70c6900bdc083402f70bb300bdc0a7c02f70bb900bdc0e8c02f7039f00bdc0ffc02f7054100bdc05ec063708b5018dc312c06370693018dc0e74063703cf018dc0f34063703a1018dc01e406370bb7018dc184c06370673018dc1b0406370943018dc054c06370075018dc01dc06370a75018dc2524063708d1018dc30e406370605018dc094c06370249018dc2a940637043f018dc0ebc063702570395405ee07fe017b82a0805ee15ba017b8150805ee1776017b8619805ee18c2017b862d805ee0032017b8014805ee021a017b8634805ee041a017b83e1805ee1766017b85dc805ee0746017b818d805ee0742017b81e9805ee176e017b8309805ee0ce6017b8360805ee0d76017b835a805ee063e017b80bd80d26075e0349843d80d2604e6038c818fc0ffc063f0541018fc2794063f0273018fc250c063f0153018fc041c063f0a75018fc12cc063f03b1018fc0a0c149d) (ReplayFast.packedGroup 3 0x16780698059e12420167848e8059e1396016785d78059e052e016782b28059e004e0c1880a6c0b5c029b065b00a6c0adc029b0bb300a6c0054029b017900a6c0ad40c8900f784e9803de177600f785d9803de177200f781d1803de07fe00f782a0803de075e00f7800d803de074200f785db803de0c2600f78339803de0d8200f78295803de007200f784a1803de076200f78039803de00ea00f7803b803de013600f7848e803de139600f785d8803de052e00f7807a803de079e00f7834f803de079a00f78399803de00ae00f78350803de012200f78023803de057e0502807ac1ae41219001b82b88006e1776001b85d98006e053e001b85da8006e073a001b82928006e0a4e001b832f8006e1052))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65f0056c20a4015b06610056c0054015b09d50056c05e4015b00d30056c1824015b0a6d0056c02b402cf02e500b3c01bc02cf08ad05c5403de04e200f785dd803de176600f785da803de01ee016781d58059e0ab6016781d38059e176e016781d08059e073a016782928059e0a4e0167832f8059e0cb6016783308059e002a016780038059e029a) (ReplayFast.packedGroup 1 0x56c15c4015b0bbb0056c2ecc015b02a10056c0a7c015b0bb50056c0e74015b05250056c149c015b))))
def a5 : List (Nat × Nat) := [(12,0x3c41c80e006a030013c080), (13,0x35897e038a0f1070830016e0ac054027813809801f00c005e020), (63,0x7c831416c09e04e8264122085), (86,0xd625f80e283201800b605602a013c09c04c00f805e020), (122,0x358974023c09e04c02100a804f01f00ec040004), (123,0x38a10007e03c41dc0e106a03201800b705602a013c09c04c021010004c01f00c005e020), (166,0x65d2e8071413805e01f00bc05a029010007c032008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16700a1c107402870bb700a1c0e840287039d00a1c14940287066100a1c06240287052700a1c01e40287014300ddc18a40377061900ddc24940377017100ddc319c0377019f00ddc2e1c03770b8300ddc23dc0377088700ddc25440377015304784067e0c32019f85d98067e074a019f81d48067e0c3a019f83908067e0c5e019f81c48067e0ab6019f807e81c5202e30bb500b8c189c02e30bb700b8c0e8402e3052500b8c149c02e3007900b8c0e7402e30bbb00b8c05cc02e3027100b8c2ecc02e303a500b8c1a4402e3072f00b8c2ebc02e3056500b8c0b6c02e30b1100b8c139402e3050f00b8c095c02e3055b00b8c0ef402e3043f00b8c09e402e3078100b8c103402e3068300b8c0c7404150143856e8050e021a014385dd8050e0f86014386348050e0032014380b38050e083a014385db8050e0742014381508050e1866014380c48050e0a4e014381ce8050e04c6014380148050e1766014385da8050e07fe014382b18050e028601718414805c60a82017180ca805c618ce017181d7805c60762017184e9805c601da01718079805c60232017180bd805c2031307bd00c4c05cc0313020d00c4c1f0c031301b700c4c253c031303df00c4c16ec0313022500c4c1eec031307b900c4c1574031301e500c4c067c0313020b00c4c07ec0d85017b85d9805ee0ac6017b8079805ee053e017b8083805ee1382016c80b8c01e402e30bbb00b8c2ecc02e3029f00b8c249c02e3096300b8c0aa402e300cf02c9405b602a6016d80a0805b60c6606b680b3c09241421014381ff8050e0a82014381d78050e0ac60143856e8050e17760143800c8050e0f7a014386198050e02e6014380148050e04e2014380868050e1766014381508050e18b6014383488050e0e5e014383d08050e0a4e014381308050e083a014381d88050e05c2014385db8050e175e014383948050e0262014382b28050e02ae03948056c30cc015b0add0056c2eec015b00190056c05cc015b00290056c09c4015b010d0056c31a4015b020d0056c1f0c015b0bb30056c0a84015b029f0056c2ee4015b03a30056c065c015b092d0056c084c015b081f0056c0684015b02730056c02b40287014300b3c0e8402cf0bb700b3c0e9c02cf067300b3c107402cf03ab00b3c092402cf03ff00b3c158c02cf06e900b3c150402cf06b500b3c1aec02cf052b00b3c0ebc02cf0c2b00b3c03dc02cf010300b3c25241051014385dd8050e125a014384e98050e032e014383fb8050e0682014380b98050e17660143814f8050e176a014381ce8050e0a4a014382938050e0cb6014380a18059e0756016781d38059e176e0167828f8059e02ce016d8124805b603a2016d8374805b6175e016d81da805b6146a016d800b81daa02cf03ab00b3c0e9c02cf0bb700b3c147c02cf0bb500b3c186402cf062900b3c189c02cf027100b3c2eec02cf0bb300b3c0a8402cf03a500b3c0ea402cf03e500b3c11d402cf092500b3c064402cf08c700b3c097402cf017d00b3c1b0c02cf025500b3c059c02db03cb00b6c2e3c02db0b8700b6c2e0c02db08f700b6c221c02db0c4d00b6c1f0402db056105464059e1766016781d28059e0752016783148059e124a0167828f8059e05a2016781388059e0bea016784e88059e0c32016783138059e0e42016780b28059e124e016782838059e0eee0167849b8059e12520167848d8059e00b6016781d88059e0faa0167808f8055202cb02bb00b2c0a7c02cb007500b2c041c02cb007700b2c140c02cb064302ad4050e0682014381388050e1776014385d98050e05420143814f8050e1772014381d18050e07fe014382ba8050e0ac6014384148050e0a82014381d78050e01da0143807b8050e176e0143828f8050e0bea014381688050e0286016580e880596175e0165858980596057a0165803880596020e01658045805960282016582e980596101e063880a1c0ffc0287054100a1c15d40287027100a1c11d4028703b100a1c0644028700f300a1c0464028708c700a1c09740287018100a1c1eec0287028500a1c05540287011f00a1c04840287041f00a1c14e4028705bf00a1c050c0bf5015582508055602aa062a807bc15d401ef03ff007bc2ecc01ef02a1007bc0a7c01ef0613007bc19cc01ef06c1007bc1aec01ef093f007bc1ad401ef01070615402b6032e00ad85dd802b60fee00ad8496802b6068200ad83de802b602e600ad8138802b6041a00ad80eb802b6039600ad80c4802b60d2200ad820e802b6175e00ad8130802b60b0e00ad8341802b6176e00ad8105802b6074200ad81ce802b60a4a00ad8293802b60cb600ad83b2802b604ae00ad821f802b602ca00ad83ab802b60fde00ad83eb802b60fb200ad811b802b6066a06e0800cc00a40033010d000cc31a400330add000cc2eec00330c33000cc0834003307c3000cc2ecc003302a1000cc0a7c00330bb5000cc0064015b024d0056c1f6c015b094d0056c251c015b07b10056c02b401ef01e1007bc109401ef0621007bc189401ef0bc5007bc219c01ef0bc1007bc15c401ef0bb7007bc0b5c01ef03a1007bc0e7401ef0527007bc197c01ef08b7007bc182402f100ad8619802b618d200ad856e802b6177600ad8106802b60f8600ad800c802b6049a00ad83d8802b60f9200ad84a3802b6129a00ad83ed802b6005200ad8138802b6021a00ad85d9802b6054200ad85da802b6074a00ad81d4802b612ae00ad854c802b6110600ad81a7802b604e600ad8132802b604fa00ad84f3802b601ee00ad80568059e0756016783148059e074e016785db8059e07420167828f8059e0bea016781ce8059e187a0167832f8059e0cb6016783308059e124a016784908059e002a075c8056c09c4015b0bb30056c2ee4015b03a30056c0ffc015b05730056c1504015b03af0056c02b402cf03a100b3c2edc02cf061300b3c19cc02cf06c100b3c14ac02cf003900b3c250c02cf03b100b3c01cc02cf007500b3c310c02cf094900b3c08c402cf06b900b3c224c0a35) (ReplayFast.packedGroup 3 0x237821a808de04ba023780aa808de023e0237820f82a4a03770add00ddc0a8403770bbb00ddc1f0c03770c3300ddc00640377020d00ddc241c037707bd00ddc05cc0377002900ddc09c403770c6900ddc0a7c0377024b00ddc06ec046f0475011bc2a94046f0a4f011bc2274046f01db011bc1ffc046f0a1b022a406ee070601bb8125806ee0f7a01bb83e1806ee032201bb84eb806ee068e01bb8240806ee086a01bb83b8806ee0f7201bb843b806ee113201bb8105806ee153a07ba80a1c02b402870add00a1c2eec0287001900a1c1ef402870c3300a1c05cc0287026300a1c00a40287010d00a1c31a40287020d00a1c1f0c02870bb300a1c0a8402870bb500a1c0e94028703a900a1c08d40287))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x661011bc20a4046f02bb011bc01e4046f02d7011bc0b84046f00f7011bc2edc046f051f011bc17d4046f02370123c0744048f0baf0123c2c4c048f02bd0123c1594048f006f0123c01d4048f00770123c026c048f08350123c239c101102378138808de0bea0237828f808de05c2023782a0808de08ea023781d8808de032202378079808de0232) (ReplayFast.packedGroup 1 0x11bc15d4046f03ff011bc09c4046f0bb3011bc0a84046f029f011bc2ee4046f03a3011bc0e74046f0525011bc149c046f))))
def a6 : List (Nat × Nat) := [(12,0x1e20e406a030013c080), (86,0x1e20e407003501800a804c8210100020), (123,0x1ac4cbe5fa2aa07141f20ac05402000fa06101f00c005e020), (161,0x1e20e407003501800b70540210100020), (170,0x16c08003f81d80dc05e01f00dc04c016), (178,0xd6065d0e284bc10006102f00f007003001680a404c020), (179,0x7f83e41e20ee072035016e09f), (182,0x35884bc10007f03e81b80bc05c02a011407c03c), (184,0xd6065e0e283b81bc0d006002dc1580a8050027c13009104201b807c02f), (189,0x6b132e871425e0e004001fc0fa06e02e00f8078020), (196,0x3e41e20e406a033c18a0b7056827c122084), (207,0x6b032e87141fc0fc07002000c202d014808003a019), (221,0x3f41e20e407003501800b60500260108080), (283,0x35897e038a0f906f030017e0b605602a014009f04c023810007d03080f805e020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef84ac80d3a019f00cf0077c180c01df02a902c94037e0e5200df80ad814c201a701cb0636402b615ba00ad85dd802b6003200ad83de802b6186600ad80b9802b6005200ad8086802b618d200ad8106802b60f8600ad85d9802b6054200ad85da802b6074a00ad81d4802b6015a00d380a18034e01a600df80db8037e129e00df849e8037e13ca00df81ef8037e035a00df813c8037e071600df81478037e044a00df820e8037e0f7200df85db8037e03ca00df81d08037e0a3e00df81058037e073a00df82928037e10ea00df83308037e0cb600df815b8037e01be00ef8313803be0c5200ef830c803be0ab600ef8085803be170e00ef85c1803be110e00ef84a8803be05c600ef8077805260296014980a48059609820a708085c09e402170bb50085c156c0217038b0085c21d40217027b0085c107402170bbb0085c2ecc0217029f0085c0e94021703a90085c18740217013f0085c03ac021708a70085c2ebc0217010b00b2c0d0c02cb04a500b2c095c02cb044b00b2c1b4c02cb01a500b2c07ec02cb016503dd4037e083a00df85db8037e074200df81ce8037e0cb600df83308037e177600df85d98037e053e00df85da8037e07fe00df82b18037e105200df82a08037e027e00df81d88037e075e00df85d78037e023200df80798037e05c600df80768037e068600df80bd8037e022a00df84c48037e0b2e00df80678037e01be024783588091e04da024780b28091e1382051a80b2c0d4c02cb04e300b2c136403810115832d8045601da01158171804560cc20115815b8045601fe0115807e80456098e01158260829c201ef02d1007bc2ecc01ef014f007bc180c096d00d380a18034e015a00d3800c8034e005200d381388034e021a00d386348034e15ba00d385dd8034e176600d385da8034e01ee00d381d58034e074e00d385db8034e074200d3828f8034e0bea00d381ce8034e0a4a00d382938034e0cc200d381688034e00f200d381238034e049600d381248034e11f200d385d78034e146a00d3816d8034e0a8a00d3806980456022a0165808b8059602ca077a8125c0eac049703a70125c2edc049703a10125c1494049705270125c01e40497039d0125c147c04970bb50125c1864049706290125c189c049702710125c2ecc0497029f0125c0e94049703a90125c0f94049709250125c04240497095f0125c1504049703b10125c0ebc049705610125c0e24049708f70125c221c04970c4d0125c2e3c049707c10546404260a3e010981d0804260a4a01098168804260206010980838042602120a8a8123c00a4048f00f70123c0eac048f03a70123c2edc048f03a10123c1494048f05270123c01e4048f01430123c147c048f02d10123c0e74048f02710123c17d4048f00ad0123c2b74048f0bbb0123c0064048f07bd0123c30cc048f01730123c098c048f010d0123c31a4048f020d0123c2ecc048f02a10123c2ed4048f01bb0123c319c048f02df0123c08dc048f0baf0123c28d4048f05450123c034c048f01150123c045c048f016503bd408de070602378125808de0f86023784eb808de068e02378240808de0ee2023783dc808de03ca0237844c808de04160237854e81eea01ef0143007bc02b401ef0019007bc098c01ef0029007bc09c401ef010d007bc31a401ef0c33007bc2b7401ef0bbb007bc2ecc01ef02a1007bc0a7c01ef0bb9007bc0e8c01ef03ff007bc158c01ef0541007bc08dc01ef0195007bc0ad401ef03af007bc091c01ef0249007bc06b401ef08f9007bc09cc01ef02c5007bc0e8401ef03d3007bc2edc01ef0bb1007bc19cc01ef06bb007bc03dc05cb06b50172c30ac05cb08290172c041c12fd02c5813880b16053e02c585dc80b16074602c581ce80b16058a02e5833080b96105202e5863380b9605ca031b806f80c6e01ee031b829c80c6e176e031b85d780c6e0aca073c8123c158c048f041d0123c091c06370bb7018dc0e8406370525018dc01e40a4d02b5800c80ad6186602b580ca80ad615ba02b585dd80ad60f7a02b5813180ad6005202b5813880ad6021a02b5863480ad6041a02b583e180ad6176602b5815080ad6053e02b585dc80ad613ca02b5813980ad6048e02b5852b80ad603a202b5852780ad6050602b5816280ad6074202b581e980ad6176e02b585d880ad6056a031b835d80c6e1052031b848480c6e020e097e8162c15d4058b03ff0162c09c4058b039d0162c1494058b05270162c1984058b08290162c319c058b02bb0162c0adc058b02b50162c147c058b05f50162c2c4c058b00710162c01bc058b00750162c01dc058b0a51041a40ad60aea02b581ff80ad6176602b5814f80ad6176e02b585d880ad60c2602b5836080ad60d7602b5854180ad6020e09088123c0ffc048f05410123c15d4048f0bb30123c0a84048f029f0123c2ee4048f03a30123c0e7c048f03b10123c091c056b03a1015ac0f4c056b0bb7015ac184c056b0673015ac1b04056b06bb015ac29d4056b0153015ac0564056b093f015ac29ec1319024785d98091e07fe024782a08091e07620247808c8091e01e6024782ba8091e04e2024785dc8091e0746024785da8091e073a024782928091e0a4e024783308091e1052024786338091e05760247816b8091e056e0247812380ad6176e02b5828f80ad60bea02b580a780ad6124e02b5803880ad600de02b5803b80ad614a20a7080a7c0a7c029f084b00a7c053c0be5024785d98091e05420247814f8091e0c26024783608091e0d760247853d8091e020e093e811bc0ffc046f0541011bc158c046f0143011bc02b4046f0add011bc2eec046f0019011bc1ef4046f0c33011bc05cc046f0029011bc09c4046f010d011bc31a4046f020d011bc1f0c046f0bb3011bc0a84046f029f011bc2ee4046f03a3011bc241c046f01bb011bc0ebc046f02370123c0e84048f03d30123c2edc048f06730123c1074048f06bb0123c1ad4048f01d10123c06b4048f0c2b0123c2ec4048f02730123c041c048f00f70123c25fc1051) (ReplayFast.packedGroup 3 0x1b90085c2ecc021703a50085c0ea40217061d0085c1c840217062f0085c0e24021703bd0085c0414021707890085c088c021704ad0085c099c111100ef800c803be186600ef856e803be054200ef85dd803be015a00ef8465803be032a00ef8086803be041a00ef8634803be0f8600ef80dc803be13ca00ef80d6803be083a00ef85db803be074200ef81ce803be0cb600ef80cb803be0cc200ef81ef803be051e00ef83de803be02e600ef8014803be176600ef814f803be176a00ef81ff803be0ac600ef8414803be0a8200ef81d8803be075e00ef808c803be01e600ef8171803be01da00ef80bd803be01be00ef85d7803be125600ef8069803be0a4e00ef828f803be019e00ef8472803be0f12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10b85db8042e0742010b81ce8042e0cb6010b80cb8042e0cc2010b81ef8042e051e010b80b98042e0052010b81388042e1766010b81d28042e0752010b80c48042e01a6010b84e98042e0a4e010b85d78042e0aca010b80858050e170e014385c18050e12a2014380988050e02ae014380ad8050e09720143816380242021706190085c0a3c0217) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10b83148042e0032010b86198042e0542010b85dd8042e015a010b84658042e032a010b80868042e041a010b86348042e0f86010b80dc8042e13ca010b80d68042e083a) (ReplayFast.packedGroup 0 0x10b85da8042e15ba010b80778042e0c32))))))
def a7 : List (Nat × Nat) := [(86,0xf107203801a80c00540210100020), (103,0x2aa033c10007d030817809e045017807403200f), (105,0x7141f20ee07203501a00bb05b827c11c084), (111,0x8003f81f40d806102e013c07602f), (119,0x6b107883901c00d40600210100020), (123,0xcba5540e284b81fc080037017807c03701800bc052026), (132,0x6340b082d815c0a8037011407c030), (133,0xf107203801a80c005b8210100020), (138,0x1740aa816104e02600fa06102280dc052020), (167,0x65d0e283f810006e02f00f807003701800a404c005), (283,0x7e83e41e20e406f03501a00cf06282ec11c084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2900a1c09c40287010d00a1c31a402870bb300a1c0a7c028703ff00a1c158c0287054100a1c0ebc0287014300a4c0924029308f900a4c052402970bb700a5c2ebc029703a100a5c147c029705f500a5c14940297052700a5c1514029702d100a5c0aec0297007500a5c01dc0297008b00a5c17dc029705b500a5c1ccc0297062d00a5c0bdc0af10149856e8052617760149800c8052618d201498086805260052014986198052602e6014980568052604ca0149845d805260542014983e180526041a014984838052618c20149804780526027e014982b1805260262014981ff805260a82014981d7805260286014981248052611f2014981388052617660149814f805261772014981d1805260c2601498422805260292014b81ce8052e079e014b81e68052e0742014b81e98052e0086014b85d88052e0a8a014b83a28052e00ea014b84a48181202930add00a4c158c02930c6900a4c19cc029306b500a4c0ffc0293061300a4c0f140293002900a4c211402930bb300a4c1aec029306c100a4c2eec0293001900a4c043402930c3300a4c05cc029300ad00a4c0994029308bb00a4c0a84029307c300a4c08340293090700a4c31840293008f00a4c04fc0293013100a4c1504029303af00a4c050c0293024900a4c23e40293057500a4c0a7c02930bb900a4c0e8c0293082900a4c180c0293093f00a4c041c0293009b00a4c036c0293014900a5c0e84029703d300a5c2ec4029702bd00a5c28ec029702dd00a5c1a84029703bb00a5c052c02a3066100a8c18d402a309d500a8c205410ad014b85d98052e0d76014b85dd8052e041a014b83e18052e0542014b814f8052e0342014b83748052e0cb6014b81a78052e0a56014b83568052e0446014b80fa8052e01ba014b842f8052e0eda014b817681a3202930add00a4c1b040293061300a4c2ecc02930bbb00a4c1f0c02930c3300a4c08340293001900a4c02b40293013f00a4c0ffc0293057500a4c22ec02930bb900a4c0e8c029302a100a4c099402930c6100a4c00a40293010d00a4c24fc0293007700a4c01d40293060300a4c31a40293084500a4c05cc0293090700a4c023c0293056300a4c04c40293054100a4c0ebc0293014300a4c0924029308f900a4c19340293057100a4c1ef40293027100a4c0a7c0293052500a4c149c0293063b00a4c0b84029306a100a4c052402970b9d00a5c1c64029705b300a5c2a140297052b00a5c094c0297028b00a5c0e2c029708a500a5c27cc0297095d03b940526008e0149815d8052600ae014983a18052608320149812b805260c0a0149821f805260222014981298114a028703ff00a1c150402870bbb00a1c1ef40287027100a1c2ecc0287029f00a1c2ed40287047500a1c0ec40287019100a1c0464028700f300a1c10d40287025d00a1c050c02930bb700a4c0e840293051f00a4c17d40293039d00a4c14940293052700a4c0b440293014f00a4c05540293082900a4c249c0293011f00a4c054c0293007500a4c17dc0e09014385d98050e0232014381388050e1772014381d18050e0c26014383398050e02160143852f8050e1052014385e78050e02a2014381ce8050e079e0143831d8050e07a6014383508050e0ace0143808f80552027f08bb009fc0994027f0bbb009fc1ef4027f0173009fc0a84027f0273009fc1e24027f081d009fc21ec027f06d1009fc2444069d01318047804c6015a01318132804c618d201318619804c615ba013185dd804c60542013180ba806ea011f0add0047c0a84011f0bbb0047c30cc011f00ad0047c0994011f0c610047c22ec011f00190047c1ef4011f01730047c00a4011f02710047c0434011f0c690047c0834011f07c30047c2ecc011f0bb50047c0e94011f03a90047c059c011f00d30047c1a44011f02610047c161c011f00ef0047c1a04011f008f0098c0eac026306270098c18a4026303a70098c249402630bb70098c2ebc026301710098c0e84026305650098c1bac026301a10098c0e74026305250098c149c026302730098c274c026306830098c196c026302bb0098c2c44026304c50098c1394026304ad0098c0ef4026302570098c0a3c026308b10098c1184026306bf01ee4023e0052008f81388023e021a008f856e8023e1766008f85dc8023e0746008f81ff8023e0aea008f82b18023e0a82008f81d88023e0232008f80798023e075e008f8047804c60742013181ce804c60a4a01318293804c610520131803c804c60216013185d7804c60aca01318098804fe0aaa013f80ab81022021705750085c0ffc02170bb30085c184c021706730085c1b0402170a5f0085c054c127d008f80148023e15ba008f85d98023e0232008f80868023e1776008f83e18023e176e008f85d88023e0c26008f83718023e05ba008f80988023e078a008f80ab8023e011e010b839a8042e072a010b81638042e0776010b802b8042e0c02010b856a82de201df0783011a402b615ba00ad85dd802b6003200ad83de802b6186600ad80b9802b6005200ad8086802b618d200ad8106802b60f8600ad85d9802b6054200ad85da802b6074a00ad81d4802b607ca00ad8056803be037200ef819f803be119600ef84f2803be035a00ef80ca803be032e00ef820e803be176e00ef81d0803be073a00ef8330803be0cb600ef80778042e0c4e010b83148042e0c32010b84928042e0216013f828f804fe027e014381e58050e171e014385c38050e17060143847b8050e110e014384a88050e0f82014380a98050e0cee014383c48050e069e014381fa8050e08fe0958809fc0b4c027f0bb5009fc2b74027f0619009fc0adc027f010d009fc2eec027f0c33009fc0834027f0c69009fc1f0c027f01b9009fc2794027f041d009fc2edc027f03a1009fc0f7c027f028f009fc2ecc027f02a1009fc0e94027f03a9009fc1874027f0721009fc04fc0287038900a1c2ebc028700fd00a1c24ac0287052700a1c18bc0287055b00a1c0ef4028700e100a1c08140287048d00a1c094c0895) (ReplayFast.packedGroup 4 0x3a6003200e98056803a604ca00e98619803a615ba00e985dd803a602e600e983de803a6054200e983e1803a6041a00e98483803a6011e00e98014803a604e200e9823a803a6032200e9821a803a604ba00e9814f803a6021a00e98630803a6028600e981d5803a6074e00e985db803a6027e00e985d9803a6176a00e981d2803a6075200e98314803a6124a00e98084803a6074200e98292803a6117600e98293803a6057600e981ce803a60bea00e9828f803a613a200e9830c803a60c4e00e98098803a618d200e9830e803a60e4200e980a4803a6029600e98330803a60d9e00e9831a803a60f0200e9807480ef20297061900a5c2ecc029703a500a5c0ea40297072100a5c187402970bbb00a5c05cc029707bd00a5c10d40297062900a5c2494029702d100a5c0eac0297020d00a5c1f0c029702a100a5c0d04029706eb00a5c06840297017d00a5c06040297065b00a5c1b0c029707bb00a5c1ab4029701fb00a5c0a0c0297020b00a5c227c029706e100a5c0cd40297061700a5c10e4029703b500a5c1d5c0297050300a5c09b40297007501fc405260bea0149828f805261766014985da80526074a014981d480526075e014985c280526126e014980aa8052602a60149808f805260242014984278127a02870add00a1c2eec028707c300a1c30cc0287020d00a1c0064028700ad00a1c04fc0287013100a1c023c028702a100a1c099402870c6100a1c241c028708bb00a1c05cc0287))
def a8 : List (Nat × Nat) := [(71,0x7883901c00d406002dc108080), (86,0x7883901c00d40600210100020), (116,0xfe07883901c00d40600210100061), (119,0x7141fa0f907883901c00d406802dc11c084), (133,0xd6265f2fd155038a0d405602a010007f03e80f806002f), (152,0x7e83c41c80e006a0300108080), (159,0x38a0ee07203501a009f0488210062021), (161,0x35883c41c80e006a0300108080)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6585dd8019604ea00658014801960756006581d380196176a0065814e80196165a006585db801960a3a006580278019617aa006581d080196073a0065832f8019600220065837680196082e0065836280196182e00658292801960a4e006583e18019605420065814f80196015a006580ed801960986006580328030e086200c3821b8030e08da00c380ce8030e06e200c3838b8030e067200c38193806f2015b0bb30056c0eac015b03a70056c2ed4015b00190056c0a74015b02750056c2cb4015b0bb70056c1474015b004f0056c2f54015b03a10056c0e74015b065f0056c0044015b06ed0056c2eec015b06c50056c305c015b05270056c1494015b02bb0056c1864015b03a50056c0ea4015b07210056c1874015b02a10056c0fec015b06270056c0d3c015b03bd0056c1e94015b000d0056c0144015b00d70056c03ec015b00e90056c02b4018700c30086c0ec4104900e98362803a6182e00e98292803a6057600e981ce803a60cc200e98451803a605ae00e983a7803a60b4a00e98145803a604d200e981c8803a60fca00e98147803a604da06ae8061c2ecc018700110061c2eec0187029f0061c2ed4018703a50061c0ea4018703e50061c155c018709e90061c1b0c018703990061c0954018700ad0061c1c3c018700e30061c0b64018703870061c179c018700c30074c0ab401a900ad84f4802b60d8600ad813a802b602be00ad8052802b616b200ad81a3802b6064600ad8454802b6035200ad80e2802b6033a00ad812081ee200cb02bb0032c2eec00cb07c30032c2ecc00cb02a10032c0a7c00cb027d0032c076c00cb082f0032c130c00cb055b0032c0a2c00cb04310032c225400cb019d0032c0b2400cb07e50032c09b40bd5004f85dd8013e0f86004f81508013e0fda004f80d98013e090e004f84988013e165e004f83a38013e0716042e8014c0a74005303ff0014c158c005305410014c0ecc005301610014c057c005303af0014c1cdc0761001985da8006615ba0019814f800660542001985d98006617760019861980066041a0019863480066021a00198014800660032004f81ab8013e03ba004f80ef8013e0c16004f83118013e17b2004f841c8013e1156004f85db8013e108a004f81d08013e073a004f8027801960ac600658126801960fb600658515801960cca0065856c8019609ea006585168019615ee00658293801960cb6006585e08019612420065833080196116e0065816f83102009f0add0027c2ed4009f00190027c182c009f03ff0027c1504009f0c690027c00a4009f029f0027c0a84009f01dd0027c077c009f08390027c2114009f010d0027c2eec009f0c330027c0834009f07c30027c2ecc009f04230027c25ec009f004f0032c06dc00cb07dd0032c22ec00cb09e50032c092400cb0bbd0032c0ec400cb0a810032c0564185d004f800c8013e15ba004f85d98013e176a004f83058013e0846004f83118013e176e004f81d08013e18d2004f80148013e053e004f81508013e03ba004f80ef8013e1072004f84228013e1156004f85ec8013e0c06004f82ba8013e07fe004f80f18013e06aa004f81ac8013e06a2004f80868013e052a004f85dd8013e1866004f81068013e0f86004f82938013e015a004f80dc8013e0f62004f810f8013e067e004f83c28013e110a004f81248013e12ce004f81498013e09c2004f82f68013e0942004f836b8013e02a6004f812a8013e0a96004f81f78013e00ca004f802781252015b00190056c2b74015b0bb30056c2ed4015b060b0056c108c015b06230056c2edc015b03a10056c0e74015b03ff0056c1504015b0c690056c00a4015b029f0056c0a84015b01dd0056c077c015b08390056c2114015b08ab0056c2f64015b06030056c078c015b03550056c0d64015b027f0056c09c4015b010d0056c2eec015b07c30056c2f04015b00790056c29bc015b02bb0056c01cc015b01530056c01d4015b008f0056c147c015b05f50056c29d4015b05050056c1c64015b03b10056c094c015b099b0056c02b401d302490074c297401d3065f0074c2ebc01d302170074c0744136100ad8301802b60ec600ad83b7802b60cc200ad8132802b6068206e68047c0cec011f06e10047c0a4c011f02330047c12840761001980148006604e2001980868006618d20019856e8006617760019861980066041a001985d98006605420019814f800661772001981d180066176a0019800c8023e04c6008f80b98023e011e00ad8127802b603c200ad818c802b6084a00ad8310802b60c4a00ad840b802b6126600ad846b802b60bf200ad8353802b6177e00ad84bd802b610ce00ad85db802b6032e00ad8139802b6036e00ad835a802b6074200ad84b2802b6178a00ad81ce802b6020e00ad85338319a011f0add0047c2eec011f00190047c1ef4011f0c690047c30cc011f02a10047c023c015b0199051f4023e0032008f80148023e04e2008f80868023e18d2008f814a8023e15ba008f85dd8023e1866008f81068023e0f86008f85d98023e0542008f814f8023e0522008f85da8023e015a008f81328023e1176008f86308023e011e00e98098803a6027e00e980a1803a6075600e98313803a60c3200e981d3803a6176e00e981d0803a60a3e00e982fa803a6073a00e98292803a60a4e00e980748052604920149847c80526164a0149862280526175e0149832d80526146a014982a280526002e0149808b8052600ee01498509805260ed6014982628211a01d30c330074c2b7401d300ad0074c22ec01d301430074c0eac01d303a70074c2edc01d303a10074c149c01d302a10074c2eec01d302650074c318401d305250074c0e7401d3008f0074c147c01d30bb50074c186401d306290074c189c01d307c30074c083401d300190074c04fc01d301310074c00a401d3010d0074c2ecc01d303a50074c0ea401d303e50074c249401d300e900a4c0f2c02930b8f00a4c2e1c02930b8300a4c23dc0293088700a4c3134029307c100a4c15841519) (ReplayFast.packedGroup 3 0xc383e18030e053e00c380ed8030e098600c3842d8030e1296020a8032c09d400cb0bbb0032c006400cb00290032c0eac00cb03a70032c2edc00cb051d0032c1e4c00cb0bb50032c0a7400cb0b2d0032c013c00cb0bd50032c02b400cb06c50032c0e8400cb0c170032c149c00cb05250032c0aec00cb039d0032c18a400cb03a50032c0ea400cb03e50032c155c00cb06ed0032c0194018701450061c1c3c018703b10061c2b1c018702d90061c1df4018700510061c019c018705ff0061c1004018707010061c0bfc018703030061c156c0187000d0222402b6015a00c380b08030e02be0b848056c2ed4015b03a50056c0ea4015b03e50056c155c015b098b0056c05741701006585d9801960032))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6270032c2ecc00cb010d0032c2f6c00cb05510032c02b400cb06c50032c187400cb03a10032c149c00cb02a10032c0fec00cb03a50032c0194026307bd0098c2fa4026300c30098c035c0779010d81d98043602be03b0806bc003401af0265006bc1ef401af06c5006bc305c01af039d006bc2f9401d100c3820b8030e054200c385dd8030e07f6) (ReplayFast.packedGroup 1 0x32c006400cb0bbb0032c09d400cb00290032c0eac00cb03a70032c2ed400cb029d0032c2cb400cb0bb70032c147400cb004f0032c2f5400cb))))
def a9 : List (Nat × Nat) := [(12,0x788390180080), (20,0x35883e01c80e006a033c17c081), (39,0x6b032e87142000f1072035017c0af05602a0122084), (50,0x38a0fe07c03c41c80e006a030016e0ac042018407e02e), (71,0x1dac2fc0f907a03c41b00b704001b80bc03e), (86,0x3f81f80f806002040c2011), (97,0x38a10007e83e01e20e406f035019a0be05b82a011c084), (107,0x2fc04001e20e406a034019e0be05782a014209f04802100c205002680b402200e), (116,0xbf010007883901a00cf05f02bc15009804802100a002d010004401c00c), (134,0x76b07f03e0102061)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a10063c0a84018f07c30063c0064018f029d0063c0fec018f099f0063c1494018f04f30063c0a2c018f039d0063c2ed4018f06190063c189c018f0bb30063c0e94018f03a90063c0f94018f05570063c1c84018f010d0063c03ac018f05470063c2f6c018f0b2f0063c0334018f08910063c195c018f06030063c09cc018f070f0063c2d1c018f00e30063c031c01cb07230072c147c01cb07bd0072c2fa401cb0abd0072c307401cb068b0072c2f9401cb00510072c172c0ab500c785da8031e177600c783e18031e003200c7814e8031e165e00c781398031e176600c781d58031e074e00c785db8031e04ea00c785ef8031e0a3a00c783138031e0c0600c7830e8031e054200c781fd8031e133e00c781d08031e073a00c781d28031e018e00e58366803960f7a00e585f480396157a00e580618039617fe00e581de8039617ca06608063c105c018f0bb50063c2eec018f07c30063c0064018f029d0063c2cbc018f02730063c2ecc018f03ab0063c0e9c018f0bb70063c09d4018f0bdf0063c1474018f06270063c180c018f02290063c0a84018f08910063c1874018f03a10063c0fec018f099f0063c1494018f04f30063c0a2c018f039d0063c197c018f06ed0063c0284018f068b0063c2ffc018f0baf0063c0144018f00fb0063c1984018f03230063c1c6c018f03870063c0ce4018f03990063c0a1c018f01830063c109c018f07970063c09040f71002381508008e1776002381fd8008e00320023813a8008e0052002381d58008e074e002385db8008e0742002381ce8008e176a002383138008e0f86002385d98008e053e0023814e8008e074a002381d48008e0a4e002380118031e16fe00c784438031e170600c782758031e170e00c785978031e04e600c780668031e036200c783628031e009e00c782928031e169600c785ee8031e057600c784248031e0aa200c783de8031e17d200c781328031e0d1600c780198031e00a200c780338031e0e0200c782ad8031e001a00c780748031e04be00c780c38031e175a00c782268031e0e7200c781308031e018e061a8066c2edc019b03a10066c0e74019b0bbb0066c0a84019b051d0066c191c019b00a90066c02ac019b00a30066c197c019b0a9b05d74008e0032002385dd8008e04ea002380148008e0756002381d38008e176e002381d08008e0a4e002381508008e07f6002385da8008e13a2002383e18008e17660023814e8008e074a002381d48008e0c3a002380868008e0efa002385ed8008e004600cd81388033601d600cd85978033604e600cd80728033617aa00cd844b80336051e00cd811380336044200cd81de80336077200cd80068033600b600cd805f80336088a00cd803380336019a00f9855c803e601f204a48072c006401cb00eb0072c09c401cb0bb50072c186401cb0bb30072c0e9401cb03a90072c1c8401cb061d0072c0eac01cb03a70072c2edc01cb03a10072c149c01cb02a10072c2eec01cb03fb0072c0e7401cb02750072c1f0c01cb029d0072c0f9401cb05570072c24e401cb00e5007fc149401ff0723007fc147c01ff0647007fc098c01ff0907007fc1c3c01ff0265007fc065c01ff0c67007fc038c01ff0661007fc014c01ff055b007fc210401ff00ff04ee4014e0e320053802981c5201d700eb0098c057c0263015d05c0403ae176a00eb81d2803ae075200eb81f2803ae0aae00eb8387803ae02c20b848072c0eac01cb03a70072c2edc01cb03a10072c149401cb0bbb0072c1b2401cb05270072c0a8401cb03fb0072c0e7401cb02750072c1f0c01cb00190072c0a7401cb0bb50072c0e9401cb00e50075c098c01d707bd0075c241c01d70ad10075c220401d70c670075c030c01d702650075c2ebc01d706610075c0adc01d703bd0075c03ac0c9100e581d580396074e00e585db80396074200e58293803960a4a00e5815d8039600f200e585dd803960d9200e585da80396074a00e581d480396003200e58086803960efa00e58151803960a8200e5830c80396176600e58390803960c3a00e581508039607f600e581ce80396077e00e584e8803960c5200e5813a803960f8600e5814e8039607ca00e582ab803960cbe00e5805580396014200e5838780396175e00e5807180396160a00e581a380396064600e5803280396069e00e581de80396015a00e5808180396070e00e584208039601ca0131832d804c6158603c28056c0c8c015b03e50056c155c015b070f0056c0b64015b0bbb0056c2ecc015b07310056c02b4026303c70098c0824026308630098c086c0263035b0098c0fcc026304430098c09a4026302530254402b607ca00ad82ab802b60e1e00ad8138802b6177600ad83d9802b60e6200ad8146802b6078e00ad80f2802b6041600ad843a802b60a1a09148032c0c8c00cb03470032c105c00cb0bbb0032c1f0c00cb02a10032c0a7c00cb01db0032c130c00cb00c30032c10c400cb03710032c218c00cb03730032c0d8c0ce90023800c8008e17760023813a8008e0052002381d58008e074e002385db8008e0742002381ce8008e176a002381d28008e0752002380868008e0a8e0023832b8008e17b6002385d98008e0c3a002382938008e0542002381fd8008e0c4e002383e18008e053a002385968008e0a3a002382928008e0d8a0023815d8008e009e0023860b8008e17aa002380568008e165e002382a88008e00ca0023828f8008e05a200238011804c617d20131855e804c601ae013182ad804c6077a0131844a804c6051604c28011c0eac004703a70011c2edc0047051f0011c2f5400470bb50011c189c00470bb30011c043400470bdb0011c1544004702bb0011c1864004703a50011c0ea4004707210011c1874004703a10011c0e740047029f0011c0f94004705570011c21a40047065f0011c1bb40047070f0011c2b1c004700230098c038c026300350098c0144026300670098c03ec0263049b0098c0e1c026307010098c292c0263055b0098c0024026302b30098c031c0889) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc783238031e183600c785d88031e13ae00c781a38031e046e00c782408031e0ee200c783fc8031e113207b88011c09d400470bbb0011c006400470bb50011c00a4004706210011c006400470bbb0011c09d4004700290011c0eac004703a70011c2edc004703a10011c0e74004707c30011c0a840047029d0011c0fec004700230063c1efc018f08650063c240c018f07370063c1ed4018f0a170063c303c018f065f0063c1b34018f020b0063c0df4018f036b026a4008e0032002385dd8008e04ea002380148008e0756002381d38008e004600c785ef8031e018e00e585bf80396170600e5827580396019a0b868063c0eac018f03a70063c2edc018f0bbb0063c09d4018f0bdf0063c1474018f) (ReplayFast.packedGroup 2 0x3e6186e00f9860882e9201cb02a10072c2eec01cb03fb0072c1f0c01cb09e50072c03bc01cb0a290072c1b1401cb021f02314031e054200c785dd8031e07f600c780118031e0f8600c784f28031e070600c7800c8031e053a00c785dc8031e0d9200c780d98031e01de))))
def a10 : List (Nat × Nat) := [(17,0xe283e01e20e4070035018003f), (41,0x30812406e02f01680a403a019), (50,0x38a10007e83e01e20e406a033417c0bb05b82a011c084), (86,0x72c38b9abc38a12807f03e01e20ee06a03401980c905f02f01760b705602380fc06401800bc052024), (99,0x7141fa0f107203801a80c004882100fe03f), (102,0x197838a0fd07883901a80c005702100fe03f), (114,0xe283f41f20f107203801a80c005b82b0120084), (117,0x1fc0fc07c0300102061), (124,0x1fc0c005d02d813c03f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9815d802e605a200b983dc802e60f1600b98052802e6041600b98055802e6178a00b98451802e6008200b9855b802e6151200b98028802e60cd200b98254802e609a200b981b3802e604d207cc8055c275c015703830055c0d04015704f10055c10ec015705f10055c1b640157022d023e40296153a03da8051c2ed4014706210051c189401470bb70051c0e840147039d0051c20a40147024f0051c2ecc014702a10051c0a7c014701e10051c109401470bbb0051c0a54014702750051c0ffc014705410051c31e40147009d0051c2f54014705510051c15d40147097b0051c205c014703170051c0c64014703130051c0c3c014700190051c0a74014707c30051c0284014704170051c26b401470baf0051c028c014b00a50055c14740157065f0055c2aa4015709eb0055c2014015707bd0055c05dc01570bc10055c1bec015705270055c0dbc015702210055c0aec015705ed0055c029c01570bc50055c228c015702d70055c010401570ab70055c177c0157074f0055c0144015702fb02f34029e02fe00a784dc8029e156a00a782268029e047e00a7843e8109a013b0bb7004ec2eec013b07c3004ec0834013b07af004ec191c013b0bc3004ec0944013b00a305d74003e0032000f814e8003e1776000f83e18003e04ea000f80118003e0142000f804e8003e001e004e8050c1efc0e81004f832c8013e168e004f85a58013e02ba0b488007c0274001f02a10007c2eec001f03fb0007c008c001f02950007c09d4001f07c30007c2ecc001f029f0007c0064001f029d0007c2ed4001f03a50007c0ea4001f03e50007c1f7c001f07b10007c0284001f00ab0007c31e4001f05410007c151c001f0bdb0007c0ffc001f03cb0007c0eac001f06190007c013c001f061d0007c0e9c001f05350007c2edc001f03a10007c1474001f051f0007c0e74001f05270007c1494001f00a70007c30fc001f06570007c01e4001f02d10007c0aec001f07530007c2fa4001f01950007c0fdc001f0b850007c0994001f01970007c274c001f01150007c03b4001f0b6d0007c0e1c001f07910007c0adc001f09010007c156c001f09a90007c02f4001f01130007c003c017300cb0252402ae014200ab8011802ae003200ab814e802ae054200ab85dd802ae07f600ab83e1802ae0f6200ab83ef802ae013a00ab813a802ae176a00ab8063802ae075600ab8027802ae074e00ab85db8191a014300230050c00640143029d0050c0a8401430bbb0050c0fec014307c30050c1ec4014307df0050c1b240143009d0050c09d401430bb30050c2ed4014303a50050c0ea401430c650050c1b2c014300a10055c034c01570be90055c0654015708810055c0994015700ab005cc2e0c017303b1005cc2e1401730b77005cc2d7401730b7d005cc2d8401730b69005cc2db401730541005cc03c4017302b7005cc0ffc01730649005cc18640173061d005cc156c01730721005cc1e44017300fd038a402ae018e00ab81d5802ae074e00ab85db802ae175e00ab805181472014300190050c0a7401430bbb0050c09d4014306cb0050c0a8401430c650050c105c014300230050c0fec014307c30050c1ec4014307df0050c027401430bb30050c2ed4014303a50050c0ea4014300ab0050c2e0c01430b750050c0ec401430b850050c2ddc01430b5d0050c2df401430b5b0050c15040143077d0050c2f6c014300f10050c01e4014300a1005cc23bc017303ad005cc0ffc01730b61005cc0eac01730629005cc18640173061d005cc0c8c017303a7005cc2edc017303a1005cc0e7401730b05005cc02e401770661005dc0b5c01770007005dc156c017703b5005dc09f40177021d005dc111c017709ef005dc10bc017707bb005dc0f240177037b005dc28540177058b005dc0adc01770345032d4001e05760007803c8001e01c200078003802ee13fe00bb8307802ee020a00bb8399814ea0173039d005cc2ecc0173061d005cc2744017303ab005cc0a8c01730bbb005cc0a840173029f005cc31ec0173006b005cc041401730387005cc0a0c017300fb005cc0d3c017303b5005cc1974017300bb005cc02e401ff0219007fc114c01ff004701e3403ee054200fb85dd803ee07f600fb83e1803ee0fbe00fb81c5803ee043a00fb84f6803ee13b200fb80b5803ee088e00fb8361803ee066a00fb855a803ee0dbe042e8055c031c015703ab0055c0e9c01570bb70055c0e840157051d0055c0e74015700ab032f4031e07fe00c782b18031e0a8200c780ae80eba013b02a1004ec2eec013b03fb004ec008c013b0275004ec1f0c013b07fb004ec04c4013b03ab004ec0e9c013b0bb7004ec0274018f00ff0063c03bc018f02510063c1b14018f06cd0063c2ebc018f00cd0063c1474018f00a105ad402760262009d81d580276074e009d85dd8027604ea009d8011802760ff6009d81508027607f6009d83e18027613ca009d8364802760366009d80638027601de009d85ae8027616be009d807d80276013a014383de8050e046e0bae8098c0a8402630bbb0098c0fec026300230098c1f0c026309e50098c09cc026302750098c1fec026302950098c2ecc026300190098c0a7402630bb90098c0ffc026305630098c150402630c790098c031c026300ff0098c03bc02630ac90098c28a4026302510098c1e0c026306c50098c1b34026302830098c07b40263028b0098c087c026307d10098c1edc026300cd0098c288c0263052b0098c0a34026306bb0098c0e74026305250098c228c026306a10098c19840263059b0098c02cc097500ff8011803fe070600ff8150803fe177600ff81fd803fe04ea00ff83e1803fe003200ff814e803fe01f600ff8366803fe0f7a00ff85f4803fe042600ff8238803fe031e00ff84a9803fe069a00ff8226803fe069e00ff8352803fe10ee00ff8223803fe041600ff8110803fe153a00ff83dc803fe113207ba807dc2eec01f70275007dc1fec01f702a1007dc2ee401f70723007dc03e401f70a73007dc30d40a59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2380d98008e0a3a002385d98008e0742002381ce8008e0cbe0023800a8008e0232002381508008e1122002382938008e07f60023849c8008e0a4a0023815d8008e0d92002381d28008e07520023830c8008e0ac2002381398008e0c52002383138008e0e6e002380078008e07ca002382088008e068e002381918008e00ca002381a78008e0046009f85bf8027e0796009f85c78027e1726009f816c8027e024a009f83e08027e150e009f862e8027e02a6009f82f68027e070a009f810d8027e052e009f82238027e140a009f833f80712004703ab0011c0e9c00470bb70011c1474004703a10011c0e7400470bb50011c2744004706190011c189c00470bbb0011c2ecc004703a50011c0ea400470bb90011c04340047015f0011c2c14004709370011c01cc004700db0011c318c00470a25049a4003e1776000f83e18003e1766000f81508003e053e000f800c8003e053a000f85da8003e04ea000f80118003e052a000f80078027e061a009f81878027e049e009f818a8027e03c2009f818c8027e084a009f83108027e0c4a009f840b8027e177e009f84bd8027e07fe009f82ba8027e176e009f82a08027e078a009f81d08027e18f2009f81ce8027e018e009f84148027e0706009f804e8027e17aa009f82a88027e0146009f828f8027e10d2009f83238027e0152009f804f802e60f7a00b980bb802e6155200b98609802e6175e00b985e0802e60df600b98293802e613ae00b981a3802e60902) (ReplayFast.packedGroup 1 0x23800c8008e1776002380148008e0756002381d38008e176e002385da8008e0f860023814e8008e165e))))
def a11 : List (Nat × Nat) := [(3,0xed46af03e81c80c8061028013c09202f01680a403e019), (7,0x7141e20e4070035018003f), (17,0x7141fa0f807883901c00d406002f81760b704f024410807f), (39,0x3f81f80f90700300120081), (78,0x32f07141fa0f907883901980c806002440fe03f), (80,0x8003fc1f20ee072035019e0be), (82,0x8003f41e80ea066032c17808a), (83,0x10007e83e41d80eb06f03501800be05d02dc13e09904a0238114088), (85,0x4001fa0f9078839c1a20be05d82bc13208e), (99,0x6b107e038010207f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x719007dc16d401f70baf007dc094c01f7055b007dc0ed401f7028b007dc111c01f7028f007dc088401f70739007dc1ee401f7065b007dc079401f70443007dc03b401f70661007dc115c01f705cd007dc0a0401f7035f007dc26ec01f7065f007dc241401f7079d007dc22d401f70941024e403b6068e00ed80cd803b6109a07a28070c2ed401c303a50070c0ea401c30bd10070c04341049005d800c801761776005d8014801760756005d81d380176176e005d81d08017617be005d82938017605b6005d814e801760542005d81fd801761326005d8292801760576005d85f48017604ca005d85da801761766005d85ea801761092005d81ce801760c52005d831380176074a005d81d4801760f4a005d806b801761576005d80288017616fe005d8443801760d3a005d802e8038607de00e1808781422018703ab0061c0e9c01870baf0061c2eec018707bd0061c1b3401870bd50061c2edc01870bb50061c1f0c018700190061c0a7401870b2f0061c09cc018702a10061c0fec0187000f0061c2ecc0187051d0061c004c018700b90061c13cc0187099f0061c2b94018702290061c0d2c0187034f0061c07ac0187021b0061c082c018707b90061c0df4018706790061c0e04018701f90061c109c018703330061c10b40187019302284028e176a00a385d98028e003200a385dd8028e005200a381d58028e074e00a380118028e17aa00a384248028e074a00a381d48028e0c3200a382b08028e176e00a381d08028e073a00a383e18028e053a00a385978028e04e600a384e88028e0e6e00a381508028e07f600a380078028e0cbe00a380088028e014600c384c98030e17be00c382928030e0a4e00c3815d8030e015200c381a78030e077a00c380068030e017a00c384f48030e0d8600c3806180386175e00e1851b803860e7e00e1832d80386064200e18065803860f7200e181dc80386051200e183be80386021a077a8065c0884019701ab0065c07f4019704470065c1194019701f10065c08fc130100c385dd8030e082200c381a38030e064600c384548030e033a00c383f58030e0f7200c3812080712017b0bb7005ec0e84017b0bdf005ec149c017b0bd5005ec0064017b029d005ec1e5401d100a985dd802a60d8a00a98150802a607f600a984c9802a6082e00a9839b802a60f8600a9814f802a603b600a98113802a6098600a98032802a6018600a98218802a6130600a9831f802a606e600a981b8802a6084e00a983e3819d201470bb30051c006401470bbb0051c00a4014703ab0051c0e9c014700230051c2f5401470bb70051c0e840147039d0051c197c014700110051c2ed4014703a50051c0ea4014706190051c1584014707c30051c0a7401470b2f0051c09cc014707370051c0a84014703fb0051c003c0147051d0051c0464014700a30054c2ebc015300b90054c13cc0153099f0054c08a4015305250054c02a4017b034f005ec0ef4017b01f1005ec086c017b0a37005ec1ee4017b065b005ec02ec017b0321005ec2604017b023f005ec0854084d00bb85d9802ee075600bb81d3802ee17aa00bb85db802ee074200bb81ce802ee0cbe00bb8008802ee176a00bb8424802ee0c3200bb8313802ee0f2a00bb8451802ee0cc200bb8559802ee092200bb83b4802ee021a0bd08054c105c01530bbb0054c216c015100b981d5802e6074e00b985db802e60a3a00b985ea802e6074200b985da802e6074a00b98293802e6112e00b982b2802e6051e00b98113802e615f200b9800680ef201470bb30051c0eac014703a70051c2f54014700110051c2edc014703a10051c0e7401470bb50051c2eec014707c30051c00640147029d0051c2cbc014702730051c0a84014703fb0051c10440147009f0051c081c014700a3005cc13cc0173099f005cc08a401730525005cc02a40173034f005cc086c017307b9005cc069c0d1d00a985d9802a6002200a9820b802a6054200a9814f802a604fa00a980ed802a60ef200a982ad802a6086200a9832d802a6180e00a981b9802a606e200a9801d802a6006a00a9833a802a604ba053e8051c0c8c014703470051c0eac014703a70051c2edc0147051d0051c2f54014703a10051c09cc014707c30051c00640147029d0051c2ed4014703a50051c149c014704630051c225c0147028f0051c089c014702210051c0ef401470aa10051c0034014707bb0051c2be40147026d02c54027e0646009f81a38027e0822009f81508027e1776009f81fd8027e0f86009f800c8027e053a009f804f8028e09e600a384cf8028e00ca00a381a78028e043600a383dc8028e034e00a3812080712013f0323004fc0d1c013f0411004fc0a84013f0bbb004fc0fec013f07c3004fc0064013f029d004fc118c013f0897004fc0cdc013f0227004fc0884013f090b004fc0d3c013f0aa1004fc2b5c013f07bb004fc082c013f050d02c54008e0032002385dd8008e0052002381d58008e074e002385db8008e0742002381ce8008e176a002383e18008e053a002385978008e04e6002383138008e0542002381fd8008e001e002385d98008e074a002383648008e11220023849c8008e0366002382938008e0a4a0023828e8008e0232002380118027e04c6009f83de8027e17d2009f85688027e032a009f80618027e18ce009f85d78027e0e16009f81de8027e00ae009f85888131200470bb30011c006400470bbb0011c00a4004703ab0011c0e9c00470bb70011c2ed4004707c30011c0a7400470b2f0011c06cc0047051d0011c0464004703a10011c0a84004708910011c149c004703fb0011c24e4004705250011c0aec004706c90011c105c0047039d0011c09cc004706270011c003c004703a50011c197c004700150011c008c013f0baf004fc015c013f0743004fc0b6c013f0b11004fc12b4013f0257004fc143c013f028f004fc156c013f03bd004fc192c013f0447004fc09e4013f085b004fc030c013f0461004fc1eec013f0431004fc1f1c013f0361004fc0dcc0ce9) (ReplayFast.packedGroup 3 0x6d007ec01d401fb0823007ec1a2c01fb05cb007ec0e6401fb0265007ec00ec01fb03b5007ec236401fb084d032d403ee004600fb800c803ee177600fb8014803ee054200fb81fd803ee0f8600fb8051803ee17d200fb85688030a00470bb30011c2ed4004700190011c2eec004700290011c189c0047029d0011c1cdc004706190011c0eac004703a70011c2edc004703a10011c0e74004700e10011c1474004706030011c0464004703a50011c0ea4004705610011c1f0c00470b2f0011c09cc004702a10011c0fec0047000f0011c2244004709390011c008c01f70527007dc223401f70525007dc147c01f705f5007dc01cc01f70075007dc01dc01f702bb007dc0b4401f70a35007dc12a401f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xff83dc803fe00da00ff803b803fe001a00ff8144803fe157200ff8222803fe007a00ff802d81a7201fb0347007ec0eac01fb03a7007ec2edc01fb03a1007ec0e7401fb065f007ec2f5401fb051d007ec2ed401fb0619007ec038401fb029d007ec2cbc01fb0273007ec189c01fb0bb3007ec149401fb04cd007ec02ec01fb05d7007ec0a2c01fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xff85dd803fe0f8600ff8597803fe04e600ff8314803fe074a00ff81d4803fe036a00ff80d1803fe080600ff8293803fe098600ff8147803fe044200ff8472803fe077a) (ReplayFast.packedGroup 0 0x3fe176600ff8313803fe0c06))))))
def a12 : List (Nat × Nat) := [(17,0x1c507e83e01e20e407003501800be057024410807f), (46,0x1c507c03c41c80e006a030017c0af04f824010806a02680ec06000e), (79,0x7141fa0f807883901a80c005f02ec16e0b1057024011c084), (81,0x1c507e83e01e20e407003501800be05b827810807f), (84,0xe284001fa0f807883901a80cd05f02dc15e084), (92,0x35804001fa0f107703401800ae05602400fe04f01f00ec06000e), (93,0x35807141fc0f8070030015009e04c024010206e02f00f806002f), (94,0x32f03c41c80d0067830017c0af0540278130090042014001c00c), (97,0x35807141fa0f807883901c00d406002e815c0a104f824010807f), (101,0x4001fa0f107703ac1a80d0067832418a0b7057826412808b), (112,0x2e815541fc0f80700300102054), (118,0x8003f41b20c905d8274132091), (125,0x1c507e83e01e20e407003501800be05b82b810807f), (126,0xd601c507f03f41f00f107703801a80d006002ec15c0a804f0240108081037017807c037), (127,0xd6065d2fc155038a10007e83c41c80e006802a40dc03e01b80bc03e011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0087c1494021f02bb0087c2ed4021f06270087c2ecc021f05510087c0ec4021f05410087c1864021f03a50087c0ea4021f0b830087c1c84021f061d0087c0e74021f02730087c0a84021f03fb0087c003c021f029f0087c2d6c021f06ed0087c02f4021f0ac70087c309c021f00350087c0144021f00670087c2104021f0c250087c2a54021f065b0087c147c021f02db0087c2b3c175d00fd85da803f60c4e00fd85d9803f6075600fd81d3803f617aa00fd82a8803f6076200fd85db803f6074200fd81ce803f6107a00fd832b803f6177600fd83e1803f6003200fd814e803f6165e00fd8139803f60c5200fd8150803f607f600fd81d2803f6075200fd8336803f601f600fd855e803f601fa010f82928043e036a010f82938043e10f2010f803682baa01fb0bb3007ec2ed401fb0629007ec0e9401fb03a9007ec0ec401fb066d007ec189c01fb0551007ec1df401fb03ab007ec0e9c01fb0bb7007ec0f9401fb00ff007ec1a2c01fb051f007ec01b401fb0ad1007ec206c16c100fb85d9803ee176a00fb8314803ee074a00fb81d4803ee076200fb8336803ee0c4e00fb81d5803ee074e00fb85ea803ee0aa200fb82a0803ee0c3200fb8390803ee176e00fb81d0803ee073a00fb8139803ee16b600fb8376803ee15f600fb8292803ee036a00fb8293803ee10f200fb803682baa015b0bbb0056c0064015b029d0056c1cdc015b0bb50056c00a4015b06190056c2ecc015b03a50056c0ea4015b00230056c2e0c015b07210056c1874015b03e50056c155c015b070f0056c038c015b03b10056c0eac015b03a70056c2edc015b03a10056c0e74015b07c30056c2cbc015b09d10056c189c015b02a10056c0fec015b000f0056c2244015b09390056c06cc015b05250056c24dc015b006f0056c041c015b00ad007dc197c01f70be9007dc099401f70197007dc319c01f70b6d007dc210401f7071502ad402b6177600ad800c802b6053a00ad839b802b6004600ad81d8802b6054200ad8448802b6001e00ad83e1802b607f600ad849c802b6176600ad85da802b6005200ad8313802b6074a00ad81d4802b613a200ad81d5802b6074e00ad85db802b6165e00ad80d9802b6126e00ad803b802b600ea00ad8039802b607ca00ad82ab802b60e1e00ad81d0802b60a4a00ad816c802b60a4e00ad815d802b616ba00ad8364802b60a8200ad830c802b6170600ad8390802b6073a00ad8070802b604e600ad8314802b6015a00fb8581803ee00ba00fb83b38147a015b03ab0056c0e9c015b0bb70056c0e84015b05250056c0b64015b05270056c0aec015b0bb50056c189c015b0bb30056c0a7c015b0b610056c2c64015b02db0056c09941529005d85dd801760e6e005d81d8801760efa005d8151801760542005d81fd801760f86005d81a38017600ca005d805680d3a004700190011c2eec0047029d0011c1cdc00470bb50011c00a4004706190011c0eac004703a70011c2edc004703a10011c0e74004700e10011c1f0c00470b2f0011c09cc004706290011c189c004702a10011c0fec00470bb30011c0e94004703a90011c0f9400470023002ec264c00bb0bdf002ec1b1400bb01b3002ec149400bb0527002ec2f5400bb02bb002ec212400bb0551002ec017401f7051f007dc0b4401f70005007dc0d3c01f703bd007dc003401f70695007dc0e6401f701e7007dc03ec01fb0be9007ec099401fb00d7007ec1a2c01fb00e9007ec2dfc01fb03cb007ec2e3c01fb0051007ec019c01fb025f007ec05f401fb0169007ec1f0401fb0853007ec2eb401fb0433007ec17b401fb037304d2403ee176a00fb800c803ee053a00fb85dd803ee0f8600fb8014803ee075600fb81d3803ee176e00fb81d0803ee073a00fb8150803ee07f600fb8011803ee132600fb8292803ee17be00fb8293803ee165e00fb80d9803ee17aa00fb85d9803ee109200fb839b803ee0c3200fb8070803ee0c4e00fb82a8803ee00ba00fb828f803ee05a200fb8002803ee074a00fb81de803ee001a00fb834a803ee073200fb8188803ee085200fb81a7803ee075200fb82b0803ee04e600fb8007803ee0cbe00fb805e803ee014600fb8132803ee007600fb846c803ee0cb600fb810a803ee069a05828054c0d1c109900a383138028e07de00a385d98028e0aa200a3830c8028e074a00a381d48028e0d1600a3801a8028e136600a383818028e0f3200a384a08028e0f3600a3808681502000b02bb0002c2cbc000b02730002c2eec000b0bb30002c09f4000b04c30002c156c000b028b0002c0014014708950051c12ac014702650051c01440147082f0251401760032005d85dd80176053a005d839b80176176a005d8014801760c32005d81d580176074e005d85db801760742005d81ce8017601c2005d8313801761766005d83e180176165e005d8011801760366005d85ea801760aa2005d81508017607f6005d84c9801760a4a005d85ef801760a4e005d815d8017604e6005d81d2801760146005d80548017615a2005d81de80176175e005d8006801760e7e005c8011c006400470bbb0011c0a74004707370011c2ed4004700290011c1864004703ab0011c0e9c00470bb70011c0e840047039d0011c0384004707c30011c2cbc004702730011c189c0047000f0011c2ecc0047051d0011c0464004706030011c008c01f70bd5007dc03ec01fb051f007ec03f4021f0be90087c0994021f00ff0087c1494021f01b50087c149c021f08e50087c01b415d500ff85d9803fe0bae00ff803681a2a01fb0019007ec2eec01fb0029007ec0eac01fb03a7007ec2edc01fb00fb007ec147c01fb0023007ec2f5401fb0bb3007ec147401fb0119007ec2ed401fb03a5007ec0ea401fb0619007ec158401fb029d007ec1cdc01fb03a1007ec0e7401fb00e1007ec189c01fb02a1007ec0fec01fb000f007ec1f0c01fb065f007ec03fc01fb0525007ec17d401fb00fd0087c175c021f0baf0087c01cc021f008b0087c26d4021f09f10087c00f416fd) (ReplayFast.packedGroup 3 0xd780568035e173600d783388035e00e600d780838035e11fa00d7817580e1a015b02db0056c017c015b05370056c025c0df9002381508008e1776002381fd8008e001e002383e18008e17660023800c8008e053a002385da8008e074a002381d48008e07ca002382ab8008e0e6e002380148008e0756002383138008e0c32002385978008e074e002385db8008e0742002381ce8008e01c200238011802b60e1e00ad85c1802b601c600ad830e802b6015a00d785ea8035e0aa200d7807e8035e165a00d7828e8035e0a4a00d785ef8035e05b200d782938035e000a00d781de8035e021e00d7806b82fa2021f03ab0087c0e9c021f0bb70087c0e84021f0bbb0087c2f7c021f05270087c2f54021f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd784488035e07f600d7849c8035e139600d780e68035e047600d7811e8035e0f7200d783dd8035e051200d781408035e021e00d785908035e01ae0113859f8044e0a4e0113858a80e82021f0bb70087c2c7c0a3900d7832f8035e105200d782ba8035e07fe00d785d98035e0c2600d783608035e0d7600d785908035e0d4200d783468035e0d72) (ReplayFast.packedGroup 0 0xd7800c8035e01c600d7814e8035e177600d783e18035e0542))))
def a13 : List (Nat × Nat) := [(2,0x1ac0cba5d00e284001fa0f107703340a003801680a402200e), (17,0x38a0fd07c03c41c80e006a030017c084), (46,0x1c5cd5e1c509404001fa0f807883901a80be05d82dc1580a804702100fc06401800bc052024), (81,0xd6065d2e8155038a0fe07c038010205e01f00dc060029010007c022006), (84,0x2000fd06d82ec14009d), (86,0x6b02d813c07c03b016808003e00e), (107,0x358974038a0ff07e83c41c80d406002fc16e0ae04f0244108079030817807c029), (125,0x6b02aa07141fc0f106002c413c09003f018407c02f), (126,0x1ac0aa81c507f03f41e20e406a030012008403f018407c02f), (127,0x3581974aa81c503700f806e03001780a4040011), (135,0x1ac4cbc1c507f83f41e20ee06803001740ae05602a00f203e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8290044c2eec011307c30044c0a84011303fb0044c00640113029d0044c2244011309390044c0ffc011305410044c0ecc0113010d0044c2b7c0113010f0044c1b04011306130044c2844011307bf0044c15d4011301130044c09cc01130bb30044c2ee4011303a30044c0b6401130089006bc2cfc01af0ba3006bc2ea401af0667006bc24fc01af0603006bc0af401af0043006bc01d401af008b006bc026c01af0a63006bc01f401af06a1006bc0a4c01af0127006bc018c01af045b006bc172401af0297006bc0b3c0121008981ff802260a82008981d98022605b200898414802261766008985dd802260f86008981508022607f60089800c80226053a00898448802261272008980868022615be00898087802260ce6008982c0802260d820089830980226142200898326802260aea008982b88022602260089813980226053e008985dc8022607460089815d80226011200d783338035e127e00d783018035e00ea00d7803b8035e01b600d7862e8035e0d4200d7802d8035e01a200d785ce8035e05b600d784368035e095a00d783028035e060200d7842e8163a01a302d90068c010c01a30a850068c1c6401a301270068c181401a3078d0068c0b040a1d00898414802261766008985dd802260f86008981508022607f60089800c80226053a00898448802261272008981ff802260a82008981d980226021a0089856f80226021e00898339802260b02008981e0802260c26008981e2802260d760089836080226074e00898508802260f7e008980718022602260089813980226053e008985d3802261736008980448034603b600d18392803460f0200d1806b80346129600d18132803460d9e00d183a482912011302bd0044c2eec011307bf0044c0ffc011305410044c1b2401130bb30044c0a840113034f0044c14a4011300d90044c116c011301310044c022401a302930068c0a2401a301e50068c08e401a303770068c03440287086d00a1c2914028707bb00a1c146c028704fb00a1c07ec0287025d00a1c1b0c028706d302194036605b600d982ba80366052e00d9811d803660f7200d981dd80366051200d9802f8036610da00d9804c80242011302db0044c0af401130a110044c2eec011307bf0044c0ffc011305410044c15d401130bb30044c116c011301310044c0dbc011302890044c08e4011303bb0044c21b40113051b0044c02fc01130089006cc026401b300d900a1c0ff402870607006a404c60f7e0131822d804c6142201318364804c60d7a0131826f804c606ba013181b2804c606ce01318503804c614d206c2806bc1f0c01af0891006bc24e401af01db006bc1c9401af0781006bc10c401af094b006bc0dc401af065b006bc291401af045b006bc07cc01af01f7006bc0a5c01af0521006bc0edc01af00e702b5402be177600af83df802be003200af814e802be022600af8139802be0f8600af8150802be112200af81fd802be127200af8007802be176600af814f802be177200af81d1802be015e00d781ce8035e079e00d7834f8035e079a00d781d08035e07a200d7816c8035e176e00d783098035e0d8200d784a18035e00ea00d7803b8035e011600d783988035e0d4200d7802d8035e01ae01318497804c607a6013184a4804c60526013182b3804c60c0a0131803e804c6058207a6806bc2ee401af039d006bc0f4401af03a3006bc0f3c01af03a1006bc2edc01af06a1006bc016c01af0bb3006bc1b0401af0613006bc250c01af009b006bc01dc01af0673006bc0f0401af03a7006bc1a7c01af0573006bc2eec01af039f006bc272c01af01cd006bc0a5c01af023d006bc2ec401af0409006bc148401af08c9006bc21b401af05a3006bc00c401af002b006bc095c01af0529006bc194c01af0bc9006bc0fdc01af0a0301db402be177600af83df802be0ac600af82ba802be07fe00af800c802be053a00af8089802be04e600af83e1802be054200af8448802be07f600af849c802be001e00af85d9802be177200af81d1802be176a00af8414802be0cbe00af8477802be01ae00af823b802be125e00af80e3802be161e00af8057804c615b601318292804c61756013181d0804c6176e01318309804c60ce601318360804c6127e0131803981dba01af0019006bc0a7401af0113006bc2eec01af07c3006bc0a8401af0891006bc0fec01af0939006bc073401af00d70098c043c02630adb0098c149402630b210098c2c540741011385dd8044e0f86011381508044e14ca0113850c80d3a015f00190057c0a74015f0b0f0057c197c015f08290057c15d4015f03ff0057c2eec015f07c30057c0a84015f08910057c0fec015f09390057c2ecc015f0bb90057c0e8c015f00af0089c0e84022703d30089c0f4402270bb70089c184c022706730089c1b040227093f0089c01cc0edd00af800c802be053a00af8587802be052600af816c802be0cbe00af8414802be01c600af82ba802be07fe00af85dd802be0f8600af8150802be112200af81fd802be127200af85d9802be053e00af85dc802be074600af8293802be057600af8089802be176e00af828e802be0a3e00af82fa802be015e01318153804c6016201318333822ca015f00150057c149c015f02d90057c15d4015f03ff0057c314c015f08fd0057c1dbc015f09230057c02bc026300590098c0abc026306670098c1854026302c103c64044e0576011385878044e08220113816c8044e0cbe011384148044e1776011383df8044e0aea011381ff8044e0542011384488044e0d92011381fd8044e1766011383098044e0ce6011383608044e0d760113835c8044e022601318296804c60ce20131862e804c600e6013182f6804c60b520131811c804c60cb6013183dd804c60a3601318054804c6033609548089c0d1c022705750089c0ffc022707c30089c1dbc022700550089c0404022708530089c0e1c022705ed0089c0a1c0227036f0089c0dd4022704cf0089c1a240227020b0089c0c9c022708750089c14340381) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6130044c022401af039d006bc0f3c01af03cd006bc0e8401af03d1006bc0f4c01af0bb1006bc199c01af097f006bc1d1401af0075006bc25240c09008985d9802261776008983e1802260542008981fd8022600320089814e8022611220089849c8022607fe008982a0802260766008980868022615be00898087802260ce6008982c0802260d7600898360802260c2600898508802260aea008980898022604e6008985dc8022607460089841480226011200d7856d8035e0a3200d785d08035e175600d783338035e127e00d783018035e057a00d7816d8035e00ae00d7816a8035e011600d7804d8035e01b600d785318035e012200d783508035e060a00d7809c8035e01aa00d781fe81a320113) (ReplayFast.packedGroup 2 0x11300190044c0a74011301130044c09cc01130bbb0044c1f0c011302a10044c2244011303fb0044c24e4011300230044c003c01130bb30044c0a7c01130bb90044c0e8c011303ff0044c15d4011305630044c1504011303b30044c0434011300af0044c2b7c01130a110044c043c0113))))
def a14 : List (Nat × Nat) := [(68,0x35887141fa0f807883901c00d406002b8122084), (104,0x65f09604a018a0b604081e40e406e032011407c03701800bc05a02a014804801c004), (137,0x1c508003f41e20e406a02c0122084)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fb0031c003c00c707c30031c0a7c00c700190031c0a7400c70bed0031c0e1c00c702870031c0b9c00c704cf0031c1a2400c704270031c0ccc00c7032b0031c103c00c702290031c088400c70a190031c118c00c707b90031c08e400c703770031c146c00c708c10031c094c00c709bf0031c21640cc1003182b1800c6001e003185dd800c6176600318150800c6053e0031800c800c6053a003185dc800c6176a0031828e800c6174e003185a7800c61682003181e8800c6179a003185db800c6109200318477800c6007a003181ce800c60ce600318360800c613ea003183b7800c604e60031801a800c6020200318604800c6166600318605800c60a9e003181c3800c6167a0031859d800c60cc200318064800c6036a0031819e82bb2005705750015c0ffc00570bbb0015c1f0c00570bb30015c00640057029d0015c272c005701cd0015c0a5c0057023b0015c08f400570af50015c1ee4005707bb0015c0a24005702810015c02bc00570bc70015c039c0057039d0015c0e8400570bb70015c2ec4005706130015c27d4005706a10015c1a34005706670015c09cc005700630015c3064005700310015c00ac171900e781408039e176600e7814f8039e0cc600e7832f8039e0cb600e7806b8039e0baa00e783358039e106600e7834682eba01af02e7006bc039c0a5d00af85d9802be177200af828e802be07a200af85cd802be167a00af85db802be073a00af8346802be01ce066a8044c00640113029d0044c044c011301b30044c00640113029d0044c044c011302730044c2eec011307c30044c0a84011308910044c0fec011309390044c003c01130bb30044c0a7c01130bb50044c0224015f03ab0057c0e9c015f0bb70057c0e84015f051d0057c149c015f05250057c02bc01af00d700a2c2b7c028b0a1100a2c2ebc028b051f00a2c17d4028b056500a2c0b6c028b0a3500a2c1514028b001700a2c01dc028b076b00a2c143c0ab500d785dd8035e015e00d783de8035e04c600d7800c8035e053a00d783e18035e054200d784488035e07f600d7849c8035e011200d781d58035e074e00d785db8035e074200d782928035e0a4e00d781ce8035e0a3a00d785da8035e0c3200d783148035e0c4e00d780898035e04e600d783648035e004600d780078035e176600d781d28035e075200d784928035e01c200d784938035e0c0600d7803a8035e00ee00d7806b8051615a2014580c8805160a3e0145838c805160b6a014582d9805160ab6014581da8051605160145812980516088e014581478051604420145839c805160f720145832d8051618ce014580f28051601520145821a805160886014581af81eea01af03ab006bc0e9c01af0bb7006bc147401af0bb3006bc2ed401af03a5006bc0ea401af0629006bc249401af03a1006bc149401af0527006bc0aec01af0bbb006bc1f0c01af02a1006bc006401af029d006bc2ebc01af0565006bc0b6c01af0743006bc143c01af04ad006bc095c01af055b006bc0ef401af028f006bc09e401af04c3006bc192c01af0983006bc252c01af04d7006bc082c01af01ff0213402be003200af814e802be177600af83e1802be054200af8448802be07f600af849c802be011200af81d5802be074e00af85db802be074200af8292802be0a4e00af81ce802be0a3a00af85da802be074a00af81d4802be0c3200af81df802be0c4e00af8089802be04e600af8011802be001e00af85d9802be053e00af832f802be11de00af80578035e0f7e00d7806b8051608ee01458497805160a3e014582fa8051605260145858480516026a014585868051616160b7e809ac0b44026b0143009ac195c026b039b009ac1be4026b06c7009a4050e0572014384948050e0116007c809ac0b44026b0015009ac20f4026b0657009ac0e6c026b0131009ac0164026b0407009ac022c026b00d9009ac0b0400f901318491804c6118601318042818aa01af029b006bc0eac01af03a7006bc2edc01af051d006bc2ecc01af0015006bc0a8401af0bbb006bc006401af029d006bc224401af03a1006bc149c01af0bb5006bc0e9401af03a9006bc186401af03bf006bc274401af0629006bc189c01af0299006bc003c01af07c3006bc0a4401af09cb006bc073401af0297006bc08ec01af023d006bc2ebc01af07b9006bc1eec01af0565006bc0a2401af0281006bc04c401af0b1b006bc035c026b0517009ac02b40d39013181d0804c60a4e0131816d804c60aca013185da804c6074a013181d4804c616ce013185b8804c60766013185c8804c6126e0131829d804c607b20131804d81bf201af0281006bc0a8401af0bbb006bc006401af029d006bc224401af03ab006bc0e9c01af0bb7006bc0e8401af0527006bc2ebc01af02db006bc2ecc01af0015006bc2ed401af08ef006bc149401af039d006bc18a401af0627006bc1f0c01af029f006bc2ee401af03a3006bc038c01af0b1b006bc04bc01af079b006bc16ac01af0657006bc0e6c01af00d70098c1b1c0263089b0098c025c0c6100d7816c8035e05b600d7806c8035a025f05330097c00c4025f009701ca40366057600d980398036600ea00d9803b82a5201af02db006bc24fc01af0545006bc1f0401af0269006bc0c1c01af0309006bc0c2c01af03f3006bc024401af028b006bc04bc094d00af85d9802be176a00af81d5802be074e00af85db802be074200af81ce802be0cbe00af8477802be057600af828e802be0c3200af8314802be0c4e00af814e802be074a00af81d4802be08de00af823c802be124a00af8070802be068e00af8493802be00e600af80a9802be00ea00af803b802be01b600af80578035e16fe00d785c18035e024a00d783988035e070a00d7834e8035e026a00d784628035e0a2e00d7816f8035e0cb600d7810a8035e0a2a00d780c58035e066a057a8057c2ecc015f03a50057c0ea4015f06290057c2494015f065f0057c0054015f061d0057c0434015f0b050057c23f4015f05410057c29fc0931) (ReplayFast.packedGroup 3 0xb81e98002e176e000b81d38002e0c26000b83398002e0d82000b835d8002e13ea000b81e28002e0cce000b82c08002e01ce000b80da8002e0346000b82018002e079e000b85488002e0986000b81478002e0442000b803b8002e01b6000b82948002e0f72000b81dd8002e017e000b811c8002e00b6000b806a8002e0f76000b828d8002e09fe000b82228002e016e000b81428002e09ce000b800580f5a01cf02d50073c2ee401cf04630073c133401cf05670073c08a401cf028b0073c12dc01cf06110073c04b4094d00af85dd802be04e600af8560802be13ea0bb68031c2ecc00c70bb50031c197c00c708ef0031c198c00c708490031c158c00c706ed0031c2f1c00c702a10031c2eec00c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb80868002e0f7e000b81d98002e01c6000b80af8002e0c9a000b82ba8002e0ae6000b82b88002e053a000b81508002e07f6000b80448002e015e000b80118002e0532000b80078002e0f86000b85d98002e1772000b81d18002e0056000b823b8002e125e000b82088002e038e000b81498002e0062000b85e38002e00c6000b81ce8002e0742) (ReplayFast.packedGroup 0 0x2e1776000b800c8002e0ac6000b81ff8002e0a82))))
def a15 : List (Nat × Nat) := [(5,0x35887141fa0f807883901c00d406002b813c084), (68,0x38a0fd07c03c41c80e006a0300122084), (87,0x7142000fd07883501a00c00570240108031), (107,0xd620d7030817408a01d), (108,0xaa812f02f013c08a03e01e00e006002d014808003e004), (151,0xf406102d80f807803b015008003e00e), (152,0x57e2aa02d80ec05e02780f806e026010007c014004), (154,0x2e802d80ec05e027811407c03701800bc05a029013008003e004), (161,0x16c07602780f807003701800bc04c023)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e50015c2494005700e10015c20f4005706570015c00ac006306cd0018c1ef400630031005dc11d40177051f005dc0644017700b7005dc099401770abd005dc10d401770b7f005dc0f2c01770b8f005dc2e0c01770bf3005dc097401770125005dc0b54017703c5005dc1f0401770077005dc022c0177062b005dc01ec017705f5005dc0b04017702c3005dc100c01770a59005dc222c0a4d00b785d9802de002600b785dd802de054200b7807f802de0a4a00b7852c802de0a4e00b7855c802de00da08e48018c2eec0063002b0018c1ef4006306cd0018c00640063000b0018c0eac006303a70018c2edc006303a10018c0e7400630bb50018c1864006300e10018c147400630bb30018c0e94006303a90018c18a4006309250018c022400630bd50018c004c006303bf0018c0a74006302a10018c0fec006300af0018c003c006307c30018c2b4400630baf0018c00c4016f0b7f005bc2e0c016f0bf3005bc0494016f0561005bc02e4016f00c3005bc054c016f04c9005bc0e14016f0229005bc1a44016f0517005bc0a5c016f03690213400c60756003181d3800c6176e003181d0800c6073a0031841e800c60cae0031828e800c61766003185da800c6074a003181d4800c60c5200318492800c617aa00318009800c60c4e0031800c800c6053a00318150800c61776003181fd800c6015e003183e1800c607ca0031855e800c6021a0031807e800c60efa0031805c800c611fe003184cf800c600da0031834581492005700190015c002c005703ab0015c0e9c00570bb70015c0e840057039d0015c2ed4005706190015c03840057051d0015c2ecc005703a50015c0ea4005706290015c2494005700890015c2f54005700130015c2eec005707c30015c0a7400570b2f0015c0a84005703fb0015c02bc005700230015c003c005703e50015c197c0057046f0015c11e4005708ef0015c00ac00630b7f0018c0f2c00630b8f0018c2e0c00630bf30018c0494006305410018c0f14006307c10018c054c0063006d0018c01d40063012d0018c0e14006302970018c00c4016f01a3005bc100c016f0a59005bc130c016f028f005bc0884016f0527005bc0ef4016f03bb005bc0034016f005b057c400c61766003185da800c60756003181d3800c6176e003181d0800c6073a0031832f800c611de0031830c800c601c20031841e800c60cae003181cd800c60a3a003181d2800c6075200318314800c6124a003185ea800c6053a00318597800c60c4e00318150800c60a4a00318266800c601760031816c800c60d1600318145800c604560031819c800c604ca0031838d800c608fa00318308800c607de0031819a800c6094e0031814181442005703ab0015c0e9c00570bb70015c0e840057039d0015c197c0057083d0015c195c0057039b0015c147400570bb30015c2ed4005703a50015c0ea4005706290015c249400570bd50015c004c005706270015c2eec005702a10015c00640057029d0015c2ee40057010d0015c03ec005706ed0015c150400570aad0015c057c00570afd0015c30a4005705250015c01b400570a590015c21e40a4d000b800c8002e053a000b81508002e1776000b81fd8002e0112000b80578002e0046000b80078002e0f86000b85d98002e1772000b81d18002e073e000b81ff8002e0ae2000b82b98002e0aea000b82b18002e0a82000b832a8002e0766000b80868002e0f7e000b8005800ae15be002b8508800ae005600318031800c61462003180d1800c608060031852c800c6098600318147800c60442003181a7800c60f720031856b800c6051200318522800c604f600318018802de079e00b781ce802de074200b781e9802de176e00b785d8802de05aa00b7815e802de0c2600b78339802de0d8200b7835d802de0d4200b7802b802de0cce00b782c0802de103200b78249802de011600b7806d802de09fe00b7806a802de027200b781fe81a3200630bbb0018c0064006305630018c0ffc006305410018c0434006307bf0018c0a84006303fb0018c1f0c0063000b0018c008c006300890018c0a74006303b30018c003c0063002b0018c018c00630a590018c28c4006301a30018c130c0063034f0018c2b5c00630a450018c09ec006304030018c0884006307b90018c0a240063028f0018c284400630adf0018c038c006305750018c15c4006300af0018c2ecc0063029f0018c20a4006306630018c00c4016f0bb7005bc2ebc016f03a1005bc147c016f02d5005bc1594016f0527005bc0b6c016f00e7005bc261c016f00b70080c01dc0b1100e7816d8039e05e200e7817a8039e05e600e7833e8039e00ee00e780958039e0a8a00e782538039e04d200e78149813ba016f02db005bc0af4016f0221005bc1ee4016f0289005bc0a3c016f03c5005bc199c016f0a83005bc0fa4016f0077005bc022c016f04ff005bc2144016f088b005bc0a5c016f0009005bc116c016f06ff005bc0a4c0a250063857482b9a0063002b0018c2ecc006300890018c198c006300130018c20a400630bbb0018c1f0c006300190018c0a74006305630018c0ffc006305410018c04340063000b0018c2844006302a10018c2b7c006307bf0018c15d4006303fb0018c02bc0063000f0018c0e9c006306130018c19cc006306c10018c27d400630aff0018c199c006305810018c06d4006301a30018c130c006305290018c00c400c7079f0031c152c175100318360800c6176600318150800c6053e00318036800c601b600318396800c618060031832d800c600820031857181982005702a10015c2eec005700190015c158c005703ff0015c15040057010d0015c002c00570adf0015c15d40057029d0015c0fec005700890015c02bc005707c30015c2ecc0057051d0015c2d3c00570bcd0015c2e6c00570b2b0015c2ca400570bb70015c28c4005701a30015c100c00570a590015c184c005706c10015c130c005702210015c2cfc005703c50015c154400570b630015c0eec005706410015c019c13f1) (ReplayFast.packedGroup 3 0xbb80d1802ee080600bb852c802ee098600bb8147802ee044200bb8293802ee077a00bb83dc802ee051200bb811c802ee0f7600bb8142802ee00b600bb8132802ee007600bb80548196a00b7000d002dc2ecc00b70013002dc1e9400b70035002dc019c00b709b3002dc111400b7079b002dc016c01770059005dc1f8c1245003181d5800c6074e003185db800c60742003181ce800c60cbe0031828e800c615de0af28015c002c005703ab0015c0e9c00570bb70015c0e840057039d0015c147400570bb30015c022400570bd50015c004c00570bb50015c1864005706290015c00640057029d0015c0a8400570bbb0015c0fec005700af0015c008c0057000f0015c1f0c005703a50015c0ea40057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3183df800c60016003181d5800c6074e003185db800c60742003181ce800c60a3a00318044800c617aa003185da800c60f860031800c800c6053a00318597800c60c5200318313800c60542003181fd800c6015e00318011800c6001e003185d9800c6074a0031832f800c611de00318018802ee039a00bb80e3802ee125e00bb828f802ee15e2) (ReplayFast.packedGroup 0 0x3185dd800c60056))))
def a16 : List (Nat × Nat) := [(5,0x1ac438a0fd07c03c41c80e006a030015c084), (21,0x7141fc0fd07c03c41c80e006a030015c084), (24,0x7141fa0f807883901c00d406002b813c084), (45,0xcba5d00e281b00cc06402f016809a03e01b80c005e02d010007c022004), (49,0x1c507f83f41e20e4070030015009f04801e407c02f), (91,0x6b032e97e0aa81c508003c41c80d404201b807c03701800bc040011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8290011c15d4004703ff0011c09cc00470bb30011c2ed4004703a50011c0ea400470bb90011c0e8c004706130011c19cc004706c10011c1ae400470023002ac2b6c00ab0bab002ac236c00ab007304824008e1766002383608008e0d72002383098008e10c20023845a8008e0cbe002383308008e01e60023801180156173a005583b182e6a00470bb30011c184c004708610011c1b04004706730011c197c004708290011c0a7c004702db0011c03d4004700d90011c0214004700970011c298400470ba70011c0af40047079d0011c287c0047007b0011c04840d19001d81c1800760542001d85dd8007607f6001d83e18007613ae001d81a380076046e001d8240800760ee2001d83fc80076113207b88005c0a8400170bbb0005c0fec0017000f0005c1f0c00170bb30005c00640017029d0005c2ed4001703a50005c008c001700890005c002c003b0271000ec264c003b0acd000ec0154003b03ab000ec189c003b0b2f000ec0e9c003b0273000ec2edc003b0bd5000ec0e84003b0849000ec0e74003b0525000ec149c003b02bb000ec0074011b01d50046c2644011b0aa70046c2cd4011b051f0046c197c011b0baf0046c0b44011b00110046c23bc011b02db0046c0014011b03bd0046c1a1c011b0abb0046c00d4011b00950046c2a5c011b04970046c02341135001d800c80076053a001d8150800761776001d81fd800760016001d84c98007600aa001d81d580076074e001d85db800760742001d829280076159a001d8293800760576001d81ce80076176a001d85d9800760112001d85ea800761092001d83e180076165e001d8139800760c32001d8313800760d8a001d801180076074a001d8070800760aa2001d800e8028e039e00a380e98028e175e00a3828f8028e05a200a380028028e069e00a381de8028e001a00a3834a8028e073200a381f78028e062200a382ef8028e018200a382148028e04a600a380018028e10de09bc800ec0224003b0055000ec0eac003b03a7000ec2f54003b0bb5000ec189c003b0bb3000ec0064003b0bb7000ec0e84003b039d000ec1864003b00e1000ec1544003b029d000ec002c003b0acd000ec149c003b02a1000ec2eec003b03fb000ec264c003b0525000ec2124003b07c3000ec2cbc003b0273000ec008c003b000f000ec0e94003b065f000ec23bc003b001d0051c11cc0147051f0051c0d1c014702d10051c00140147034f0051c0ef40147000d0051c1a54014700a30061c0e64018702650061c1edc0187003b0061c23640187084d032d400761766001d85da8007600aa001d81d580076074e001d85db800760742001d81ce800760cbe001d8477800760112001d85ea800760c4e001d800c800760c32001d8070800760aa2001d814e800760542001d85dd8007607f6001d8005800761326001d829280076159a001d8293800760576001d8424800760046001d83e180076165e001d80d78007604e6001d8314800760d8a001d800780076074a001d81d48007607ca001d80e480076175e001d800e8030e16fe00c381e58030e171e00c385c18030e05b200c381e28030e0f8200c380028030e069e00c381de8030e146e00c380068030e0cb600c3839f8030e080a00c381dd8030e0ea200c383308030e10fe00c381908030e019606c2800ec197c003b0627000ec2ecc003b010d000ec1bb4003b0541000ec1a2c003b0035000ec019c003b05c3000ec1ea4003b09e3000ec1e6c003b001d01f74015600320055814e80156001600558566801560542005585dd8015607f6005584c98015601120055801180156001e005581ff801560ac6005582a0801560766005580868015601c6005580ea80156154e005580ec8015600aa00c380158030e166200c38139827d200570bb90015c0e8c0057039f0015c15cc005706550015c158c005705710015c2ecc0057002b0061c0e74018703cd0061c0f3c0187069f0061c0e8401870bb70061c1aec018700c30064c2f24019307750064c0044006100c381d08030e176e00c383608030e176200c385dc8030e07a600c385d98030e017600c385a68030e0bb200c380288030e00ce00c384f18292a017703a1005dc2edc017706c1005dc2ecc0177080b001840156001600558011801560032005582b18015607fe005582a080156021a005580ec801561776005583df80156053a00558566801560542005581fd80156132600558044801561772005581d180156073e00558132801560f6e0055840380156151e005581a7801560e4a005584db8015612960055810081f2a006303a10018c2edc006306730018c184c00630bb10018c2ee4006303d30018c2ecc00630bf10018c0154006300850018c214c006309fd0018c15e4006300ad0346400ae0ac6002b85dd800ae1766002b8150800ae053e002b85dc800ae0746002b85da800ae1052002b8331800ae0cbe002b8376800ae1092002b8008800ae11de002b8598800ae0ce6002b8360800ae13ea002b8015800c607a6003185f8800c618460031801a800c6070e00318599800c60a9e003184e2800c601920031851981812005705250015c149c00570be70015c0b64005702bb0015c00d4005700510015c019c0057076f0015c2a54005702db05ce4002e0112000b814c8002e0542000b85dd8002e07f6000b80078002e0f86000b800c8002e053a000b85da8002e015e000b8005800ae0756002b8597800ae074e002b85db800ae0742002b828e800ae00560031814d800c60f7e00318018802ee15be00bb8508802ee175e00bb805d8030e00c600c380d18030e14b200c382618030e15c20526805dc002c017703ab005dc0e9c01770bb7005dc2eec017707c3005dc00640177029d005dc00ac01770031005dc28440177051f005dc0e840177039d005dc147401770089005dc2f5401770bb5005dc18a4017702a1005dc0fec017700af005dc003c01770bb3005dc0e94017703a9005dc2e54017703b3005dc2dfc01770657005dc2f6c0177066d005dc2af4016d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8980378022613ba0089838a81812010702bb0041c198401070ba70041c2e6c010702bd0041c23ac01070a710041c0fbc010700830510401ee1772007b81d1801ee073a007b81e6801ee079e007b81d0801ee07a2007b81e9801ee176e007b85d8801ee0232007b83a5801ee0e8a007b81d3801ee0516007b820a814a2004705630011c15d4004703ff0011c09cc00470bb30011c2ee4004703a30011c20a4004706610011c197c004708b50011c015400470bb70011c2ec4004706130011c19cc004706c10011c008c00f700f5003dc1ae400f70b3f003dc01cc11b5005580798015607420055828e801560a3e005582928015602320055800a81d8a004706610011c2754004705630011c22d40047) (ReplayFast.packedGroup 2 0x46c1984011b02b70046c20a4011b05630046c09cc011b0bb30046c0a84011b029f0046c184c011b06730046c1b04011b08610046c0224011b0adb0046c2e84011b0bab0046c1e7c011b00710046c01bc011b09190046c209c0b8100898330802260106008984938022600e2))))
def a17 : List (Nat × Nat) := [(5,0x1c507e83e01e20e40700350180084), (14,0x38a10007e83e41e20e406a02ec11c084), (17,0x1ac4ba01c507883801a80c005d02d81620ae05602a013c09804882100fe03e), (21,0x35887142000fd07883801800ba05b02bc1580a804f024010807902c00f8060020), (24,0x1ac4bf21c506002e816c07901f00c005a029012008003e00e), (42,0xc680b605702a00fe06102780c003e019), (61,0x17441fa0f907883b819e0c005d02d815c0ac05401fc09e045), (65,0x2e815501800ba05b02b813809801f00c005c02d014808003a004), (68,0x65f2e8155018a0c005d02d815c09c04c01b80c204f02280f806002d014808003a004), (70,0x358997cba01c507883801800ba05b02c415c0a804e026012207f01f00b404001d), (93,0x1ac4bf25540e283001740b603c80f806002d014809004001f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f90065c0884077500c9802080326056e00c982f480326104e06b28061c0aec018709e305254028e054200a385dd8028e07f600a383628028e042600a383308028e0cc600a385548028e0fe600a381398028e070600a383e18028e0a4a00a384518028e057600a383a78028e095200a381458028e05f600a383b88028e134a00a382f68028e0cb600a3844c8028e03ca00a381a68028e0f7600a3854e81f2a002306630008c158c002306610008c0104002308290008c2ecc00230b310008c197c002306730008c3034002300110051c00d401470bef024c402260046008985dd802260542008981fd802260016008983f9802260f860089800c80226053a008980448028e011a00a382018028e0dea00a381108028e045e07b88046c09cc011b04630046c1334011b070d03e84022600de008981ff802260a82008982b18022600160089801180226003a008985dd802260542008981fd802260fe60089813980226070600898007802260f86008985d980226053e0089800c80226053a008985dc802260746008985da80226076200898079802260112008d810f80236067e008d82018023614b2008d837a8023613b6008d83b880236082a008d84d1802360d0a008d81478023606ea008d81ae8023604f2008d80f7802360512008d81bb802360f76008d82d880236065a008d81988023604ce008d840080236153a008d81058023604b2008d83668023608da008d838880236153e008d804180236073a008d81e7802360742008d81e880236176e008d85d8802360232008d8302802360d42008d802b8023610da008d809b80236017e04fc8044c2ecc011305630044c03cc0113006f0044c008c01130bbb0044c0a84011303fb0044c002c011307f30044c09cc011303830044c003c011307c30044c00640113029d0044c2ee4011303a30044c0e7c01130bb50044c118c011304cd0044c08a40113034b0044c102c0113028b0044c1f44011306a50044c1164011301f50044c254c0113080d0044c080c0113037f0044c1eec0113071f0044c0ca4011303310044c099c011308010044c20b40113020b0044c0964011306cd0044c10dc011308070044c234c011300830044c0e74011303d10044c0f4c011301190044c1a5c011305670044c01d4096d008385d98020e0cc6008383308020e0cbe008384248020e183e0083801a823d200df000b0037c008c00df001d0037c0e0c00df02a10037c2eec00df03fb0037c1f0c00df00190037c0a7400df04170037c0cec00df00ef0037c2b2400df07830037c039400df0a290037c1b3400df099f0037c08a400df06dd0037c0d2c00df040b0037c1f4400df06a50037c116400df04550037c1c3400df02030037c0dfc00df035f0037c11bc00df071f0037c0c9410e5001d85dd800760542001d81fd800760fe6001d8139800760706001d83e1800760032001d814e800760822001d85398007604a2001d84eb80076068e001d824080076003a006f83b8801be099a006f83dc801be0d9a006f827b801be041e006f80f7801be067e006f837a801be06ee006f83dd801be0de2006f8117801be0486006f8558801be064a006f823c8070a00470bbb0011c0a84004703fb0011c002c004707f30011c09cc004702950011c003c004707c30011c2ecc0047029f0011c00640047029d0011c0a4400470bb50011c1b24004708910011c24e4004707af0011c084c004700ef0011c0074004700710011c1984004709d50011c008c00df03ab0037c189c00df06190037c0e9c00df0bb70037c2ebc00df03a10037c147400df051f0037c17d400df05650037c149400df05270037c28d400df05450037c0aec00df02db0037c005c00df01170037c01dc00df04190037c1d6c00df076b04234008e053e002381508008e1766002380078008e1776002381fd8008e0016002383f98008e04e60023800c8008e053a002384488008e0f860023849c8008e0f5e002383648008e01de0023800e8008e00e2002381098008e0046006f8527801be154a006f8141801ba00e30bb90038c0e8c00e3039d0038c0f3400e303cf0038c0e8400e303d10038c0f4c00e30bb70038c2ec400e3097f0038c0b6c00e300570038c01d400e300770038c1e9c00e307190302401be0ac6006f82ba801be07fe006f8139801be1766006f85dc801be0746006f8414801be0cc2006f832d801be0d9e006f815b801be0106006f859f801be0a4e006f85d1801be1752006f81d0801be176e006f8309801be0ce6006f8360801be127e006f8038801be00de008982e082462010705630041c1b3c0107065b0041c1984010708290041c09cc010700830044c2edc01130baf0044c0e840113051d0044c17d4011305250044c2c74011305d10044c0aec011308eb02bb4020e0cc20083832d8020e056e008382b18020e0d9e008384148020e0aea008381ff8020e04e6008385d98020e05420083814f8020e1772008381d18020e0c26008383398020e0d820083803d8020e0cce0083849f8020e0112008380388020e00de008385d08020e1756008382e08246200f7065b003dc09cc00f70083056d4008e07fe002382a08008e0ac6002382ba8008e00320023814e8008e0016002385dd8008e0d920023800e8008e0542002381fd8008e01de002381098008e0f5e002383e18008e11220023849c8008e0fe6002381398008e001e002385d98008e053e002385dc8008e0746002381d88008e08ea0023803d8008e1052002383308008e0046008d81318023617d2008d81328023618ce008d80ca80236056e008d80468028e167e00a382938028e174600a385d48028e074200a385db8028e0c2600a383398028e0d8200a3849f8028e00e200a380378028e123200a3841381702011b08290046c15d4011b03ff0046c09cc011b0bb30046c0a7c011b02df0046c023401470bb70051c2ebc014703a10051c14740147051f0051c17d4014705650051c1494014701190051c2c4c014706150051c296c0147006f0051c0aa414e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf30012c0a84004b0bbb0012c0fec004b000b0012c0224004b06c50012c03bc004b02130012c0064004b029d0012c2b34004b0aa90012c008c004b001d0012c1fcc004b02730012c003c004b029f0012c2ed4004b06630012c1984004b08290012c2124004b00410012c2754004b00110012c009401030bb70040c2ebc010303a10040c147c010305250040c149c01030be10040c0af4010302db0040c0144010300670040c0254010300c30040c28bc010308af02c4400961776002583de8009605420025800c80096053a002585548009607f600258362800960426002583308009613aa002583318009600820025841480096159a0025800e800960fe600258139800961766002585dc80096074600258309800960ce60025836080096181a00258430800960aa20025801980096004a008180a380206010200a380518032e0a3200cb85d18032e175200cb80018032e019200cb815e8032e084200cb832d8032e144200cb828d8032e0d1a00cb84a98032e073200cb80c28032e099200cb81a78032e0526063c8051c198c014702a10051c2eec014703fb0051c1b14014702130051c1984014700410051c20a4014707f30051c09cc01470c0d0051c019c014700510051c00cc01470bb30051c1b04014705510051c0ffc014706130051c0f14014703a70051c15d40147001d0051c00640147029d0051c028c019703a10065c2ec4019700c90065c196c019709530065c1a94019705290065c0e440197) (ReplayFast.packedGroup 0 0x4b0bb30012c158c004b))))
def a18 : List (Nat × Nat) := [(8,0x1ac4ba01c507003001740b605602a013c098048017807c030), (14,0x38a0fd07c83c41c80d406002ec120084), (17,0x1c507e83c41c80e006a0300122084), (18,0x1ac4ba01c507e83c41c80e006a030010807f), (55,0x38a0fd07883901c00d406002dc15c084), (56,0x2e883141800ba05b02b81580a8027811407c030), (61,0x2e815501e20c005d02d81620ae04e026012203e01700b4040004), (65,0xd6265d2e807141c009e04e026012005e01f00c004000e), (68,0xd621c507e83c41c80e006a030015c084), (70,0x8003fc1fa0f907883b81a00c005882b8150090), (97,0xaa812c09400ec06e03001680a4022004), (100,0x6b12aa04700c205002780ec07003000e806402200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb000bc0eac002f03a7000bc2edc002f03a1000bc1494002f029d000bc0074002f006f000bc149c002f0bb5000bc18a4002f000f000bc2ecc002f03a5000bc0ea4002f051d000bc01e4002f0025000bc147c002f05f5000bc0b44002f0089000bc2ebc002f02bd000bc28d4002f0545000bc005c00fb066d003ec022c00fb0a13003ec0ecc00fb0127003e40226003200898001802260016008981d580226074e008985db8022607420089829280226004a0089828f8022605a2008982fa802260a3a0089814e80226003a00898037802260a4e0089803c802260576008985dd802260f7e008981ce80226176a0089830c802260c520089831380226001e008983e18022617660089814f8022611f200898621802260cbe008981498022611de0089800a80226026a008980448023616fe008d85c38023618ba0c4c8044c099401130bbb0044c23e40113006f0044c1efc011306c90044c0a84011303fb0044c1f0c011308b50044c22e4011303210044c13a4011306c30044c22fc0113043f0044c05bc0113034f0044c2364011303530044c20c4011305b702234009600320025814e8009600060025800e8009600de002585dd800960f7e00258007800960f860025843280096039a002584e58009603ae0025814b8009200df0bbb0037c0a8400df01b70520400960016002581d580096074e002585db800960a3a002585d9800960742002581ce800960cbe0025800a80096176a00258477800960a4a0025830c800960c5200258313800960a4e0025803c80096057600258012801be16fe006f85c3801be189a006f816c83172004b03ab0012c0e9c004b0baf0012c2edc004b05650012c1474004b0bb30012c0e84004b039d0012c197c004b00150012c2eec004b0bb50012c0e94004b03a90012c008c004b0a250012c1984004b08b50012c009400df08250037c2f4c00df016101d9400960742002582928009605ae002582938009605b60025828e8009600f2002584e8800960c4e002585d980096053e002581d28009607520025806c8009614d60025849b800960252002581d980096135603ae8011c197c0047065b0011c22e4004705950011c009c0047009702044007601d6001d85bf8007609d60b868005c0ffc001705630005c1504001703b30005c0584075d000381508000e1776000381fd8000e001e000383e18000e17660003800c8000e053a000385da8000e074a000380058000e0fe6000381398000e00460003800e8000e0006002581d580096074e002585db8009617aa002585d7800960742002581ce80096004a006f8596801be1552006f810f801be0806006f852c801be0dea006f8009801be00de0089820a80226134600898110802260a4e0089805c802260a3e008981de802260cc2008983dc80226001a0089811783052004b00030012c0eac004b03a70012c2edc004b03a10012c0e74004b0bb50012c2ecc004b00230012c2f54004b08490012c002c004b001d0012c2ebc004b06290012c189c004b03830012c0a84004b0bbb0012c0fec004b00190012c0a74004b03a50012c0ea4004b03e50012c1494004b00250044c1b1401130acd0044c084c011300ef0044c149c011306610044c228c0113051f0044c0aec011300890046c0994011b07b70046c0104011b06510046c2fa4011b0a770046c1ef4011b03cb0046c2e3c011b09530046c0d34011b07cb0046c0f14011b07c10046c0ef4011b06790046c0eec011b000d0046c1cfc011b01d905c1402260a4e0089816d80226177600898150802260fe60089813980226176600898028802260066008984a9802260d4a008981de8022607220089800680226051e008982458022600ce05fc8019c149c0067039d0019c21c40067065b0019c00cc0113006704d7400960006002581d580096074e002585db80096074200258292800960046002585ea80096176a00258314800961776002581508009607f600258005800960fe60025813980096001e002583e18009617660025800c80096053a002581d280096075200258037800960a3a002582fa8009608c60025826680096011a0025828f80096002600258492800960dba0025814580096096e002581da8009600ea05ca8001c002c000700230001c007400070bbb0001c0a84000703fb0001c1fcc000702730001c003c000707c30001c2ecc000700190001c0a7400070bb90001c0e8c0007039f0001c2ed4000703ff0001c15d4000705630001c1504000700890001c2aa4000706c50001c2b34000702130001c03bc000700030012c0ec4004b07bf0012c2aac004b0a270012c2784004b0bfb0012c19cc004b05810012c0044004b039d0012c0e84004b03d30012c2ec4004b00810012c2f24004b098d0012c27341795000381508000e1776000381fd8000e0016000380448000e0d8a000380778000e04260003800c8000e053a000385668000e1552000382b18000e07fe000380118000e003a000383f98000e04e6000383e18000e1766000385dc8000e0746000380128000e073a000381e78000e0d3e000381d08000e07a6000385db8000e1762000381d38000e0c26000381e28000e10c20003804a8000e12a60003820a8000e0516000384f08000e1766000381ce8000e0742000385db8000e0d76000385dc8000e0746000381e68000e05a2000381e78000e073e000382b98000e0caa000382b88000e0102000383ba8000e131a000385e58000e00060a3c804ac15d4012b0bbb004ac0a84012b03fb004ac1fcc012b0273004ac2ecc012b06a5004ac14a4012b0391004ac0a3c012b0221004ac1ee4012b03bb004ac0a24012b00bf004ac017c012b0137004ac13f410d9008185d9802061772008181d180206079a008181e780206073a008181d080206176e00818360802060d760081802880206168a0081816d8020605a20081834f8020605420081814f80206073e008183c78020616a20081847580206133a008184d38020613ba06048028c176400a300510040c019c0185) (ReplayFast.packedGroup 4 0x2360032008d814e802360542008d85dd8023607f6008d83e180236002e008d83ef8023600fa008d8364802360006008d8007802361766008d85da80236074a008d81d4802360676008d84708023601a6008d8012802360756008d8313802360c52008d830c80236074e008d85db802360742008d828e80236073a008d8292802360a4e008d8492802360cbe008d815d8023600f2008d847780236002a008d8046802560a4600958443802561706009585c380256189a00958478802560276009580238025602a60095803a80256070a0095814980256023a0095817b8025607920095845e80256095e009581a98025604a60095816b802560cc20095810880256156a0095819a81b82011b00250046c0eac011b03a70046c2edc011b051d0046c2ecc011b03a10046c0e74011b065f0046c0054011b0bb50046c23bc011b09d10046c18a4011b06270046c0e94011b03a90046c2c14011b00890046c2f6c011b09370046c01cc011b00db0046c1264011b0961024b402260762008980ae80eba004b03ff0012c031c004b03b102a04005e00320017814e8005e0542001785dd8005e0f86001781fd8005e00fa001780128005a00fb01b903f84009600320025800180096003a00258005800960542002585dd8009607f6002583e180096053a00258553800960366002584ba80096189e0025821e800961892002580f8825a2002f0019000bc000c002f))
def a19 : List (Nat × Nat) := [(1,0xe283f41e20e40700350180084), (5,0x6b107e03e01c0081), (11,0x1c507c03c41c80e006a0300122084), (14,0x1fc0fc07c0380180081), (17,0x174017409e04e01e80c205e01f00ec05400e), (18,0x6b107f03f01c0081), (25,0x17e0aaa0ac04e02400a003c0180080022008), (40,0x15500a004f01d80dc06002d0148080022004), (55,0xe284001fe0f106a02b4122084), (62,0x10007883b81a80d006282a4122084), (64,0xba25540e283001580a804e026012006101d80dc060020), (68,0x76b07f03f0102061), (70,0x7141e20e407003501800bb05b82b8122084)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x738048801ce0d4200738302801ce057e007380238140a00d305630034c006400d300030034c0ffc00d305410034c0ebc00d300f10034c005c00d300250034c06b400d302730034c2eec00d307c30034c1efc00d3029d0034c1d0400d301d70034c007c00d302a10034c0fec00d307df0034c01f400d3000f0034c2ecc00d30bb90034c0e8c00d30bb50034c197c00d300a30034c23bc00d300690039c2cfc00e705270039c2e8c00e700150039c0e8400e70bb70039c184c00e706c10039c1aec00e709430039c01cc010b01070042c1264010b05330042c0e1c010b02e90346401a600320069814e801a61776006983e1801a60f7e006983a0801a603ae00698051801a60cbe00698414801a613960069814b801a6035a00698139801a60542006981fd801a60fbe0069803e801a617660069814f801a600d2008581d0802160a3a0085829280216162e0085803b80216008a00858154802160d820085827282eba008b00150022c01cc008b04990022c01dc008b02e10022c0aec008b04970022c239c008b08430022c0504008b00750022c0364008b03ef0022c0b34008b00450042c15b4010b04530042c0a3c010b028b0223401a600320069814e801a61776006983e1801a60f7e006983a0801a603ae00698051801a613960069814b801a6035a00698139801a60542006981fd801a60fbe0069803e801a61766006985dc801a60746006985db801a6176200698309801a60ce600698360801a60d72006980348021615b6008584a18021600ae008580398021600460085807a80216033607e68034c2eec00d307c30034c1efc00d300190034c0a7400d307410034c075c00d30bb30034c2edc00d306c10034c1ae400d306730034c0f0400d303ff0034c184c00d303c50034c2ec400d300a30034c197c00d309cb0034c0a5c00d301ad0034c09cc00d302330034c15d400d304170034c0a8400d303fb0034c01f400d302bb0034c01a4010b06a10042c0eec010b03790042c0914010b04470042c1484010b0a790042c0a2c010b021d0042c14cc010b00850046c01cc0d510085863582ce200d306b90034c163400d3005f0034c01a4010b00230042c03d4010b019b03f34007e0032001f814e8007e0542001f85dd8007e07f6001f83e18007e002e001f83ef8007e00fa001f80018007e001e001f85d98007e053e001f85da8007e074a001f81d48007e07ca001f80468007e012a001f83df8007e035a001f83a08007e11f2001f81398007e125e001f81498007e0462001f83dd8007e050a001f80428007e0756001f83138007e0c52001f830c8007e074e001f85db8007e0742001f828e8007e0a3e001f82fa8007e073a001f82928007e0a4e001f832f8007e11de001f809a8007e0146001f81e58007e171e001f84438007e0a92001f83e08007e0ce2001f800f8025e0116062a8042c2eec010b06c90042c0a84010b03fb0042c1f0c010b00190042c003c010b00030042c0a74010b007d0042c005c010b07df0042c0234010b00950042c1efc010b08f90042c1d04010b092f0042c08bc010b07b90042c08c4010b07bb0042c07e4010b020b0042c09dc010b028d0042c0a4c010b01ad0042c09cc010b0bb30042c2ee4010b03a30042c0ffc010b05630042c1504010b03af0042c0214012f039d004bc0f34012f03cf004bc0e84012f03d1004bc2edc012f0673004bc1b04012f06bb004bc1a84012f0581004bc025c016300150058c2f24111d008580018021607fe008582a080216075e008582b180216177600858364802160542008581fd802160f860085800c80216001e0085814e8021600fa0085800b802160fbe0085804680216012a008583df8021611f2008583a080216125e00858117802160f7200858118802160f76008580fc8021604160085813b80216051a00858142802160526008580d68021604e6008585d9802161772008581d180216176a00858414802160cbe0085847780216014600858042802c6167e00b18293802c6175200b181d0802c6176e00b18309802c60ce600b18360802c6128600b1803981dba010b00190042c0a74010b00a30042c197c010b02730042c0a84010b0bbb0042c1f0c010b03fb0042c01f4010b0bb30042c0a7c010b00850058c2edc016303a10058c14740163051f0058c17d4016305250058c0054016301350058c0a9c016300b1005fc228414dd00a385dd8028e054200a381328028e116a00a383f3822e2010b065f0042c09cc010b00190042c0a74010b02a10042c2eec010b03fb0042c1f0c010b07df0042c01f4010b0bb30042c2ee4010b03a30042c184c010b06c10042c1a34010b06a10042c1ae4010b00850051c2b6c01470bab0051c250c0147001f0051c01340147008b03154021617660085835d802160d82008583398021617760085815080216012e008585d380216003e0085802580216055600858042818aa012f0613004bc2ecc012f02a1004bc0a7c012f0a6f004bc2114012f0047004bc01dc012f00db004bc1404012f00d5004bc0444012f0605004bc03140e55009585d980256176a009581d28025607520095801280256075600958313802560c520095830c80256074e009585db8025607420095828e802560a3e009581ce802560a4a0095829380256124a0095803c80256012a009784438025e17060097847b8025e170e009786268025e11e2009782b08025e023e0097809d8025e02a60384804ac2ecc012b0bb5004ac0e94012b03a9004ac18a4012b03ab004ac0e9c012b0bb7004ac1474012b0925004ac0e84012b0527004ac1494012b05f5004ac147c012b09d1004ac1864012b0627004ac0a7c012b029d004ac1874012b0721004ac0224012b02a5004ac1504012b077d004ac2f6c012b0937004ac2154012b0543004ac0a8c012b0603004ac01d4012b008b004ac036c012b0a85004ac1c64012b05b3004ac0a2c012b055b004ac111c012b027d004ac0e4c012b03c7004ac0be4012b02f7004ac0354012b062b004ac03041085) (ReplayFast.packedGroup 4 0x181d580006074e000185d780006176e000181d0800060a4e0001816d800060a3a000182928000600f20001815d80006073a000182b280006176a0001830c800060c52000183138000617660001814e80006074a000181d480006124a000185888000609ca0001828780006095a000182ad80006051e00018223800060516000183e880006051a00018000801ce110e007385c1801ce11ee007385c3801ce189a00738478801ce12f20073809d801ce01360073815f80242000303ab0000c0e9c00030bb70000c147400030bb30000c2ed4000303a50000c0ea4000306290000c2494000303a10000c149c000305250000c01e4000309d10000c1864000306270000c1874000300890000c1c8400030bdb0000c24dc0003054d0000c180c000300750000c036c000300470000c02cc000304530000c0354000300010039c0ac407dd0069800f801a600320069814e801a60542006985dd801a607f6006983e1801a6002e006983ef801a600fa00698001801a6001e006985d9801a6053e006985dc801a60746006981ff801a6004a006982a0801a60f7e006980d6801a60e82006984e5801a603ae006981d7801a604e60069814b801a600d2007381ce801ce079a007381e7801ce0d3e007381d0801ce07a200738170801ce176e007385d8801ce0c2600738360801ce00ae007384a1801ce00ea0073803b801ce01360073831d801ce0f4e))
def a20 : List (Nat × Nat) := [(0,0x35807141fc0fc07c83c41dc0e006803001740ae05602a010203e), (15,0x38a0f107203801a80c005d82b8122084), (34,0x2aa04bc2000f107703400fa07a030817809e04501f00c005e02d014808003e004), (52,0x1ac438a0f107203801a80c005b82b8122084), (74,0x38a0fe07e03c41dc0e0068030016c0ae05602a010203e), (81,0x2e807142000f907883901a809e04882100c2021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2383df8008e0f86002381378008e112e002385f58008e04ca002383db8008e00760023832d8008e068a002381908008e0046004382928010e17f2004382c28010e1062044e8011c09bc004703ab0011c0e9c00470bb70011c0e840047039d0011c2ed4004706190011c18a4004706270011c09ac004702bb0011c214c1899001f81d58007e074e001f85db8007e0742001f85da8007e0c52001f85d98007e0032001f814e8007e074a001f81d48007e007a001f800b8007e02c2001f81d98007e17b6001f8336802da002f03ab000bc0e9c002f0bb7000bc0e84002f0bb5000bc18a4002f0bb3000bc0064002f029d000bc0e94002f03a9000bc2f4c002f03af000bc19b4016d00018150800061776000181fd800060f860001800c80006053a0001800b800060002001f80d98007e0f9e001f83fe80d3a000300190000c0a74000302a10000c2eec000303fb0000c1f0c000300170000c1f7c0003007d0000c000c0003000f0000c2ecc00030bb50000c007c000300010011c0254004701ad0011c09cc004700230021c0eac008703a70021c2edc00870baf0021c0e840087051d0021c147c008705f50021c1594008705250021c149c008705450021c0aec008702db0021c01d4008700770021c171c0087041902ad4008e053e002381508008e1766002380078008e00020023800c8008e053a002385dd8008e07f6002383e18008e002e002383ef8008e00fa0023800f8008e00060023804a8008e035a002381398008e00e2002383df8008e0e820023823b8008e1772002381d18008e07fe002382ba8008e0ac6002384148008e0a82002381d78008e00460043859f8010e0a4e0043828c8010e1746004385d48010e07420043816e8010e057a004381688010e0086004785db8011e0c26004783398011e0d820047835d8011e078a004784228011e1506004782c08011e0c060047851d8011e01360047806d8011e0f1a004782bc8011e0776004781498011e02460047817e8011e08b60047829c8011e01aa0047817680e3a004702730011c00640047029d0011c0a8400470bbb0011c0fec004707c30011c1f7c0047007d0011c009c00470bb70011c1b040045002781708009e053e002781508009e1766002780388009e1052002782ba8009e07fe002781d08009e0a3a0027828f8009e0bea002782928009e05a2002785898009e00ea0027803b8009e0116002782da8009e0b66002782fb8009e0c76002781458009e0c1a002782bc8009e088e0027817b8009e051e002783158009e0bc60027802c8210a004702e10011c0a7c004702a10011c2ecc004700190011c0a7400470bbb0011c0fec004707c30011c1f7c0047007d0011c09cc004700710011c20a4004705750011c0ffc00470bb70011c2ec4004706130011c008c004f0adb0013c2eac004f08450013c180c004f00570013c2a0c004f02bd0013c28ec004f00770013c026c004f00930013c0244004f06a10013c0bbc004f013d0013c1a34004f04ad0013c0b2c1029002385db8008e0c26002385d88008e05c20023814f8008e0542002385d98008e00320023814e8008e1776002381fd8008e0f86002383ef8008e00fa002381398008e00e2002384148008e0aea002381ff8008e0576002380118009e108a002783388009e00ae002785888009e00ea0027804d8009e095a002782878009e083e0027809e8009e0c0a002780238009e01220027815f8140a004702bb0011c2ecc00470bb70011c19cc004705810011c0ffc004706130011c0f14004706bb0011c2ec40047029f0011c0a84004700190011c0a7400470bbb0011c0fec004707c30011c1f7c0047007d0011c09cc004700710011c20a4004705750011c2e9c004702d10011c0af4004700230013c0994004f00150013c1a84004f03bb0013c012c004f0027002fc1b3c00bf0781002fc2574069d0027815d8009e1776002783648009e0542002781fd8009e0f860027800c8009e053a002780d08009e0dd20027859e8009e069e002785c48009e0e92002782818009e0416002780358009e119a002782bf8009e106e03b6800ac04cc0029002385d38008e05a20023815d8008e0032002380788008e1052002383268008e0ae2002381398008e0d92002381fd8008e0f860023814e8008e0046002780cb8009e0342002783748009e167a002781a78009e1712002783a48009e0416002784668009e0a360027806e8009e070e002780818009e020a002782818009e0b1a002782bf8106a004700190011c0a74004703fb0011c1f0c004707df0011c01ec004707810011c2574069d00158170800560b1a0015802f80056013200908000c007c000300190000c0a74000302a10000c2eec000303fb0000c1f0c000300170000c1f7c000302950000c01f40003025b0000c000c0003000f0000c2ecc000302910000c2ed4000303a50000c0ea4000303e50000c01a4000303ab0000c189c000306290000c1864000303a70000c2edc00030baf0000c0e840003051d0000c15940003039d0000c1494000305270000c0aec000300790000c0004002b029b000ac1efc002b0741000ac08cc002b09cb000ac075c002b0297000ac197c002b08ef000ac0054004700230013c0f2c004f0b8f0013c221c004f0b870013c3134004f0b530013c1f04004f06710013c045c004f00470013c058c004f00770013c026c004f07430013c3064004f0a5d0013c168c004f0027025a4008e1766002381d58008e074e002385db8008e0742002381ce8008e0cbe0023800a8008e175e0023800c8008e053a002381508008e1776002381fd8008e0f86002383ef8008e0a4e0023816d8008e00fa002382928008e176a002383148008e0c4e0023819d8008e053e0023830e8008e014600238011801ce144a00738330801ce05ae007384e3801ce00e6008580788021613fe008581c380216076a0085814180216043a045e8039c0b6c00e700790039c2ed400e703a50039c0ea400e70b730039c2f4c00e703af0039c03640cdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f90011c147c00470c430011c197c004702930011c007c00470b7f0011c0f2c00470b8f0011c221c004702d50011c1f04004706670011c2354004700750011c008c00770527001dc13cc0077099f001dc0a2c00770525001dc17d4007705c9001dc0b0c0f190023800c8008e0006002380058008e0756002381d38008e176e002381508008e1776002381fd8008e00020023814e8008e1582002385da8008e0c4e002383148008e17aa002385d98008e0a3a002380098008e074a002381d48008e0742002381ce8008e001e0023800e8008e11c20023828f8008e11f20023832f8008e003e002384438008e171e002383e08008e07ca002381e58008e0cce0023846a8008e00ea002385c38008e16fe) (ReplayFast.packedGroup 2 0x11c0004004700190011c000c0047000b0011c0eac004703a70011c2f5400470bb30011c2edc0047051d0011c004c004702a10011c2eec004703fb0011c0a7400470ac10011c0e840047039d0011c0074004707bf0011c2ed4004706290011c189c0047000f0011c1f0c004703a50011c0ea4004703e50011c23840047))))
def a21 : List (Nat × Nat) := [(0,0xe283c41c80e006a0300122084), (10,0xba03e81ac07c03b01900c005a024), (11,0x1ac038a0fc07883901a80c004201f007c03701800bc040011), (15,0x35807141f80f807883901a80c0042018407c03701800bc03e011), (17,0x38a0f807883901c00d406002ec15c084), (19,0x6b131a07142000f107703401800ba05b02b81580a803e80f806002d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3b8560800ee0a3a003b800f800ee0cbe003b85d7800ee1766003b8009800ee176a003b84e8800ee0c52003b8313800ee0f86003b81d2800ee0752003b8137800ee00ae003b844b800ee0076004380b08010e0766004383be8010e17b6004383368010e10f20043851d8010e00ee004381dc8010e13860043811180ef200770019001dc0a74007702a1001dc2eec007703fb001dc1f0c007703ab001dc0e9c00770bb7001dc0e8400770ac1001dc147400770bd5001dc2ecc00770013001dc2ebc0077002d001dc1494007707f1001dc0b6c007702bd001dc0e7400770bb5001dc18a400770627001dc0e94007703a9001dc2dcc00770bd3001dc0ebc00770017001dc19bc00770265001dc00fc00770041001dc026c00770be9001dc196c00770c310330400b604d6002d8509800b6051604cc8004c0064001300030004c002c001303ab0004c0e9c001300230004c2ebc001300010004c2f5400130bb30004c2edc0013051d0004c004c001302a10004c2eec001303fb0004c0a7400130ac10004c0e840013039d0004c0074001307bf0004c2ed4001306290004c189c0013000f0004c1f0c001303a50004c0ea4001303e50004c2194001309cb0004c06fc001301d70004c0a5c0013065f0004c23bc001300430004c0f2c00130b8f0004c221c001307c10004c199c00130a830004c01d4001300090016c149c005b04f30016c267c005b028b0016c1494005b071b0016c0fbc005b002d001dc01841831000985da80026074a000981d4800260756000981d380026176e000981d080026073a00098443800260542000985dd8002607f6000980008002600320009814e800261582000981f28002607960009828e80026001e00098314800260c4e000985d980026175e000985c7800260f82000985418002601360009803b800260cce0009800180026170e0009832f80026052e000985ea8002600260009830c80026077e0009802b800260076000983ac800260bca0009850080026138600098132800260f6e000980048011e0cb60047828b8011e077a0047839380eda008703ab0021c0e9c00870baf0021c2edc0087051d0021c0a8400870bbb0021c0fec008700190021c0a7400870ac10021c0e840087039d0021c2f5400870bb50021c18a4008707c30021c2ecc008703a50021c0ea40087003d0021c00ec008705270021c267c008705250021c010c008f01610023c2e54008f03b30023c195c008f05410023c19b4008f039b057e4010e176a004383148010e0c4e004385d98010e074a004381d48010e16e6004385e98010e075e004383378010e00da068a801dc0e9c00770baf001dc2edc0077051d001dc0a8400770bbb001dc0fec00770019001dc0a7400770ac1001dc0e8400770bd5001dc1f0c00770bb3001dc2ed40077026f001dc0b6c00770057001dc225c00770aa3001dc0a3c00770379001dc10f4007707f1001dc1ee400770525001dc086c007702bb001dc0ed4007704ad001dc019c0bb9) (ReplayFast.packedGroup 4 0x985db8002617aa000981d0800261092000981ce800260012001784c98005e11be001785538005e130a001782928005e0df6001782938005e175e0017828f8005e0576001781688005e057a0017800b8007e16fe001f85c38007e002a001f83bd8007e0236001f84298007e0096001f8043818b2002f0bb3000bc0064002f0013000bc0144002f0265000bc1bb4002f003f000bc010417e9001385da8004e074a001381d48004e104a001385e98004e02c203b28004c0004001300190004c000c0013000b0004c0eac001303a70004c2f5400130bb70004c2ed4001306290004c0074001302a10004c2eec001303fb0004c003c00130bb30004c0a74001303a50004c0ea4001303e50004c2b040013051d0004c004c001300230004c2ebc00130009000bc147c002f02bd000bc005c003f0b7f000fc0f2c003f0b8f000fc2e1c003f07c1000fc199c003f0a3b000fc298c0ef5001781d58005e074e001785db8005e0a3a001781508005e1776001781fd8005e00320017814e8005e1582001781d08005e073a001785ea8005e176a001783148005e1766001781d28005e07520017800f8005e0cbe0017801d8005e0a4e001780218005e002e004780b08011e0766004785ed8011e0cda00b68021c0a8400870bbb0021c0fec008707c30021c09940087003f0021c010400870bf705f4400ee0756003b81d3800ee176e003b81d0800ee073a003b85ea800ee0542003b85dd800ee07f6003b800c800ee053a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x64d0006c15c4001b02950006c2ecc001b02a10006c0a7c001b06130006c19cc001b06c10006c1a34001b06a10006c1814001b05810006c02d4001b000d000fc2064003f0845000fc005c003f039d000fc0f4c003f004d000fc1c24003f008b000fc036c003f0501000fc18ac003f00d5000fc12f4003f0021000fc030407a9001782ba8005e07fe001783318005e0cbe001784148005e0dda001784878005e00da06868006c2d3c001b0bcd0006c2e9c001b0b410006c0034002f0551000bc00f4002f048f000bc00d413650009800080026000600098150800261776000981fd80026001e000985d98002600320009814e80026176a0009800580026003a000981d5800260c4e000983df80026074e) (ReplayFast.packedGroup 1 0x7e0de6001f84ed8007e031a001f81978007e064e01c08006c2ee4001b03a30006c0e7c001b05730006c1954001b))))
def a22 : List (Nat × Nat) := [(4,0xe283e01e20e40700350180084), (6,0x358997c38a0f906002d815c09e04801d80e006a03081680a004801f00c005a028), (9,0x1740aaa0fc07c0300102061), (11,0x1ac4ba009e04801b80c8061028013407c03001780b401c004), (15,0x4001f40f907883a01b60d8068033c1920bb05502a410803a), (22,0x2000f107703401800ae04800ec06e03001780b405200e), (33,0x2e807141fe0f1072035015a09f0420184042011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1604 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1604 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1604 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1604 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1604 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1604 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1604 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1604 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1604 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1604 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1604 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1604 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1604 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1604 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1604 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1604 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1604 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1604 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1604 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1604 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1604 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1604 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1604 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1604 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1604 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1604 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1604 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1604 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1604 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1604 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1604 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1604 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1604 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1604 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1604 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1604 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1604 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1604 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1604 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1604 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1604 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1604 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1604 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1604 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1604 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1604 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1604 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1604 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1604 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1604 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1604 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1604 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1604 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1604 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1604 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1604 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1604 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1604 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1604 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1604 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1604 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1604 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1604 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1604 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1604 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1604 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1604 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1604 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1604 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1604 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1604 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1604 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1604 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1604 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1604 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1604 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1604 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1604 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1604 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1604 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1604 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1604 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1604 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1604 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1604 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1604 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1604 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1604 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1604 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1604 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1604 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1604 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1604 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1604 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1604 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1604 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1604 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1604 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1604 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1604 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1604 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1604 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1604 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1604 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1604 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1604 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1604 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1604 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1604 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1604 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1604 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1604 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1604 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1604 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1604 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1604 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1604 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1604 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1604 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1604 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1604 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1604 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1604 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1604 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1604 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1604 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1604 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1604 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1604 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1604 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1604 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1604 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1604 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1604 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1604 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1604 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1604 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1604 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1604 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1604 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1604 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1604 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1604 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1604 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1604 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1604 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1604 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1604 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1604 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1604 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1604 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1604 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1604 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1604 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1604 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1604 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1604 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 63, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1604 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10111) : outRef i%2≠0 → outRef i/2<1604 ∧ newAt (outRef i/2)=i := by
  by_cases he0_79 : i<5056
  · by_cases he0_39 : i<2496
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
      · by_cases he19_29 : i<1856
        · by_cases he19_24 : i<1536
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
              · by_cases he22_23 : i<1472
                · have h := routePg22 ⟨i-1408,by omega⟩
                  rw [show 1408+(i-1408)=i by omega] at h
                  exact h
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
          · by_cases he24_26 : i<1664
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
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
        · by_cases he29_34 : i<2176
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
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
              · by_cases he37_38 : i<2432
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
    · by_cases he39_59 : i<3776
      · by_cases he39_49 : i<3136
        · by_cases he39_44 : i<2816
          · by_cases he39_41 : i<2624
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
        · by_cases he49_54 : i<3456
          · by_cases he49_51 : i<3264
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
      · by_cases he59_69 : i<4416
        · by_cases he59_64 : i<4096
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
        · by_cases he69_74 : i<4736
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
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
  · by_cases he79_118 : i<7552
    · by_cases he79_98 : i<6272
      · by_cases he79_88 : i<5632
        · by_cases he79_83 : i<5312
          · by_cases he79_81 : i<5184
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
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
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
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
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
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
      · by_cases he98_108 : i<6912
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
          · by_cases he103_105 : i<6720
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
          · by_cases he113_115 : i<7360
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
    · by_cases he118_138 : i<8832
      · by_cases he118_128 : i<8192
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
        · by_cases he128_133 : i<8512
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
      · by_cases he138_148 : i<9472
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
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
        · by_cases he148_153 : i<9792
          · by_cases he148_150 : i<9600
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10111 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10111 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10111 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10111 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10111 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10111 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10111 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10111 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10111 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10111 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10111 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10111 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10111 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10111 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10111 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10111 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10111 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10111 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10111 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10111 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10111 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10111 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10111 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10111 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10111 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 4, newAt (1600+i.val)<10111 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1604) : newAt i<10111 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_19 : i<1216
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
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
