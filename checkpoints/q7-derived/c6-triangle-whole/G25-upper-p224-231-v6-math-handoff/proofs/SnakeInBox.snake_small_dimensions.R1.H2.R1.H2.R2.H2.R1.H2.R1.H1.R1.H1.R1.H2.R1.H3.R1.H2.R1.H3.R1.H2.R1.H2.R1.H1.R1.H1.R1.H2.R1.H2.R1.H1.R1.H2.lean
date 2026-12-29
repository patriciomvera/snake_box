import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3baa151851e13b84ac3e30d0033f0cf900c0cf4eed3bb81ed187c68c851613984a45122cbe13884a03dc2c9cb2e2cac32a2ca4b280ca612724941dd07701d9140851807081bf06f83001430504140c1bb06e81b90bf42fc0bec3e104b03d60f483d104a42f10bb42ec0ac412206c41ae else (if page < 2 then 0x3198c5c31b4ae72b5cae21ffc7ec50e87ef51f14361fc94bd50e547a85d215684c44fd1488520515216a4f793d90d2034751382c50b113d707dc1f584953d334d4d3485ca169855214a2cdd0162cca17185a215384f612d23b48ee24b0ef1249c9291ee506e859e152852213c84b051a else 0x853e136865e178856a14e84d619685de16e856614d850a1344ac12af4ace192863a187860617685b6158853214184cd15945c14e945ad4e345b54e58629633430d0d452350d051214435115617862e18085d616c855e14b850213254455648498d5735b4d5835a4d6b3178c5b31bcc5d)) else (if page < 5 then (if page < 4 then 0x7a65e9a6749e97674195d656de1563ade1263a9e116b89b1772c9a936f19cb072c59bb72a99b871218d76f258d36f158d16f0dbc26341b2b68b1a996a55a946a35a346095a2e68ad82266659976651993664994c655994e652981d607181a62d18b162b966c573966d866217985c215b else 0x52b14f453cd4f053ea05668fda3e811da3d811a04568f204467659d681ee07a810a05563d18f381618f1814987961dd87680fa03d75add747bb1d6875f1ef375a5f4c7ba1c984c3d31d4c493104da536e4d9936d4dbd3674db1bb249212494aed2bd4ae5bcb4ae9bca6ce5b4078eda98) else (if page < 6 then 0x14943e90d242c707e417583de0ef83c5fbb7ee9fc47f1e0e383660d87dc1f767dbdf77834a10c7c1df0582adecf7b55e7f79f1e8679f60d57631d8a8285d91762e0a38399d328241d318251d3982f608f74c1c7e71f5c7a721a06d7229c896d8db5f8199b6481a1b6282220656a2d4a6 else 0x594e4b3918e4422ec14d000483920b83020bcc2f007781c106d01b206d4163052c128047a1d3870e0384f3d6e55b6d6d15acd69658fd63658bd6265875607577d591560557855b155c550d51f523945b51294034f2d1fd45d50d74078fed3be4eb638c0d7231ccb3f2bac934232080d))) else (if page < 10 then (if page < 8 then 0x77edb9b6e7ddf76e75df57cd1def6199ded6109b9a6101b9660fdb93666999866558ef63618d562c184162d981f6055541580168f5a156825a0501a5160ef657e545755d145624c155554fd53c21553d13160c4f31490b72b4d26c2b248c73ad48bd4e4c8c03ac52e54844eb04830eac else (if page < 9 then 0x86ea1b886d40283fcc35269e58a112ccb0e235a06744a9e4e0dd08d8377837c37651c86eb9ab7628a0c0830a10283061018452113842604e83f60fc83fa0fb7305bd46f4e0cc81660ca6e8e0bf8131ba282ee04b82ea0cd82f20b94f393cc7495d0e7e85d177af5e717165e6a6e09ba4 else 0x72553f6340594d6f6d88f69e0dfd06e00225bcd9fc0628383367d09e4795c4a45951ad23f94de3958e3641c9e7542661c452c88ec7758dfa62820c938e000d209801300448aa22a48a422955c854a54b757dd56f54e147658a405150cd6ae7e793257d152685b616cc870a1c187021be)) else (if page < 12 then (if page < 11 then 0x7f71bd66215816648192878319866ac993964e9a236899f907e35ca47fd9ffb6f8a06064282e1557da77752c3bb64f193e642d91563dd8fb76d9db95b999106a75aa97fddffa6979a5569598a36479dcd81860856839701659998183900890e112ae3a3d2bf6da11640239f3a4dc1a09 else 0x82dd5020618c1b219487f0714e956291a574ee4ccb411c003060417f4e344c537a0e910eb03b10f1c3c8082044e113045611e84bc471d1ca473044b1360222081035509548680938375222037d083d9127efda596e3db7767a9d447b75d497b7ddbb82b82596a7e00167a60028015ee1) else (if page < 13 then 0x735008a5481bff6620e6c3b2c860873860912714c87105db72b948dc07f9db841a15c7499112455b4afd549154a54b08ca8358382822434a2b650750e148860de4acd0d4c2e5069c2e3047c2e20b901a576e99ab3939c3f056190868759277ed592969f1fb67245980660d89d7e71781 else 0xd3046204c846b122c89613bd0712b205fc36aa0ee4c7118d428d251087519b04edb6727e83200cd8ecf3a59613085044a49fd9e606758c4405c380094c3861f446ec7b198523594f011ad029b507538c3c0885f6111c49698876e20e1252872c82378bd9ae0a7408b0dec37a00615e4)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x659488413704bf66da0c4024d4b3497916353715ea0d911ce10683b02c5834f0ab43ec233035b2c3c2270e4045c0578e97422c1980e4c3924ad863d1b243980c211c90c84892647087d055cafc4b2985171558dd6489ebe05858db64b9e786eadc1639c038111d8e9013088f511f438d else (if page < 16 then 0x27a486a833984f19b95e110d9ca935408707f6512b1194c0c7bf21040b59a5b204dd828000adb7f8df72279cced2f2481439096f07799ee01d74880471917d106c226744c84635504417abe05d76b08f158214c4106021c17c81784c4587e778dde277303965519b29075609504e8a51 else 0x5ab1bb4758dd3701f405f11dd901380d15106148450c9d70964ece1476c99c26b760937df1fd272657044c2c5f95bd20b40114043386974a62257475d2df5b651188a676974820b574d5ba998766891993bd4c1f27ec443081cc6222514b524184be5651fda12c50ca6e052841d15a69)) else (if page < 19 then (if page < 18 then 0x8f492e552c350493cace3899b8d4690a910859893218d1fb64b1e83687025c871559b51a97c674490a61200b1d027038e29dc416042c4e84a008c906302f70fb835713e03065c84af60e303910e3d19a490888a7fb529968217c763d4ae47a459b4190d0cd6c719c963958cd28e507d else 0x7b59bb55f95d57578c5776c3e0916c11a046bfdced722c01e82d5db18189a6a6019d8e827de147b316808281d8f7a120aa6279f0476260b383e414a04f1e89484d82f7b458ce7f797d11c34ffe4c253963c11e3f6e31b3f795045007fc7a66b453563b35f9f5f2919c42747a85c20b2c) else (if page < 20 then 0x49019ad20f08825a285ec21307610ef52dc6f91cf402a8d68122429e11081fa5ecdcd50941b1b8010efc7cc0e6b29e18c90d59b43227dea80dcdfa62cf990f5df981344d449517ac4b22ba40530fac0c312080902c2dfa38481f786b5ddab78f97a27fadbf770f9c257fa1c205f21ef7 else 0x1108c564089356ebded46308e226ea4e2b38b0e1e710ce2e48212a96b65f5966791cb001cc300c5db8b76346b25d7a0630ddc2ce7e094ab70f541f0570d33343ce2a30c582b692182a80f15c45f81c4059f5af25b10d8c62ec3c5527407752b81bc6f402775281f5c7e9023157882a8))) else (if page < 24 then (if page < 22 then 0x5d18d9211f18ff6f8147539552aa5d8c04d0384d5e5a216b66c79d5331c0b172801ad46755af06000d5a6c7d69a46fdfe96c4db202bdd9e83544af82f81d7e147446e136cd5b0c79b3a012c4d9239df4f6fe58356dc1cf37111b7102119db69c196470a11b36c558ca4ca135501188f3 else (if page < 23 then 0x27f5b3366b16c22805d5864b57065745c9704fd8c768b5b210725ab86db102d63820f31d815d36b9139419dd33162a06ed01acaf96e251c31c00a1f1ab080e028c5f17d791ae37d5a1818720a84dac1315e2dd6e7ac848a71384c36fada650f103c25f982d20e5d78c05ec2d10d2dd92 else 0x236d0780e1c9f90ccd25f7161a685d1589430c80415f757ea5e506922c1c4e600e87547fd54ad1b51f4d103d17163f4915468cb1110e52b718b4c4e7d399305bdd1a8362d6ee0c3df514911c3c63f9b3817d1c37611977a7d4d2555cf9f551dc869f1839e061ecc69c647dadf2930d37)) else (if page < 26 then (if page < 25 then 0x2796f121bdcce42a473206411e01d79566152cbd80648c08301ca1728588b406381955c28ac470bcd6f185062660f97bf618e06b70c5c7971e1a117b79cc346ed4a125e909f7159f4a1cc1c9652c1c9a7019cd275687a725bde7202e9ef61f1514501544e7183571b41dca211ab926e else 0x5dc080b3891b102f7585362e84970919cf27fa91505c75a520469d474a504ac1ae1c85353c23f490d7f25e5d21c801c5df5b2cd7034e609c802200a52e9321399ce6156ad5b456e55af5a1085d5aa4a070574a152ad83f15e8d6dc47a1cd1735c80a47882965451d7d7b143632040d7d) else (if page < 27 then 0x383ce1247b5b6a46607bb70c1ec85ebd35b1c5d8175cd57a85f417866715b875eb057b77900685fac4af60d10814235b6f025408f71817142811ef527f8c040dc0f2a3d00f3f2048a3e3101d5f6ab5ab146599b380198310b65afa1a45c4c17edc5a1d68cef5b7908011d1db54d90232 else 0x87511df31c8e21478d49e34857666b6ce0711696726aa1cd62afdc8e30fcd226475671789c8914314a2469d167c6a1c6c3829880959d167959ecd1059e967859d8df059dcdef59d55901d7049062e0a46286da17200d820528a00b7421c6a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x857a15e857a15e857a15e85798cd857a15e85797395e9615e61edae0701cd6b104c6814bbc3e41ab615e443819608583ef61781be30b48025bb0c4b482c0315ce8056667d7751a004c114000335e0615e4720bf445d04ff006174473fdbea0fb00005b9013f05004fe45cd16a471ce05 else (if page < 2 then 0x857a15e857a15e857a15e857a15e857a15e85788e5857a15e0d2e15e857a15e857a15e313a15e85791c685791fd5915805857a15e857a15e6b5615e8579811857a15e857a15e857a15e857a15e85781d9857a15e857812085780ce857803485784092b74e12857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e85796da2b7e15e857a15e857a15e857a15e857a15e857a15e857900e8579891857a15e857a15e7df1767857a15e8579760857a15e857a15e857a15e857a15e857a15e857a15e857a15e1aa467f857a15e)) else (if page < 5 then (if page < 4 then 0x857a15e857a15e8578cdd857a15e857a15e857a15e857a15e0f8615e857a15e857a15e5dfc408857977d857a15e857a15e5f6615e857a15e8579188857a15e857a15e857a15e857a15e8578068857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e6f8a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e) else (if page < 6 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857904b857a15e857a15e857a15e857a15e857904c857a15e857a15e857a15e857a15e857a15e857a15e414215e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e))) else (if page < 10 then (if page < 8 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857907d857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else (if page < 9 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857927a857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e30ba15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e)) else (if page < 12 then (if page < 11 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e383615e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e) else (if page < 13 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else (if page < 16 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e)) else (if page < 19 then (if page < 18 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e6ad215e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e) else (if page < 20 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e))) else (if page < 24 then (if page < 22 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else (if page < 23 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e)) else (if page < 26 then (if page < 25 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e) else (if page < 27 then 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e else 0x857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e857a15e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xfc05e02b013cb423f2d08ecb42332d088ed01680ac01bd80bc05600bd602d015802fb01680ac017ac05e02d015de02d015802ff01b80bc04f9c06e02f013ee02f013801e100e80640230807c03a0118f84763e1198f8446f807c02e00fbe03f00f806e3a1198e8446e807402a00d8403e01d00ddb01d807c0376c07601d00df601d00d802ed807c03a01bec03e01d00dfc03a01b005c642235c06e01f00bd700f805c00fb807c02e007f806402e0078403e011007cf017807c01f3c05e00f003cf00f803c00f7807c01e007bc03e00f005cf017804401f3c03e011007de01f008803e7804401e007bc02200f003fc02200f003cf008803c0177804401e00bf804401e00b9a02d00e8036d00e803400b3405a011006cd00e804401b6807402200de804401a005b403a00d005da011006802fa011006802e48064022009c804401200592019004801e48044012007,0xa6c0a3f0a290a1309fd09e709b9098c095e0931090308d608a9087b084e082107f407de07c807b2078407560740072a06fc06cf06a106730646061805eb05bf05a9057b054d052004f404c70499046b043d041003e303b50387035a032c02ff02d302a50278024c021e01f101c301950168013c010f00e200b60088005c002e0000) else (if page < 2 then (0x3081740aa01dba05b0268077081740b601df206102c806708164092019f205902b8067881840a2011e20510248047881840a2049e20510268047881840a204de205102681278814409e011e2061028813f8814409e049e205102781369e12fa7847e9e111a701b80bc050027812808c00ecf02f813c01f9e04f025803f3c0be04f025d3425bb40ba04d022dd026812c08bac09e04b005db027812c0176c09e04d025e9024811401364092045004e902c812408b5c09e047003cf024811c00f45087e5026812408bfc07e02f00ffe03b017807e7612f9d84b67611f9d8476ec0f603b00ddd81ec07602bbb01d80ac03737097cdc25b3708fcdc23337088cd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc07203700bf101880b4023c406202f016cbc25b2f08fcbc23b2f08ccbc223780ac04e00f,0xa620a340a0609d809aa097c094e092008f208c408960868083a080c07de07b00782076c0756074006dc06ad067e064f0639060b05dd05af05810553052504f704c9049b046d0457042903fb03ce03b803a2038c03760347031802e902d302bd02a70291027b021701b301840155012600f700c9009b0085006f00590043002d0000) else (0x17f08edfc2237d0b8df425f7d08fdf423b7d088de42e379097de425b7908fde423b7908cde4223fc0ee06701bf903b819c06ffc0f207701bdc42c3710a7dc42937109ddc425f71096dc423f7108edc423371088f1037813c05ffc0e206f017ff03881bc09fc40de067017f1037819c09fc40de06b017f103781ac09f6d0a5c081f40e206de206d02680b7e81c40da02dfa0710368137881b40d602df20710348127881a40ca049e20690338127c81c40d2067b08536c213bb084bec212db0847ec211db08466c2111c205f02e81470817c0ba059af843ef816c09e01ffe06102f807f0817c09e01fc205f02b807f0817c0b601ffa05d0268076e815409a01dfa06102e80770817409a01d,0x851083b0825080f07f907e307cd07b707a1078b0775075f07490733071d06ef06c10693067d06670651063b0625060f05f905e305cd05b70589055b052d04ff04d104a30475045f0430040203d403a60378034a031c02ee02c002aa0294027e02680252023c0226021001e201b4019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0xbf05d82bc157d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117d20b10548226c41520a7044f382dc1520a7b7054829c10fce0af054829ebc1520a7043db82bc1520a7e10508264123c20a104f82477c17e09f04def828413e08fa104f826c12f7e0bb04f826f6c17609f04ddd827c13608bbb04f82741373e09d04d822f841b20a104ceb82dc12e087d705b827c12f6e09f04b821f5c16e09904bdb826412e087d704f826412f6e09f04c825e7c132097043e882c4142091b1050824411bde0cf057823f7c19e09f047e782bc13e08fcf04f824411f9a0ad04e82373415a08d042e682b412208dcd04e824411b9a09104682173415a08d045e6827411a08bcd04882341175a091046822e7412208d045d882a4122089c90548264113920a90488226a4132091044e482a4112085a904c822410b52091044821724152089043d48264112087a9048822410f0207d03c81c6040fe071030c081fc0f2071bf85c6fe12fbf84b6fe11f,0xb5c0b2d0afe0acf0aa00a710a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02bb028c025d022e01ff01d001a101720143011400e500b6008700580042002c00160000) else (0x7703781a00cf065023809dde0cf047813f7c19e08f027e7831c11e04fdf067831c09fbe0cf065831fb419a0c5046ee833418a08ded06e833418ba20cd0628237b41a20cd062ee834419a0c5cd065831411bda0cd0658317ac19e0cb045e7833419608beb0678334197b60cf066832fa41b20c9062f483641920c7e7067831c10fae0cf063821f9c1ae0cf063e7832418e087d7067832418faa0cd0628217541920c5042e6832418a085e5066832418baa0cd0648317fc17e0af04fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fff82fc1760afbf05d82bc13ffe0bf05d82defc1760b7057fd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f01760b20550268075f60bb04d80efec1760ab01ddd82ac13603bbf05d82ac077f60bd05d80eef417609b01dde82ec15603bf605f02e016e0b2053025af81700b7059029812c036f605c02dc1640a604b00dbdc16e09701bfb82dc14e037b7053825c06fee0b7053825efc16e09701bdf82dc14e097b105682a4123620af0548246c415e0ad054f782c415e08f,0xd1f0cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a370a0809d909aa097b094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf0579052304cd0477042103f203c3039403650336030702d80282022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x47803e3401b1600b89004c3801e1400b0107f83f41c3fe0f7077837e020ff07d837ffc1f60db05dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb06dc041f20e906cfc83dc1d20d9ff07b835c16ffe0f707382dfe41ee0d705bff83e41ee0b7ff07c83dc1affe0f907b839ffc1de0cf057f7839c19e0afff077839c19ffa0ed06682b7f41da0e5056fc83a41920a9e90728324153f20e907282a7a41ce0c9054c041c20dd06cff837c19e09fdf06b833c13ffe0df06b833ffc1c20df04ff0837c19e09fff070837c19f0107e83841bbfa0dd0668277f41ba0d5066f0837419a09dfd070837419bc20dd06a8277f41c20dd06af083741aa0cddd06d833413bf20d90648267841b20c904cec8354192099e106c8354133c20d906a8327e41b20d704cf083641ae099e10688334123a20cd0648247841a20cd064f0834419e091e1068833c193a20cf0668247841a20cf066e8833c19a0c9ee06f034019e0ca063023bb81a00cf065031811c04e,0xb770b620b4d0b380b230b0e0af90ac90a9a0a6a0a3b0a0c09dd09ae097f094f092008f108c2089308640835080607d707a80779074a071b06ec06bd068e065f062f060005d105a205730544051504e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (0x5a025002d60239c0472808ea807402bd00a8017a01900aec0275009d600f005d600d005ec01a00b9c02e0079c01e0078e009003ce009003d801e3002cc00b6005e005ed4757d846afe283138a044808207fc0fffa07dfb03dfb81dfbc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e5812f240938e047bf01fd880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b22011,0x5a305830570055d054a0529050a04eb04d904c704a70487046804480428040703e703d603c303b103a0039003780360034a0334031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 10 then (if page < 8 then (0xf5052d28256f412b7a0a5b304ad98296ec16e0b3e50548296a414a085ad05482975412a085d504e82567412a085d504c82566412a0859d04c82572c11a08bab046822e6c11a08bc7053821f1c12e087a704b821e5c112087c504a82162c10f1608587042f903a8157c81d40cbf40f2075f6073ee073ea073da06b015ed035812f4819c04f9c0cbec0b604bf605f02ddd02d812eb811c02fdc0b2057ea05d02af502c8156a804e880c40320150098048022fd01e8077d0168077d01d8077d01d80b7c80e4033e4072037e406e019ea015ea0259402bd407bc80579012fa039ea033cc04bd80dc0679405a025,0x75c07470732071d070806f306de06bc069a067806560634061205f005ce05ac058a056805460524050204e004be049c047a04650450043b041a03f903d803c403b0039c037b035a03390325030402e302c202a10280025f023e022a01d301b20192017201520131011000f000dc00c800b500a1008e007b00680054004100210000) else (if page < 9 then (0x31a17e6fc1746d315feaa02181080060025c416e07903a01c40dc05801f00dc06002f0154400e204d017808002200e0067702ec1600af053023b981ac0c8063821a5c06e01f00bc04600e9d01e807c03c01d80a80351e02780f804001f00d005b8a0cd064dc0100071034013c092030017ea833418a0ad054de01f00ec04001f00e805802800c8f017807c02000f806802d6004001840bc05c0280082000c205c02c014007802000e80500196003081780b80580280082e008003881b00d00500186f02f814009f04d025aa414009904b0250123cc0d6067031c10dea0e506afe83d41abfa0f5072fc83d41abf20f5072fd83bc1d7f60ed075fb83a41cfd20e5062fa83a41cbda0e9072f583979c1cbf60db04def835c12fb20d704bfb83641afb20d7063ef83641afba0d504afa83741abba0d5062ec835412bea0d906aec835418bba0d906aed835f6c1abae0d5e406a03301900c50227203301900c50420113f417a09dbd0568277f417a0bbbd05d8276f41760adf905c82a6e4152099b905b82a7d01780b80590290129ea095,0xc720c5a0c420c2a0beb0b530aef0aa60a6a0a2009c90972094f08eb08af084007e90792071506be0667061e05d50599057705550533051104ef04cd04ab0489046704450423040e03f903d703b503930371034f032d030b02e902c702a502830261023f022a0215020001b7016e014c012a010800e600c400a20080005e00150000) else (0x7101f40aa052827c135c40628116c0080030816009e049010007f901a80cc06282a41220898003e01c20dc06a03401900a004c6b02781300970437702f815e0aa053023b801bc0c005f027c13809a04c02580412e01f00dc06002f015003800f55001400600268033014009c04882381140880426e02f014009d04d0232aa0214014006bc03b01b807c03a0190064001e40ec07403081780b805801c0082e008003881b809e04d01800b7c01d00c005c02b81580a90530290061fa0d505e02e01640a404cf5638181c40de064017dc010007103701a009a0309b01bc0ce03e01c00dc064016eac70303881bc0c804f9701b807c030017808ff01f00f606a03301900b40229601c40ca03b01780b7d01d80e50648310153d58e0617007202000e206e028012406002ddd86afff077036c1a00cf066831809d0007f03d01d80dc03e01c00dc06402600b73831c1700b00548293801a00c005802781380910470230041ac0ce064031c10dfc0f807b83981ad0f03901a80cc0640117202d01580a8022009002800c0048781c80b405602a004a1e022009002800c00484808802400a00300125e07401e00e006402400a4b40e803c01c00c80480148881d007803801900900291903a00f00700320120053811bb41c0060db46af06b03500ac054d60687067013b961c0c1c8064e046d906d016b6c1abc1a8054d606870660133ab1cb41d406aaa808a0420028009a20cba0c802476b07c01e3880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65d,0x11bb1171114e10ea109410230fe70f9e0f210ebd0e8b0e1b0dd20da00d4b0cce0c6a0bed0b970b4b0af40a900a4409fa0998094e09050878086007fd0773072a06ad0671063505eb057c053204e8049e044703f003990342031002c402920260022e01fc01ca019801590127010200ec00d600c000aa008500600048003000180000))) else (if page < 12 then (if page < 11 then (0x8003f41e80ec06e02f3801800a104f02701315c09e048023c114086c40520250118088042f402e01520a60520223a01700b00548290111ec0ee074039c18c0a6ca055026811c08c045f803001620ae0560243601a00c90630310111d00d00648318188088dc06803341940c40467603701a00cd0650232000f907b03d01b00b8f907b03d01d00d805c7d03781b80db065026bfc1f40f6077037817d0007f83e81ec0ee05f7c03641ac0d40640263e01c00d906b0350191700a004c8258128088a501a80b404c025802af008003c81d80d0058ee05802bc1540a60477f037c1b40d6067027a5806c01800b405400ce806c03401920c40447403601a00c906302236017009904b0250111b00b8050026412c088d0050024411c08c0446802c01400910460223841bc0dc06c03401410007083781b00d00506402601200890430213601700a004c8250111800a104f0270130090e0060028413c09c0484001fe0f6077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0a004f826812c08ec6053025811c088043dc02c01520a60520223a01700b00548298149f00f007483981c80c8fc07803b41d40e40667602f015a0aa0520233301580900468228109980ac04e024011a08aea05d02b015608a8003f41f40ec06e55400f804401e0048e00ec03e01d00c8032f008003c81d00e206701bcb009a03c01800b4054024e282dc06fb00b8050026412c094e806ed03881bc0c802faa802f00f803c009c4059f1417603bf506e028013a08c,0x11b01166111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db00d670d1e0cd50c8b0c420bf90bb00b660b1c0ad30a8a0a4009f709ae0965091c08d3088a084107f707ae0765071c06d30689063f05f605ad0564051b04d20489044003f703ae0365031c02e002a30264021a01c3016c0149010000b40075005f003c0000) else (0xfc07c03d41c80d4e2033c09fc80b4056011007402a00a003580100071030817809a02000ec60092038010006402c0148c01840ae03701000640291801b8080032014008801e5807103600ec05e02d01267832414c096047022010ffe0cf05f027c1340960475f80fe07a03b01c40bc03eaf01f80be05a02b013803d6c03e01b40d406402600b210048014004001200600243809c02e00f003c01400687013803c010007802800d7c04001f40f407403600f25c06e01f00c005e02600758010006102f01700b00209601b007803001680a80492c01e00c005a02a01200325806c01e00c005a0240065300d805c028013408800ca601b00b805002681280191002800c002200e00600223c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01800bc0540260075c00e206e03601a00a0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a00223803c01000740340140064700b803c01000740340148e017007802000e80500191002800c00400110060022e014009d04c82581110007e83e81e80dc05df082f813e09a04b023bd01b80d806a8310129b80bc0500274134094dc05002741340940466002fc1740b6057027bf81800bf05d02d815dfc0c005f82e816c09ef007783a81cc0ce0574001c20de06e03401410007083781b80d80684600b002000c8058011c00c005082701300908083f01f00f00700302f014009d04d02501190107f03e01e00e00604041fc0fc07c03c0181fc0f007783a81cc0ae,0x14841448142513c3135f130812b1125a120311ad1157110010a910520ffb0fa40f4d0ef60e9f0e480df10d9a0d430cec0c950c3e0be70b900b390ae20a8b0a3409dd0986092f08d80881082a07d3077c072506ce0677062005c90572052904df0496044d040403bb0372032902e00297024d020301b90170012600dd009300490000)) else (if page < 13 then (0x35419a0bb050027c13b55005e01100780135783800c005a02b01536c19a0bb0500274133760a004e825011808bed46af011cb809e03e01d80c005e02d013702357804fb51c0e3c05e02780f804001f00b00463c05b02780f807602000f803b811abc0c205f02a013f841bc0dc0678324140099ff07083701b00d005070235781e40b405900cc780bc03e01d808003e01d00b7803001000740340140088038018008fd07083781b00d00505f805600b36d83800c18d016c036c680ae0176d907003680c005a8f01840ae03e01b808003e01ae046af02d01580a9c08d860d502d015b811abc1ae05a02a4600b00370100074032016fe07c03dc1cc0d98e00f004001d00d00640190007e83841bc0d80678336bf036018a0b8050026412800bbc02000f207403881240337004001c409e04d01780b63805c01e007c03a01900647009a03c01000740340148e017007801f00e80500197803f81e40e204901b806620049018008002200e0064bc09402a00d003801800b97811804c016007002000f1d02500a803400e006002e3a0440120050018008002c4409402a00d003801800b8f812805401a00700300171f023009802c00e004001fe41c20de06e0340141760b0056829012208b9601b0078030016808f841920bd05482801331c016808003a01a002dc02b41520a604882239419a0bc05682a8119ce0b805802a41480888003f41f40f906682ef9c1920b70548290111dc0be05782a815208eff07e83e419a0bbfd06a828013a09aea05702b015608aea05d02b815608ae605b02b814e086fe07d83a81b40bad404e026012a084,0x127a123111f211a6115d111410ef108b1066104e0fea0f860f3a0ee40e9b0e4f0deb0d700d270d020cdd0cb80c930c540bf00bb10b720b330adc0aa00a4909f2098c093508de0887083007d90782072b06d4067d062605cf0578052104ca0481043803ee03a5035b031202c90280023601ed01a40168012c00f000b40078003c0000) else (0x5001e00c004001d00d005002200e0065b01780b003e01b809804001f00c803a800f006002000e806802200e002c780ae04f01f008003e0190074780bc03e01d808003e01d0074001f40e805b01d808003a0149701c40d603e01d80c005e00e8003c81c40dc06501d80bc05bf40f2071037014009203000cc001840b004d01e0074028011fe07603881840b004f01f0083f81f80fb075037f6c17c0bc05d82c815403ab802000e206e036012408a030b802000fa071034013c06002dc680f605f02e016409601b6e02800f806002f013008002200e0045c00e206e03601a009e04901846007002000c8058022005e203e412355038803001780b403e01d00cc7007602d010007403200b9600ec06002d01200740172e03881ac07c03b01800bc04d2c03e81c407602f0168093ab1c0c0fa071036819a800e006002000c80580280110070023e01800bc054026010007c0340160075f80fe07a037015c09e03e01bde02b41540a90488232aa047007602d015808003a01a0036c02dc140099048821f1a02b815803b015f401e00e006403001680a80480140067100fe0570130080032014004710232030016809004001d00c8032e008003881b80ce0490180046aa04400a004901800b404001f008fc839419a0c9056e6832415a099042f0235781fc0be05400fe3406682ec05c02c014554088013c0920300100074023550032011005002758197438a04c0245f010007d03981b00798d01d80bb01700b0051550027b00c905c026412c085f906482c01520a404cef02ec16e09f04d026411d2c036013407803001680900231802c00e0040019009fc839c17c0bb05b825806dcf8ddbe00e406002d01640ac054024004bb01760b005682a8153760ad050027412808baa8049008802801355009e01100780123806102680f004001d00a0032000c205e028013407802000e8050019a807402e015804801400600276a35781a80cc064,0x1617159b151e14af144b13e71384132012bd125b11f81196115a110410a0103c0fe30f670f030eac0e890e230dcc0d750d110cba0c6e0bf20b770b130aca0a570a0e09cf095308ef087e081a07a7076b072f06e30697063105f205b30569051d050504bc0473041d03b9036f0319030102920249020001c10182011e00a1003f0000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x3701b40d0067033418808c0457102f011803c81d00d00490100064029c40ca04f01f00ec05e02d0074b807c03b01800bc05a0260077101f40bc0578268117ac0cba1c506ad5402780bc01e004ee07303781ac0d0067832819004ef907382f816e0b205480db5783f80e206f03200bf5783f80e206f032013fab1c0c1cc0e403301938807f038813405e02000f806802200ceac7030b803900fa07903881b80a0030aa81100420140092030010007402200e8003881b80d805001e00c005a0240065b82000fe06b01e00ec06e030017806a480f006002d01500900400110070032aa014009e03b0180074032011004fd028013406002000e805002200ee046af08c01840b403700e806402db807c03b01800bc05a0240070032000fa07a03a01b007c03b015006af016007c02000f806402c00e0044b023803001680a804001d00d0032e00f807803700f807403401900771025811c01800b404001d002f1010007f03881ac05e02d0125f025808003e81ac076030016d5407082a413209600e805400d7901800b405402000e80680192f01800b405402000e8068019d00d805b82a414009904400de2004f02480c003e019008cb00d8030016809003a0118e017007602000f80740191c01d808003a014008802ee007d03881b80d005001847009a03b010007403200b8e01f409a02d0100074029f20f505482981400990444600b005701b8080032014c005a02a01000740340058f01fc09e02f010007c0357803e81e40e205802480e3d01780b2054826410bc407c832415a0a904cec032416e0a004c821fe41920a90530290111fe0eb06783341760ad9600c005a02a00e8016dc1520a004e826410ff20e50548298111fa0e50668324153f20d5050026412dc20db05d8274133c0c047b00bc03e01d80c005a02000f807402c00c97047816e06e01b80c005e02000f806801dc40dc06c034014007803001680a80490007103701a009a03e01800bc04c00ef206e03380f806e03201800bc054016f403e01e00ec06002f015009803400ef403e01d80c005a02a010007403400c,0x17da177716f91697163315e915b71578150814b21466141a13ce135012d0125011d3115610da10670ff80f850f160ea60e370dc60d570cf30c8f0c2b0bc50b610afd0a9a0a4309ec0995093e08e70890083907e3078c073806e1068a064105f705ae0565051c04d20489044d041103d50399038102f8026d01f1017400f8007c0000) else (if page < 16 then (0x47009a03b01000740340199e04901f00dc04001f00d0064029c408003fc1fa0de06bfa83a01520a604c8217e81e40e206c02480c0032011e0607203501980c910028013406002d010004401d960ba04e026f8803f00fc60092037010007c0320148003f41e80eb06e02f2e008003c81c409e04901800be3c05e01b80bc04001f00c803be81e40e206102480e004001de202fc15fac0cba1c5072d5408880f807803701780b40540110057101bc09f04d025811dfc0f907a8300023c405f827f880ff05ff030bc03f01f00f00390124033fe0fc07d03e01ec0e006f033c1800be8003fc1f20f406c02dee8026003174013c01eba009c00e7f03f01f20c0008dd02d3808aec13e09b0430213641aa0bc05c02c8149fc0f0077833815d7401380980108046000fa07902b80dc04001900a5c010007103701940a00308003c81d80e206e032814007003088013c09a030010007402200ebc03e01c008003e01900b005001c0088003f41e80cd05682763c05e01f008003e013e046af02f815009e01f8f00f804001f009803bf01e00ed07382b358197438a0cc0644001c20de06e032418a0a09b02d80ec03e01b809802dac0cba1c5032eb032e87140e2051027eb032e87142e011004001c40dc050017808003a0110074400a003000e804401c008fe079038812406e02000c8050023ac0cba1c5002fd02f81760aa04d00eb58197438a085d106683141780b00568293341960c505e02c015a0a4c906282e01600a905302923805c010007403400cd6065d0e28156000e106e03601920a0048c600b003801000640280078003f41f40ec0708337c01c00c005a02a010006402c011002c600f205501b808003e019,0x1363130c129d1253120a11a81169110510d610b3105c10120fae0f4a0ee80ec50e930e130dc90d8d0d6a0d470ce10c640c1a0bf50bd00bab0b6f0b4a0b0e0ac50a890a4a09e70990092008bc084007f607ac0760071606da069b064405ed05bb056f04bb046403f503c3037a034802f2029c024601fc01ca0173011c00d200570000) else (0x73f07f03e00fc078e203d815e0a904b7101fa0db055027e000e106f03601a009deac7032aa04b80dc06401f00ec06002f00700125c072037019007c03701800bc05a01200700123c05e01b808003e01a0076002dc13c09c04c825812809004476b0e203f81f8020e200fc05f74005a025009002800d6c05e01f00e006e026010007c0273a05d00f80760320168068017d00d8068033c1920a90450213a01b00cf0668324188088ba009e0480184043fe0fd07083781a00cd0506e03341780a004f8274117ac0cba1c506782c0140099048c001fa0eb06d8337e41ec0e506c0314171fa0fa072837019a0bce283ac1b60bc05d82c815409ade06b828013e09c0470228109d60db05f02ec11603a8003e81d00d804d0100074028011cf066828012208c0440213ec1be0d606a5d004c00dc0440170050012bf00dc0320170050012e80270130061010d7827c11e084ad048823410d3e09104782133c13e08f0424001fe0fd07a833c17c0b7c905482281139a0ad046821b4019a0a9050024411c08ccf048823c1095f8aaa012cf057823c109140860426502fc1760ad04f823811808bbc050027412808f045f5638185c010007d038819009e0490185e0100079033816004ff40f407103601840bc0500100076f012407603700f807403378092037017808003e01900a003b6014006002d015004401c00c00458010006102f01600a001d8003081780b605001d808003a014e907383781a00cf065013b88136034819c07c03800b4b80e203e01780a804c00ed5e0e003501980c80608003f41f20eb06e02f25c03e01800bc04600eed46af03901c40da066016fe83e41760b805902901297e04001fc0f407902780f806f6003e81840bc0580248080023bc0b7050027c13408e,0x142f13f013b31376132c129211fa11a3113310f410d1108510150fb10f4e0ef80eb90e630e0d0da70d6a0d210cd80c740c110bc80b580b020ad30a7a0a2e09ef09c009910962093308dc08ad087e082807f907d407a50783072006d70657060d059e054904da046b041403a4034e02f702a00254020a01c00167011100ad00490000))) else (if page < 19 then (if page < 18 then (0x4400a0030016808003a0110045d004f026006e017e0465d0e281680ad4007c03001780a804c0200088038019ce0be05c02dc16409601b5e010007f03c815406e019cbc0c004f0260120021e506282f01700b204a5c00f20710370184092030b001840bc05c0280124040019a003e018008003e01a00b004401c008e2839c1ac0c705c02dc1640980435e02c00f807002000f806803201600a71419a09f04880c7a01600a90530223e41ec0f40740360153d80b005682a811974023009c04c00e004001600476a3a09abf2e87141c006a03301832e87141f007103501a40cc04cd406782ec16e0a004f8213f41a00cd06502b413bd58e066b032e87142e008003881b809e030016e3405d02b00dc03e01d80c806002f00d003a740ee07603ac1940ba01f00f007603700d55402800f007003000f80740320110025d00f807603001680a804001d00d0032f011805b82000f205801b8094040019dc05001f00ec05e02d010007402200ec6855405b0264112084017809c009e40ce04f02480f806e030017803afc08003f81c40ae04f01f00de7813407c03b00f8074032016aa812c03600ec06002d006001a800ec06001d00c804401c00ba00300168074034019008803be01e008003e01d009803801955038812e04281b806002f0075001e00c003e01d00a0044017bc0db066827c13a0990470213f813c06002f015008003e01ae406002d015008003a01a00647c06002d015008003a01a0067501800b405402000e80680197004001c40ce04f02480c2f816e0b2054826410e0368e01f40c202000e80680290007f83f41c80d406782faf008003f81e40b005501bc001fa0ec06e028013a08cde06782ec16e0a004f82133c19a0a0048822c111abc1c007902d0164033fe0fd075833c19a0aadb066828013a099045c600ae04900f8064023abc1f8071036819805bc20dc06c033c13e091cd05d82c015a0a4045f101ec0b8054827c10f9e0c905782a412c0878e01840b603b00e80678812e038819c05e02d,0x1703169f1660162115a5154f14f814ac1463140c13a8132c12bb123f120211c6117d114110db10b6106a10040fae0f650ecb0e3e0db30d330cb60c380bbc0b490ada0a760a1409ae094c08ea0889082307c1075e06fc069b063705d5057e052804d1047a042303cc0376032d02e10298024f020501b90170012700dd0094004a0000) else (0xfd076839815bc407c83a81c80be054825b9019e0be05782a814c084e406782f815e0aa053027f819740aaa06a0330192e8071013a01e0084001c20cd05d8274123c20dd06b03375819a0bb0500274123c20d605d828013a08ce2027c13a091e2038413e09df906d0364133abc0e406a033019004400a0030013fc1c20df06a4001f20e106f034019a0a0ff07c03bc1d20e40646a033c17c0a004f826811dc80de068033c1940c60578213841be0d404ff0837c1a80cfea07202dc1520a7ed073033415bd5c0e5fe0df06a033ffc1be0d404fc001f20f60750360153fe0ef072033f8a0e606682bc156086ef072033c15fbe0d4067827f681ac0d4ea0730392aa04b00d803b01800b4022005a003c018008003a01a00b804400bf20ea07482a788033cd0648290132091042f101fe0fd07a833c15bc407b02f8152096043fe83e81e80ec07082f3880ff067828013e0849700f806002f011807c023c409d01740b603e0157602f81760b205682a814808b01d71007b8d038802e01600a3880af05682a7e41ca0bc05c02c815a094e202b4152091e202c015e0a98f00f807602000f807402c00eba009c04c014007001600880380180089701b809e03701800bc054011e20274132091e0607d03d81980c803be204b80dc03001780b404dfe0fd07a03b01b80bc05dff835019e0b7050027c1097004001e40e206e02781240617003c81c40dc04f02680c005b2e037013c07c03001780a8023bc0cf05f02dc13e09a0450212e802f814009604700ec03a01b,0x11881159110210ac1056100a0fcb0f810f520f090ec00e900e600e310dbe0d8f0d380cef0c990c360c070bd80b9c0b6d0b550b260af70aad0a7e0a340a0509d609b40992092c08bd088e0878082f07e5079b0752070806b1066705f705e105a20572051c04ec04bc045803d80374034402f802a1024b01f50191012d00c900660000)) else (if page < 20 then (0xe406a033c19a0cb05f02dc108036dc055828013a094045c700b803c01000740271802b811c07002000c8053ab1abc0e7c4016804c023abc38808003f819007003001780a8027c08dda5d00e200840232c03600ec06002f0168033ab1c0c2f00ff07b839016e08003c81c40cc038f807b83641a80c804c4001fa0dc068833418a0a004edd00e204b823c030017809804001f0088013811abc1c005f02a007f5784781c005402780f807602000f807401d55008a01700500263c05e010007c02600eba0555003ea033c17c0a004f8268109ac0cba1c506782f814009f04ec6006e02000f8064028008e106f03701b00c904f8246e807101f20e10606340e202b012202b0147e83d01d80e807303701b00d505d82e0165550047c40bc04601000790308094040019d806482e013209604a021efc07102200af028008002200e00671015e0a9048dd008e027813804d01d80800290007e83d01e00e406e03301780ac8e00f004001d0098032000ff07e83b81bc0be05ddd004f02700b601bf807003501900b80500264128088e406a034419e0c50488213901c20d4068833c18a084e201c406202fe204b823c07b01800bc04001f00747807c02f010007c026011e204b806002f011803b579740aaa0e003c816403355023c03e01d808003e016008802c0098409203801800640280110075d009701c80dc06402780f806e03001780b4024004a703380dc05b027811803600eaa804f00f803c009c509d00f807803b01900a80350007f83d81c20d606a02f8177c407f83f41f30007e83e41be0d405e02e3880c004f82641230007e83841a80cf0648314141fa0f907202bc15a0a9d406782f814009f04c8213fc1f40f6072035019e0bee2027c13a099e2038413e099c005f02dc14009f04cff83e41c80e106a033c17dc40708274133a80cf05f02dc14009f0424001fe0f906a033c1760af,0x1588151814cf1485142e140913d91359130d12b6121c11d3116f10e2109610090fca0f800f5b0f050e9f0e480df20db30d670cdd0cc50c540bfe0b8b0b5b0af50a840a3a09e309a4093408de0888085807e70790074606ed066d060b0564050004c1045d03f903c90372033502d10288023201dc01ac017c013300dd00ad00570000) else (0x2bf00dc03e0170050012e807101c205500ae002e015c0ac05482981480900445d00e203d817c0a604f005f880ff06782bc15209f04b7101fe0fd07082b6dc14009904a024410fc4070030013c09103c0087841aa0b7050026412dc20ad04f0260122021e282b4122021ba009e04e01840430007083781a00cd0500266e80278138098010ce817406d03580f807803b0195d008c027813809802c00df3c15e0a90500264123fe0fc07d03c01dc0e006f030017c0b7de05b828013e09d047022ee007903881b80d80500184e0110078024010007802800c004cbc1c4060018404201dbf012c054829407602f008802f941aa0bc05c02c815a094e204001fe0e4067827eaa071025c11c037013c06002f01000740239e0c906002f81760b705782b014c0990480213e01ee0f00748390191c408e008003e01d00a0032e8155023009c04c00e0040016008802b880ff07c83781aa0cf06482e3fc1c80d4068033c19208e0277101fe0f906b827c133ac0cba0ff07b035c1320960270123b01800b405402000f807400b7e04001fc0f207103080dc05e01fe2018404201fba01c40708240043abc38813a03f81580a802300ef603841b80cf066832411e085ff07203781b20d4068033c1980c5050027012208ece057024011e0858003e41e80e7070033c18e0c5d5e5d02aa83800c10007c83901c20d406783141400848003841a80cf0648280133dac1f80f804081c6000fd070837819e099048f6b0e203d01c207e03e5d008802781380900278134060020cf06482dc14c099047021e580ee072032417c0bb05b82bc15208e01e00c005a00ce4070835019e0cd057821009dda8d5e55409701b80c803e01800bc05a00e0027703901c20d4067833411c04e8c00e004001900a003c00fcc0c8063825efc044015809c04801400600200046f03581a00cf065032011c0860274001fe0ee07203781a80be05bc001fe0ee07203781a80be05ddd004e02600a003801800b40400160088023579740afc55503501980c94e037017809e04a024811401c009,0x1772172616e71677161e15c7158a154114ea14a11458142813e91392135312ef1296124d11d0117a112310b4106810020fac0f620ed50e3e0df50d9e0d1e0cba0c570c0d0b9a0b390ac80a980a5909f3099008ec08b0084c080d079c0745070606af066305f0059a04e8048503eb038803310302028f021f01bb015700ca00710000)))) else (if page < 24 then (if page < 22 then (0x1c407703781a80d0067833411c084ba011e04f027013005e01f00ec06e020ba011e04f026007c037010006801d700ad054825c12208d0444001f00e106f03581a80d00668320131ac0cba1c506782c015a09104401325c04f01f00c005e023cba1c507f01e40ee05a01bf141c20d006002dc15c0ac04f827013209104255408f017809e03e01b808003e00a0025540e282f81760b7056821003e01d00d80132e87141fc05f027807ee815540e7dac3880e1068028013e07e03e7101c20cf04f8247880ff07e83841a00a004feb034383f41f40e505e01840ba01d9d01ac0b603e01e00ec05e01a8c01e40c203700f8074033c507083341800b605882b813e099048e8833418a0b005782b411700070835019e0cd04c8247fc1c80cf05d82c015e084d860fe070017c09e01fe406a033c18a0af0548280123dac1c20de06802800f8078d6065d0e285c01f80f804001c40dc04f0187f83f41c80e106a033c17ddc0d4068033c18a0be050027c123c80d406783141600a905002463c05e02780f805e02000f806b58197438a0cf06602c01520910466af070017c0a804f00fc780c204f01f00bc04001f00d6af08f03800a804f01f00ec05e02000f8076000ff072035019e0bb04fe5d2e807141c006002780bc01f974ba01c508f02700bc03e010007c03200ecba5540e284b81c006e032018007c03001780b401d97438a0e002f813c03fd80c005a024010007403200bc505d82dc15a0a9048e5d2aa071423c08a02780f804001f00e8028009974aa81c509701b807c03701800bc05a00e9b02d807c03801b808c02d0007f83901a80cf05d82df58197438a0f905b82a414009d04ce202a413a091042f083241520a004c825358197438a0fe07e03e01e00e106f030014009dd6065d0e284001c20de0678280133f20c90548280132094eac70331a155025c0b605701b80c803e0180038009a00a9050024411c08ce203841a80a004f823b841aa0d0067033418808c0454001f20d7063828013e099cba1c50b803c01c00c804001a80c004f0187101a80cf050027c123520a004f8264128087e0617c07e02000f206c033019007803be0617c07e02000f207203601980c803bba01c406002440440170050013b5871026c0fe07c00f804c016,0x19c9195818d81865180f1791171e16d4167b15e3156314d6148a146513ff13c2136b12f81294123d11bf1169111210bc1070100d0fb40f270ed10e610dfe0d9a0d270cdb0c770bea0b930b2d0aa009f909ad094c0903086907dc0785072e06bb067f0636059c052904e0043903f003a6034302ec025f021501cc014c00cc00660000) else (if page < 23 then (0x23004901b807c03a019e506482dc1520a6048f6033c19a0c4048822fb587101c20cf03f01f23804d01d807c03a019ff06782bc1540a604ff2832416e0a905302236013e0990488228109f80f806002040e2061e2035c19e0af04f826a3803b00f8074022005b705802a4148091043db82c015a0a904882373c19a0b00548280123c408f007c03a011003ec02a414009904a0247e41ae0a004f82641298d03880fc05480b80595e0ad054826410fc407f83f41ca0e1ba01c40708084023dac3880810388187a015a0a904c8247f01800ac04e00f6380610268074034011ed46af0bf02000fe06402a013c07c03bd805b8264128088043f6a35797402200e002480c005a02000f8046aa04780bc03e015809c04001f00700132e871423c0e002780f805e02000f806b880f407282f0152094ed465d0e285c01f80f8078020009e0308f015c09e03e01b808003e011d6065d0e285f02f011c08c02000fa07901e008003a019ba05550960470078030016808003a011fe07c83001760b7052025002355023c07f02780f806e02000f80740220048003c81c40dc04f02480e006002000c8050023c507f83f41dc0e106f02f816f7004001e40e2067028013c061dac3880e103c0083f419a0ad05502a4119ac0d0e1c408e03fc1fa0e106f02f807602000e8064023dac3880ff07e838419fc407e83ec1bc0d406782bc13e03bf006002000e80680320110070017fc19e0b704f8268132084d6065d0e284001fe0fd06782bc13fac0cba1c506782f81600af056f0235784780a804f01f00ec04001f00e803b3c18a0b705782b41520999701c409e03e01800bc04c00ee203fc1fa0ea070032415a0a904e0267880ff06a029813e09904776a35784b00e4071035019807803001680325807103580ec06002d0067f833c17c0af055029810955022007102480c005e02000e8044015abcba05550e204d82380e103c8168078038010007c03a00ce2035019e09f04d0264109740aaa005aa811e08e00f8076037010007c03a0110055d02aa802e000fd07083541a00bc05c02c81480a0,0x17c6177c173316ea169e1654160b15c21579153014e6149c1453140a13c11377132e12e51299125d122011e111a21166112a10e0106010170f8a0f0a0e8a0e400dc00d5c0ca80c280bc50b380aa10a3d09d9099a0951089d085107e00772071c06a9064305b6056004fc047e0427039a034302ed026d01ac0155013000a3007e0000) else (0xb602780ec070037013008003e01d00b75638185c010007103301900a002f016c001e40c205002680f004001d00c8033811abc38807d03c815805401f00e80677013c07c03b01800bc05a02000e802ffc1f20ee07203781760b705480da000fd07c83901a80cd05b82a4133c507f834019e0cd05d82dc13208ee203fc1c80e1068033c19208e0426b032e87141c20cf06402741320868003881b809e04d01800b404801dcba5d00e2816803e01900b8028009fe0ee06f03401940c605f827c109c80cf06582e81600af05602a4109ac0cba1c5070833c13e09d04c8212e014009a03b01800bc03e01d008fa03700f807603001780b404c01ae281f40dc06b01d80dc06002f0075540a401a00b004f0248044014004e7e1c407f03f01800780100047b587101fe0fd07803841bc0beff07203501a00cf066823809d740aaa1c409600c005a01d008ff839c1c80d4067831c1760b7a0030016808c04001d008803b2e87141a80cf04881c40de02fd6065d0e2833c16009104602232e974038a09c00f806c0320178003c81d80e206e03081240613a05d00f007603701780b403500071037013405a020008803bfc1ee0e405d82dc15e08e01bf1010007f030815c03a019008df00fa079038818407802d00eff839c1c80db06a033c1760b7ea07083341920b705682a4111b00d0066827c1320910440212e007903881b80d804f02680c3c81c40dc06102f0124060020da06a033c13e09d04c8218109b80a003e01780b4040011005fe83e41c20de06802ec16f8d01a80af050027c10e036d6065d080038419e09f04cfe83341920ad05482301119e0c505b82bc15a0a9048c600f20490100064028011e106b833c18a0bb04f8267880b8054828013a099042f2033c17c0af05482441090007f83b81bc0d405d82df641ae0be05b82c8132036ee05d82dc1600af0470212000ff07703901bc0bb05bcb00e204d01e00b4048011ba05540e2026003e01d008c7007802d00e8068032011e2835c17c0b805b82c814d2c035813407603001680463c07f02780ec03e01d008f5032416e0a905302901110007c83a01920a004c82478807f02d80a804001f00cf101c0080038818005e01f,0x1908188b180b178e170e1692162215b1154014cf145c13ec137913091299122611b7114810d710640ffe0f980f350ecf0e6c0e0a0da40d3e0cd80c750c110bae0b4b0ae70a830a2009bd095a08f60894083107cf0779072006c70671061b05c4056e051704c1046a041403be0367031002b70260020901b2015b010500ae00570000))) else (if page < 26 then (if page < 25 then (0x2e8155038805002780e006001d00c8044009c407e83ac13e086042702357871010006102f01500a002000e8064029c406782b414009f04ef030b801fc0f2072038814006002daa811f0388134076030016808002355009a02d006801b880fe07c03901c00c004e02000619783880c004e0084023abc38817e0bc038010007f03c81c40c806002cdd00e2030013e018008702357974038808003f81e40e206101800bc05a02000f8076aa071025811c01800b404001d007801b8118d03880c004f82000fe079038818406002d01000771a07101fc0c004001f80f207103080c005e02d01000778811d037016006002f016808003a019e046af2aa0710238079030815006002f016808003a019e201e40e206501780b402955003a011006801b1a04bc07603001780b404001d008801b3c19a0aa04f826811808b0426af097838010007f03c813c06e02f00cea832416e0a904f8267f81c00d506002780be01fe203f81f00e006002000bc04901800b404001d00c8046fc07101e80d505e02e010a0300178074032011e203d01780a904a0217e41dc0cf05782b415209d0427101fa0f9054827410bc407f83e41c80de0678327880ff07c835415c09f04cf101fe0fb077835019e0c904cfe835419a0c904cf602f015e0ad0520232000ff07d03d81e00e505f02bb880fd07c83941a80af054827358197438a17004001e40e206b02780c3b81bc0d0067832815c09e048022809d7e038a0fd06782bc05802800c76a32e87142e008003881900a004f01800b7880f907a039019e0bc05782a4133fe0f807b03c01dc0e407003781800be05d82deaa04b022007102801340760300168080023c407f833c1620af055827c135c4072038419e0c9057829813e04efd07582f81760b2055026b5819741c20ad0548274133fe0cf06282ec14009f04ef101c20cf066832415a0a904fcb80e204f01b80c005e02a008dd00e2027403c018e203fc1f80f007203801a80cf06002a7b51abcba011e04f02600a804f01f00800220048003fc1c80d406782ec15fc0c1c808003f81c80e206402f014009e03e01780478187102fc17809702000fe07903880f807002fafc5540e2014007003000e80640280110070012fc12e05d82dc10007f03700ec06e030017803aaa01d007803b01c00dc04801d00d0064023a80cf06382d814009f04e826011c084d6065d0e285c0100079038813c05e02de046af0b002000c2050027808003a019ba0161028013c08a030016808003a011e0617e04001fc0dc06402f00f8076037,0x1cea1c5d1c131b791b2f1abc1a491a0a1999194d18b3186717a61726167215be1540148c143513f6137613131293124a11f4114210a8105e0ffb0fb10f5a0f030e9f0e630e1a0db60d520cd20c550bef0b620af10a5a09cd096908f808a2084907f3078f072b06ec066e05d4057d04d6043c03a2030a027d02000180010000800000) else (0x7083781760b704f8244109dac1fc0fc060020402374038a10007203841a809e04882100430007e83841bc0d004e82463806102680ec05a02000f8077880f4056826410bc407f02a413e091047021ee8071023c09102f00bc04001f0075f82aa82b013809002800f00600200088022000fd06d82ec14009d8003fc1f20ee072035019e0befe06002d813c03f017f141fe0ee07203801a80d006602f81760b704e026411c084ee06b834019e0ca05c02801320940477c035019e0c005b828013e08404001e00c805402780c005e0048003fc1ec0ee06f030016c0ae04f634057027807e037e046af2e8047813c09c02b015009e037010003b581974ba05540e2844013c09c04800c004001d008c001fa0e106f03701a0099cbc0c005d02d807e01fba009c04c013c07e03c01c00c005a02000f80440118d017c0bb05b82bc13208701b77039019e0b705802bc154084e283e01c00d406682ec1520a004e8264109c507f83501a00cd05f02ec16e0a904c8210074036ed455506065e06002400215541f80c003e70033417c0b805702700c001fe006682f817009c03000bc03fc506765e31a83032e03038a04ecbc0c005d00ebe0180078011f003000c0023e006001cc0c1f80e006001f00c1fc0e006001f80c1f00e006001e00c1f00c003c01cfe0180078009ff03e018007e03c70235787100f206100f80740331c01d80b404001f00e801788080030816c0b003e015008003a019e204d80f205701f00980337e0aa81c406002a406002f016808003a019008803b880ff07203501920bc055028413e0990427101fc0e40700300101c407003000e2060018e7833417c0bb050027c13bc407e833c14009f04ef101fc0e40700300100011e203f81c80e00600200061c407e83e41c00c0057027c13a08003f81800a004f0180023880fd07c83d01c80e0060027c0c0051fd06b035019e0cd05d827f880fd07c835419a0c9056d54088014009e03001680800320110067101f20f4078039019e0c005782b014009f008f101fc0c004f02700fc06101800bc05a020,0x179b174516f91679162215be1581152a14b7142a13e0137c1333127411f7112c10bb107c0fe20f3b0ee40e980df10d8b0d280c9d0bf80bd30ba10b6f0b0c0aa90a930a6e0a560a400a0e09df09b009810945090908cd089e086f083307cd077606f806a105fa056f052504db0485043b03e4038d02ce025001fa01a30123008b0000)) else (if page < 27 then (0x174013009003080872f030013809003080872f030015c09003880c72418a0b805b02b41520a004f0264129d58e0617004001f40e20500278124061d58e0617105d82000fa07102780ec06e0300178047880ff07c839015c0ad04f8267880ff07e839019e0cd056f101fe0e405682ac132084be02000fa07903881ac077d58e0612e038819007603701800bc03e011e2039415a099046022010bdc0e406f034019e0c906282dc1600ad0548238109c507e03e01c80e106a030016e09f04c8213880e1067828013e084fc07c03901a80bb05b82b415209c04c0212bc15a0a904e822fd01760b705682a4129dc0e406f03501a00cf06282c015e0ad05482641099783880e1060027813002c0108042000fd07a03ac1cc0bc05802b4149978aa811e08003fc1c80d406783000bc04f01f008003e01d0070013b819e0be05782b4152084ba01c408f027813809801f008001db80bc0500274122085cbc12e06002fc13e090038813c06c030016e5e09703001740ae04801c409e03e01800b7681920a905002641298009e048013c01e004c0048013c03e00f0027f83f41f20e406a030016c099cb06282b013808d04265e06002e816c04f00f8074033fe0f9070835019e0bb057e5e06002e809e03700f807403397838a0ff07203841a80c005802bc15209100f80778a11006002b80a003001000440198d01c80cf05f024410802e01476b32f07141fa0e4070835018009104200fc05197838a0e4070830012208403f80fc0510107c8384180011e202000f206102a814003a019e202000fe079038816c05e02a00ef101fe0fa077033c15e0a904ff101fe0f9067830015e09f0487101fa0f9072833415e0a90485c010007903881b009a0490187f833c17c0bb04f8258117e20c0e50668264122085ba01c408e030012206102d015805a02000f807402e00ae106b835017c0b704f8268123f409a04901d80c005e01f00e8047941920b7054829813355038811c04f826c10802000e8050023c407283541780a904cfe038018009803e008402374038810007f83b81a801efe07e0380180090040e5e0e2030013c09c04800bc05b74038811e070827813005e01f007003400e8003841bc0d50680282000fd06a82ec13a09101df1005e01f00e8064022008,0x19e519a6195a190e18911811176a170616af165816011574151d147913ee13a4131a12de129511f1117e110d10320fdc0f690f200e930e060dbd0d740d2b0cc80c7f0c190bc30b5d0ab60a4509df094508c50888082407b3074f06eb0687062305cd05b8057c04c8046503f603ad032d02e3028d023401eb018500f800ae00570000) else (0xdda6b03579a1cc685f82e807101800a904f8244100071030012406e02100e8067880f807003781aa0cf060028013e08e0428200061c4070830014009f048821010007100ee002781380800388087e01c80cf064030016e0ac050026412208e04380c3e01e00e906f036c1a00cf0668320132091042813be0180080038813c09203e01780b405401fe203fc1c20cf06682a41400990488213841aa0a905002641238007102400875785c41c007903701900c005e02c015c0a004f026811802c00ee203e01c00d4060028013e09d04081c7880ff07c835019c0bc054828013e09a0487101fe0f807003501800a004f82778187101c00c0050027c13a09004001e40e206002780b0033aa0bc05b82c815a0a905002741350007f83f41e80c005d81e40e206e02780c005a02a00ef0030017c0b804e01e40e206002780f805e02d015007ffc1c20dd06803341920c405f02dc1640b1054827c111f00e4070035019e0cc065032418a0c0050027012208e04081c7001510007d03c813405a02000e80535783800e206d033018005bc403e81e40c202000e8067880ff072038415e09f0477f03f01f00c004081c7880ff072037815e08eaa81c407f03e01c00c004c02000f00710100074023c408003fc1c80e1067ff03f018008103880478a0ff072030015e09f04081c7f81f80e006002040e35541fc0e006002040e3c507f03e41c00c0056826410202100fd5507e0380180081038d5507c0380180081038fe03e01c00c004081c7b587101fc0e104081c4041fc0f80700300102071e203f81f80f806002040e2020e203fc1f00e4067830015a081038f141fc0e0060017ee8035019e0be04f8210042011e046af04001fc0dc05402780c005e026010007c01d9e0c9053025812208e043f1418009c038817807c030017809804001f00cc001c40c205e028013c09a04501e00c005e02000e8067ac19a0bb0568290119800ad04c82140e2051008ea83241480910460217880ff07203781a00cf06482f011e08b0276b10607f83f41f20e406a033c18a0a904eff83f41f20e406a033c180099,0x17f016ee164915cb158214de143a13b0133212e912ba11ec116e10e310720fb10f410e8f0dde0d2d0c620c4d0bea0b910b3a0ae30a9a0a5009a9095f091608b20869081d079f0753070706be0665061c05b80547050a04a403fd03a7030f025e021501bf017600eb00d300630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1782 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8660 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000180000000008000000000000000000010000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000002008002000100020001000002000080000222000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8661 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8661 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8661 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8661 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8661 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8661 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8661 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8661 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8661 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8661 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8661 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8661 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8661 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8661 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8661 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8661 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8661 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8661 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8661 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8661 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8661 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8661 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8661 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8661 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8661 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8661 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8661 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 54, refAt (1728+i.val)<8661 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1782) : refAt i<8661 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8661, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1782) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8661, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1782
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125824180496197e0125823f8049608fa01258034804961992012583df804961bca012586f58049619820125865e804960eea012584a1804960f2a012583f08049606a2012586e180496136a012580928148e063a052380478148e1af60523832d8148e128a0d5a8092c3614024b04870092c120c024b0de50092c37ac024b03510092c3304024b0cbd0092c1dd4024b0dd90092c0c8c024b07a90092c32fc024b047f0092c11f4024b00690092c3324024b07bf0092c1e54024b0d970092c2ea4024b0d2f0092c08ec024b0cb90092c1f84024b09b50092c0c7c024b09430092c32ec024b07a10092c1e8c024b078b0092c0c3c024b0d1f0092c1204024b04850092c04940a47065b0291c0b840a4706550291c08f40a4702430291c195c0a47076b0291c160c0a47065d0291c0cbc0a4702950291c25040a4703310291c0f640a4701870291c05c40a4704090291c12540a470b4d065341026025e040985788154a07b30cbb01ecc242407b30495061840b861b0a02e1865e80b86197602e183d080b860f4602e1824380b86090602e1818d80b86059a02e180aa8352a04770cbd011dc361404770ba9011dc347c0477023b0170c2e8405c30c8902c140b36197602cd83f480b36092a0c308159c32f405670d850159c1e8c0567078b0159c1e64056707950159c1dd405670cc10159c32ec056704870159c120c0567050d0159c338c05670d4d0159c0554180d012586f5804961982012586c280496197a012583ca804960fc2012583ba8049606a2012584da80496090e0125824180496197e0125823f8049608fa01258034804961992012583df804961bca012584a1804961b860125809280ace0caa02b3810180ace128a0d5a8092c370c024b03ed0092c3614024b04870092c120c024b00690092c3324024b0de50092c37ac024b0cc10092c32f4024b0cbf0092c11fc024b047d0092c1efc024b0ba90092c34bc024b07950092c1f84024b07750092c0d44024b09b50092c101c024b0d970092c20ec024b09430092c3764024b03230092c1ea4024b07cb0092c0c3c024b0d1f0092c0c6c024b01250159c0acc059b082b0166c2144059b01910166c070c059b09410166c14ac059b025d0166c0774059b05970166c2524059b0be70166c095c059b03d90166c148c0aed02b386c280ace090e02b3824180ace197e02b3832b80ace197602b380a480ace005602b3818d80ace198202b3865e80ace0f2a02b383f080ace0eea02b381a880ace136a02b3823f80ace08fa02b386cb80ace063e02b3841d80ace128602b386ec80ace064602b383d480ace0f4202b383d180ace061e02b3824080ace090a02b3817d80ace035602b3813080ace105202b3865c80ace0b2e02b3842f80ace159602b380a580ace02aa02b383ce80ace101602b3858c80ace0de602b3834580ace0f8e02b3803380ace08f60a028092c37ac024b0cbb0092c0524024b0d850092c121c024b04830092c01a4024b0cc90092c00ac024b0de50092c3304024b0cbd0092c32fc024b047f0092c11f4024b07bf0092c2ea4024b0d2f0092c1e54024b07e10092c1dd4024b03510092c26d4024b0d970092c0c7c024b083b0092c250c024b0dd90092c0c8c024b07a90092c1e8c024b078b0092c1e64024b030f0092c1204024b04850092c2354024b08010092c338c024b0d650092c32e4024b07f10092c1fa4024b02b30092c1974024b02cd0092c0554024b01710092c0cbc024b05670092c202c024b09050092c2c64024b06f30092c06ac024b07c70092c01cc024b08230092c11ec024b0a03024c401a61b0a0069865e801a61bb200698191801a61bd6006983d4801a61976006983d0801a60f46006983cc801a60f2a006983ba801a60fc200698660801a606a2006986f2801a6090e00698241801a6197e0069823f801a608fa006983e5801a6061e006986e1801a6090200698242801a6099200698535801a6158a00698567801a611ca0069832d801a603420069832a801a6112e006985e6801a611160069856c801a601ae00698421801a6145200698254801a619660069855b801a60932006984a8801a600d600698468801a602aa00698559801a60b8a0069818f801a600d2012584c18195a01af0d85006bc32f401af0795006bc330401af0dc3006bc1dd401af07e1006bc0d4401af0ac5006bc068401af0897006bc20ac01af0487006bc120c01af0cbf006bc11fc01af065b006bc0e8401af0acf006bc195401af08e5006bc26dc01af083b006bc250c01af0cbb006bc11f401af0bb7006bc264401af0a89006bc070c01af032f006bc0c7c01af03fd006bc0fdc01af052b006bc0c2401af01dd006bc32e401af0215006bc195c01af0383006bc2f1401af08cf006bc049401af0ab7006bc035c1031021586e18085608120215868f808560a1a021580f780856042a02e181708137a15b3030f056cc376415b30323056cc379415b30deb056cc29ac15b3088b056cc361415b30cbd056cc1e5415b30cc1056cc1dd415b30943056cc20ec15b307a9056cc370c15b307e1056cc0d4415b30ac5056cc068415b30897056cc214415b309b7056cc2a5415b302fd056cc121c15b30483056cc32fc15b3047f056cc11f415b307cb056cc196c15b303a1056cc2b3c15b30655056cc239415b30799056cc32ec15b30481056cc121415b30559056cc2dc415b307cf056cc210c15b30a29056cc32b415b30499056cc301c15b3006b056cc054c15b30171056cc175c15b30393031f4222e1b0a088b865e8222e0f2a088b86608222e0eea088b84a18222e1076088b83d48222e1b86088b83f08222e06a2088b85628222e0342088b844b8222e10a2088b84db8222e152a088b81388222e159e088b83118222e11160ad982ad82b6615de0ad886f5c37941bd70d8506f5c121c1bd7048306f5c32fc1bd7047f06f5c11f41bd707cb06f5c37641bd70dc306f5c32f41bd7048106f5c12141bd704c906f5c12341bd70c6f06f5c29541bd70c6b06f5c37ac1991) (ReplayFast.packedGroup 3 0x7f183d081fc6069e07f1819181fc61a3e07f1854681fc608ce07f182df81fc6018a07f181de81fc60f3a07f18041824120a470cbd0291c36140a470deb0291c1e8c0a470cbb0291c12040a4704850291c13240a4704870291c120c0a4700690291c35f40a4701250291c12a40a470cb30291c25440a4704d50291c33240a4707990291c32fc0a47047f0291c11f40a470a290291c1a240a470dc30291c1efc0a4704070291c37940a470cc10291c1e540a47083b0291c1dd40a4709430291c1e840a4707cb0291c37640a4703230291c0c3c0a470cad0291c24240a47014b0291c1e740a4702f90291c00040a47068b0291c11e40a4702fb0291c070c0a4708510291c15640a89012586c280496090e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79503f8c1dd40fe30cc103f8c365c0fe3031f03f8c37640fe3030f03f8c19540fe307f10405c055410170a970405c21dc101708d5065c41fc6197a07f186c281fc60f4607f1865d81fc6090207f1824281fc6099207f1825481fc6196607f184a881fc609aa07f183cc81fc6090e07f1824181fc6197e07f1823f81fc608fa07f1851481fc60d12) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcbb03f8c12040fe3048503f8c13240fe304a903f8c32cc0fe3095103f8c13540fe3079903f8c121c0fe3048303f8c32fc0fe3047f03f8c11f40fe30a2903f8c1a240fe3) (ReplayFast.packedGroup 0 0x3f8c32f40fe30d8503f8c1e8c0fe3))))))
def a0 : List (Nat × Nat) := [(52,0x18009c04882000e2021), (107,0x38a0f907003341800ac050027c13209104001b80a001d), (146,0x1c20c004e02000e2021), (266,0xe283e41b20c005b82c815c0ac052025810e030), (285,0x3e01c20d4067833418a0c005f82ec13e099), (345,0x1c507c030017e0b7050027c12008003880c005e02d), (358,0x32e87142e00f804001c40c805002480c005e02d), (368,0xe283e01800ba04802000e204901f00c005e02d), (492,0x32e87142e00f804001c40dc064028012406002d), (516,0x197438a17807f02000f207102d0160092037), (657,0x3e018009c04001c4060021), (1016,0xe283801800ae04f82000e2060018008403a011), (1093,0x1c507083201800ac050027c138091), (1781,0x3880c004e02000e2021)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61824780186092200618249801860fb2006184c58018613a60061851a80186138a0061848e8018613a200618571801860caa0061832d80186094a00618436801860292006180308023612b2008d85498023619fe008d817f8023605ea008d82dd8023602aa008d804680326093a00c981498032609ee00c9857b803260a7a00c98155803261a3200c984f5803261b7200c98113814c200c30d850030c121c00c304830030c32fc00c30dc30030c11fc00c3047d0030c28d400c309c50030c195400c3086d0030c32f400c304810030c013c00c30ae30030c129400c3091d0030c196c00c309d30030c124400c3048d0030c1f2c00c30dd90030c0184019302f50064c02e40193049d0064c132c019301530046402e6079a00b980d6802e6049a00b9814982a42011b01490046c3614011b04870046c120c011b0cbf0046c11fc011b047d0046c04dc011b04cb0046c2ed4011b06dd0046c022c011b0ca90046c32ac011b012d04d2401860832006186ec80186197a00618240801861b0a0061802780186090e0061824180186197e0061823f8018608fa0061851a8018615c6006182528018601c6006186e180186138a0061832a8018602920061848e801860cb60061818a8018613a20061824780186080a006184e9801860fb200618492801860a0a0061824980186091a0061803480186069a0061819180186061e0061868f80186107a0061867f801860572006186dc801860f820061867980186081e0061815380186089e0061863e801860f8a0061825f801860afe00618296801860682006181078018604260061803080236067a008d821e802360e12008d84e0802360622008d814982c0200c30dc30030c347c00c304df0030c15cc00c303f1049f4013e1b0a004f82438013e0906004f865f8013e08fe004f823e8013e0f96004f81878013e197a004f83e68013e14d2004f85328013e00c2004f86648013e011a004f8027802e6063a00b9864b802e610b60cc08027c3614009f04870027c120c009f0cbf0027c11fc009f047d0027c29a4009f008d0027c32cc009f09510027c32f4009f04810027c1214009f04c90027c12a4009f0a290027c2994009f0dc30027c1f2c009f07cd0027c0184009f0cc90027c066c009f04070027c013c01730069005cc0d3401730dd9005cc0c8c0173030f005cc02e401930cbb0064c3304019307e10064c1dd4019307950064c1e640193078b0064c1e8c019307a90064c29ac019309a10064c135401930a5f0064c128c0193084b0064c127c01930cc50064c225c0193065b0064c1954019302fd0064c0c7c019304990064c2acc0193006b0064c022c019306310064c1534019300cb0064c032401a301350068c126c01a306530068c2164196100b986c2802e6090e00b98241802e6197e00b9823f802e608fa00b98534802e6011a00b98659802e612a200b9865e802e6090200b98242802e6099200b98254802e60f9600b983e6802e600c200b98664802e61b8600b98532802e6080e00b98034802e6069a00b986ec802e6062a00b98247802e6092200b98249802e60fde00b984e2802e6123a00b9836c802e613a200b98538802e60caa00b9832d802e61b3e00b986d1802e60fae00b98173802e6198a00b986e4802e6093a00b98252802e6003200b98074802e6026e00b98265802e6107200b980a9802e601a200b982d1802e614b200b98199802e609b600b9805c8174a011b0d850046c121c011b04830046c32fc011b047f0046c11f4011b07cb0046c1f34011b00610046c3324011b0a650046c01a4011b034d0046c0c3c011b0dc30046c376c011b05230046c2714011b091d0046c0494011b06550046c02340cb5052386c28148e090e052382418148e197e0523823f8148e08fa0523865e8148e0fc2052383ca833ea024b0dc30092c0c3c024b0d850092c121c024b04830092c32fc024b047f0092c11f4024b0a650092c1f2c024b07cd0092c0184024b0cc90092c376c024b004f0092c01a4024b034d0092c0c54024b0cbd0092c1204024b04910092c124c024b09250092c1fbc024b09c50092c2474024b06d90092c2744024b06550092c196c024b01250291c12940a4700350291c05240a4705bb0291c02240a47008b0291c02cc0a47046d0291c0d1c0a4704cb0291c12740a4702930291c299c0a4703350291c258c0a4705cd0291c36e40a4703050291c0aac0a4705a30291c100408a904cb800c8132e026e09ee8092c3614024b04870092c120c024b0cbf0092c11fc024b047d0092c1f2c024b07cd0092c0184024b0cc90092c370c024b091d0092c196c024b03150092c2744024b06d90092c2714024b04930092c123c024b048d0092c0c3c024b0a650092c376c024b04070092c01a4024b034d0092c3764024b0d1f0092c32f4024b04810092c255c024b028d0092c2b54024b0a210092c14f4024b049d0092c36e4024b02950092c0064024b00e90092c04dc024b07d70092c36cc024b099d0092c2e6c024b054d0092c0fc4024b02110092c0d0c024b01530092c137c024b033d02e1401a61bb200698191801a61b86006986c2801a6090e00698241801a6197e0069823f801a608fa0069865e801a61bca006986f5801a606a200698660801a60fc2006983ba801a60f2a006983d4801a6128600698034804961992012583df80496024a04cb818e8132e011e04cb86bd8132e0cb604cb84a28132e16b604cb86ad8132e15ae082a8092c32f4024b0d850092c37ac024b07a30092c32ec024b04810092c1214024b04c90092c121c024b04830092c01a4024b0d7d0092c0494099704a90265c32cc099709510265c135409970cbf0265c11fc0997047d0265c1e54099707750265c379409970cc10265c332409970d970265c0c7c099707cb0265c018c099707a10265c1f8409970dd90265c370c099703150265c148c099707f10265c08f4099702430265c08dc099706570265c3664099707c90265c32bc09970cb90265c30cc09970c010265c061c0995) (ReplayFast.packedGroup 4 0x32600c200c9802780326061a00c9803480326069a00c986c280326090e00c9824180326197e00c9823f8032608fa00c983e5803261bb200c9819180326061e00c986e180326062a00c9868f80326197a00c9824080326090a00c9826480326091a00c9824780326092600c986378032614aa00c983ec8032618d600c9820280326199200c9825480326196600c981b980326138a00c9848e803260db200c984e88032612a200c9832a803260cb600c986cf803261b4600c986568032605ce00c9862e8032609b600c980648032e094a00cb86e58032e07fe00cb82278032e089a00cb86868032e129a00cb84af8032e0a6200cb81088137a019304930064c103c019307d90064c123c0193092d0064c293c01930a8b0064c20e4019303eb05a140186009e0061803480186069a006186ec801860646006186e1801861b0a006182438018609060061865f8018608fe0061823e80186011a0061851a8018600c200c984e280326136606548046c0c3c011b0dc30046c3614011b04870046c120c011b0cbf0046c11fc011b047d0046c32f4011b03510046c3304011b07e10046c1dd4011b07950046c1ea4011b09b50046c2ea4011b0a270046c20ec011b04f70046c1efc011b02710046c2a541991006180278018600d2006181a6801861b0a006182438018609060061865f8018608fe0061823e801860f96006186ec80186064600618187801861b860061818a80186197a0061824080186091a))
def a1 : List (Nat × Nat) := [(39,0xc004f02700e2021), (48,0xe106002700e2021), (52,0xc004e02000e2021), (70,0xe284001c20c8060027c138021), (92,0x1c20d50670334122085), (100,0x3880c004e01c4060021), (613,0x9601c409a03b01800bc05a01d), (657,0xe284001c20d40600278122021)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6986c2801a6090e00698241801a6197e0069823f801a608fa0069851a801a60192006984e2801a60caa006984e9801a6130a00698248801a6091e006984ab801a6051a00698418801a6152a006980d1801a600d20125841580496069a0125867c8049610f2012586dc804960ab6012584f5804960fae012580e8824c2019304930064c10340193048f0064c1014019305050064c2a8401930d4f0064c0f9c019304fd0064c23c4019302ad020b401a60002006986ec801a61b0a0069865e801a6090200698242801a605fa006980d7801a6093a0069809b801a613de006980a98013a00c70d850031c121c00c704830031c32fc00c70dc30031c11fc00c7047d0031c28d400c709c50031c195400c700010031c261400c70b570031c356400c70a6d0031c0c5400c709d10031c1f3c00c709d30031c1f3400c707ef0031c124c00c7040d0031c249400c704910031c0c2c00c70dd90031c0c3c00c70d1f0031c32f400c704810031c121400c704190031c0cac00c703e90031c0aa400c7096f0031c25b400c7059d0031c127400c702fd0031c0c2400c701370031c153400c7007d0031c054c00c700b10031c05b400c7046d0031c0f0c00c7004f0031c0d3400c70d030031c36e400c707d50031c018400c704a50031c00d400c707af068340186051a0061815a83412009f00e90027c1324009f0d230027c1164009f05bf0027c1254009f012d0027c236c0a1100018187800061b860001818a800061b0a000182438000609060001865f8000608fe0001823e80006197a000183e58000600d2000180278000600c2000180008018e063a006380648018e06a2006386608018e0fc2006383ba8018e0f2a006385628018e1992006386bd8018e00c6012586cb80496011e012581218049618660d0a8064c0004019300610064c3614019304870064c120c01930cbf0064c11fc0193047d0064c1f2c01930a55064b4000600c2000180278000600d2000181a6800061b0a000182438000609060001865f8000608fe0001823e800060f96000186ec80006064600018187800061b860001865e80006090200018242800060992000180648000606a20001865d800061982000183f0800060eea000183ca800060f32000183c5800060f46000183d0800060f5200018092800061992000186be800060f7e000186cb800061452000182548000619660001832c80006063e000183448000612a20001826a8000603860001809c80006047a00018121800060cae0001868580006195e000183ed8000603ba000181358000604d20001828b800060afe000181a38000607f6000185448000616be0001823c80006094e00018000808560d8e021580be81e7203bb083b00eec250c03bb01c700eec250403bb0a8f00eec214403bb026104ad4071e04ba01c7842c8071e12b601c78515824fa027301c3009cc361402730487009cc120c02730cbf009cc11fc0273047d009cc32f4027300c9009cc1e5402730775009cc013c02730cc1009cc049402730cc9009cc365c027307bf009cc20ec02730943009cc376402730323009cc1ea4027307e1009cc01a40273034d009cc0c3c02730dc3009cc04e4038f0d8100e3c2fcc038f059700e3c3224038f01dd00e3c071c0a55013986c2804e6090e01398241804e6197e0139832a804e6197a01398064804e60f460139865d804e6090201398242804e6099201398030804e6024a013986be804e6095201398659804e612a20139826a804e60cde01398664804e60f320139823f804e608fa01398514804e60d12013983ca804e60eea01398027804e61982013986cb804e6063e013983d0804e60fc201398034804e6069a013986ec804e6061e0139867e804e619620139855c804e612160139809c8085619720215832b80856152e021585ee8085602aa0215840780856025605c280e1c32f403870d8500e1c0324038707a300e1c32ec0387048100e1c1214038704c900e1c01840387048700e1c120c0387012500e1c35f4038704a900e1c32cc0387095100e1c135403870cc900e1c1e6403870cbf00e1c11fc0387047d00e1c28a40387068900e1c1e540387077500e1c013c03870cc100e1c365c0387031f00e1c1e84038707e100e1c01a40387034d00e1c1f2c03870dd900e1c0c3c03870d9f00e1c368c03870cad00e1c2c8403870ab900e1c242c0387065500e1c32e40387065700e1c2a5c038708c100e1c0e7c0387038300e1c0554038700b300e1c236403870a63052c40496009e01258064804961982012586c280496197a012583ca804961076012583ba804961286012586ec804960646012583d4804960f46012583cc804960fc20125865d8049606a2012580308049600d2012581a680496061e012586e180496090e0125824180496197e0125823f8049608fa0125824080496090a012582648049614d60125856780496136e0125854a804960cb60125832a8049605fa012580d38049604e20125813980496179a01258428804961282012580658049601a201258421804961452012582548049619660125855b804960932012582518049612a20125803580496024a01c3818f8070e156601c380458070e0a9a01c3809a8070e026201c386588070e10b2049a8092c3614024b0cbd0092c1f84024b03510092c1dd4024b0cc10092c1e54024b09b70092c0d34024b0ac70092c276c024b09490092c10dc024b051706d6403461b0a00d1865e803460f2a00d186e1803460fc200d181a8803460eea00d1866080346136e00d1841d80346152a00d180d380346105600d1824380346090600d1865f80346159e00d1832a80346179a00d181398034604e200d1856280346034200d184a1803460f3200d1865d80346069a00d184c880346176e00d1854480346038600d1818f8034607f600d181fe8034607ee00d18200803460a5600d1810a803460afe00d181848034603ba00d1832b803461b4e00d1865c80346070600d183b98233a0197034d0065c367c01970da30065c0b940a2d) (ReplayFast.packedGroup 3 0x6982ae801a6187600698252801a60432006981a1801a6006a006980f8801a60e0a006983bd81da200c70d850031c121c00c704830031c32fc00c7047f0031c11f400c707cd0031c1fbc00c704930031c124400c7048d0031c000400c70dd90031c370c00c703150031c32f400c704810031c261400c709d30031c28d400c70b570031c1f3c00c708fd0031c29b400c709c50031c274400c70d590031c195400c700630034c01a4024b04a50092c377c024b00350092c0524024b034d0092c16ec024b09730092c0554024b008b0092c1274024b09070092c04dc024b04950092c27bc024b0ccb0092c31cc024b00bd0092c000c024b00650317401a61b8600698187801a61bb200698191801a60002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x698202801a6126e00698282801a6092600698248801a6091a00698000801a6061e0069818a801a61a3e00698489801a6138a0069848e801a60db2006984e8801a614e20069847e801a60caa0069832d801a61702006981a6801a61446006986cf801a61a0600698676801a60fae00698173801a61282006983fd801a605be0069815d801a6086a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x69823f801a608fa006983e6801a6146e00698031801a61966006984a8801a6197a00698240801a6090a00698264801a6095200698337801a60fde006986e1801a6091e) (ReplayFast.packedGroup 0 0x6986c2801a6090e00698241801a6197e))))))
def a2 : List (Nat × Nat) := [(0,0x6002700e2021), (39,0xd5e17007c02000e206c026812406002f), (48,0x4001fe0e106a833c140091), (49,0x7101c20c004f01c4060021), (52,0x71018009e04881c4060021), (100,0x1c407083501900a90500274122085), (101,0x7c03b01c00dc06d8300102071), (104,0x1c507c838019a0c0056028013e09904882040e2030), (227,0x2000fd07c83d01c80e006f036c1a00cf066831415e084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a90092c1e8c024b0cb30092c2544024b04d50092c2ac4024b0d470092c3324024b07a10092c1954024b0a970092c304c024b01550092c32bc024b0d770092c350c1961009d81f0802760cf2009d84b3802760c82009d824c80276035206768026c0054009b0cbb0026c32f4009b04810026c1214009b04c90026c018c009b0dc30026c0c3c009b00010026c0d44009b0cc10026c3614009b07e10026c1dd4009b07950026c3764009b03230026c1ea4009b00690026c121c009b04830026c32fc009b047f0026c11f4009b08610026c12a4009b07a30026c32cc009b09510026c1354009b0a290026c23cc009b04070026c0f84009b07cd0026c2ac4009b07990026c351c009b0cc90026c1e2c009b049f0026c1e84009b0ccf0026c32b4009b09b90026c32e4009b012f0026c0644009b082b0026c0bec009b08910026c06a4009b09410026c194c009b004d004ec0274024b07350092c2424024b05c30092c32c4024b034d0092c0d04024b02b1044d402761b86009d8203802761b0a009d8243802760906009d80a88027602b2009d85ed80276065e009d828580276060a009d80e58027619ae05cc8034c26dc006d006386c28018e197a006386ec8018e06460063800a8018e0f52006383ca8018e0eea006383f08018e1982006381a88018e0002006381878018e1a3e006384da8018e12ae006381568018e0c460063829f8018e00c6006984ec801a61076006985f1801a60ab60069820e801a6086600698217801a60a56006980eb801a600d2009d81218027612b6009d854e8027604be009d81338027604ca009d8209802760c06009d8280824ba00d300630034c000400d30d850034c32f400d300150034c1e5400d30cc10034c20ec00d3030f0034c1dd400d309570034c1f8400d303510034c26d400d30dd90034c0c8c00d307a90034c0ab400d3053f0034c188c00d30be30034c156c00d304330034c14ac00d301d50034c075c00d3042f0034c276400d3031f0034c370c00d300370034c164400d3034d0034c121c00d304830034c32fc00d3047f0034c347c00d306550034c0b8400d3065b0034c0fb400d304110034c06d400d30069004ec234c013b0283004ec252415390069812f801a604ca006983038147a00c70dc30031c0c3c00c700010031c005400c70cc10031c361400c70cbd0031c1e5400c70dd90031c0c8c00c707a90031c1f8400c707750031c0d4400c709b50031c00dc00c709570031c0ab400c705910031c0d3400c7053f0031c188c00c704870031c120c00c70cbf0031c11fc00c7047d0031c1f3400c708f30031c0f8400c704070031c308c00c70bed0031c0a5400c7065b0031c064400c707190031c250400c705570031c1c4400c7025d0031c0f5c00c70cd70031c0b8400c7095b032a400de1062003780d782a52002b0dc3000ac3614002b0487000ac120c002b0cbf000ac0054006f031d001bc26cc006f091b032a4005600020015824980056081a001586e180056091e00158202800561bb20015819180056061e001586c280056090e0015824180056197e0015823f8005608fa0015865e8005609020015801b80056061a001583ec80056131a001584b58005603ae0015860d8005612ea001586bf80056000e0015807880056002a006382528018e00c600698034802761ba6009d83e480276013a012581a6804961332012586768049608ae012580e782502013b0dc3004ec3614013b0487004ec120c013b0cbf004ec11fc013b047d004ec0c34013b0975004ec1f24013b0c47004ec25a4013b0caf004ec124c013b01d7004ec25ac013b098d004ec1f64013b048f004ec323c013b0c8d004ec07a4013b0841004ec1c5c013b052d004ec0f4c0a7500698031801a6197a00698240801a61b0a0069800a801a6094a00698000801a6006e006984b4801a612d600698243801a609060069865f801a608fe0069823e801a6131a006986bf801a61966006986ec801a6061a006984ba801a601e200698242801a60992006984f8801a6183600698246801a6061e00698656801a61baa006986e8801a61b9e00698657801a60c6a006980b8831da00c70cbd0031c120400c704850031c132400c70d850031c121c00c704830031c32fc00c7047f0031c11f400c700010031c00dc00c7030d0031c25d400c709f10031c19bc00c70c1b0031c124c00c701d70031c25ac00c7098d0031c25a400c7040d0031c370c00c7048f0031c101400c705050031c376400c7030f0031c0fa400c7067f0031c373400c7060b0031c167400c705870031c127400c7065b0031c343c00c704290031c107c00c701370031c1fdc00c70c4b0031c100c00c704950031c147400c707c90031c209c00c703dd0031c1f4400c70a5b0031c0bbc09fd0015865e80056090200158242800560992001586c280056090e0015824180056197e0015823f8005608fa0015800080056006e001581868005612ea001584f8800560cde001584b48005612d6001584c6800561afe00158514800561bb20015807880056183600158003800560fb200158249800560922001581878005618f20015864980056192a0015832d800561a1e0015824e80056002a0063809a8018e0fee0063824a8018e0f92006386938018e125a0063832a8018e0d7e0063817a8018e0cfa081a801bc370c006f048f001bc1014006f0937001bc2494006f0493001bc1244006f048d001bc0004006f0dd9001bc0c3c006f0d85001bc121c006f0483001bc32fc006f047f001bc11f4006f0cbd001bc1204006f0485001bc1f34006f0a37001bc1fbc006f0063001bc28a4006f0cb5001bc1f1c006f047b001bc01a4006f0cc9001bc23cc006f00f1001bc00dc013b03e1004ec2e7c013b0719004ec20ac013b02fb004ec1a34013b0677004ec1a2c013b065b004ec0bf4013b01a9004ec173c013b049d004ec01dc013b009d0092c052c024b01370092c1a64024b0b8b0092c24f4024b038b0092c0e04024b080f0092c29fc024b08130092c135c0b85) (ReplayFast.packedGroup 4 0x24b0d850092c121c024b04830092c32fc024b047f0092c11f4024b07cd0092c0054024b00010092c32f4024b0dc30092c0c3c024b03510092c3304024b07e10092c1dd4024b07950092c3764024b03230092c1ea4024b00690092c23cc024b004d0092c2a8c024b07990092c101c024b04810092c1214024b00630092c2184024b0a290092c32d4024b07c70092c11ec024b009d0092c335c024b0cb90092c195c024b0cbb0092c1324024b04a90092c1e8c024b0cb30092c2544024b04d50092c128c024b03e10092c2ac4024b01250097c2514025f0c490097c196c025f039d0097c2344025f01870097c054c025f01570097c05ec025f0c010097c32bc025f0d430097c253c025f0cb10097c1d1c025f080f0097c126c025f033b0097c097c025f012d0097c09ac025f02690097c09b4025f08cd0097c0c240b35012d84a2804b6105a012d8203804b607c2012d84ad804b619ca012d8507804b608e2012d80c881692024b0d850092c121c024b04830092c32fc024b047f0092c11f4024b07cd0092c0054024b00010092c32f4024b0dc30092c0c3c024b03510092c3304024b07e10092c1dd4024b07950092c3764024b03230092c1ea4024b00690092c23cc024b004d0092c2a8c024b07990092c101c024b04810092c1214024b00630092c2184024b0a290092c32d4024b07c70092c11ec024b009d0092c335c024b0cbb0092c1324024b))
def a3 : List (Nat × Nat) := [(10,0xe203000e2021), (27,0x68033c19a0a90500274122084), (38,0x1f00c004f01c4060021), (49,0xe106001c4060021), (52,0x1c80d4067833418a0a90500274122084), (78,0x2bf15501f20cd06282ec1700a004e8264108004), (146,0x18009e04001c4060021), (150,0xe607203781a00cf065032015e0a90500274132084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d85ad8013609d2004d84ad8013603c608f28005c3614001704870005c120c00170dc30005c0c3c001700010005c0054001703510005c330400170cbd0005c1f84001707750005c1e5400170dd90005c0c8c001707a90005c01a400170cc90005c32ec001707a10005c1e8c001707990005c32fc0017047f0005c11f4001704810005c1214001704c90005c018c0017004d0005c0494001707cf0005c35fc001700070005c28a4001704a90005c32cc001706890005c128c001709510005c04e4001701570005c0d340017012b0005c1f24001707db0005c104c001702b10005c1fac001707b30005c15fc0017085d0005c126c0017065b0005c0d04001704990005c01c40017000b040d404ae02ae012b809c804ae002a012b865d804ae197a012b8240804ae090a012b8264804ae00c6012b86e1804ae061e012b8000804ae06a2012b8660804ae1b0a012b83f0804ae0eea012b83ca804ae1bb2012b8191804ae0f52012b8034804ae090e012b8241804ae197e012b823f804ae08fa012b8026804ae024a012b86bf804ae0952012b83d1804ae1966012b84a8804ae09aa012b83cc804ae1992012b8514804ae0d12012b84ec804ae063e012b83d0804ae1842012b86d7804ae0482012b86c1804ae1972012b832a804ae0cae012b854b804ae1a1e012b80aa804ae17ba012b839a804ae0256080e80abc04e402af001500abc32ec02af0cbd00abc120402af048500abc132402af006300abc370c02af030f00abc000402af035100abc330402af0d8500abc1f8402af077500abc1e5402af0dd900abc0c8c02af07a900abc01a402af048700abc120c02af0cbf00abc11fc02af047d00abc013402af012500abc35fc02af04a900abc1e8c02af0cb300abc254402af04d500abc276402af031f00abc332402af07a100abc055c030f0d9900c3c1f24030f0caf00c3c104c030f02b100c3c304c030f085d00c3c1954030f082b00c3c08dc030f0bab00c3c264c030f0cb900c3c196c030f0c0100c3c061c11a10157809c8055e002a0157865d8055e197a015782408055e090a015782648055e00c6015786e18055e061e015780008055e06a2015786608055e1b0a015783f08055e0eea015783ca8055e1bb2015781918055e0f52015780348055e090e015782418055e197e0157823f8055e08fa015780268055e024a015786bf8055e0952015783d18055e1966015784a88055e09aa015783cc8055e1992015785148055e0d12015784ec8055e063e015781218055e0482015786c18055e152e015786878055e02aa0824809cc005402730cbb009cc32f402730481009cc1214027304c9009cc018c02730dc3009cc0c3c02730001009cc0d4402730cc1009cc3614027307e1009cc1dd402730795009cc376402730323009cc1ea402730069009cc121c02730483009cc32fc0273047f009cc11f40273004d009cc049402730d7f009cc12a4027307a3009cc32cc02730951009cc1354027307cf009cc20ec02730943009cc276402730cc9009cc1e8402730cad009cc1bbc02730d0f009cc0ac40273013900abc0d3402af0d9f00abc27a402af024100abc252402af0c0900abc2f9c02af026700abc099411350139865e804e61b0a0139800a804e60f32013983ca804e6090e01398241804e6197e0139823f804e608fa01398240804e6090a01398031804e61b8601398187804e60002013981a8804e61982013983f0804e60eea013986ec804e60646013983d4804e600d201398026804e6024a013986bf804e6145201398664804e60f9e0139865d804e60f4201398264804e60952013983d1804e61966013984a8804e609aa01398377804e61a1e01398158804e608260139842e804e6093201398344804e6000e013984ec804e6063e01398484804e60296013980ab804e602e2013982e7804e60c7e0139817e804e606d6013981b4804e6071e013981c3804e609d2013984cf804e603ae0cb88092c20ec024b09430092c0f84024b08af0092c2a241761004d8031801361b0a004d8243801360906004d86e180136061e004d800080136002a004d81a8801361982004d865e801360fc2004d83ba801360f2a004d86ec801360646004d83d48013600d2004d8664801360f46004d83c5801360f32004d865d80136197e004d823f8013608fa004d824080136090a004d8264801360f9a004d86a38013611e6004d8430801361562004d81f080136080e004d8514801360952004d8659801360cb2004d865a8013612a2004d83e38013609aa004d823d80136009a01258551804960cae0125804e8049619ae01258092804e6069a0139809c8068e105a01a384a28068e189201a380d1806be0b2a01af83e4806be0fb601af8307806be082601af8158806be0fd601af84fe8146203470d8500d1c121c0347048300d1c32fc0347047f00d1c370c0347094500d1c31240347065b00d1c32e40347040700d1c0f8403470cbd00d1c12040347048500d1c068c035f026900d7c09b4035f059b00d7c1404035f030900d7c06a4035f029700d7c0b5c0ac901a981c1806a6128201a98253806a6112201a9801f806a6093201a982e6806a6015e086680d1c253c0347094500d1c20b4034703e100d1c068c0353089100d4c09740353082b00d4c04b40353025704ad4068e080e01a384a08068e12ce01a3816b8068e19ca01a3812f8252a02b30dc300acc347c02b302a300acc097402b3056700acc1eac0259013981a6804e61b0a01398243804e609060139865f804e6197a013986e1804e6061e013981a8804e61982013983f0804e60eea013983ca804e600d201398479804e615460139832b804e60f3201398203804e608fe0139823e804e6090201398242804e610c201398514804e6196a013983e3804e608f60139804e804e61972013981c1804e60f9a0139866b804e607c20139865d804e61a8e01398664804e60caa013982cc804e6025e013986d4804e60f9201398467804e6082601398158804e60612059c8097c252419d5) (ReplayFast.packedGroup 3 0x3e50005c29bc00170cc90005c14e400170a9f0005c0c14001701c90005c0be4001701970005c125c0017082b0005c03c4001702fb0005c23ac001700210005c009c001706550005c248c001709210005c27d4001700110005c23fc0017086b0005c33bc001700530005c01dc001706c302eb400061b86000186c280006090e0001824180006197e0001823f80006197a00018187800061bb200018191800060002000b800a8002e06a2000b86608002e0fc2000b83ba8002e0f2a000b83d48002e00d2000b86648002e0016004d86bd80136011e004d818e801360cb6004d858f8013607da004d820880136036a004d86af801360f22004d861e801360f26004d84158013612a6004d81378013604ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15857e8005605f20015817f80056066a0015829e800560a7e0015832e80056084e001582c1800560a960015816382fba00170d850005c121c001704830005c32fc0017047f0005c11f4001707cb0005c32f4001707750005c1244001700450005c370c0017048f0005c1014001707ef0005c2494001700010005c0c5400170ddb0005c0a6c0017) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15865f8005608fe0015823e800560f9e001581cb8005611fa001584e9800560f9a001583f7800560922001586e1800561a3e0015802a8005600be0015846e800561aa2) (ReplayFast.packedGroup 0 0x158145800560532001586c280056197a001583ba80056091a00158243800560906))))))
def a4 : List (Nat × Nat) := [(0,0x3000e2021), (5,0xe106a830014009c04c81c406001f), (10,0x8e83841aa0cf064830014009e04e0260108020), (146,0xd406783341520a004f8274132084), (151,0x4001fe0f9072035019e0be), (172,0x7e03901bc0db068033c19a0c806002bc1580a004e8264118084), (212,0x6da35795501ac0d406682e814009d04c82100bc05401f00ec06e02d00f806801c004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157829c8055e0a160157817c8055e060a08ea8095c1194025708350095c35740257042902b4403a614e600e980cd803a6112e082a8047c0f94011f0cbd0047c3614011f04870047c0004011f000b0047c0134011f04970047c370c011f07750047c123c011f04050047c120c011f0cbf0047c11fc011f047d0047c1f34011f07cb0047c1204011f049d0047c03a4011f01870047c3324011f012b0047c023c02af03cd00abc0fbc02af019700abc146c02af053900abc10840af1008f86c28023e090e008f82418023e197e008f823f8023e08fa008f83e58023e0f9a008f865e8023e0eea008f80058023e0902008f824e8023e030e008f80008023e009a008f824b8023e01d2008f80478055e07ca015786e18055e091e015782028055e091a0157820d8055e02ae01a382258068e12ce01a383898068e0b3e01a381098068e09fa01a3842b81052030f049100c3c0114030f07ef00c3c0004030f0dc300c3c0c54030f0d8500c3c121c030f048300c3c32fc030f047f00c3c11f4030f0cbd00c3c1204030f048500c3c2714030f091d00c3c2744030f065500c3c196c030f0a3b00c3c0064030f04cb00c3c1d04030f070100c3c22a4030f007b00c3c26c4030f0cf700c3c28a40a0d015780748055e07ca015786c28055e090e015782418055e197e0157823f8055e08fa015783e68055e197a015783ba8055e0fde015782498055e0922015782478055e0832015783e58055e0002015786e18055e1992015780098055e02560157832d8055e1a120157809b8055e0caa015783f18055e105a015780f48055e0272015784158055e03f6015783078055e161e015781688055e18a20157825e8055e14f2070c809cc370c027301c9009cc064410e1012b86e1804ae1b0a012b865e804ae0eea012b8247804ae080a012b8282804ae0926012b8248804ae062a012b8243804ae0906012b865f804ae0632012b81f6804ae0816012b8491804ae09ba012b85f0804ae1a2e012b8080832c2011f03e50047c3614011f04870047c120c011f0cbf0047c11fc011f047d0047c1f2c011f0cbd0047c1dd4011f04910047c0114011f0dc30047c123c011f04050047c1fbc011f09250047c124c011f00010047c10a4011f041f0047c3574011f05390047c142c011f0b610047c196c011f02f90047c0c14011f0cc90047c0064011f01370047c33bc011f08eb0047c2834011f00210047c01dc1175004d86c280136090e004d824180136197e004d823f8013608fa004d83e6801360f96004d865e801360eea004d824880136008a004d83f780136124a004d8246801360656004d86e1801360902004d824280136002a004d83e78013611fa004d81b980136072e004d80268023e094a008f82358023e117a008f855f8023e00be008f802e8023e093a008f82728023e11ce008f82d58023e11ba008f817e8023e065e008f81998023e05f2008f80388023e0522008f86648023e1722008f85c78023e1996008f85148023e1356008f832d8023e1142008f824a8023e190e04888038c091400e3041b0038c106400e3077f0038c152c00e3056d0038c0f3c00e302c30229401361b0a004d8243801360906004d865f8013608fe004d823e801360f96004d83e78013606e6004d83e680136197a004d83ba801360922004d802280136124a004d8247801361b86004d824080136009a007184e1801c60c8a007182d5801c6093a0071817e801c6066600718142801c6048a007182b4801c604be00718130801c6106e00718031801c61056007181f7801c607d605788031c094400c701ef0031c15ac00c70b730031c0b0c127d004d86c280136090e004d824180136197e004d823f8013608fa004d865e801360eea004d82468013611fa004d83e7801360f9a004d83e5801360922004d8022801361b86004d824780136080a004d83f780136124a004d819580136062a004d824080136090a004d802a8013600be004d8056801360c92004d857e80136066a004d84f28013618a2004d8337801361486004d824a801361356004d844a801361722004d81d9801361992004d823680136123a09d0800ac106c002b03e506a44002e1b0a000b82438002e0906000b865f8002e08fe000b823e8002e0f9a000b83e58002e197a000b83ba8002e0922000b80228002e0fde000b84928002e0926000b82478002e091a000b80008002e1b86000b82408002e0016001583e78005606e60015800a80136092e004d83f680136103e004d83fe8013600aa004d802e80136066a004d8252801361386004d8322801360b56004d86a880136093a004d817e801360666004d817f80136050e004d829f80136152a004d821180136084a004d8664801361aba004d85c78196a002b0d85000ac121c002b0483000ac32fc002b047f000ac11f4002b0cbd000ac1dd4002b048d000ac1f34002b000b000ac23f4002b07cf000ac1fbc002b0491000ac106c002b0419000ac1f2c002b0481000ac0a64002b00150026c1294009b08bd0026c1274009b02a50026c0a3c009b053f0026c19940a9d0015814c800561b0a001582438005609060015865f8005608fe0015823e800560f9a00158005800560f9e0015865e800560eea001584e9800560fde001582498005609220015824780056091a0015820c800560f9600158000800561b860015868f8005609020015814580056009a0015802f8005600f60015800a8018e1aa20063857e8018e0332006381f58018e04960063817f8018e066a006382a58018e0a7a0063829f8018e0cba006381638018e12e2006382148018e0b060063824e8018e1aba006386db8018e0cb60063826581952009b028b0026c0a64009b0d850026c121c009b04830026c32fc009b047f0026c11f4009b07cb0026c0dcc009b07cd0026c32f4009b07750026c1244009b00450026c2494009b0dc30026c1204009b09c30026c1914009b05ab0026c1274009b02fd0026c0ccc009b02450026c14fc009b05690026c09d4009b02610026c20dc0ad9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xcbd0047c3614011f04870047c0004011f000b0047c0134011f04970047c370c011f07750047c123c011f04050047c120c011f0cbf0047c11fc011f047d0047c1f34011f07ef0047c1414011f04930047c1244011f048d0047c106c011f07cb0047c347c011f04810047c1214011f03e50047c023c034701a300d7c0fbc035f019700d7c0934035f053900d7c155c035f057900d7c259c035f07c300d7c0c14035f021300d7c082c035f020f00d7c06b4035f01b300d7c103c035f021f00d7c29ec035f0cc900d7c196c035f058900d7c06bc036b0c5100dac21bc036b066100dac016c169101af8169815720347008f00d1c0f9403470cbd00d1c36140347048700d1c00040347000b00d1c01340347049700d1c120c03470cbf00d1c11fc0347047d00d1c1f34034707cb00d1c1dd40347049100d1c0114034707ef00d1c124c0347048f00d1c106403470dc300d1c12040347048500d1c03a403470cc900d1c04e4034700f100d1c20ac0347015700d1c196c03470d0900d1c1954034707e300d1c20b4034701e900d1c07ec0347060f00d1c25ec03470b0f00d1c0b4403470d1100d1c0fc403470c5100d1c2ce4034704bd00d1c103c03470a7900d1c21bc0347066100d1c016c1691015781f28055e1b86015786c28055e197a015783ba8055e091e015782028055e0fde015782828055e09260157818a8055e090e015782418055e197e0157818c8055e07da015782058055e1246015783e18055e004e) (ReplayFast.packedGroup 0 0x11f))))
def a5 : List (Nat × Nat) := [(5,0x7083541800a004f02700e2030), (10,0xd506482a4140099), (38,0x7003541920c00500278138020), (49,0xea068033c1920c405b82a4110087), (56,0x1b80d806a834019c0cd06482a4118088), (71,0xd5067830014009e04e02640e2030), (116,0xcf06682dc1520a004c8250122084), (149,0x1aa0d006683281760b705682a4128086), (156,0x6002dc13c09c04c8250120087), (171,0x3541800ad05002640a0030010007c034011), (195,0x1c4070030012207102680c003e01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1f00dac06d403870d0900e1c195403870a1700e1c20b403870aff00e1c0b4c0387058300e1c0aac0387040f00e1c21540387065d00e1c0bac0387029504a0406d612ae01b58143806d614ce01b586c2806d6090e01b58241806d6197e01b5823f806d608fa01b584e9806d60f9601b583e6806d60fde01b58248806d6008a01b580ab806d6199201b586e1806d6091e01b58202806d60bfa01b58492806d6062a01b5832d806d6124601b581f6806d6004e01b580d7806d6060601b5837f806d605fa01b580da8070e105601c380f78070e039201c380c88070e0a8a01c382bb8070e052a01c381608070e128201c3812e8070e102a01c384a98159a036b0dc300dac0fb4036b049300dac3634036b040b00dac17f4036b048f00dac347c036b026100dac07dc036b051f00dac2cb4036b061700dac254c036b058300dac2554036b081500dac2f44036b02dd00dac0b3c0ae501af8249806be081601af8247806be1b8601af809c806be1aba01af8415806be106a01af80fb806be165a01af830b817fa02af0dc300abc123c02af040500abc1b6402af019b00abc225c02af015700d7c06bc036b03ef00dac0f8c036b093504dc406be033601af8418806be105601af8360806be03de01af80e4806be143601af8294806be04aa055880abc0a2402af06d900abc370c02af091d00abc271402af048f00abc101402af05fd00abc123402af0d1f00abc255c02af0ad500abc023c02af015700d7c0fbc035f03e300d7c1154035f01cb00d7c083c035f094100d7c378409bd015786e18055e03360157844b8055e1b0a015782438055e09060157865f8055e08fe0157848e8055e0cb60157818a8055e13a20157836c8055e0922015782478055e1a3e015784188055e1096015786ee8055e1056015780748055e05fa015782c18055e1bc6015781fd8055e0e02015781558055e068e08548010c12440043000b0010c3614004304870010c120c00430cbf0010c11fc0043047d0010c1f34004307cb0010c000400430dc30010c0c5400430cbd0010c1204004304850010c013400430cc90010c03b40043002100abc041402af092300abc04dc02af010700abc270c02af0cf700abc2dac02af039100abc28a402af073b00abc145402af007703f94041e01da010782488041e00a60107803d8041e17a60c2a8082c004c020b04910082c1234020b00270082c2f84020b00e30082c0404020b01050083c03f4020f003f033d400861b0a002182438008609060021865f8008608fe0021823e800860f96002183e680086001600218026800861992002180098008601da0021849280086091e00218246800860002002186e180086062a0021865e8008609020021824280086011e0021824b8008600420107817a8041e032e010781f18041e10e2010781828041e0396010784a08041e0662010780718041e004e0107828a8041e1246010786658041e17a6010785978041e00f6010780518041e07320b0a8071c1fbc01c704910071c16d401c7005b048c400861b0a002182438008609060021865f8008608fe0021823e8008613a6002186648008601da00218248800860f9600218000800861b860021818a8008601c60021832a800861246002180108041e0606010784e18041e00a60107803d8041e17a60c2a8010c3614004304870010c120c00430cc90010c27d40043048f0010c370c004301e90010c20b4004307e30010c32fc0043047f0010c11f4004307cb0010c004c004309250010c124c004307cd0010c0004004301390010c20ac004302fb0010c07ec0043097b0010c2c3c0043060f0010c0d0c004300210083c3674020f044d0083c103c16850021809b8008601da002183b080086178600218010821aa01c70d850071c121c01c704830071c32fc01c7047f0071c11f401c707cb0071c332401c700130071c03b401c707cd0071c124401c700450071c249401c7048f0071c000401c700270071c1d9c01c70d170071c1bec01c706ff0071c16d401c70b790071c0c0c01c7005b0071c332c01c701390071c2d8c08f1008f84ab8023e1b0a008f82438023e0906008f865f8023e08fe008f823e8023e13a6008f82fe8023e091e008f82468023e1b86008f868f8023e053e008f830e8023e153e008f80cf8023e0e42008f81458023e144a008f839f8023e0cba008f81f18023e058e008f82c18023e1056008f86c382902009b04910026c0114009b07ef0026c2494009b00010026c370c009b03150026c3614009b04870026c120c009b0cbf0026c11fc009b047d0026c32f4009b04810026c1214009b09c50026c2474009b09d10026c061c009b06550026c196c009b0a3b0026c255c009b028d0026c0064009b04cb0026c22ac009b07410026c1c04009b08a90026c01ec009b00a30026c26c4009b07390026c141c009b01070026c03f4009b0ccb0026c2c2c1599000b86c28002e090e000b82418002e197e000b823f8002e08fa000b83e68002e0f96000b80008002e197a000b82408002e090a000b81958002e0eea000b82468002e0922000b83f78002e008a000b800580136009a008f824b8023e011e00e382528038e01c60157855f8055e103e015783e78055e035e015786648055e0052015780ab806d613c601b5832d806d600b601b58008816d2035f07ef00d7c1244035f000100d7c370c035f031500d7c3614035f048700d7c120c035f0cbf00d7c32f4035f048100d7c1214035f09c500d7c2474035f09d100d7c1954035f0abb00d7c00d4035f014900d7c02240b75008f865e8023e1b0a008f82438023e0002008f80058023e009a008f824b8023e0906008f865f8023e08fe008f823e8023e0f9a008f83e58023e0eea008f82488023e008a008f83f78023e124a008f82468023e1b86008f818a8023e0902008f8047806be0f9e01af81b9806be0fda01af802a806be00ba01af84e1806be0c8a01af86a8806be093a01af817e806be05fe01af80d1806be199201af85c7806be004e092280d1c0a241529) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f86c28023e090e008f82418023e0002008f865f8023e08fe008f823e8023e0f96008f80058023e0f9a008f83f78023e0922008f80228023e197a008f82408023e0042008f824e8023e02ae008f86648023e1b86008f82478023e080a008f82fe8023e091a008f84ab8023e011e01b58143806d6092e01b58078806d6036a01bd81e5806f6079a01bd81f7806f6032e01bd81f1806f610e201bd80e5806f6041e01bd84a0806f60aee01bd812e806f6102a01bd8505806f60ee201bd80de815ea036b095700dac0a1c036b0a6700dac3614036b048700dac120c036b0cbf00dac11fc036b047d00dac274c036b07cb00dac1f34036b07ef00dac1244036b004500dac055c036b05fd00dac124c036b) (ReplayFast.packedGroup 2 0x6f6092601bd8205806f61b8601bd868f806f6165a01bd830b806f61b4601bd860c831c2036b049300dac102c036b0dc300dac0fb4036b0d8500dac121c036b048300dac3324036b048f00dac1014036b050500dac347c036b01af00dac247c036b0b3900dac201c1831))))
def a6 : List (Nat × Nat) := [(5,0x3541800a004f02700e2030), (16,0x3880cf060028013c09c04c81c409a030), (38,0x7101a80cf060028012207102680c003e01d), (71,0x3880e1067830014009e04e02640e2030), (113,0x388050018008003e01d00b004401c00c), (130,0x1abc3880e0028013406002f010007c03a011), (131,0xba01c408e81c409a030016808003a011), (171,0x1c406a033c19a0c0050026412203e018008003a01a), (209,0x33c19a0a9050024411c08c), (215,0xe203e01a80cd06002b413c09c04c8250120084), (218,0x1c4070035019e0cd06002b413c09c04c8250120084), (222,0x1c407c03801a80cf066830015a0aa04e02300e2030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4830026c32fc009b047f0026c11f4009b07cb0026c2b3c009b085b0026c20c4009b06550026c081c009b05430026c2f34009b065b0026c2d44009b02fd0026c1384009b014f031b400861b0a002182438008609060021865f8008608fe0021823e800860f9a002183e58008600020021865e8008609020021824280086091a0021824880086124a00218022800860042004d83e78013611fa004d80268023e093a008f80478040e037a010386648040e1722010385148040e01e60103808180746171e01d1803d82f4a020704910081c0114020707ef0081c24940207048d0081c370c020703150081c3614020704870081c120c02070cbf0081c11fc02070cbd0081c196c020709230081c3404020700270081c0be4020700070081c1d34020700e30081c125c0207010300e8c0bf403a30ba70663406f6091a01bd81cb806f61b0a01bd8243806f6090601bd865f806f608fe01bd823e806f60f9601bd81b9806f6092201bd8022806f60fde01bd8492806f6000201bd86e1806f6197a01bd8240806f6090a01bd84e2806f6123a01bd836c806f60caa01bd832d806f60dae01bd80e1806f6199601bd8573806f61b4a01bd824a806f612a201bd856d806f601f201bd8652806f618ba01bd802a806f6010a01bd80a6806f611ce01bd82d5806f6110201bd808b82ff2011f0d850047c32f4011f04810047c0134011f049d0047c121c011f04830047c32fc011f047f0047c11f4011f00210047c1f3c011f07cd0047c1f2c011f04910047c0114011f09250047c0004011f008f00dec3324037b0b9100dec06d4037b0b8f00dec01ec17a501b586c2806d6090e01b58241806d6197e01b5823f806d608fa01b583e7806d60f9a01b583e5806d6092201b58022806d60fde01b58492806d6092601b58247806d61b8601b5818a806d6197a01b5832d806d6124601b581f6806d61a0201b58013806d605f201b58003806d61aa201b5824b806d600be01b585dc806d60c8a01b5817e83632011f0d850047c32f4011f04810047c0134011f049d0047c121c011f04830047c32fc011f047f0047c11f4011f07cb0047c0084011f07cf0047c0dcc011f048d0047c23f4011f07cd0047c1244011f00450047c1fbc011f000b0047c0004011f0dc30047c0c54011f04850047c2714011f091d0047c2744011f0b650047c1954011f065b0047c28ec011f01a10047c1b5c011f0ccb0047c2b9c011f0b030047c2774011f0b2f0047c3174011f008f00dac06b4036b01a300dac0bfc036b0d5100dac1b24036b008900dac0dec036b006700dac1bcc12c9008f81b98023e18ba008f81438023e12ae008f82488023e008a008f83f78023e126e008f82468023e1062008f84258023e15fe008f817e8023e0686008f82728023e0a26008f83808023e18c2008f83828023e0766008f803d8023e0cc6008f858881fd2009b0d850026c121c009b04830026c32fc009b047f0026c11f4009b00210026c1f3c009b07cd0026c1fbc009b04910026c002c009b07cb0026c0004009b0dc30026c0c54009b0b770026c0134011f005f0047c3324011f0d510047c041c011f00270491400861b0a002182438008609060021865f8008608fe0021823e800860f9a002183e580086092200218022800861b860021824780086080a002183f7800860926002182468008600160021800080086197a00218240800860042008f824e8023e02ae008f86648023e011e01b580da806f607de01bd80cb806f607c601bd8438806f60a7201bd80e5806f6041e01bd84a0806f60aee01bd80de8074614f601d180e88075e167201d781718260203a30dc300e8c123c03a3040500e8c14e403a305fd00e8c26e403a3028500e8c345403a3025900e8c251403a304c700e8c367c193101bd81f1806f6032e01bd8247806f6080a01bd867a806f60d6201bd8397826e2036b008f00dac3614036b048700dac120c036b000100dac32fc036b047f00dac11f4036b07cb00dac002c036b07cd00dac1fbc036b049100dac0114036b0cbd00dac1204036b002100dac1274036b015700dac3324036b0dc300dac123c036b040500dac124c036b01b500dec0c64037b0d0900dec1954037b07e300dec07a4037b0a4b00dec125c037b00f100dec0754037b01bd00e8c074403af02f900ebc1cbc03af071700ebc25ec03af021b061740756002201d5824880756008a01d5849280756091a01d5823e80756179e01d584e38075601c601d5837d807560dfe01d583e38075600ee01d581c88075608f601d58369829fa03a3047d00e8c1f2c03a3001100e8c124403a3004500e8c249403a3001b00e8c06f403a302f900e8c1a2c03a309b900e8c2f4c03a3030300e8c01ec0b5901bd818c806f6124a01bd8248806f608fa01bd83e5806f619de01bd8506806f60a2a01bd80298328a036b008f00dac3614036b048700dac120c036b000100dac32fc036b047f00dac11f4036b07cb00dac002c036b07cd00dac1fbc036b049100dac0114036b0cbd00dac1204036b002100dac1274036b015700dac3324036b092500dac124c036b048f00dac370c036b031500dac196c036b092300dac0fb4036b002700dac06d4037b030300dec1004037b01bd00e8c067c03a3072300e8c184403a3095300e8c070c03a300f300e8c1bfc03a302fd00e8c363403a3093f00e8c091c099901c386e18070e091e01c382028070e198601c385c08070e0fae0d9e80dec370c037b03ed00dec123c037b040500dec2494037b049300dec3614037b048700dec120c037b0cbf00dec11fc037b047d00dec1f2c037b000100dec32f4037b049700dec03c4037b06ff00dec0bf4037b0d8d00dec06f40387093900e1c070c03a301f700e8c20ac03a301ef00e8c06440aed01c382498070e081601c386e18070e1a3e01c385968070e0c2e01c3860c81f22037b0dc300dec123c037b040500dec124c037b049100dec06f40387022100e1c07dc0387082b00e1c07240387019100e1c15140387093100e1c10c40ab1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4870081c120c02070cbf0081c11fc0207047d0081c1f34020700210081c32f402070cbb0081c013402070ab10081c370c020707a90081c067c020704810081c1274020707a10081c1e2c020707950081c1f84020703510081c0d3c0207000b0081c1f2c020700010081c121402070acf0081c216c020709b70081c20c4020706550081c081c020705430081c13ac02070bcd0081c00d40207065b0081c0bf4020703df0081c0bec020703a10081c040c037b0beb00dec1384037b008f00dec0e44037b014f00dec056c037b037100dec26ec037b068500dec18dc037b086b00dec19ec037b00cd00dec02fc01b1010386e18040e069a010386e28040e05920b848047c0e84011f0beb0047c1384011f03910047c053c0c71004d86c280136197a004d824080136093a004d8010801360f52004d865d801360f42004d83cc801360f2a004d83f08013606a2004d800580136090e004d824180136197e004d823f8013608fa004d83e6801360f96004d8000801361b86004d868f8013612ae004d84da80136053e004d854f80136144a004d832e801360606004d81a680136009a008f86648023e143a008f86a28023e1a5e008f80a58023e0eb2008f824482d02009b09570026c3614009b0cbd0026c1ea4009b06670026c0ccc009b0a250026c0d34009b0dc30026c2a7c009b03030026c1e54009b07e10026c0d44009b09b50026c0a7c009b065d0026c067c009b04810026c1274009b0cbb0026c121c009b) (ReplayFast.packedGroup 0 0x81c36140207))))
def a7 : List (Nat × Nat) := [(16,0xe2033c1800a004f02700e2030), (38,0x1c20cf066030014009e04e02640e2030), (71,0x100071037013c09a030016808003a01a), (129,0x19e0cc060028013c09c04c82440e2030), (218,0x3880e1066830013c09c04c00b0040011), (225,0x3880f8070033418009c038818005e01f), (234,0x17e03880af02800c005a02000f807402200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b0074c2f3401d300350074c196c01d302f70074c0e8401d300e9009ec0dc4027b0043009ec1264027b086b009ec20bc027b047b009ec1f1c027b037b009ec0df4027b05c5009ec022c0bad00e9865d803a61b0a00e98243803a6090600e9865f803a608fe00e9823e803a60f9a00e9832a803a6006a00e9865e803a60f2a00e986e1803a6033600e9844b803a6105600e98558803a601d2013d802f804f6168a013d8439804f6063e013d805a804f60cae013d865c804f607e608a28074c361401d304870074c120c01d30cbf0074c11fc01d30dc30074c2d9401d302070074c196c01d303a10074c32ec01d3047d0074c1f3401d306550074c00d401d30cbd0074c1e5401d3019b0074c212c01d302fd0074c1e8c01d307990074c26fc01d305ad0074c0c0c01d300e9009ec195c027b0cdf009ec21cc027b0089009ec2aa4027b0ae7043a402fe1b0a00bf865e802fe064e00bf8353802fe197600bf83d0802fe0f4600bf83cc802fe0f2a00bf83f0802fe06a200bf8243802fe090600bf865f802fe08fe00bf823e802fe0f9a00bf8000802fe090200bf8242802fe12ae00bf84da802fe153600bf81a6802fe017e013d8664804f61a8a013d8697804f6037a013d832d804f60022013d82da804f60296013d81ec804f6114a013d8618804f6027a01dd83b58077611ae01dd842f807760dc6048880dec3614037b0cbd00dec255c037b0a9b00dec34bc037b034d00dec0c9c037b06a700dec370c037b040700dec1e54037b07e100dec32ec037b035100dec0d3c037b048700dec120c037b0cbf00dec0fb4037b01d700dec1954037b014900dec06f403bb037100eec011403bb0cb900eec0774041301e30104c020c0413014b0104c1adc041306e50104c119c0413033d0104c235c041305770104c0ef40413031302e24078e197601e380a48078e1b0a01e3865e8078e0f4201e380008078e090e01e382418078e197e01e3823f8078e08fa01e383cf8078e0d5601e380aa8078e105e01e3823d8078e0f8e01e381bd8078e06fa05c480eec361403bb0cbd00eec32ec03bb07a100eec1e5403bb0dc300eec0be403bb019100eec1e7403bb082b00eec20d403bb014b00eec07dc03bb0b2d05654075e136a01d784ab8075e040601d184a28356a037b0d8500dec32f4037b095700dec2a6c037b0d2f00dec0d34037b079500dec1f84037b035100dec26d4037b032700dec1a9c037b0cbb00dec1e84037b07a300dec1e2c037b034f00dec0004037b048700dec120c037b0cbf00dec0524037b010300dec1e7c037b06ab00dec16d4037b05b900dec0544037b017100dec05ec037b0ccb00dec0bf4037b00c300dec1ca4037b049500dec122c037b085f00dec1224037b03a300dec1c9c037b038d00dec0e64037b065700dec06f403a3014f00e8c0ccc0b5501bd84ab806f610be01bd86c2806f6090e01bd8241806f6197a01bd8240806f6090a01bd829f806f6052a01bd84a0806f604ba01bd82b3806f6068201bd84a9806f6067601bd85dd806f6197201bd805a806f6150e0b1c8081c32ec020701490081c361402070cbd0081c0c9c020706a70081c00040207005b0081c052c020707290081c1fa402070acb0081c217c194d00bf86c2802fe197a00bf84ab802fe153600bf81a6802fe0f2a00bf83f0802fe06a200bf84da802fe064e00bf8353802fe08d200bf865d802fe0f4200bf83d1802fe0f3200bf8243802fe090600bf865f802fe08fe00bf823e802fe0f9a00bf8000802fe1b8600bf8567802fe16ca00bf80cd802fe106200bf8425802fe112e00bf832a802fe040e00bf817e802fe04e200bf8415802fe179a00bf801a802fe0cb600bf8311802fe1bc600bf81d0802fe07b200bf832b802fe029e00bf80aa802fe19be00bf84df802fe155200bf8573821d2009b0d850026c32f4009b00210026c32ec009b07a10026c1e8c009b078b0026c1e64009b034f0026c002c009b04870026c120c009b0cbf0026c11fc009b047d0026c1f34009b07cb0026c0004009b04810026c1214009b04c90026c1274009b004d005fc2ac4017f0103005fc3324017f0a1d005fc3514017f0013005fc014c017f005b005fc01dc017f0083005fc036c017f0119005fc03f4017f0309005fc010c017f09bb005fc0114017f01bd005fc0e84017f0b3b005fc2e4c017f04ed005fc0e44017f0637005fc1a1c017f00cd005fc12a4017f0cb3005fc19ec017f0951005fc02fc03a304d5006c406f61b0a01bd8243806f6090601bd865c806f6197a01bd8240806f6093a01bd83d4806f6060e01bd83f0806f61b8601bd818a806f6197e01bd823f806f61a3e01bd832d806f607da01bd80e8806f60caa01bd8351806f6040601bd8619806f60d3a01bd80de8148203a30dc300e8c0fb403a3019f00e8c101c03a30d8500e8c32f403a307e100e8c32ec03a3031b00e8c052403a301d100ebc24fc03af01bd00ebc0b2403af0a9900ebc0a8403af071f00ebc100403af054500ebc238403af03d500ebc08340c0901bd86c2806f6090e01bd8241806f6197201bd80fc806f6081601bd865f806f608fe01bd823e806f60f9a01bd865e806f6197601bd8558806f6090201bd8242806f60f1601bd824f806f60f2a01bd83f0806f606a201bd8000806f61b8601bd80de8075e07ee01d784298075e045201d783298075e05d201d785b7817e203a3031b00e8c370c03a30d8500e8c121c03a3048300e8c32fc03a302c300e8c184403a3057700e8c195c03a3031300e8c337c0bb901bd81f6806f6033e01bd8203806f60a7201bd82ab806f61af201bd812d806f6039201bd8308806f607e601bd86ae806f60aee01bd8415806f6127e01bd82ff806f6041201bd80fb8309201fb0013007ec32f401fb0cbb007ec2ac401fb0d85007ec1e8401fb07a3007ec1e2c01fb034f007ec000401fb0481007ec121401fb04c9007ec1e3401fb0b4f007ec172c01fb00fd00dec0334037b04a900dec32cc037b067b00dec2544037b03af00dec135401b1) (ReplayFast.packedGroup 3 0xd8500dec121c037b048300dec32fc037b047f00dec11f4037b0cbd00dec1204037b048500dec332c037b0a2900dec2ecc0929013d86e1804f607da013d865e804f61976013d8558804f6080e013d86c2804f60fc2013d8243804f60906013d865f804f605f2013d80c8804f60f3a013d841a804f600b6013d85a2804f610e6013d82e5804f6063e013d805a804f60cae013d8182804f61972013d81f9804f6042e013d86c68255201d300bf0074c32f401d30d850074c1e6401d307950074c1f8401d30cbb0074c0d4401d304870074c120c01d30cbf0074c11fc01d3047d0074c1f3401d300010074c370c01d30acf0074c2d9401d3019b0074c212c01d308970074c195401d302070074c0bf401d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1dd865e807761b0a01dd83cc80776090e01dd824180776197e01dd823f8077608fa01dd83e6807761a8a01dd866480776156201dd86e180776080e01dd8005807760f9601dd800080776137201dd81fb80776037a01dd866d8077600b601dd85a28077610e601dd82e580776063e01dd8182807760dc201dd82a2807760862055880dec0004037b) (ReplayFast.packedGroup 0 0x1dd865d807760292))))
def a8 : List (Nat × Nat) := [(38,0xcf066030014009e04e02640e2030), (95,0xe283841a80cf066830014009e04c81c406001d), (116,0xe2835019e0cd060028013c09904881c406001d), (126,0x1c50a704782380e006001c409a01f00e806802200e), (129,0x7142220f807083781a00cd060028010007101800bc03e01a), (158,0xe2838019a0c0056826411205001800bc04001f00e806802200e), (222,0x55507c03801800710370178092030), (232,0x7203781a80d006783141600af05682a4132084), (235,0x1c80e106a033c18a0af05682a4132084), (238,0xe283e01c00c8060028013c09c04c824011007102480c005e01a), (241,0xe28440180080038812406002f00e804802200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd80a680776071601dd831d807760b6201dd819980776065e053e809dc255c0277034d009dc26540277053d009dc28bc1b7100e986c2803a6090e00e98241803a6197e00e9823f803a608fa00e983e5803a61b8600e9805f803a60cb600e981d0803a6136a00e9827c803a6106200e982a1803a605fa00e980a4803a6197a00e98240803a6093a00e984ab803a6000200e98047803a60b5a00e981a6803a600be00e980a7803a6144e00e9829e803a60e5200e98483803a6145e0ca68067c0084019f0cbb0067c0524019f0d850067c121c019f04830067c32fc019f047f0067c11f4019f07cd0067c00d4019f0cbd0067c1204019f049d0067c1ea4019f07950067c1f84019f000b0067c0d44019f09b50067c255c019f07cb0067c0134019f07cf0067c0dcc019f07a10067c0d3c019f00010067c3324019f0a1d0067c004c019f07590067c014c019f00410067c052c019f00cf0074c1e3401d306370074c010c01d30bc90074c0e2401d30a450074c16c401d30cc70074c0cbc0cb900cf81998033e019e00e983d3803a6069a05be805fc081c1589004d86c280136197a004d8010801361976004d83d0801360f32004d83ca801360fc2004d800580136090e004d824180136197e004d823f8013608fa004d83e6801360f96004d8000801361b86004d8026802fe017e00e98558803a601d2013b8664804ee1a8a013b809d80776074201dd8008807760b6a01dd80298077600b601dd803b80776167601dd80ee807ce0caa01f38416807ce128a01f380f9808260086020980228082609320209865c8082603f60209830780826063e020981198082615da065680f9c370c03e70d8500f9c121c03e7048300f9c32fc03e7087300f9c171c03e7074f00f9c195c03e7031f00f9c0c5c03e701e9027940776000201dd86c280776197a01dd865d807760f4201dd824380776090601dd807480776199201dd83cc80776197e01dd823f8077608fa01dd83e6807761a8a01dd8008807760b6a01dd802980776074201dd803b80776167601dd80a58077600b601dd81a780776180601dd805f80776156201dd8193807760d4e01dd83f080776090201dd824280776063601dd80a48077603ba01f38021807ce008a01f3865c807ce03e6020980fa80826069a020981048082e0cae020b866f82bb204130dc30104c2a9404130bf303e4407d60b8201f58372807d6114a01f58060807d609f60dbe80f9c32f403e70cbb00f9c2ac403e70d8500f9c1e8403e707a300f9c1e6403e707e100f9c000403e7048700f9c120c03e702cd00f9c0d3403e70d9f00f9c368c03e70d5500f9c0c7c113d01dd8008807760b6a01dd8029807761b0a01dd824380776090601dd865f8077608fe01dd823e80776074201dd803b80776167601dd802d80776197a01dd865d80776156201dd86e180776080e01dd83cc807760f2a01dd83f0807760dfe01dd85a28077610e601dd82e5807760e9e01dd818180776063e01dd805a807760cae01dd81828077600d601dd828580776197201dd81f98077611ee01dd824c80776173201dd849f80776109e0940809dc32f402770d85009dc008402770799009dc121c02770483009dc32fc0277047f009dc11f4027707cd009dc32ec027707cb009dc002c0277004d009dc03a402770d45009dc3324027700bf009dc0c9c027706a7009dc370c02770407009dc1e54027707e1009dc0d3c0277065b009dc04f40277031b009dc05240277013b00eec0c2403bb037100eec010c03bb004500eec32e403bb01dd00f9c082403e7008300f9c052c03e701f300fac07d4041704990105c20bc0417047b0105c1f1c0417037b0105c0df40b8901f58205807d61b8601f581f6807d604c201f580d5807d603ee01f586c6807d6165a01f5828f807d60ae201f5849f807d6127201f583e4807d6068201f5813d807d604fa01f5816a807d60aee01f58372807d612aa01f581a68338203e70dc300f9c0fb403e7019100f9c20ac03e7083500f9c098403e701f700f9c222403e70d8d00f9c2cb403e7057100f9c07d403e701f30105c24fc041707c90105c09f4041702790105c0b540ae5020986c280826197a02098193808260d4e0209865d808260002020983558082603c6020981a6808261b4e020986d58082605ce061280eec361403bb048700eec120c03bb0cc900eec32fc03bb047f00eec11f403bb07cd00eec32f403bb0cbb00eec2ac403bb032700eec1a9c03bb079900eec1e5403bb07cb00eec000403bb0dc300eec06f403bb0cdb00eec126403bb014b00eec06ac03bb01f700eec2cb403bb0da30565404f61b0a013d8243804f60906013d865f804f608fe013d832d804f6197a013d83ca804f60fc2013d81a8804f61b86013d818a804f60caa013d8356804f60406013d858d804f616b6013d858f804f61056013d82ca804f615ae013d84a78074202770dc3009dc361402770487009dc120c02770cbf009dc11fc0277065b009dc0fb402770cbd009dc1e640277047d009dc1f3402770cbb009dc351402770cc9009dc2ac402770327009dc1a9c02770469009dc1e84027707e1009dc1f2c02770001009dc04f4027701dd009dc04ec0413005b0104c2d14041308730104c172c0413031f0104c02d4041306570104c0c1404130cb90104c0fcc041308a30104c1a54041308350104c3634127d013b865d804ee0292013b865e804ee1562013b86c2804ee064e013b8353804ee0f42013b83d1804ee069e013b8000804ee090e013b8241804ee197e013b823f804ee08fa013b8240804ee090a013b8355804ee0b72013b8581804ee1452013b8062804ee0186013b8104804ee01ba013b808f804ee02a2013b8500804ee1006013b822d804ee0dba013b81dd804ee0762013b82aa804ee027605e68104c000404130d850104c32f4041303270104c1a9c04130cbb0104c1aac04130ccb0104c2ac4041304870104c120c041309df0104c2d14041307290104c078c041300b50104c122c04130da70104c18341971) (ReplayFast.packedGroup 3 0xe98416803a6197600e981a8803a6090e00e98241803a6197e00e9823f803a608fa00e983e6803a61b8600e98101803a61ace00e986a9803a615a600e9832b803a6063e00e98574803a611fa05c88067c3614019f0cbd0067c1204019f049d0067c0084019f07a90067c1e54019f07e10067c002c019f03510067c26d4019f09570067c121c019f04830067c32fc019f047f0067c11f4019f07cb0067c0134019f07cf0067c0dcc019f0cbb0067c1e84019f07cd0067c0004019f0dc30067c0524019f00cf0074c13e401d308310074c02fc01d305430074c196c01d302fd0074c04dc01d300e9009dc2f24027701dd009dc0d3402770a27009d40776074201dd81b9807760b7e01dd83b080776029e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcbb0067c1e84019f07990067c1f34019f07cb0067c0004019f0dc30067c1204019f07a90067c1274019f00cf0074c195401d30acf0074c332401d30a1d0074c351401d300530074c016c01d300770074c2ddc01d30cb90074c03a40277065b009dc0e8402770b3b009dc2e4c0277038b0465403a61b0a00e9865e803a60fc200e984a2803a60f2a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd850067c32f4019f00210067c1e54019f07e10067c002c019f03510067c26d4019f09570067c121c019f04830067c32fc019f047f0067c11f4019f004d0067c1f3c019f) (ReplayFast.packedGroup 0 0x19f))))))
def a9 : List (Nat × Nat) := [(38,0x67830014009e04e02640e2030), (95,0x72035019e0c505682a4140091), (103,0xe106783301800a004f02700e2030), (158,0x1c506a033c19a0c004f026405c02c), (250,0x1abc2e016007002000e206e028013c09204501800b404001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf58003803d6008200f5802d803d6023200f5855a803d6063e00f58662803d601ee00f584d3803d611da00f582c6803d6071200f5807d803d611620be88074c361401d304870074c120c01d30cbf0074c32ec01d300350074c32f401d303270074c1a9c01d3047f0074c11f401d307cb0074c0dcc01d3081d0074c195c01d307990074c1e5401d307e10074c0d4401d30dc30074c2d9401d308310074c02fc01d301a10074c068c01d3065b0074c225c01d302fd0074c0e8401d3082b0074c0bdc01d301ef0074c03a401eb0371007ac010c01eb0499007ac21ac01eb082f007ac11ec01eb07c7007ac0dec01eb037d007ac175c01eb008b02e2403a61b8600e986c2803a6090e00e98241803a6197e00e9832b803a6080a00e9865d803a6006a00e9823f803a608fa00e983e5803a606e600e9865e803a60b5a00e9802f803a6156a00e982e5803a6063e00e9805a803a6060a00e9865c803a607e60216806dc361401b70487006dc120c01b70cbf006dc11fc01b7047d006dc1f3401b70021006dc32f401b70cbb006dc033c01b70ab1006dc013401b707cf006dc1e6401b70795006dc1f8401b70351006dc002c01b707cb006dc000401b70dc3006dc120401b7049d006dc036c01d306550074c2b3c01d3082d0074c251401d30cc90074c287401d30d450074c004c01d3005b0074c01dc01d30ab50074c0c7c01d30d530074c183c01d3065b0074c0c5c01d3013702a64036e1b0a00db865e8036e090200db824e8036e090e00db82418036e197e00db823f8036e08fa00db83e68036e004200db865d8036e019e00db85588036e0f9600db80268036e0f9e00db81b98036e0f4200db83cc8036e000200db801a8036e01d200db86648036e143a00db83ac8036e00a600db802d8036e00ee00db806d803d616ee00f5855a803d60fce00f5807e803d6063e00f5805b803d60cae00f5807a8040e0cb6010381d08040e17260103859d8040e071608ca807ac361401eb0487007ac120c01eb0cb9007ac0fcc01eb0309007ac32f401eb0799007ac1e5401eb040b007ac2bac01eb022b007ac332c01eb0cc7007ac0b9c091500e98010803a6197600e986c2803a6090e00e98241803a6197e00e9823f803a608fa00e983e6803a6006a00e9865e803a60f5200e98191803a6090200e9824e803a6019e00e98558803a6009a00e983e7803a60f4200e983d1803a60f1600e983cc803a60f2a00e983f0803a606a200e981a7803a6001600e983e5803a6000200e986e1803a6062a00e98180803a609f200e984db803a6106200e9805f803a609d600e982a1803a60cb600e9817d803a607be00e9817e803a607b600e981ee803a6026e00e98074803d606e200f585e4803d6137600f58022803d6197200f5807a8040e059201038081804ee04ee013b82a4804ee065e013b8216804ee1092013b83cb804ee063e013b86c8804ee0ea2013b81bd804ee06c2013b82598179202070d850081c121c020704830081c32e402070cbf0081c11fc0207047d0081c1f2c020703a10081c32f4020704810081c1274020707a90081c32ec02070ab10081c0dcc020704850081c1e2c0207049f0081c040c0277005f009dc1cc402770687009dc18ec02770653009dc32c402770333009dc0bac0ac1010386c28040e090e010382418040e19720103865d8040e006a0103865e8040e0fc2010386e18040e197e0103823f8040e08fa0103855a8040e0fce0103818f8040e0cae010383cb8040e07e6010383b78040e127e010384278040e088e010384a08040e049e0282807ac361401eb0cbd007ac120401eb049d007ac121c01eb0483007ac32fc01eb047f007ac370c01eb00bf007ac196c01eb0137007ac11f401eb07cb007ac0e8401eb0149007ac0dcc01eb0001007ac121401eb0dc5007ac363c01eb05bf007ac2fac01eb067b007ac32b401eb014d007ac0e2c01eb09f9007ac03d41bad00e981d0803a606e600e9831c803a600be00e9803d803a613be00e982e5803a60baa00e9801c821aa019f0d850067c121c019f04830067c32fc019f047f0067c11f4019f07cb0067c0134019f07cf0067c0dcc019f0cbd0067c0084019f0cbb0067c1e84019f078b0067c1e64019f07950067c1f84019f03510067c002c019f07cd0067c0004019f0dc30067c1204019f04850067c255c019f09b50067c033c01d303270074c1a9c01d300e90081c195402070acf0081c251402070cc90081c35140207073d0081c040c02770041009dc016c0277088f009dc2e8c02770495009dc19bc02770c17009dc23ec0277031f009dc011c02770d53009dc22dc0cb500e98010803a6019e00e98234803a61b0a00e9865e803a60f2a00e983f0803a6001600e981a8803a6136a00e984ab803a6090e00e98241803a6197e00e9823f803a608fa00e98026803a60f9e00e9865d803a60f9a00e98000803a61b8600e98074804ee1992013b85b2804ee1062013b805f804ee0342013b80d1804ee112e013b8138804ee1a82013b8415804ee0c46013b829f804ee0ab6013b812a804ee0866013b8141804ee0a52013b84a4804ee0626013b80f7804ee15d2013b86748364201d300210074c361401d30cbd0074c033c01d303270074c1a9c01d307950074c1f8401d3000b0074c0d4401d309b50074c255c01d304870074c120c01d30cbf0074c11fc01d3047d0074c1f2c01d3004d0074c1f3c01d303730074c32ec01d307cd0074c000401d3073d0074c001c01d300410074c275c01d3088f0074c2e8c01d306570074c040c01d304950074c03a40277066f009dc26ec11f5010386978258201d300010074c32ec01d30d850074c32f401d303270074c1a9c01d304870074c120c01d30cbf0074c11fc01d3047d0074c1f3c01d307cd0074c1cf401d3005b0074c1ca401d307950074c1f8401d303510074c26d401d309570074c1e2c01d307990074c120401d304850074c132401d306930074c21fc01d304950074c040c01d309490074c305c01d3034d0074c0c7c1411) (ReplayFast.packedGroup 3 0x7cb0003c0004000f0dc30003c32f4000f00210003c0d44000f0cbb0003c1f84000f07950003c1e64000f004d0003c1f3c000f00cf0003c2ac4000f00db0003c0c9c000f06a70003c03a4000f06550003c2b3c000f082d0003c2514000f0cc90003c3514000f073d0003c001c01eb005b007ac01dc01eb0ab5007ac0c7c01eb0d53007ac183c01eb065b007ac0c5c01eb03a1007ac004401eb0cd5007ac0e2c0bad00e986c2803a6197a00e98193803a60d4e00e9865d803a6156200e98243803a6090600e9865f803a608fe00e9823e803a60f9600e981b9803a60f4200e983cc803a6000200e986e1803a6063600e9801a803a6029200e9840e803a60cae00e98202803a601d200f58664803d60e7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcbd0010c1204004304a50010c0004004300350010c05240043000b0010c28740043005b0010c020c0e15000b82488002e1b86000b818a8002e1b0a000b82438002e0906000b865f8002e08fe000b848e8002e13a2000b832d8002e0b76000b80458132a000f000b0003c3614000f04870003c120c000f0cbf0003c11fc000f047d0003c1f34000f) (ReplayFast.packedGroup 1 0x430d850010c121c004304830010c32fc0043047f0010c11f4004307cd0010c1f2c00430cc10010c1244004300450010c1fbc0043048f0010c12340043))))
def a10 : List (Nat × Nat) := [(3,0x33c1800a004f02700e2030), (5,0x71018009103881b809a03e01800bc03a00e), (16,0x67030013c09c038813406002f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf783eb803de0db200f78247803de091a00f786e1803de0e2a00f785be803de188200f7810881f4a01eb0d85007ac121c01eb0483007ac32fc01eb047f007ac11f401eb0ae7007ac254401eb0925007ac124401eb048f007ac123401eb0001007ac32f401eb0481007ac121401eb0353007ac0cac01eb064d007ac1c3c01eb07c7007ac12e401eb05fb007ac11ec01eb0c5d007ac280c01eb04db007ac04c401eb00f5007bc2ff401ef014f007bc054c01ef09fb007bc17c401ef0115007bc0e4c08ed00f58492803d6092200f58000803d61b0a00f58243803d6197a00f58077803d6022e00f5824b803d613f600f5861f803d602ea0a848070c123401c307ef0070c124401c300450070c000401c306510070c370c01c3019b0070c32f401c304810070c361401c304a50070c0a2401c304870070c120c01c30cbf0070c11fc01c3091d0070c196c01c303150070c274401c30a3b0070c1b6401c3048f0070c11f401c304850070c118401c30cf10070c0c1401c300970070c024401c300930070c0bfc01c3002d0070c141c01c30a830070c332c01c30da50070c1c3c01c30cb70070c31a401c3048b0070c1f5c01c300e1007ac2f5401eb094f007ac347401eb0aff007ac0d0c01eb01bd007ac2f7c01eb0497007ac0d1c01eb0b7d007ac1c5401eb021103e9403861b8600e1824780386080a00e1824880386000200e186c280386090e00e1865e80386090200e182428038606a600e181f2803860c9a00e182a38038601f600e1819780386053a00e1827180386092e00e181ca8038601de08168067c3614019f04870067c120c019f0cbf0067c11fc019f0dc30067c2474019f065b0067c0c54019f09d10067c11f4019f07cd0067c1244019f00450067c1fbc019f09370067c2494019f048f0067c1234019f00010067c32f4019f04810067c1214019f01e70067c1f3c019f08fd0067c0dcc019f03970067c1b5c019f0ccb0067c2c0c019f09dd0067c2cbc019f0c5d0067c03a4019f00cf0070c0d2401c30b290070c2de401c30da10070c03d401c30b830070c1d7c01c300e1007bc25dc01ef06630473403d6091a00f581cb803d6126e00f58492803d6074e00f583c0803d6079200f58435812aa01d301430382403861b0a00e1824380386090600e1865f8038608fe00e186e180386123a00e1832d8038606e600e18000803860dae00e1866580386165e00e1862e80386092200e1802280386124a00e1824780386091a00e1823e80386197a00e1824080386090a00e1806780386069200e185948038616f200e186d0803860d5e00e183af825da019f0ccb0067c0dcc019f0d850067c121c019f04830067c32fc019f047f0067c370c019f091d0067c196c019f03150067c2744019f06d90067c1244019f00450067c1fbc019f048d0067c0004019f0cbd0067c1204019f04850067c331c019f0a230067c2234019f07bd0067c0f14019f07530067c244417f1004d86c280136090e004d824180136197e004d823f801361b86004d848e801360cb6004d82488013608fa004d80c3801360996004d80f38013600f6004d85bb81f3a000f0d850003c121c000f04830003c32fc000f047f0003c11f4000f07cd0003c1f2c000f00010003c370c000f03150003c32f4000f04810003c001c009b0cc10026c1294009b004d0067c1954019f09230067c2714019f0cc90067c00a4019f00e700ea401361b0a004d865e801360902004d8003801360042004d824e80136090e004d824180136197e004d823f8013608fa004d83e6801360f96004d8660801360922004d8022801361b86004d824780136080a004d83f7801360926004d8252801360002004d82428013606a6004d801a801360292004d80268033e199200cf86848033e01ce00cf832d8033e07da00cf82058033e019e00e1806d8038600be00e1802d80386011200e182da803860b7600e185268038605fa00e1818b80386015200e1851480386165a00e1828f80386021a00e186638038606820820806dc00d401b707ef006dc171c01b70abd006dc2b4401b707d706614033e000e00cf86608033e092600cf86c28033e090e00cf82418033e197e00cf823f8033e009a00cf86848033e0cb600cf82058033e1b8600cf81f68033e197a00cf82408033e094a00cf86648033e01ce00cf80a48033e08fa00cf83e68033e006a00cf83f78033e0f9600cf80008033e019e00db802f8036e00b600db80448036e02a200db82da8036e0b7600db85268036e05fa00db818b8036e199600db828f8036e165e00db81a082962019f00010067c001c019f0cc10067c3614019f04870067c120c019f004d0067c3424019f0cbd0067c1204019f00210067c1274019f0cc90067c06d4019f04a50067c039c019f01490067c32fc019f047f0067c11f4019f07cd0067c00d4019f07cb0067c1244019f00450067c370c019f048f0067c1014019f07ef0067c1234019f0b630067c2e24019f09190067c1c2c019f03050067c024c019f00830067c0554019f06df0067c16d4019f02f90067c316c019f08710067c1514019f0ccb0067c1004019f029f0067c2cbc019f0a1f0067c125c019f018d048440136197a004d8240801361b0a004d800380136094a004d80a480136090e004d824180136197e004d823f8013608fa004d83e680136006a004d801080136093a004d83e5801361982004d824880136008a004d83f780136091a004d8000801361b86004d818a80136090a004d848e801360db2004d84e8801360cb6004d851d80136115a004d82dd8013617ee004d8044801360116004d86a8801361232004d855e801360f5a004d8182801360076004d8541801360386004d822a8013610d6004d833a801360802004d83678287a00430cbd0010c120400430d850010c129400430cc10010c121c004304830010c32fc0043047f0010c11f4004307cd0010c1f2c004300010010c370c004303150010c0384004300210026c1954009b09230026c2714009b0cc90026c00a403a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f84e8800be0922002f8022800be0fde002f8247800be091a002f8000800be0ca2002f8070800be0212002f8087800be1902002f8016800be0b7a002f8049800be0ef2002f8043800be0e82002f80068346a005b01090016c0cd4005b0cbd0016c1204005b0d850016c1294005b02890016c121c005b04830016c32fc005b047f0016c370c005b091d0016c196c005b00010016c1244005b03150016c2744005b0a3b0016c1b64005b07ef0016c24dc005b048f0016c1234005b02ff0016c00b4005f05070017c00bc00b30059004ac332c012b0da5004ac1254012b00e9004ac03d4012b0bd5004ac3474012b0aff004ac0d0c012b00f7004ac125c012b08ef004ac2f1c012b0155004ac0254121d) (ReplayFast.packedGroup 2 0x2cc103c00b302af002cc113c00b304dd002cc243400b30311002cc0d040be1002f86c2800be090e002f8241800be197e002f823f800be08fa002f83e6800be197a002f8240800be0f96002f8003800be009a002f824e800be0db2002f8252800be019e002f80e1800be0afa002f86e1800be123a002f832d800be062a))))
def a11 : List (Nat × Nat) := [(3,0x1800a004f02700e2030), (16,0x33818009e04e01c409a030), (22,0x1c407f838019a0c004c82440e206102f815809c030017807c03a00f), (23,0x38811e0600278138091038813806002f), (38,0x3880c005082440e204d01800bc03e01d), (44,0x12c07f83f41aa0cd05d82e016409903880ec05e02d), (103,0x7101c20cf060028413c09103880c005e01d), (109,0x361871023c0e006682e013804f017808003e01a), (116,0xf207103380f806e03201800bc054016)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b80088006e091e001b80f48006e0fc6001b84908006e0922001b80228006e124a001b82498006e197a001b82408006e00360027802f8009e00b60027803e8009e18ea002785b58009e148e002783c68009e093a0027828a8009e0722002781998009e0c660027839d8009e092e002781a08009e14960027868a8009e1462002784a28286200370d85000dc121c00370483000dc370c003709c5000dc33240037048f000dc07a4003707e3000dc248400370405000dc1fbc00370493000dc12440037048d000dc000400370cbf000dc11fc00370cbd000dc2d8c00370027000dc0d64003709a9000dc006c015f03050057c0754015f00f10057c125c015f069f0525400b60022002d84fa800b60922002d8022800b60fde002d8492800b6091a002d86c2800b6090e002d8241800b6197e002d823f800b608fa002d865e800b60902002d8242800b61996002d85e9800b6105e002d8597800b600f6002d8051800b60162002d823d800b60732002d8585800b60f1a002d83e3800b606fa09288013c3614004f04870013c120c004f0cc90013c370c004f01e90013c0004004f0cbd0013c2c14004f04e70013c014c004f0a4b0013c125c004f00f1035a400861b0a002182438008609060021865f8008608fe0021823e800860f9a002183f78008609220021824680086000e002183e5800860002002186e180086197a0021824080086090a00218013800860bfa0021801a80086029200218010800b6093a002d8016802be199200af8684802be0a6a00af829b802be01ce00af832d802be13a600af8048802be00be00af802d802be011200af80a8802be0b6a00af8495802be122a00af858c802be0de600af8526802be05fa00af83e3802be062e00af8033802be199600af823d802be165a00af8501802be144607ba8048c1244012300450048c123c0123048d0048c01640e15002d86c2800b6090e002d8241800b6197e002d823f800b608fa002d83e6800b6006a002d83e5800b60922002d8022800b61b86002d8247800b6080a002d83f7800b6062a002d865e800b60902002d8242800b606a6002d848e800b613a2002d82dd800b60112002d86a8800b603ce00da8013c3614004f04870013c120c004f0cbf0013c11fc004f047d0013c1f34004f07ef0013c1244004f048d0013c001c004f07cb0013c0004004f0cbd0013c1204004f04850013c1294004f002d0013c3324004f0d090013c14d4004f05370013c196c004f00910013c0224004f016b0013c05dc004f01810013c24ac004f07c70013c11ec004f00270057c332c015f0ae70057c20bc015f0b2f0057c2544015f06710057c0e64015f0d6b0057c0ce4015f03b70057c0f1c015f00af0067c0624182100af8246802be000200af8597802be073200af86c2802be090e00af8241802be197e00af823f802be08fa00af84e9802be124a00af8247802be16f200af8245802be129200af86cd802be13da00af8366802be0bbe00af83eb802be056a00af81a38157a004f0d850013c121c004f04830013c00b4004f0cc90013c1244004f0cbf0013c11fc004f047d0013c1f2c004f07cd0013c001c004f05350013c14dc004f0d090013c196c004f00910013c017c004f0b6b0013c016c004f0cbd0013c1204004f04a50013c0004004f002f0013c1274004f02870013c274c004f00270057c0114015f04930057c123c015f0dc30057c02bc019f035f0067c0024019f07370067c01cc019f06270067c0134019f05b50067c0c0c019f03250067c0724019f0d8b0067c04ac035d00af86e1802be07da00af8249802be091e00af8000802be1b0a00af8243802be197a00af8276802be161a00af817b802be092e00af841a802be033e00af86c682ee201230cbd0048c120401230d850048c1294012304870048c120c01230cbf0048c11fc0123047d0048c0004012307cd0048c33240123002f0048c1274012302870048c370c012303ed0048c009c0123031b0048c1244012300450048c1fbc012309250048c124c0123048f0048c1234012305bd0048c171c012300930048c0cd4012300590048c279c0123070b0048c003c012303750048c1bec012303430048c197c012300f10048c0be4012304970048c2ee40123025f0048c3634012301ab061a40166091a00598247801660fde0059824880166008a00598013801660b7a005980498016601220059801f80166060a005982e380166135e005985b180166126e00598492801661b86005986c280166090e0059824180166197e0059823f8016608fa0059865e8016609020059824280166010e005980268016619960059841780166165e0059823d801660f8e005981bc8016606fa00598387801660e06005981d9801660c9e0059853e80166079204b08026c316c009b07450523400be004e002f8248800be008a002f8492800be091e002f8246800be01da002f8009800be0df6002f82da800be01c6002f802d800be0106002f80498279a005b0cbd0016c1204005b0d850016c1294005b04870016c120c005b0cbf0016c11fc005b047d0016c1f34005b07cb0016c1244005b00450016c1fbc005b09250016c001c005b00010016c370c005b03150016c1214005b091d0016c1b64005b09d10016c196c005b0a3b0016c0134005b049d0016c0a24005b00cf0016c15f4005b01c30016c00bc005b007d0016c0224005b00af0016c047c005b01770016c0604005b08a90016c133c005b08810016c11b4005b000d0016c0f0c005b03470016c0254005b00590016c043c005b010b0016c00b419010095824880256091a009584d6802560de6009582778259200b30cbd002cc120400b30d85002cc129400b30dc3002cc123c00b30405002cc249400b30505002cc124c00b30491002cc123400b30001002cc121c00b30483002cc32fc00b302ff002cc141c00b30ccb002cc369400b30495002cc28e400b30c63002cc2ef400b30cc7002cc103c00b30059004ac2f54012b0715004ac2b7c012b0497004ac03bc08bd) (ReplayFast.packedGroup 3 0x1110013c1ebc004f00430013c1c3c004f0aab0013c2b9c0971002186e180086040e002181f68008619760021801a80086197a002186c2800860f32002183ca80086090e0021824180086197e0021823f8008608fa0021828180086016a002183358008612320021869f800860072002185f48008616d200218581811e200370007000dc361400370487000dc120c00370cbf000dc11fc0037047d000dc1f34003707cb000dc000400370dc3000dc0c5400370cbd000dc120400370021000dc195400370923000dc271400370cc9000dc14d400370537000dc074c0037001b0013c1294004f00290013c039c03a9001b80008006e1b0a001b82438006e0906001b86e18006e138a001b86648006e005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4870010c120c00430cbf0010c11fc0043047d0010c1f3c00430cbb0010c1f34004300350010c0c6c00430cbd0010c1e2c004307990010c1e54004303510010c370c004304810010c1214004303ed0010c081c004300210013c32e4004f0aad0013c1884004f06570013c20ac004f0cdf0013c1f9c004f02f70013c2bec004f07ad0013c1be4004f) (ReplayFast.packedGroup 0 0x10c36140043))))
def a12 : List (Nat × Nat) := [(13,0x3880c004f02700e2030), (16,0x38a11e06002b413c09804880bc04001d), (23,0xba01c4038813406002f010007c03a011), (38,0x2aa07102380e1054826412c02000f8074022006), (44,0xe204bc23c0e1060026406002f010007c03a011), (72,0x1c408f038418009903700c005e02000f807402200e), (74,0xd5e1c409701c80e206603200f806002f0150038014004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x315002bc361400af0cbd002bc1f8400af0795002bc121c00af0483002bc34c400af031f002bc330400af0775002bc255c00af0cbb002bc1e8400af00af002bc122c00af0135002bc252400af0a07002bc0d340b7d000386c28000e090e000382418000e197e0003832b8000e063e000381d08000e00fa0003802e8000e00be000381b98000e197a000383cc8000e0f2a000383ba8000e0fc2000386608000e1976000382408000e0c72000383228000e0b56000383538000e093a0003817e8000e001a000381998000e0bee000384ff8000e09da000381c58000e0ace000380018015e017a005781a08015e0c4a0057803f8176200730d85001cc121c00730483001cc32fc0073047f001cc11f4007307cb001cc196c007303a1001cc006c00730cbb001cc0524007307cd001cc00d40073031b001cc32f4007307a1001cc1e8c00730001001cc120400730485001cc2bcc00730b19001cc16ec007307c7001cc1afc0073006d001cc11ec00730cb9001cc00e400af082f002bc280c00af08b5002bc0ee400af007502e1400e61b0a00398243800e609060039865f800e600360039865d800e608fe0039823e800e60f9a0039801a800e602920039858c800e6005a0039832b800e60b7600398035800e60f96003983e7800e606e600398660800e6197a003983ba800e612ae003983d0800e60f46003983cc800e6069e00398000800e6090200398242800e6142a00398276800e60072005781b08015e11ba005782c68015e07360057824a8015e175a005782448015e0e620057839a8015e018206a68016c3614005b04870016c120c005b0cbf0016c11fc005b047d0016c32ec005b0af30016c1f1c005b047b0016c16ec005b006d0016c32f4005b07a30016c1204005b04850016c2aa4005b00670501400a606360029800d800a606a2002986c2800a6090e00298241800a6197e0029823f800a608fa002983e6800a61b8600298014800b619be002d805a800b60cae002d8556832e200530dc30014c081c005303ed0014c009c005301510014c02240053005d0014c001c005301e70014c006c00530cbb0014c052400530d850014c121c005304830014c32fc0053047f0014c11f4005307cd0014c00d4005303510014c32f400530b190014c16ec005303130014c0c5c005300290016c195c005b04050016c2d9c005b078f0016c1494005b08df0016c125c005b033d0016c0d040db9002986e1800a6040e002981f6800a61b0a00298243800a609060029865f800a608fe0029823e800a60f9e0029865e800a60036002983f0800a606a2002983ba800a61982002983ca800a6136e0029865d800a60f42002983e6800a60f960029869d800a614c2002985bf800a60c4200298347800a6065e0029824b800a610ca002981a0800a6067a05c28013c3614004f04870013c120c004f0cbf0013c11fc004f047d0013c1f2c004f00070013c079c004f07cf0013c0dcc004f001b0013c3304004f0cbd0013c1dd4004f09570013c32ec004f01490013c1e84004f07950013c1f84004f07cd0013c0004004f0dc30013c0c54004f00210013c196c004f00270014c32e4005300290016c0c7c005b0d310016c00b400af0ccb002bc122c00af00af002bc252400af0a07002bc261c00af034d002bc125400af0dc1002bc1bbc0d4d002d86c2800b6090e002d8241800b60002002d865f800b608fe002d823e800b60f96002d83e6800b60036002d865d800b60292002d8003800b603ce002d83e7800b60042002d832d800b6004e002d865c800b60636002d8014800b619be002d832b800b607e6002d86e1800b6080a002d818a800b6197a002d83f0800b60f2a002d8698800b6063e002d8240800b6090a002d83c5800b60eea002d824f800b60f42002d83cc800b61982002d81a7800b60132002d80168015e0086005784dd8015e00ae00cf82768033e093200cf817b8033e019a00cf83378033e091600cf80578033e130e00cf824a8033e014a00cf837781a9a019b03f30066c192c019b04a10066c13d4019b084f0066c23dc127d00af86c2802be197a00af83ca802be0eea00af83f0802be1b8600af818a802be090e00af8241802be1a6604888052c1f2c014b00190052c0e84014b07cf0052c0dcc014b01490052c00d4014b039b0052c241c014b014f0052c0534014b015b0052c18dc014b08dd0052c0334014b0363006c400b61b0a002d8243800b60906002d8000800b61976002d80a4800b6004e002d865c800b6006a002d80168172a01330405004cc0c1401330039004cc085c013301ef023c400b61982002d86c2800b6197a002d83ba800b612ae002d865d800b60f42002d83c5800b60fc2002d8000800b60902002d8242800b615d2002d83d7800b61292002d8503800b61666002d84c3800b60cde002d81a6800b60912002d824a800b6011e002d837781a9a00530d850014c121c005304830014c000400530cbf0014c11fc0053047d0014c1f2c005307cd0014c006c00530cbb0014c0524005307cf0014c009c00530cb90014c0e8400530cc10014c32f4005307750014c255c005300350014c1e2c005307e10014c370c005304810014c121400530ab50014c1eb400530ae90014c1ebc005309490014c1c3c0053066f0014c1f1c0053047b0014c20bc005300290016c195c005b0bf50016c2e54005b04950016c0d34005b02f30016c301c005b04890016c053c005b014d0016c05c4005b017b059e400a60742002986c2800a6090e00298241800a6197e0029823f800a608fa002983e7800a61976002980a4800a60f9a0029801a800a6197a002983cc800a6000200298286800a611fa002981cb800a615f600298554800a6008600298042800a6011600298052800a609da002985bf800a600ca00298353800a601320029800c800a6026e002981c281752004f0cbb0013c00d4004f0cbd0013c3614004f07990013c121c004f04830013c32fc004f047f0013c11f4004f00b50013c19ac004f09190013c2fdc17d1) (ReplayFast.packedGroup 3 0xcdf0013c2724004f07070013c0fec004f04010013c0d34004f0d5706d14000e1b0a0003865e8000e0036000383f08000e06a2000383ba8000e1982000383ca8000e136e0003865d8000e0292000382438000e09060003865f8000e08fe0003823e8000e0f9a0003801a8000e0636000382408000e090a000383c58000e093e000383cc8000e000e000383e58000e0002000386e18000e03ce000383e78000e004e0003802f8000e00ba000380448000e02a2000380148000e0cb60003801c8000e063e0003866f8000e016a0003832b8000e1972000382028000e07e60003802b8000e0cde000386658000e0132000380018019e0086006784dd8019e09da0067824c8019e05ee00cc802bc370c00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3510013c1dd4004f09b70013c32ec004f01490013c121c004f04830013c32fc004f047f0013c11f4004f07cd0013c00d4004f031b0013c0004004f03ed0013c081c004f0b530013c1864004f04c10013c2bd4004f06150013c0cf4004f03130013c06c4004f083f0013c2d9c004f0af90013c24fc004f07a90013c195c004f02c90013c096c004f) (ReplayFast.packedGroup 1 0x13c370c004f00070013c000c004f057d0013c066c004f04070013c006c004f0cc10013c3614004f0cbd0013c1e54004f08310013c1f84004f))))
def a13 : List (Nat × Nat) := [(1,0x70830013c09c04881c406002f), (19,0x6002b413c09c04881c406002f), (22,0x71425c0c003700f806e03001780b404e00e), (76,0x155017c0b705902a410803600f806402e004), (82,0x5d004e02600f207102f014009e04d02280c005e02d010007c02c007), (102,0x3811b64d5e0e405f02ec1700b704f026011608602d0150074036)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47d002bc1f3400af0035002bc1e8400af078b002bc1e6400af07cb002bc000400af0481002bc121400af03ed002bc017400af09af002bc015c00bf0cb9002fc00f400bf0657002fc2cfc00bf0cdd002fc1c3c00bf066f002fc1f1c00bf047b002fc20bc00bf0cdb002fc014c00bf0083002fc052c00bf0b19002fc0c4c00bf0065002fc230c00bf0577002fc316c00bf04ed002fc0cf400bf0043002fc170400bf0735002fc1e3400bf034d002fc122400bf0333066c401761b0a005d8243801760906005d8001801761992005d800d801761976005d80a480176197e005d823f8017608fa005d83e680176006a005d818d80176197a005d83d080176069e005d83e5801760002005d86e1801760902005d802d801760112005d80a880176143a005d866d801761a6e005d82dc801760b76005d835380176093a005d817e80176018a005d818b80176165a005d839a8331a00af0d85002bc121c00af0483002bc32fc00af047f002bc11f400af07cd002bc1f2c00af0045002bc332400af0cbb002bc00d400af0cbd002bc1e2c00af0799002bc330400af034f002bc120400af0485002bc26bc00af06f7002bc246400af0b1d002bc034c00af070f002bc1f1c00af047b002bc20bc00af0cdb002bc00e400af0009002bc01cc0c51003d8003800f60006003d829a800f60a6e003d80e9800f61b86003d8203800f60036003d8660800f61b0a003d865e800f60eea003d84ab800f6090e003d8241800f61992003d865d800f60292003d865f800f608fe003d823e800f60f9a003d801a800f60f42003d83cc800f60fc2003d8000800f60902003d84d7800f6007a005783d48015e093a005780cf8015e143a005780418015e0296005784958015e1632005782dd8015e0f8e005781898015e08f6005782bb8015e105e0057819e8015e168e0057826c8015e15d2005781a68015e12920b94801ec3614007b0487001ec120c007b0cbf001ec11fc007b047d001ec1f34007b09af001ec3304007b0cbd001ec1dd4007b0957001ec1e54007b07e1001ec0d44007b09b5001ec32ec007b0035001ec1e2c007b0799001ec0d3c007b07cb001ec370c007b0481001ec1214007b0027001ec2ba4007b066d001ec2b0c007b0043001ec26ec007b0039001ec332c007b082f001ec122c007b047b001ec1f1c007b037b001ec1c3c007b064b001ec3654007b0971001ec0d340b1d003984f0800e609da003981b381b7a004f05030013c1434004f023506664000e0636000386c28000e197a0003800d8000e0f2a000383ba8000e0fc2000386608000e1976000381a88000e000e000382438000e09060003865f8000e08fe0003823e8000e0f9a000383e58000e0002000384db8000e1062000380018009e0afa002785588009e004e0039832d800e60072003d818f800f619be003d805a800f6016e003d832b800f61972003d801d800f6007a005781938015e007e005786578015e1b3e005782fc8015e02ba063c801fc3304007f09490673400f60036003d8003800f60006003d82be800f60072003d818f800f61b0a003d8243800f60906003d865f800f60636003d866f800f608fe003d823e800f60f9a003d805a800f60076003d865c800f60cae003d805b800f61b86003d8203800f6197a003d865d800f61562003d8660800f60f2a003d8418800f60fc2003d81a8800f60eea003d84db800f60292003d8000800f60902003d8242800f60992003d8349800f60d4e003d824e800f617e2003d8662800f61766087e801dc361400770cbd001dc1e5400770487001dc120c00770cb9001dc32fc00770657001dc0fcc00770dc3001dc228c0077082b001dc101c00770775001dc1f840077076f001dc24fc0077084f001dc2504007702db001dc072c0dc1003986c2800e6090e00398241800e6197e0039823f800e608fa003983e5800e6004e0039832d800e6074200398003800e60006003982be800e6003600398660800e6197a003983ca800e61062003983f0800e606a2003983ba800e6136e0039865d800e60292003983e6800e6006a0039818d800e6000200398240800e6090a0039801d800e600be0039803e800e601120039808f800e602a20039858c800e615e6003982dd800e6005a003983e3800e60d7e0039832b800e608f60039865c800e6007a00398665800e6145200398417800e60072003f800c822d2007b0d85001ec121c007b0483001ec32fc007b0cbb001ec00d4007b0149001ec2c64007b002d001ec195c007b03a1001ec32f4007b07a3001ec1e64007b0001001ec1204007b0485001ec2acc007b0a15001ec00e4007b0019001ec04dc007b0687001ec0e440ba9003b86c2800ee090e003b8241800ee197e003b823f800ee08fa003b83e5800ee004e003b832d800ee0742003b83e6800ee0036003b865e800ee1976003b8001800ee1562003b8003800ee0afa003b8660800ee0f2a003b8418800ee0fc2003b81a8800ee0eea003b84db800ee0292003b801a800ee0f16003b83cc800ee0002003b8240800ee090a003b85a2800ee1576003b83d8800ee0b92003b8021800ee1376003b865c800ee0052003b832b800ee0076003d8435800f609da003d8665800f61452003d8417800f608f6003d83e3800f606fa003d8237800f602aa003d8091800f60116003d8287800e2007703a1001dc32ec00770149001dc00d400770cbd001dc36140077078b001dc000400770481001dc121400770367001dc00f400770b19001dc23ec0077067b001dc021c00770155001dc048c0077008b001dc19bc00770039001dc006400770137001dc1a1c0077039102ea400e61b0a0039865e800e61976003983d0800e61982003981a7800e6000200398240800e6090a00398353800e6093a003980fa800e617e2003980c58122a00530d850014c121c005304830014c32fc0053047f0014c11f4005307cd0014c1724005307b10014c32f4005304810014c121400530aed0014c00ec0053003f0014c2b9c00530cdd0014c1c3c0971) (ReplayFast.packedGroup 3 0x3d823f800f608fa003d83e6800f6006a003d818d800f6197a003d83d0800f60f32003d81a7800f60f96003d8000800f600ae003d832d800f60742003d85e7800f60022003d8462800f6175e003d83e3800f6116a003d869b800f61972003d823d800f600b6003d8041800f6105e003d858c800f60b76003d8554800f60072003d818b800f6168e003d832b800f608d6003d8574800f6007a005d81f9801760612005d811a8017607f2022e802bc370c00af0007002bc000c00af0537002bc101c00af001b002bc330400af0d85002bc32f400af0775002bc14d400af0957002bc1e5400af07e1002bc0d4400af09b5002bc121c00af0483002bc332400af0cbb002bc052400af0cbf002bc11fc00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d84da801761976005d83d0801760f46005d86e1801760902005d835380176093a005d81ec80176004e005d81a6801760c860db0802bc0fcc00af03ed002bc102c00af01f7002bc249c00af022d002bc1b9c00af0445002bc250400af095505c6400f61b0a003d8243800f60906003d8001800f61992003d800d800f61976003d80a4800f6197e) (ReplayFast.packedGroup 0 0x5d8660801761b0a005d865e801760eea005d84ab801760f2a005d83f08017606a2))))
def a14 : List (Nat × Nat) := [(1,0x30013c09c04881c406002f), (19,0x38a0ff06a034019a0bb05b82a4132084), (20,0x23c0c004f02700bc05a02a013c07c0370100038014004), (28,0x554037014008a03e01800bc0400170088038014004), (29,0x7141f20c005f0264074036), (30,0x30013c09c03880f806002f), (31,0x38a0ff07203801a80d006602f81760b704e026411c084), (43,0x7141c80d405f02ec1700b705682a411603a), (46,0x7142e00f807083601800bb05b82640e206e02600c005a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383f08000e0f2a000383cc8000e0f42000380018001e0caa000784a28001e105a00078003800c6063e0031869a800c61aa600318307800c61992003186a2800c60cb60031818b800c6074200318008800c60b6a00318029800c600ee003183a7800c6167600318021800c6008a0031824c800c603f60cb88003c006c000f0cc10003c3614000f0cbd0003c1e54000f04870003c120c000f0cbf0003c000c000f06550003c20b4000f07e10003c2514000f0cbb0003c1e84000f07990003c1dd4000f03510003c001c0063047f0018c11f4006307cd0018c1f2c006300010018c370c00630031002dc332400b70535002dc14dc00b70d45002dc075c00b7065b002dc0e8400b70bcf002dc004400b708b5002dc1f1c00b705b5002dc11ec00b70053002dc016c00cb00770032c20bc00cb00650033c32e400cf00450033c1bdc00cf074f0033c2ba400cf03170033c01bc00cf060f0033c2c1400cf023f032b401961b0a006582438019609060065865f8019608fe0065823e801960f9a0065865e801960036006583cc80196197600658018801961a8a00658000801960f9600658664801961b86006583ba801961982006581a8801960fc2006583ca8019600060065832a80196000e0065829a801960a6e006580eb801960cb6006580088019607420065845a801960f42006585e7801960f8e0065823d80196105e006582da8019602e6006580a58019600b6006583d1801960f160065824080196090a0065802f801960cae0065859f80196166e0065866e801960cde00658245801961a7a0065860a8019604720065856480196092a006581a68019609120065859880196186e0065809a801960d4a07f4802fc361400bf0cbd002fc1e5400bf07e1002fc330400bf0dc3002fc121c00bf0483002fc32fc00bf050d002fc07a400bf0233002fc25ec00bf0cd3002fc07ec10550031800d800c61982003186c2800c6197a003183f0800c6090e00318241800c6197e00318001800c60caa003184a2800c60f2a003183ba800c61976003181a8800c6000e0031823f800c608fa003183e6800c60f9600318000800c61b86003185ce800c6040a003184db800c60062005f865c8017e008a005f801e8017e0cb6005f85f28017e00ba005f80f38017e12ae005f869c8017e12b6005f82ca8017e080a005f86688017e062e005f84648017e05fa005f85608017e1796005f80c78017e128e005f82618017e04a6005f81fa823a200bb0d85002ec121c00bb0483002ec32fc00bb047f002ec11f400bb07cb002ec0d4400bb0cbb002ec330400bb0cbd002ec1f8400bb0775002ec1e5400bb003d002ec196c00bb07cd002ec32e400bb0045002ec26dc00bb0dc3002ec081400bb082d002ec251400bb0799002ec2ac400bb04c1002ec0bf400bb08c9002ec0c5c00bb037d002ec01bc00bb0cd1002ec154400bb07c7002ec195c00bb0313002ec11ec00bb0a7f002ec2ffc00bb038d0231400f6136e003d86e1800f6040a003d85ce800f61b0a003d8243800f60906003d865f800f608fe003d823e800f60f9a003d85d2800f61a7e003d82ca800f60f9e003d84a78074200630d850018c32f40063001b0018c1f84006303510018c1dd400630cc10018c1e54006309b70018c121c006304830018c32fc006300030018c195400630dc30018c081400630b9d0018c20b4006309450018c32ec006307a10018c1e8c0063078b0018c1e640063034f0018c001c0063047f0018c11f4006307cd0018c1f2c006300010018c1204006304850018c140c00630b970018c08e4006301ff0018c11cc006306570018c2ba40063076b0018c0c4c006301ed0018c07ac0063093f0018c20ac0063033f0018c098c006302fb0018c00f4006307cf0018c15f4006308fd0018c0dcc006303970018c0cdc006309570018c21a40063095b0018c0c84006300470018c196c00630031002ec00a400bb06fd002ec1ed400bb00a1002ec037400bb0151002ec030c00bb07a5002ec036400bb06a7002ec0f0400bb03ad002ec031c00bb09070348400c60742003186c2800c6090e00318241800c6197e0031832b800c6072e0031865e800c60f320031865d800c608fe0031823e800c613420031801880176105e005d83418017610d6005d823d801760f8e005d855380176013e005d80518017616fe005d828781a9a008f040b0023c20fc0d89003d86c2800f6197a003d800d800f60f2a003d86e1800f6090e003d8241800f6197e003d8001800f60caa003d8102800f61982003d83f0800f6128a003d8416800f608e6003d80f5800f61056003d817d800f60902003d8242800f60f46003d865d800f6173a003d811c800f60ed6003d823f800f608fa003d83e6800f615d2003d85cb800f60cae003d81a8800f60eea003d84db800f60f42003d83c5800f60f32003d8003800f60f96003d8000800f603ce003d8203800f60336003d8260800f605fa003d80d2800f6034e003d832d800f6093a003d81d0800f6026e003d801a800f60052003d803e800f602a2003d82ea800f60b86003d8188800f6067a05748014c3614005304870014c120c00530cbf0014c11fc0053047d0014c1f34005307cb0014c00a4007b004702e3400d60002003586c2800d6090e00358241800d6197e0035823f800d608fa0035865e800d6090200358242800d613420035806a800d61452003586d5800d60202003582fc800d6024e05d08001c361400070cbd0001c006c00070cbb0001c1e84000707950001c1dd4000707e10001c3304000700070001c121c000704830001c32fc0007047f0001c11f4000707cd0001c1f2c000700010001c370c0007031b0001c00d4000701490001c000c007b0cc9001ec14d4007b0537001ec101c007b01d3001ec00f400bb031f002ec337c00bb00b5002ec02dc00bb003b002ec195c00bb0cb9002ec0fcc00bb08a3002ec20ac00bb0057002ec196c00bb0011002ec34dc00bb014b002ec017400bf0bc3002fc241c00bf034d002fc2a94194d) (ReplayFast.packedGroup 3 0x1b86cf83262000f01b70003c2b8c000f0d850003c121c000f04830003c32fc000f047f0003c370c000f091d0003c196c000f09c50003c1954000f047d0003c0c04000f0c6b0003c1b64000f07d90003c124c000f04910003c123c000f048d0003c0004000f0d1f0003c32f4000f04810003c1214000f02bf0003c2524000f0b950003c30b4000f034d0003c1624000f02110003c084c000f02dd0003c1f74000f093f0003c0c24000f02230003c1f14000f08930003c364c000f049d0003c125c000f01370003c1ffc000f014f00274000e1b0a000382438000e09060003865f8000e08fe0003823e8000e0f96000380008000e1b860003818a8000e197a000383e68000e00360003865d8000e1982))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31818a800c613a20031836c800c6091e00318202800c60fb200318248800c600020031865e800c6105600318481800c60932003180c7800c6039a003180f7800c61b2600318184800c60daa003182bb800c6092e00318453800c60e860031802a800c6067a00318077800c60efa0cac800dc0764003701a7062b4001e15c60007836c8001e000e) (ReplayFast.packedGroup 1 0x3186e1800c6000e003181f8800c6036e00318571800c61b0a00318243800c609060031865f800c608fe0031823e800c6060200318635800c606e60031848e800c60cb6))))
def a15 : List (Nat × Nat) := [(1,0xc004f02700e2030), (3,0x3880e4067830013e09104201c406001d), (13,0x6783341760aa04f8244116084), (20,0x11e060027813805e02a013c07c0370100038014004), (24,0x15503880de067830013e09104502100e20510180074018004), (26,0x3f81c00cf06001c40d805e028013c09a01f00e803c018004), (30,0xe406a033c18a0c005d02bc15a09e048821009e01d), (35,0x1760ad05502a4122086), (46,0x7141c00c005d02bc13c09c04880f8060020), (47,0x38a0c005d82dc15e099)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x339000cc0fc400330031000cc006400370cf3000dc16040037076d000dc20ac0037000b000dc127400370289000dc09840037001b0021c09fc008702810021c086c008709430021c0af4008704710021c0914008707c30021c0674008702c70431400661b0a001982438006609060019865f8006608fe0019823e800660f960019800180066000e0019819c80066036e0019857180066091a001981808006618d6001981cb8006606e6001986e180066123a0019832d80066138a0019832a80066062a001984e8800660db2001984cb800660fb20019849b80066124a001982488006600020019865e80066090200198242800660032004380218016e06fe005b800b8016e0e56005b83aa8016e0d7a005b835c8016e0612005b80258016e027e005b80a18016e077e005b82f68016e101e005b83fa8016e060a0756800cc249400330493000cc361400330487000cc120c00330cbf000cc11fc0033047d000cc1f2c00330001000cc370c00330cbd000cc120400330485000cc332c00330a29000cc369400330495000cc36f400330cc7000cc103c003302e7000cc113400330b43000cc18040033042b000cc21540033049d000cc006400b700eb05fd4010e057e004380038010e091a004386c28010e090e004382418010e197e0043823f8010e08fa004381808010e18d6004381cb8010e06e6004386e18010e138a0043832a8010e123a0043818a8010e13a2004383ec8010e0926004382478010e00020043865e8010e139a004380218016e05f6005b86908016e09da005b85418016e041e005b82778016e16fa005b80428016e0bee04968018c3614006304870018c120c00630cbf0018c11fc0063047d0018c1f2c006300030018c32f4006304810018c1294006300070018c0ce4006301b70018c2b8c0063048d0018c0c0400630c6b0018c0e5c006303730018c370c0063091d0018c196c006309c50018c1954006303150018c2744006306d90018c24dc006309250018c12440063030d0018c0004006304850018c00c400b70cf3002dc367c00b7076d002dc20ac00b702fb002dc011400b705e1002dc016c00cb035b0032c0d7400cb037f0032c005c00cb072b0032c1c6c00cb06bd0032c1ae400cb004b0032c01ec00cb008b0032c0efc00cb05a90032c220400cb03ab0032c12ec00cb04b70032c1d2400cb05f506574016e0002005b86c28016e090e005b82418016e197e005b823f8016e08fa005b81808016e18d6005b86e18016e138a005b832a8016e123a005b832d8016e06e6005b865e8016e0902005b82528016e000e005b819c8016e090a005b83b68016e008a005b80db8016e19e6005b84158016e05f6005b85718016e0db2005b86cf8016e091a005b81cb8016e062a005b84e88016e061a005b823c8016e1996005b85148016e0916005b824a8016e18ca005b84f98016e0e1e0a568022c1234008b03970022c2844008b03650022c0214121d003186c2800c6090e00318241800c6197e0031823f800c608fa003183e5800c600060031865e800c6090200318252800c6000e00318571800c6091a00318180800c618d6003181cb800c606e6003186e1800c6123a0031832d800c6062a003184e8800c6132e003183ec800c6091e00318000800c6057e003180188011606fe0045800b801160e560045835c8011606120045827880116060a00458107801160bee004585be8125a00630d850018c121c006304830018c32fc0063047f0018c11f4006307cb0018c000c00630cbd0018c1204006304a50018c001c00630ae30018c0c0400630c6b0018c0dcc00630dc30018c24740063065b0018c1b64006309970018c2494006304930018c0004006304850018c00c4008b0045002dc332c00b70a29002dc369400b70495002dc03e400b70dbd002dc331c00b7040f002dc0b9c00b7044d002dc2d0c00b70adf002dc180400b7042b002dc117400b70855002dc006409390045815f801161b86004580038011607e200458246801161b0a004582438011609060045865f8011608fe0045823e8011606020045863580116072e004581b980116123a0045832d80116138a0045832a80116091e00458202801160fb20045824980116092200458000801161a3e0045865e801160902004580218011605f6004586908011609da004581078011614220045826f8011600f20045821e801160882004582658011616f6049c8021c370c008700070021c0fc4008701b70021c3614008704870021c120c00870cbf0021c11fc0087047d0021c0c0400870c6b0021c0dcc0087091d0021c196c008709c50021c1954008703150021c2744008706d90021c123c008704050021c1f64008709250021c1244008700010021c32f4008704810021c12140087082b0021c240c008704990021c063c008701cd0021c07bc00870d930021c0c24008706d50021c0034008705770021c125c008707410021c229c008707430021c1c04008700550021c01ec0087033d0021c2204008703c30021c2c440087077d0021c125416250031865e800c60902003186c2800c6094a00318003800c615c600318243800c609060031865f800c608fe0031823e800c6060200318635800c60db200318000800c61b8600318242800c60062004386658010e14520043824a8010e01d6004380778010e1b7a0043824e8010e092e0043838a8331a006303290018c32f4006304810018c3614006304a50018c0afc006300070018c1234006304870018c120c00630cbf0018c11fc0063047d0018c0c0400630c6b0018c0e5c006303730018c370c0063091d0018c196c006309c50018c1954006304910018c0004006300310021c0bec008700430022c13b4008b049d0022c2844008b00790265400c61b0a00318243800c609060031865f800c608fe003186e1800c6123a0031832d800c6093200318006800c2008702bf0021c06dc008707d90021c124c0087048f0021c1234008703cf0021c3484008702610021c073c0087020f0021c2df41415) (ReplayFast.packedGroup 3 0x143000dc16a40037080f000dc1a04003703c1000dc1fd4003700ff000dc317c09290019865e800660902001986c280066094a0019815f800661b86001980ca8006607de001980db8006615c60019836c80066123a001984e280066091e00198202800660fb20019824980066091a0019868f80066129200198616800660422001981098006609be00198293800660a5e0019852480066037e001980e0800661b120a408003c000c000f0cbd0003c1204000f0d850003c1294000f01b70003c121c000f04830003c32fc000f0dc30003c2714000f06550003c123c000f04050003c1414000f04930003c1244000f047f0003c11f4000f07cb0003c347c000f04850003c001c00330439000cc10ec0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48d000dc0e5c00370373000dc361400370487000dc120c00370cbf000dc11fc00370dc3000dc24740037065b000dc271400370655000dc1b6400370937000dc249400370491000dc00040037047d000dc32f400370481000dc1214003704e7000dc2a0c00370a11000dc0d9400370045000dc015400370085000dc027c003706d1000dc026c0037) (ReplayFast.packedGroup 0 0x3709cd000dc0bd40037))))
def a16 : List (Nat × Nat) := [(3,0x1c40600270122084038813807c030), (12,0x1c407f839018009f048821409c030), (13,0x15503880e0060024410a07103200f806001d00c803c01800a), (34,0x38806e01800bc05a02000c805001e007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3180a4800c60b7600318043800c6000200318045800c60e9600318042800c60922003183bd800c617ee00318246800c6000600318180800c618d6003181cb800c606e60031836c800c6132e0031865e800c6090200318242800c6139a00318276800c61506003183c3800c611ba003181b1800c600620043807c8010e1106004383ab8010e092a066e8018c0524006305bb0018c037c006300b30018c17f4006309370018c2494006304910018c123400630cbd0018c1204006304850018c32b4006308950018c03a4006309a30018c2b74101d000d86c280036090e000d824180036197e000d823f800361b86000d848e800360cb6000d8000800360922000d84e2800360caa000d80a48003617ee000d823e800360602000d86358003606e6000d818a8003613a2000d836c80036091a000d865e800360902000d8242800360066000d8006800c6199600318573800c6160e00318514800c61b4a0031824a800c612a200318072800c601f200318378800c61a5a00318650800c6003600318042800c60236003180a6800c61102003185fe8301200370397000dc17d400370697000dc12e40037070f0327400660926001982478006605720cfe8006c3614001b04870006c120c001b0cbf0006c370c001b09c50006c1954001b00330006c1234001b047f0006c11f4001b03010006c31ac001b03970006c0dcc001b091d0006c196c001b03150006c2744001b06d90006c2494001b04910006c123c001b0cbd0006c1204001b04850006c1a84001b07730006c21ac001b00170006c1cac001b071b0006c1ae4001b004b0006c01ec001b008b0006c16a4001b06730006c0ccc001b00930006c1924001b05f70006c0cbc001b04970006c003400330895000cc125400330cad000cc19bc0ead000d815c82752000f048d0003c3614000f04870003c120c000f0cbf0003c11fc000f047d0003c000c000f03010003c31ac000f03970003c1f2c000f03730003c370c000f091d0003c196c000f09c50003c1954000f03150003c2744000f06d90003c1244000f00010003c32f4000f04810003c1214000f04a50003c2b8c000f00070006c0bd4001b00190006c367c001b0c710006c0ce4001b076d0006c0034003705bb000dc021c00370085000dc02cc0037016f000dc1b5400370043000dc332c00370ae7000dc277400370a29000dc122c00370495000dc220c003705f5000dc27cc003708f5000dc28cc0971000d800c80036197a000d824080036090a000d86c280036090e000d824180036197e000d86e180036138a000d832a800360eda000d82528003615c6000d836c800361b3e000d817a80036091a000d823f8003608fa000d81808003618d6000d81cb8003606e6000d848e800360cb6000d818a8003613a2000d8186800360002000d802280036001a001b86658006e1606001b85148006e0916001b824a8006e0bc2001b86328006e13e6001b8387812d2001b02f50006c3614001b04870006c120c001b0cbf0006c11fc001b0dc30006c2474001b065b0006c006c001b000d02764006605ea001981e680066197a00198240800661b0a001982528006615c6001982438006609060019865f8006608fe0019823e800660602001986358006606e6001986e180066123a0019832d80066138a0019832a80066062a001984e8800660db2001983ec80066124a001982828006609260019800080066090a001981a58006600320031821d800c6067200318304800c60062005b802d801961996006585738019616060065851480196092a006586de80196198e006582078019605ce0065856f80196046200658184801960b56006580438019611020094802dc0ce400b70d85002dc121c00b70483002dc32fc00b7047f002dc370c00b7091d002dc196c00b709c5002dc195400b70315002dc274400b70491002dc000400b709cd002dc010c00b706d5002dc003400b70049002dc01ec00b70087002dc18b400b70701002dc153400b70b11002dc220400b703b5002dc04d409a1004384e68010e1b86004380ca8010e05ea004382468010e072e004381b98010e1b0a004382438010e09060043865f8010e08fe0043848e8010e0cb6004384e28010e0caa0043818a8010e13a2004382488010e00020043823e8010e197a004382408010e09ce004385418010e09de004380428010e0116004383248010e0bee004382658010e065e0043824b8010e093a004381428010e048e004381638152a00630dc30018c2474006303cd0018c2714006300190018c10ec006306090018c0ce400630cbd0018c120400630d850018c1294006302bf0018c0d2c00630ae30018c121c006304830018c32fc0063047f0018c11f4006303010018c31ac006303730018c0c54006309d10018c1b64006307d90018c2494006305050018c124c0063030d0018c0004006304850018c00c400870ccb0021c2c0c008709dd0021c28a400870da50021c1254008705e10021c03e400870dbd0021c044c00870ca10021c331c0087040f0021c0b9c0087044d0021c2b7c0087087b0021c08c400870c4b0021c0c24008703eb0021c16ac008709410021c04740087032d0021c17a40bb50031817a800c6091a003181cb800c606e6003186c2800c6090e00318241800c6197e0031823f800c61b860031848e800c60cb6003184e2800c60caa0031836c800c6126e00318249800c600020031823e800c61a3e003184e6800c6003600318006800c609ce00318541800c61422003181b2800c6008a0031804f800c60136003181a1800c6068a003182af800c605ce003182c4814ca00370d85000dc121c00370483000dc32fc0037047f000dc370c0037091d000dc196c003709c5000dc195400370315000dc2744003706d9000dc124400370001000dc32f400370481000dc12140037001b0018c1b5400630aaf0018c0124006300550018c01ec006300870018c05a4006307010018c1534006308810018c0f0c00630dbf0018c202400630b550018c272c0929) (ReplayFast.packedGroup 3 0x5b84358016e002e005b835c8016e0c92005b82fb8016e065e005b83c48125a00870d850021c121c008704830021c32fc00870dc30021c2714008706550021c001c008701490021c11fc0087091d0021c196c0087047d0021c000c008703010021c31ac008703150021c2744008706d90021c1244008707cb0021c000400870cbd0021c1204008704850021c00640087000d0021c1dec008705bb0021c0554008701230021c00c400870ccb0021c2b9c00870a290021c3694008704950021c2544008700e50021c301400870b3105fe400c61b0a00318243800c609060031865f800c608fe0031823e800c60f96003186e1800c6123a0031832d800c6062a003184e8800c6138a0031832a800c6000e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b82498016e107a005b86798016e0f8a005b82468016e08fe005b823e8016e0602005b86358016e072e005b81b98016e123a005b832d8016e0db2005b83ec8016e0002005b865e8016e0902005b82428016e03ca005b82d08016e1bce005b85498016e060a005b81a68016e1b42005b86ce8016e054e005b83378016e1996005b83388016e0ee6) (ReplayFast.packedGroup 0 0x5b86c28016e090e005b82418016e197e005b86e18016e138a005b832a8016e0066))))
def a17 : List (Nat × Nat) := [(3,0xe20300138091038813807c030), (6,0xe203fc1c00c004f82440e204f01f00c003a00f), (12,0x3880ff070827c122084), (13,0xd5e11803901840b405802a00dc04001900a002800c004), (24,0xaa81c4070030013809103880f806000e), (33,0x1c407f830013809104201c407c030), (45,0x1c407f038418009f04882100e204f018007401e00a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd0033c2c0c00cf031b0033c24dc00cf09250033c124400cf065b0033c1afc00cf09f50033c004400cf0c590033c21ac00cf082f0033c1af400cf047b0033c0f1400cf07c70033c2de400cf01470269401961b0a006582438019609060065865f8019608fe0065823e8019613a60065866580196092a00658246801961316006583e780196072e006581b98019600020065865e801960902006582428019600620065802d801960916006586d080196028e006580af801960f72006580328019e1a56006784f98019e105e0067823d8019e0f8e006783878019e09a6006783318019e010a006780598019e02de006783968019e113a0a328032c2c0c00cb0b070032c123400cb07cf0032c0e5c00cb09370032c124c00cb04910032c0df400cb00a90032c020400cb084702624016e1b0a005b82438016e0906005b865f8016e08fe005b823e8016e13a6005b824a8016e1316005b83e78016e06e6005b80008016e1b86005b865e8016e0902005b81a58016e14ea005b85bc8016e1446005b81e28016e00b60065824e80196183e0065824b801961746006580b3818fa00b7013304264005e00060017841d8005e091a001786c28005e090e001782418005e197e0017823f8005e08fa001784c58005e0f9e001781cb8005e0f96001781b98005e0fb2001784928005e0922001780008005e1b86001784e68005e0f8e0017823d8005e002e005b864e8016e0cb6005b80188016e1172005b86078016e0d52005b80078016e164a005b848b8016e0612005b81828168200630dc30018c3614006304870018c32f4006304810018c03c4006300ed0018c125c00630c1f024e4005e10760017818d8005e091a001786c28005e090e001782418005e197e0017823f8005e08fa001784c58005e0f9e001781cb8005e06e60017815b8005e0fb2001780008005e003a001780118005e0cfa0017862d8005e001a0017800b800c600a600318020800c61a260031836d800c6060a05a0800bc3614002f0487000bc120c002f0cbf000bc11fc002f047d000bc262c002f07cf000bc1aa4002f0001000bc370c002f0cbd000bc1204002f05a7000bc2c34002f00ed000bc125c002f0c1f024e40036091a000d81cb80036124a000d82488003608fe000d832d800360d7e000d83c1800360e56000d818280036061207dc8005c20ec0017048d0005c0e5c001703730005c1f64001700530005c010400170d130005c1b6c0017030502f64001e0922000780018001e1b0a000782438001e09060007865f8001e08fe0007823e8001e0f96000780008001e1b860007818a8001e197a000782408001e090a000781808001e138a0007848e8001e0db2000784e88001e18d60007832a8001e0cb6000780038002e0292000b800b8002e001a000b83bd8002e0b76000b80aa8002e0246000b8005800c60062005b85148016e1b4a005b86658016e15ce005b80728016e180a005b824a8016e12a2005b859882ff200170d850005c32f4001704810005c121c001704830005c32fc00170dc30005c2714001706550005c05240017000d0005c002c00b7049d002dc247400b70315002dc274400b705bb002dc05e400b7016f002dc02cc00b7008b002dc055400b70185002dc021400b70491002dc11fc00b7065b002dc1dec00b702f5002dc000400b70bf7002dc17f400b7048d002dc11f400b70301002dc31ac00b70397002dc0dcc00b706d9002dc121400b701e5002dc02e400b70293002dc256400b7005b0032c332c00cb0ae70032c277400cb04950032c019400cf048b0033c368400cf0d2b0033c27cc00cf08bf0033c23d400cf0a33025c40196092a00658492801960922006581a58019615c2006585728019614460065809a801961ada00658371801960c3e006580948259200b70dc3002dc065400b70293002dc06b400b701e5002dc150400b702f5002dc123400b70d85002dc121c00b70483002dc32fc00b7047f002dc11f400b70301002dc31ac00b70397002dc1b6400b707d9002dc141400b7048f002dc347c00b70cbd002dc273400b704ed002dc2a0c00b70787002dc17dc00b7032f002dc125c00b709d5002dc14f400b7065d002dc092400b70dc702c14003605ea000d86c280036090e000d824180036197e000d823f800361b86000d848e800360cb6000d84e2800360caa000d823e800360602000d8635800360db2000d824880036091a000d800080036197a000d824080036090a000d817f800360ee6000d866580036092a000d802180036093a000d80d6800360066000d80068016e1452005b84d58016e0916005b80af81baa008701490021c132c0087015304834005e1b0a001782438005e09060017865f8005e1b86001784e28005e0caa001780038005e02920017823f8005e08fa001780018005e0602001786358005e123a0017818a8005e13a20017836c8005e091a001783e58005e197a001782408005e090a0017841e8005e0086001786798005e10560017800b8016e0b76005b80058016e093a005b80d38016e0066005b86cf8016e0062005b86658016e0916005b862a81252006701e50019c0a4c1065001780218005e1b0a001782438005e09060017865f8005e08fe001786e18005e123a0017832d8005e000e001780008005e09220017823e8005e0f96001784e28005e0caa001780a48005e17ee001782468005e0006001781808005e18d6001781cb8005e062a001784e88005e0db20017865e8005e0902001782428005e00b6001786cf8005e18e20017819c8005e002e00338665800ce15ce00338583800ce09160033824a800ce18aa003384f982692002f0d85000bc121c002f0483000bc32fc002f0dc3000bc2714002f0655000bc00cc002f048d000bc0e5c002f0373000bc11fc002f091d000bc196c002f0315000bc2744002f0491000bc123c002f047d000bc32f4002f06a1000bc1dcc002f086b000bc005c00cb071b0032c1ae400cb008b0032c19cc00cb03130032c024c00cb0b7d0032c17dc092d) (ReplayFast.packedGroup 3 0xd850009c121c002704830009c32fc0027047f0009c11f4002700030009c262c002707cf0009c0e5c002707cb0009c0dcc002700070009c3324002700010009c370c00270013000bc2734002f00170018c1f1c006302f50018c11ec0063067d0018c303c00630c9d0018c00c40cb5001382468004e1b0a001382438004e09060013865f8004e08fe0013823e8004e1316001383e78004e072e001381b98004e13a6001382498004e0922001382478004e0002001386e18004e197a001382408004e19960013824a8004e00ce0013802d8004e00ca001382458004e1b42001380a38004e0f360013824b8004e183e0013824e8004e0026006b823a801ae02fa006b80418303200cf047f0033c11f400cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30018c262c006307cf0018c0e5c006307cb0018c0dcc00630cbd0018c1204006304a50018c1244006300010018c122c0063086f0018c1e6c006304970018c309c006307150018c2dcc0063049d0018c0be4006300ed0018c041c006307330018c211c1409001782478005e03d20017848d8005e14ee001785ba8005e03be0c288009c12340027) (ReplayFast.packedGroup 1 0x63048f0018c370c006301e90018c123400630d850018c121c006304830018c32fc0063047f0018c11f40063))))
def a18 : List (Nat × Nat) := [(3,0x71018009c04881c407c030), (5,0x2aa07102220ff067827c10802000e8064022005), (6,0x6340e2037815c0ac04f823806002000e8064022005), (9,0x1c4070833c18009c03880f806002f), (11,0x7101fe0cf05782a414209f), (24,0x1dac3880fe070830015e09c03c81c409c0300168088022004), (25,0x38419a0a904f824411c08c), (33,0x79038813c09a03b01800bc05a01d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f0018c196c006309230018c0fb40063040b0018c0074006300230018c19f4006304e70018c0dd4006300130018c2c2400630b230018c0f94006304dd0018c344400630c910018c2ce41b45001382478004e038a001382498004e0002001386e18004e1b0a001382438004e197a001386898004e0f8a001380298004e0322001380f78004e161a001382f78125a000b0cbd0002c1204000b0d850002c1294000b04870002c120c000b00070002c3324000b048d0002c000c000b0cbf0002c11fc000b047d0002c1f2c000b00010002c370c000b03150002c1214000b098b0002c274c000b07cf0002c004c000b06550002c248c000b00170002c001400630ccb0018c2c1c00630bd30018c12540063048b0018c3684006300a30018c02c40063016d0018c00c4008308f50020c0dec00830c9f051940016091e000586e1800161b0a000582438001609060005865f80016197a0005824080016094a00058009800160caa000580f480016091a0005823f8001608fa00058001800161316000583e780016072e000583e58001606e600058003800161992000584e6800160f8e0005823d80016000a0041817a801060082004986078012601e20049824b801260332004985b98309a008300050020c0bd400830dc30020c000c00830cbd0020c120400830d850020c1294008304870020c120c00830cbf0020c004c008306550020c005c0083047f0020c11f4008307cb0020c001c00830cc90020c0c54008309230020c0044008301b90020c262c008307cf0020c0dcc008309d30020c2494008304930020c1244008300010020c1214008304c90020c1a4c008300410024c2cbc00930bd90024c329c00930cab0024c103c0093004b0024c1b540093036d0024c012400cb007b0032c02b400cb01070032c153400cb046d0032c127400cb03410032c0d1c00cb02ab0032c24bc00cb08550032c113c00cb094505094012e139a004b82468012e1b0a004b82438012e0906004b865f8012e08fe004b823e8012e0f9e004b81cb8012e126e004b84928012e0922004b80008012e197a004b82408012e090a004b82768012e108e004b85088012e06ca004b803c8012e013e004b85888012e1626004b80b18026a008300050020c0bd4008309cd0020c370c008300030020c32f4008304810020c3614008304a50020c121c008304830020c32fc008300130020c1954008300170020c11fc0083047d0020c1f2c008300070020c3324008303150020c248c008300110020c262c008307cf0020c0dcc008309d30020c2494008304910020c1234008300010020c1214008300310020c0d540083005b0020c27dc008306d50020c2abc0083036d0020c01240083007b0020c05a4008301070020c0e4c0083054d0020c1c0400830b110020c2c4c0083049d0020c1444008303410020c0d1c0083034d0020c1e141b39001782478005e03d2001782498005e0922001781698005e16ea00178112834a2000b0d850002c121c000b04830002c32fc000b047f0002c11f4000b07cb0002c001c000b0cc90002c370c000b03150002c32f4000b04810002c1294000b00130002c248c000b00110002c1954000b00030002c262c000b07cf0002c2494000b04930002c1244000b00010002c005c000b00410002c001400970b250025c16dc009700a70025c01dc0e35004186c280106090e0041824180106197e0041823f8010608fa004184e6801060f8e0041823d80106091e004186e18010603d200418246801061316004183e780106072e004181b980106197a0041824080106094a0041800080106181e0041807880106092e004186138010616e60041817c801060326004182db8010608f200418020817ca002f0d85000bc121c002f0483000bc32fc002f047f000bc11f4002f07cb000bc001c002f0cc9000bc370c002f0315000bc32f4002f0481000bc1294002f0013000bc248c002f0011000bc123c002f0655000bc07a4002f0003000bc06e4002f048d000bc262c002f07cf000bc0e5c002f0373000bc0adc002f07d9000bc2494002f0493000bc1244002f030d000bc0004002f00170025c0d5c009703590025c00140097037f0025c178c009706b90025c02ec009706db0025c16cc009703050025c1f74009703090025c088c00970d130025c24ec00970c0b0025c25e4009701070025c18ac009700f10025c0ea4009703390025c13f40749001786e18005e00060017865e8005e0902001786c28005e094a001782438005e09060017865f8005e00260017832a8005e1ac60017800b8012e091e004b80f48012e062a004b84918012e08fe004b823e8012e1316004b83e78012e056e004b84e98012e000e004b86648012e0fb2004b82498012e0922004b83e58012e0002004b82428012e0992004b83498012e06a6004b80328012e165e004b85ec8012e194e004b83378012e081e004b80258019e05f60067836a8019e1206006780838019e0446006781138019e093a006784bc8019e055608548025c124c0097040f0025c1234009703970025c0dcc009709250025c1244009706a90025c13b4009704990025c2844009703650025c0764009707770025c0154009706bb0025c2c9c00970b8f0025c012c0c99006586e18019600060065865e801960902006586c280196094a006582438019609060065865f8019600260065832a801961ac60065800b80196139a0065823f8019608fa006583e580196000e0065866480196062a00658491801960022006584c5801960f9e006581b980196092200658247801960002006580188019600b6006581af801960daa0065823c8019600aa006580e6801961746006584428125a00b70cbd002dc120400b70485002dc0d5400b709f7002dc273400b7048d002dc361400b70487002dc120c00b70cbf002dc11fc00b7047d002dc1f3c00b70397002dc24dc00b70925002dc124400b70001002dc13b400b70847002dc284400b70365002dc01e400b7009f002dc2c4400b70b13002dc05840135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc53058440106091e004180e2801061b8600418202801060926004180f480106002e0041843e801060082004980248012e07de004b80cb8012e07c6004b859c8012e0aee004b82a38012e088606468024c123c009301c50024c370c0093087d0024c005c009301e90024c1f64009304930024c20ac009307c50024c07ec00930b090024c2db4009309790024c0f94009304390024c0fc400930b39025e40106091e004180e28010610fa0041800b8010603d2004183ec801060926004180c8801060a520041812a8010604ae0041825e801060e2e004184be8010603fa09788018c0bfc00630dc30018c123c006304050018c1414006304930018c0c5400630d850018c121c006304830018c32fc0063) (ReplayFast.packedGroup 2 0x3b0925000ec1244003b048f000ec1234003b0001000ec370c003b0d85000ec121c003b0483000ec32fc003b0cbd000ec0bfc003b0031000ec0c64003b0041000ec1954003b06bf000ec0074004700230024c19f4009307df0024c1cac009304e70024c2c34009303090024c125c0093))))
def a19 : List (Nat × Nat) := [(2,0xe2038418009c038813807c030), (9,0x2aa071019e0c004f826c13208e04201c406002f00e805002200a), (11,0x3880ff06782bc15209f), (14,0x5540e2038019e0c004f82640e203e018007402200f), (32,0xe2033c1800af04f826411c011), (45,0x1da8aa81c406002600f207101f00c005a0140078030014004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2384968008e066a0023815e8008e003a0023832d8008e06fe0023835c8008e0db6002381828008e012e002384808008e0e560023830d8008e1276002380548008e02fe002380798008e0bd60cae800ec370c003b048f000ec1014003b0003000ec1f64003b0505000ec124c003b03ed000ec102c003b07c3000ec0074004707db0011c1f2400470b390011c10ac004700230025c10e4009702c50025c0b2c139d002386e18008e091e002382028008e091a0023864c8008e069a002382b28008e101a00238109825f2003b0493000ec102c003b0dc3000ec123c003b0405000ec000c003b07d9000ec1414003b0d1f000ec367c003b0585000ec31c4003b0439000ec10ec003b0a51000ec1144003b04bd000ec10ac003b0887000ec20ac003b07c5000ec07dc003b0231000ec1ba4003b02cb02bf4004e000e001380028004e0012001382c58004e197a001382408004e1b0a001382528004e090e001382418004e1992001382498004e091e001380018004e1b860013865f8004e1a3e0013833e8004e0caa001384908004e002e001380098007607de001d800e8008e0fb6002383e48008e1672002386418008e07d60c38800ec3614003b0487000ec120c003b0cbf000ec11fc003b047d000ec1f2c003b0007000ec3324003b0dc3000ec0c54003b067d000ec248c003b0011000ec1f3c003b0373000ec1244003b048f000ec1234003b0001000ec32f4003b0481000ec1214003b0d9f000ec31c4003b0db5000ec0ce4003b001d0011c1b5400470aaf0011c0154004701690011c05fc004708c70011c272c00470c6d065740076091a001d86c280076090e001d824180076197e001d823f8007608fa001d83e780076072e001d84e6800760f8e001d823d800760002001d827680076108a001d802d800761422001d81b280076013e0a808009c370c002700030009c32f4002704810009c3614002704a50009c121c002704830009c32fc002700070009c33240027067d0009c1954002700170009c2484002703150009c248c002702ff0009c0014002700090009c162c0027047f0009c11f4002707cf0009c123c002704050009c1f64002709250009c1414002704930009c12440027048d0009c1f2c002700010009c347c002708990009c260c002703350009c0af400270013000ec1f6c003b07c9000ec320c003b040f000ec0fc4003b02c5000ec3494003b07c3000ec158c003b049d000ec084c003b0107000ec2404171d001386c28004e090e001382418004e197e0013823f8004e08fa001383e58004e000e001386648004e1b860013818a8004e0cfa001384918004e0022001382478004e0caa001380f48004e091a001383e78004e072e001381b98004e080a001380018004e00020013865e8004e1b3e001386388004e189e001386da8004e08720013821d8004e07e20013824b8004e097a001385c38004e10fa001384438004e05f20013841b8004e060a0013823c8004e0b5e0013817d8004e06ca0013804f8004e1502005a8004c001400130cbd0004c120400130d850004c1294001304870004c120c001300070004c33240013048f0004c000c00130cbf0004c11fc0013047d0004c1f2c001300010004c370c0013001d0004c012c0013083b0004c00c4001300090009c010400270c530009c0d64002703750009c1954002704970009c004c004700f10011c1d8c00470b230011c014c004700770011c008c00cb074b032d4012e1b0a004b82438012e0906004b865f8012e08fe004b823e8012e0f96004b80018012e000e004b86648012e197a004b82408012e094a004b80028012e003a004b82478012e038a004b86e18012e080a004b82498012e0002004b868f8012e090a004b81f78012e032e004b81f18012e0a8e004b80248012e1672004b86cf8012e18e2004b821c8012e0672004b83238012e10fa004b832a8012e0eda004b84598012e0106004b8025801960cb6006582b7801960022006582ba801960c66006581638125a00970dc30025c065c009700010025c362c00970d690025c0bf40b690049824780126038a004986e180126080a004981f180126032e004982a38012607de0049865e801260902004986c280126094a00498243801260906004986648012609260049824880126091a004981868012600020049865f8012608fe0049853b801260caa004980248012e0cb6004b835f8012e14f6004b80088012e0626004b81088012e0ef2004b847c8012e0116004b80798012e01e2004b80768012e13de004b824b8012e147a004b824e8012e026a004b86298012e19120cb08024c370c009301970024c0fbc0093048f0024c1014009305050024c124c009300010024c3614009304870024c120c00930cbf0024c11fc0093047d0024c347c0093040b0024c33d400930d8b0024c1f0c009309330024c306400930d690024c11240093043f0024c0bf4009305890024c1fe4009305b50024c3434009303130024c020c0093034302ee40026003a0009849280026092200098247800260002000986e1800261b0a000982438002609060009865f8002608fe0009865e8002609020009824280026107600098020800260caa00098004801260062004986298012600460049824b801260cb60049835f8012601e200498008801260eba00498462801260702076c8018c20ec0063048f0018c0714006304930018c2c24006301db0018c1f14006309410018c0644006301ef0018c09540a51002382498008e0816002386e18008e07da002382478008e080a002382828008e07ca002386888008e09ba0023859c8008e1b460c988004c3614001304870004c120c00130cbf0004c20ec001300410004c19540013048f0004c071400130dc30004c1014001307d90004c1414001304930004c12440013047f0004c32f400130b230004c34840013021d0004c1f14001304990004c0644001301ef0004c0024004705ef0011c2c54004704970011c0f94004706330011c2d2c004700770011c294c0f85) (ReplayFast.packedGroup 4 0x1300050004c32f4001304810004c3614001304a50004c121c001304830004c001c00130cc90004c000c001307d90004c2494001304910004c123400130cbf0004c11fc0013047d0004c1f2c001300010004c2734001307c70004c11ec001300090007c1f3c001f058b0007c0dcc001f03970007c003c004700230025c22e400970c0f0025c1aa4009702f50025c2c94009706cb0025c20ec0097030504804008e0002002386e18008e1b0a002382438008e197a002382408008e090a002382648008e01e6002380788008e01da002382548008e092e0023824e8008e0cde002380098008e10de0023838a8008e1932002386cf8008e0fb60c8a8009c1f64002704930009c12440027048f0009c123400270dc30009c3614002704870009c120c00270cbf0009c11fc0027092d0009c0afc002700170009c0f2c002703ef0009c0664002702490009c1954002706110009c32740027065b0009c102c0027071d0009c20d4002709530009c24fc00270b870009c185c00270ba70009c1334002704490009c08440027022503e94003e091a000f86c28003e090e000f82418003e197e000f823f8003e08fa000f80048003e0f9e000f81cb8003e000e000f80028003e0b16000f865e8003e0902000f82528003e1992000f80018003e0fb2000f84928003e0926000f82488003e091e000f83e58003e0002000f817f8003e0026000f817a8003e001e0023844c8008e1306))
def a20 : List (Nat × Nat) := [(4,0x2aa071018009c038813807c030), (9,0x2aa07101fe0e006783341920c0050027c06002000e806402200e), (14,0x1c407f03801be0d606a830015a09c04201c4060011), (24,0x7101a80cf054827c132084), (36,0x3880ff070030013e09904802140e204e01f00c003a00e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3000fc262c003f07cf000fc0e5c003f07cb000fc0dcc003f09d3000fc001c003f0cc9000fc0014003f00e7000fc1f64003f0493000fc123c003f0001000fc370c003f0315000fc347c003f0cbd000fc1204003f02b9000fc0074003f001f0012c332c004b09dd0012c2cbc004b0bd70012c1224004b0a230012c1d64004b03c50012c1274004b00490012c196c004b09230012c0094009703ed0025c06cc009701490025c363400970b350025c125c0097019905dc4012609220049845c80126091a004981cb8012606e60049849b80126124a004984fa8012600220049843580126095a05b48012c3614004b0cbd0012c1204004b04870012c120c004b0cbf0012c11fc004b047d0012c1f2c004b00010012c000c004b00070012c3324004b00050012c039c004b001d0012c262c004b07cf0012c0dcc004b02b90012c1f64004b0d1f0012c007c004b0ccb0012c2f5c004b04890012c1d64004b049d0012c274c004b0a230012c2cbc004b048d0012c0e5c004b048f0012c370c004b03150012c196c004b09230012c0524004b0b350012c125c004b00250024c10ec00930bb90024c0be4009306cb0024c024c0dbd00258002800961b860025818a800961b0a002582438009609060025865f800961246002580a48009608fe0025832d8009608fa002584e98009600060025815c800960fb20025868f800960f9600258003800961992002584c5800960f9e002580008009601ce0025800e80096003e002586658009617ae0025851180096165e0025824480096078a002582488009606e60025837a80096091a002583de8009615ce002584a88009609260025824780096197a0025824080096090a002581a9800961ac200258326800961aea0764800fc1234003f0397000fc0dcc003f00e7000fc1244003f048f000fc0004003f0dc3000fc3614003f0487000fc120c003f0cbf000fc11fc003f047d000fc32f4003f0481000fc1d6c003f0c7f000fc16e4003f06cb000fc014c003f0077000fc020c003f0093000fc2cac003f074b000fc2c6416b9001d8246800761b0a001d8243800760906001d865f8007608fe001d823e800761316001d83e780076072e001d81b980076126e001d8492800761b86001d818a8007605fe001d801580076003e001d8012800760caa001d8491800761b76001d84fa8007610d6001d85ac800760012001d86658007617a6001d866380076165e001d81e2812ba001300110004c009400130c850004c014c001300770633400161b0a0005824380016090600058003800161992000586e180016091e00058202800160a0a00058249800160922000582468001600060005865f8001608fe0005823e800160f960005800080016197a0005824080016090a0005825280016000a00098004800761996001d857380076160e001d85818007613ba001d85148007601e6001d85aa80076003a0049817f801260372004980dd8012610760049832a8012607de004980248012e0916004b84378012e191e004b80a38012e081e004b821c8012e089a004b84628012e0806004b83928012e0cb6004b81818012e07a2004b83e78012e12fe004b81cb8012e134e004b82668125a00930dc30024c0fbc00930d850024c121c009304830024c32fc009306550024c332c0093047f0024c11f400930cbd0024c1204009304850024c28a400930b550024c3324009300f30024c2774009304a50024c123c009304050024c12440093048d0024c0004009300490025c1f3c009703730025c0e5c009709a70025c125c009701990025c012c00ab065b002ac29ec00ab06bf002ac316400ab031304084012e197a004b86c28012e090e004b81b98012e0906004b865f8012e08fe004b823e8012e0902004b82428012e1452004b82468012e072e004b84d38012e092e004b86658012e00960055824a80156188a005584cd801560d6600558663801560eb2049c8025c0dcc00970d850025c121c009704830025c32fc0097047f0025c11f400970cbd0025c1204009704850025c28a4009709250025c370c009709ab0025c36f4009706ed0025c331c0097049d0025c1c541ae1001d85aa800761b86001d824780076080a001d8001800760fb2001d8282800760926001d8000800760046001d82458007610de001d864780076081e001d81f880076089a001d820180076003a004b83928012e07d6004b82c58012e1286004b84ae8012e0a5e004b80ed8012e039e0940800ec124c003b040f000ec1414003b0dc3000ec323c003b03f1000ec123c003b0405000ec1134003b0403000ec0c0c003b0d85000ec121c003b0483000ec3324003b00f3000ec1244003b0003000ec32fc003b047f000ec11f4003b07cb000ec0004003b0cbd000ec1204003b0485000ec00c4003b07cf000ec162c003b0601000ec2efc003b0899000ec1064003b032b000ec0cd4003b001d0025c31ec009708170025c196c0097070f0025c27d4097100318249800c6081e00318247800c6080a00318282800c609ba00308011c3614004704870011c120c00470cc90011c370c0047048f0011c1014004707d90011c124c004704910011c32fc0047047f0011c11f4004707cb0011c0afc004700170011c19540047000f0011c008c009707cf0025c162c009708010025c14bc009701db0025c0874009701cf0025c250400970de90025c112c1899002386e18008e07de0023815f8008e091e002382028008e0fb2002382828008e0926002382488008e091a002380e28008e0d36002380cb8008e07c6002381138008e03b60023810e8008e1896002382a38008e0f86002384b38008e162a002381088008e131e0023822681f4a001f0dc30007c005c001f02bf0007c123c001f04050007c1414001f04930007c1244001f0d1f0007c2264001f058b0007c0714001f069b0007c00c4001f021d0007c1f14001f0c530007c0f94001f0c430007c3444001f08870007c0644001f01ef0007c151c001f0a490007c1f0c001f08e30007c0fb40add) (ReplayFast.packedGroup 3 0x4b81cb8012e091e004b83658012e012606de8024c1234009303970024c0dcc009300e70024c12440093048f0024c000400930dc30024c0c5400930d850024c121c009304830024c32fc0093047f0024c11f40093075b0024c31fc009305b90024c1b2c009300530024c01dc009300830024c024c0093074b0024c2c6412450025807380096124a0025824980096092200258246800960002002586e180096062a002586c280096090e0025824180096197e0025823f8009608fa00258015800961246002580048009617a6002586658009600f6002580c180096165e002586d0800960916002585c78009601560804800fc1234003f0d85000fc121c003f0483000fc32fc003f047f000fc11f4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b80008016e1b86005b818a8016e1b0a005b82438016e0906005b865f8016e08fe005b865e8016e0902005b832d8016e1246005b81f68016e0096005b817c8016e0c22005b84bf8016e00aa005b85c38016e1772005b81898016e093a005b858c8016e010607b6802ac103c00ab01f9002ac309400ab051f002ac0c2400ab02fd037f4012e091a) (ReplayFast.packedGroup 0 0x5b81b98016e01ce005b84928016e0a0a005b82498016e091e))))
def a21 : List (Nat × Nat) := [(2,0x71018009c038813807c030), (4,0x155038805002780c005a02000e806402200f), (7,0x3880ff070033c18009f04e024011c084), (14,0xe203fc1c20c004f814009e030010007402200f), (15,0xe203fc1c20c004e01c407c030), (17,0x7101fe0e0067830013e09c0480238100030), (18,0xe203f81c20c0038813c07c03000e806402200f), (24,0xe203f419e0a9052027c132084), (36,0x15503880c0038813c07c03000e806402200e), (37,0xe201b80a003e01800bc04001900a004401c008), (42,0x7e83b01d60be05d82c815a0a402800f006002000e805002200e), (45,0xe203f41c20c906002f80e206e02780f806002c00e806402200e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7c30035c1bb400d7094d0035c2c5400d7049d0035c1a6c00d701f10035c06cc00d702230035c254c0a3d00658000801961b0a006582438019609060065865f8019608fe0065823e801960f960065800180196000e0065866480196000a0065807380196003e00658015801960cb6006586e180196062a006584918019602920065802d8019619960065865e80196090200658242801961452006585aa801960926006582058019607da006582fe80196091e00658202801960a0a006582468019600ca006b84cd801ae09ba006b824a801ae00ce006b818b801ae03f2006b860e801ae162e006b80aa801ae0fd204968033c124c00cf02e70033c123c00cf04050033c1f6400cf05050033c21ec00cf02310033c250400cf07c50033c0b7c110d006586c280196090e0065824180196197e0065823f8019608fa0065865e801960902006582428019614520065866580196092600658205801961b8600658490801960fb20065824780196061a0065868f80196198e006580328019e08720067821d8019e1a22006782c98019e129a0067852e8019e1a1a006781768019e0b120067851f8250200cb04930032c102c00cb0dc30032c248400cb07d90032c123c00cb09890032c123400cb00010032c361400cb04870032c32f400cb0d6f0032c35cc00cb04950032c0e6400cb07e50032c125c00cb0c53064d401461b0a005182438014609060051865f8014608fe0051823e80146197a0051824080146090a005181b78014606ee005184178014608f6005183e38014606f6005181be801460e1e005184d68014611f200518334801460246005180288117a00b70dc3002dc248400b703ed002dc17f400b70493002dc123c00b7030d002dc361400b70487002dc120c00b70cbf002dc11fc00b7047d002dc347c00b70cbd002dc120400b70053002dc1edc00b706ab002dc16d400b705b9002dc127400b70497002dc0bf400b702f9002dc1c8c00b70c53002dc184400b70d8d002dc2e9c00b70589002dc164c1a19005380298016e01060a4c8015c039c005700010015c370c005703150015c3614005704870015c120c00570cbf0015c11fc0057047d0015c32f4005704810015c1214005702ff0015c00ac00b70655002dc248c00b709f5002dc009400b707cf002dc002400b70ccb002dc28a400b70bd3002dc20bc00b70b55002dc048400b7047b002dc301400b7070f03e340096091e002580f4800960fb2002582498009609220025824680096038a0025858a8009610fa002585e0800961a220025810d80096043a002583078009605e2069a800fc3614003f0487000fc120c003f0007000fc3324003f0005000fc039c003f0003000fc1f64003f048d000fc32fc003f047f000fc11f4003f07cb000fc0004003f0cbd000fc262c003f07cf000fc0dcc003f001f0012c009400b70049002dc332c00b70b2f002dc122c00b7086f002dc1e6c00b70145002dc125c00b7005b0032c004400cb0bd30032c01dc0b69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6581f780196032e006581f1801960a8e006582bb80196065e0065819e8019600ca006b82e0801ae0aa6006b80a0801ae092a006b865582c4a00cb034d0032c26f41b45005b80738016e029208c48028c123c00a300030028c071400a30d850028c121c00a304830028c32fc00a3047f0028c11f400a307cb0028c001c00a30cc90028c001400a3001f0028c00ac00a300e70028c17f400a30dc30028c101400a309250028c141400a304930028c124400a300010028c0c5400a30cbd0028c120400a304850028c196c00a309230028c0fb400a309210028c102c00a301490028c016c00a30ccb0028c28a400a30b550028c014400cb00650035c28b400d701970035c0f8c00d705470035c0cbc00d7) (ReplayFast.packedGroup 2 0x461b860011824780046080a001183ec80046124a001182498004609220011800080046197a0011824080046090a001184c480046038a00118028800460022002582da8009600ee002580a58009602ca002585888009600b60025832a800961236002580f480096004a0065843e8019603c200658420801960402006581a28019605b2))))
def a22 : List (Nat × Nat) := [(8,0x31a07101fe0e0060027c138099038814009e03e018007402200e), (15,0x7101c20c004e01c407c030), (21,0x7101fe0e0060027c0e204f018007402200f), (41,0xaa81c408881b809e030017808003a011), (45,0xe204f01f00ec05e02d010007402200e), (51,0x1c407f83f41a80bc05502a413e084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1782 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1782 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1782 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1782 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1782 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1782 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1782 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1782 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1782 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1782 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1782 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1782 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1782 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1782 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1782 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1782 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1782 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1782 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1782 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1782 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1782 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1782 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1782 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1782 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1782 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1782 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1782 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1782 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1782 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1782 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1782 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1782 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1782 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1782 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1782 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1782 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1782 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1782 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1782 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1782 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1782 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1782 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1782 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1782 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1782 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1782 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1782 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1782 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1782 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1782 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1782 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1782 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1782 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1782 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1782 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1782 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1782 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1782 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1782 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1782 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1782 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1782 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1782 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1782 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1782 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1782 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1782 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1782 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1782 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1782 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1782 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1782 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1782 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1782 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1782 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1782 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1782 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1782 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1782 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1782 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1782 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1782 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1782 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1782 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1782 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1782 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1782 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1782 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1782 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1782 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1782 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1782 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1782 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1782 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1782 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1782 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1782 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1782 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1782 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1782 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1782 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1782 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1782 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1782 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1782 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1782 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1782 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1782 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1782 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1782 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1782 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1782 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1782 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1782 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1782 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1782 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1782 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1782 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1782 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1782 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1782 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1782 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1782 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1782 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1782 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1782 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1782 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1782 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1782 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1782 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1782 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1782 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1782 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 30, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1782 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8542) : outRef i%2≠0 → outRef i/2<1782 ∧ newAt (outRef i/2)=i := by
  by_cases he0_67 : i<4288
  · by_cases he0_33 : i<2112
    · by_cases he0_16 : i<1024
      · by_cases he0_8 : i<512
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
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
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
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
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
      · by_cases he16_24 : i<1536
        · by_cases he16_20 : i<1280
          · by_cases he16_18 : i<1152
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
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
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
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_28 : i<1792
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
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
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
    · by_cases he33_50 : i<3200
      · by_cases he33_41 : i<2624
        · by_cases he33_37 : i<2368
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
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
        · by_cases he41_45 : i<2880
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
      · by_cases he50_58 : i<3712
        · by_cases he50_54 : i<3456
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
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
        · by_cases he58_62 : i<3968
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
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
  · by_cases he67_100 : i<6400
    · by_cases he67_83 : i<5312
      · by_cases he67_75 : i<4800
        · by_cases he67_71 : i<4544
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
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_79 : i<5056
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
      · by_cases he83_91 : i<5824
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
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_95 : i<6080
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
    · by_cases he100_117 : i<7488
      · by_cases he100_108 : i<6912
        · by_cases he100_104 : i<6656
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
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases he104_106 : i<6784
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
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
        · by_cases he108_112 : i<7168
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
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
      · by_cases he117_125 : i<8000
        · by_cases he117_121 : i<7744
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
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
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
        · by_cases he125_129 : i<8256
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8542 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8542 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8542 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8542 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8542 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8542 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8542 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8542 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8542 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8542 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8542 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8542 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8542 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8542 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8542 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8542 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8542 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8542 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8542 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8542 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8542 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8542 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8542 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8542 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8542 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8542 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8542 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 54, newAt (1728+i.val)<8542 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1782) : newAt i<8542 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
