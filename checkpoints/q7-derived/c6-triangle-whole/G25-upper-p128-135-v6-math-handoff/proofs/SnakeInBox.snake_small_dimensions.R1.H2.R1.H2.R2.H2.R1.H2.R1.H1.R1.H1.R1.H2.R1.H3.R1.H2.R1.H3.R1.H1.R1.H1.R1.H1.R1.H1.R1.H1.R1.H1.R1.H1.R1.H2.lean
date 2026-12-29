import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8b662c011923128bb62d88afc2d43eb42d33e98fa58be62ec8b5e2be39c8e740624e698bae2d68af4a250b0ca1f28782bf8aec82805f417c206481805e435b08c445a116c16605802a30a8044c111015b0a6c3660db80e00d9035f0d780dd036c2910a3428c0a2c25008f423c034014b else (if page < 2 then 0x274c9d25bb867919c559619d067319d8675598866f19ca33210e044010f84788c9e2c557cc2dc565425e097552c554425b063c11554d152b8d0633a8cc23258c5a2fe8bc62dc31f0c7d31fcc2a43fcc27496d0fa4438c2943f4a313ed4a2b8bf22da1f8c83439e882d8c8a3138bee2ee else 0x5c417cc8e2e3758d3a3348caa3038bd62c85b016c1448511e44d111f44d968d448113844cd1358ae22aa8a7105e418906a5ec106941a0f7c5698f775eb4f793de17c68dd234d8cce3198b7e2c73120c4559dcc4659e4c59311d67b59d96788ad4b562d255fe5bc4b545cbc9d9272d59d)) else (if page < 4 then 0x7669cb9767daae7661ce366e1ce46a61b296c8da4c6905a3b6651993534d4d4537578b53554e25e3d81c535d4e05e354e35e4181d5399792607d8498e6a3988e3a3788d463408cde32d8c763068be22e38b2e3978d423364e153875cd53928e5a38c8d3e3358c6e2c94a3d28e4a59299 else (if page < 5 then 0x868964158f563b5a7969d5a956a45aa16a76b199d552794b7527de7c78b603d78a209d78b203c76353414cd93324e793a1735923a48b92274a79c507cd1c657e45c497c65eb16af9f357ab5a537b59ea9673dd536fdddd17031d276f89e147069d416fa1dc4770dc0373b1cee7679cbb else 0x5d157275b1d60956a14324f9106d0004e8438c0c5d2d5ca36277083a1f0867f11ec3800b84264065212a84ae12f84b224384ca24789fa12d84c624484ce24889fe13489262808a3a21b806a2777ea1fa77ed1f497a21e8b88d9e437929e428739dec77d9deb75e9d797245c8d723dc8e))) else (if page < 9 then (if page < 7 then 0x3a74dde3744db83638c012ffcbfd2fd8bc62eb8ba12e44aef2ba8ae52b6cad32b2cab32a68a8b29f4a6d245c8eb22ec8ae22247421d0473b1cd871e1c407071b8457b15e857715c05681580559146450a13ec4e913584c11236139547d867619585f613582a60818025fbd7d95e5175a else (if page < 8 then 0x574154053c0d6034c2b304180f203680c28f723d6610d83f6051811603977b5de17745db9627589161c584d5e957a15e6577d5d8572547451c546d517544b510d21847c50dc43690d8433d0c842b909941f902740950234079017401cff53f78fcf3c4cf113c3cef83bc4edb3b10eb6 else 0x374d7c837497af28d4a345ccca335cc572e20e56f254e07311cc17091cbcb43414cb394f5cb4141493552cfd04e4d4c9ae4b78f6149509ba3d7d2521f00e2f1ed93e21ee8e29475010a38941083884107387cd8135ccd7203dc0f503d07ab1b186b51ad029e0a542920a3c28a05f8163)) else (if page < 11 then (if page < 10 then 0x1f44cef5258e45500140652da0278a0e2828a06270898625588a220e87e590c8265ddc7e5a0988215d6b7cf60397591f3680e1cbe7addcc17ada0827ab1cb66b0dab36ac1a8e66f19ba66a99a5666999d5bcd6f75bd97b360c4fbb5704fba3ee57e05f78e833a08e815f157ae5eb0dd4 else 0x5b497055960af4249d7c45ea172c57b17da606d7dd013584061214bb842144c593134b80d9248618d85b8f6e3d48f323cb8f2a3c88f1e3c68f163c48f0e3c28f063c08efd85400d13f74b9158b78c5a704ce533885c604f06f60f927f0c9431dc7cf1f347db43b617872ad0ea033d181) else (if page < 12 then 0x845dfba59c5ff462d0c077e01a7944b932932d1db63135ef960f62855a858d976ecfa783f10d7464175d45d465a4f0918b3670b304d0913b40d94a645619ad000800a72b1e0c83d98dc48cde023171e0578cddbd7819a7f003800c1ac401d00647951e3479149090df40b0f1852e1789 else 0x14840784e952d40ff9fb5104d60350a59133c860f15be1bfc41b8e55616a08001256c80564030161a0b283f5795616584631461c18a1a0d32d4962f6bbd63c5e39a395bd1e9242fd49240a8c0683e1d687825caf56797a33a716885be4c4a84a5c834f75eef7411eff75d1122507211e)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x102441e07102eb077874c076830a06a60bd81b14aa682596e77f9bb48425ae08431fbc88fda1a6c51b1604ea07483ea0d2744171576de19d6d659dd801c349689da2b67a9ad2678a00a83dd8896635f006c261d483b20b4453c0714d85295381817225d1291395097d03cc42637f52a9 else (if page < 15 then 0x82a5db46ff9b64522930d0d1605684660a88451f417b418f673898db5ab07cb3238c5e65e51791d259c14b448354b1c76205a017316282cf0ad011f04812cf502d3cd4f10ac157644110100ced33ccceb37fc337082833f4b2d2d30d5835750054030f303d30f9c40a461118c461d188 else 0x5cb54ba49110e10b6cc1882e09eb25993c683007c442f041d4af54a10e1dae33c7df60544df9d0b21d32612d03a2c08e4338e0e3907ad390450939169b19b274580eb09f013e397c5f61dc4ce24fd60490a7e07f79d1fed53b5aa66155fb761300fe4441d0967d1c5567252346a8d9eb)) else (if page < 18 then (if page < 17 then 0x66bcfb60c3c31620f207c4fbc659197c08b17a022c55c1571304c398188868e04bdafc4fc23d528e21856a9c22f0bf832b48e002600cd6d801c83966441d8539180e78f61f5331f8594776179631816cc0ba83f61f747d432c5d3874702206f617bb31861eb0fad5ee40b8f1a59696eb else 0x4fd0df807153680ac927b2ca43ed309877910b10350fe43ae1634cc21de03d1523d4973d80f4d03bce054a6123054556637bb861659ad7a006ea284509511201ce06d1e6c1fd03a5c92038897145bc0d83d15e0d391cdfc3cc5ed16728e034ef01d233dc53b3830f220858e7d39f022b) else (if page < 19 then 0x41143e10ce4aff178862727a9c047529c3e2bc4975057ce3e1f1970c085df776841c460415285614d81551984c215104d712a88796048f0a75d9e3c4345de77afa1b97fd4de44a9441f011405d10a8e3c453041c45283e407503ff0f3841010ace351fc04303304f5004b1aa530f8341 else 0x3a1512a44dd7990e403a00f4094a32a8c833d102fa38c8de90ab4a0138e87ce1f989883e2cb1a07310e732e82ba080cf664390065318c9e727a43f20cd8102381062908e903f18dc1953368f8a16a0b1e38f4f4b389892517bc62b3e3118625654b34a4c775267c5951d593844a30760))) else (if page < 23 then (if page < 21 then 0x5250f5906d43dd07243b41b941701614f303380f270f95d130e849d10f14b04251c05c38006782554f3831e56667964e3f5bf57b959a46770f0411b4ccc5bd013c6944add4d152ad6640c996fb11e9cad03a059d259c7993d5077f1015352103479c6ae20dd047407c4594cd50bd1428 else (if page < 22 then 0x48a41d503a99110ec839a6b5daa12c6d4d96b7c4ab532d4cc029410d777c68717ed24e17e4c5f14c47ca438cce74a24cf10155e35841cc8678c8c4012743ba0ff49d03385a4603c02b61f5c97e507458024a8c092bdcd7035c4b5c61d4e4a6295e0f1d8cf43460d15172b83a50789431 else 0x2cce1f025e45a11d5063b390476d1dace3110d57d4593512718a0e535f006185c64ca632044023228e09382805003e815672a52784a401d7745d4906d98c934afc75e0cb1bbc794060704c612e735d81a73456d5045da1979603b36375a7b52a147730f412e2568c6232100380f781d6)) else (if page < 25 then (if page < 24 then 0x778dde0016549b457c42f14811496f7d26143b88be4cddbef5c091684405988320059a183011a61d1882631d8cd63518c663bd8e8605d8e768b90e2705db4d2184a5021e969762e203f68bd8cf62d86b311f586e680d9e87b24c92326c3bb745517031d4b4c80b092c4fcc3da1065912 else 0xc9b07198102b16a85ce2719453271dbe9504d7532d114915afd44d51381c708b8c5b0a5d9c5015111b0270d4a3d5d49974ade3753c1255412d8e16228b3465e1e1e61c54d28371c1859fdd1d6f6dc0153a457d4d894934a096720f0933a5271473237106b61156954fb547677dd786) else (if page < 26 then 0x7c54c25531433542394d84b412507cf14d6499d4f70b653ea5045f8449994b07e64f156594162611e2881d0d9fa60612561df4b3d5c6e24169d165b5a08e3322fcf523d5439214706c515e0d9d02d8f4602e5f2252306c426e457c028524c43792bb0131114683c683353068026a4f16 else 0x23dd43f851b442c51e786051f44654e1147533b40f912844f91c672f4d030eb60e27de96d959e82ac3125f9e57bdc25701925853e5bc302f1f5251d4c424a1dc1c61754806b39f54)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8f0a3c219e13288f0a3c28f0806e5bb23c2014e3c28f0a3c28f0a3c20eec05680f9f1a701c8588f08c12531408f50f23c201555ff6ab4660784911200ec5f8015d43e10cd72815c54b353487c38f086660f023c248441278f080004ce16845801f985274577014857516310ff5e1149e else (if page < 2 then 0x8f0a3c28f0a3c28f0a2698f0a3c28f0a3c23cd63c28f0a3c28f0a3c28f083318f0a3c241663c27c8a3c28f0a3c2041e3c28f0a3c24a7d7af8f0a3c28f0a3c28f085e48f0a3c28f0a3c20efa3c28f08cf38f09ff710c1c0b4f9a3c28f0a3c28f0a3c28f0907b8f0a3c217de3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f081068f0a3c28f091048f0a3c28f0a3c276563c28f0a3c28f09501490ccf170ee3c28f0a3c270be3c28f0a3c259ea3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f082eb8f0a3c28f0a3c28f0a3c2)) else (if page < 4 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f092bb8f0a3c28f0a3c28f0810d8f0a3c28f0a3c28f0a3c28f0a3c28f08f3a8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c252f98398f096438f0a3c28f0a3c28f0a3c28f093d58f0a3c2 else (if page < 5 then 0x8f08e148f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f091018f0a3c28f0a3c28f0a3c214623c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c24fee3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c242263c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2))) else (if page < 9 then (if page < 7 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f083fa8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f080f78f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else (if page < 8 then 0x8f0a3c28f0a3c28f0a3c2303c7398f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f08c178f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f091088f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c270023c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f094d88f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2)) else (if page < 11 then (if page < 10 then 0x8f0a3c28f0a3c28f08c1b8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c21d463c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f096828f0a3c2) else (if page < 12 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0943f8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2445e3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else (if page < 15 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2)) else (if page < 18 then (if page < 17 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2) else (if page < 19 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2))) else (if page < 23 then (if page < 21 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else (if page < 22 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2)) else (if page < 25 then (if page < 24 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2) else (if page < 26 then 0x8f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2 else 0x23c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12f08ccbc223bc05e027007cb42532d08ecb42332d088eb01780ac017ac07602f015f602f015802f580bc05a02bec05e02d015ca423f2908eca423329088fe037017809f380dc05e027dc05e027003ee02f014809e3e11d8f84663e111b603b00f806ed807c03600bb601f00e806fb00f8074037f00e806c01719088d701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003d1008803c01b10078034013f80bc03e00f9e02f00f803e780bc01e007bc03e00f003cf017803c0177807c01e00b9e02f008803ef00f804401f7804401e007bc02200f005d1026804401b3405a01d006cd00e803400b3405a011006cd00e804401b6807402200d9a0110068017a01100680166807401a00b9a011006802ed0088034017d008803401724052019004c900c804401348064022009c8044012005c8044012007,0xa1109fb09e509b709a1098b0975095f0931090308d608a8087b0865084f0839082307f607c8079b076e07580742072c06fe06d006a2067506490633060505d705aa057c054f052304f504c9049c046e0440041303e503b8038a035d0330030302d502a70279024b021d01f001c201960168013a010d00e100b300850058002c0000) else (if page < 2 then (0x3c81640aa019c205902a8067c81840b2055e2061028804788144092011e206102881278814409a011c205102680478814409e011c20510278047881840a204fa204f02480468813c09a011a784be9c06e02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0be04f007d3425b4d088e102e814409b3c09a04b005e102c8144093a4092045004d90248114013a40b2049022d9028812408f2408e045004cf024811c00f8a0550228017140aa04d022e28154092045a084ee82137a084be8212da084a68211fa0847682119a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101e00e0060020fe03f017807ff80fc06e02ffc06e02f00fff01f80ec06ff80ec06e02ffe04101f80be080fc05e01f8203f01b80beec0f603b00ddd81ec07602bbb01d80ac0373708fcdc2333603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e0179784b65e12997847e5e11d,0xb6a0b3c0b0e0ae00ab20a840a560a2809fa09cc099e09700942091408fe089a083607d207a3078d07770749071b06ed06bf069106630635060705d905aa057b054c05360520050a04f404de04c804b2049c043803d403700342031402e702b9028c025e0230020201d301a40175015f014900e500b6008700580042002c00160000) else (0xfe07903b815ff81e40ee067b88586e214fb88506e212fb884b6e211fb88476e2111e206d0348147881bc0d2051fe06f02780bf7819c09e02ffe06f03380bf781ac09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02fe206f03380bf881bc0d602fb6843eda10db68427e81b409a02dfa06d03280b7e81c40da02dfa0710368197e81b40d602de206d03580b7c81c40d2029f20710348127c81a40ca029f20710348197c81a40ce029e206903380a7c81c40d2067b0853ec2141b084bec2129b08466c2111fe05f027807ef815c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02b813f0817c0b604fae843fe81840ba01dc205d0268077e81840ba04dfa06102e8157081740b601dfa06102e816fc81840b2019c20590248067c81840b2049,0x9d009a20974095e09480932091c090608f008da08c408960868083a080c07de07b007820754072606f806ca069c06860670065a062c05fe05d005a205740546051804ea04bc048e04600432040403ee03d803c203ac039603800352032402f602c8029a026c023e021001e201b4019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x37414209d04dd08274136095bf05d827c1377609f04d822eec13e09d04dd0827c132097b704f825c10f6e09f04c825e7c12208f045e682b412208dad04e824411b920a904c822724152091044d48264122089a9048822410f32091044821e040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85e6fe171bf8586fe14fbf8506fe137bf84befe12dbf84a6fe11fbf8476fe119bf8446fa171be8506fa12ff606b02d80eff81ec0b603bfe07b035816fe81ec0d603bbc85c6f2161bc8506f212fbc84a6f2111fe07702b80dfc81dc0ae037f207703380dff81e40ee037,0x99209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04fb04cc049d046e043f041003e103b203830354033e0328031202fc02e602d002ba02a4028e02780262024c02360220020a01f401c60198016a013c0126011000fa00e400ce00b8008a005c002e0000) else (if page < 5 then (0x1c20d10678337b81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef067823c09fbe0cf047813fbc19e0c7027ef833c18e04fef067832c09fbe0cf065813f3c19a0cb045e7832418e087c105f02f01700b00500102000c105f02f01700b00204001820bc05c02c01400408083041620a1ff05f82ec13ffe0bf05d82defc1760b704fff830417e0bbc105f82ec13f820bf05d82dfe817c0bc05d82c815409afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00eafc17609b01ddf82ec15603bf605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036b7053825c06fe20b10548247c41820b1054f882c415a091f106082c415b620ad0548247041620ad054f682c415a0a5bb05682ac117e20e905882a7a41620a9052f482a414e089e905882a414f620a90538296dc1520a7043f08304142099e10508264123c20c105082778414209d048e0828413a099a104e8264123c20c1050827f8414209f048e0828413e099a104f8264123c20a104f82770414209f04ed0827c13a091df04f826c12fbe0a104f825f7c14209f04dee828413a095,0xde50db60d600d0a0cb40c850c560c270bf80bc90b9a0b6b0b3c0ae60a8f0a380a0809d909aa097b094c091d08ee0898084207ec07960767073806e2068c063605e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6e8177640b3a2051cd026e48126fc07f7a03dad016d580ae9c04f4a0259f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e0078083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1fa0f98083e41d20d9f107683a41630107f83c41dffa0ed06682b7c41da0cd056fe83c41da0adf10748324153c20dd06c8287841be0dd050c041fe0e106fff837c19e09fff070837c13fc20df067827ffc1c20df067fe837419a09dfd070837413bc20dd0668277e41b20c904cf08364192099f10708344123e20d10668247c41a20cf048f0834419e091,0x97f096a09550940092b0916090108ec08d708c208ad08980883086e08590844082f081a080507f007db07c607b1079c076c073c070c06dc06ac067c064c061c05ec05bc058c055c052c04fc04cc049c046c043c040c03dd03ad037e034f032002f102c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1e60ac05400b0051fc0f303f008fcc1c0060011f98300080023f305600b0047fc0f304f01f803df80f304f01f003df00f304f01e003de60f004f01c003de60c004f010003de60b604f00d803de60ae04f00b803de60ac04f00b003dfc0f304e01f8039f00f304e01e0039e60f004e01c0039e60e004e0180039e60ce04e0138039e60cc04e0130039e60c004e0100039e60b604e00d8039e60ae04e00b8039e60ac04e00b0039e60a804e00a0039e60f004c01c0031e60c004c0100031e60ae04c00b8031e60ac04c00b0031e60980118063f81e607e009fe03cc0f8013f307801c0027e60e0030004fcc180040009f982d806c013f305700b8027e609e00f004ff81e609003f0043f01e609003e0043e01e609003c0043cc1e00900380043cc1c00900300043cc19c0900270043cc1980900260043cc15c0900170043cc1580900160043cc1500900140043cc12002300879827812001e00879827012001c008798240026010e283138a044808207fc0fffa07df903cf981cfc40e3de06fed036f481a7840c3be05f,0xc450c090bda0bab0b7c0b4d0b110ad50a990a5d0a2109e509a9096d093108f508b9087d0841080507c9078d0751071506d9069d0661062505e905ba058b055c052d04fe04cf04a004710442040603ca038e0352031602da029e0262022601ea01bb017f0143011400fe00e800d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x2e00f003c7004801ee009003ca009002d40120059802e3002cc00b6005e005ed4757e2c703fe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fe07983380fc04efc07983380f804ef307803380e004ef307003380c004efe07983300fc04cfc07983300f804cf807983300f004cf307803300e004cf307003300c004cf3067033009c04cfe07983000fc040fc07983000f8040f807983000f0040f307003000c0040f3067030009c040f30660300098040f307802d80e0036f306002d8080036fe07982b80fc02efc07982b80f802ef807982b80f002ef307802b80e002ef307002b80c002ef306602b809802ef306002b808002ef305b02b806c02efe07982b00fc02cfc07982b00f802cf807982b00f002cf307802b00e002cf307002b00c002cf306602b009802cf306002b008002cf305b02b006c02cf305702b005c02cfe07982a00fc028fc07982a00f8028f807982a00f0028f306702a009c028f306602a0098028f306002a0080028f305b02a006c028f305702a005c028,0xd560d370d160cf70cd70cb80ca60c930c810c700c600c480c300bf40bb80b7c0b400b040ac80a8c0a500a1409d8099c0960092408e808ac0870083407f807bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x33808f5819f2808f58197d816c0377c0b601bf605f02ddd02d806fd81740b77c0ba05bee05700bf502e8156c815408b6c0275c0276c0af54027f407a01dfa03d016fa02d00efd02080f6080f403b0407a02dfa03d01dfa03b00efa03b016c101e80ef90148067c810407304072029f203901bf203700cf2037014c101c80dfa8057a8096500af501ef2015e404bd80dc0679404a005ca02d012da025002e5014809690128016d0148096b011ce023940475402a005e805400b900a8017a01900aec0277009d4027b007802e5803401758034017b006802fc01a00b9c02e0079c01e007,0x716070206ee06da06c606a50684066306420621060005df05be059d058905750561054d052c050b04eb04ca04a90488046704470427040603e603c503a40383036303430322030e02fa02e702d302c002ad028d026c024b022b020a01ea01ca01b701a401910170015101320113010100ef00dd00be009d007d005e004000200000))) else (if page < 11 then (if page < 10 then (0x4780bc03e010007c034016b002000c205e02e014004100070830417c0bc05c027c0812e03700f806002f015009afc07f03d01d80dc05e01f5f810007f03d01d80bc03ee106082f81780b80580103cc167f60f3f7079fa83cfcc1d7e60e7f3072f9836fcc1afe60d5e406a03301900c50427e82f41777a0bb04ede82ec15b820bd05dfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416f4a095bd052dc8256e414b7a0b9ad054829674132095cb055822f2c13608bab04d822eac11a08bc704b821e9c12e087a7047821e5c11e087a7044821e2c10fd40ca055fa07502af903a8157c81d40cbf40f2075f606b015fb035812f781ac057b40d602bf606d035ef03681afb819c04fbc0ce027d2067013ef034819fa81a40cbb40d2065d6023,0x93708e00889082507ce0777072006ca06b506a0068b06760661064c06370622060d05f805af058d056b05490527050504e304c1049f047d045b04390424040f03fa03e503d003ae038c036a03480326030402e202c0029e027c025a02450224020301e201c101a0017f015e013d011c00fb00da00b9009800770056003500140000) else (0xdb46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e58717073019b8b1bb41c8064e046d906d016b581a1c19804ce5a0f007501c00d5d58e820f003875639683a80d55501140840050013b483f01f007c03c76b07c01e38a0ce02071419c0c0e28138081c5060013b8803ae202db88036ed60fe03f76b07e01f3b41d078a1bb7581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d41606d315ffb483f81f807e03e554043021000c004bf02000fe07a03b013c07df00f305b0104073e60c80244001fe0f306782ec13fe609e04e026c115e60be05d827c13a03af305f02f017609e04e00ebe01e60f00748323e41e60e806c02de2007103080a40400110070022000ff07983b817d3a03d00f807803b015006a800c0040010407c03001050018008002080f007002f01047809e03e010007c034016b082000f207602c00800320168f01780b603e01d808003e016b802000e206c030813c06002fe28334193e80c105d82dc148094b802000e2068027812406002fc1008803c012005b801e40e206e03401840a0030,0xd180ccc0c9a0c680c360c040bd20ba00b6e0b3c0afd0acb0a990a5a0a1b09f609d309b0098d096a0954093e0928090308de08c608ae0896087e0866084e0836081e080607ee07d607be07a6078e0776073706f806a10665064305f905bd0574051e04e204a60442040503ae035702f3029c023801d40170014d010400a000640000)) else (if page < 12 then (0x7e83cc1c20cd060f983c01de0ce0576af07981fc0be054027f883b01d00e10680304161e609f048823c1097401e609e00f7983c01da0cc0567982b81580ab04570307981fc0de064017f982f017608d04580ea000f207603a01840bc05c02c00e00410007e83cc1c00c104e6af07981840be05400fc001f20f30780304151dac2020c103e01e3811abc1e7e60cf05f02f01760ae056013fcc1a20cf0628244109e60e006e8330139e60bc05d827c05e02d015f101820bff806d03581a80ae03c00bbc01d00c005c02b81580a90530290061e60e003501980c8060b802000e206e03401340617004001c40d006502680c00237c04001f40e806c02e00f2e008003a81c40dc0650184b80dc03e01800bc0474103c8154078038019009003be60be05e02ec15403aeac71707503980e206f017cb00e206501d80bc05be20c105f02f01700a00204001f40f407403881b80d806801e00c3c419a0ad04b824410f0802400600200090030013901c40da066016808802400a0030013cc1780b80520253f81e60e006f827bfc1e60f106f02fbcc13809804a8213cc17c0b805b8278130036ff07983c41c00c105f027b811b0c1e606102f807e000ff079838017c09eff07983c419e0be04ffe03801ba0da06a0273801be0da06b033813dd40da066032c115c80d4066032008802400a0030013901680ac05401100480140060025ec0e405a02b01500255d011004801400600251c04401200500180097d03a00f007003201200525a07401e00e006402400a5040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc6350600103811bb41c0060,0x12fb12bf1283123711e111a51173113710fb10af10660fe90f9f0f530f090eca0ea50e420df90dbd0d670d440cee0c710c280bd10b6d0b160abf0a750a1109c8096f092508cf0852080907b2073606fa06be0682064605f0059a054e050404bb0472042903ed037e030f02c5027b023101da0183012c00fa00c80096006400320000) else (0x16c09001b0042aa00bc03e00f00271417603bbc02000fa07903b01a00718004101f00f007003001780a804c0200074001fa0f307882b65c03e01b80c005e02a014803b8a065026f1008203ff107203501a20cf06282125c06e01f00dc06002f01500a7fc1e60ee06f02fb8a0f807981e00ab000708378192099048f101e60bd016f1026c05f02b810404d69c1f80f303e4001f20f307402e3901680a8037011006402e00a0027983800c005a02b01525c03e01b80c005e02a007001eaa002800c0048c018409203800c8050023fa0f30760370177c4079833817fe60f003801a80cc064ed6100079833417607ced61000798324182078d5e0f303f817c0a801ffe070037c1b40d60676b1079fe83cc1d80e105e6af07981f40ba05600ef983b81bc0cf065023810c04edc05e028013a09a04677037819e0cd063023809ddac1e60cf05f02040e2061f3054827012a091044f141e60f00380157cc1d00b805b02c015c0a90527141e60ae02a80bbcc19c09e02079833817c0bb04f00b3cc19c09e00f7f83cc1dc0e105f4001f20f307082dc133fc0f3067027bcc1780b705682a4129dac1e60f105c01840b2049e060f303f81c40de064bf00f306082e012802c01470307981fc0de064027f141fc0f303f0157811b0c1e605f027807ffc1e60ee06f0307cc182091fc079827008203de283cc1820be05b82b8151c507f83cc1820b704f0263e01e60e906402a3e41e60e10608267f81e60f0037813c05ffc0f3057027808203ff907983841b00c1,0x116d113e10ff10dc10850ffb0fbe0f5a0f370f140ebe0e5a0e1e0de10d970d670d1d0ceb0cae0c3f0bf60b920b600b090acd0a9d0a540a0809bc09700927090f08d30887082407db0785072c06e306a60643060605d7058e055f052304d904aa0461040803bc0363031702da028e0252023001f4019d0146010a00ce0085003c0000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x9700f806002f015009801d2e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b005230038010006402c0140044700b803c010007402800c88014006002000880300110007e83e81e80ec05dc001f20f607a0324171c20c105f02b4152040d806082dc13e0990446702b812008f045021bf81800bf05b02b813dc00c005082701300908083f01f00f00700302f014009d04d02501190107f03f01f00e00607f03c01de0ea07302ba020fe07e03e01e00e0e805c02c01520a604476034019a0ca0620233b01b80d006683101194602b01380900470037c83d81e80e806c02e2000ff07d03d81dc0be8003f41f40f406e02f3e01c00d906b03501317804001e40ec06802c7003741b40d40660273f01c00dd06d0350199bc0be04f826812c08ed0058024411c08c0447883b81d80e806802c25806c01800b405400ce806c03401920c40447403601a00c90630223401600a00488238111a00b0050024411c08cd0058028012208c0444001e20ee07403401610007f83e81ec0de05f6402a013009004482131814c096047022010ff00f007483981c80a8ec05e02c015a0aa0467f83cc1e20e1067c001fe0f306782fbf41e60f106e02ef2f18d42800c004000f807803801855400f804401e004bf02000fe076030816c07c03bbc02000f2074038819c06f0007d03a01ac07603001680925c03e01b80c005e02a008801ff81e40c205001b807c0337804001e40e206702c00df8813602c815c082026bc04601f00b704001e40b003801b8094040019a081f40ca03c01c00c8028005a083f81760b705702000fe06e01f00ec06e030017803a5804d01e00c005a02a01271416e037,0x13f813a1134a12f3129c124511ee1197114010e9109f1055100c0fc30f7a0f310ee80e9e0e550e0b0dc20d780d2f0ce60c9d0c530c0a0bc00b760b2d0ae30a9a0a510a0809bf0976092c08e3089a0851080807bf0775072b06e206990650060705cb058e055204df04a0043c03e50382031e02c9027202280190012c007a00230000) else (if page < 15 then (0x8003fc1fa0f406682ee000fd079838017609ce106682f013a09a048ef030416e09f04c823a000c105d827c132040bd01f00f606a02d00ea5803b01780b405200cff07e83e41d00b7fd07983c419a0c18003f41e60cd05dc001f20f30648307e41e60f106082a79816c0ae054029f901580a805282135816c09e04c025f5013809804a8213880cf027e002000f207602c010407c03c010006402d8008003081780b805002080f8060020c0036010407603801780b4048020f306e02f014009d04d024410d7006782000e206c02f813c0611802480e004001900b0053cc17c0b70500274132087bc02000f207603881940717804001e40e805701c005ef008003c81d00be05701c4600c205701b80800320148c00dc04001900a004400f2e02080dc05e02a008801e380610268074034014008cb80dc03e01800bc04c00b8e017007802000e80500170e027007802000f005001a1c04e017004001e00a0035e010007903b01d00b0038bf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e5700f805d02d015009801cb601f00e006d03501900992e03700f806002f013003a1804c00e004001a00a00258010006102f01600a0020b002000c205e02e01600416004001840b805802800825806c01e00c005a02a0124b007803001680a804800c9400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d0038a601b00b805002681100194c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03001780a804c00eb801c40dc06c03401400617004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a0030,0x14c8147e143413eb13a21358130e12c41288124c120f11d21196115a111e10e210a610830ff90f7c0f0c0ea90e450dee0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x1b6c1b405acb80c002063405b00db1a02b805d3a035816c07c03c01d802f8817e08f02000fe057010007ffc1fa0f906e02ee3c06102b80f806e02000f806a3005802a80dc04001f00cdf010007d03d01e40b803cfe07e83e81f00f407003701800bc8c016006e02000e806402dac019c0ae02700ba5c07f03580f806002f015003af008003c81d80aa04501c4001820be05802800811e01f00dc03e01a00c804401dc20bc04e826812808c96013407802f01680a8053960ae05602af880c1020c001e20ee06803341820ada080ec06002d0100074017c408083cc1c20b804e8267cc1e20c005f02040fa079e204b80e206701f00bc05b1c03e815407602000f80765c04f01f00c005e02a0134a00d006501c00c00520269401c40ca03801800a404d1802c00dc04001f00c8022f808003e81e40d806b01dd0018008002080ec06e030be02000fa07403881ac077e60be05e02dc15209904579836017c0b704c825010fe60d806082d813c09d04cc7007802000e806802200588812805401a007003001711023009802c00e004001e8207603701a00ce0460135800fe07d030813c03a0118e017007602000f80740296003f81c40c20580278082fc07f03b01c40c204f01f7f83e81f20ee06082de38025010007401e00bfd07c83d81e20e805c7c83841bc0dc0680283880fd07883041700b0fe07e03e01c0081020dd82c015a0a4048822fb583cc19a0ad04e81f2000ff07983c017c0aefe070030010207d03cc7005a02000e806800bfc0f304f010407e02f8003e41e60e005c0262e015a0a90530244111e20cd05e02b4154091f305f02dc15209f043f982f816e09f04c80daec14009d04a0244117e20cd056824411c088,0x13951370134b1326130112aa1246120a11a6114f10f8108810310ff20f8e0f370eed0e890e400de90dba0d970d400ce90c920c3c0be50b8e0b370ae00a890a3209db0984092d08d70881082b07d4077d072606cf0678062105ca0573052a04e00497044e040403bb0372032602dc02930249020001b6016d012400db009200490000))) else (if page < 18 then (if page < 17 then (0xd805b8280132091043e3405702b007602be803c01c00c806002d015009002800ce2046406002d012008003a0190067982f813003a00f0070031f20f307403841717e04001fc0ce05702780fae008003881b80ce0490180046e008003f81c40d804f0180046aa0538220084037017809e04d02280c0040011002554088013c0920300100074023550032011005002758197438a04c0246ae0e28130091c40bf047810007f02d80f804001faa8110028013406002000c804401d2c03601340780300168090023c80c005f02d01580a804e00f004aaa013402200d00376038419e0cd06502741197e04001fc0fa06e02d813c07dcf8ddbe60be05400e805001e00e7c83cc1e20e1064dd82b414009d04a022eaa012402200a004d54088014009e045018008002200ca081b00b804101780b404001d0067b02ec1700b7053027c06da807402e0158048014006002554088013c09a04501800800220060026af06d03581a807f030817c0a955005e01100780122004f02480c0040019008803b880e406a032018a0848003f81f20f307082665c04f01f00ec06002f016809a20050018008002200e002f6a381c001f20f307882a6800c003f810407803801800823c05e02780f804001f00b0047b01c20d0066832815a09de060e403901a80cc064a082000c205e02a80f007003201200838103cc0b405602a4001840bc05c02800c004001100700323c06102d80f807602000f803a3c06102d80f807602000f805a3c05e01f00ec04001f00e805a000f207603081780aa05001c0083881000608274133b00b704f827413328038819407003001480238419e0be04f8258123ab838a065c680c005702b00d804101d80e0048020dd80da06b03535784781e605e02a00f806e01f00e806c01dab819804cbf00ac0165f805400a357033809db081a8054,0x150414bb147c1400138f133912fd12a6124211de113710d11092105310210fb00f3d0ed90e6a0e2b0dd50d710d590d030cc70c7e0c3f0bcc0b5b0b050aa30a2309bd097e091a08d00886082207cb07b30776071206ae0658060c058e054f04d2046e040a03a6033602f902bd0266021d01f80178014600b90094006f004a00250000) else (0x2fc08003f81f40d605e02780fa000fa07903380dc0600290124400e2061018008002200e0045f810007f03b01b80d603e01dcb807c03b01800bc04c011005df80fe07903881b80bc03e01bd8010007d03081780b002000ec780bc03e01d808003e01d0077101c0080038818006002f00fc001f40e805b01d808003a0149701c40d603e01d80c005e00e8003c81c40dc06501d80bc05b2e03700dc06002f014807c01d100278124060029010004401d0006102c013407801d00a0047f81d80e206102c013c07c0208e01840b603b01000740291e02f00ec04001f00b003be41c20c105f02ec13a040f9070830417c0bc04f8102f008003e81e40ce037014f1025c07103580f805e0299400e0060029013004400b2c03881ac0760300168092f008003f81e40e806801be3407b02f81700b204b00db8a0f90798107cc1e00cc030814409fc507982f81700b705702a2c008003081780b004901000478103cc0c205f02a013f8183f01e607103681980c9b80a003e01800bc04c0200088038011c5838a0f3fe07982d815c04101fff03cc16c04101f80bfcc15c04f008803c009fe0fd07c83d81920b8a081a40ca03c01c00c802918030815407002000c802230038010006402c011002f101f20919400e0060029013003400b55038804101780b403e019b802000e206e03381840920309600f006002d015002400bc40bf04b810007f037017807c03001780a7880ff07e83e41c009e9701c40d603e01d80c005e0269401c40ce04101b80a4049c403701b005e02d014e382b81500a7e203d817c0b8054827c10f2c03e81c407602f0168092f808003e81e80c205501e554088014006002f0100074022008e201fc0fa020f30700180080010bf012805882b412207103380dc0492e03881b807c03701780a80537e8ba212805602a006e03001300231a02b8150037013e362e882b8150037013d540138034014009,0x15d2156e150b14a7144313df137b131712b3124f11ec1188112510c1105d0ffa0f980f410eea0e940e3e0de70d900d390ce20c8b0c320c020bb90b620afe0ab20a5909dd09b8096f092608dd0894083d07e6078f076c071506bc065806010576052c04c80471042703f803a1034a02f302800250021401a1013d00ca008b003f0000)) else (if page < 19 then (0x1c40a082000fa06501800b63c05e02080dc03e0190074b00d804101780b404800c8e01840aa03b010007c03bc401800bc05a01f00e8046000e206e02480a404c0118f01fc09e02f010007c035c405f02b413e09d048f101e60e1067827c133e20cd05d82b4148091b5055507f02700fc01c8c01840aa03700f806630025010006401e0079401e40ca030014809a300580208074032016bc01fc0f2068030815e5003701780b4052008fd07983701980bb0567c83241520a60520223341780ad05502a41232c01800b405401d002de00fe07d03c812406fcfc1fc0fc03f01f39f83f81e007e03874107803000e0040ba409c04800700219781800900200042e9027812001e0085d204c0240030010ba409e04c0078031cfc1f80f003e01c3a083c01500700147101fa0e10608267880f1070830413fd041e00ae03800bb88100070830413bd00c105682a414dfa0f3078838419bc40708304161c0c047c20c105b82c006f6e0ae05602000f2071036019407c03c01d80dc06002f016803a5c072032013c07c03701800bc05402200900380140049702b80e406e03200f806e03001780b402400e0025d82000fa07403881b80d806801f00ec06002f0076002a010007903b01a008203e01e00c0052026c004001fc0ec06e02f010407c03c01c00c30010006e02080f807803801800bc05400ec004001c40dc06c028010407c03c01c00c25c11e05b81b806e030017808003e01a00755408802100a004f02280c00400110046002000dc04101f00c005e026010003b8807601c00c005e026010007c02c00e8003881b80d805001f00c005e0260074001f40e807103580f8076030017803a000fa07a038819407803801800a404de40dc06701f00dc06403001780a802d0007f038819c0bc05001f00c005e00e8003e81e80e806102e01600a003c0105e02500b704001e40ca03701800a6aa07101e60be04e826412200a00379834017c0bc05d82c0140091045f0033417c0b805702700c004000fe801e00e006002d01500a404c00c,0x173d16e6168f163815e1158a153414dd14931449140013b4136a132012d6128c124211f811af1166111d10d31089104a100b0fcc0f8d0f4e0f0f0ed00e910e520e130dd60d990d5a0d1d0ce10ca50c750c5d0c210b560aa409ff095b08c4083a07b00726069b061b059e052004a3042603a9032d02b0023301c2014f00df006f0000) else (0x31a02d815c0a8013eaf07f01c40de064017f1507f03f00f807103780bf8183a81cc0e403501980c92006e02800f806e02f01480800320110074801b80a003e01d80bc05a02000e804401d1905d82780dc03b01800bc04001f00b003bf81840b603e01e00ec05402000e8067000fa06102f014009a04101f00e00418007d03081780a004d02080e0060020aa8141037013c09203e01b80c005e029e201fc0e204d017808003e01a0088032b00fa07903280e006002d01500a404d80080034010407c03c01800a404c024ae037014007c03001780b4040011005db82000fe06b01e00ec06e030017806af012804001e40ec07101c00c00520268c03e41ec0e805c01e00ea02000c805a000f207603a01a007c037019009802d7808c02dc100079034016006e02000cc001fc0e206702f00dc06002f0157102f811c04001f40c20250100076800dc06002f00f80640280110047102fc12e04001fc0ce03e01800be000fa07403081780b605001d80838806e01f00c005e02000f8064017c40bc04601000790308080032008e205e0150079038816008203e014db82000fe06b02080ec06e030017d5409701b807c02f01680a401c004e204001e20d002080bc05a0290105701fc09e03001780a804001f00d4001fc0ec04f01f00bc04001f00d5b817808203701800bc04001f00740010407603801780b404802000671025811c01800b404001d002f1010007f03881ac05e02d0125540e200f806002f01680a402355038811e01f007c032011004df025808003e81ac076030016cb80dc04f01f00dc05e029008d5408c016006e02000c80280116003f81f40c205002781340412e038819c07c03701800bc055c403b00bc05202000f80640237c08e02000fa05b01d808003bf008003c81d80ca030014809aec0fe07903880ec06e02f014dc00fe071032810405e025e202a413a09904882100312c03600c005a02400e80478814101f00bc05a029008cb80fe06701b80c005e02ab801f40e206e03401400611c04e01840b603b00e8067fc1e20c105e02dc160040bc02000fe07903a016006f1c03e813405a02000e80525006702480c005202400cc780c204f01f007c02c0118c016006e02000f80640297c04001f40e806102d80eef00f803e81e40c205701bc600b005701b8080032014,0x1a5a1a1b19cf1976191d18931809177e1702168516081588150a148d1410139313161298121a119d111f10af103e0fcf0f5e0eee0e7d0e0c0d9b0d2b0cb80c470bd70b670af70a870a2309bf095908f3088f082b07c5076106fd0699063505d2056f051804c1046a041303bc0365030e02b80261020a01b3015c010500ae00570000)))) else (if page < 23 then (if page < 21 then (0x7f83f41820b8050027c0817004001e40e206e02800c00539701820bf02f00c005a029010007c03a01100700237017807c03701800bc05202000f806401d7807c038010007c03201600a003801110030813406002d010004401d1e02f00f804001f009ca00d003001780a402200780030817809203800c80500232c03e81ac05e02d014d8010006102e016009e02094012406e03001780b40531e030813c07c02000f806801d9a0c50608274134099fa04f02680c005a02000e804401d6004001840bc05c02800663c03e010007c02600ed5c1c50b002000fa061027808003e01dd5c1c50be047023008003e81d00c203c014808003a019c005702000e406e032010407c03701800bc05a01200700125807d03580f006002f01680935707140a204f008eae0e285f023808003e81e408203e0180074033ab838a14104001f40f203c01c00c005a029a0030008203e01e00dc060020d5c1c5030814409fc408003041417809402000f207603380c0052026d5c1c502aeb032e87140cbac0cba1c5038814409fac0cba1c5028813c023c0c1c808003f81c80e206e03201780a004f01f00bc02200ed6065d0e28017e817c0bb05502680750006102f013c0920300178080032011ae03901b80c804901f00dc06002f01680800240110070030009c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c0220095f82f008003f81e40e806702f00f80717c04001f40f206c02e0106000c105f02b4152040d6065d0e281840a204f8e017004001d00d003358197438a055e283000a200ff405e02dc1640ad0548253c01c00c005a02a010006402c011002d540e204640f6030017808003a019008c600f205501b808003e019b704001e40ca03c01b80c806002900a71018008003c8194082030014f1018007f03c819408202000a6801f00dc06002f01500a404800ec0056027008003d01dcb807c03b01800bc05a0260075040da06501e00e0064014e203cc15a09f045df80e203cc17bab838a005aa804f017803c0097004001c40dc06502280c2c008003081780aa045010554088014008a030017808002200f00663405b02b808203f,0x187b182517c1171a1691161515b11567151014ad1463140c13b5135113081299124211f8117810c410060fa20f630ec90e3c0dd80d990d690cf80cd30ca10c550c090b480b160acd0a50098508b7083907e20798074c070206d006a0064a05cf054f04f8047b041703b3034402fb02970240020301d101ac016d011600bf003f0000) else (if page < 22 then (0xf605f02dc14c09601b6b032e955038a11002780c00400110044a02300b701b80c005202000c804400bc407203501980c50425540880140092030016808002200e88018409203000c804401dc407883b01b80ad04e8244119c407d02f817808f045f1028208003c81840aa03c01c008003bf00f305f0278102061020fe83c41780ad0550244119c4079829013a09000c00430017e07e0308154083c406002fc0fc06102a8106aa071028203e01e00c005e02000f80128207402a80f00700320148017f81fa0fa07c03d01c00cd06002f013b0107c83c4180011b702f010406e02f010007c0237804001fc0f206102a80e006fc409704780ee03e01800bc04001f008d0410006102a8140078038019009004174823809e04e02400c205501d80423005802a80e004001900b6002ec16e08003f81b80bc04101f00ec06e030017d8010006102f01540a0020bc02000fe07903a01840aa037b003f41f40f907b03b01d00bc05c02000c20500105540e204b823c03e01800bc04001f0088038009c405f827f880ff05ff903081780b005002080f80780300107f83cc1dc0cf05f027efc08003f81e80dc04f020807f1a03fc19e0be057010407e0180084001c40dc05d028013408a030010004401d8004101f00f0070030017808c04000ee0617807e03e01e0072024806758197438a16004001840bc05802780835813c09804b82265803c01780b4054011002c7807602f010007c02c00b8f01840bc03e01d807c03a016ba0090037014009e03e01b80bc05202000ce34057027808203fba00900085d004c0062e8027803d74013801cba05a70115d22d4808ae9169c13c02200f5d827c1360860425f809402a013009003c81c4060026de05f02ec16e0a004f82381090006082ec1700b0050027e000fa07902b80dc04001900a4b80fe06b01d80dc06002f014dc010007103701940a00308003c81d80e206e0328140070030f406082e01640ad05482522004f02680c004001d008803a30079030808003201600463405b02b80fe03f,0x174016f7167715f915af153c14e51481143713b91363130d12b6126d12161196113210b5107810150fb10f330eb50e420deb0d470cf00c8c0be70b4d0b2a0b070a8b0a4209de096b08e1086407fe077e074206eb0694063005a30564053f051a04f504d004ab04860447040b0398033502de027b021701c0015000fa0096003f0000) else (0x9601b009a03c01800b405201dd841c506a71023c06102d807c0338d038811806082c015206102a80f805a01d00c80478811807f030416009f03f01e40c202d00f006402955038808003e81e40ec06801780a40237104001e40ec06801800a404d1c03e818407802000e80680291c030815407802000e80680297e8ba20ac05400978817e09702000fe07102f00f805e00ed0c09104481e40e2069e203fc1e60c10277102f20fc079838018208003c81c40dc060017cb80dc03e01780a804c011c685540bc83cc1e00ec06082b80e006e01f00ec070026e060fc07981f40e206d0335801e60f004001f40c205e02c0158040011e040f303c81840b4059d5e0f307002000fa07903881840bc05001d80e0041f40c205e02c014008203e01c00c00412e01f00c005e02300771028004101e00c00418d8ba212805b02a00d003001780931a04a015006802080dc05e024aa805e02e00f807802000f807403200e00600123003801b80a404001f00c8016800dc05a0290088038018007fd07c82ec1700b20520252fc07f03d01e40c205e01f00def007d03c81d80c205801bca006e02f0148090022008e203cc1780a004f8274133c407c838418209d0206f02dc14009f04d023b0010007f03b01b80bc04101f00c00417804001e40ec06502280e2fa0b704001e40e805801e00dc06402000c80523806102d80ec04001d0067101820ae05602a0140090e203041600a0d6065d2aa071422004f01800a4040011aa81c409704a006002f014804400dfa0f907b03a0183c507b02e016e0b2053025b8183c00e1fc0f307002f814009f04d025b5783cc1c007902d01640a9c50268017041700ad0548298111c4078830414110028013406002d010004401dc80d4062830413a09a04c8258109da0b105702ac115fa0e106082f81700a002062830417c0b0054828013e09904401038803f00fd54022807402200d0036b032e871410007d03c81840bc05001e00740338006c02080ec05e02d0148082800c003e81c40820380180082b80e406e032014007c03701780b404001200880380100048f017806e02f010007c03200ed6065d2aa07142200c00180080022008,0x18c81864183f17f5174e16a9162915c5156114fd14be144013f413b7131f12c8121411bb113010e4103d0fc10f770f2d0eba0e540dba0d560cf40c9e0c3a0be30b8c0b350aeb0aa20a2509ce093608df0888085807d80765072906d206ad064a05f105ce0585055504f10481044503ef0372034f03030269020601a200e400800000))) else (if page < 25 then (if page < 24 then (0x4001fa0f307082f013bfa0f3070830417809daa807f03e81e40e406e03201780a803e01780b405202200900380090007883041700ad05001032e87141e60e106803001760b1050027813809904882380fe079038810006197438a0f303f81e40e204f01f00c005e00ecba1c507982d815c09003f81e40e204f01f00c0021c0c2fc1780b803cc0fe07903b01c40d803e01d80e006197438a0fd079838419e0cc0500278138099048e8707f03f01f00f307083701a00cc0500104076037cba1c50b803cc100079038813c06002fcba1c507983c01800bd05d82b815809c04882000e20410178063cc1820be05d8268075ac0cba1c506782c0140099048eda0e283581a806502b5c0100071037019c09e0490185f810007f03c817809e037017f883341760b0056821b5785041b40d606a02000fe07103781840be05001e00e0060020ed45d00e204601e009803080f806002f014808003a019008eaf07983c01c008003e81e40c205e01d80e0040011aa81c405682a4122005e203e81780a004f825810c084cf06482b414009d0488220109e20e105b82a41480a004c8244109c80d406783141600a90500244109c507c03c419e0cd06002b41500910425d82dc13a09904882137819e0be05d82dc14009f0426f033c1820bb050027c132084d5e0f006d03581a8070de06782f81760a004f82641099209104502271a15f826c12e09402d815c0a804201b809e04501f00e006e030017f883341520a004f82474015a0a9050024411d7401820a100e0062e8030414201e00e5d0060828403c018cf064831c1760ad04e821009f9e09f0478212000ff072035019e0be05be482a4114089f106783341520a004882133c12208f04257e2aa804ac01554120012008450218109b00a004c8258111e00d006002b81500a00488238111c507b02f81700b7059029afe07903b01c40b004101f00c00410007903881b80c205e0280124060020a782000c205e028013408a030010004401dfa0e104e82681337004001c40d604f02680c2000fa07103081780a004f02680c005e020b002000c205e02c014003b0007f83e81f00de06b02f816d1e02f00f806e01f00e80680337e04001fc0f406b02f013c07dc08d8611e06d03580bc04f01f008003e01d00c803a5c06702780f806002f014803be41e20e906a033018a084,0x1a9b1a511a08192d18d617e1175416ad15f9155f14b81438136a132112bb126f120b11a7115e10900fcf0f280edc0e780e150da50d350cb70c6e0c0b0ba80b5c0af90aca09ef09a6095d091e08df08a0083d080e07b707880732070306de069f067d064105d1057a0509048c040103c5036e02e4028d022901c5016100ba00560000) else (0x11c07c03cc15809c03c01840ac03b00c80500220060027e83341820ad0548232e008003881b00d00610180046aa83cc15802caa81c404502100a0030016808003e019008f101e60e006f830017c0bc05b82b813a05e02000a8032011e203cc1bc0c005f02f016e0ab04f8274134096030810007c019f3070030017c0bb05b817c081c407c83cc1c00c005b82ac13a09a04b810007c019f306f02f81760b704f8264123e60e006002f816e04001fe5d0e283cc18006102ff1423811807983801800be05b817808001df3070030016e09e0206b032e8714180061028f102c00f3067830016e06102f01700a0040b003cc1800b803081780b805002070307982000e206e03080f807603701800bc02200e00479830015a09d0200044014009ed61c407983c419e06102f807fe01d80c005a024010007c02c011007002fcc17c0b7053026410f5500dc061028013c07c030017809804001f0088038009c0c1e606f032013c05fabcaa80f302a007c03601900b8013cc043c0c2e00fc07982000fa079038814009e030014c001e20c105e02a4140040f305682a413a099ff079838419e0c104ffe03e01e60f00408106fc83f01f00f3078030015c080037010407c03b01bf030a083cc17607d03c81c408203b01b80b7880f306082b015009c04c0213cc1a00be05e02ec1520a00488224109e40e206102f016009e03001780a403bc407d02f014009f04c824410dfe0f3070833817c0ae04fef03581760b6050027c13008e0430212e887101f00f306002b815007f02f0106e887101e60bde203cc1c20cf050027c123c507983800fe05f027fc03cc1c00b704f8274133e60bb05702ac14009d04d0264123c507c03cc1c20be05d828013e09c048fc03cc17809d04081fc083c407982f4120010e0617e07982000fe07903701900bc03e01df883041760b8050027c081e60e106082dc14009f04e8240080037e040f303f817c0a804fe065a7079838418a0c104201fc0e206402f014009e03e017804401de60c105d827c13a03af907983841820ad050010381830415a0a004081fc0fa040e203f81e60e0060828013e09d04c0140076018d0e0fd07982f013a07103680b7b583cc1c20c906081e38a0fe07983c00de04fd5e17e07f03cc10007f03e81900a804f01f7101fa0f3070833c1800a8050027813a09103f8103f41e60f107082775783cc1c0060,0x1b191a671a1e19ba198818fb183c1770170d1668160515af156314d8148f144313b813471293123011ca114210f910450ff90f860f710ed70e800e440dfb0db20d0b0c7e0c1a0b9d0b210abd0a6709ea096a093808e10897084107d1075306fd06c0063305dd05600514043903f0039a0334029c023601ea01a00113006e00320000)) else (if page < 26 then (0xe203cc17c0b005682a63c0f307082b814209102f00f8076037017007f1a85f81fa0f306782b815807f03c81900a804f020dd02d307102380f307082f015209102e00f003a00c9604701e60bb05702b013806c02e013407803b0176870e203cc1e20c005802a4100061020eaf0e205e01e60f104001e40c205f01c6af0bc03cc10007f03c81840be03801bfe83e41ec0f105c02a75787101e60f105481f40c2041d5e14107982000fa0790308178076037f307883341800ad0540290122041e203fc1e60f107003001700ad048810005e00bcba1c507f03cc1e20b803e81840a004f01f7983801800ae03f810007ffe0f307883841800ae056eaf0be05e01f00f304001f40c205401d80dfb587101e60f107082f015a040fd07983c41c20bc056f101e60f105f82f015a0a804880a3cc10b2801c00dc060029012003c00f740aaa0f807981e3a003cf5783cc027820b704f8264128088ba055507983c00e17e41fe0fc07c03cc1c20cf06002f810004101f00ec06fabcd0e1c407e03cc1c008003c8074029abc1e60e004001fc0f207103401680a003700eeaf07983800f205a02cf101fe0fd07983c01c3c407e83cc1c20c104e022b8a0f9079813b8183cc0e206f032013f4384b81e60f105f027c0c803e01b80c005e02a014809b5787101e60c005602a01300410180062f012804001e40ce03701800a78187101e60c004001f40f207102080c0053500790280124060029010006402200ef307082f812007103780bc0211807c03cc1c003800c804fb587101e60f006082a00f0010c6812807c03cc1e00a802080dc05e023e061c40a083cc1e00a804f01e408203001780138187102820f303c81c408203001780a71a155038814107982b813c03e01e00c0009c407882b4153c407983c418009e04e8102300f307001e4070019009f101e60bd04880c0033c407983c41820b80580240021c40798300138079030810405a02200e8064009c0c2f00f303c81d80e206a02c0104070037b4e0f305700baf007903b01c40ca04101c7981a80c8037017809c014004f306002f813e071037810005fe20b80548298148088f907983c41d00c005b8046aa83cc1500280117c83cc1e20e006002dc130011f807983c015008003481240700300148067880fe07e03cc150028,0x1a2419da1942189b17f4174f16cf164f15cf1586152014a014301398130b12b5125f11d2116c112310b2109d10390ffa0fe20fbd0f740f350e810e010d670d1b0cd10c7a0c4a0bfe0b4a0aca0a6609d9095c08f908a2083c07bc072206a2061505e5058e053704ed048903f10364033202db0278021501cc0176013700d4004a0000) else (0x1c507f03cc1e00cf06283001780bb05b02b81560a804f827410807102780f806e0300178080021c507983c01800bc05d82b815007101f80dc05fe60f006002ec15c09f04e01c407c03701780432e87141e60c0038810407c02ff307803001760ae056027c0e202f0087141e60c005d82dc15c0ac054027f880f307802ec15c09f03880bc021700b003f41e60bc04001c40c205e02780bfe01e60f005f02b8102071020f983c01760ae054827c0e202f0087982f01760b7054827c0757009603c01800b805702b01520a604001c40dc06b01d80c005bc4079827c0e206f033019005f974aa81c5079830017c0bb05c02dc13408003c81c405fe6031f3060828413e095ed61c407883041780b00107142000f3078833c1820bb05b02b01520a103e01e40c005e01f00b003e0110077f83cc1e20cf06082fbf41e60f007083141820ace040f303f81840be054cba1c50b003f41e60e006082000bc04fd5e11e07981fc0bc05402780f806e01f008802f6183f81e605f027807ff41e60f106082b72e87142c00f307002000f205e028013c09be60cf06282c015a0a0048f9833c18a0b004f8274123c0c2fc0f304001fc0e206e032017807c03b01bfc83cc122041e283f81f80f90798300121fc0fd07983c41800bb05702b014209e048817809e0400027f83e41e60f1054f983c419a0c005482040fe040d5e0f302f815009e01fd5e0f307002000f207403081780b405402800dfcc1c20cf06282c015209f048f6b0e203cc1e20e1057027c0fbe60f107003001600ae054827c122040e203f41e60f107003281600a904e024411c08cfd07c83d81e20a9,0x12ad117910e1104a0fe40f670ef60e850dfa0d970d270cd10c050ba10aed0ad80a9c0a43094308fa08a4085807d8073e06f206b6062905d3057d04e304b4045d039f0363030002b4021a01b7015100d4003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1705 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9181 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank) i else 0x20000000000000000000000000000000000000000000000000400900000000802118404900a000001000020000000080004081800100010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9182 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9182 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9182 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9182 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9182 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9182 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9182 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9182 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9182 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9182 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9182 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9182 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9182 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9182 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9182 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9182 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9182 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9182 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9182 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9182 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9182 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9182 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9182 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9182 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9182 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9182 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 41, refAt (1664+i.val)<9182 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1705) : refAt i<9182 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9182, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1705) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9182, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1705
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x297827180a5e09c2029785e180a5e0a92029782a280a5e0a820297829e80a5e141a0297856280a5e0aae029782b580a5e07d60297868b80a5e0ac60297822380a5e0a72029783ca80a5e052e0689814c81a260dbe068981eb81a261006068980f081a2615460689808281a260e4e0689834481e8e158207a3817f81e8e119207a3832881e8e060e07a381538203a03c3055900f0c112c03c3066f00f0c2b1403c3055700f0c335c03c305f700f0c184403c30d3500f0c313403c304ef00f0c083c03c30c3700f0c1e1c03c3087f00f0c07840f4702fd03d1c2e740f4702fb05604183e189a060f820a8183e1326060f83a482092076b061101dac3344076b094f01dac3134076b066f01dac1554076b0d3501dac1564076b044b01dac293c076b00b101dac02cc076b0ac501dac155c076b056b01dac0fac076b0d1701dac158c076b044701dac137c076b04e301dac1384076b0bc301dac1524076b054501dac1504076b053d01dac14e4076b0cd701dac17dc076b0b2501dac2a4c076b0c6d01dac0824076b021301dac2a8c076b036101dac0f5c076b041501dac2bbc076b099301dac1d241049039b866880e6e086a039b819780e6e0c22039b84a780e6e0ad6039b81f580e6e1a2e039b82b180e6e088e039b826f80e6e09c6039b827080e6e1786039b82a480e6e0a8a039b82a080e6e19ae039b82fb80e6e164a039b869a80e6e189a039b833d80e6e0c66039b82af80e6e0ab6039b81da80e6e0736060f817a8183e013e060f85008183e0a46060f81f18183e06c2060f814c8183e1576060f822a8183e1526060f80558183e0426060f80988183e07ae060f84618183e149a060f808281ca2076b031501dac0724076b052701f140e6e0abe039b82ad80e6e0a0a039b831980e6e19a2039b84a780e6e0ad6039b81f580e6e164a039b869a80e6e189a039b828a80e6e0366039b81a080e6e04b6039b812f80e6e076a039b82a980e6e18320bde81a0c34d4068304df01a0c138c068304e101a0c2f0c06830a0b01a0c15240683054501a0c15040683053d01a0c14e406830ccb01a0c156c06830a0901a0c313406830cd101a0c253c0683051501a0c02ec068306fd01a0c0bbc0683091901a0c0bb40683081101a0c19ec0683034101cdc13c4073704ef01cdc13b40737030d01cdc0944073704bd01cdc135c07370b9b01cdc0e6c0c1f0a5901da414160612050586048141604be0abe821ac34d4086b0cd7021ac3134086b0643021ac152c086b0547021ac150c086b053f021ac14ec086b04f1021ac13bc086b0d3f021ac3514086b067b021ac10d40a0b06110282c13540a0b02570282c30540a0b0be70282c2a940a0b03210282c0c6c0a0b03230282c25340a0b060d0282c09440a0b01f90282c14e40a0b0a9b0282c19fc0a0b02ef0282c14f40a0b05350282c220c0a0b043f0282c15040a0b0ba30282c28f40a0b05670282c14140c1f060f03d1c232c0f470d4103d1c11540f47033103d1c02bc0f47014103d1c02cc0f4700b703d1c02ec0f470b5103d1c1e8c0ce5060f86a28183e086a060f812b8183e1a7e060f83088183e0646060f83068183e0cfe060f82788183e09de060f833d8183e09aa060f81288183e05de060f83218183e0a96060f82a38183e0a86060f85528183e1106060f82828183e0a72060f829e8183e0a82060f82a28183e0a92060f82f08183e1066060f85148183e148a060f869a8183e0aba060f82b08183e0f92060f80d78183e02ea060f83078204e0ac6081382f28204e062a0813815d8204e0bc6081386038154a0c1f0aa50307c14e40c1f053d0307c15040c1f0d350307c2fac0c1f0bf30307c0c540c1f0527019a414160c2205058552814160a720505829e814160a82050582a2814160a92050582f08141610660505832181416147a0505818d814160a96050582a3814160a860505829f814160a76050581908141615360505829a8141617460505869a81416013605058053814160aba0505819a8141602b605058521814161412050583ca81416056a0505838481416062a0505815d814160aa2050580ba8141618960330821ac3514086b067b021ac0c64086b0d3f021ac0ba4086b0d35021ac335c086b0c4d021ac13c4086b04ef021ac157c086b055b021ac3524086b04d7021ac3534086b0c39021ac232c086b0d4f021ac0bd4086b009f021ac148c086b0d41021ac093c086b0a97021ac1414086b0541021ac1514086b0549021ac1784086b0833021ac158c086b0553021ac111c086b0beb021ac1e54086b0177021ac064c086b00ab021ac10d40c1f04550307c183c102703570409c0d44102702b30409c1e14102701410409c0d7c102708770409c04140e350505817a814161a82050582728141609ce05058352814161a6a0505866b81416189a050582768141609c20505826f814160a7a05058500814160a7205058402814160f0a050580f981416154a0505854f81416088a050585518141610260505857f814160bba0505822a814160d8e0505844c81416094e05058055814160d6a050580bb814160a5205058641814121873055b061cc157c1873067b061cc34d418730cd7061cc190c1873054b061cc151c187304f1061cc13bc18730583061cc252c187303b3061cc0e141873053d061cc096c18730785061cc14e4187308c7061cc148c1873024f061cc0d34187304cd061cc2a7c18730a97061cc0ef4187301f3061cc204c1873088d061cc31c418730105061c4353e0ab60d4f80ad8353e0cf60d4f869a8353e19ae0d4f86268353e09e20d4f82778353e09da0d4f84658353e1a960d4f82a08353e0ff60d4f812d8353e1a820d4f81288353e049e0d4f828a8353e05de0d4f854b8353e01760d4f80f98353e09f20d4f817682bfa1a9b0d4906a6c135c1a9b0d4506a6c156c1a9b055f06a6c19ec1a9b031906a6c34fc1a9b0d3506a6c335c1a9b0c4d06a6c13c41a9b04ef06a6c1a041a9b0d4f06a6c35341aa3052306a8c07dc1aa3025f06a8c35440499) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19981978066607d60199830880666129e0199868b806660ac6019981cd80666158a019980cc80a5e062a029780e480a5e0f2a03e280ccc184403330cd100ccc253c03330c4d00ccc19bc0333055500ccc34d40333055900ccc112c03330a4f00ccc06cc0333018f00ccc02ec0333055700ccc15ac033303eb00ccc345c0333056300ccc2c94033303b500ccc0c040333029700ccc154c033309c700ccc2f7c033309d100ccc0604033303d100ccc1934033304f500ccc0a540333049d00ccc06640d1303d70344c2d6c131d029781da80a5e06020297830880a5e19a2029784a780a5e189a0297833780a5e0aaa0297869a80a5e0ab20297822580a5e149e029780c780a5e02620297805880a5e09be) (ReplayFast.packedGroup 2 0x14bc190c052f054b014bc151c052f0543014bc1624052f0a0d014bc19bc052f0559014bc1554052f0447014bc076c052f07f9014bc1504052f0545014bc1524052f05e1014bc34d4052f0c4d014bc223c052f0181014bc0ebc052f0c91014bc2fc4052f061d014bc307c052f0307014bc33c4052f064101d44066619a20199821a806660ad6))))
def a0 : List (Nat × Nat) := [(204,0x3cc1e00bb057027c05e010), (240,0xe203cc1e00bc057027c13209103c81840bc041), (331,0x7102fc1780b803cc15c07f03c81c408202e), (416,0xe283cc1e00c005f02ec15c08003801b807c02f), (642,0xe283cc1e00cf05d827c0de04f), (775,0x1c0823811807982700c205401d80dc03a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d1838580f4605ca03d1812680f4605de03d181da80f460dfa03d1805d80f460a2a03d1818a80f4603ba03d1862180f4617fe03d681dac0584076b016503264010e05e60043817a8010e0c22004382ad8010e11960043826f8010e16fa0043869a8010e189a004382718010e09c2004381da8010e1786004385928010e06de004383198010e07be004381b08010e0a92004385058010e0c2a004380198010e088e0043822a8010e0a8a004380568010e0a820043805a8010e0a7a004383858010e0e1a0043829c8010e0092004380268010e19960043832a8010e0086082481dac0bcc076b02f501dac1844076b055b01dac157c076b08cb01dac137c076b0b7d01dac0c64076b0d3501dac335c076b0c4d01dac1394076b0d4b01dac1504076b053d01dac14e4076b05f501dac2a7c076b003301dac1154076b03b501e8c0c5407a301cd01e8c076c07a30c4301e8c1db407a3077d01e8c158c07a303e701e8c137407a3029301e8c20cc07a3025d01e8c199407a3061501e8c1fec07a30aa301e8c293c07a300b504be40ed60c2203b582ad80ed605ea03b586a580ed60a8203b5829e80ed60a7203b582fa80ed6006603b580ad80ed60cf603b5818b80ed61a6a03b5862680ed609e203b5827780ed60a2a03b5848c80ed6016a03b5805d80ed602ee03b5817680ed614be03b5837e80ed6140e03b5817780ed6068203b583fd80ed613fe03b581da80f46100e03d1826b80f46097603d1811a80f46049a03d183cc81492076b0d3501dac3134076b091901dac0174076b051501dac02ec076b06fd01dac0c34076b04e501dac01ac076b0a5901dac20a4076b05e1050540d0605ea0341833d80d0609be034185be80d06189a0341827880d0609de0341827680d0604ba0341869180d060e160341838680d0605ca0341817080d06049a0341825e82c9a05e706110179c232c05e7067b0179c0bcc0683052101a0c12f4068304d701a0c136c06830c4301a0c0d04076b0aa701dac026c076b009d01dac1504076b036f01dac0dac076b0be901dac0b8c0b550341846580d060cf60341829080d0609b60341862180d0609ae0341825e80d060ab60341818b80d061a6a0341862680d0609e20341827780d0609da0341818680d060a2a0341805980d06016a0341809880d0602ee034181a080ed602b603b586a580ed6076a03d1850380f460a8203d1817780f460a7a03d1851d80f460a7203d1840380f4605ca03d182fa80f46153e03d183c880f460a2203d1801980f4614be03d1852c80f4605c203d1812181fea0683067b01a0c1484068304db01a0c156c06830c4d01a0c138c068304df01a0c13840683080d01a0c215406830bc301a0c0dbc0683036101a0c250c0683034101e8c297407a3030901e8c302407a3062701eb40bce0c2202f382ad80bce0cf602f3826f80bce16fa02f3869a80bce189a02f3827880bce09de02f3826c80bce0b8602f3812780bce05de02f3817280bce05e603d181da80f46164a03d181b780f460c2a03d1801980f46138203d1838580f4607c603d1805a80f460f2a03d1818a81452076b055b01dac232c076b0d3501dac3134076b015b01dac3504076b0d4b01dac1454076b054101dac02ec076b053d01dac1bf4076b053901dac00cc0be902f3830880bce0ab602f382af80bce09b202f382ef80bce0cf602f382e180bce045e02f3866b80bce063202f382ee80bce119602f3869a80bce189a02f3827080bce09ce02f3826f80bce09ca02f3855380bce013602f383c780bce013a02f382a080bce0f2a02f381b780bce06d602f381b880bce0a8a02f3818a80bce17d602f385e480bce088e02f382a480bce02ee02f382d580bce0bc202f3858380bce099202f3841980bce06e602f3835280bce0f2e02f3815980bce09ba02f3836380bce177e02f385d881ad203c3067b00f0c066403c30d3500f0c334403c30c4d00f0c190c03c304e300f0c138403c304df00f0c1fe403c3032700f0c24ec03c3036900f0c18bc03c3054100f0c184403c3054500f0c291403c303a500f0c157c03c3055b00f0c152403c30d1700f0c290c03c305e100f0c343403c305d500f0c20cc03c30cbb00f0c076c03c3044700f0c04fc03c3017700f0c05ec03c3051500f0c2c1c03c300ab00f0c0bd403c3060300f0c0ebc03c302f300f0c148403c305df00f0c1e5403c302b300f0c1e5c03c30d1f02b7406661a6a0199866880666189a019982718066609c20199826f80666033201e183fc80786064e01e1849d807860a8201e1830880786074a01e1868b807860baa01e180ed80786088e01e180f080ed60cf603b582af80ed60ab603b5828280ed6027e03b580bb80ed60a2a03b5805580ed605ea03b5822a80ed60a46035481cdc19ec0737052301cdc084c1849013f8321804fe1486013f8522804fe0a8a013f82a4804fe0bc2013f869a804fe061a013f8272804fe0e06013f809a804fe027e039b841480e6e1722086680f0c184403c303a500f0c334403c3093b00f0c138c03c304df00f0c138403c30d1700f0c175403c301db00f0c34d403c3055500f0c156403c30ac500f0c1efc03c3017700f0c063c03c301b300f0c0a5c03c303b100f0c0784073703a901cdc30d40737021306164078619a201e1849d807860c2201e181d28078609c601e1826f8078609c201e1868b807860baa01e1869a807860aaa01e180ed807860ab201e183df8078602ee01e180c780786036601e1814b80786076201e1809880786089601e18321807860a9601e182a3807860a8601e182c480786141a01e18223807860ff201e182a0807860a8a01e182a4807860a7201e1862680786073601e1818080786053201e180f080ed60fce03b5855180ed601d603b5808281ca2073700b101cdc02cc07370ac501cdc15640737055701cdc155407370cd701cdc17dc07370c4d01cdc138c073704e101cdc137c07370a9301cdc31b40737020901cdc2a8c07370a9f01cdc264c07370aef01cdc1054073707ff01cdc1d240afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbff030ac0f7c0c2b01dd01eb413d60ab604f58019813d609b204f5817a813d60abe04f58465813d60cf604f5826f813d616fa04f5818b813d61a6a04f58626813d609e204f58277813d609d204f58273813d609ca04f581e8813d602b604f5821a813d60a2a04f5848c813d6017604f580bb813d605da04f5837e813d605de04f581a0813d6049a04f583fd813d605ca04f5802e813d60e1604f58503813d60c2a04f583aa813d6092609f8821ac0c54086b01df021ac076c086b0c43021ac2ffc07b103d182ad80f46006603d1826c80f46119603d1833d80f4609be03d185be80f461a6a03d1862680f4609e203d1827780f4609c603d1827080f46178603d1859280f4607be03d1840880f460c2a) (ReplayFast.packedGroup 2 0x21c1844008702f30021c0bd400870043030ac13d40c2b036f030ac2a840c2b0d4b030ac14e40c2b0541029e413d6189a04f5817a813d61a6a04f58465813d609b204f5821a813d60a2a04f5805a813d607a204f5827a818561a960540821ac0c54086b0c43021ac10d40c2b))))
def a1 : List (Nat × Nat) := [(33,0x1c507983c01760ae04f024408202f), (159,0x65d0e285c01e608003c81c40dc04f), (204,0x1e60f005d82b813e010), (240,0x7141e60f005d82b805c010), (416,0x71423c0f305f82ec16e0aa053013c03e00e), (461,0xe283e01e60e105f02ec13e091), (474,0x3cc1e0070037819009e02f), (488,0xe284781e60f006002ec13a07002080f805e01f), (538,0x3e01e60f005e0274102041), (634,0x38a0f3078030017e0bb04e810405e01f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f83eb8013e098e004f83168013e0ebe004f85b38013e0db2004f819a8013e111e004f81998013e009e017180b880786008601e185d080786044601e1812380786095201e182578078604f201e1831c8167202e305b100b8c2c4c02e306e900b8c17fc02e3029d04ae4013e154a004f829c8013e0a7a004f82a08013e0a8a004f82a48013e0bc2004f84198013e065e004f82ac8013e0aaa004f83218013e0a96004f82a38013e0a86004f829f8013e0b0a004f84d0832aa0087075f0021c13c4008704ef0021c129400870af10021c18f4008704b50021c12dc04a5003580cc800d60c86003582a5800d60a8e00358278800d609de0035833d800d603c200358021800d60d1200358027800d605ea0035801a805c612960171818f805c609aa017185f3805c6015201718052805c604a20171819a805c60cfe01718259805c60c16017183dd81832006b02f5001ac1574006b015b001ac1584006b067b001ac190c006b04f1001ac13b4006b0611001ac0db4006b07fd001ac00d402e300a900b8c029402e303c100b8c0ecc02e3079500b8c319402e3031500b8c0acc02e302b900b8c0ef402e3013f00b8c064c02e305dd00b8c132c02e3021f00b8c05c4044f08c70113c0914044f022705f2417760c2205dd83fe817760a8a05dd82a4817760bc205dd81d98177618ca05dd866b8177609e205dd827781776061a05dd82d581776069a05dd825e81776156a05dd812881776049e05dd8290817760bbe05dd829481776096605dd810d81776177e0bd080b8c157402e3015b00b8c184402e307fd00b8c04fc02e3017102eec0cf40bbb037902eec190c0bbb054b02eec151c0bbb058302eec14f40bbb053902eec2a740bbb053302eec2e940bbb0a2902eec0db40bbb054502eec15240bbb0d0d02eec0ecc0bbb0c4d02eec17740d4b04cb0352c0b840d4b0d370352c0b940e1d0689866881a26065e068983088253a009f055d0027c3134009f06430027c152c009f05470027c138c009f04e10027c137c009f015b0027c1854009f06110027c0db4009f05830027c1ff4009f033d0027c0de4009f00330027c14f4009f05450027c28a4009f0a3d0027c290c009f05390027c1524009f0a9d0027c3434009f05330027c2e94009f06890027c020c009f01750027c1c2c009f070d0027c1994009f02e10027c313c009f03050027c0d34009f05dd0027c0104009f00450027c1954009f057f0027c013c0ffd05dd8308817760ffa05dd82b08177619ae05dd818c817760bba06a585d381a961a6a06a5832181a9609e206a5827681a96076606a5863281a96179206a5826581a96043e06a5812181a9610ea06a585f281a9604ba06a581de81a9617ee03c08344c0cf40d1303790344c190c0d13054b0344c151c0d1305830344c14f40d1305390344c2a740d1305330344c2e940d1307fd0344c15140d1305490344c17840d130a3d0344c29140d13055d0344c0db40d1300330344c056c0d13067b0344c34d40d1304f10344c13b40d1306fd0344c1cb40d1302ef0344c0bb40d1300710344c0ecc0d130c650344c1a240d4b0b9b0352c12f40b850689832181a260aba068983fe81a2614860689801981a2602b60689869a81a2604ba068981e081a2617ea068981de81a26099a0689843a81a26060a0689833281a2602e203408332c34d40ccb04ef0332c13ac0ccb07030332c26540ccb07070332c0c540ccb03bf0332c0c1c0dd900718274801c609ce00718272801c600b60071802e801c60caa00718038827e20c2b055d030ac19ec0c2b0d35030ac190c0c2b054b030ac151c0c2b0543030ac14fc0c2b053b030ac13c40c2b04ef030ac13a40c2b04e7030ac13940c2b0aa5030ac0c840c2b031b030ac252c0c2b031f030ac14e40c2b0a9b030ac13540c2b0033030ac14f40c2b0535030ac15040c2b0ba3030ac15140c2b0a45030ac28a40c2b0a3d030ac15240c2b05e1030ac34340c2b02f3030ac020c0c2b06fd030ac1cb40c2b02ef030ac09440c2b0255030ac19fc0c2b005b030ac01740c2b0655030ac01c413f102f3855280bce0a7202f3829e80bce0a8202f382a280bce0a9202f3832180bce147a02f3851480bce063602f382a580bce0a8e02f382a180bce0a7e02f3829d80bce064202f3854d80bce0a6a02f385d180bce0cf602f3818c80bce19ae02f3862680bce09be02f3827280bce0e1602f3838680bce05ca02f3817080bce189e02f385f380bce128e02f3812a80bce162e02f3833f80bce1016094c8021c07840087067b0021c066400870d350021c3134008706430021c152c008705470021c150c0087053f0021c14ec008708cb0021c010c05e70aa50179c0c8405e7031b0179c0cbc05e7031f0179c0cc405e705390179c2a6c05e7009d0179c076c05e704470179c14f405e705350179c150405e70ba30179c291405e70a290179c28f405e70d4b0179c19f405e706650179c02ec05e700830179c02bc05e704550179c0c7405e702f3030ac2f9c0c2b06150344c0b940e1506658552819960a720665829e819960a82066582a2819960a92066582f0819960c660665826a81996063e0665818d819960c86066582a5819960a8e066582a1819960a7e0665829d8199606420665854d819960a6a066585d1819960cfa0665804e819961a6a066582788199609de0665837e819960e5a066581778199604a2066581268199604aa06658179819960a4a0665833f8199605ae0665802d819520c67030d0319c13940c6701550319c055c105106158552818560a720615829e818560a82061582a2818560a9206158323818560bce0615819a8185618020615816081e5205e70aa50179c14e405e7053d0179c150405e705450179c152405e701db0179c0c7c05e7009d0179c34d405e70c4d0179c190c05e7054b0179c151c05e705430179c14fc05e7053b0179c095405e702590179c19fc05e703350179c27f405e701810179c191c05e707130179c06a405e70b990179c2c0c05e702fd0179c1edc128d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e1805b80786184201e18552807860ab201e182aa80786085e01e182ab807861a6a01e18321807860a9601e182a3807860a8601e1829f8078609e201e18275807860b7e01e182e480786085a01e18192807860b1a01e1816f8078607ee01e1851280786102a058480b8c313402e30d3500b8c156402e3044b00b8c2d4c02e301b300b8c05dc02e300bb00b8c155402e3043d00b8c178402e300a100b8c10bc02e3055700b8c13a402e304e700b8c139402e3015900b8c073402e309c700b8c2b3c02e309d100b8c191c02e309f900b8c128c02e3041b00b8c267c0b19004f801a8013e1842004f82ab8013e0332004f866b8013e189a004f82788013e09da004f82748013e09c6004f82738013e0bae) (ReplayFast.packedGroup 2 0x113c0c54044f0aa50113c14e4044f053d0113c1504044f05450113c1524044f05570113c34d4044f06430113c152c044f05470113c150c044f053f0113c14ec044f041b0113c105c044f04190113c179c044f09470113c0c74044f08ef0113c132c0fa101e180bb807860172))))
def a2 : List (Nat × Nat) := [(26,0x38a0f307802ec15c010), (33,0x1c407983b81bc0cf05f02f017608b), (39,0x7983c01820bb057024005e010), (56,0x7032aa03cc0c803701780ac04e004), (184,0x1abc3880f306002ec0fe07102080bc03e005), (240,0x1c40a083cc12008003881b80ca03c01c00bc020005), (275,0x7102020f304801c40be02f00f8054020005), (377,0x71423c0f306082ec12005e01f007c02000e), (778,0x38a0f305d827812006e02000f805e010), (793,0xe060f303881bc0c802f), (818,0x170079830017607103701a00a0040), (836,0xf307801c0080010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ef834a80fbe05d603ef821680fbe13f203ef844f80fbe05da03ef804580fbe0ba603ef818281c62065f08ad0197c1784065f08330197c158c065f00b50197c02c4065f00b30197c1844065f05550197c1564065f00a10197c335c065f0c4d0197c138c065f04e10197c137c065f049f0197c1274065f06330197c0acc065f0c010197c128c065f0aa30197c2674065f0a9f0197c012c065f08df0197c1fc4065f07ff02bf407861a6a01e182f080786115a01e18419807860ac601e186528078601ea01e1818e8078607e201e181f980786153a01e1829980786174a01e181f78078607da01e183ca80786062a01e180c780786017601e1805a80786016201e18059807860c2201e182aa807860ab201e1805080786189a01e181868078609ca01e1840280786065e01e1824f80786093a01e1831980786056601e186008078603c203f9825180fe6113e03f9855180fe6105203f9848380fe60d1a03f981a880fe611be0cc28197c34d4065f05e10197c22b4065f08330197c158c065f0ca50197c2014065f00f50197c0c74065f05550197c10f4065f07950197c0c54065f018f0197c02ec065f06110197c1564065f00a10197c10bc065f04e90197c139c065f04e50197c1634065f06950197c10b4065f09f90197c18cc065f089f0197c0acc03c1031d81f880c7607e6031d854e80c760a66031d85d280c7607de031d81f680c76082e031d820c80c761546031d848382a7a03c30c0100f0c22b403c305e100f0c20cc03c3056300f0c0fc403c303f300f0c2a7403c3053300f0c2e9403c3055500f0c10f403c303ef00f0c0fb403c3018f00f0c02d403c3061100f0c156403c3055700f0c313403c3008b00f0c022403c3081f00f0c330c03c3073900f0c1d7403c3049f00f0c2a8c03c305e700f0c241c03c30aab01a8403d6115a00f5869a803d60c8600f582a5803d60a8e00f582a1803d60a7e00f5829c803d60a7a00f582a0803d60a8a00f582a4803d60bc200f58419803d60ac600f58652803d60b0a00f5803d803d60b0e00f5811a833fa00f700bb003dc02e400f70555003dc156400f700a1003dc34d400f704e9003dc139c00f704e5003dc1f3400f705bf003dc10a400f708d104fc4013e006a004f82aa8013e0ab2004f80508013e0aae004f80cc8013e1a6a004f86268013e0c86004f82a58013e0a8e004f82a18013e0a7e004f829d8013e154a004f81908013e0636004f81978013e063e004f829c8013e1536004f829e8013e0a6a004f82a08013e1746004f82a28013e0a92004f8027801ee0b06007b8225801ee16a6007b8571801ee02e2007b819a801ee04ba007b8626801ee0ab2007b8552801ee0a72007b829e801ee0c86007b82a5801ee0a8e007b82c1801ee0896007b818f801ee0aaa007b8050801ee1a6a007b818d801ee0a86007b829f801ee0a76007b8190801ee1536007b829a801ee1746007b85a9801ee15c6007b805c801ee016e007b821e801ee0a82007b82a2801ee0a92007b82f0801ee1066007b8610801ee065e007b8217801ee0aae007b83ca801ee01ea007b8184801ee195e007b8319801ee0cd2007b82df801ee085a007b8180801ee064a007b84de801ee00f601e183e2807860b0a01e183108078605be01e18343807860b1a01e1819980786093a01e184508158a01eb0315007ac313401eb0559007ac2a9401eb0539007ac14f401eb0643007ac152c01eb0547007ac160c01eb044b007ac0c7c01eb0555007ac028401eb0d35007ac0c6c01eb0543007ac14fc01eb053b007ac0c8401eb0a9b007ac14d401eb0ba3007ac2d4c01eb0ae3007ac10f401eb032f007ac078401eb02b3007ac0cb401eb00f5018ec089c063b04a5018ec105c063b0419018ec0fe4063904a5819681296189a04a5869a81296154a04a5829c812960a7a04a58321812960a9604a582a3812960b0604a582ac81296089604a585a981296016a04a5805881296016604a582a0812960a8a04a582a481296063e04a582aa81296014204a582a1812960a7e04a5829d8129609c604a582708129609be04a582518129607f204a584a681296009604a5846f812960fe204a583ff815fa094705550251c3134094704e30251c1384094704df0251c1d2409470b7b0251c1ffc0afd03f9862680fe61a6a03f9855280fe60a7203f9829e80fe60c8603f982a580fe60a8e03f982c180fe60ab203f9822580fe616a603f9805d80fe6017203f9805b80fe60a8203f982a280fe60a9203f982f080fe60aaa03f9805080fe60a8603f9829f80fe60a7603f9827480fe609ce03f9827280fe6128e03f9857480fe605d603f981fc8128e066604a3844a8128e064a04a386238128e0b0a04a3844e8128e11aa09f881fcc0bac07f30c4d01fcc34d407f30aa501fcc14e407f3053d01fcc190c07f3054b01fcc151c07f3058301fcc156407f3044b01fcc2d4c07f3055501fcc10f407f3054101fcc151407f3054901fcc178407f30c2101fcc150c07f3053f01fcc228407f3033101fcc329407f3058501fcc12ec07f3032501fcc30340eb1022780588089e01660227818f8089e0ab2022782aa8089e085e022786268089e0c86022782a58089e0a8e022782a18089e0a7e0227829d8089e12d2022784138089e15a60227817582ba201eb0315007ac313401eb031f007ac155401eb0559007ac028401eb0d35007ac0c6c01eb0643007ac152c01eb0547007ac150c01eb053f007ac14ec01eb0321007ac2a6c01eb0535007ac2e8c01eb0ae3007ac02c401eb00b3007ac2a9401eb0539007ac14f401eb0541007ac151401eb0549007ac178401eb0833007ac10bc01eb0557007ac13b401eb0227007ac179c01eb0ad3007ac0fe401eb0969007ac2b5401eb058d007ac251c01eb00f50251c127c094704a10251c132c094705290251c158c094708b5019940fe6189a03f9817580fe607f204a3845882ba2056703150159c14f4056706430159c152c056705470159c160c056705590159c155405670cc10159c0ae41881) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x32f829e80cbe0aaa032f821e80cbe0176032f805b80cbe0ab2032f805080cbe1a6a032f827180cbe09be032f827080cbe101a032f827480cbe09ce032f827280cbe100a032f844280cbe169e032f844e80cbe11aa032f83e280cbe0282032f82b980cbe0ac6032f82ba80cbe07d6056880f0c10a403c3042500f0c201c03c30bd50402401ee01ea007b818e801ee07e2007b81f9801ee153a007b8299801ee174a007b82aa801ee087a007b83ca801ee062a007b80c7801ee0176007b8456801ee0c22007b82ac801ee0142007b8217801ee0aae007b869a801ee09d2007b8273801ee09ca007b82f0801ee1066007b803d807860ac601e180f080cbe0992032f85ea80cbe100e032f819780fbe0b1a) (ReplayFast.packedGroup 2 0x3dc0fcc00f703f1003dc02e400f700b3003dc22b400f70d35003dc335c00f70c4d003dc03d400f70a9d003dc14cc00f70ba5003dc01ec065f05490197c1514065f05410197c14f4065f01e10197c0cbc07df0bd501f7c201c07df09b901f7c22a407df0a9f01f7c26741545))))
def a3 : List (Nat × Nat) := [(39,0x3cc1e00bb057024005e010), (61,0x38814107f83cc1e00be05702440e204101e00bc03e005), (122,0xba21c40a083cc17c091038810405e005), (240,0xbf05540e2024404a005), (275,0xe205041e609e04802000c205e02a80f0070010), (345,0x17e438810107f83cc1e00e106002b80dc03e), (398,0x17403880f305f024402a005), (593,0xd5e1c408f04601e606102a007c032014)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c50065c0604019701590065c2744019705490065c1d3c019708f90065c20a40bc1007b8308801ee0ab2007b82ab801ee04ba007b803d8032e089600cb82288032e18ca00cb866080efa00f70611003dc155400f70559003dc028400f70d35003dc190c00f7054b003dc151c00f7007b0065c032c02d3058300b4c1ff402d3053d00b4c328c02d3054500b4c14e402d300f502a44032e00f600cb83ca8032e062a00cb805c8032e115a00cb83088032e0aaa00cb82ac8032e014200cb869a8032e189a00cb83218032e0a9600cb82a38032e0a8600cb829f8032e087a00cb80b48032e0a7200cb829e8032e0a8200cb82a28032e0a9200cb82f08032e199e00cb84198032e0ac600cb86538032e0196034785d280d1e15c60347831480d1e030a034781a380fbe07de03f581fa80fe60b7e03f982c380fe6046a0cfe81fac34d407eb055901fac155407eb00a101fac02ec07eb089f01fac10f407eb00bd01fac313407eb063301fac1d0407eb091901fac195407eb03ff019740fbe0aaa03ef821e80fbe031e03ef805f80fbe0ab203ef805080fbe0aae03ef818680fbe09ca03ef802d80fbe00ba03ef804580fbe0caa03ef864880fbe0fee082881a3c155c068f04c901a3c22b4068f053901a3c14f4068f054101a3c1514068f054901a3c1784068f083301a3c158c068f018f01a3c02ec068f00b901a3c02c4068f055501a3c1564068f00a101a3c34d4068f0c4d01a3c190c068f054b01a3c151c068f054301a3c14fc068f053b01a3c138c068f04e101a3c0c34068f04df01a3c1394068f07ff01a3c330c068f068d01a3c0d1c07df043b01f7c10e407df049f01f7c127407df057f01f7c20a407df098101f7c227c07df08d101f7c251407df02ed01f7c161c07df01e503c540d1e031e034782aa80d1e0d1a0347805d80d1e0ab20347805080d1e0aae0347869a80d1e061a0347827280d1e0e720347838d80d1e01160347809d80d1e113e082880c2c1564030b055500c2c3304199100cb869a8032e00f600cb80b48032e0a7200cb829e8032e0a8200cb82a28032e0a9200cb82f08032e115a00cb84198032e0ac600cb86538032e0c8600cb82a58032e0a8e00cb82a18032e0a7e00cb829d8032e126200cb854d8032e185e00cb83ca8032e062a00cb80588032e016600cb83088032e0ab200cb82aa8032e19ae00cb86268032e0a6600cb854c8032e0196018580c280d1e143e034782bb80d1e133a034782bc80d1e0f96034784bc80d1e0cbe03478660823ba030b04e300c2c1ffc030b053d00c2c1504030b054500c2c1524030b05e100c2c20cc030b056300c2c24c4030b0ccf00c2c1554030b043d00c2c0c54030b018f00c2c04c4030b00bd00c2c02d4030b055900c2c0284030b0d3500c2c3134030b04e100c2c137c030b057f00c2c0614068f004501a3c0fcc068f0c9101a3c2ab4068f005b01a3c18cc068f059501a3c0acc068f0c4101a3c3004068f0cc301a3c0c44068f05e701a3c1c9c068f0ac101a3c2aac068f00d703984032e0a7a00cb82a08032e0a8a00cb82a48032e0bc200cb84198032e0ac600cb86678032e016a00cb82aa8032e0ab200cb80508032e1a6a00cb86268032e0c8600cb80288032e01960347828880d1e103e034782bd80d1e11de0347866083322019705590065c0144019704610065c190c0197054b0065c151c019705430065c14fc0197053b0065c24c401970a9b0065c15540197043d0065c063c019701770065c02ec019700b50065c0284019705570065c34d401970c4d0065c0c34019704e50065c00f4019700890065c01040197008d0065c15dc0197089f0065c324401970c950065c1eec019706330065c20a4019702d70065c2474019701350065c1ebc019705930065c00cc019707030065c032c0d9d0169803d805a60f2a0169818a805a60aaa016982ac805a601420169869a805a6189a016982fa805a615c60169807a805a60a92016982a2805a60a82016980b480d1e0a7a03ee80b4c03d402d3054900b4c151402d3054100b4c22b402d30cd300b4c14dc02d3055500b4c10f402d3018f00b4c02fc02d300bd00b4c02ec02d300b700b4c02d402d300b300b4c184402d3055900b4c028402d3042f00b4c155c02d30d3500b4c335c02d30c4d00b4c138c02d304df00b4c138402d3080d00b4c0fc402d30ba500b4c14cc02d30a9d00b4c107402d3041f00b4c108402d305c700b4c0c2402d3062700b4c19a402d3058100b4c0c0402d3082700b4c0fcc02d3082500b4c2dec02d3005100b4c143402d3034700b4c145c02d3008d00b4c11bc02d3075b00b4c05a407eb0ca901fac267407eb071901fac15e407eb043b046f40fce0ab203f382aa80fce085e03f380c280fce008a008e81f8c117c07e3046301f8c1194104903ef862680fbe0aaa03ef82ac80fbe014203ef869a80fbe00f603ef82fa80fbe15c603ef807a80fbe0a9203ef845680fbe19a603ef821e80fbe0f2a03ef818a80fbe02ee03ef805e80fbe016a03ef830880fbe085e03ef82ab80fbe126203ef865380fbe153a03ef826480fbe0a6603ef85d280fbe082203ef820780fbe07ea03ef820980fbe14e603ef818080fbe0cd203ef818480fbe07de03f1819780fc6027603f1850881c1207df017701f7c02fc07df00bb01f7c02e407df006f01f7c227c07df051701f7c0bb407df049101f7c1c1407df0b6901f7c1e2c07df0d3b040340cbe0aaa032f82ac80cbe0142032f821780cbe061a032f827280cbe191e032f841480cbe0306008e807ac178401eb0ccf007ac24c401eb0ba5007ac2a740a65007b83ca801ee062a007b8197801ee01ea007b803d817d2065f019f0197c063c065f08ad0197c1844065f05590197c1554065f042f0197c155c065f06430197c152c065f05470197c0c34065f04e50197c160c065f07fd0197c3194065f03bd0197c14f4065f05450197c3304065f04430197c14e4065f05490197c0efc065f031d0197c1784065f049b0197c1a1c065f07bd0197c1a541051) (ReplayFast.packedGroup 3 0xbb01a3c02d4068f00a101a3c10bc068f055701a3c34d4068f0c4d01a3c13a4068f030d01a3c139c068f057501a3c15a4068f03eb01a3c154c068f015901a3c1a14068f07f501a3c218c068f05c701a3c00ac068f002f01a3c2094068f0a9d01a3c166c068f041b01a3c127c068f053301a3c1634068f0ba500f0405a60aaa0169821e805a60366016980c7805a60176016982ac805a60142016982ab805a61a6a01698274805a609ce01698272805a61066016982b1805a60aa6016980ed805a60302016984e3805a613a201698648827e2019701b30065c063c019700bb0065c1554019705590065c028401970d350065c0c34019704e50065c1ff4019703bd0065c0f04019705450065c110c0197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ef84d480fbe02ae03ef865a80fbe026a03ef840380fbe05de03ef840280fbe0b9e03ef84ac82022068f04e501a3c138c068f04df01a3c1384068f080d01a3c15cc068f08ad01a3c1844068f00cb01a3c05a4068f05e101a3c1524068f054501a3c1504068f053d01a3c14e4068f03f101a3c1564068f044b01a3c1554068f043d01a3c06cc068f) (ReplayFast.packedGroup 1 0x3ef82a480fbe0a8a03ef82a080fbe0a7a03ef80c780fbe02ee03ef805d80fbe016e03ef82aa80fbe0ab203ef805080fbe0f9a))))
def a4 : List (Nat × Nat) := [(61,0x7102820ff07983c01760ae04f02440e202f), (101,0x1c40a083f81f00f306001c408002f), (122,0x3579740aaa0f3), (180,0x7030e205041fc0f807981c408202f), (194,0x5f90e203fc1f00f3078038419e0c005f020008203e), (407,0x381871026c0f303c81a80c80380178058014004), (419,0x7102820fe07982ec15c09104001e40e206a033019005e01f), (503,0x1ab838814105e0244100079038819c06002f), (504,0x1c081e6013), (505,0xe204d80f205701f00e004c01f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d80ed802360aaa008d821e80236161e008d82ac802360aae008d869a80236189a008d8402802361392008d866180236103e008d804480236011a09de80a3c08d419fd007b82ab801ee0c22007b81d2801ee02aa007b80d9801ee02ee007b8271801ee09be007b8270801ee115a007b82ea801ee031e007b814b801ee0762007b812e801ee0ff2007b82a0801ee0a8a007b82a4801ee0bc2007b80ed801ee0ab2007b82aa801ee1a6a007b8659801ee187e007b81c0801ee0722007b811a833fa009f00350027c1564009f05570027c0664009f0cd70027c013c00f70611003dc01ec028f015500a3c18b4028f068900a3c0db4028f07fd00a3c3194028f0ba700a3c1514028f028100a3c1524028f05e100a3c20cc028f014700e6c1134039b045100e6c113c039b039500e6c0efc039b035900e6c3304039b021b00e6c154c039b0bb906024051e0c22014784568051e077a014780e68051e0ffa014782a28051e0a92014782f08051e1066014783218051e0a96014782a38051e0b060147829e8051e141a014782aa8051e1a6a014780f68051e02760147824e8051e028e028f81df80a3e1982028f832080a3e0aa6028f818380a3e02b2028f846780a3e0326070480a3c1844028f08ad00a3c0ef4028f049d00a3c04ec028f07fd00a3c1514028f054900a3c190c028f054b00a3c151c028f058300a3c14f4028f053900a3c03d4028f055500a3c1564028f00a100a3c155c028f0d3500a3c3134028f088f00a3c051c051f03c10147c0974051f06270147c0c24051f08e90147c16ec051f09270147c1c14051f03950147c025c051f067d0147c05d4051f0bd50147c2224100901ed8308807b6115a01ed81de807b6039a01ed83fe807b60a8a01ed82a4807b60bc201ed8419807b60c8601ed82a5807b60a8e01ed82c1807b60a7a01ed829c807b601ea01ed8506807b60aaa01ed8221807b60ab201ed8050807b6085e01ed869a807b6061a01ed8272807b60c6601ed8147807b6105201ed802e807b6030601ed809a807b6068e01ed81df807b6093601ed833c807b613b601ed80c9807b6031601ed80c6807b6008201ed8382807b60b9e01ed827c807b60e8201ed832a807b6060e01ed81db807b605de01ed843e807b603c201ed80f680d3e111606a281a3c1554068f055901a3c0284068f0d3501a3c3304068f064101a3c154c068f030701a3c1c14068f01b901a3c05d413a1028f830880a3e115a028f81de80a3e039a028f83fe80a3e0a8a028f82a480a3e0bc2028f841980a3e0c86028f82a580a3e0a8e028f82c180a3e0a7a028f850680a3e0ab2028f82ab80a3e0aaa028f869a80a3e189a028f81a380a3e0aa6028f844780a3e1342028f81df80a3e070a028f84f080a3e0c22028f817280a3e0096028f81ac80a3e0436028f814780d3e0ef6034f85dc82572068f047d01a3c1844068f08ad01a3c0ef4068f01cd01a3c1ff4068f054501a3c1524068f05e101a3c190c068f054b01a3c151c068f058301a3c14f4068f053901a3c03d4068f055501a3c110c068f055901a3c0284068f042f01a3c155c068f0d3501a3c0974068f0cc101a3c0efc068f08c101a3c126c068f091301a3c1f04068f067d01a3c0784068f031d02c84073603a201cd80e280736077e01cd866080f0202ab055900aac34d402ab0c4d00aac112c16a5007b8456801ee0c22007b82aa801ee0ab2007b8050801ee085e007b82ab801ee1a6a007b866b801ee19a2007b8626801ee09c6007b8270801ee09be007b8059801ee0162007b805a801ee016e007b805d801ee017a007b805f801ee031e007b80d9801ee00f6015585e180556164a015581b780556129e015581ef805560a920155821e805560896015582a2805560a820155829e805560a7201558665805561946015580f0805560196015581f18055604ba015583ca80556063a0155818a805560b1a0155824f80556093a0155824d805561002015581f0805561982015581eb805560b4e015580aa807360c9a01cd80378073600a201cd84128073616b601cd80228073607e601cd84c080736155601cd844280736069e01cd84ce80d8200a3005100e6c066c0a2d015582aa8055619a20155830880556129e0155821e80556115a015581ef80556164a015582ac80556014201558217805561a6a0155866b80556189a0155802e80556196a015580c18055607e6015580478055612820155841280556007a0155846f80556069e015584ce80d8201970cd10065c253c01970b250065c1554019705590065c0284019705570065c34d401970c4d0065c0724019709c70065c2744019707f50065c218c0197064d0065c20940197041b050c401ee115a007b8308801ee00f600cb80658055602aa01cd80e680d1e03b603e680aac22b402ab007b00aac184402ab00cb00aac05a402ab05e100aac152402ab054500aac150402ab053d00aac14e402ab05f500aac0fc402ab055900aac112c02ab055500aac10f402ab01b300aac05dc02ab00bb00aac02d402ab00a100aac10bc02ab0d3500aac313402ab04e300aac137c02ab04e100aac203402ab04e900aac139c02ab04e500aac0554068f034701f7c158c07df0cd301f7c0f9c07df03eb01f7c328c07df015901f7c274407df07f501f7c218c07df056901f7c078407df082501f7c15d407df041b01f7c15cc07df05c902c640d1e115a0347830880d1e0196034780b480d1e0bc2034782a480d1e0a8a034782a080d1e0a7a0347829c80d1e0bea0347850680d1e07e2034782ac80d1e08960347805c80d1e0aaa0347805080d1e1a6a034781f780d1e068e03f5823d80fd60b7e03f5850d80fd6153a03f5840380fd6100a03f5829980fd6174a03f585ea8328a02ab053d00aac14e402ab017700aac02ec02ab00b900aac184402ab055500aac156402ab00a100aac155c02ab0d3500aac120402ab08d500aac055407eb089f01fac2a7407eb080501fac0bb407eb053301fac132407eb0ba501fac328c07eb0bd501fac34ec100d) (ReplayFast.packedGroup 3 0x7ff006bc330c01af01ed006bc179c01af057f006bc237401af04ff006bc2aac01af0727006bc2b0401af03f3006bc103401af00d70075c1cc401d700eb0089c100402270113039d407b60c2201ed81d2807b602aa01ed8058807b6016601ed82ac807b60aaa01ed866b807b6189a01ed83f7807b612f201ed81a5807b6133a035480e6c051c039b039100e6c155c039b04c900e6c1844039b03a500e6c0554039b00b900e6c02cc039b033900e6c324c039b053300e6c2e94039b055500e6c34d4039b0cd700e6c3134039b04f100e6c13b4039b02e100e6c00f4039b004100e6c091c039b034b00e6c2674039b022300e6c0d54039b09b90297402361802008d80aa80236031e008d805b80236016a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x589003dc0c9c00f7093b003dc0da400f70541003dc184400f708ad003dc2c3c00f70545003dc0e9400f705d5003dc152400f7043d003dc112c00f70155003dc076c00f700b5003dc02f400f70131003dc05dc00f7018f003dc06cc00f70297003dc0ec400f7025d003dc01ec011b03af0046c3304011b0c010046c023401af01cd006bc207c01af) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcd1001ac3134006b0643001ac152c006b0547001ac150c006b04e3001ac1384006b04df001ac0664006b00350027c1554009f05570027c1564009f004f003dc1fe400f7) (ReplayFast.packedGroup 0 0x1ac34d4006b))))))
def a5 : List (Nat × Nat) := [(26,0xf307802ec15c010), (40,0x9d01ac0b603e01e00ec05401f), (101,0x1c40bf04b823c0f307803000fe07903800bc03e005), (163,0x3880f305f02b4152091), (170,0xe205001e6041), (230,0x1c407982f815c0a904880b803e017)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd781988035e031e00d78679830c200f30035003cc1a7400f30555003cc156400f3007b003cc028400f3042f003cc155c00f30d35003cc313400f304e3003cc137c00f304e1003cc203400f304e9003cc139c00f304e5003cc184400f308ad003cc01e401af03bd006bc158c01af038b006bc10f401af044b006bc055401af03eb006bc20cc01af0059006bc02dc01af00bb006bc06cc01af05e1006bc152401af0545006bc150401af053d006bc14e401af00eb006bc035c02270cd30089c0c54022703e70089c271c022709d10089c15a4022705750089c15cc022704270089c1f1c0227071f0089c22cc022704830089c0fdc0227080f0089c0544194500798308801e6006a0079834e801e605fe007982aa801e60ab20079803d801e6014200798626801e60c86007982a5801e60a8e00798221801e600f20113829e8044e0a82011382c18044e0a8a011380aa8044e0a92011380988044e031e011380d98044e0bc2011386008044e1066011380ee8044e19e6011383938044e1986011380898054e0cea015381588054e0aa6015380c081a5a02270c010089c1a74022702ff0089c3134022701dd0089c0554022701310089c063c022705550089c110c02270cf30089c1c9c022701050089c1784022708330089c1844022704db0089c1564022700a10089c155c02270d350089c335c022704e50089c1d9402270cb70089c2f24022704cb0089c1df4022705b30089c0ac4022702df0089c154c02270a190089c17bc159d00798456801e60c220079801a801e60d3a007982aa801e60ab20079803d801e60142007982ab801e61a6a00798321801e60a96007982a3801e609de00798275801e6100a0079802c801e60226007982c1801e60ffa00798632801e60a8a00798562801e618e2007980a8801e6100e0079843e801e6089a00798211801e602a600798376801e6060e00798391801e600f2019980438066612ca0cb880a9c1ff402a7054500a9c152402a705e100a9c016402a70d3500a9c0c5402a702b100a9c0f0402a7018100a9c268c02a70cb900a9c17bc02a701af03894054619ae015182fb80546158a015182ab8054609e20151827680546141e015184b8805461742015182ed8054603e6015183c08054612da0151825380546097e02468089c1554022708050089c0164022705390089c110c022706110089c1a74022704db0089c0c44022705590089c0284022705570089c34d402270cd70089c13a4022704e30089c137c022701550089c02dc022700bb0089c063c022709650089c035c022700eb0089c0c5402270cb50089c044c02a3080700a8c053c02a302ef00a8c092402a3022f00a8c13e402a3067300a8c1f2402a30ba100a8c0c2402a302db00a8c054402a706c300a9c167402a7097100a9c188c02a705b100a9c0a0c04f9015183088054609e2015182768054619d2015183c0805460b720151825f80546094e024680a7c138c029f04df00a7c2bac029f078900a7c07ac0d85011382738044e09ca011382718044e09be011382708044e101a011382b98044e0aea011380aa8044e01760113805c8044e016e0113805a8044e0ab2011382258044e0aaa0113802c8044e0142011381858044e1a6a011386268044e09d2011380348044e1612011383b98044e0846011384af8044e14d20113841b8044e14260113827c8044e0fb6011384558044e080a0113866a8044e091e0113832a8044e0ba2011382b48044e0e5e0113807a8044e07d6011380a88044e029e011380a98044e1006011383958044e0b6e0113839e8044e18b20113802582e2201d70c4d0075c13bc01d704eb0075c19d401d706ed0075c201c01d7030705844035e09b600d7869a8035e04ba00d781588035e0a3200d7833a8035e0b4a00d781848035e100e00d782ec819aa00f70559003dc155c00f70555003dc00d400f70d35003dc335c00f70c4d003dc190c00f7054b003dc151c00f70543003dc13a400f704e3003dc138400f704e7003dc137c00f704e5003dc1fe400f70589003dc0c9c00f70541003dc184400f708ad003dc151400f703a5003dc175400f70549003dc19bc00f7043d003dc055400f705e1003dc02dc00f70131003dc063c00f701b3003dc01ec01af0805006bc035c01d70c010075c077401d70cf30075c33ac01d70a1b0075c32d401d703af0075c27e401d7069d0075c0bfc01d707270075c330c01d701050075c066c01d7034b0075c2d1401d70bc90075c0ec401d702b103be4035e074a00d780aa8035e017200d780598035e0ab200d782258035e0c8600d782a58035e0a8e00d782a18035e0b1200d785068035e01ae00eb81d7803ae19b6008c806bc1fe401af0541006bc151401af0549006bc178401af0833006bc0e9401af0155006bc067c01af018f006bc02e401af0559006bc155c01af0555006bc34d401af0c4d006bc13a401af04e7006bc139401af088f006bc075401af0d07006bc0ec401af08d7006bc286c01af06a1006bc097401af09f9006bc26c40c55007b83fc801ee0a82007b82a2801ee0a92007b82f0801ee1066007b8308801ee074a007b80aa801ee0172007b8059801ee0ab2007b8225801ee09c6007b826f801ee09c2007b8456801ee0baa007b8321801ee0a96007b82a3801ee0a86007b82c4801ee141a007b8626801ee047a007b8650801ee009e007b81d4801ee011a007b81d7801ee111e007b8683801ee0762007b803d80da2011b069d0046c24d4011b06410046c300c011b02ff0046c0e9c011b0307067b401ee0c22007b83fc801ee0a82007b82a2801ee074a007b8271801ee09be007b8270801ee115a007b82ea801ee047a007b8027801ee0752007b8143801ee02aa007b805a801ee0cde007b8321801ee0a96007b82a3801ee0a86007b82c4801ee141a007b82ac801ee0aae007b82aa801ee19ae007b8626801ee09de007b8276801ee04ba007b815e801ee0d56007b80e6801ee0602007b846e801ee19fa007b816d801ee187606b28027c077419e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd785528035e065a00d784418035e01ae015183b28054602260151858d805460ede0151828380546040206c28089c1564022703250089c01a40227044d0089c190c0227054b0089c151c022705430089c14fc02270aa50089c2db40227031b0089c14ec022703210089c2a6c022705350089c2e8c022705550089c0c8c0227043f0089c028402270d350089c31340227094b0089c19dc022701550089c02dc022700b90089c221c02270cd50089c1dcc022708a50089c10140ca900d785528035e0a7200d7829e8035e0a8200d782a28035e0a9200d782aa8035e064600d7821f8035e0c8600d782a58035e0a8e00d786908035e0cea00d784a58035e062a00d781588035e058600d780aa8035e066a) (ReplayFast.packedGroup 2 0x6bc155c01af025d006bc335c01af04eb006bc139401af0765006bc044c01af0b1b006bc141c01af0d3302d4401e600f6007982ab801e60aaa0079801a801e619ae00798321801e60a96007982a3801e60a8600798275801e609c60079826f801e609ca0079834e801e600f2))))
def a6 : List (Nat × Nat) := [(39,0xd0e1c407983c41800b005481e40c2041), (60,0xe203f41e60e005d82b8150010), (61,0x3880f305d82b805c010), (70,0x12c08e03f41e60f107082f01760ae05600f007602e), (107,0xe203fc1e60f107002ec1580a804800bc04c010), (117,0x17e02000fd07983c41800bb02080ec05e029), (137,0x1c407983001580a804800bc04c010), (167,0xfd07983c41c00dd05e02b4154091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6430086c152c021b05470086c150c021b053f0086c14ec021b02b70086c1894021b06a10086c0974021b06270086c16bc021b09470086c0cac021b0c350086c18a4021b03090086c0c04021b0033053c4035e189a00d783088035e115a00d781438035e077a00d781c58035e033200d786708035e057a00d784e180e7200f30555003cc156400f3007b003cc028400f30035003cc34d400f30c4d003cc138c00f304df003cc138400f3080d003cc13a400f304e7003cc139400f30079006bc035c021b06110086c22b4021b010d00a2c0654028b03bd00a2c158c028b038b00a2c0f64028b03e500a2c0e74028b044b00a2c0554028b0b0900a2c075c028b03eb00a2c0164028b006900a2c108c028b00bb00a2c052c028b014500e6c2794039b066b00e6c15cc039b056900e6c121c0ae901958456806560c22019582ab806560aaa019580ca807360aa201cd81c68073607b601cd84198073600b201cd80ed8073604ba01cc80cac0434032b08ad00cac1844032b0c4d00cac223c032b01eb00cac3204032b06db00cac0f04032b03a100cac065403db09c300f6c0a0c0c9d01eb824d807ae0aaa01eb8221807ae021a01eb8308807ae0ab201eb8050807ae0aae01eb869a807ae061a01eb8272807ae04ba01eb82d7807ae0f9e01eb8180807ae02a601eb829e807ae110a01eb843e807ae100a01eb8403807ae13ce01eb8211807ae11fa01eb8349807ae105201eb80e681742021b08ad0086c1844021b05550086c1564021b00a10086c190c021b054b0086c151c021b04d70086c043403d7088500f5c016403d7058300f5c0e2c03d70cd900f5c0e3403d70c8100f5c075403d705af00f5c0c0402a5010d8456804360c22010d82aa804360ab2010d805080436189a010d8086807ae190201eb821f807ae033201eb80ed807ae111e01eb824d807ae0f2601eb80ca807ae0aa601eb81ee807ae078201eb8562807ae15ca01eb8419807ae02aa01eb81ba807ae017a01eb80cf807ae07e601eb84c28209203b7019900edc156403b7055700edc155403b70d3500edc138c03b704df00edc138403b7080d00edc215403b704e900edc139c03b704e500edc0efc03b7055100edc254c03b7015500edc1e6c03b703eb00edc060403b709c700edc02dc03b7018f00edc286c03b70a4900edc15a403b7057502b9406560ab2019582aa806561a6a019586268065609c60195826f8065609c2019584068065609d2019582738065609ca0195822880656111e0195824d806560f9e019582a98065607ba019581e0806561436019581f5806561066019580aa806560ae6019580c780656033e0195846b806561306019584c2806560aea01958412806560ad2019580ca8224a03330c4d00ccc0f940333088f01f340436115a010d8308804360aaa010d82ac804360142010d82ab804361a6a010d866b80436189a010d82718043609be010d827080436101a010d812e804360b5e010d8180804360332010d82f0804360b02010d82a4804360a8a010d82a0804360ffa010d829e80436087a010d82258043602aa010d829c80436100a010d8059804360162010d805e804360262010d80cf80436039a010d81f28043619a6010d80eb8043603b6010d8086807ae0d1601eb8412807ae134a01eb854f807ae12e201eb85e4807ae194601eb81b8807ae16960aa28086c22b4021b0c4d0086c23cc021b07270086c2a7c021b02ff0086c043403d701eb00f6c0f2403db02a505794076e033e01db80598076e0a7a01db829c8076e0ab201db82aa8076e085e01db869a8076e189a01db82508076e104e01db85708076e13aa01db86518076e12e20a9e80e6c22b4039b05af00e6c0c04039b061100e6c1784039b054900e6c1514039b07fd00e6c066c039b03eb00e6c0554039b019f00e6c063c039b00bf00e6c02f4039b00bb00e6c02dc039b054100e6c14f4039b053900e6c1564039b044b00e6c1554039b043d00e6c0fc4039b00a100e6c10bc039b0d3500e6c3134039b04e300e6c137c039b04e100e6c2034039b04e900e6c139c039b04e500e6c0774039b096500e6c32d4039b057300e6c15d4039b056900e6c1204039b006f00e6c2a74039b066b00e6c1f24039b053300e6c123c039b080300e6c2e94039b07c100e6c168c039b037300e6c328c039b03f300e6c0144039b01e100e6c209c1049019b80aa8066e033e019b80c78066e0262019b82ac8066e0aaa019b86268066e0aa2019b82b18066e03ae019b84c18066e0936019b84c28066e16b6019b84128066e0216072680ccc16bc0333030100ccc22b40333061100ccc15540333055900ccc02840333055700ccc335c0333093100ccc20cc0333055100ccc158c033307cf00ccc054c0333053d00ccc14e40333080500ccc2a740333053300ccc06640337015500cdc1ff40337033d00cdc31940337054500cdc2e9403370a0f00cdc25c40337054900cdc2e840337035900cdc0b4c03370cc700cdc10640337041500cdc19540337034d00cdc132c19cd01998050806661a6a019982748066609ce0199827280666016e0199805d80666031e019980cf8066612ca0199846b8066613f201998037806660f8201998247819aa02a7044300a9c114402a70d3500a9c190c02a7054b00a9c151c02a7054100a9c1a6c02a7054500a9c152402a70ceb06004035e00f200d782aa8035e0ab200d7803d8035e014200d782ab8035e006a00d7869a8035e189a00d783218035e0a9600d782a38035e0a8600d7829f8035e0a7600d782768035e09d600d785528035e064200d7818d8035e184200d781918035e065a00d781998035e0a7200d784418035e153600d784478035e0a7a00d7829a8035e066a00d782a08035e174600d7812e8035e0b5e00d782a28035e060200d782a48035e0bc200d784198035e01ae015380a88054e1296015380aa8054e03ae015386758054e0ac60153815b8054e099a015383758054e0d3e0153828c8054e0a52015381958054e061209ea80a8c08dc1a61) (ReplayFast.packedGroup 4 0x37c01e400df05550037c156400df007b0037c028400df00350037c34d400df0cd10037c153c00df04e30037c137c00df04e10037c203400df04e90037c139c00df04e50037c035c00df010d0037c184400df02870037c051400df0c810037c073400df05310037c154c00df03c10037c075400df03eb0037c055400df0a1b0037c02ec00df018f0037c067c00df05730037c235c00df05750037c15a400df006f00edc1f0403b7048f0335407360aaa01cd802c807360ab201cd8050807360aae01cd869a80736189a01cd82718073609be01cd827080736101a01cd82748073609ce01cd827280736111e01cd80c080736077e01cd82a880736089601cd80e480736138e01cd81f580736124a01cd850d807360ad201cd809c807360aea057280cac3134032b03d500cac223c07a5014582ab805160aaa0145869a80516189a014583508051604ba0145815e805160b5e0145861a805160c5201458180805160c560145831680516137a014584e180516006603888086c01ec021b05570086c1554021b00350086c34d4021b0c4d0086c0ccc021b088f0086c0cd4021b06a10086c0974021b05af0086c0cac021b0c350086c18a4021b03010086c18b4021b003304de4035e00f200d7803d8035e006a00d786268035e01ae010d8191804360662010d80868051606660145844780cd2021b05550086c1564021b007b0086c0284021b05570086c00d4021b0d350086c3134021b))
def a7 : List (Nat × Nat) := [(55,0x7101f80f305d82b8150010), (60,0x7101e60e005d82b8150010), (134,0xe203f01e60e105d82b8120010), (162,0x3880ff07983c41c20d005d82b815002f), (168,0x1dac3880f106082f015a020), (169,0x18d41e60e006002000fa07902f00f8076037), (202,0x3880fe07e03cc19c04e), (204,0x3880fe07e03e01e6078), (205,0x76b38107101f80f807981840bc041), (230,0x1c407e03cc1800a803f81e405e029)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5390027c14f4009f05410027c1514009f05490027c1784009f08330027c1554009f04ed0027c155c009f04c90027c33bc009f03310027c110c009f069d0027c0bfc009f03110027c1564009f0cd70027c3134009f06430027c152c009f05470027c150c009f053f0027c14ec009f04df0027c1394009f094b0027c013c01a701550069c077401a7022d0069c04c401a7018f0069c06cc01a70cf30069c13f401a707270069c0bec01a700d300f4c0bf403d30cc300f4c041403d3052900f4c251c03d301e900f5c1adc03d70af900f5c192c03d702b100f5c0cd403d70181034b4035e0d3a00d7817f8035e09da00d782ab8035e099200d786778035e09b600d786508035e19ae00d782778035e09d600d783088035e047a00d7806b807ae022601eb80f5809261792024981488092604920281818a80a060dda0281818380a06027a0281813e80a060a82028182a280a060a92028182f080a0618020281841980a06009e0562813ec055404fb00b1013ec155404fb043d013ec14f404fb0539013ec201c04fb0aa3013ec32b403dd024980aa80926031e0249809880926017202498058809260ab202498225809260aaa0249821e809261a6a0249862680926028a024980ed8092600d2024982a2809260a820249829e809260a720249855180926195a024980f7809260d06024981e4809261012024981e280926020a0249867981c9a03df053d00f7c14e403df055900f7c01a403df015500f7c02ec03df00b100f7c112c03df055500f7c028403df055700f7c34d403df0cd700f7c313403df041d00f7c10a403df0a9d00f7c14cc03df0ba500f7c328c03df0ac500f7c1e1c03df052f00f7c259c0cad01eb82ab807ae09b601eb834e807ae05fe01eb806b807ae022601eb80aa807ae016601eb82ac807ae089601eb811e807ae0c2201eb8264807ae19ae01eb8626807ae0efa01eb82ed807ae062a01eb8142807ae03b601eb82a2807ae0a8201eb829e807ae0a7201eb854f807ae03d601ef8175807be086e01ef82d9807be0de201ef83d5807be0b5a01ef831a807be05b201ef8550807be041e06ae80f5c34d403d7055700f5c136c03d7069d00f5c0bfc03d700d700f5c044c03d7015500f5c02cc03d700b900f5c184403d7023d00f5c1df403d7031500f5c051403d70c4d00f5c076c03d7054500f5c150403d7053d00f5c14e403d70a9f00f5c26e403d7055900f5c1f4c03d705db00f5c0a1403d702b100f5c112c03d7055500f5c10f403d704ed00f5c132403d70cef00f5c328403d700a100f5c335c03d704f100f5c13bc03d7013d00f5c26ec03d702d900f5c07ac03df024900f7c334c03df056700f7c328c03df01f900f7c07bc04fb0ac5013ec340c04fb07d90129409261a6a024980aa8092601660249805c80926189a0249829e809260a720249854f809261372024982ac809260fa602498225809260aaa0249821e809260c22024980508092619ae0249857780926046a024981be80926068a0249854e80926192e02498299809261546024985d28092603ca024982b3809261946024980f781af2046b0155011ac06cc046b018f011ac04c4046b00bb011ac1554046b043d011ac1564046b00a1011ac155c046b0d35011ac3134046b030d011ac1394046b09c7011ac2744046b0181011ac1a5c046b01ed011ac20a4046b0d29011ac2d6c0e4d01ed824e807b60906071880f5c055403d701b300f5c063c03d700bb00f5c155403d7043d00f5c156403d700a100f5c155c03d70d3500f5c138c03d704df00f5c138403d7080d00f5c13a403d704e700f5c139403d703d900f5c0f7403d7058100f5c060403d709c700f5c274403d709f900f5c127403d70483038c4076e0a9201db867a83002028b0ca100a2c0e64028b080700a2c33d4028b053d00a2c15140a81013d82aa804f6087a013d8650804f60ab2013d8626804f6101e013d83ac804f60a82013d81ce804f60732013d8027815120227023d0089c184402270d0506324035e047a00d783088035e194200d782ac8035e0aae00d7869a8035e0c8600d782a58035e0a8e00d7849a8035e0c8200d786018035e050e00d781838035e00f200d781758035e002200d782c18035e06f200d781ca8035e076e00d781ac8035e142a00d7829e8035e10fa00d7800f8035e0a7200d783918035e153a00d7803b833e2002306110008c1554002305590008c028400230d350008c335c00230c4d0008c190c0023054b0008c151c002305430008c14fc0023043d0008c112c002301550008c02cc002307590008c161c00230c790008c0ddc002303970008c0d4c00230a9d0008c33e4002302d90008c007400230011006bc2b8c01af0567006bc2a8401af01ef006bc084c0d6100798264801e619ae007982d9801e60b5a0079810f82f3a00df007b0037c00d400df00790037c01bc01af02c9006bc136c01af0935006bc190401af0c03006bc19d401af0307006bc057c01af0113006bc0a1c01af013d006bc051401ad011382aa8044e0c86011382a58044e0a8e011382a18044e154a011384418044a02bf0cd700afc24fc1879013d833a804f60ab2013d82aa804f61a6a013d8308804f6115a013d809e8057e02aa015f805b8057e0172015f805d8057e031e015f80758057e06fe015f81c38057e06a2015f80348057e003e06b88075c19d401d70d350075c313401d7030d0075c139401d700590075c2c2401d700eb00afc2a3402bf039d00afc14f402bf01c900afc259402bf0cb500afc150402bf082900afc151402bf05e102a4404f6115a013d8308804f60ab2013d82aa804f61a6a013d8321804f60a96013d82a3804f609d2013d8273804f609ca013d82c1804f60ffa013d81c2804f6077a013d81ca804f6076e013d81ac804f6142a013d8442804f610fa013d82a2804f6087e013d844d804f6003e013d82a4804f602c6013d80af804f61202013d82f0804f6027a09f8806bc313401af0335006bc0e8401af038f006bc184401af0287006bc270c0781) (ReplayFast.packedGroup 3 0xd782258035e0aaa00d7821e8035e085e00d7869a8035e189a00d782718035e09c200d7826f8035e00d200d783418035e079200d781e58035e101200d781ad8035e093600d780ea8035e134a00d783498035e029600d782f08035e0fa600d784dc8035e0b8a00d783ff8035e065e00d783a6815fa009f00350027c01bc009f0ca10027c1554009f05590027c01ec009f00a10027c3134009f06430027c152c009f05470027c150c009f053f0027c14ec009f04db0027c1a74009f02ff0027c035c009f03250027c034c009f094b0027c013c03d3015500f4c24d403d3064100f4c300c03d3032900f4c0c1c03d3094d00f4c007c109100d382ab8034e099200d3811d81e72009f032d0027c2a94009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc4d0008c190c0023054b0008c151c002305430008c14fc002300790008c0bac00230011000ec035c003b0587000ec31e4003b0377000ec0e7c003b0397000ec0d4c003b0a9d000ec223c003b0cf9000ec0e84003b001d00a5c1a840297025d00a5c2b8c02970c3503144035e02aa00d780cf8035e031e00d7805e8035e017200d780598035e0ab2) (ReplayFast.packedGroup 1 0x2301550008c02cc002305590008c112c002302870008c08f4002308ad0008c3284002305550008c0284002305570008c34d40023))))
def a8 : List (Nat × Nat) := [(8,0x7101f80f307883841980bc05d82b815209c048817008202f), (39,0x3880fd07982ec15c010), (55,0x3880f305d82b8150010), (60,0xf307883841780b70548290138091), (105,0x1c407e83c41820a9), (107,0x7101f80f8079833013806d02080bc05a024), (117,0x17809704a02000fd07c03cc1e20c005d81fc0d804101d80dc05e029), (137,0x7983c41c00b705702a4122040), (158,0x1c407c03cc1e20e006002c015c0a9036010405e024), (162,0x3880f307883801800b0054820008202c), (175,0xe203f41e60e106082b015009c), (237,0xd0e1c407983c41c00c005802a4100041), (246,0x5e010007903b01b40ca038), (247,0x18d03880f305702a408202f0168094032012), (282,0x7101e608003f81e40da06102e015008202f), (318,0x31a07101f00f307002b81580a904c010405e025)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8504800ae1832002b80e4800ae1672002b828a800ae02fa002b805d800ae0366002b82ba800ae0dfa002b8388800ae093205688008c00d400230d350008c138c002304df0008c13840023080d0008c2154002304e90008c139c002304e50008c1554002305570008c15640023007b0008c02840023006f0008c013c002300110015c00ac021b002f0086c1844021b08ad0086c08f4021b01130086c0664021b043d0086c0554021b079b0086c02ec021b018f0086c06cc021b01450086c01a4021b00d70086c1544021b09530086c0f6c021b03eb0086c20cc021b09970086c0604021b09c70086c2b64021b05690086c1a5c021b08250086c15d4021b0b5b0086c2584021b05730086c12140e7100d780cf8035e031e00d7805c8035e0ab200d782aa8035e1a6a00d786268035e09c600d7826f8035e09c200d784068035e09d200d782738035e09ca00d784478035e093600d784d88035e12fe00d782a98035e07ba00d784c28035e0ae600d781f58035e106600d785ad8035e0ad200d785a18035e030605748017c3134005f03330017c223c0669002b8008800ae009e002b82ab800ae00de002b8264800ae0aaa002b82ac800ae00f6002b8050800ae006a002b8688800ae04ba002b82d7800ae0602002b8015800be154a002f8199800be0662002f8196800be0a72002f80e9800be0a7a002f80a9800be04760c988015c155c0057025d0015c3284005705550015c1564005700a10015c34d400570cd70015c044c005701550015c02ec0057002b0017c1e1c005f05a30017c2e84005f02d70017c035c005f03430017c197c005f039f0017c0f4c005f05330017c00bc021b08370086c2e94021b04290086c016c0ca900d782ab8035e022600d7811e8035e0c2200d7812e8035e1a2200d786508035e01ae010d81ce804360f9e0144806bc335c01af0557006bc097401af002b006bc1e1c01af0a97006bc2e8401af05f7006bc044c01af0155006bc08f401af05af006bc0c0401af0d11006bc132401af0555006bc156401af00a1006bc13c401af04ef006bc198c01af0253006bc12c401af002f006bc0bac01af0437006bc16cc01af00d70086c2414021b06bd0086c08240c6900d780598035e087a00d783088035e189a00d782718035e09be00d7817d8035e050a00d783608035e01ae010d84c68043613de010d81af8043604120756806bc0f2401af0809006bc0f1401af07cf0675400be19ae002f82ab800be04ba002f8015800be0f0e002f85d0800be09e2002f8277800be152e002f8331800be04a6002f8258800be0226002f811e800be0c22002f8688800be09c6002f826f800be027a002f80178035e050a00d783608035e01ae010d8104818ea005f03070017c335c005f05570017c1e1c005f0ba10017c13c4005f04ef0017c2a5c005f06630017c094c005f04b10017c17dc005f04e30017c137c005f04e50017c2414005f06bd0017c0824005f01e70017c1684005f00d70017c20ec0da1002b82ab800ae0226002b80aa800ae0172002b805a800ae0ab2002b8225800ae047a002b8308800ae0b5e002b8180800ae1a22002b8264800ae0aaa002b8050800ae1a6a002b866b800ae189a002b8278800ae09da002b8271800ae09c2002b82d2800ae0b3e002b818a800ae0552002b85d3800ae0506002b80a2800ae03b6002b8034800ae0a8a002b82a0800ae0a7a002b829c800ae0bea002b8539800ae137a002b8017800ae0056010d800e80436027a010d83908043605b2010d8183804360d7a010d835d8043603ca010d85588043604520246800ec1074003b0429000ec2a74003b0655000ec14cc1749001180278004600de0011803d800460aae0011801a80046189a00118086800460c220011800880076077e001d8447800760782001d83508007604ba001d861a818b2002305590008c32840023014b0008c01a40023001d0008c0a1c002308ad0008c155c002305550008c34d400230cd70008c31340023044b0008c0554002300b50008c02e4002300bb0008c078c0023014d0008c004403d302ff00f4c07a403d70bc900f5c086c03d70bed00f5c151403d7054100f5c14f403d7053900f5c2a8c03d701eb00f7c1a0c03df01ef0116c0d14045b088f01a1407ae189a01eb81e5807ae111e03cc80f4c155403d3043d00f4c007403d308ad00f4c184403d3055900f4c155c03d30c4d00f4c01e403d302eb00f4c035c0eb101e380508078e1a6a01e386268078e0d4201e3812e8078e0c4e01e382d78078e03d201e3861a8078e0c5201e381848078e060201e3810d8078e137a01e3827c8078e006601e380448078e103a035c80a6c0554029b00b900a6c1564029b044b00a6c1554029b043d00a6c01a4029b001d00a6c0a1c029b023d00a6c1844029b055700a6c34d4029b0cd700a6c3134029b04df00a6c1394029b014d00f1c084c03c7021b00f1c188c03c7007900f1c2e9c03c702eb00f1c1d6403c7072100f1c0c1c03c702d900f1c1af403c701e300f5c079c03d70ba100f5c20ec03d7026b03694053619ae014d85dd80536175206228008c0554002300bb0008c02e4002305590008c112c00230ca10008c052c002300690008c0074002308ad0008c155c002305550008c34d4002304e30008c137c002304e10008c2034002308550008c13a4002304e70008c13940023001100a6c086c029b01e900a6c053403d7095300f5c154403d703cb00f5c265c03d70c2300f5c0fac03d7068300f5c271c03d7056900f5c10ac03d7057502b94053602aa014d80cf80536189a014d844780536079a014d81f380536029a01eb80ea828c203d3028700f4c08f403d30d3500f4c335c03d30c4d00f4c1a8403d3025d00f4c16bc03d30c3500f4c18a403d30c3b00f4c0c0403d309bd00f4c0b6c0d65014b82ab8052e189a014b81cf8052e111e014b81d08052e0d42014b812e8052e186a062a800ec3284003b0557000ec34d4003b0cd7000ec130c003b0663000ec326c003b0349000ec087c179d) (ReplayFast.packedGroup 3 0x2d80cb800b60932002d83ff800b60fca002d82bf800b6144e002d8019800b60062002d8016801be1416006f827e801be0b32006f832c801be0676006f819b801be19b6006f869e8351a009f055b0027c0574009f0d350027c3134009f05e10027c1524009f0a470027c1514009f0c190027c1504009f07f90027c027c009f0b870027c2ce4009f01970027c05fc1049002b845e800ae1a6a002b8626800ae09c6002b826f800ae09c2002b8406800ae10aa002b8274800ae09ce002b81d7800ae0666002b82a8800ae0686002b832f800ae12a6002b8308800ae07d6002b8419800ae0a66002b82ad800ae077e002b82f0800ae174a002b80b3800ae1196002b804f800ae1416002b8523800ae07ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b30016c02ec005b055f0016c136c005b00350016c34d4005b002d0018c30ac006300dd0018c336c006306fd0018c33ec0063006b0018c14f4100d002d8240800b60366002d8098800b60176002d8008800b60ab6002d801a800b60d3a002d817f800b609b6002d833d800b61a6a002d8626800b609c6002d8270800b6061a002d826f800b6170e) (ReplayFast.packedGroup 0 0x16c027c005b017f0016c0604005b00110016c156c005b015d0016c11e4005b))))
def a9 : List (Nat × Nat) := [(8,0x1c407982ec15c010), (14,0xba002d0128048014006), (21,0x7141fc0fc07982b80f8010), (22,0x5041fa0f306002ec15c08003f81e40ee06b02a010405e010), (23,0x3880fe07e03cc120010), (39,0x1c0838a17e079830015c08003f81e40d6041), (107,0x1c40a083f81e60e004001f40f202d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11380fd8044e00f6011384958044e049a0113816b817c2018704db0061c00440187067b0061c0c64018700350061c335c018706430061c152c018705470061c13c4018704ef0061c13b4018704eb0061c137c018704e50061c232c01870cbd0061c0b0c018705610061c19d4018706ed0061c1db4018705df0061c2e04018704dd0061c1e8401870b290061c2144018704c10061c13340187094b0061c1df4018706e30061c0824018701f70061c346c018707830061c2c540499001f80088007e0056001f826d8007e0cf6001f818c8007e062e001f801a8007e1a6a001f86268007e0c86001f82a58007e0a8e001f82a18007e0a7e001f829d8007e003e00c383088030e0ede00c386908030e064e00c385528030e064200c3818d8030e064a00c381988030e065200c3829c8030e153600c383388030e163e00c380618044e0a7a0113829a8044e0a82011385d18044e0a8a011382a48044e0bc2011382f78044e005a011382238044e03920113804f8044e08a6011380578044e016a0113803c8044e063e011383238044e0cfa02f2803cc13c400f304ef003cc095c00f30251003cc093c00f301f902f8400b60c22002d8193800b60022002d82ae800b60ac2002d82ef800b605ea002d812b81852003f0035000fc0044003f002b000fc1a74003f02ff000fc136c003f067b000fc34d4003f0643000fc152c003f0547000fc13bc003f04eb000fc157c003f055b000fc00b4003f0315000fc19d4003f06ed000fc1db4003f05df000fc0c1c003f02f5000fc00c4003f01c9000fc071c003f03a5000fc252c003f0583000fc1ff4003f0395000fc0edc003f03bb000fc059c003f053d000fc1514003f0a3d000fc300c003f0539000fc1524003f0359000fc03d4003f001f003cc116400f30a09003cc043400f30b7f003cc1ae400f3071d003cc0e1400f305d9003cc0bac00f300790371404361a6a010d86268043609e2010d82778043600ee010d8043804361456010d837e8043605ca010d81778093201bb0459006ec34d401bb0c4d006ec10c401bb0433006ec1c7401bb00770378400c61a6a00318626800c6075a003181de800c6073a003181e4800c6184600318229800c606c60031800f800c6109200318417800c6086200318219800c612f60031803b81bc2005b00110016c156c005b08bd0016c34d4005b0c4d0016c13a4005b04e70016c00b4006303ad0018c199c006303bd0018c158c006301670018c027c006303eb0018c20cc006305150018c178400630c190018c02ec006301b30018c152400630a0b0018c2ce4006307110018c1514006305410018c14f4006305390018c334c00630a090018c2464006306fd0018c1234006304990018c15a40ae9002d8008800b60ab6002d82af800b6006a002d8015800b60d3a002d817f800b609b6002d8626800b60c86002d82a5800b60a8e002d8016800c6074a003184a5800c60b06003183fe800c60a7a003182a2800c614520031851e800c60a72003182a4800c60bf60031807a800c61412003180188037606da00dd80548037601ba010d81d98043618ca010d849a804361806010d866d80436076e010d81ac80436100e010d868980436003e010d822c8043617de010d85a680d3201bb00a9006ec156c01bb067b006ec313401bb04f1006ec13bc01bb0681006ec060401bb06e3006ec26fc01bb02e50127400c606f200318321800c60a96003182a3800c60b060031829e800c60a720031854e800c60a6600318008800c60ffa00318514800c60ab6003182a2800c60a92003182fd800c6074a003180b3800c61296003182af800c606320031818b800c6006a0031869a800c619ae00318174800c600f600318340800c6014e003185ef800c60886003180d5800c6035e003180d8800c6177a0031811e800c61a120d048016c0044005b002b0016c19ec005b0d350016c3134005b04470016c00b4006305150018c02ac006302f50018c027c006306030018c11540063052301aa400b60022002d82ad800b6189a002d805a800b60366002d8016800c6006200dd80c08037602fe00dd80be8037600de00dd8060803760a8200dd83fc8037600f600dd80b380376157a00dd823b825ca018306430060c0c34018304e50060c151401830a450060c15240183082902f0401ee0022007b82ad801ee0abe007b801a801ee0d3a007b826d801ee0cf6007b866b801ee0a7a007b83fd801ee0a72007b8552801ee1542007b812d801ee1a7a007b8291801ee0736007b82ef801ee179605da8037c137c00df0b7d0037c138400df057d0037c13a400df04e30037c139c00df04e50037c1ffc00df05710037c2f8c13f100318016800c60366003180c7800c6088e00318008800c60ab6003182af800c6006a0031834e800c605fe0031826d800c60cf60031818b800c61a6a00318626800c609d200318186800c609ce00318272800c6166e003183f1800c60062006f80b3801be013e006f839b801be1672006f8093801be1832006f808f801be1856006f8091801be01ba006f84fc801be0eea006f866d801be1232006f82cb801be0bbe006f802e801be0676006f812d80cda005b01b30016c02ec005b00110016c156c005b055f0016c00d4005b069d0016c0bfc005b04db0016c34d4005b0c4d0016c11e4005b015d0016c00c4005b009f0016c00b400df052d0037c2ce400df04990037c03740fc9003180d9800c60262003182ad800c60abe00318626800c60c86003183fc800c60c5e003182a0800c619f60031866d800c6075200318615800c618c604fc8016c0044005b055b0016c0574005b01310016c111c005b00350016c1a74005b02ff0016c136c005b03190016c0c5c005b0d350016c3134005b06430016c027c005b002d0018c291c00630a290018c119c006300c50018c030c006300c10018c150400630a6b0018c14a40063053d0018c3004006305090018c14e400630c030018c336c006303970018c2a7c006300f50018c11640063006b0018c28241241) (ReplayFast.packedGroup 3 0x5e10089c282c022703450089c0df4022705490089c1514022705410089c14f4022705390089c2a74022705330089c2e9402270a090089c2044022703e70089c0f04022704470089c157c022704db0089c19ec022704df0089c2df402270d350089c3134022704f10089c13bc022703a10089c177c022704530089c0bd4022700ad0089c02d4022700bb0089c044c023f0375008fc348c023f070d008fc1c2c023f02e5008fc0934023f02ef008fc17c4023f07c9008fc0b5c023f0403032a4044e0022011382af8044e09b6011382ad8044e0bbe0113817a8044e0a7a0113829c8044e153a011382998044e174a011385048044e0cf60113869a8044e09e2011382778044e061a011381748044e0bb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b830b801ee066a007b82a9801ee0c22007b8419801ee0ab6007b81e0801ee0bc2007b82a4801ee0a8a007b82a0801ee0226007b866d801ee0cea007b81ee801ee062a007b8526801ee1186007b83ad801ee0136007b804e801ea022700110089c00ac022700c30089c007c022703350089c18440227055b0089c0ec4022705530089c20cc0227) (ReplayFast.packedGroup 1 0x7e0022001f801a8007e1a6a001f86268007e0056001f826d8007e0d3a001f817f8007e0186001f800f801ee0762))))
def a10 : List (Nat × Nat) := [(15,0x1fc0f305d82b80f8010), (22,0xf306082f01760ae05601b8080010), (24,0x7c03cc1980c005e02b815808103f81e00d805c), (55,0x38a0f303501980b4056), (60,0x7983041780bb05702b013e03a), (96,0x65d0e283cc0d4066), (110,0x3cc0d805c01c80b403a00c), (134,0x9683cc1780bb037017007c03a017807401c00c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7008fc02e4023f00bb008fc02f4023f01b3008fc026c023f0541008fc14f4023f0539008fc1fe4023f0807008fc059c023f0a6d008fc044c023f0857008fc351c023f05f5008fc348c023f0033008fc1c34023f0923008fc2e0c023f046b00374044e0ff60113829e8044e0a720113869a8044e19ae011380b38044e0b8e011385de8044e153a0532804dc190c01370545004dc291401370a29004dc301c0a91007b8301801ee1a8e08ba801fc00d4007f0011001fc0c64007f055f001fc0024007f0057001fc0274007f002b001fc007c007f0643001fc152c007f0547001fc160c007f03a5001fc0e54007f0385001fc00fc00f70a81003dc02a400f70d4701b6400fe0ab6003f8321800fe0ffa003f851e800fe0a8a003f82a4800fe0a96003f82a3800fe0b06003f829e800fe0a72003f807a800fe1412003f8514800fe0bf6003f80b3800fe148a003f81bc800fe067a003f8186800fe007e007b85fd801ee013603bc802bc335c00af04df002bc139400af023d05e6400fe0ab6003f8321800fe0ffa003f851e800fe0a8a003f82a4800fe0a96003f82a3800fe0b06003f829e800fe0a72003f807a800fe1412003f822d800fe02ce003f869a800fe062a003f80e0800fe037a003f81dd800fe077a003f8428800fe1072003f8418800fe0a52003f81a6800fe070a003f84e2800fe0846003f8042800fe010e003f852b800fe131600c0801dc0cf4007703a5001dc34d4007704ed001dc0c34007706fd001dc1cb400770929001dc1764007702ed001dc0ecc007704bd042340026005600098008800260ab60009800f80026006a0009869a800260c86000982a5800260a8e0009803d800260b06000983fe80026074a0009829e800260a8a000985228002614520009851e8002602ce0009829c800260a920009807a800260bc2000982fd80026141200098089800260012003b81de800ee037a003b8603800ee034e003b80d2800ee0352003b80d7800ee0dfa003b8396800ee05de003b8176800ee00e2003b81d9800ee0076003f81b6800fe04b6003f8104800fe0426003f863380d6200770c4d001dc13b40077070d001dc0d04007702e1057f400260ab600098321800260ffa0009851e800260a8a000982a4800260a96000982a3800260b060009829e800260a720009807a80026141200098514800260bf6000986268002601360009818a80026038200098418800260776000981c2800260426000984288002604360009810f8002606da000982948002606b2000981a6800260012003b822e800ee0892003b820a800ee14ee003b801d800fe189e003f801f8015e0caa005784b98015e0c7e0057802b81cfa022703a50089c338c022700a90089c084c06d9009b82ad8026e0c86009b83fe8026e147a009b82a28026e0a92009b82a58026e0a8e009b82c18026e0a7a009b829c8026e01ea009b85048026e0bc2009b80b38026e1452009b85228026e1a6a009b82788026e09da009b86038026e0352009b80d78026e0dfa009b83968026e05de009b81768026e00e2009b81d98026e099a009b81228026e108e009b81a080db200f7055b003dc22f400f70d35003dc313400f704e9003dc139c00f708cb003dc070c00f7007b004dc0eb401370667004dc158c01370167004dc027c013703eb004dc20cc01370515004dc3064013701b3004dc23fc01370857004dc15a401370825004dc21cc0ae9007b80e1801ee08ae007b82ad801ee0cf6007b869a801ee189a007b8321801ee088e007b8417801ee0262007b80d9801ee00f6009b82a08026e0a8a009b85228026e1452009b82a48026e180e009b82fd8026e05ea009b804f8026e0c06009b82918026e041e009b81098026e06aa009b81a58026e0752009b8082823ca00f7055b003dc14f400f707f9003dc14e400f7007b004dc049c01370c2b004dc084c1541007b8626801ee1a6a007b822b801ee088e007b8417801ee0366007b80e1801ee0ab6007b804f801ee02ce007b842b801ee031e007b824d801ee11fe007b8519801ee1672007b80bf801ba005700110015c157c0057001f0015c00d400570c4d0015c13c4005704ed0015c0ec4005703350015c154c005703c10015c20cc005708cb0015c115c005705e10015c0f9c005705490015c111c005701d50015c1514005705130015c1504005700b30015c02c40057019f0015c14f4005705390015c030c0057002b003dc12f400f704d9003dc0d9400f7007b004dc0bd401370603004dc22e40137009b0089c090c0227020f0089c084c022702e10089c2a8c022703dd0089c041412c5007b82a9801ee1066007b82f0801ee0a92007b82a2801ee0a82007b829e801ee0a72007b81e0801ee1196007b81f3801ee03aa007b830b801ee1a6a007b803d8044e14a6011381ee8044e043e0aa28061c154c018708330061c1784018705490061c1514018705410061c14f4018703190061c34d401870cd70061c137c018704e50061c0274018703a10061c2944018708050061c08f41799009d811c834720057055b0015c0ec4005705530015c20cc005705e10015c282c005703450015c0df4005705490015c1514005705410015c14f4005705390015c2a74005705330015c2e9400570a090015c0f04005704570015c3134005708cb0015c0f9c005704470015c0754005705130015c067c005700b50015c02c4005700b30015c185c005704df0015c2df4005704e30015c13840057002b004ec01ec013b03dd004ec084c013b021b004ec087c013b0375004ec0d94013b0aa3004ec348c1709007b8223801ee0bc2007b82ad801ee1a6a007b8626801ee149a007b8461801ee13de007b85ab801ee020208648015c154c005708330015c1784005705490015c1514005705410015c14f4005705390015c232c005703e70015c07540057049b0015c115c005703b10015c19ec00570c4d0015c0bd4005706030015c22e40057039b0015c148c0057020f0015c34f4005703dd0015c0d9400570aa30015c296c071d) (ReplayFast.packedGroup 3 0x2b8323800ae0e96002b8420800ae10ba002b8236800ae08e607328004c007c001303110004c004400130d350004c3134001306430004c152c001305470004c156c0013002b0004c0024007f0327001fc2a94007f0d15001fc0cc4007f094b001fc027c007f0539001fc0754007f0515001fc14f4007f01b3001fc026c0a8100098015800260022000982ad800260abe0009800f8002606320009801a800261a6a00098626800260012003f804e800fe00ae003f801f801ee0386007b803d8047e023e0123828a8048e100a012380d98048e0a7a0123804d81502023f007b008fc070c023f0457008fc156c023f04df008fc2df4023f0317008fc34d4023f0c4d008fc1114023f082f008fc02d4023f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b829c800ae0a7a002b82a0800ae0a8a002b82a4800ae0bc2002b8321800ae1452002b8522800ae066a002b818d800ae0642002b869a800ae189a002b8271800ae09c2002b8186800ae09be002b8272800ae1196002b822b800ae0386002b804f800ae0662002b824d800ae088e002b8057800ae031e002b80cf800ae0366002b851a800ae0136) (ReplayFast.packedGroup 0 0xae154a))))
def a11 : List (Nat × Nat) := [(4,0x1fc0f306002ec15c010), (21,0xe283f81e609003e810405e010), (29,0x12e07983001760ae04f81b80c804001f00b401c004), (43,0x3cc1e20cf06282a4140091), (77,0xcba1c50bf03f81e608003f81f409e03e), (78,0x3cc1e20cf06282b4140091), (97,0x38a14107f03cc1e20cf050024410007e03e81e4078038), (137,0xc6813609704a01e60b605702a00fe04f02280f807002f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33837e800ce110a00338650821f2003f07fd000fc1514003f0549000fc1784003f0009000fc34d4003f0643000fc19ec003f055d000fc1584003f0a45000fc28f4003f0029000fc3144003f0011000fc00fc003f03c1000fc007c006706fd0019c01c40067003b0019c0bbc006703b30019c0e540067025b0019c135c0b85001f83fe8007e18d2001f83218007e18c6001f851e8007e0aba001f818b8007e1a6a001f866b8007e189a001f803e8007e025e001f80728007e165a001f848d8007e10da001f81c28007e076e001f84338007e1a1e001f806782312002306430008c1ff400230a450008c1514002305490008c17840023055d0008c3144002300290008c318c00230a3d0008c0c5c002303030008c34d400230c4d0008c0db400230c650008c314c002303b30008c016c002300710008c1954002300830008c01f400230a670008c101c109500098626800260c86000982a5800260a8e0009801a8002600220009833d800260012001f800f800ce0abe003382ad800ce0d420033801f800ce00f6003381b6800ce18ca003382c1800ce0ffa003381d2800ce129600338446800ce006600ab808d802ae076600ab829e802ae0a8a00ab8522802ae145200ab851e802ae014a00ab829c802ae0a9200ab807a802ae0bc200ab8628802ae00e200ab8041802ae14ce00ab8581802ae101600ab8172802ae069a00ab805580d6200f70035003dc002400f70011003dc007c00f7055f003dc1a8400f7055b003dc34d400f70c4d003dc190c00f708cb003dc01ec015b05410056c1514015b002b0056c1524015b05e10056c3004015b08330056c318c015b0c690056c158c015b05510056c0774015b04db0056c1a74015b02b10056c19d4015b05df0056c0bfc015b02f503ad401ee0022007b8465801ee006a007b8004801ee003e007b82af801ee007e007b8350801ee0ab6007b833d801ee1a6a007b8271801ee09be007b8270801ee101a007b8278801ee09da007b829e801ee0ff2007b8553801ee0a72007b82fa801ee0066007b803d802b606f600ad8600802b607b200ad82c0802b6067e00ad854e802b6141600ad8408802b618a200ad8299802b6174a00ad8056802be016a00af805d802be0e5a00af837e802be00e200af8176802be05de00af83fd802be068200af8122802be097a05c28056c111c015b0d350056c3134015b05150056c02b4015f03150057c0754015f04530057c0f6c015f06750403401c61a6a00718396801c600e206fc803dc00d400f70009003dc004400f7001f003dc157c00f7003f003dc2a9c00f7053d003dc232c00f70d35003dc334400f7054f003dc313400f7007b0057c02d4015f05150057c0c54015f01d70057c0774015f0aed0057c1594015f025d0057c19d4015f052b0057c201c015f04530056401ee0022007b800f801ee0ab6007b801a801ee0012007b82af801ee007e007b829e801ee0a72007b82fa801ee0236007b83fc801ee0066007b8552801ee154e007b8465801ee0626007b833d801ee1a6a007b8626801ee061a007b8386801ee0e16007b852f801ee05ca007b803d802be04ba00af8573802be0a5600af83fd802be160600af8020802be008a00af8551802be015600af854f802be08aa00af8026802be009200af8405802be156e00af850581662015704f10055c13bc015704d90055c085c01570c2701264027e1a6a009f82718027e09c2009f826f8027e0ffe009f84128027e0afe009f85f18027e18a2009f85058027e0e5a009f803881bf200f70011003dc007c00f7055b003dc1fe400f70035003dc002400f7055f003dc00fc00f7053d003dc14e400f705f5003dc00cc00f7011b003dc2a9c00f70c4d003dc1c2c00f702e5003dc1c3400f702e1003dc297c00f708cb003dc19ec00f70317003dc34d400f704f1003dc13bc00f704ed003dc0c3400f7024f003dc2bb400f70a3b003dc12f400f704d7003dc136400f70515003dc0bbc00f705f1003dc233400f70807003dc2a7c00f700b9003dc02ec00f70131003dc0b5c00f70657003dc011400f70957003dc013400f70b55003dc28140b31003f812f8168a005b0c4d0016c34d4005b04570016c111c005b00ab0016c04c4005b03170016c2814005b09ed0016c13f4005b07290016c041c005b01010016c2c8410c9002b822b800ae1196002b82ad800ae1a6a002b8626800ae0c86002b82a2800ae0a92002b82f0800ae1802002b8419800ae18c6002b8634800ae03ae002b82b1800ae088e002b8055800ae13da002b8098800ae10ce002b808082aca003f0009000fc0044003f067b000fc00d4003f0643000fc152c003f0547000fc150c003f053f000fc14ec003f04f1000fc13bc003f04ed000fc1844003f04d5000fc0afc003f0259000fc34b4003f0aa5000fc1aac003f0be7000fc0944003f0561000fc0cac003f0539000fc0c04003f04b3000fc232c003f053d000fc17c4003f0331000fc1504003f02f1000fc3484003f0237000fc18ac003f0333000fc3054003f0c35000fc080c003f0457000fc0754003f094d000fc0cb4003f0a91000fc28b4003f04d1000fc2c2c128d00098008800260cf600098321800260a96000982a3800260a860009829f800260a760009800f800260012002b8308800ae09aa002b8193800ae154a002b819a800ae0a72002b829e800ae0a82002b82a2800ae148a002b82a4800ae0bc2002b82f7800ae0056002d8016800fe007e007b817a801ee014e007b8054801ee0cfe007b84a4801ee1a7a060c801fc190c007f0611001fc2a94007f0539001fc14f4007f0541001fc28f4007f031b001fc152c007f0547001fc150c007f053f001fc14ec007f0321001fc2a6c007f0535001fc2e8c007f002b001fc1574007f0a09001fc0cd4007f0a45001fc1514007f0549001fc1784007f05ef001fc1354007f067b001fc34d4007f04f1001fc13bc007f0615001fc095c007f0251001fc0bbc007f06fd001fc06bc007f009b001fc0704007f0c11001fc08541119) (ReplayFast.packedGroup 3 0x8b8045802ae012e06fe803dc03b400f705e1003dc20cc00f70d35003dc313400f704ef003dc13b400f7007d003dc04bc00f700e5003dc063400f7019d003dc20d400f706fb003dc1be400f7003b003dc0c2400f706cb003dc0c5400f70add003dc0ac400f70acd003dc337c0aa1003b806f800ee01c2003b81fe800ee08160654801ac0024006b00ed001ac1fe4006b0029001ac14f4006b0539001ac1ff4006b0545001ac1524006b00f5001ac007c006b0557001ac0c0c006b0c65001ac096c006b0c71001ac34d4006b0c4d001ac223c006b0167001ac0efc006b069d001ac0bfc006b0033001ac04bc006b04fd001ac317c006b01c7001ac13340779003382ac800ce0aaa003383fc800ce0e5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3582aa800d60bc200358419800d600120035869a800d6189a00358277800d609da003583af800d6005200358076800d6006a007b82a9801ee00f6008b80198022e0612008b86288022e0d96008b818a8022e15ba008b81588022e077a008b82a88022e0886008b824e8022e08a2008b84e78022e1a16008b86618022e0216008b840d8022e1216) (ReplayFast.packedGroup 1 0x3583fc800d60a7a0035829c800d60ffa003582a2800d60a920035807a800d6003e003582ab800d6060600358632800d604b600358638800d60ab2))))
def a12 : List (Nat × Nat) := [(4,0x7982ec15c010), (8,0xaa81c5079830013c06102000f805e011), (15,0x155038a0f307883001760ae030810007c02f), (21,0x197438a0f307003000fa041), (22,0x7141e60e006002000fa07903081780a0041), (25,0x6340e204b81e20ae03700f806000e), (26,0xc680f307883001760ae030813c08003e), (29,0x155029c0ce03701780a004f0070034012004), (31,0x1fe0f3078833c17609f), (56,0x1c0caa812e07981b80c803e01b80bc01c004), (79,0x2aa071425c0f302d01580a804f01f00dc05e00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad831d802b6062a00ad8180802b605fe04fc8024c155c009304c70024c175c009304d50024c34d400930cd70024c3134009304f10024c13bc009304ed0024c1ddc009301f10024c0844009303150024c091c00930bd30024c0bb4009304ab0024c129c0093072d0024c1de4009306e70024c04bc009303010024c0bf40e51001f80088007e09aa001f83fc8007e117a001f833d8007e0aba001f82b08007e0116001f800f80126009200ad83fd802b604aa00ad8263802b60c1a00ad85f3802b60b8600ad82d5802b6096607ba8045c13a4011704e70045c056c011701670045c0584011701650045c15d40117056d0045c15a4011703eb0045c154c011702590696401260012004982ae8012601da004983fc8012600520049818c80126062e00498008801260a7a0049829c8012619ae004986268012609be0049827280126003e004982fa8012602360049801c8012601ea0049805580126105a00498533801261606004980458012605c2004980208012605ca0049855180126018a0049858b801260caa0049802482a7a01570d350055c3134015700530055c020c015706f90055c1bec0157072d0055c1bf40157040904404022e0236008b80148022e19ae008b86268022e09be008b82728022e105a008b85338022e1016008b85818022e05c2008b81728022e153e008b858b82a8a0073011b001cc03b400730029001cc0c6400730539001cc335c00730c4d001cc137c007304e5001cc282c00730811001cc291c0073006b001cc20b400730a67001cc2c0c007300390045c0b84011700410045c0b9401170aa30045c195401170b170045c0124153d006b869a801ae189a006b8029801ae0106006b837c801ae0df6006b8473801ae0e5a006b837e801ae05aa006b8402801ae05da006b8204801ae099e006b858e801ae191e006b80358201a0073011b001cc00a400730cd7001cc3134007304df001cc13940073082d001cc299c00730a5f001cc2c0c007302e1001cc0114007302e5001cc2e9400730aa3001cc2c5c00730533001cc2a7c00730a9d001cc01340073093104124007e0012001f82ae8007e01da001f83fc8007e0052001f833d8007e0632001f818b8007e0022001f826a8007e0a7a001f829c8007e1a6a001f866b8007e189a001f81748007e04ae001f860a8007e00f2001f85f38007e0b86001f854f8007e152e001f81778007e05a6001f837e8007e00fa001f85428007e0df2001f837d8007e161a001f816a8007e01ea001f84328007e15ea001f84728007e1766001f85518007e100a001f811982c420023053d0008c14e4002307f90008c002400230d350008c335c00230cd10008c3134002306430008c1ff4002305450008c1524002305e10008c03d40023001f0008c253c002300f90008c00e4002303170008c1574002305610008c291400230a3d0008c31a4002300110045c1414011700290045c022c015703b30055c01c40157007d0055c05d4015700e50055c2bf40157086d0055c1994015700d104334022e19ae008b85d78022e0052008b833d8022e01f2008b84198022e0606008b816e8022e061a008b82728022e0d02008b812d8022e0a46008b83c28022e0c6e008b83708022e147e008b85498022e05320552801cc33440073001f001cc253c007307fd001cc151400730549001cc178400730833001cc0c0c007307f9001cc14f400730557001cc283400730c65001cc096c00730c8d001cc00e4011703150045c072c0117079502a9400e600120039807c800e6006a003982ab800e6060600398632800e604b600398638800e60ab2003982aa800e60ffa003982a2800e60a92003982f0800e610660039869a800e619ae0039801c8022e036e008b80bd8022e0cca008b83808022e1516008b81828022e1a32008b82a98022e0ee2008b82a88022e1182008b80a48022e026e008b81ca8022e070a008b85078022e0f0e0ba0801cc0024007300f9001cc00d400730557001cc0c0c00730c65001cc096c00730c71001cc155400730c4d001cc13c4007304ef001cc13f400730729001cc2b34007302fd001cc147400730305001cc1994007301b9001cc00e4011703590045c205c011701f70045c0d34011702530045c0bbc01170c6f0045c31d418e50039817f800e60ffa003982a2800e60a9200398271800e609c20039826f800e6022200398084800e6077e003983ff800e60fe6003982bf800e60782003980c381c4a006b0557001ac0c0c006b0c65001ac096c006b0c71001ac1ff4006b0545001ac1524006b0c4d001ac0ef4006b01d9001ac00d40073017b001cc13f400730729001cc041400730cc3001cc0d3400730109001cc30a406b1003582ab800d604b6003583fe800d60a8a003582a4800d60bc20035869a800d619ae00358186800d609ca00358332800d60e0200358545800d614fa0035809a800d6070a00358414800d60f0e003580a1800d617420035850780e52003f053d000fc14e4003f07fd000fc1514003f0549000fc03d4003f05e1000fc0c0c003f07f9000fc0024003f0d35000fc3134003f04ef000fc13ac003f001f001ac155c006b0559001ac2834006b0c65001ac096c006b0c71001ac00d4007303b9001cc00fc007303c1001cc223c007303bf001cc1a74007302ff001cc01ec007303bd001cc071c0073008b001cc17bc00730c1f001cc069c007301b7001cc318400730727001cc03c400730cc3001cc0edc00730adf001cc0d64007301af001cc2ccc0073003900194022e0aaa008b81de8022e0886008b80c08022e038e008b81818022e0aae008b86328022e0ab2008b83fe8022e0a8a008b82a48022e1a6a008b86268022e093a008b82f58022e020a008b86618022e069a008b834b8022e1852008b80d38022e0356008b80dd8022e06b2008b85998022e1212008b800b8022e070a008b865080e5200f70cd7003dc13c400f704ed003dc139400f70add003dc340400f70c85003dc133400f70675003dc1df400f70765003dc12e4168d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xaf8056802be02b600af8184802be003e00af83af802be0c5a00af8004802be01da00af8014802be002200af82ab802be098e00af82ac802be0aaa00af826a802be0a7a00af8626802be09c600af826f802be09c200af8406802be10aa00af8277802be015e00d180308034600e600d1809480346031200d1806280346163600d18525803460c0a00d1818a8034614fe00d183d2803460c2600d184a18034607be00d1808280346060200d184c182d72018b02e90062c131c018b053d0062c14e4018b07f90062c0024018b0d350062c13ac018b0d330062c2ed4018b05070062c0bac018b00b50062c0bc4018b061b0062c0014168100b58227802d60a7a00b5843e802d6100e00b5800b81c82015f02e90057c155c015f04c70057c175c015f05390057c34d4015f0cd70057c3134015f06f90057c1bec015f08350057c0004015f00050057c2014015f07870057c2e84015f052f0057c283c015f0ccb0057c201c015f05bd0057c005c176900ad800f802b60ebe00ad8316802b605d200ad8004802b601da00ad83fc802b6005200ad8008802b60bae00ad82ac802b60aae00ad82aa802b609aa00ad829e802b60a7200ad816e802b61a6a00ad866b802b6189a00ad8278802b609de00ad8024802b6154600ad8554802b6100a00ad83c3802b6174200ad854b802b6141e00ad8578802b604a600ad843e802b6100e00ad8258802b60dfa00ad84fa802b6025e00ad85da802b6153e00ad8525802b61676) (ReplayFast.packedGroup 0 0x2be0ff2))))
def a13 : List (Nat × Nat) := [(8,0x31a03cc1800bb057018408003e), (15,0x31a07141e60bb057018408003e), (26,0x3880f8079830017607103701840a0040), (28,0x6ae2fc07141e60c1037018409e03e01b80bc03e011), (36,0x1c4079830417609f04c81b80c205002000f805e00e), (53,0xbf011f07983040dc06402800f806e02f00f804401c004), (61,0xfd07c83cc1e20e006002ec16e011), (69,0x38b83cc19e0c105d81bc09e02f), (85,0x55408f83cc0dc05001f00bc02200e), (86,0x63407982ec15c06e030813c08003e), (87,0x63407982ec15c061027810007c019), (90,0x63409602b815803b018009003a011), (98,0x63409604a01e60c105d82dc15c0a104f80ec06e019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x184b4800061002000186268000608820001801e80006115e00018013800060aae00018263800060ab200018181800060a720001869a80006000e00018000801a6000a00698294801a60c360069862b801a60caa00698032801a6126200698419801a6153a0069803a801a60a660069864e82e9200cb0d350032c313400cb03f10032c169c00cb0ba50032c2c0c00cb05330032c020c00cb0b55054e400de0ab2003782aa800de085e003782ab800de0a7a0037829c800de0ff200378004800de1a6a00378626800de09d600378174800de015e003785d9800de1a6600378105800de176a00378220800de0a0e00378227800de082a00378175800de00c600378329800de00d200378294800de00ea00378419800de00ca0037803b800de010e003782c7800de0c1e00378234800de01fa003785b7800de116200378568800de0de20037804a800de01120037801b81bfa00cb00630032c13ac00cb0d330032c141c00cb02eb0032c14f400cb05390032c0ba400cb0bb30032c110400cb0bb50032c082c00cb04c70032c002400cb0d350032c313400cb00c50032c02d400cb00650070c0bc401c3060f0070c186c01c300050458401d6189a007582a9801d60c92007584478178a00c7053d0031c14e400c702e90031c2ecc00c70063003ac01d4018900698082801a605d60069820a801a60ab200698227801a60aaa00698220801a605d2006982ab801a6098e006982eb801a60ff20069829e801a61a6a0069866b801a6189a00698278801a609da00698275801a6061a006983f4801a60dee00698170801a6000600698002801a6048e00698402801a60c36006983c3801a6150e00698112801a600d200e185d080386016a00e185bc8038616ee00e1816b8038600ee00e183078038613e200e184988196a015f05570057c131c015f05d70057c1564015f05550057c1354015f053d0057c14e4015f07f90057c0024015f0d350057c335c015f0c4d0057c13c4015f04ef0057c2c6c015f0a4b0057c0c54015f00af0070c2a8c01c304410070c037c01c303010070c038402130ba10084c2a5c02130bd30084c283c021302530084c0b840213023f0084c21f4021308070084c12c40213044d0084c288c021301090088c041402230111008fc1fa4023f06f5008fc2a7c023f02df036e404461a6a0111866b80446189a0111803f80446025601118348804460e52011182978044601f20cca8084c00240213053d0084c14e402130aa30084c15640213087d0084c34d4021308070084c3134021305550084c11040213044d0084c288c02130cd70084c2e84021304f10084c13bc021304d50084c175c021302530084c12c4021302dd0084c2cc402130a4b0084c0c5402130b2f0084c2c6c021307f90084c042402230a9f0088c18ec022306dd0088c0bfc022304c50088c0b7c02230a6f0088c14a402230111008fc01fc023f012b008fc1a44023f0a61008fc14bc023f00f906654044608820111866b80446189a011183a3804460de6011182978044605aa011184ad8334a021300090084c14f4021305390084c2a8c021305590084c21f402130d350084c201c02130c4d0084c1554021304410084c113402130a230084c155c021304c70084c10bc02130cd70084c13b4021304eb0084c137c021302e70084c1054021300170084c1d84021305070084c0bac0213022b0084c02d4021308790084c21ec021300770084c1d1c021307490084c277418fd00e1829c80386154600e1852580386062a00e1858d803860aae00e18263803860bae00e182ac803860aaa00e18181803861a6a00e1866b80386189a00e182768038609d600e1826f80386112e00e180f980386100a00e1859180386000a00e181728038603ee00e1854f803860ec200e1822780386082a00e182838038605d600e185a08038600ca00e1803180386031600e185b88038617b200e184e58178a01bf0557006fc002401bf02dd006fc335c01bf04f1006fc13bc01bf04ed006fc2f1c01bf0a93006fc2bc401bf06e5006fc12a401bf04ab0123403460ff200d1829e803461a6a00d1866b80346061a00d183c380346046600d185d08034610fa00d184038034605ae00d1834880346135200d1822680346155e05b48057c292c015f03150057c2c6c015f05570057c131c015f05590057c1554015f042f0057c175c015f03030057c14f4015f05390057c1fe4015f02dd0057c34d4015f0cd70057c3344015f0c4d0057c13c4015f04ef0057c13b4015f01f10057c2cfc015f02470057c2f4c015f0b230057c2a7c015f02ed0057c12ac015f04a70057c225c015f02e50057c113c015f07790057c1b9c015f0ccd0057c2cc4015f08050057c0c04015f02fd0057c0b7c015f043f0057c238c015f00af0068c034401bf0ccb006fc15ac01bf03e3006fc0f1c01bf03eb006fc223c01bf09e1006fc154401bf05e3006fc0a9c01bf0a1d006fc060401bf0b61006fc193401bf013903624034605fa00d1869a80346189a00d1807c8034612ea00d18394803460a5200d180db8034602f600d1809780346051600d1853e80346114603e68057c1554015f043f0057c292c015f03150057c34d4015f0c4d0057c02bc01a300f90068c055c01a307290068c34e401a3012d03e2402be149600af818a802be163600af82ac802be0aaa00af8217802be0aae00af869a802be19a200af8626802be0ad600af81f1802be07d600af8447802be13c200af80b1802be0bc600af850e81932015b00110056c007c015b05570056c131c015b05590056c1554015b042f0056c175c015b04d50056c14f4015b05390056c1fe4015b0d350056c335c015b04f10056c13bc015b04ed0056c1d7c015b062d0056c0ba4015b00ad0057c0c24015f015b0057c02bc01a30bb30068c2a8c01a30b1b0068c292c01a30b3f0068c07c401a306050068c0ed401a303150068c2a7c01a302470068c2f4c01a307a50068c113c01a304a70068c225c01a303df0068c333401a308050068c0b7c1439) (ReplayFast.packedGroup 3 0x186268000609be000184b480006115e00018400800060002000582628001605be000584c3800160ea6000583a3800160de600058082800160a520005816a80016000a0007803a8001e100a000781f58001e1066000780328001e10d2000782978001e05ae000781118001e163a000786458001e100e000782b58001e01f20c768000c137c000305550000c25a4000308010000c00f4000300270000c155c00030d350000c334400030c4d0000c13ac000305070000c0bac000300010003c1f0c000f0a830003c040c000f05290003c01d4000f03eb0003c20cc000f05a70003c2c0c000f00530003c019c000f08fb0003c2d04000f056b0003c2014000f07690003c034c03310001826f800060aaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4410000c00f4000300010002c011c000b00550002c01fc000b00910002c27cc000b0af50002c2b5c000b07df0002c0c24000b05290002c269c000b008f0002c0b94000b00430002c2014000b02ed0002c094c000b0bab0002c2c740be1000182aa80006007a0001822080006004e000182ab80006098e0001829c800061a6a0001866b8000619a2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f50000c009c000303030000c16c4000306230000c155c000304c70000c1564000305550000c10bc000305d70000c135400030d350000c3134000304f10000c13bc0003) (ReplayFast.packedGroup 0 0xc1fe4000300090000c14f4000305390000c00dc0003))))))
def a14 : List (Nat × Nat) := [(0,0xc681c407f03cc1820bb057018407c019), (27,0xc681c407f03cc1820bb057027c0c203e), (49,0x18d02320f306082ec16e0ae050827c076037), (58,0x1dac3880fe0798324182078), (86,0x31a03cc1760ae030813c08003e), (104,0x18d025c12c079830417c0b705882b815209f03881b407c03b01b8088024011), (111,0x3880f306f02f81780bb05c02b814009f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698030801a600e60069803e801a6158e006981f6801a61656006981c2801a600d2007f84a7801fe1942007f843e801fe0d7203948034c009c00d305590034c34d400d30c4d0034c056400d309e90034c02540df9004b869a8012e05b2004b800c8012e001e004b800d8012e06b2004b81ca8012e1726004b83ee8012e18b6004b81a68012e05be09d2801bc1ff4006f0545001bc1524006f05e1001bc20cc006f0307001bc0efc006f0001001bc0eec006f07f9001bc34d4006f0cd1001bc24d4006f064b001bc0a9c006f094f001bc0c54006f087d001bc0564006f0701001bc05d40df90011829e800460a72001183fc8004600120011869a80046189a001183218004609e200118276800460aaa001183fd800460aba001182b080046005200118008800de0ffa003782a2800de148a00378514800de147a00378520800de0a92003782f0800de01ea00378628800de006e004b817a8012e04ba004b812d8012e0156004b81e08012e06da004b82fd8012e12e6004b84168012e189e004b81708012e1546004b82658012e0482004b81768012e0e5a004b845f8012e00fa004b81fd8012e0df2004b820381952006f0555001bc1574006f0561001bc0044006f07fd001bc1514006f0549001bc1784006f0833001bc14f4006f0539001bc03d4006f0009001bc190c006f0a41001bc28f4006f07f9001bc00a4006f0317001bc1fec006f0d35001bc335c006f0c4d001bc13c4006f04ed001bc00dc009704bd0025c135c009704d90025c136c009708cd0025c09140097001f0025c0e5400970a9f0025c1544009702e10025c0bb400970ba10025c14bc009700170025c298c009702d70025c212c009708670025c2134009700c703d8400de0a7a0037829c800de0aaa003782ae800de0ac200378008800de0ffa003782a2800de0a920037807a800de001200378321800de14820037851e800de0ff200378014800de0cf6003783fd800de1a6a0037866b800de189a00378278800de09de003782e1800de049e003782ef800de05de00378117800de05ca003785d0800de0ace00378169800de003e00378264800de099600378266800de070a003781a6800de077a00378596800de196200378433800de10b60037806a81eca003f07fb000fc13c4003f04ed000fc2334003f04ad0122400460aaa0011833d800460ff60011866b8004609e2001182768004609aa001182638004604aa001182e1800460bbe0011846680046048a0011811780046095a0ba08000c1fe4000304f10000c13ac000303030000c0004002302f50008c00140023067b0008c1574002305610008c0044003f07fb000fc31ac003f04d5000fc131c003f060d000fc177c003f0d3d000fc2a1c003f0521000fc12e40b5500118004800460ff20011800080046000a001182ae8004601da00118014800460ac20011833d80046117a0011818b8004605ea0011829e800460a720011869a8004619ae00118626800460d020011805380046014a0011802f8004615420011829180046153e001180088007e0882001f820a8007e003e0037826a800de17ce00378045800de0b8600378172800de152e00378177800de05a600378384800de01020037803f800de00fa003783a1800de0ca60037837c800de10ca0037807a82c32003f0a9f000fc1054003f02e3000fc335c003f0561000fc2ebc003f055d000fc03b4003f0317000fc0c0c003f02dd000fc34d4003f0cd1000fc3134003f0643000fc1384003f07fd000fc0f04003f06e1000fc1514003f0c69000fc00fc003f0527000fc0a64003f0c33000fc1524003f094f000fc1414003f0315000fc0b4c003f00f5000fc29bc003f0b0d000fc219c003f0ab90411400460a7a0011829c800460ff20011800080046000a0011833d8004605ea001180528004615420011829180046153e0011866b800460ac2001185d780046014e00118004800460aba001180768004600520011818b800461a6a0011866880046189a00118321800461546001180088007e0ffa001f81e08007e0a8a001f851e8007e18d2001f801f8007e0a4e001f814c8007e0a92001f84a78007e0a0a001f818a8007e1782001f807a8007e03ea001f835f8007e03f2001f82b38007e0016001f84258007e1046001f80948007e02da001f80878007e171a001f83328007e019a08668008c14f4002305390008c2a8c00230cd70008c1fe4002300010008c0014002305610008c029400230aa10008c2ebc0023005f0008c029c002306810008c00240023055d0008c00a40023067b0008c22f4002302f50008c34d400230c4d0008c138c002304df0008c13840023080d0008c2154002304e70008c135400230be70008c022c002300790008c2ecc002304d10008c2f14002305c30008c2a5c002302070008c3074002302670008c09c4002302990008c0bbc002309510008c08cc002307090008c2014002307670008c01f4002306a70008c0b540a35000582aa80016014205588000c0c0c0003053d0000c14e4000307f90000c002400030d350000c3134000304e90000c139c000300110000c13540003001f0000c1554000305570000c1564000305d70000c02b400030b670000c00dc000306230000c17d4000305b10000c009c000300010002c2a8c000b00050025c2014009700070025c01540097004b0034c019400d303090034c1b6400d308e70034c054400d300810034c020c00d308330034c25e400d308210034c1fc41049006582ab8019619ae006582748019609c6006580218019617420065862a801961132006582558019604f20065831c8167200ab0aa3002ac335c00ab0a9f002ac2edc00ab04b9002ac1d4400ab084f05d04001e0a7a0007829c8001e0ff20007816e8001e100e000785988001e12ee0bb68002c14f4000b05390002c2a8c000b05570002c131c000b05d70002c1354000b07f90002c0024000b0d350002c13a4000b04e70002c1eec000b00430002c1b64000b0ca10002c16f4000b08070002c25dc176d) (ReplayFast.packedGroup 4 0x2060aba0081801480206062e0081817a802061a6a0081866b80206189a00818321802060ffa008182a280206148a0081851480206147a00818520802060a92008182f08020601ea00818628802060156008180388020600fa008180728020616020081837c8020600fe008185508020604be008181e0802060bf6008184368020610ce00818426802060192008182058038a00ff0c4d003fc343400ff070b003fc20b400ff0407003fc01040ca9004b817a8012e0022004b80008012e0a7a004b829c8012e0ff2004b80048012e1a6a004b86688012e189a004b83408012e04ba004b812d8012e04aa004b82ac8012e141a004b81e08012e06da004b83fe8012e0776004b81258012e111e004b80138012e0a8a004b81df8012e0a92004b83208012e0bc2004b81838012e1066004b8025801fe00d2007f84a7801fe02b2007f8079801fe076e007f8325801fe054e007f8162801fe10fa007f81de801fe0dfa007f8221801fe0302007f80d7801fe02ea007f80c682fc200d3036d0034c34d400d302a30034c327c00d303950034c25dc153d004b80008012e0776004b829e8012e141a004b86268012e111e004b81df8012e0c82004b81838012e0a72004b83fe8012e0a8a004b82a48012e01ea004b83fc8012e0012004b80138012e0ab2004b80088012e1a6a004b86688012e006e004b81db8012e00960069837c801a600a6))
def a15 : List (Nat × Nat) := [(0,0xc680f305d82b80c2040), (2,0x71007e02f), (3,0xc681c406082b81580a8018007c030011), (8,0xc680f305d82b8080036), (15,0xc680f305f02e010e036), (27,0xc680f307683341800bb05701fc0f805002000f807600e), (37,0x18d01e60bf05d82dc15c040), (42,0x5d0079830417c0bb05b82b4038018), (50,0xe203cc1dc0de06782f81780bb05702a013204e), (52,0x17403880fd07983c41da0c004f010005e011), (63,0x6af2aa04781e605402780f806e01f008803801a004), (64,0xba01c5079830017e0bb02000dc05e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9380798024e01ee009384478024e078a009382948024e0c960093803a8024e062a009384d08024e100a0093844b8024e17420093816b8024e141e009380218024e10fa009381cc8024e0602009384eb8024e11d20093860f8024e0ba2009380d78024e136e0093834880072012300450048c2d9c012305570048c131c0123053d0048c28340123004b0048c0854012300df0048c2c4c0123029500ca4020619a2008186268020609c60081826f8020609c2008184068020610aa008183af8020601ce00818077802060c5a00818026802060a9200818404802060a8a008183fe8020600fe008181eb802060ad60081861a802060bfe008181f5802060aa6008184478250a00ff0cd7003fc313400ff04e3003fc137c00ff04e1003fc203400ff0b1b003fc24f400ff0211003fc082c00ff0581003fc20cc00ff0151003fc34c400ff023b061e4013609c6004d82708013609be004d82f0801361802004d85e1801361066004d849e801361a0e004d81db80136126a03be8022c012c008b00010022c14f4008b05390022c0024008b06430022c138c008b04e10022c137c008b067b0022c1574008b00450026c2a84009b004d003fc290400ff0a55003fc03bc00ff07fd003fc300400ff0bc3003fc135400ff0079003fc085400ff02d1003fc08dc0fc1004d829e801360a72004d833d801360096004d8022801361542004d829180136153e004d83fc801360012004d82ae801360052004d82b0801360022004d869a8013619a2004d8626801360c86004d818680136009a007f82f0801fe199e007f807a801fe1066007f803f802060ffa0081852280206147a008186288020600160081826b8020609b6008181ca802060aa20081800b8020614c60081837c8020610ce008180b680206146e008180538020607820081801f802060a4e008184a780206062a008180a481c0200170d350005c335c00170c4d0005c13c4001704ef0005c170c0017024f0005c0bbc001704b30005c159c0017000b0040c1be40103007d0040c1bf40103005f0384401fe0a7a007f829c801fe008a007f8550801fe0ac2007f8000801fe009a007f8600801fe052a007f82f0801fe1066007f8008801fe0d02007f82ae801fe0cf6007f845e801fe0096007f83fc801fe0012007f816e801fe19ae007f8626801fe09aa007f8045801fe00f2007f8622801fe042a007f85e2801fe0dd2007f82a9801fe1546007f8402801fe15020aa88026c14f4009b05390026c19ec009b004b0026c0114009b0aa10026c148c009b0a9f0026c1fe4009b00090026c1574009b00290026c1584009b08bd0026c0044009b0d350026c1524009b05450026c1ff4009b04d50026c022c009b00790026c170c009b02ef0026c013400ff007d003fc1bf400ff005f0384401360a92004d82a2801360ffa004d829c801361542004d82ae801360632004d869a80136189a004d837d80136150a004d816a8013610ca004d841e8013611ca004d8551801361766004d84028013604660b108022c1584008b055d0022c22f4008b004b0022c0044008b00010022c1fe4008b053d0022c0024008b00a50022c0134008b007f0022c1524008b0a470022c1514008b07fd0022c022c008b00810022c0114012301210048c04940cb1007f8052801fe0aba007f8014801fe0a72007f869a801fe189a007f8321801fe0bc2007f8600801fe01ea007f8040801fe0ffa007f8522801fe1452007f851e801fe18a2007f8038801fe0156007f803e801fe00fe06f88040c0294010302e90040c1a04010305610040c15740103067b0040c22f4010304df0040c2df4010304ef0040c1384010304d50040c022c010305210040c0114010308db0040c0c0401030d230040c0b041715004d82b0801360aba004d833d801360096004d83fc801360012004d869a80136189a004d83218013609c6004d82708013609be004d8074801361482004d852a8013601ce004d8077801360a52004d83fe801361786004d82848013609aa004d85f3801361a5a004d81e6801360b86004d81728013605de09c08025c0044009700010025c14f4009705390025c1fe4009700090025c34d400970c4d0025c190c009704e30025c1384009704df0025c0bd40097004b0026c155c009b03170026c0c64009b0b7d0026c22f4009b055d0026c1584009b00290026c0204009b04d50026c022c009b02590026c095c009b05f50026c348c009b00450026c03a4009b0a410026c2954009b00e70026c03bc009b05290026c1784009b0c010026c2f0c009b05090026c2144009b08330026c0b44009b03cd0026c158c009b04430026c0134012300670048c020c012300930048c1cb4012301130048c0bb4012304cf0048c31240123023b0048c0a84012302210048c0874012306d50048c2a8c01230a9f0048c0b54012304150048c00f414ed004d8168801360052004d817a801360a72004d869a8013619ae004d86268013609be004d8272801361606004d838580136105a004d85518013605ca004d81708013609a2004d8144801360442004d858b80136173e004d85fc801361892004d854f8013605aa004d84038013614f608048022c00a4008b067b0022c0c64008b03170022c14e4008b0cd70022c3134008b04df0022c1394008b008f0022c03d4008b0a0b0022c2044008b006b0022c297c008b0b030022c1c2c008b082d0022c2e94008b0aa30022c0b94008b02e10022c0114009b05330026c2c5c009b0a9d0026c2a7c009b047f0026c1204009b004d00374023e09aa008f80148023e1a6a008f866b8023e189a008f82788023e09de008f826f8023e09ca008f80558023e1606008f83858023e105a008f85518023e05ca008f81708023e0082008f81268023e162e008f81778023e153e008f837e8023e161a008f803e81be2010f00290043c14e4010f0d350043c3134010f06430043c1514010f0a450043c28a4010f0a3d0043c1524010f006b0043c1784010f00f50043c01fc010f00710043c01f40df1) (ReplayFast.packedGroup 3 0x9584068025606f6009582c080256067e009581ee80256153a0095841980256111e00958299802560aa2009585d280256012a00a181eb8028602a200a1806980286073200a184da82012012b04e3004ac137c012b04e1004ac2034012b0581004ac20cc012b0d35004ac23bc012b00f3004ac0c54012b064b01e24024e0012009380008024e0096009380228024e0a7a009385068024e0102009385b38024e0aae009382638024e0ff2009380028024e0ab2009380088024e0a720093869a8024e19ae009386268024e09c60093826f8024e09c2009384068024e09da009382748024e09ce0093803f8024e0db2009380488024e0b020093819f8024e07ae009381e78024e07ba009384198024e02b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e30056c137c015b04e10056c2034015b04e90056c139c015b04e50056c0524015b049b0056c244c015b092d0056c15a4015b05730056c15d4015b05c10487402960aa600a584478154201430cd70050c2c6c0143023b0050c08dc014302210050c087418790095800280256141a0095829c802561a6a009586268025609c60095826f8025609c2) (ReplayFast.packedGroup 0 0x56c1134015b042f0056c34d4015b))))
def a16 : List (Nat × Nat) := [(5,0xaa80f305f02f017606e02800e806e02f00e804401c004), (34,0xc681c507982ec15c040), (37,0xc680f305f82ec15c040), (38,0x6af0e203cc15c09f0380180098040), (63,0x7101e60f106082f013e060), (64,0x3880f305f02f015c060028813c080011), (67,0x65d2fc07141e60c1037014009e03e01b80bc03e011), (71,0x5d02aa03cc18a0c105d81b80bc050027811407c03a01b80bc03e011), (72,0x63407983841820bb057027c09c040), (73,0x31a03cc1820bb057027c0a2040), (74,0x2fc07101fc0f3070030417606002880bc03e011), (80,0x3880f307883841820b1), (82,0x76b0e203f81f8020), (86,0x75607982dc15c0ac04001f40f207101f00ec06e02f01680a802c00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9785258025e062a009782f18025e0886009780c08025e11ea009785448025e0346009780d78025e106a0070804ac0ba4012b0539004ac0b74012b0c4d004ac2ecc012b0d33004ac2ed4012b09f7004ac27d40c35009381748024e0aae009382638024e000a009385068024e0a720093816e8024e19ae009386268024e09da009385e38024e0086009385d98024e1742009384fb8024e112e0804803bc000400ef0c01003bc011400ef0557003bc131c00ef005d003bc008400ef07f9003bc001400ef053d003bc283400ef0559003bc012c00ef0011003bc14e400ef0009003bc0b7400ef0c4d003bc138c00ef04e1003bc18b400ef0803003bc191400ef02e9003bc00a400ef00df003bc2ecc00ef0d33003bc2ed400ef09f7003bc27d40c35005d83fc80176008a005d8002801760a7a005d8506801760ab2005d8025801760022005d8000801760012005d82718017609be005d827080176101a005d802e801de16ce007783af801de005200778316801de00fe0077861a801de07ae007783ca801de0b02007780ad801de062a0077815d801de056a007781ec801de07b60077804a801de16ca0077824d81a5200bb004b002ec000400bb03bb002ec017400ef06a1003bc30d40c59005d829e801760a72005d83fe801760a8a005d82a48017601ea005d82f0801760096005d8000801760776005d8313801760612005d8010801760ff2005d802280176000a005d82ac801760aae005d8008801760012005d869a8017619ae005d866880176189a005d84a7801760f2a005d8660801760bfa005d818a801760536005d815c80176077e005d81de8017608a2005d824d8017600ba007785af801de012a00778380801de004e0077841f801de02de007780d0801de15420077839a801de178e0077804c801de041a007783da82a7a00bb0135002ec1a5400bb01930332400860ff20021802280086000a0021829e80086141a002182ac800860aae0021802580086002200218000800860a7200218004800861a6a002186688008609be0021827280086010200218049800860ffa002181dd800860772002182a2800860a92002182f0800860042005d85d6801760d42005d8149801760c4e005d866080176062a005d815c80176129e005d818480176077e005d81de801760936005d803b8017606da005d801380176012a005d834a8017600ba009780c681cb2012b0d35004ac126c012b0913004ac13a4012b04e7004ac1394012b09f9004ac2d7c012b013b0493401de077e0077824d801de0ab200778228801de0ffa007782a2801de0a920077807a801de0bc200778217801de000a007782ab801de1a6a0077866b801de189a00778271801de09c20077826f801de12de007785e3801de069a00778106801de153e0077820a801de151e00778476801de0c7e007783ff801de0afe0077807f801de166a007782e5801de0fda007780b5801de16be0077804b801de1442007784ec801de031a09a88010c024c004307fd0010c1514004305490010c1784004308330010c0024004300010010c012c004300450010c14f400430a0d0010c0204004303b90010c0eec004305590010c155c004305390010c34d400430cd70010c3134004300a50010c1904004303070010c025400430aa10010c25bc004302950010c0d3400430bc70010c083400430a9f0010c113c004304150010c02b40043030b0010c33740043069d0010c01340043087d0010c0e54004302ff0010c008400ef06f1003bc01dc0d7100ad866b802b6001200ad8000802b6009600ad8022802b60a7a00ad8506802b6010200ad8049802b6077200ad829c802b6012a00ad8550802b6175e00ad81dd802b6052a00ad817d802b619a200ad8274802b609ce00ad84a7802b60db200ad807b802b6008600ad813d802b60a5200ad813482e82012b0001004ac024c012b03bb004ac14f4012b0045004ac2834012b0c4d004ac1ff4012b0545004ac1524012b05e1004ac20cc012b00a5004ac1904012b0307004ac0f04012b07f9004ac0014012b0559004ac0044012b0539004ac0024012b0d35004ac3344012b0643004ac0ba4012b0027004ac01a4012b094f004ac03cc012b0159004ac15bc012b076d004ac0a9c012b02c5004ac21f4012b03bd004ac1bf4012b0443004ac0604012b01af004ac05d4012b018d05f84024e0012009380008024e0096009380228024e0a7a009385068024e0102009382ab8024e00220093829c8024e0ff2009386268024e09de009382758024e09d2009382738024e098e009385b38024e012600958311802560bea0095801380256012a00ad8497802b6014200ad836c802b6007a00ad8374802b6100a00ad8442802b6015a00af8052802be162600af85fe802be059600af865f802be0d9200af814e8010a015b043f0056c155c015b092f0056c0284015b04c70056c0014015b05590056c34d4015b0cd10056c138c015b04df0056c1384015b080d0056c2154015b04e90056c139c015b04e50056c0fac015b08330056c15ac015b05e10056c0fc4015b00f30056c03dc015b08090056c14a4015b05ff0056c016c015b01990056c2684015b01410056c0df4015b09530056c2a74015b04510056c0744015b049b0056c244c015b05330056c15a4015b0ba50056c2dd4015b01830056c15d4015b05730056c109c015b09110056c025c142d005b83008016e0ed6005b8156821d2007b0557001ec24bc007b00a1001ec1fe4007b0027001ec131c007b0005001ec14f4007b0a0d001ec1564007b0539001ec34d4007b0cd1001ec153c007b0c4d001ec138c007b04df001ec1384007b080d001ec1534007b087d001ec201c007b044d001ec25dc007b0a9f001ec2ff4007b0b3d001ec24e4007b07d1001ec0664007b0315001ec2a8c007b0443001ec00f400b70a23002dc029400b703eb002dc20cc00b7056b002dc0fc400b700ad002dc197c00b70531002dc27ec00b70533002dc060400b709cd002dc2e9400b70917002dc016c0ca9) (ReplayFast.packedGroup 3 0x63869a8018e09d6006381748018e01260063841f8018e0a060063804a8018e0422006385d98018e1a66006381058018e176a0063803180226088200898457802260a0e008982f4802261122008980448025e05d6009782f18025e04c2009780308025e00e60097854a8025e19fe00b4804ac1fe4012b0159004ac3134012b088f004ac155c012b04c7004ac0014012b053d004ac2834012b0559004ac0024012b0d35004ac292c012b0b2f004ac037c012b0315004ac178c012b0301004ac2684012b08f5004ac2014012b01ad004ac06bc012b01b9004ac03440e01009380ac8024e189a009384478024e1066009382ab8024e098e009380028024e0ab20093869a8024e01260095818080256012a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e10031c203400c7037b0031c160400c7033f0031c0f7400c703d70031c20cc00c701590031c029400c700770031c018c011305f50044c23bc011303150044c07140113077d0044c0f640113081903c64018e0a7a0063829c8018e153a006382998018e174a006386268018e111e006384198018e0ab2006382ab8018e0ff2006380048018e05ba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e90031c1b6400c700450031c155c00c704c70031c008400c7004b0031c004400c700010031c14f400c705390031c1fe400c70d350031c313400c704e30031c137c00c7) (ReplayFast.packedGroup 0 0xc704e70031c017400c7))))))
def a17 : List (Nat × Nat) := [(16,0xc680f305d82b80a2040), (30,0x31a07101fc0f3070830415c0ac02000dc03e011), (45,0x1f20f307083241820b8), (46,0xc680ff07982ec15c040), (49,0x31a03cc1e00e006082ec15c040)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5490007c1784001f08330007c190c001f054b0007c151c001f05830007c1354001f00090007c3134001f04e30007c1384001f04df0007c1554001f05590007c175c001f01510007c2f0c001f00190007c3004001f000f0010c2d9c004307950010c1d7c004303150010c0aec004302b50010c17f4004305630010c1544004306130010c110c0043030105ac4003e09be000f82718003e0a92000f82708003e189a000f82f08003e1066000f826a8003e02a2000f85e18003e000a000f82ac8003e0aaa000f869a8003e09de000f82758003e0aa6000f80528003e111e000f80ac8003e0396000f862e8003e05aa000f8007800860dda002182f1800860886002180c08008615120021803880086035e002180c68008619e208f48007c137c001f04e30007c1524001f04e10007c3134001f05e10007c20cc001f04d50007c0544001f0bc30007c155c001f04c70007c0014001f05550007c34d4001f06430007c152c001f05470007c150c001f053f0007c0c1c001f02a70007c1c04001f09150007c15bc001f016d0007c0bb4001f00590007c003c00430b1d02c2400660aae0019826380066189a001980a8800660bae001982aa8006619ae0019826f80066125e0019800880066014a001983208006617fa0019849f800660462001983b0816ca002302c103ca4003e1a6a000f86268003e0df2000f82eb8003e0aae000f84308003e003200548000c002400030d350000c334400030c4d0000c14f4000307f90000c14e4000300010007c0044001f004b0007c0114001f0a0d0007c0014001f00210007c0174001f003d0007c1ff4001f03bb0007c0f04001f05450007c223c001f05490007c0efc001f00f50007c1904001f03070007c0134001f094f0007c0564001f00370007c0a9c001f03b70007c008c001f00ab0007c0094001f00470007c01f4001f06f90007c1bec001f00190007c003c00c30c5b01ac4011e000a004782ac8011e1a6a0047866b8011e189a004785638011e0dfa004785508011e00da004785078159a004b01590012c155c004b0d350012c3134004b03ed0012c20d4004b00610012c01f4004b016d0012c2cac004b07070012c1c04004b03850012c0c14004b01c50012c1324004b087501de4008e0ffa002382a28008e0a920023807a8008e0aae0023869a8008e19ae002386268008e00460025801480096004a004780138011e107e004781dc8011e10b6004785508011e12de004785078011e069a004785d08011e10d2004783c38011e0dde004781c28011e008e0063803082bea006f005d001bc00f4006f03c1001bc1fe4006f0cd1001bc0134006f094f001bc0564006f0001001bc0eec006f053d001bc0114006f0a0d001bc3134006f088f001bc0efc006f0641001bc0c1c006f0539001bc1ff4006f0545001bc1524006f00f5001bc0084006f0005001bc1564006f0009001bc34d4006f087d001bc0e54006f05f3001bc1134006f076d001bc00dc00c703150031c20fc00c707010031c05cc155d004d800080136007a004d81dd801360a7a004d802280136141a004d86268013600ba004d81e080136111e004d81df801360c82004d8183801360a72004d83fe801360a8a004d82a48013601ea004d8010801360ab2004d83fc801360012004d869a801360616004d834e8013619b6004d803480136009a0063817f8018e10fa006381ca8018e00360063835c8018e00e60063806d8018e0df20063850181c5a007b005d001ec0084007b0045001ec155c007b004b001ec0044007b0001001ec14f4007b0009001ec018c007b0067001ec0c24007b003d003bc01dc00ff00a10497401de141a0077803f801de0c46007783af801de0a72007782fa801de00120077869a801de19ae00778626801de09c60077826f801de09c200778406801de06f6007782c0801de067e007782d8801de153a00778419801de008600778032801de0a66007780a8801de1546007785d2801de18ee0806801ec14f4007b0539001ec2834007b007f001ec17d4007b0c4d001ec138c007b04df001ec1384007b080d001ec034c007b0ca1001ec0294007b003d003bc20cc0b01006783fc8019e0a7a0067829c8019e141a0067803f8019e0bea006780138019e1636006782ab8019e098e006780028019e05ba0067869a8019e189a006780198019e01060067803e8019e14be0067837d8019e0df200678033801de13ee007784d9801de100a007785d2801de194200778299801de007a007781bd82a7200cf0aa30033c2edc00cf02210033c086400cf00190033c240c0789006380228018e0aae006382638018e00ba006380108018e0ff2006380028018e0a7a006385068018e0ab2006380258018e00220063829c8018e00120063816e8018e1a6a006386688018e189a006380318019e00ce00778048801de042a0077846c801de09f600778014801de0c0a0077860d801de1626007780cc801de062a0077854f801de014a007784fa801de07d600778403801de0ad600778374801de100a007784d7801de02ea0a7c8033c004400cf00450033c155c00cf00630033c24bc00cf04e70033c017400cf04e90033c1b6400cf04c70033c008400cf053d0033c283400cf004b0033c14e400cf07f90033c002400cf0cd70033c334400cf0c4d0033c137c00cf06230033c17d400cf003d0033c1ba400cf08050033c221400cf043f0033c01dc00cf00670042c15ac010b03eb0042c0294010b06410042c2ff4010b093f0042c08c4010b076102d94019e004e006780028019e1a6a006786268019e09c60067826f8019e09c2006784068019e09d2006782738019e09ca006780ac8019e0aa6006781be8019e068a006781f58019e153a006782e08019e0a66006782b98019e174a006783e28019e00ce0085803080216010a0089841a82b1a00ef0009003bc009c00ef075f003bc001400ef0559003bc155c00ef02dd003bc34d400ef0c4d003bc27dc00ef08e7003bc2a8c00ef0055003bc020c00ef0065003bc0c0411e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5e10011c20cc004705530011c072c004703030011c0c2c004706430011c28a4004705fb0011c34d40047030f0011c2fac004706d70011c05ec1a4d002182a2800860a92002182f08008607d200218045800860cf60021818b8008610660021826a800861a6a0021866b80086189a002183218008609c6002182708008609be0021812c800860d3e002186968008617ce002182e180086062a00218160800860576002185e18008605de00218259800861802002182b1800861742002185f58008605a6002180b68008602ea0021837c80086165a00218421800860e12002185868008610ce002181768008605ee002185cb800860a3e0021808d80086126e08528007c0004001f05410007c1514001f) (ReplayFast.packedGroup 2 0x11c1514004705490011c1784004708330011c154c004701cb0011c190c00470a290011c17ec00470d350011c313400470023001bc158c006f05e3001bc0b1c006f0b8f001bc219c006f0025001bc142c006f087105af40096062e0025869a80096189a002583218009602da002580bd8009615fa0025806781ea2004705450011c15240047))))
def a18 : List (Nat × Nat) := [(0,0x63407982ec15c040), (7,0x15503880f305d82b815a05002000bc01c004), (8,0x3fc1e60f0070830417c0ae), (12,0x3b587101e60e106082f015c0ad), (16,0x1974aa81c507f83cc19e0c105d82b40a004f017804401c004), (17,0xcba5540e284041fc0f306081c40dc061028013c05e011), (18,0x1974aa81c50b883cc0fe071030813c092011), (35,0x2e8155038812e08f03cc15a06e017804401c004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88f0009c028c002700630009c01840027061d0009c008c0025006381d68018e0bc6006385178179200c305490030c300400c301cb0030c028c00c305e10030c20cc00c30d350030c190c00c304430030c060400c3013b0030c1d3c00c301bb0030c064c00c306970030c173400c30cc50030c15bc00c3079701aa400561802001582eb800560ab2001582aa800560bc20015841980056189a001585b3800560f2a001583af80056062a0015815d80056056a001582fe800560ac6001581d7800560c26001582218005606020bd68009c0004002705410009c1514002705490009c190c0027054b0009c151c002705830009c1354002705e10009c20cc002700190009c3004002704df0009c138c002704e10009c3134002701510009c2f0c002705d70009c150c0027000f0009c1624002700090009c223c00270013000ac005400c303ad0030c178c00c30a2f02f2400560396001582ab80056098e001582eb800560ab2001582aa800560a72001586268005603020015800a801860bea00618347801860d320061808e8018600aa0061847a80186035208f0800ac155c002b0d35000ac335c002b04f1000ac13b4002b0a0f000ac2e84002b0787000ac07cc002b0805000ac091c002b0a7d000ac0504002b02ed05b94004e0a92001382f08004e10660013869a8004e189a001383218004e106a001382818004e0dde0013800a8004e0026006182b7801860f2e03548007c0004001f05410007c1514001f05490007c1784001f08330007c190c001f054b0007c151c001f05830007c1354001f00090007c34d4001f0c4d0007c138c001f04e10007c137c001f000f0030c00a400c3083f0030c157400c30b670030c140c00c305550030c156400c300050030c054400c300190030c154c00c300a50030c2f0c00c30c010030c223c00c301590030c008c00c306ef0030c224400c302d90030c005400c3056f0030c1db400c307970030c31f400c305e30030c268406a1002380e58008e0bc2002384198008e1a6a002382778008e09d6002382718008e09c20023826f8008e0346002380b68008e0312002383808008e1516002381838008e1a32002383768008e1082002382f18008e093e0aca8007c0004001f05410007c1514001f05490007c1784001f08330007c190c001f054b0007c151c001f05830007c1354001f00090007c34d4001f0c4d0007c138c001f04e10007c0c34001f04df0007c1394001f000f0011c28f4004708350011c155c004705590011c175c004700050011c0544004700190011c068c0047007d0011c05b4004704c70011c2f0c00470c010011c23ac004700210011c2d9c0047057b0011c154c004706370011c0564004709d10011c2a2c105100218002800860aae0021869a8008619ae002182788008609da002183af8008602b600218316800860e5a002185078008605da002185d08008603e602468007c0004001f05410007c1514001f05490007c1784001f08330007c0fa4001f06430007c152c001f05470007c160c001f00090007c34d4001f0c4d0007c138c001f04e10007c137c001f000f0010c0c5c0043067b0010c1574004305610010c28a40043008b0010c0084004705530011c17ec004700230030c2f0c00c30d210030c08dc00c305510030c016400c30c010030c070400c3005d0030c219c00c3056f0030c2f7400c302d30030c195400c300610031c1be400c70afd0031c102c00c700cf0031c032400c70ab30031c04cc01c5006182a2801860a92006182f0801861066006182a980186038200618626801861a6a00618321801861452006182fd801861472006180d18018602520061804d801861566006183d68018605ea00618054801860c3e00618268821da00bb01c1002ec34d400bb0cd7002ec313400bb0b95002ec26ac00bb01290436401660002005982a0801660a8a005982a4801660bc200598419801660c86005982a5801660a8e005982c1801661a42005982a880166046e00598514801660aba005982a9801660bf6005982b0801660cf60059818c80166062e0059826a8016600120059816880166008a0059818780166037a005980258016605ee0059843380166009a0059804d8016605ea005985f3801660b86005983f08016609660059810a80166043a05248026c34d4009b0cd70026c3134009b01a30026c06d410d9004b81688012e19ae004b82728012e09be004b83368012e046e004b82788012e09d6004b826e8012e0faa004b81528012e04de004b82fc8012e1056004b83048012e099e004b85438012e1892004b8110816b2008b06430022c152c008b05470022c0004008b05830022c0b44008b0cd70022c1394008b04df0022c19b4008b02370022c1504008b05450022c1524008b05e10022c20cc008b04d50022c0024008b02dd0022c1384008b04e70022c302c008b05630022c1374008b04d30022c181c008b07690022c304c008b07d50022c2f74008b04f30022c1aa4008b02150022c09cc008b02770022c0954008b07630022c1d9c0d4d002380048008e0002002382a08008e001e002382ae8008e0c86002382a58008e0a8e002382c18008e0a8a002382a48008e0bc2002381f48008e0ac2002380458008e1452002384198008e0042002382a98008e0bf60023801b8008e06320023869a8008e19ae0023826f8008e09ca002380118011618020045801e801161816004582b18011609ba004582698011610ea0045816780116060a004584ca8192a007b0d35001ec071417d50037818b800de1a6a0037866b800de189a00378321800de02da003780bc800de0df20037857e800de10da00378433800de109a00378064800de081600e28011c0c2c004706430011c28a40047055d0011c1514004705490011c1784004708330011c154c004705fb0011c291400470d350011c31340047030d0011c1394004701cb0011c28fc004702f50011c029c00470023001bc28bc006f05e5001bc1834006f0563001bc0e0c006f0beb001bc05b41659) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x61832481372004704d30011c190c00470a3d0011c1514004705490011c178400470a450011c186400470a290011c17ec004700370011c0054004703170011c20cc00470d350011c13b4004707030011c21bc004703050011c21d40047065d0011c2ca400470c010011c178c00470b5f0011c017400470be10433400560a8a001582a4800560bc20015832180056148a0015830c80056038a013e8009c003c002700010009c1504002705450009c1524002705e10009c20cc002706430009c152c002705470009c160c002704d50009c002400270c4d0009c138c002704e10009c137c002705550009c1564002705d70009c0544002700190009c2f0c00270c010009c0054002705530009c02940027) (ReplayFast.packedGroup 2 0x186001200618000801860a82006182ae801860c860061851e80186116e006182a2801860a92006182f080186148a0061830c801861452006182fd80186006e0061818c801861066006182a5801860a8e006182c18018619ae0061826f8018609ca0061800a80186075a0061801180186062a006180df801860c96))))
def a19 : List (Nat × Nat) := [(7,0x2aa03cc1760ae056814008002f), (9,0x2aa07101e60bb05702b40a0040), (10,0x32e87142e00f303f81e40e204f), (16,0x71025c0f305f02e015a071027810005e00e), (17,0x65d2aa07141f20f306082000fe071028013c02200e), (27,0x32e955038a17107981b80bc050027804401c004), (30,0x65d0e285c01e607f03c81c409e02f), (34,0x3cc1e20e106783141760ae05681e009e040), (37,0x7c03cc1e20e1067832018a0c105e02b409e040), (38,0xaa817f07981b80bc04f0268114022004), (44,0x2aa07141fc0f307883841760ae05681b8080004), (46,0xaa80f303f81f40dc06102f014009e04d022804401c004), (48,0xaa81c507982ec15c07f038814008002e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e1002fc143c0e51005983af801660aae0059866b8016609e2005982768016609d200598271801660086005985d08016604460059812380166095e005982548016604f20059831c81672009300450024c155c009304c70024c175c009304d50024c335c009304f10024c13bc009304ed0024c082c009306230024c16c40093075f0024c010c00930ba10024c17c4009302230024c094c009302470024c07fc009304af0024c12a40093063904ae401160aae00458263801160bae0045826a8011600120045816e8011619ae004582788011609de00458272801161662004583b2801160b6600458699801160c46004582d8801160ebe004580218011600ca004582f880116187a004580fe8094a004305570010c131c004304d50010c335c00430c4d0010c139400430b1b0010c34c40043076f0010c1a74004300d30010c0284004305db0010c1d940043020102d94004e0bae001382ab8004e19ae001385b38004e0ebe001383168004e186a00138009800861636002184c8800860422002181058008604760c3c8009c300400270b670009c1d7c002705d70009c1564002705550009c1784002708330009c3134002707950009c17f4002703150009c0aec002702b50009c184c002705630009c1544002703010009c110c17ad000f80008003e0a82000f82a28003e0a92000f82f08003e1066000f83218003e0a96000f82a38003e0b06000f826a8003e0012000f86268003e0026000f82aa8003e0ab2000f82eb8003e02a2000f800c8003e1802000f8007800860aa6002185b3800860f2a002183af80086062a0021815d80086056a002182fe800860ac6002182a8800860c26002182218008606020bd68007c0004001f05410007c1514001f05490007c190c001f054b0007c151c001f05830007c1354001f05e10007c20cc001f00130007c0064001f0c010007c137c001f04e30007c1384001f0c4d0007c0544001f0bc30007c155c001f04c70007c175c001f05590007c1554001f05430007c003c004300f50010c14e4004305890010c333c00430ba50010c14cc004309310010c002400430cd70010c14fc0043053b0010c13a4004304e70010c0c4c004301590010c072c004300a50010c1b64004300210022c15ec008b00450024c009c00930a990024c283c00930ba10024c1e1c00930c870024c220c009309a10024c25d4009300750294401160396004580ac80116000a004582eb801160aae004582aa801160a6600458321801160a96004582a3801160a860045829f801160a76004584988011615360045826a8011605ba0045866b80116189a004580228012606020049808e8012600860049854c80126174200498024801660f0e005982bb8016613ee0c868022c0564008b00050022c1564008b05550022c34d4008b030d0022c1394008b090d0022c00a4008b08eb0022c2dac008b08290022c06e415150029869a800a6035e002980ba800a615160d188010c072c004300290010c0084008b01190022c05d4008b012f06a14004e0c86001382a58004e0a8e001382a18004e0002001382a08004e0a8a001382a48004e001e0013807a8004e0a72001382c48004e199e001385d28004e0a66001382f08004e1066001384988004e0b060013826a8004e00120013869a8004e189a0013829f8004e0a76001382788004e09de001382718004e09c20013826f8004e06320013833d8004e0aba001382b08004e148a001385148004e0052001386288004e0026004582a9801160bf60045802c8011600be004585e1801161a42004582a880116008a00618603801860352006180d7801860dfa006181778018604a2006181268018604ae006181728018612e60a988022c0004008b05410022c1514008b05490022c1784008b08330022c190c008b054b0022c151c008b05830022c3484008b05510022c0704008b01bd0022c01141801005f82f08017e18a2005f80148017e19ae005f81868017e09ca005f851f8017e182e005f80e58300200b30001002cc150400b30545002cc152400b305e1002cc20cc00b300f5002cc14e400b30013002cc154c00b3067b002cc190c00b3054b002cc151c00b30543002cc162400b30ccf002cc2e9400b30533002cc24c400b30583002cc135400b3053f002cc14ec00b302f5002cc029c00b300a9002cc162c00b30a99002cc34f40c19001383218004e0002001382a08004e148a001382a28004e0a92001382f08004e0a96001382a38004e0a86001382c48004e0aba001386288004e0012001380148004e0ac20013833d8004e1066001382c18004e09aa0013869a8004e09e2001382768004e09c6001382708004e09be0013812c8004e1a5a001383ca8004e0b86001385e18004e062a0013815d8004e05de001382b18004e17d6001380ba8004e0dfa001383848004e05da0013802f8004e0b160013826380912001f00010007c1504001f05450007c1524001f05e10007c20cc001f06430007c152c001f05470007c160c001f00090007c138c001f04e10007c137c001f000f0009c004c00b3055d002cc158400b30a45002cc28a400b30a3d002cc22dc00b300590030c0ec400c302590030c34b400c307950030c2f0c00c300110030c0c5400c302bb0030c32ec00c30c010030c158c00c3013f0030c00dc00c301150030c045c00c307ff02bf40166001200598009801660aba00598000801660a820059832180166147a0059845b8016614520059852280166062e005982a5801660a8e005982a180166001e005982c4801660a72005982a2801660a92005982f0801661066005982c18016609aa0059869a80166189a00598189801660c32005982fd8016600c2005981d5801661a420059811b8016600b2006381d78018e1802006380e08018e00ba006384338018e00c6006782b18019e0202006785598019e036e006780948019e03220067804d8019e15ea006784358019e12aa0067817a8019e00aa03a28031c157400c704d30031c0b3400c70ce50031c0bd404c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x119002fc1e9c00bf08e1002fc037c00bf01b7002fc06e400bf0105002fc084400bf0d4301a5401260c86004982a5801260a8e00498000801260b06004980078012600120049826a801260a82004982a2801260a92004980098012609ce00498274801260bc20049841980126189a004980528012600420049836c80126008a004982a98012609be004982718012609c2004985e1801261802004980e580126111e004982ab80126098e004982eb801260aaa004980248017e1496005f81638017e0bc6005f80c08017e00be0061806f8018600b20622802fc175c00bf0559002fc155c00bf0cd7002fc313400bf04ef002fc0c0400bf05b1002fc1e1c00bf0c29002fc303c00bf0bd3002fc041400bf) (ReplayFast.packedGroup 2 0xbf0555002fc000400bf0541002fc151400bf0549002fc178400bf0833002fc154c00bf0181002fc300400bf01cb002fc156400bf00a3002fc313400bf00a5002fc190c00bf054b002fc151c00bf0583002fc155c00bf04c7002fc175c00bf04d5002fc138c00bf04e1002fc18b400bf057b002fc191400bf))))
def a20 : List (Nat × Nat) := [(7,0x1e60bb05702b40a0040), (9,0xd5e1c407f83cc1820bc05702b0080011), (16,0x3b587101fa0f307883041760ac), (20,0x38184bc1e608003f81c40dc05e02800f8076037), (34,0x3880fe07983b81c00c105d82b81580a8), (36,0xe203cc1c00bb05702740a0040), (44,0x3880f3077037819e0be05e02ec1700a9), (47,0x3880fe079838019c0bb05701e40e2040)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x410024c03d400930ba50024c14e4009305330024c16240093058b0024c2a64009309290024c020c0093007d0024c2c0c00930a670024c29d4009305770024c0b940093080b0024c15bc00930a6502bc401060a8a004182a4801060bc20041832180106148a0041830c80106147a0041845b8010614520041869a80106189a004180248010600a60041803e801060082006181d18018606d6006184f18018618a6006184c480186080606548020c1784008306190020c22dc008300410030c01c406d10049869a80126189a004983218012615ee0049853a8219a008305fb0020c3494008309890020c01040ca90045826a8011600f200458004801160c86004582a5801160a8e004582a1801160a7e004581c8801160b0e0045863c8011606ce0045804780e4a002f0013000bc1584002f0643000bc0004002f0541000bc1514002f0009000bc152c002f0547000bc160c002f000f000bc1574002f0a3d000bc22dc002f04d5000bc177c002f02f5000bc0964002f0549000bc1784002f0833000bc0114002f0551000bc005c0093056f0024c09fc009308670024c0bdc00930a450024c154c009306190024c09540093067b0024c01e4009302dd0024c34d400930cd70024c138c009304e10024c139c009304df0024c1394009300490030c158c00c304d30030c181c00c308750030c0b3c00c307630030c0c1400c3005f0030c05b400c309950030c2f0c00c307690030c1d9400c307670030c1aa400c305b30030c1d8400c3021d0030c0a3400c3079f0030c098c00c3026d0030c09c400c302750030c0aac00c306a70030c216400c305ed05d04017e0c86005f82a58017e0a8e005f82a18017e0a7e005f829d8017e0bc2005f84988017e1536005f86678017e1a6a005f86268017e15ee005f841e8017e0aee0ba48024c1514009305490024c1784009308330024c154c00930d350024c3134009306430024c152c009305470024c150c009301bd0024c026c009301a30024c06ec00930af70024c2554009300f50024c162c0a71001783218005e1452001782a28005e0a92001782f08005e1066001782a98005e0bf6001785228005e0c320017851e8005e06320017818b8005e19ae0017826f8005e09ca0017817c8005e002e0049826e801260136004980de8302a008b03030022c0004008b05410022c190c008b00130022c28a4008b055d0022c1514008b05490022c1784008b08330022c152c008b05470022c160c008b000f0022c1354008b05610022c177c008b02590022c154c008b05fb0022c2914008b06190022c0954008b02f50022c0024008b0a3d0022c22dc008b067b0022c01e4008b03190022c333c008b0d350022c335c008b0c4d0022c0c34008b04df0022c1394008b03110022c34ac008b06410022c17fc008b0bfd0022c0b2c008b069d0022c19b4008b03070022c1374008b056f0022c0bfc008b0c0b0022c0114009304cf0024c08ec00930c490024c0a840093029f0024c1ab4009306310024c09cc009302eb0024c1ad4009302d50024c1bec009300730024c012400bf099b002fc0d5400bf0b0501ab401261a5e03668022c0024008b000f0022c004c008b03170022c1574008b00010022c1504008b06430022c28f4008b08b70022c1514008b05490022c1784008b0a450022c20cc008b054b0022c151c008b05830022c1354008b05610022c177c008b02590022c154c008b06190022c28a4008b05fb0022c005c008b02550022c0bd4008b067b0022c01e4008b03190022c333c008b05430022c14fc008b00450024c0604009304f70024c012400bf0391002fc161c00bf0c79002fc023c06cd0049845b801261a6a0049862680126061a0049858c801260036004980398012600fa0049806c801260e2a0049835c8012612520049824b8012601aa004981c080126169208448022c0024008b0d350022c0e4c008b03a30022c0e0c008b03570022c1164008b04230022c217c008b001b00864005e1a6a001786268005e0346001780268005e16320c788009c003c002700010009c1504002705450009c1524002705e10009c20cc002706430009c152c002705470009c160c002704d50009c002400270c4d0009c004c002f00a5000bc0084002f00170022c1904008b05ff02f94005e09ce001780048005e0c86001782a58005e0a8e001780008005e0b060017826a8005e0a82001782a28005e0a92001780078005e0026001782748005e0bc2001784198005e189a001780528005e00420017836c8005e09be001782718005e09c2001785e18005e0aa6001784478005e0aae001782638005e0bae001782ac8005e0aaa0017869a8005e19ae001782788005e09de001782758005e09ca001786008005e0396001780228005e0092001782f48005e0bc6001780c08005e00be0017802c8005e0602001782d88005e0f0e0017854b8005e04a6001781778005e002e006185e98018605c2006180f8801860b5a006182838018605d600618014801860696006181a48018602b2006184eb8018611d2006184db827e2005301050014c143c0e51001782788005e09de001783218005e0a96001782a38005e0002001782c18005e09aa001782eb8005e19ae001780048005e0a82001782a28005e0a92001780078005e0026001782ab8005e098e001782738005e09d2001782f08005e1066001786268005e014a001780108005e0db2001780228005e09be001782718005e09c2001785e18005e0aa6001784478005e0092001782f48005e0bc60017802f8005e00b2001782d88005e0f0e0017854b8005e04a6001781778005e17420017816b8005e0602001782aa8005e0886001786008005e0396001782ac8005e1a6a001782a18005e09da001782758005e0422001786998005e040a001782838005e048e001781758005e05da001780148005e0b12001781c88005e0696001781aa8005e0a72001780828005e002e0061820a8018601ea0061843c8018610d206f68014c028c005301590014c00a416c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf80078004e0026001782ae8005e16ce001780528005e002e001986008006601f2001985e1800661a420020800bc24cc002f0019000bc1904002f05ff000bc02840be5001383218004e01da001385208004e0bae00808007c190c001f054b0007c151c001f05430007c14fc001f053b0007c0004001f05410007c1514001f05490007c1784001f09310007c2a6c001f08330007c333c001f05830007c1354001f00090007c34d4001f0c4d0007c0c34001f000f0009c004c002f0317000bc0c64002f067b000bc1574002f0561000bc2914002f0a29000bc28f4002f0079000bc177c002f08b7000bc0bd4002f0255000bc0964002f0553000bc1864002f05fb000bc0114002f00170020c30040083) (ReplayFast.packedGroup 2 0x2705e10009c20cc002703030009c31340027069d0009c01ec002702ff0009c158c002701810009c33c4002706970009c330c0e4d000f80048003e189a000f83218003e0a96000f82a38003e09c6000f82708003e09be000f80008003e0a82000f82c18003e0a8a000f826a8003e0a92000f82f08003e1066))))
def a21 : List (Nat × Nat) := [(7,0x7982ec15c040), (9,0xd5e17e0bc05801fa0f307883001760b704001fc0c203e01d80e006e011), (20,0x8003c81d80c205e0280080032016), (47,0xd5e11007982600a004f02480b402200e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaaf0010c0c1c004308050010c1bb4004307870010c0c5400430ba10010c14bc0043075b0010c1c9c004302d70010c334c004300f10010c0074004300fb0010c2024004300b50010c08d400430adf04b54006e0032001b84198006e0a7a001b829c8006e0ff2001b82ab8006e189a001b82aa8006e15b6001b82fa8006e158a001b81818006e02aa001b80988006e0176001b805b8006e0166001b821e8006e0cde001b83eb8006e0ab2001b869a8006e19ae001b82778006e09d6001b833a8006e1942001b85078006e062a001b84428006e100a001b85d08006e0eb6001b83938006e11a6001b847b8006e05a6001b80788006e05fa001b832a8006e1012001b86698006e15be001b80828006e16b6001b854f8006e1546001b846f8006e05be07b88006c14f4001b05390006c1fe4001b01550006c02ec001b00b90006c1554001b043d0006c1f5c001b05590006c34d4001b0c4d0006c21f4001b08070006c203c001b07450006c1ae4001b000d000e400660ff20019829e8006602aa001980d980066031e001980988006601760019805b800660aaa0019821e800660cde001983eb800660ab2001982ab800661a6a0019862680066061a00198272800660ac6001982a9800660392001980c08006615b2001984e880066138e00198393800660d2e0019811a8006616b6001984148006612120019850c80066100a0019821b800661942080e8009c01140027053d0009c14e4002707f90009c003c002701550009c02e4002705590009c155c002705550009c002400270d350009c3134002704ef0009c13ac002705e10009c004c00330833000cc2b0c00330019000dc16bc00370301000dc2b6c003705f5000dc00fc00370021000dc1544003702b1000dc19d40037077f000dc1bb40037087d000dc201c003703c3000dc0c1c0037001b035c400860bc200218419800860a720021807a8008602aa0021805d80086016e002183eb800860ab2002182ab800860aaa0021869a8008603ae002186768008619d600218402800860ac60021859580086191200218182829c200330013000cc2b0c003305e1000cc20cc00330539000cc0c0c0033000f000cc055400330177000cc02ec0033066f000cc1f5c00330557000cc155400330009000cc34d400330cd7000cc3134003304f1000cc13bc003304ed000cc13ac003304e3000cc1384003304df000cc2f0c00330795000cc000c003300f9000cc077c003300190010c1544004306df0010c1334004300210013c0c04004f06690013c0c24004f07010013c1c0c004f0b5f0013c0c14004f01370013c229c004f04890013c26a4004f06cd0013c2014004f05290013c2464004f02ef0013c0a2c004f0a250013c009c009302530024c1d84009301f702fa401160606004580078011602aa004580bb8011602620045805e801160cde004583eb801160ab2004582ab801160aaa00458004801161a6a00458626801160c86004582768011609d6004582718011609c20045826f801160a82004582a2801160a92004582bd801160bc20045841980116002600458561801160d3e0045818a801160082004585e18011601f20045800c801160aa20045836f80116099a004580108011606020045833480116061200458380801160e06004585af80116060a00458244801160d9a004583308011605fa0045839280116020e00458085801160ffe057e8020c0c54008305410020c1514008305490020c1784008308330020c16bc00830add0020c0ac4008303010020c158c0083015302a84000e062a000385618000e0bc2000384198000e0606000380078000e02aa000380bb8000e0176000380588000e0cde000383eb8000e0ab2000382ab8000e0aaa000380048000e1a6a000386268000e09da000382758000e09c6000382708000e09be000385e18000e01f20003800c8000e0aa20003836f8000e099a000380108000e0602000383348000e0612000383808000e0e06000380a48000e16be000381828000e07220003863c8000e114e000382448000e0d9a000384d48000e00da000382948000e12320003817e8000e05160003841f8000e069200038001826b2004305e10010c20cc004305510010c03e4004301550010c05dc004301310010c02f40043066f0010c1f5c004305570010c34d400430c4d0010c138c004304e10010c137c00430acd0010c1d6c004307290010c041c004302fd0010c1ffc0043051d0010c15fc004303050010c1a2c004309950010c31ec0043048b05af4006600120019807c80066062a00198561800660bc200198419800660606001980078006602aa001980bb8006602620019805f800660ab200198225800660aaa0019821e800660cde001983eb800661a6a0019862680066061a0019827280066055e001982b180066002e00198566800660eb6001983948006605fe00198590800660ca2001982388006608de00198183800660a2e0019848f8006618f60019824a80066090e0019809d820a2002f05e1000bc0c0c002f0d35000bc3134002f04e9000bc139c002f04e5000bc0c04002f0669000bc0c24002f0a8b000bc1c04002f0501000bc0c1c002f0135000bc1944002f09f9000bc0bfc002f0493000bc1244002f0725000bc145c002f00fb000bc11d41641001382f08004e1066001380078004e02aa001380d98004e031e001380bb8004e0262001382ac8004e0896001382aa8004e087a001383378004e0fae001382ab8004e00120013869a8004e189a001382778004e09da001382718004e09c20013826f8004e0aa6001380528004e039e001380098005e17860017807c8005e002e001985ed8006619e200198380800660e06001982b180066060e0019818280066099a0ac8800bc0024002f00f9000bc0c0c002f000f000bc0554002f0177000bc04c4002f066f000bc1f5c002f0557000bc34d4002f0c4d000bc13bc002f04eb000bc1d6c002f0729000bc0bfc002f02fd000bc1944002f07eb000bc1474002f0307000bc0c1418f5) (ReplayFast.packedGroup 1 0x33003f000cc006400370833000dc0fc40037001b0010c21f4004308070010c0034004307450010c26640043))
def a22 : List (Nat × Nat) := [(1,0xd5e1c408083fc1e60f005d82b8158061), (6,0x6340e203cc15c0ac0360104024011), (9,0x35787101e60bc05d82b80c204e), (11,0xd5e1700b004e81fe0fd07982f817608003c81c40c205f02800f807803b), (12,0xd5c6342fc1740b501c40b0050425c12c07e83e81f00f407983c41c00cf06002f81780bb05b82b813e08403081780b804101f00f007603701800bc040011), (32,0x31a84041fe0f307883801800be01f00ec06e011), (34,0x31a87101e60bc05d82b80c204e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1705 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1705 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1705 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1705 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1705 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1705 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1705 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1705 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1705 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1705 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1705 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1705 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1705 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1705 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1705 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1705 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1705 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1705 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1705 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1705 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1705 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1705 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1705 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1705 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1705 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1705 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1705 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1705 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1705 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1705 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1705 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1705 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1705 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1705 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1705 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1705 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1705 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1705 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1705 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1705 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1705 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1705 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1705 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1705 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1705 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1705 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1705 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1705 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1705 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1705 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1705 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1705 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1705 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1705 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1705 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1705 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1705 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1705 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1705 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1705 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1705 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1705 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1705 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1705 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1705 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1705 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1705 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1705 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1705 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1705 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1705 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1705 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1705 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1705 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1705 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1705 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1705 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1705 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1705 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1705 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1705 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1705 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1705 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1705 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1705 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1705 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1705 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1705 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1705 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1705 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1705 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1705 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1705 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1705 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1705 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1705 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1705 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1705 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1705 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1705 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1705 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1705 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1705 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1705 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1705 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1705 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1705 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1705 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1705 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1705 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1705 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1705 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1705 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1705 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1705 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1705 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1705 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1705 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1705 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1705 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1705 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1705 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1705 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1705 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1705 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1705 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1705 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1705 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1705 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1705 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1705 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1705 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1705 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1705 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1705 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1705 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1705 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1705 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1705 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1705 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1705 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1705 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1705 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 2, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1705 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9154) : outRef i%2≠0 → outRef i/2<1705 ∧ newAt (outRef i/2)=i := by
  by_cases he0_72 : i<4608
  · by_cases he0_36 : i<2304
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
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
        · by_cases he27_31 : i<1984
          · by_cases he27_29 : i<1856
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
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
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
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
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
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
        · by_cases he45_49 : i<3136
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
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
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
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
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
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_67 : i<4288
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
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
  · by_cases he72_108 : i<6912
    · by_cases he72_90 : i<5760
      · by_cases he72_81 : i<5184
        · by_cases he72_76 : i<4864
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
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
        · by_cases he81_85 : i<5440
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
      · by_cases he90_99 : i<6336
        · by_cases he90_94 : i<6016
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
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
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
        · by_cases he99_103 : i<6592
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
    · by_cases he108_126 : i<8064
      · by_cases he108_117 : i<7488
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
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
      · by_cases he126_135 : i<8640
        · by_cases he126_130 : i<8320
          · by_cases he126_128 : i<8192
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
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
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
        · by_cases he135_139 : i<8896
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9154 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9154 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9154 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9154 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9154 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9154 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9154 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9154 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9154 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9154 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9154 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9154 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9154 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9154 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9154 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9154 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9154 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9154 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9154 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9154 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9154 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9154 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9154 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9154 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9154 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9154 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 41, newAt (1664+i.val)<9154 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1705) : newAt i<9154 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
