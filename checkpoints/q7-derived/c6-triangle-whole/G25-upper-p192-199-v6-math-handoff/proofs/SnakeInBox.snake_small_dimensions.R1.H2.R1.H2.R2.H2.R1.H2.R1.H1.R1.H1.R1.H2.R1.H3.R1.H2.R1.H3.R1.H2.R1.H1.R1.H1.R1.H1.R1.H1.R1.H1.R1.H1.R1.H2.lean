import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xa664ed83b6d77a4f78e6139c53cc4f4cc5d4978c57a71a9972704a164388a0ea716996436107c495438449443820e0524ea70e994437821108350d1a69699315ea9910bc897d0bb41fe07f44190b4c57d077c34b15b056215841db07683460d1434410a842504d43360cd42e10b801c9 else (if page < 2 then 0x6d71c2ca8daa34a6293f84fd140c4fd540e4c752146736a24a8329f3a675afd6d94e943aace966af1aba6884be02fc59c5670486821ac871219c86aa82e99c155455c15605936afdaac6a8daa265c843f10f994c652594810f03000bfd93a654594ba8029faa7c29e6a7669c8a6ee9ab else 0x6599eb6a13e84e64719256465927649272d9cfe3f25cf57425ce97459d01580586561c585961f97d266897360e7819e5f57cfdf3c8d424378cee0e08b46405901e406812a30d7c95f247c8a3007c860e17965e5880860207f3de4da8429a1a83e9a05ca971b5ca6a0ea73a99f5815609)) else (if page < 4 then 0xa51283aa51697aa5fa9359eee7c79f2692c9d5a701a38e6809a4a8cc9a268c7a5568caa5a660e9856896985e89993b24e993ce4eba3664889246485925e494921a3d8a22e8baa21a8d0a2268b18541a6e69a5ae7a15206f81ba8a281ae89fa125f457d0a86ba1a995e7ae9968a165eb8 else (if page < 5 then 0x32e0cb6323cc7531a8c682944a2d23788dd23486a31a4c69218bc61d17e85f7175c5d51751891a11593873a1cdd730dcbf7285c9d7225c59712dc4370e5c2d7051be86e89b8d6dc1b3f6c39a2c674581b5e4932d499522443c00013ac8c652fd8a1e2654597110c38f0c14220062a839 else 0x244090f5e013105b8566f56b899442317912639086549952441f817241e817141e0fdf3f7815523f88cc22fc3760d2433b0ce012c05bc152a9eea78a9adca46f11a3b67fd9fe669597f4e493914e413834e093804df92c84b192bd4a9527a49d117a44d51313fc8e203670d113408d01))) else (if page < 9 then (if page < 7 then 0xa54e954a5429278c668fea181e3791f246591ee79391be66b8eb23c298023b797de71f8aea2dc95b27839c21ea49591ea29581ea1957a2d279f22cb81a20528089f107c2db3c7031c99723dc8d7231264498dc414989c3d43b90ec421d957701101a318cc626df19e3286c991653c916 else (if page < 8 then 0x56753964b3918c5b50e246f69b1a6a68d172bfdc237005c00683dc3b01a81a166cdcb072f280f6a0e7905b5e71d5699ce77362a77a9aaa69a9a2a66a996a64a98ea62a986a60a97ea5d00fa09b307a8c9a260ef42698e3ba21c9a83dcd0aa5f25164a3fe901a56256995ae865a55a56a else 0x6d868ab84328e59ba04047e99f679bb6801a00e10982be0ab7de9ebd0a700a25be6a755da4153413162119480ab9c4174659904f39a18511488261168998066fbea6e78fcd186f1a57d00e06b708e01a01a35bf02770fca4ae17cca9b12ab9bb1ff9a4248a43f6401222e80260090968)) else (if page < 11 then (if page < 10 then 0x2684eed530ceb41ca9758286564e99963e8592c9363db01e791d5eef842d7745da9a40143804b3dc4f7b0fc42aa0a9d65359897c45f184a9131049e1414521093c22c0e7027809c5e9984360858be68e409f6177820e81385e1ec8790df837e3658095620c6a10a62386260ca9f8a32c else 0x1e69be97a55b146ac42396d904e142a44c55f2233e1bd82e37b0db154d152cf463539766d1a9b6841a114b4118e6a71bd95b5959f4e619b54471ba90a543891c70e3e6c4db485db13777afd19264ba683429d09705416450e681c39b4268496056613c99210555e45e7dca78ba3d5af1) else (if page < 12 then 0x96102d0a9bd02624689d15d8423f5db90e50b2d25f1a98fc46f602cd6ad075e7a4db200b319986665773245de867a0211711707b51c2c1a4232c04d6e4aa731dfc0a50ed03b65635bed1e4091f032479f0220031028db0f116a0cc409435907c10ab050891907baa765ed5a5b4190eb6 else 0x4e750a113643ef1d752ef1e187d81f31ba40d6c22640e9039278024a5c6130312f25f83a84d043a7a2df99b634073545e48cf45fc172ca652998d1231fca4a8e9d3934e528c640a451e13d532c0a2d1dc016835d06684db11d11ff053835c4c3d30e75a470825d41442d641312dbdbee)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x6c48afa6830e2534644be3f70fdd3645cfa9555c94824e0cb09f847d3d90e928cbc49421fa9056fc687a975dc1521f695c06357fd7b057ff5950f1c46c5aa86d08bf02d194071424976704290312080b03d34f4b2e4580038e0ea403d1bf3139cb8e0a5102e1ff08034c1071b0c4429d else (if page < 15 then 0x58f10eb090024d093051aa3da62442349e46e94edc3b8e08913ed06714a53e0575426d3bcd7991e0e7cf9baa7af1c181f66fa870c0244eb89d487b4821d57b12a295a843c463021410e4fc81780cf4f6b938280e78cca464fcc8e13d9414f2894a425fc8d131a9ca2738892cb384cb01 else 0x6304beea2ddab04c6648b62a98a91f155f672e23425e14daf6efa48e0144074147c7ae3e6054d066165c3941d1f47749b39761f842e787b87cc205582862a54f3cf40a408c85018918a6f1d13a38840604b30a4b32112804e10cfd6b65a7a758a7367ec9ffe22f5cf28b99f7512ad6cc)) else (if page < 17 then 0x4f89a991dad13c71adcae14c5edb3d1cecd3d990af7bce0b65e2ea6d6eb294f08556df031059c5c1c47113e84c801407641c14b7e24ec45503b476191f4bc11bc142a151c2bb1f28e7657055be4f127fb39053bd74dce4a2fd666a1dc95f257c036d40f60a5778085b346c3ab256036c else (if page < 18 then 0x9745f5371768df722dc8aa5368d493be90793a28efa53015156b152ba9e4f2a918a7e095420b083bc7691d9e72795c9b7f59254fb5d79bf25e50b9039c085d11ee3da5c8cb6b778d7f004307ee8429d1e31e9a63647c27c3a10a186d287ff55fcbce91646fa824633991fa7d11de62c4 else 0x7dae08b9e9a80432207fa0d62a5b1aac4fc4494bf4a968cc001b0e80002835e593410f111a677505a11c8469d3902a9d388d256bc0e506a430684ba682dde8a5edde47849e1171a5d0473d1dc4973889069ce3438e2636a38aa36769aa9776fb20c8a5e64488cf28f397c9dd3a34e58a))) else (if page < 22 then (if page < 20 then 0x5ad4c80562d6a7912e67433ee4305651108117a35e21e953f44245b413a164c5961be23a98e9112342cf088448005047a202ba434597d1db9c0c7166c9971940906a52460b6a7c644aa6d361511f55bcd2d2cf949c960453d38ef21205ab63a682340c2831938e5a92499d0ef9b5de30 else (if page < 21 then 0x66e80c268c17ed2bf48ca69f4459345820868ddd5f03391cc68ccafc1bf8c8655d49e674fe57028da87c7b020889ce17db29907913c68b8674820177df243d6d188a6724c6ac1ab46af2335bcb6d044066e854045e19d5e9b867282df17551180a22846c50f84b57937705cd001bc456 else 0x40f974342c11d47f851979b7c35f01547971e623b093b5bc2213c72e1b2c4201df878e1e29d3619242b93e14f822618f496c106ee69b19a0667c4f462a15ff0c1a6c91ad566377d9d02863c4720328ec71e307090c68af71a523dea565bd64239caf6f5c8278ce8c3759951fe0ad8721)) else (if page < 24 then (if page < 23 then 0x7244c152de0c384ea9cd32f6ce5a057d7e13da23f43a6142c9c7a72468c4e2f300d80160097d92aedd4150f8b922264e9093704b53a64e8f3e8545a4ee92d446dc0977cba2b375c5e838ce217b58554fe62712d3627c5ba8040c357c6887763010b15b8286758789c844840c676bdf5c else 0x3c2064d535570a43dc7de1fd07c226f9cb71fc50030640f0b43f91265ee4972075c391645523c48d8ba051aa0bc9b55f6d9ca8f977561d5a5875f6a629d41e4ea576d69c1422a3d0a002e5d6317885dd133e803c1390cd738b849c50f24d19c8dbca3d54f5402188982e00ff74fc4066) else (if page < 25 then 0x50d0e65787de041d98fc65642794695558e5fc679667c452d5a244ec5e61538044266c5fb95860281e1e665a5b966408765ab064604517fa3e06a5ca978bbf3c25e8d02d064b78824d6935488a20307d1022808f388e7f7731808e403405b1fc07ef1dcd70b47347dd3df8671847639b else 0x2a7c1e0482e1fd8811518246420247c1204860f191c60e18952e21e087d4919e4631f900d020b47e21e107c01efc8011e947f91dd00c30315dd735f1035)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6072a9e604c7737726a9e113446caa7883259ed46f2ee044f37c2a9e1c4c03b5ffc82eaa7a47e20f47dd92622e100004954b8cb6d7e6082f034580120244a61efd3b91ebc7218bfa3751978f441f045d70c718ca15e85d412906fc1ce07ec220cf89116c4a26381e3951d046221442ed else (if page < 2 then 0xaa7aa9eaa780d28d8c499034c78c11f07a520c2a9eaa7aa9eaa7aa9eaa7944013dea9eaa7aa9e11f8774aa7aa9eaa7aa9e1e98778aa7aa9e20aaa9eaa7aa9eaa7aa9eaa7aa9e6002a9e031ea9e522ea9eaa7aa9eaa7aa9eaa78bba6046a9e0dbea9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa78834aa7aa9eaa7aa9eaa7aa9eaa7aa9e20a6a9e57880d4aa7aa9eaa7aa9e1278a63aa79a6baa788a0aa7887f5bd82c6aa7aa9eaa7a0c4204ea9eaa7aa9eaa7aa9e8d7aa9eaa79e20aa7aa9e0b4ddd966b58ceaa78496aa7aa9eaa7aa9e128c49884f2a9eaa7aa9e1e86a9e)) else (if page < 4 then 0xaa7aa9eaa7aa9ea3faa9eaa7aa9eaa7aa9eaa7aa9eaa78545aa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa78842aa7aa9eaa793c01eaea9eaa7946daa7aa9eaa7aa9eaa7aa9eaa78642aa7aa9eaa7aa9eaa7aa9eaa7a518aa7aa9eaa791f49236a9eaa7aa9eaa7aa9e else (if page < 5 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7847baa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa78e4d922ea9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa79638aa78833aa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa787332058810aa78822aa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e))) else (if page < 9 then (if page < 7 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa79eb7aa78710aa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else (if page < 8 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e11fea9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e1e0aa9eaa7880faa7aa9eaa7aa9eaa7aa9e)) else (if page < 11 then (if page < 10 then 0xaa7aa9eaa7aa9eaa7aa9eaa7857baa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e5dcea9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e) else (if page < 12 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else (if page < 15 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e)) else (if page < 17 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else (if page < 18 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e))) else (if page < 22 then (if page < 20 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else (if page < 21 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e)) else (if page < 24 then (if page < 23 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e) else (if page < 25 then 0xaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e else 0x2a9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9eaa7aa9e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x141088d0010004101f00f007003001050018008002080f007003001060810407e03dfe04101f80be080fc05e01f8203f01b807e080fc06e02f8203f01d80beec0f603b00ddd81ec07602bbb01d80ac0373708fcdc2233605b00f8070037019009802d6e07701b805edc0ee037013db80dc04e01797847e5e111de02f015809f680b4056025d603b01780afb01780ac017ac07602d015f602d015802ef01680ac017d80bc05a02b94847e52111ce037017809f7017809c00f780a404e007dc05e029013c7c2331f088df00f806c01f19088d900c805c0136403201700ae402e015004ee01900b801fe01900b801e8804401e00d8803c01a0099e02f00f803ef00f803c00f7807c01e00b9e02f008803e7807c02200fbc03e011007de011007801fe011007801e7804401e00bbc02200f005fc02200f005d1026804401b3405a011006da01100680166804401a00bb402200d005c900c804401348064022009c8044012007,0xb1d0b070aa30a3f0a1009e209b409860958092a08fb08cc089d08870871080d07de07af0780076a0754072606f806ca069d066f0642061505e805d205bc058e05610534050704f104db04ad04970469043b040f03e203b60388035c032e030102d402a60278024b021e01f201c40197016b013d010f00e200b400870059002c0000) else (if page < 2 then (0xfe07903b815ff81e40ee067b785b6de169b78437f81bc09e02fde06702780bff81bc0ce02fde06b02780bff81bc0d602ffa06d02680b7c81a4092029f20690338126c214fb08506c212fb084470817c0b2051c205f02e8166f815c09e01ffe06102f807f0817c09e01ffe06102f813f0817c0b604ffa06102e8137c8164092019f206102c8067c81840b2049f205902a812708144092011c205102680470814409e011a204f02480468813c09a011a785069e111a703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf02f813c01f9e06f02f813f3c0de051027e7817c0a204fde05f028813f7814409e047da04d0228036e813408a00dda05d02681176814409a045ba05102681166812c08a00dd20490228026c812408a009d20490238117140ca055022e2815409a045a084ee82137a084be8212da084a68211fa0847682119,0xa900a620a340a1e0a0809f209c409960968093a090c08de08b00882086c08560840082a07fc07ce07a007720744071606e806ba068c065e0630060205d405a60578054a051c050604f0048c042803c4039503660337030802da02ac027e0250022201f401c60198016a013c010e00df00b0009a0084006e00580042002c00160000) else (0x1aa0c90628117341920c5042f283341920c5d5066832418b0106082840830106082c4083820b10508106020c105c81070417e0b1020ff82fc1760b7ff06082fc16ff40be05e02ec1640aa04d7d82ec13603bfb05d82ac077760ab04d80efec17e0bb01dff83dc17e0b7f605f02e016e0b204b00dbdc16e09701bfb82dc14e037b7053825c06fee0b905b80dfc41820b1054f883041620adf105882b4153620ad0558237ac1760ab045f883a41620a9e705b829c10fce0a9053821f0414209d04ce0828413e09da104f8274133ba0a104e82377414209d04ad0827c13a09bdb04f82741377609f04e826e7c13a09b045eb82dc13e097d704f825c10f6e09f04b821edc132097043db827c1320979f04c825c10f9a0ad04e82373413a08d042d6827411a085cd04e82341175a09d046822f24152099044e48264112085bf8506fe111be8506fa111fe07b03580efe81ec0b603bfa07b03580eef2141bc847ef2111f207703380dff81e40ee037,0xb5d0b2e0aff0ad00aa10a710a410a1209e209b30984095508ff08d008a108720843081407be078f07600731070206d306a406750646061705e805b9058a055b052c04fd04ce049f04700441041203e303b403850356032702f802c9029a026b023c020d01de01af0180016a0154013e012800fa00cc009e00880072005c002e0000))) else (if page < 4 then (0x8083f41e20e18083fc1e20c18083fc1e20e18083fc1fa0f18083fc1f60f78083f41f60ddff07d836c177fe0fb07582effc1fa0fb05dff83f41f60dbff07b839c16f0107883bc163fe0f1077833fc41da0cd056fe83c41da0adfd07883b419be20ed07282b7c41da0e5066fe83c41da0e5f107683ac19bfa0f107683afc41d20c9054f883a41ca0a9f10748394193e20e907382a7c41d20e7064ff837c19e09fdf06b833c13ffe0e106f827f841be0cf04fff83841be0cffd06e833413bfa0dd06a8277741aa0cd04efe83841ba09dfd06e836c13bba0db0668277641aa0c904cf883841a20c9f1070834419be20d10668327c41c20d1067f8834419e0c9f1068833c19bdc0de068033c1940c60477703781a00cf065023809ddc0de068033c18c08e02767832c18e04fdd066832c18bd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117d60cf066832f641920c7062eb833c18e087cf064831c10fce0cf064831f5c19e0c9063f2831410a045e5066831410baa0cd0628117941aa0cd062f2832418a085,0xc3c0c0c0bdc0bac0b7c0b4c0b1c0aed0abe0a8f0a600a310a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x6702b813804e01700732015c09c02400b8039c009c030008c0393c09c03980780395c09e04e00b803c01cac04f027005801e00e56027813002c00f0062b81380980170070031fc09e03f0078027f809e03e0078027f809c03e0070027fc0fc04801f80f8010fe07002400fc0600087e038012007c03000438015809003000b00219c0a80480138050010fc04f02400f801e0084f02400e601e00857027012002e00e0042b013809001600700215009c04800a0038010cf062830409e045020f14189c50227f81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eec8167540aba2051cd026e48126fc07f7a03dad016d580aea40534e027a5012cf807e6c037320199700bca80563c01f1a00d8b005c480261c00f0a0058083f41e20c1,0x987093e08f508b9087d083407eb07a20759071d06e106a5065c061305ca0581053804ef04b3046a042103d8038f03790363034e03390324030f02fa02e502d002bb02a60291027c02670252023d0228021301fe01e901d401bf01aa01950180016b01560141012c0117010200ed00d800c300ae00990084006f005a004500300000) else (0x5b009d7009fd02080f6080f405b0407a03bf204101cc101c80dfa8057a8097a80f7d00afa025f4067d80dc0679405a025b404a005ca029012d2025002da029012ce02394047900a80173009ec0277009d601b005ec01e00bac01a00bd8034017500480163002cc00bda8eafd00e5bb08d5ffc0fc07c01f80f8078fe07e03800fc07c0307e038019c07c030013bf81c00cc03f0180099f80e006601f00c004cfc07003200f80600247003301900600260123f81f80ae03f01f005dfc0f805701f80f002efc07c02b80f80780177f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ee005701cc0c002efe07c02b00fc0780167f02b00fc0730167f038015807e03000b3801900ac0300120059f80ae05601f005c02ce005702b00c002e0167c038015007803000a3e015c0a803c00b8051c00ae054018005c028e0057018005c023fe07e02780fc07c00f7f02780fc02300f7f03f013807e03e0073f81c009c03f0180039f80e004e01f00c001c,0xb9b0b870b730b520b310b100aef0ace0aba0aa60a920a7f0a6c0a590a390a1809f809d709b70997098409710952093f092d091b08fb08dc08bc089d087e086b085908410829081107c8077f073606ed06a4065b061205c90580053704ee04a5045c042003d7039b0352030902c00277022e01e5019c0160011700db009200490000)))) else (if page < 9 then (if page < 7 then (0x7a83a41cbd60e5e7072fd83741b7b20d704bfa83741abb20d5062f203501980c80628213f417a09dbd05682770417a09dfd05e82eef417609dbd05d82b6e4152099c105c8267041720a9b905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052fa82e6ec16e0b3e505282179415a0a5ad0528217941520a5a90528216b41520a5d504e82567412a0859d04c82572c15608bcb04d822eac11a08ba7047821e5c11e087f207502af903a8197e81e40ebec0e7dc0e7d40e7ec0d602bde06b015fb03781af681ac057bc0da06bee067013e9033809f2811404bb40ca045da069032e7011fb02d806ef816c037ec0be05bbe05b025d902b805ec815402b640aa045e6013,0x833081107fc07e707c507a30781075f071606f406d206b0068e066c064a0628060605e405c205a0057e05350520050b04f604d404b20490046e044c042a040803e603c403a20380035e033c031a02f802d702b602950281026d02590238021701f601d501b40193017201510130010f00fb00da00b9009800770056003500140000) else (if page < 8 then (0x31b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403aba45a904f007b811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063961c5c1cc066e5870307201938b1bb41c8064d606870660133a01c5c1d406aaa808a0420028009550114086005001b441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce7c717d60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57faa80860420018009b80b904e82681193a03d00f807803b015006b8a0e5066f141ca0c9a0030010004101f00c00411e02780f804001f00d005ac0080030817009e04d010007f8a0cd064c780bc03e010007c034016b002000c205e02e01400412e03700f806002f015009afc08003f81e80ec05e01f5a00e00690330190090028f50728357f41ea0d5fd07a83979418a0a5ed0728297b41ca0c5f50768397a41ca0a5,0xb7e0b4c0b1a0ae80ab60a840a520a2009d409a20970093e090c08da08a808760844080507c6079407550730070d06ea06d406be06a80692066d064806300618060005e805d005b805a005880570055805400528051004d10495043e041b03f803a1034a02e602c3026c021501be0167011000ee00cc00aa00880066004400220000) else (0x2f008003c81d80d0058fc07003741b40d40666f02f813e09a04b023a000f107703b01d00d0f107703b01d00d00584b00d803001680a8019d00d80680324188088d805c026412c0940444001e20ee07603401610007f83d81dc0de05f4001fe0fa077037817dbc0a004f826812c08eec05e02c015a0a40467602f015a0aa05202336018209d04c82238a0c9042c600ea058010006401155003e0110078012fc08003f81d80c205b01f00efa01c0ef808003e81cc0b803ca081f40ca03c01c00c802800596013407803001680a8049c505b80ded8120036008554017807c01e004e202cf8a0bb01dde010007d03c81d80d0038c002080f807803801800bc054026010003a000fd07a03c41b80ad9700f806e03001780a805200eeac70307201e40d4069014c001e20ee0760340153c503281378804101ff4037681a80cc064e046b1f107203501a20cf0628212d30270039c507e03801980c803e0183b81d00e706b833c16e0a6aa800a00300123006102480e0032014008f1009e041018008002200c004554042802800dc009003501980c806000875638181a80cc0649b01bc0ce03e01c00dc064016fc07c03d81a80cc06402d008b901c00ac03501980c80600165f810007f03981b807dbb0d5f6c03801b40d406402600b3e41e20ee0760340161b40ba04f026c115fc0f807b83981adc80d406603201680ac054011004ade07203501980c8022e405a02b015004401200500180097703901680ac0540095bc04401200500180096901100480140060025040e803c01c00c8048014,0x11e21198114f110610bc107310290fe00f970f4d0f030eb90e700e270dde0da20d7f0d350cf60c920c7a0c300bcc0b750b520b230ae40ace0aab0a5409ca0980091c08c308790856083307f407dc07860761070a06b40682062b05c70595053f0500049c043a03d7038d0375031e02d50299025d01ee01a4013500eb00a100570000))) else (if page < 11 then (if page < 10 then (0xc004001e40ec05802080f807802000c805b0010006102f01700a004101f00c00410007883b81d00d006002b81500900186001b008203b01c00bc05a0240104780fe04f01f008003e01a008df010007d03d015408a03cbc02000f207402b80e002f7804001e40e805f02b80e3fc1fa0f107703401600adcd06583141780a004e826af008003c81d80ba05501c4600c205701b8080032014b002000c205c02b81400411801b8080032014008801e000fd07a03b01c20bb04ee7832414c096047022010ffe0cf05f027c1340960475f010007d03d01d00d803cbe02000fa07a03a01700796e03f01c00de06a033013a5c06e01f00c005e02600743009801c0080034014004b002000c205e02c01400416004001840bc05c02c00825803c01800b40540240064a00d003801800a40480089400e006002901300900117804001e40e806802c00e2f008003c81d80e806801c5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a00747807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a002230038010006402c0140046e031417809d04d02178417c09f04d025811db80bc04e826812808cf606f03601ae0c604b4001c20de06e03601a11802c008003201600470030014209c04c0242f014009d04d02501190107f03f01f00e006070030014209e04c0242b813c090047822810d880a404a0230110085e805c02a414c0a40447402e01600a90520223d81dc0e8073831814de80ec07403941880a4ec06e034019a0c40467603701a00cd0650313e81dc0ec0758328155800b105702b0150090ec06e034019a0ca0464001fa0fa07a03b0179f00e006c83581a8098,0x1524149a141d139f132f12cb1274121d11c61170111a10c3106c10150fbe0f670f110ebb0e640e0d0db60d5f0d080cb10c5a0c030bac0b550afe0aa70a5009f909a2094b08f4089d084607ef0798074106ea0693064a060105b8056f052504db0492044903ff03b6036d032402db02920249020001b7016e012500dc009300490000) else (0xb002000c205c02a8124040011ed46af03901a80cc064e806c034019a0c904c82175881680ac054e046af030817c0a804f88013c0600200088030011c08d5e07903081680b31e030816c07c03b010007c01d6e09701f80e006a03300f806002f015009a3c07f03080f804001f00d003afc08003f81cc0bc03ed805b827c13a099e204780b602f00f80640237e01e20d8068032418c019008802757071410bbb00b405602a63605b02b806c02eba60ac0165d305400a2fd82b805d97c190048d120ce02768906601335703300997e015802cbf00a80146ae067013b6d83800c197017403ac680b601b63405700bb4303200917e81580a801600a38b03901c006403070235784600c205a01b80800320089d01ac0b603e01e00ec017c409404600b00410148064023c40bf047810007f02b808003fc08d5e05a02b0153811b0c1aa05a02b5f010007d03d01e40b803cd600ce057013805dc506682165804d01e00bc05a02a014f10182041ff07e83c41dc0e806802b65c04f01f00c005e02a0134a00d006501c00c00520269600f006002d015004400b7804001e40ec07402480e220049018008002200e00650408c02600b00380100078003c41ca0cf06282c2000f107703a01a00adf6078839c19e0c90535e010007903981a00714005d820008203b0105e00fa07903081240537603f01dc0cc05601b78833415a0a904ee082741320960447f03ec1d40da05d7e03e01ea0e406a71019e04f,0x10c4106010140fbe0f8c0f400ee90e9d0e390dae0d4a0d000cc40c6d0bfa0bd50ba30b640b3f0b1a0af50ad00aab0a860a610a3c0a1709f209cd09a80983095e093908fa08bb084807f1078d072906ea06ab0654061505f2059b0578052204cb0474041d03c6036f031802ce0284023b01f101a7015d011300d7009b005f00230000)) else (if page < 12 then (0x6382b81500a7aa802900c8028013d5cd63ac4047ac4027c409b04b80ce03801800bc054016be02000fa07a030815407940070030010006402c01400880380117c03e81e80e806c03080f31b174415c0a801b809eaa009c01a00a004e3405702b007602bafc0900087203801b40d40660320130058022d620e00305540148044014009d5e0e003f817c0a804faa8110028012406002d010007c0239a0c9056826410bc08d5e07f030817c0a9550032011005002758197438a04c0246ae0e281300917c04001f40e606c01e554009e6832414809d04c8217601920b804c825810bbc0bb05b827c134099047554088014009a030010006402200e9601b009a03c01800b4048011aa8110027813406002000c8046aa013402200d0034600b00380100064027c00da06a032013005801c00680280097e04001fc0e606e02f73e376d54088014009a02f014808002355009e0110078012aa04400a004901800bc040011006554088014009e045018008002200cf605d82e016e0a604f80dbb51abc0d40660325540a082000c205e027813408a0300100046000c205e02c014007002000c805802955022004f026811406002901000440096004001f40c20580268080023d58e0655409701b80c803e01800bc05a00e0025a011007803801b005001800955005e01100780135783800c005a02b01522004f02480c0040019008803bc41d60dc0678334119da8d5e02388014009e030016808002200b88013c092030010004400f2e02780f807603001780b404d1002800c00400110070017811abc02710028013c060029010004400fda8e077e04001fc0e604f01f7703781a00cf065021c09d4102e815407803801900928208003081780aa03c01c00c8048020,0x13eb13bc137d1365134d133512c4126d11f1119a114e110f10d010ab103c10170fd80f8c0f190edd0e910e520e130de10d970d7f0d360ced0c970c240bc00b5a0b1b0ad10a550a0b09f3098d094e08db0868081207d3074606c9064905e5054b04e904aa045e03fa03b1038c032802d1026d021601f1018d0175012b00d5007e0000) else (0x5b82000fe06b02080ec06e030017de025008003c81d80d0030014809adc0bc04101b80c005e02000f803a0008203b01c00bc05a02401000322004f02480c005202000f8046f812c04001f40d603b01800b6aa044009e04901800b40400119701b809e03e01b80bc0520119601b009a03c01680a4023fc0e003f01a80cc0640304b007802f016809002200b8800bc05a020008802c0112803400dc06002f01480925004901b80c005e02901271426c07602080ec06e01688014005a02000880380117c04001f40e806102d80ef8814104001f40ca030016c780bc04101b807c03200ef6077039c19e0c905b82a75783800fe05f02a007ed415541c009c0300073811abc0c205f02a007f2418a0c104e826412dfe0eb06783341760adcd05d827c13a099e7e0fe07e01f80f974813809000e00432416e09f04e8266e9027812001e0085d204c0240030010aaa09e04c007803174813c09800f0062bf83f013807c00e5d204f027003c01cba409c04c0070031e20c905682a41335541f80ae03e00baaa83f815c07e0177e83e81e20e1066f03011e002000dc04101f00f007003001780a801d80080037010407c030017809804000eeac72d0be03fc1f60bb04001f40e802d94046016e06801b80c005202000c8022f012805b82000f206501b80c0053c80d406401b80bc04e01200500125c03e01d80c005e026008802f901680ac02200c8054014006e205040f6030017808003e00e88013c092030014808002200ebc02000fa07903380dc0532801c00c005202600880165803b01800b4048011005df010007d03c81ac07602dbe02000fa07403580ec05bb80cc05e02b014009d04a024010910027812406002f0100064023410348194078038019005230038010006402c011002d540e2010405e02d00f80665803c01800b4054009002f10250118030812406002901000675881a80cc064,0x1593152314b2144213d2136e130a12a4124011e91193113c10e5108e10370fe00f890f320edb0e840e2e0de20d960d4a0d010cb80c7c0c3d0bfe0bc20b830b440b050ac60a870a480a0909cd098e094f091308fb087107f4077406f60685061605b2055004ec0488043103da0383032c02d50265020101aa015300fa00a300320000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x3b5169c0b405602a55507f02600fc018aaa0fe06601f809974013c01eba009c00e5d008f02780ae04f01f00880400190075d02d3808ae916a4045748b4e09e011007aec13e09b0430213641aa0bc05c02c8149ac40e7b80bc04f827413208cfd076036c1a00cf06682323007903080800320160044400c204d01800b404001100758010006102e016009e020e046af02f815009e01fcd062830413a09a04cc7807c02000f804c01dab838a05102780475707141abcf80d40660326b032e87141980c8f107703ac1d00d005682a758197438a065d6065d0e2814409e011d5c1c5072eb032e871400baa0b6057010407fac0cba1c5042e362fc82d815c04101fde010007d03c81a00b0038bf0140078830416208002080f807002096014409a04501e00c005a029d6065d0e281840a204fd6065d0e281575881e40b405900cc600f205501b808003e019d6207f037819005f2e01f00ec06002f016809801d410368194078038019005358071410a065d6065d0e283573810006e030817809e04902280c004001100755402780bc01e004b002000c205e02a81140416004001840aa0500228083811abc2c008003e81840a004f01000671a02d815c04101ff02357858010006102c014008a02000feec03f817c0a801faa812e03700f805e02d014807c009d58e060e607201980c9c08d5e1c408f01840b4054010007c01dc08d5e16004001840bc05002680800337808c02dc10007902c00dc0400190046002000d004101f00f00600290130092aa071025c12c032810405e02d008df025808003e818409a0300168047ab1c0c38814104001f40cc030016f0235784600c205a01b80a4032011aa812801c00c00520260120044015c40bc04601000790308080032008,0x140e13cf13901351132c130712871262123d11fe11c211791161111810c2106b10070fb00f640f1b0ed10e920e6d0e3b0dfc0da60d740d280d030cd10c950c630c170bc00b400adc0a900a5e0a1f09c80989092508ce089c086a07d30794073d06e60666062705a7056804f504a9042903a9032b02ae023b01ca015700e400710000) else (if page < 15 then (0x5e0100079032816008a038bc02000f206702c009ec0140070030010006402801100700230010005002080f80600200088038011800800280104078038018008002200e0044b80ce04f01f00c005e0290076c20e28353e81dc0ec075833c19a0aabf45d105602a004bc409b01a40ce03e01c005b5783800d40660320183e81840bc058028010407c03801800831a02e816c0ae05602000f404101d80c0041b60bc050027412808c9700f806002f011803b2e18d02580ba05702b00d804101e00931a04b81820bb04d025807c03a01b00c005e00ecb80b302080fc05f7e04001fc0f407902780f806f2801b80bc05202400880230010007f03b01b80bc04101f00c00417e03f81e80f2076037010407dac0cba5540e2844009e03001480800230007e83941b80c505e7e83c41dc0e806802c3fc1fa0f106e0334177550388178096046010007903080c005a02000c80478812e02080bc05a011003f0303901a80cc064d5c5540e2844009e0300100064023da8d5e55409701c80dc06401f00ec06002f0070013000d804101d80bc05a0290104001fe0fa077037816f2c035813407803001680900237e0bb050027c13a0940467b02f816e0a604b00db5784781c00d402a013c07c02000f805801dac0cba1c5072f101bc09f04d025811d100308124060019008803bab1c0caa812e037019008203e01780a401c004ed46af2aa04b80e406402780f80760300178013b51abc0de06402780be8207402a80f00700320148016740ba01f00f0076032006802ec008003081780aa05001071017e09fe203fc17fe20ee07603a01c80d40678314160084ba00de05f02ec13e09600e0063ab1c0c0de06402780bf0010004f02080f8078038010007c027ac0cba1c50b002000c205e02c013c0412c01e00bc05a02a0088016e902dc13809700f00700317401b80c104600700318d015c09e02080feaa83f813807e00e5d00480042e9030414201e00e0062aa83f813c07e00f55507e02b00f802caaa0e004f018003d740130018,0x171716c0167615fa157d14f3148f146a141413d5137e133212b6122911e011961116107c103d0fd90f820f050ea10e210dd70d8e0d450c9e0c470c080b950aee0a8b0a4109dd0987093e08b1087f083507de074406aa065e05fa0596053f051c04f9047c041603ca034d02cd0276021d01d101920153012e00e200a3006400250000) else (0x1fa0cd06082b413a07c020eaf07001e40b405900cff83f41e20e806783375783f80c205f02a013ef807d03c818409a02d8003f41e80f10668276f807d03c81b00b8041be01f40f206c02d81078814101780b4052011bc01f40f206102b80df9f83f81f007e03c7e836c13e09d04cfe02b013804101ed55054027805001ed5e0e00398182000e106f03601a009d9701c80c804f01f00dc06002f015004801c00a0024b80e406e03200f806e03001780b402400e0024b80fe04f01f00c005e02a0074a00f204901800a4048011ed61c407f03f00418d038812e07882b80dc03e018003ae800b404a012005001af008003c81d80da06501c4e80d605b01f00f007602a00ff403601a00cf06482a4114084bc04a010007903380dc060029ba055509d04780b603e01e00ec04001f00b7101e20ad054f882e01520a605202238817808c02000f2068030808003355025812801d80e005a0290130047a01b00d00678324132087dc06682f014009f04e822f5418a0bc0500274119b00c90548280132094bf02000fe07902f013c06e02fcbe1c50480104041da8aaa1c506add0080030417c0b80580078039740130037011005c014004aaa0fc05401f00515541f80e003e0182aa82b815002e01455507e02780f801eafc03700c805c014004aaa0fe05601f80597401820a100e0062e8030414201e00e55505702b005c02caaa0e0057018005dc009c03501980c806000e67832418e0bb056827410804fee06f03701a00cf06682f817609f04e813b3c13e08f0424001fe0e406a033c17c0b7c90548228113ca0cd06482e015209d04557e2aa804a2810c084f606f035c19e0c904c825b6014009904b02223c06102f010407c01f00b003bf41b60be05d82c813e03a,0x13fd13a7135b131212c6127c123211e8119e1154110a10cb108f105310140fe20f980ef30e5b0df70da00d610cee0ca20c4b0be70b840b200a930a630a1a09a9093608e0088a084107f807940755072306bd0664062505e605a70568051c04dd049e045f042003e1038b0328029e026f021801e90193016e014c00f600ba00560000))) else (if page < 17 then (0x1daccb80fd07d810407e02fd601c5072833809d2e037010407c02f013007c0238d81e20c105880b8051ac438807e03e01c3b587101e207c03c5f825c0bb05b82000fe06e01f00ec06e030017803b8a0e706b031c1700b7059026010dabc2c00fe04001840b005002781140418007f03b018409e04101f00c005e020b0033c10006f030816009e02097033c0a204f01f00c005e026fb07783901600a9044021fb01600ad05502332f02e815804101ef6a3a09abf2e87141c006a03301838b1ac0cba1c50724b80dc04f01f00c005e029003df010007d03c817c0b603c01dd5408f017809e03b01b808003e0110025a82aa8240024010d1217c08003c41c20de06c01f40f205b02080ee3c110060827413205e01f00c004001f008803b811abc22208003701840a804f026811404000ec680ba05601b807c03b01900c005e01a00755402f00f807001f00c805002200e005001282080030814009e04d02280c004001f008d5408802100a004f02280c005a02000c80470010007902b810407c03c01b80800337808c02000f2074024811404001900a790280124060029010006402200eaa81c40a080f006002f010007c009c409704780ee030017808003e011fe07e83e81f00f4070033418009df207603a018408203e01e00c00332808c00dc060029013007c032011c003e81e40ec05802080f8070030e202b80fe079027810406002f0076002000d004101d80dc05e0290045540a081a007603801b80b4052011bf02000fe079037018406e01fbf02000fe07902f016c076037bf02000fe07902d813c0760379b02d80fe06701c00dc06402f8003fc1fa0ee07203781a80bee205f823c08003f816c04001fe205f825c08003f819c06002fde06d833413e09d04c8238109c409b01e40ae038013007ef008003c81d80e806100cf141fe0eb05f02ec1640adb702f010406e02f00f8046f008003f81e40c205501bde010007f03c81600aa0378f017807602f00f80640172803c819c06002f0148092000fd076037014009d0466f033c1760b7050027c1096003c81840bc0490208046e8035418a0c105d827c03910028010405201900880338807f03c819408202000a71023c02f010007c03200b,0x194118e818a9184517f917ba177b16d6166515e51568150414a0144a140e13cf13aa135e131f12bb125711d7119810fe10660fcc0f3f0eb20e270d9a0d1d0c9f0c300bbd0b4c0adc0a6d09fc098c091b08ab083807d40770070c06a8064405e0057c051904c2046b041403be0367031002b90262020b01b5015e010500ae00570000) else (if page < 18 then (0x1e20e406783341760ad054f603a01a00cd064831013208c04474108083040fc0720387883bc1c80cfeae072ed47410397f83c41de0e4ff06f835019ffe0df06a027ff41c20dd06b6f835019e09fda06b0353a81cc0e4aa812c03600ec06002d0088016f008003e81e40de06701c00df88033ed073fe046af06001e40c204f026810407c03c0107101fa0cd05802b413bfa0fa07a03b01c20bcfd07303901760b00568293b01820b00568290119d40da067032c11b2e01f00c005e02300f80463c05b02780f807602000f8047fc1d60e406b833c17c0bb05bf883941700b0054829b5887100f607002df5635887102f817809d02000f207403801600a8038c6c5d10e203c415c041018df010007d03d01e409a03cd621c403d81c00cc064e200f7811abc2c008003f81840a004d0100066fc07f03d01e40c203e01b807f8807d03c81d80d0041008c4009e04d01800b40400110076d0364192099e0607d03d81980c803be2030010007902c010404e02000cff835019e0b7050027c109978c6c0ba057027808203fd6255409701b80c804f01f00dc06002f0024b80dc04f01f00c005e02a008ff837817609f04d025811dbc0cf05f02dc13e09a0450212e8035019e0be050021003c01cee07203741a80cf066831411c04ec105682a40837402300bc050026813008c01c008003201600465e05d02b813c04101f807ee8027813003700bf0232e87140b40569601b00d604d01d80c005a011e705f02e016e0b204b00daf008003f81e40aa03700cfe833415a0aa0520277819740aaa1c403e81e40c203e00f8064023fa0cd05e02741340990466b032e83681a80cc050027c13a099fd07d03c419a0c104ec001fa0fa0728314179ac0cba1c50b001e40c205b020807c023ca0c505e02e0164094,0x1465140f139f13531324130c12e712b81289125a122b11fc11da11b8115210ee10d810c010330fe90fa00f4a0f010ec50e6e0e0a0da70d5e0d1f0c780c1f0bc80b7c0b660ae60a820a2b09c70998094c08db0885082c079f073b06e50682061c05ac057d04e3048a044b040c03a8035202fb02b2022501cf015c011300c900490000) else (0x1f00e006a03201700a004c8250111b60c1050027412808ce283fc1fa0de06082effc1f40f6078837817d7403880e100f0073a01bb4aa81c409704b006002f01680462005001800bc05a020008802f589740aab1e01f00bc04001f00980478812e01800bc04600ebf45d10e203c4058028d5e5d02aa83800f205900cf6a3579740aab6a0aaa0ae04e00b803955023c03e01d808003e016008802c0097e04001fc0e606101f007e400d4066032008802000a00300125803b01800b4052011005de010007903b01840aa038eac7032aa04b815c084032013c07c03b01800bc0098409203801800640280110077e83d01e20dc06082b72e87141fc0ce03780bf8a0ff07c03801a80c1050027c13208ee283801a80c105b828013e0990477f83501820a004f826411c084b5009002780bc02400f0026f035017c0a004f826411c084e283501820bb05b828013a099e283501820bb05b828013a09901d44005e029010006402200e0066b12e91554120010e284e807c03c01d80c805401add85540e284780bc03e010007c03200eba055507e03300f804cee06a034019e0be050027c109c407f83f41e3a80cf05f02ec14009f0424001e20ee06a034018a0c10548212000f1072035019e0c506082a4109cfc3880fe07c83000fc07c0386d035019e0a604f827413208e0440213681a80cf04f827413208e04302135019e0be050027c132084f107202ec16e0ad054f101f20f1060004758197438a0ee06f034019e08e02771013e09d04cf101c209f04ce002f816e0a004f8266e803fc1be0d400f7101c209d04cf703901bc0d4068033c19208e0277101fa0f9078f032e815540d40660327603981b80cf0668324119c407f83e41e3c4070827c13bf20bb05b827c13a099ff070837c1a90007883b81c80d006682c0153a80cf05f028013e09d04270837c1a80cfea07202dc1520a7,0x156514f514ac1462141913da135a12f612d1127a123011e4118b1159110d108d10360fc60f6f0f180e710e0f0dc60d7a0cfc0c8b0c280bcf0b6c0b080a970a3309f40990091008c40861083107db076a06f90693061605a60550050704ca0457042703f703ae036f033f02cf029f025301fd01cd019d0154012500c1006b003c0000)))) else (if page < 22 then (if page < 20 then (0xbe05e02ec1640ad04e822c07574038a0de06082f017609d00f0073641ae0be05c02dc16409901b76b0e283501820be05d82700fc07c01d4001fa0db05e02ec14009d8003fc1fa0f1072032418a0c1056dd00e283041780bb030817c09e01ce283781820bc05d828013e09dc6c5f90e2835c1820be05d829806d7e8ba20c102080b0051da8cba5d00e284401c0030010006402200edf06a032418a0c104e82672e87141c005102780472e037c1a80c105e0274074036bf00c102080b00517481820a10480070030010e046af0e204780c2054010007c01d7804001e40d006102a80e2f008003c81cc0b0038e8070235787102f817804001f40f2061e046af070017c0a801fd5e0fe02f815009e01fcb85f809702e815c0ac03700f805e011007554022805c014009ba0555003eae2aa071422004f01800b404001100744008a030010004401c005b002000c205e02c013c040011b500e0048018009e02f007801358197438a0cf05f028013e09ded61c40bc03e01e208003f01bc0ce038d5e17809403f01f008003e01a80c803701800a7f41e80ec07403981b80d806a82ec1700b29400dc05e0290120064023c08d5e1c40be05e010007d03c81840a97c04001f40f206102d80eeaa008fb51554120010ed45a7009f102f011804001e40c20250100067601920b804c8258128087e046af0e205f023c08003e818404001f00b003b811abc0fa06102e815b880ee06f034019e0c60477400e204b82500e003000c005e029008f4107f03800fc060d621c408f0384180079020808003e019cb81c408003c41a00c005702b0150020ff07383901b60d406782f81760b7dc06682f017609d04a022ec00fc07c033019008003081780a00480104001f40f206c02e010407c03001076b07e03e00a004d022810407c03c018008002200ed6207f02f815009fc08d860e002f813c03f1001800bc04001f00880300115502820b60280104076037018008002200e005554094046006e0300148098040019005702357858010006102e014008a02000ff141fe0fd078833c19804ecb81c508003fc1fa0ee06a030415c0ac015e3407f83b81d00e706302c015c088013f142000fd07883901a80cf06482c2000fd07883901a80cf0648314160084,0x19b0194d18da187717f717a0172f16bc165815e51599150c14b6146a140413c5136c12f912a2125811d8118c114010b31074104f0fcf0f780f140eae0e480dc80d2e0ca40c4d0bcd0b760b5e0b2c0b070a960a4009a6095a09030883084407c4074406d4067e05f3058304dc049d045103ed035302d3025301fc016f00ef007e0000) else (if page < 21 then (0x38a04e024d5408881b80bc04101f00c005e02000f8044009c00ce04f01fc0be05402763605b02b813c04101ff6a3579748aaa09800c4600920380100064027c504f813aaa04b022004d02280c005e02d010006402200ed625d22aa8270039c509b0104076037017806400fc00ce05701fc0de064030013b0413a0990478213b51abcba012e03781980c803e01b80bc05201100263409b04b82500b605702a00dc04501f00e006002f014e860e283380aa04eba01c506f030416e0ae054027c108018aa8110028011408203001780a4040019008dd00e283781820bc05d80780397c0b805b82c815c0a804b023c06d97026c0ba05b02b815003800b7f835018209f04e8238109ca0c505c02c01520a6ba00d506603201820900208070031ab838a0cc0647141aa085fc07003501980c105e028013a0940464001fe0ee07203781a80be05be081fc08203fba01c506082dc11c01e00c5540b0833810806e02f014009e0450180080023c506001f40c205e026810407c0380105e023008003c81d80920450100067f41e20e406a033c19a0c504e8230116084fd078834019e0cd04e8230117fa0dd0608274132088e283e817c0bb059027c13bac0cba1c503901a80cc05a02b7030a083900fe07d03c81c80c805e02a010407c012eac6af039f1005a013008eaf0e200b40260118c00dc05202000f8064028011d5e5d00e204600f20380100078038013e283f81c00cc06401f80c1ac038a0e502acb00d803b01800bc05a00cd5e1c507f03801980c804f017f5783f81f807c037819005f7e815809c02080f70417809d04c823c1090007f83c41dc0e806682c2000ff07703781a80be05d82defc02a010007902480c0040019be02000fa079035817008203cbf0554096044018204d02080ec060019008803b501820bb05b827808201e00e00638a0c105b828013e09904765d0e284b81fc0ce01f00c005e0260075d00e283501820bb04f827411d9c03de406f835018a0c10500274132084e7e10107883040fc07cba012e037010407c030017806c02e0120088038009ac0cba1c5088013c060029010006402200e,0x183a1817177d172716db168f164516221588154914e514821446139f12eb12ac122c119f113910c91063100d0fc40f510f1f0efc0e7f0e1b0dec0d930cf90c7b0c0a0b800b1d0ad40a7d0a170970094b091b08dc087807f807a1076f071806b20659061a05d1057a051604b0044c03b2034202eb026b020501f001800134008d0000) else (0x128024810406e02f0148092000fd07603701760b005680ef58871028208003e81e40cc06401f00c005e026d621c407083000f807902080bc053ca0c505e02e815c0ad046022a5c06e01f00dc06002f01500a7fc1e20ec074034019a0b0bf012c054829407602f008802eaa04a007003701800a40480110050013880f105682640fc0780208080023c407f83c415a09903c0104040011e203941aa0ad04cf102000ff072033c13fd041f00e003c0183880410188047e016e09c03c010407c01c008eb032e955038a11002780c004001b00b8046fd1744aa8110060813408202f010004401bda8d5e5540e204b82500c0039010407c03001780a4040011e0465d2aa0714180080030814008203e0180080023ac0ba2554088030409e04101800bc040011de056828013e09d04d026411c084e203e01e209003c010405e01094019407003701800bc052008e203e41e207d01076b0e203f01e20780105540e2050406002f016809004001f00aeaf0b003f810006102e014009e0450107c8330120061028f02357955038811e08c018404001f00c8047fc1c80d4068033c19208e0276b032e83fc1ec0d704c825809c048cbe0fe07e83841b009f04781380912e06001f80e4070033019009c04101f00f007603801800bc04c0200075f80e204a02300a804c02400b0041ed617807f03e010007402c00defc02a0130090004fe83c41c20d006682ec1611803c812407002000c8050023dac38817807e838410007903a01a0071c507f83b81bc0d0065031817e09f0427e835019e0bc05c027c13a09904602201090007883b81d80d006002b8158090d004f02480e0060029012008002200eaa8110027813406002d0100044009c4036019408202f0168082e8155038811e08e04602200e104e80f80700300100047b518d8ba25540e204b825812808c03c4070030010006402355038812808c00e00600290100064015748afe0f804c01e0031748aaa0e004801800210007e83841bc0d00678334133da8d605550e28397579740aaa0e00306362e8871025c0f102780f80600280135d02aa83f01f007c03c76a2e815541c0060e046af2aa038018008002a013c09a04502080f8060011d6065d07e83501980a004f8274133c40bf04e810007f03b01ac07c01aeac7030bc04001fa0f1077034016008003c81d80d4038bc02000fe07903280dc0537e8ba212805602a00700300130022fc046018205802080f4032011,0x1bd51b7e1b1a1a801a0d19aa194618f0188a180a1799172816eb16a11662163215cf154214b513f4134d12c0125011ec1188114b10ff107f0fff0fc30f360ed30e600ded0d070c940c2e0bef0b990b350ab50a3709ad093c08c0084d07f607420681060105b50569050504c60487040703bb037c02c8025501e4013000d900660000))) else (if page < 24 then (if page < 23 then (0x1740aaa073e204e825806b01f00c005a02400d6362e8955038812e094046015004f01f00e006002f01000678814104001f40f206b01f006bb51abc38808003f8190082030017f6b0e203941c207e03e702357871028208003c8168082019e2018409e04101800bc03fc40a082000e804100f806400b8d81a80b6057028011c08402080ff811ac0cba1c50b002000f206102f016409e020e282f81780bb05b82a8135b0c1fc0e002f813c03f97027412e05d02b8158080037013c08a04101c00c38a0df06a02f81780bb05c02dffc1ce0e406a033c18e0be05d82df8a0fe070033819805f02a013b1a05041820bb05702600bc04f01f00e806002000fc780bc04f01f00bc04001f00d65e2fc82e815c04101fe5c05d02b808203fc6c0ae04f01fc08203fc6c0ae04f026008203f00c7141fe0e406a034019e0be05d82dc15a09d0470213811abc180080030817c09e04502080f8061974ba05a72aa87142c0080030814009e02000ceaf31a05041c00b604f026009e04502080f8032012d5e0e002f815009e01f8003fc1c80d406782ec13f8d02820c105d817807c03a01800bc04001f00c803b2e87141c005f027807f5783800be05602a013c03f04043dace826af31b174438817c0bc04b82500f107002dc15c0a804001e40c0041018740376871025c07903b81b40c8030017f0335887102820f807882000c004101800bc05bac438814104001e40e004101f00c005a029ba255407883b81c00d006002d8100064030015008203e01800bc01c004da06a0324140099043ee033415a0a004e82538a0ff07e83c41c00cf050027c13a09904802138a0fc07c028013e09d04c82176819e0c505e02ec14009f04e82678a10007e83c41b00cf050027c13a0990487f83c41a80be05d82dc13e09701bdd30e203c4082031d121c40a083c41c20d005802000f407902781075787102820e004001b40cc064030010406002f016e5f0a0833810005e02a0106e8871426c12e09403e01800bf05702a013e08002080dc06002d0120060021940aa04f827411c08c045e5e31b17442740ba05b02b815803e01e006aa414009f04c825010fac01980c8028813c02378078839c1a00cf064829811007d03c8107b587102820fe07c02000dc03e01800bc04dc0c2f80fc04001e40d806603200f0077c407403901b00d406803301920c6f1073833c1920b905b80dfb5871026c0fe07c00f804c016bf40f106082c4058028aa81c408f01fc0c202000f8044009c407f83c41a00cf064827c12c084c005c02b81580a90530290120088,0x1d1d1cf81c871bc61b621aef1aa31a3019d9197519021868181117c5171e16ba164a15e6153f14db148f1450140413ab1306127911df113810ec10950fee0fa20f490f350e330db30d190c8c0ba40b5b0b120a7a0a1609a6091b08ab086c07d2072b06d205dd058704fa04b1046503da034d02cd025c020601a0015400e100700000) else (0x3b59c08d5e17e0bc05801fc0fd06002f0100079030815007c03b01c00dc041dacc6c5d10e205f02f012e094038015c0ad04001e40e006002080c0021da8ba21c40380104063ac43881780a081e40e006102080eee8871015a07001700b00515503880ad02080f007602f0148046e8955038812e09604a01f00780380104058011ed45d12aa071025c12c03800c0050011eac7030e205041f0080038019807c030016809802d740aaa0fe07c01f80f1c409704a01f00e003c01c00c0030016004757871028208003081680a004101e008ee8155400b7e0bc05801fc0fd06002f010007f03c81840ae03e01c00dc0418d83880f101700b00517e03880f101600a34387102fc0f104f826813208404001f00f407903081680ac05401f6af0e205f825c0e004001fc0f206002080ec06002f00a4400600270100044018007ba0555005c88107b59d0438817e0be04e81f00f107002000f206002d80f80557e09d02000fe07902d80f807803b01b80ab44197438814107883a415208003c80800338d8ba21c40a0833015c0ac0540104061c407883b81d80d006482c015a08cf107703941a00cd06482c3681a80c905b82641280888003fc1e20e406f02f81760b7ed61c408083c41c2020e203fc1dc0d4068033c19208e0427101fe0ee06a034019e0cd0470213fc1e20ee072037819e0c905f02ec1720b701bfc03801a80c805b828013209404476b0bc03f01f007602c01071b17442500ae05602a00d003801b80c35787101fc0fc04001e40c204902080c005fdac2f80fc07c02000f405c01e7f83b81c80d4068033c19a08e0276362e884b815c0ac054013c07c03b01b80c38810007f83c41c80e106a76a3579974aa81c50a703800c804f017807c036017e046ed32e87142c00e0040013c040019d5e65c0e285041fc0de064030015c0ac054028013e08e042020008203e01c7883b41a80c806282b4109c506f033c1760b7056827c134084d5e0fe07002700be05402780735797401c006002b015003e01b0030013811bb4d6065d0e285041c008002780f804001f007636057027813804101f807357997438a141070033c10007f03c81c00bc04f01f00bc04001fd5e141070035009e04501f00e004001f00c805801ddacd6065d2fd174438a14107e03e01580a804000f0061fe0f107203501820be05b827ffc1e20e406f03501820be05d82df5783c41c80e006f03501820be05d82dc0fc060d5e65d2e8155438a16007002781000790278130041ac0cba1c50b002000f206102f013c098020aa80c004001b808203e01e00e006e03001780b401c004d5e65d2e8155438a160070030010002000c804b579740afc55508c03800f203801000665c04f01f00c005e023d5e0fe037819009e02faa811e02f013c07c037010007c014004,0x1fc21ecd1de51d991d261ccd1c5a1bc01b401a991a4d19c21942191d1851180517c616eb163715e015bb15a614e5145a13cd134d12dc1286123011cc1180110f109e10070f970f3e0ebe0e310dcb0d5b0cce0c770bd00b500a5b0a050994092e08ae080707ae06e006390585052204b20418037102e402300196011600cc00800000)) else (if page < 25 then (0x3b59ac0bf45d10a083fc1f80f8072033c17c0bb05b826410003c01d00c32e87141c00c004001f40f2041017807e000ff07883901a80d0062830415a0848003c41dc0e406a033c18a0ad05482123c05702780f806e02000f8046e8155418009e027810407c03c01c00c00458d038a0ff06a030417c0bb04f80dbfc1e20e406f03501820be05dff83c41c80d406783301920c506082f810804ee283fc1a80c105f02ec16e09f01b5f90e2837c1a80c1057027808203fff07e83c41c80cf06282f8177ac038a0ce0608138099744aa81c509b04b82500c1037010407c03801b80c005e00ed60635078839019e0c105702a408203ac6c5f909703501820bb03700f806002f014807c01dac0ba21c507e83c41c80cf06081840bc04101f7e83b81c80de06a034019e0be05d82dc13e08401d00dbab1c0cbf45d12aa04b81e20b1037019009e04101f00c005e0048003f41e20ee072033018a0c105d82b78a0df06a03041700ae04f010407fc506082f81760b705902b813e09901b5d204f00bc044012008803c0090007883901a80cf062830415a084d601c506a81300910007e83c41dc0e406803301600ac054eb00e28214098048d601c5042814409e011fd07883901c00d406783001760b704f827012008401d76a0e284b812004f01f00ec06002f0085540e284b81ca0ae027813009003e01d80c0009ac038a0ff07203501820ba05b027c08203fed61c407081e0041cf8aabcf8b4fdace066af0e203c41c00c004001fc0f206402f010407603000cf6b3811abc2fc1780b003f81fa0e006002f010007902a00f807603801b80838a0f807002e0140099042dd2097038015c09004201900c004f01f00ec06002f00800135807141fc0f807203801800ae04001040760300084001fa0f107703901a80c506082b41090007f83b81c80de06a02dc13fc507f83f41e20cf05b827f9f83f81f80c003f01e0023ac425c066032013c07c03b01800bc023740aaa1c50a081a809e04c02080f807803001780a402355019e0c0040014409e04101f00f007603701800bc01c004eac7032aa04b80c804f01f00ec06002f0070013b51abcba455504f007b58197438a10007f83f419e0beed60f1072035018209f03f01f2fc155025c0c103f813c08203e01d80c005e00e0026af0e205e026c08003e81e40b4054020808f57871028208003e81e40cc06401f008802600a00276a2fd1744aaa1c40bc04b825009e04001e40e003001780b0023dacbf45d10e205e028210007f03e01e20c004802000d406001f00c005e02c008eb10e201fc0a8041017807c023ac438814107c01c00c204101deaf0e205f02f012807f03f00f206102080c005e029e046af0e203f81fa07903801840b405402080f007602f01480475887101f206001073f2aa07101f20700300104021c407f835014c09f04c823ba81920b70548298148099,0x20a21fba1f3a1ebc1e3e1dda1d4d1cda1c771be01b6f1afc1a991a4d198c190c186517cb171a164c15ce155d14df1479140813c9134b130c12c0120f118f10f51068102910110ff90f2b0e360ddf0d1e0c770bf90b950b3e0ae50a6509b108f00856080a07a4073e0697060a056304950393032d02c702200152011300ad00560000) else (0x2fc04a01500a504c02400d003801800a74419742200fd07c03c41c80e006e033c1800bb05802b413a04d01d80c0052020008eb00e203f81fa0f1072038019e0ae0548200082030008eb00e203f81e20e0068833c15c08002080c005c02d008eb00e203f81fa0f1072038019e0ae040010406002f008eb00e203f81e20e406782c415c08002080c38810007e83c41c80dc06782c415a09ded46360e20478238118088038415c04101800b80237e83880fe07e03c41c208002080c005e028008dd00e205041c204101800bc0238d83880fe07e03c4100061026810406002a01400435807101fc0fd07883a01c80e006782a410004101800bc0217483880fe07002000f204101800bc05a0250085a82aa87101fc090040019007003001780a8021c407f03f41f00e006a82e013a08002080bc05babc38817e0be05e02500fe07e03e01c00c004000f80600290100047b5174038814107882b815a0a802080c005e029008f883b01aa0cf066831015a09de203f41d80cd05882b413bc40a082000f204901800a40235543880fe07c02b810007802080a4022004c6c5d10e203f81fa0f107002b815a0a804e0200082030008eaf2e807101e20d706a033c10007c026812408203001480471a174038814107882b815009d01f00e006002f01600800238d83880fe07e03e01c00ae04001c00d804101800b4050011c6c1c407f03f01e20e0040010406002c0140047b51ac0ba01c409704b02200cc06402b80a004101800b4023cfc3880fe07e03e01800780100046e8071025c12c036010406002f0168047811abc3880e002a010405e01f008dd00e2050407c030017808003e01100255408f0178076037010007c022004e203b81a80d006782f813e09d0424100ee5d0e284b02500e0037818007803801800b4052024,0x14a214221313125f11ab10f7106a0fec0f450eab0e450d9e0cdd0c430ba90b110a36098f092c08d5087107e40723066205a104e00446038503120292021f019f012c00bb00a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1635 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10876 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001200101000000000100000000000101020000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10877 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10877 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10877 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10877 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10877 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10877 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10877 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10877 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10877 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10877 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10877 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10877 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10877 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10877 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10877 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10877 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10877 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10877 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10877 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10877 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10877 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10877 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10877 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10877 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10877 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 35, refAt (1600+i.val)<10877 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1635) : refAt i<10877 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10877, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1635) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10877, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1635
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3f009ec0f44027b050f009ec0424027b008b009ec0204027b007f009ec0f2c027b02f3009ec10e4027b08e1009ec22fc027b0833009ec0f24027b0299009ec1e8c027b029b009ec2dc4027b00c1009ec1be4027b058f009ec12cc027b0921009ec04d4027b072d009ec082c027b0701009ec0cbc027b04a9009ec26c4027b020f0200404760786011d81df804760776011d81db804760766011d81e780476167e011d81e8804760a1e011d804380476010a011d8040804760796011d8179804761906011d85eb80476023a013d8385804f60c92013d81d8804f607fa013d809e807960fae01e584da8079603ca02c5848c80b16121a02c5832180b160c8a02c5840080b160c0e02c5854f825aa03cb011d00f2c2f5c03cb0b3f00f2c04f403cb07d700f2c26d403cb058900f2c1c2c03cb03b100f2c0ed403cb03b900f2c0ef403cb03c100f2c105c03cb03c300f2c0efc03cb03bb00f2c0ff403cb05e700f2c0eb403cb0c3b00f2c320c03cb03b700f2c0ecc03cb064900f2c32ec03cb08f900f2c0f3c03cb03d100f2c143c03cb011300f2c042403cb00e300f2c021c03cb03cb00f2c0bcc03cb052700f2c238403cb08bf00f2c0f3403cb024300f2c0fcc03cb046f00f2c17b403cb03f900f2c302c03cb0ad300f2c2b3c03cb092f00f2c2ddc03cb02df00f2c2b4403cb052100f2c2bfc03cb031300f2c182c03cb03db00f2c1d0403cb02c500f2c06ac03cb03fb00f2c20fc03cb041300f2c191403cb01e50332c242c0ccb0ac70332c0f8c0ccb08bd0321411be167e046f83eb811be0b12046f85eb811be0e16046f81d8811be076a046f81dc811be077a046f81e0811be082e046f81f9811be0bce046f81d6811be1876046f847c811be0786046f81df811be0776046f81db811be0a4e046f81e7811be0486046f810e811be12d6046f8024811be1962046f81f1811be0352046f8483811be093a046f8567811be0826046f8497811be047e046f855282dda027b0bd7009ec0474027b070b009ec0ec4027b03b5009ec0ee4027b03c3009ec0efc027b03bb009ec0ff4027b0c83009ec0edc027b03b3009ec1924027b0cbb009ec23e4027b03cf009ec2cfc027b03d1009ec143c027b0087009ec0f2c027b02f3009ec2454027b0ad3009ec04f408df01ad0237c246408df01ff0237c1d3c08df06430237c11bc0ccb023b0332c2f440ccb01e305dc404f60786013d81df804f60776013d85eb804f6023a013d8385804f60762013d81fe804f6122a013d8569804f6076a013d81dc804f61976013d847c804f6076e013d81e7804f6167e013d81e8804f60a1e013d8084804f6010e013d81e5804f605e6013d809e819960bda066581fc819960cca066781ed8199e0356066783a78199e04760667833382ee20ccb00e90332c19940cdf067d0337c0bbc0cdf01010337c13240cdf00c901334199e0e16066781d88199e076a066781dc8199e047606678333819be0cfa066f810c819be05de066f8080819be11ae066f8264819be04ce066f80e6819be019203da809ec2f5c027b0915009ec2b4c027b070b009ec0ec4027b03b5009ec0ee4027b03bd009ec320c027b03c3009ec0efc027b03bb009ec0edc027b03b3009ec1924027b03cf009ec2cfc027b03d1009ec143c027b0089009ec0f2c027b02f3009ec22fc027b021d009ec32bc027b01cf009ec25ac027b08e7009ec0124027b0cad009ec19e4027b0453009ec082c027b03e3009ec07040b31011d865d8047611f2011d81e180476077e011d81dd80476076e011d81e780476167e011d81e8804760a1e011d8084804760116011d804380476010a011d80408047600fe011d8041804760796011d8179804760a4e011d845f80476079a011d8121804761906011d849280476023a013d80d6804f6027a066f83eb819be196e066f8659819be196a066f81d8819be0fde066f801e819be076a066f81fd819be0c2e066f81dc819be17ea066f81de819be193a066f81e0819be0c4a066f8609819be16ee066f848681c32027b03c3009ec0efc027b03bb009ec0224027b0085009ec0204027b007f009ec020c027b03cb009ec0bcc027b0527009ec10e4027b08bf009ec0f44027b0c83009ec2cfc027b01ff009ec2ad4027b046f009ec08fc027b01e3009ec3134027b0bcf009ec2684027b06f7009ec32cc027b03bd009ec2a8c027b03e3009ec1ea4027b066f03ce404760a4e011d8492804761976011d847c80476079e011d859f8047607a2011d828780476022e011d8089804760212011d8043804760872011d808e804f60fae013d809e81a36043a068d865381a360782068d81de81a360772068d81da81a360a86068d81d881a36194a068d83f78153a027b0b3f009ec1f5c027b0589009ec149c027b0925009ec1274027b03c3009ec0efc027b03bb009ec0f3c027b03d1009ec143c027b008b009ec0224027b007f009ec090c027b0c93009ec3254027b023f009ec11bc027b022b009ec06ac027b01a9009ec32fc027b0c91009ec0ec4027b0bf1009ec0ed4027b0c3d009ec0ee4027b0c8f009ec0ef4027b03db009ec0f04027b0bb7009ec0fcc082d011d865d8047611f2011d81e180476077e011d81dd80476079e011d859f8047607a2011d8287804760796011d8179804760a4e011d821c80476117e011d865e8047607fa011d82a1804760762011d81dc804761982011d82a680476023a013d82a7804f61462013d865f804f605b6013d83a7804f60476013d8417804f60d1a013d83c5804f605b2013d837980eb2023b054d008ec0ef4023b03c1008ec320c023b03b1008ec1bdc023b024d008ec149c023b0925008ec23e4023b03c3008ec0f3c023b0b3f008ec0f44023b050f008ec021c023b007f008ec0f2c023b02f3008ec2f5c023b01e3008ec236c023b03e3008ec330c023b01bf008ec06e4023b08e9008ec3264023b03db008ec06ac023b074f008ec2f34023b023b008ec0734023b011d009ec0484027b013d0662c235c198b07890662c2ccc1989) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29d845480a760086029d802f80a761162029d807780a760fa2029d8065819b205370417014dc21840537096704ba40a660092029981e080a6607de0299820b80a66003e029982c880a660fb60299845480a660b720299802f80a660fd6029983e882e0a027b0c83009ec1bdc027b03d1009ec0da4027b03cf009ec2cfc027b050f009ec045c027b008b009ec149c027b0439009ec22fc027b03cd009ec0f2c027b054f009ec0ed4027b03b9009ec0ef4027b03c1009ec0fbc027b001f009ec0794027b03c9009ec0a64027b029d009ec1624027b013d014dc2374053701c101f14079601ea0872809ec007c027b054f009ec0ed4027b03b9009ec0ef4027b03c1009ec320c027b06f7009ec0f3c027b) (ReplayFast.packedGroup 2 0x29d864180a760dee029d859f80a760872029d81e780a7607a2029d828780a76117e029d804480a760092029d838a80a761912029d837c80a761242029d838080a760116029d864680a760212029d81e580a7605e6029d829380a76079a029d81e480a760536029d82a580a760b22))))
def a0 : List (Nat × Nat) := [(142,0xd601c407f03c41c80cf0570200082030), (158,0x35817403880fe07e83e01c00ce05702b010004101800bc058011), (242,0x17e09702ec16e08003f813c07c03b01b80c005e00e), (332,0xd606870bc04b81fc0f806702dc10006d01f00ec07003701800bc05a011), (333,0xed46af2e8071025c12c01800bc05a011), (334,0x5d00e203f81c00ce04001f80f204101800bc05a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3f020cc0f440833050f020cc045c08330113020cc042408330087020cc0f2c083302f3020cc10e408330c93020cc087408330ca7020cc325c083303c1020cc0ef40771000b81e18002e077e000b81dd8002e076e000b81d98002e079e000b859f8002e07a2000b82878002e0116000b80408002e0872000b81e68002e0796000b86418002e17ae000b848a8002e001604198385810660c92041981d881066076a041981fe8106607720419856981066077a041981e08106607de0419820c811be12d6046f8549811be0086046f802e811be00be046f8213811be1232046f8486811be0c86046f8322811be0d66046f8012811be13aa067a8213c0f3c084f00490213c10e4084f0b3f0213c0f44084f050f0213c022c084f0b850213c1bc4084f0bd70213c1c2c084f03b10213c0ed4084f03b90213c0ef4084f03c10213c320c084f06490213c0424084f00890213c0204084f03cb0213c0bcc084f05270213c22fc084f0cad0213c13e4084f07d10213c2e0c084f0cab0213c2c84084f062d0213c2dc4084f06a50213c1914084f06050213c2484084f06e303214106602120419804581066010e041981e781066079a041981e581066007a04198312810660f96041982918106617060419802981066162205ac8005c2454001703c30005c0efc001703bb0005c0f3c00170b3f0005c0f440017050f0005c045c001700850005c02040017007f0005c020c001704390005c0f2c00170c830005c002c0833013d020cc14b4083303fd020cc32dc083303b1020cc30fc083303c9020cc25dc0833075b020cc01b409ed013d81e1804f6077e013d81dd804f6076e013d81e7804f6167e013d81e8804f60a1e013d808b804f60212013d8045804f6010e013d81e5804f605e6013d821c804f6079a013d8659804f60762013d81da804f60772013d81de804f60782013d81f7804f6082e013d800f804f60b72013d80f2804f60fd6013d800a804f612d6013d8024804f60532013d8454804f6154a0b82800ac19c4002b062505c14002e122a000b81268002e0786000b81df8002e0776000b81e78002e167e000b81e88002e0a1e000b80718002e010a000b803f8002e1906000b809e8002e0a5a000b81fe8002e0a86000b81d88002e0772000b837b8002e077a000b81e08002e002a000b82068002e10ea000b81548002e0542000b82c48002e12ce000b80608002e01a6000b82ca8002e0e4a000b82098002e0df2000b84908002e0e02000b82eb8002e084e000b83308002e001605b48209c007413bd040d82a1810360772040d81de810360782040d8641810360dee040d81e781036167e040d81e8810360a1e040d808b810360212040d8071810360112040d8042810360102040d803f810360a4e040d821c81036117e040d81e581036081a041383ad8104e1052041380368104e09ee0413837c8104e1242041383808104e108a041384488104e0ffa041382ce8104e0bbe09c88206c150c081b03b90206c0ef4081b03c10206c0aec081b03cf0206c0f2c081b03c90206c18cc081b02a50206c1624081b00c10206c1d2c081b07010206c2484081b06f90206c0074081b09930206c163c10ad001582a1800560772001581de80056078200158641800560786001581df800560776001581fe8005607620015837b80056049a001581e780056167e001581e8800560a1e0015803f8005617c6001582a78005603c60015816f8005607c60015805e800560b16001582068005610ea001584b3800560b82001582138005609660015800a81782081b05430206c0ee4081b03bd0206c0f04081b03cf0206c2cfc081b03d10206c143c081b01170206c0424081b00870206c149c081b04390206c22fc081b03cd0206c0f2c081b06250206c1f2c081b040d0209c1d6c082705870209c043c082707470209c23740ed5040d82a1810360772040d81de810360782040d8293810360872040d845f81036167e040d81e481036054a040d82c48237205bf0ca1046d404f6122a013d81e1804f6077e013d81dd804f6076e013d81e7804f6167e013d81e8804f60a1e013d808b804f60212013d8045804f600fe013d81e5804f605e6013d8293804f60872013d845f804f6079a013d809e80b7e076202df81da80b7e077202df81de80b7e078202df81f780b7e082e02df800f80b7e0b7202df80f280b7e079202df83f580b7e057e02df82c480b7e146602df82c680b7e07e602df806080b7e11ba02df82c780b7e07c602df816280b7e07f602df802480b7e053202df84b980b7e154a07de8162c0784058b07c70162c326c058b0ca1046d404f6122a013d81e7804f6167e013d81e8804f60a1e013d808b804f60116013d81e5804f605e6013d8293804f60872013d845f804f6079a013d8641804f60dee013d8162804f6027a02df83e380b7e03c602df864b80b7e077202df81de80b7e078202df81f780b7e082e02df800f80b7e0b7202df80f280b7e079202df83f580b7e0b1202df81f980b7e11ba02df81f180b7e194208da8162c2454058b024d0162c0f3c058b0b3f0162c0f44058b050f0162c045c058b008b0162c0224058b04390162c0f34058b03cb0162c0124058b02c5016fc21d405bf029b016fc152c05bf001f016fc164405bf08a9016fc079405bf0043016fc03bc05bf07eb016fc2fb405bf068b036940b16190602c5837b80b16167e02c5821c80b16079e02c581e880b160a1e02c5845f80b16011202c5802480b160e2a02c5864480b160df202c5849080b160e0202c5804580b16191a02c5851880b1606d202c5808b80b16021202c5807180b16011e02c581e580b1605e602c5829380b16079a02c5842280b16053a02c5808080b16104202c5833f80b1617a602c5844880b160fa202c582b080b16086e02c5816280b7e11ea02df83a380b7e081a02df861b80b7e170a054a8162c0f2c058b01010162c0f3c058b0b3f0162c0f44058b050f0162c045c058b04390162c22fc058b03270162c1064058b05870162c20e414d5) (ReplayFast.packedGroup 3 0x3cf009ec2cfc027b03d1009ec143c027b0117009ec044c027b0109009ec022c027b0087009ec0f2c027b02f3009ec149c027b0439009ec0f34027b0243009ec2494027b013d014ec0a74057303b1015cc0ed4057303b9015cc0ef4057303c1015cc329c05730c93015cc0a641929029d829380a76124a029d859f80a760fae029d81e780a7607a2029d828780a76022e029d804580a760112029d821c80a76117e029d81e680a760796029d85eb80a76075e029d820c80a761462029d802480a760536029d838a80a760a96029d84a580a760b22029d845480a7603ca029d802180a7601de029d814e80ae6185202b9815c811be0cba06d2820cc320c083306f7020cc149c08330925020cc0f3c0833))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26981e7809a607a202698287809a6011602698043809a60102026981e5809a605e602698293809a60872026981e6809a607e6026985b8809a60c8a02698490809a60c86026985bd809a6043a026984b5809a6152602698021809a600ba0269802f809a6084e02698436809a615a602698567809a2027b000b009ec0f0c027b03bf009ec0eec027b) (ReplayFast.packedGroup 1 0x26985eb809a60e16026981d8809a6076a026981dc809a6077a026981e0809a6082e0269859f809a60fae026984da809a61906026981db809a6076602698324809a60b12))))
def a1 : List (Nat × Nat) := [(5,0xd601c407f03f41e20ce0570200082030), (10,0x1abc2f012e09403f816e08003c813c07c03701800bc052011), (158,0x1ac03880fe078833815c08002080c005e011), (308,0x31b07101fc0fc078838010004f02080c005e010), (354,0xc6c5d10e203f81fa0f1070033415c0ad0400104060011), (367,0x3880fd076033415a09d), (518,0x5d00e203f81c00ae04001e409e04101800b805a011), (521,0xe046af0e204780c2054027808003e011), (524,0xc6c5d00e203f81f80f107002b810004101800bc058011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x561845f81586079a056181fd8158612d60561801e8158617ea05618312815860f9605618310815860c2e0561860a81e2a080b03b10202c0ed4080b03b90202c0ef4080b03c10202c149c080b04390202c2cfc080b02bf0202c26cc080b0a330202c1e2c080b0adb05f8407de0a0201f7808e807de049e01f781e7807de167e01f781e8807de0a1e01f78045807de011201f7803f807de087201f7845f807de079a01f781e5807de048601f780fb810161462040583f7810160092040583a481016191a0405838a8101619120405837c810160396040581ba810160782040581de810160772040581da810160a9a040581ad81016092a040584b6810160d5e0405825c8101604360405802181016063a0405826c81016080a05618578815860cd20561810381f12092b0c83024ac1bdc092b03d1024ac2cfc092b0439024ac0f3c092b050f024ac22fc092b0089024ac0124092b0715024ac3224092b06f9024ac04d4092b008b024ac1d24092b0a31024ac0d9c092b0721024ac0f2c092b02f3024ac0f34092b020d024ac004c092b08a7024ac1f4c092b0b27024ac19e4092b0453024ac0d04092b020b024ac1544092b01bd025440dd6117e037581e780dd6167e037581e880dd60a1e0375804480dd600920375838a80dd601160375864680dd619060375837b80dd6126e0375848780dd6049e0375808480dd60102037581e580dd605e60375829380dd608720375814d80dd6159a037581e380dd608de0375832e80dd6152a0375859080dd609e2037584e182e2a03ef0c8300fbc1bdc03ef011d00fbc23cc03ef093700fbc243c03ef03c300fbc0f3c03ef0b3f00fbc0f4403ef050f00fbc044c03ef008b00fbc021c03ef008500fbc020403ef007f00fbc0f2c03ef02f300fbc149c03ef043900fbc22fc03ef024300fbc148403ef03b900fbc0ef403ef03c100fbc105c03ef05b900fbc111403ef08df00fbc0f5c03ef0beb00fbc0f6403ef02bf00fbc162403ef096700fbc28cc03ef04f100fbc2b6c03ef01f701bac1be406eb057101bac187406eb05f30349407de09e201f781e8807de06ce01f78280807de11e601f7849b807de0e4201f78487807de077e01f781dd807de076e01f78225807de079a01f781e5807de039601f78573807de124201f7809a807de0e0201f78398807de07b601f780d5807de177e01f780fb80dd60a7e037581a480dd60f260375845280dd61352037580d280dd6031a037580ce8239a0693034901bac0cfc06eb012101bac0d5c06eb04a901bac0dd40a0501f78479807de039601f785df807de03aa01f781a2807de097601f7810f807de02d201f780f8807de03ee0495832c8239a068b021b01a2c0104068b005d01a2c1824068b042b01a2c0824068b078f01a2c2294068b0345024a41116078204458641811160dee044581e781116167e044581e8811160a1e044580408111607960445817981116088a0561815c8158609e20561823782a520a4303b50290c325c0a43021d05f0413c607a204f18106813c6003604f182cf813c60df204f180e5813c6124204f1809a813c6114e04f18380813c6042206088222c0ae4088b046f0222c24dc088b03c70222c320c088b06f70222c1404088b07210222c0f3c088b0b3f0222c0f44088b050f0222c044c088b03cb0222c0bcc088b05270222c10e4088b08bf0222c13ac088b06f90222c072c088b09210222c1c04088b04db0222c01ac088b010d0222c111409e307fd04584136e065a04db826d813c6118604f18118813c607c604f180d481e5209d7032d0275c0f3c09d70b3f0275c0f4409d7050f0275c044c09d701090275c022c09d700850275c0f2c09d702f30275c22fc09d703cd0275c20f409d708170275c187409d704f10275c216409d704db0275c13ac0b39046f849b811be078e046f8641811be0dee046f8390811be121e046f81e7811be167e046f81e8811be0a1e046f8089811be0212046f8040811be0796046f8179811be079a046f84dc811be0fda046f8213811be041a046f800d811be0026046f800c811be0df2046f8515811be0396046f8490811be026a046f8453811be0e02046f8108811be164e046f8065811be16e6046f8304811be045a046f84ed811be0c5e04088213c320c084f06f70213c0f3c084f0b3f0213c0f44084f050f0213c022c084f00810213c0f2c084f02f30213c25b4084f06f30213c0eb4084f03af0213c1be4084f0a2b0213c2484084f078b0213c0a740e0103af808480ebe011603af804280ebe00fe03af821c80ebe079a03af81e580ebe167e03af841e80ebe102e03af864480ebe177603af806e8163a05730417015cc320c057306f7015cc0f3c05730b3f015cc0f440573050f015cc04240573008b015cc0214057303cb015cc0bcc05730589015cc259c057303f3015cc0a7405730701015cc2484057306f9015cc006c04d1029d81e780a76167e029d81e880a760a1e029d808480a760116029d804080a760a4e029d821c80a760196029d834080a761162029d83108175a04d3083d0134c256c13bd011d81e180476077e011d81dd80476079e011d859f8047607a2011d828780476022e011d8089804760212011d804380476010a011d80408047600fe011d8041804760a4e011d821c8047617ae011d808e809a60016026983eb809a6027a02698296809a607fa026982a1809a60762026981dc809a60e16026981de809a6124a0269865b809a607820269820b809a6194e026982dc809a61926026982068323a027b0b3f009ec002c027b07d7009ec1624027b03c3009ec0efc027b03bb009ec0edc027b03b3009ec0f3c027b03d1009ec143c027b0081009ec0f34027b03cb009ec090c027b0c83009ec2f5c027b013d0134c179c04d3070b0134c192404d309b50134c0eb404d303b10134c30ec04d303b50134c0ee404d303bd0134c0f0404d303ef0134c09a4053b0235014ec2464053b090d014ec3014053b0643014ec1914053b0ad3014ec1acc053b0025014ec1b740cf5) (ReplayFast.packedGroup 3 0x59581e8816560a1e059580898165602120595804581656011205958043816560b120595843081656080a059581f98165613b2063c82c5c320c0b17043102c5c0ecc0b1703cf02c5c2cfc0b1703d102c5c143c0b17011302c5c04240b17008b02c5c02240b17008702c5c0f2c0b1702f302c5c10e40b1703cd02c5c090c0b17096d02c5c1bc40b1703ed02c5c10140b1703c702c5c0cb40b17056102c5c1fbc0b17004902c5c1abc0b17061302c5c19740b1704b902c5c010c0b17005f02c5c13640b1708b902c5c14740b1700f901c8415860762056181da815860772056181de815860782056181e781586167e056181e8815860a1e056180848158601160561804381586079605618179815860872))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d1011ec0f3c047b03cd011ec0f2c047b03fb011ec25ac047b0625011ec1f2c047b0c9f011ec0f6c047b01ab011ec2b0c047b09a9011ec08b4047b018d011ec239c047b023d02e0c193c0b83079902e0c0f8c0b8309bb02e0c22cc118505958641816560862059581d881656076a059581dc81656077a059581e081656082e059581e781656167e) (ReplayFast.packedGroup 1 0x11ec0ec4047b03b5011ec0ee4047b03bd011ec0f04047b0501011ec23cc047b03c3011ec0efc047b03bb011ec0edc047b0113011ec0424047b0087011ec22fc047b))))
def a2 : List (Nat × Nat) := [(142,0x6b00e203f81e20e40570200082030), (158,0xd601c407f03c419c0ae040010406002f), (251,0x6b02e807101e20e4070033c15c08002080c005e011), (286,0x1ac0ba21c40a083fc1e20e4070037819e09c04702000fa07901800b0038011), (308,0x3811abc388178097047810007903080e006002f010007c02200e), (334,0xaa81c404001e40c204101800bc032011), (348,0x1da8d5e5d00e2038010007902080c005e011), (418,0x15502300e806f033c1920be05c02dc15209f04d00e006e02f0138080032011), (420,0x1f80f807202f01700b20568274134085), (442,0x6af2e807101fe0f1070033c10004101800bc05a011), (471,0x76b2e807102820fc07c0184082030017807c02200e), (514,0x76a2e8969cafc1c409704b025007002080c005e011), (531,0xed66af2e807101f80f804001e40c204101800bc02200e), (546,0x1ac0d0e5d00e203fc1e20ee070033c10007902080c005e011), (567,0xed66af2e807101fe0f106782000f206102080c005e011), (586,0x6ae2e807101fe0f106f020008203001780b402200f), (621,0x6b034385f01e20ee06f033c17c0bb04f827410007d03d01e409c03c), (629,0x6af0e2038010007d03c8180082030017807c02200e), (632,0x2e8155038811807f833c13a038017808002200f), (656,0xc685d00e205041e20ae04e80f807003001780b0040011), (688,0xbf45d12bf07101e208003e81e408203001780b0044011), (709,0x17e8ba21c407e03c413808003f01e409c04101800bc02200e), (714,0x76a2e887101f80e004e02000f207002080c005e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37801e800de0c4a003784e0800de00a60037857a800de0642003781d3800de0596003784c6800de0c8600378490800de0c8a0037841f800de103a003783e7800de006e02dd816e815f60b0206fe807cc2f5c01f3070b007cc0f3c01f30b3f007cc0f4401f3050f007cc044c01f30109007cc022c01f303cb007cc0bcc01f30439007cc0f3401f30243007cc08f401f303c7007cc0cb401f300fb007cc184401f30049007cc197401f306af007cc110401f304b9007cc010c01f3005f007cc136401f30447007cc147401f300f901c8408f617ae023d8385808f60762023d81da808f60772023d81de808f60782023d820b808f61906023d81d9808f60c92023d81e7808f6167e023d81e8808f60a1e023d8084808f60116023d8042808f60796023d8179808f60a4e023d821c808f6079a023d8121808f6057e023d82c4808f61466023d81f9808f60b2a023d84b5808f60d5e023d802f808f612b6023d84ef808f60c8a023d8490808f60c86023d8065822c203ef072100fbc0f4403ef03cd00fbc070c03ef01fb05e34058e023a016384798058e126e016383908058e121e016381e18058e077e016381dd8058e076e016381d98058e079e0163859f8058e07a2016382878058e0226016380468058e0116016380448058e0796016381798058e08720163845f8058e03ee016381d88058e076a016381dc8058e077a016381e08058e082e016382dc8058e11be0163811e8058e07ae016381ec8058e057e016382c48058e10c2016382cb8058e1466016382c68058e07e6016382e08058e00920163832e8058e0cea0163838a8058e07ca016382be8058e0d12016381f08058e0bea016380218058e07c6016380f88058e03b2016381088058e0976016383b88058e041a016386298058e02c604de82e0c0ec40b8303b502e0c0ee40b8303bd02e0c0f040b83090f02e0c0f5c0b83058902e0c16340b83041702e0c16e40b8308df02e0c24dc0b8303d902e0c0ecc0b8303cf02e0c2cfc0b8303d102e0c143c0b83011302e0c022c0b83008902e0c021c0b83008102e0c0f2c0b83024302e0c0fec0b83096b02e0c2fcc0b830aeb02e0c1e2c0b830a9d02e0c1a140b8309bd02e0c0bbc0cbd023d81d8808f6076a023d81dc808f6077a023d81e0808f60a02023d8479808f6126e023d8390808f6049e023d81e1808f6077e023d81dd808f6076e023d81d9808f6079e023d859f808f607a2023d8287808f60226023d8044808f60796023d8179808f6117e023d81e6808f6047a05c1820a81706041a05c1800d817060b82060581e3818160ba2060583028182e1462060b80248182e0e2a060b82cf8182e18a6060b83818182e05ae060b84dc8182e0cf2060b801482fa20c0b00130302c006c0c0b020d0302c0ec40c0b03b50302c0ee40c0b03bd0302c0f040c0b05010302c0efc0c0b03bb0302c0edc0c0b03b30302c0f3c0c0b0b3f0302c0f440c0b050f0302c044c0c0b01090302c02340c0b00870302c0f2c0c0b02f30302c10e40c0b08bf0302c0f340c0b03fb0302c25ac0c0b003d0302c2fd40c0b06250302c1f2c0c0b0c9f0302c185c0c0b03db0302c06ac0c0b0ac30302c08b40c0b07030302c26e40c0b0c170302c305418a505d180e581746026a05d1826d8174609be05d181258174602b6097882e0c0efc0b8303bb02e0c0edc0b83024f02e0c24dc0b83050102e0c10540b83001b02e0c08340b8303b102e0c0ed40b8303b902e0c0ef40b8303c102e0c105c0b8303b302e0c0f3c0b830b3f02e0c0f440b83050f02e0c044c0b83010902e0c022c0b83008902e0c02040b8303cb02e0c0bcc0b83058902e0c21840b8303f302e0c27640b8305c102e8c25d40ba307a702e8c24840ba30a7702e8c26c40ba3068102e8c009c0cf105c181d881706076a05c181dc81706077a05c181e08170610c205c1815e81706082e05c1847981706077e05c181dd81706076e05c181e781706167e05c181e8817060a1e05c1808481706011605c1804381706117e05c181e681706079605c181218170607f605c184b58170617ea05c18312817060f9605c1864f81706182605c181f28170607b605c180e58170607d205c180d581706031a09a8820ac0f3c082b0b3f020ac0f44082b050f020ac044c082b0109020ac022c082b03cb020ac0bcc082b0439020ac0f34082b0243020ac1704082b03c7020ac0cb4082b00fb020ac1fbc082b0049020ac1abc082b0613020ac1974082b04b9020ac010c082b005f020ac1364082b08b9020ac1474082b00f901c8403ee079e00fb859f803ee07a200fb8287803ee022600fb8084803ee011600fb8043803ee0a4e00fb821c803ee117e00fb81e6803ee079600fb8121803ee12d600fb801e803ee0c4a00fb83e5803ee088200fb82ca803ee0c5600fb8035803ee00a600fb82e8803ee118600fb826c803ee01f6041482e0c0ec40b8303b502e0c0ee40b8303bd02e0c0f040b83041702e0c0ecc0b8303cf02e0c2cfc0b8303d102e0c143c0b83011302e0c04240b83008b02e0c02240b83008502e0c0f2c0b8302f302e0c149c0b83043902e0c090c0b8302bf02e0c16240b83086102e0c28cc0b8303f302e0c27640b83026902e0c16540b83096b02e0c2fc40b8306af02e0c1e9c0b83092102e0c29dc0b8300cb045841656079e0595859f8165607a2059582878165602120595804581656010e059581e58165605e6059582938165608720595845f81656079a0595801e816560c4a059583e582af2047b03b1011ec0ed4047b03b9011ec0ef4047b03c1011ec1404047b0937011ec093c047b03c3011ec0efc047b03bb011ec0edc047b03b3011ec0f3c047b0b3f011ec0f44047b050f011ec044c047b0089011ec0f2c047b02f3011ec22fc047b0243011ec320c047b058b011ec0834047b001b011ec18ec047b01cb011ec1654047b03c7011ec08f40b830a3102e0c01240b83071502e0c167c0b83078b02e0c0fb40b8306f102e0c0b5c0b83027b02e0c19e40b8309b902e0c00a417d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x313849b80c4e0a02031380fb80c4e121e031385eb80c4e15a60313807c80c4e041a0313838580c4e0762031381da80c4e0772031381de80c4e07820313820b80c4e07a20313864180c4e07660313832480c4e06ce0313847980c4e079e0313859f80c4e0a1e0313804780c4e0112031381e580c4e05e60313829380c4e08720313847080c4e117e031382c480c4e10c2031384da80c4e07e60313801b80c4e12d60313802480c4e05ba0313832280c4e0c0e0313841f80c4e0c860313817080c4e067a0313833c80c4e09f20313856580c4e08a60313810580c4e0d5a031381f180c4e07ca031380d480c4e1766031380de80c4e0952031382cc80c4e042a031385be80f8205bb0bd7016ec1c2c05bb03b1016ec0ed405bb03b9016ec0ef405bb03c1016ec105c05bb0c83016ec192405bb0721016ec0f3c05bb0b3f016ec0f4405bb050f016ec042405bb008b016ec020405bb03cb016ec0bcc05bb0527016ec10e405bb08bf016ec248405bb0135016ec137c05bb0643016ec084405bb09b1016ec1f0c05bb00cb016ec13e405bb0313016ec2cec09fd003782c4800de079e0037859f800de07a200378287800de022600378084800de17ae00378385800de0762003781da800de0772003781de800de078200378430800de13b2003784da800de0bce003781d6800de190600378324800de011e00378046800de011600378043800de0102003781e5800de05e60037821c800de11c20037845f800de079a) (ReplayFast.packedGroup 0 0xc4e0786031381df80c4e0776031381db80c4e049e))))
def a3 : List (Nat × Nat) := [(27,0xed45d20e203f01f008003c818408203001780a402000f), (124,0xbf41c407e03c41c008003f01e409c04101800bc02000e), (125,0xbf45d10e203c410007e03e81e409c04101800bc05800e), (177,0x35807101e20e4070033c15c08002080c005e011), (251,0x3880ff07883901c20cf), (286,0xed45fa0e203c41c008003f01e409c04101800bc02000e), (366,0x1d00ba41c407f833c13e08e04001e40c204101800bc05a010), (393,0x3b51ac03880ff078839019e08002080c005e010), (522,0x2fd17443880fc078838013a08003f01e409c04101800bc02200e), (736,0x2fd17443880ff07882000f006102080bc058011), (744,0x1ac0d0e17c07f83c41dc0cf05f02ec16e09f04e823810007d03c8138078037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60d0053c1bbc014f03db0053c0eb4014f01b30053c0064014f03c70053c029c01df0561061f4029e0a4e00a7845f8029e079e00a785eb8029e044200a785188029e009200a783a48029e155600a783c58029e0e2a00a782158029e047e00a7800382892003303b1000cc0ed4003303b9000cc0ef4003303c1000cc0edc003303b3000cc307c15410013849b8004e121e001381e18004e077e001381dd8004e076e001381e78004e167e001381e88004e0a1e001380458004e00fe0013821c8004e0796001380098006607ae0019815f800660b120019800c8029e076200a781da8029e077200a781de8029e078200a781f78029e082e00a785198029e0b1a00a7800f8029e0b7200a781f98029e11be00a780608029e0b8200a781ec8029e0b1e00a784b98029e009200a7832e81f7a00330013000cc0f5c00330589000cc0f3400330439000cc320c00330ae1000cc0f3c00330b3f000cc0f440033050f000cc038c0033008b000cc0f2c003302f3000cc0064014f0b850053c1bcc014f03ad0053c05e4014f04170053c16e4014f03f30053c237c014f0b710053c0304014f03d90053c1be4014f069f0053c24840e0100198045800660112001981f7800660a96001981de800660536001981dc81482002703c30009c0efc002703bb0009c0edc002703cf0009c2cfc002703d10009c143c002701130009c04240027008b0009c02240027007f0009c0f2c002702f30009c10e4002708bf0009c0f34002702430009c004c003303b1000cc0ed4003303b9000cc0ef4003303c1000cc0fbc00330b85000cc0064014f03c70053c0cb4014f00a70077c28c401df07ef0077c012401df07490077c164401df06130077c197401df07150077c010c01df005f0077c1dac01df08b90077c147401df00c10077c0e4401df097302014029e065a00a7800f8029e076200a781da8029e077200a781de8029e078200a781e78029e167e00a781e88029e0a1e00a780898029e021200a780458029e010e00a7803f8029e079600a781798029e087200a7845f8029e079a00a781218029e190600a784b58029e007a00a783388029e0c4a00a783e58029e088200a783108029e0c2e00a780778029e0ed600a780358029e018200a784618029e0bde00a782de812ca0033001f000cc0ec4003303b5000cc0ee4003303bd000cc0f0400330417000cc0edc003303cf000cc2cfc003303d1000cc143c00330109000cc022c00330087000cc01fc003303cb000cc0bcc00330439000cc0f34003302bf000cc162400330a33000cc1634003303f3000cc03040033058f000cc0064014f096b0053c2a4c014f00490053c25cc014f005f0053c1f7c014f07d10552400660ce20019831281caa002703cf0009c2cfc002703d10009c143c002701090009c0224002700810009c0f2c002702f30009c10e4002708bf0009c320c002706f70009c029c0027001f0009c006c00270013000cc006405ab03ef016ac152c05ab06f9016ac28ac05ab03bd016ac248405ab03b9016ac1c0405ab0521016ac012405ab07d3016ac1c5405ab0679016ac167c05ab0027016ac1a04152900a786418029e0dee00a781e78029e167e00a781e88029e0a1e00a780848029e011600a781e58029e05e600a7821c8029e12da00a783798029e075a00a780bc8029e082e00a7815c8029e078e00a782138029e152a00a783f18029e07e600a782758029e11ee00a7837c8029e124200a783808029e014e02d581f780b56077a02d581dc80b560a4202d583ea80b5611c606868053c0f3c014f0b3f0053c0f44014f050f0053c022c014f03cb0053c0bcc014f05270053c10e4014f08e10053c22fc014f03130053c0b54014f04550053c1884014f062b0053c175c014f07a50053c10ac014f07770053c029c0a31045581e781156167e045581e8811560a1e04558089811560212045581e58115605e60455829381156079a0455802f811561162045583e8811560fe207fc816ac0b5408a9031381e780c4e167e031381e880c4e0a1e0313804580c4e0102031381e580c4e05e60313829380c4e0872031381e680c4e0e360313861080c4e0c560313802e8182202f30c8300bcc1bdc02f3008b00bcc022402f3007f00bcc0f2c02f302f300bcc10e402f308bf00bcc0f3c02f303cd00bcc2cfc02f303c100bcc152c02f303bd00bcc0ee402f303b500bcc148402f30a3100bcc1fbc02f3004900bcc1d2402f3059100bcc1e2c02f3054d00bcc1c5402f3021b00bcc19cc02f3035b00bcc10ac02f3054100bcc082402f30af100bcc1e3c0f890163808e8058e11e60163849b8058e0e42016384878058e049e016381e18058e077e016381dd8058e076e016381d98058e079e0163859f8058e07a2016382878058e0226016380468058e0116016381e58058e05e60163821c8058e117e016381e68058e0486016386418058e17ae016382808058e03ee016380b1805e60e1601798324805e615a6017981d8805e6076a017981dc805e6077a0179807c805e6041a01798189805e6078e01798196805e60ba201798322805e6004201798011805e602f204f98024813e60c2604f9832e813e605c204f98160813e6153604f9816b813e605b204f98161813e6062204f983fb813e60cf204f982b7813e601ee04d48160c1bc4058308550160c0b3c058302c1027cc17d412bd02e1847080b86117e02e1841f80b8605c204f985658100202f3011d00bcc24dc02f303c700bcc2f5c02f3070b00bcc0ec402f303b500bcc0ee402f303bd00bcc0f0402f302bb00bcc320c02f303c300bcc0efc02f303bb00bcc0edc02f303b300bcc192402f301f700bcc140402f303cf00bcc2cfc02f303d100bcc143c02f3011300bcc042402f3008b00bcc021c02f308bf00bcc0f3402f303cb00bcc090c02f303fb00bcc25ac02f30bfd00bcc189402f307cb00bcc143402f309b900bcc1fb402f303db00bcc06ac02f30ac300bcc14c402f30b0f00bcc22cc02f3023f00bcc230c02f303e300bcc05e41945) (ReplayFast.packedGroup 3 0xef8324803be079e00ef859f803be07a200ef8287803be011600ef8043803be010200ef81e5803be05e600ef8293803be087200ef82c4803be136a00ef81f9803be16e200ef8322803be124200ef8321803be019600ef85bd803be116200ef810e82a4a014f01630053c0474014f08f30053c24dc014f07210053c0f0c014f03bf0053c0eec014f03b70053c0ecc014f03cf0053c2cfc014f03d10053c143c014f008b0053c0224014f00870053c0204014f007f0053c0f2c014f02f30053c10e4014f03cd0053c320c014f00130053c07ec014f0cb30053c2f1c014f03b10053c08cc014f01c70053c0ed4014f08170053c0ee4014f063b0053c0ef4014f09190053c0fbc014f063f0053c2e14014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8bf016ac0f3405ab03cb016ac090c05ab03fb016ac25ac05ab0bfd016ac00f405ab0625016ac1f2c05ab0b71016ac148c05ab0645016ac01ac05ab0053016ac248405ab08c3016ac17bc05ab0643016ac179405ab0329041c403be17ae00ef8385803be076200ef81da803be077200ef81de803be078200ef820b803be190600ef81db803be0766) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x439016ac0f3c05ab0b3f016ac0f4405ab050f016ac022c05ab0b85016ac320c05ab0bd7016ac0edc05ab03b3016ac192405ab070b016ac044c05ab0109016ac021c05ab) (ReplayFast.packedGroup 0 0x5ab032d016ac03bc05ab))))))
def a4 : List (Nat × Nat) := [(9,0x35807101fe0f1070033815c08002080c005e011), (12,0x3b518d8ba21c409704b025011807882780700300100078032011), (83,0xd601c4078839015c08002080c005e011), (119,0x3b518d83880f107002000f204f02080c005e010), (177,0xd601c4078839019e0ae040010406002f), (188,0x3571740afc1c40a083c419c0ae02080c005e011), (352,0x2e9155438813609702400d406401c00c005e02a0110040014006), (362,0xc6c1c4078838015c08003e81e409e04101800bc058010), (368,0xaa81c40a081d007003001780b404001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698060801a6002e00698380801a612420069837c801a6003a0069806a801a60b1e0c86800bc0f3c002f0b3f000bc0f44002f050f000bc038c002f0b73000bc032c002f00d104e440046014e001182a1800460772001181de80046078200118641800460786001181df800460776001181fe8004607620011837b8004617ae0011838580046023a0011847980046126e0011848780046079e0011859f8004607a2001182878004602260011808480046011a001181e58004605e60011821c80046079a0011803480046078e001181968004602fa00118309800460cba00118086800460df2001180088005e0ed60017830c8005e0206001781468005e17760017845c8005e0a3a001781ad8005e045e001783b68005e07b6001781088005e11320017808d8005e067a04708008c2f5c002303b10008c1c2c00230a310008c24dc002303c70008c1404002303bd0008c0f04002303d10008c320c002306f70008c0d9c002308f30008c243c002303c30008c0f3c00230b3f0008c143c002301130008c04240023008d0008c0224002300810008c01fc002303cd0008c26e4002307f70008c0f8c002301a90008c017c0023020d0008c005c0023001100dac2ecc036b022d00dac0d04036b01bd00dac305c036b099d00dac1bcc036b03ad00dac1e2c036b074b00dac0314036b03dd00dac1c04036b03db00dac04ac036b035d00dac06d4135d005f81e78017e167e005f81e88017e0a1e005f81e38017e0cba005f80898017e0c26005f85eb8017e0762005f83858017e1462005f81de8017e0782005f86418017e0dee005f80848017e0112005f80438017e010a005f80408017e00fe005f81e58017e05e6005f806d8017e0c5e005f83798017e075a005f83c58017e0e96005f83808017e018a005f81ed8017e05aa005f82a68017e0f96005f802f81f02018b00c502ee40b56067a02d581e680b5606ba02d580d480b56078e02d581e780b56167e02d581e880b560a1e02d5808980b56021202d5804680b56079602d5817980b56087202d5845f80b5603aa02d5808d80b56057a02d5808180b56177602d5845c80b56045e02d583b680b5604220470815ec0cf4057b0367015ec22cc057b0747015ec14bc057b09db015ec08c4057b022f015ec2674057b057b03e6404360a02010d81e0804361906010d837b804360e42010d81e780436167e010d81e8804360a1e010d8089804360796010d8179804360a4e010d821c80436117e010d80e5804361242010d826d804360e02010d812580436021a02bd83fe80af612f202bd8123820d202fb050100bec0ef402fb03c100bec105c02fb03b100bec24dc02fb072100bec243c02fb03c300bec0efc02fb03bb00bec044c02fb010900bec021c02fb008500bec22fc02fb044b00bec0f4402fb03cf00bec0f3402fb03cb00bec2f8c02fb054f00bec189402fb07cb00bec327c02fb03db00bec06ac02fb016300bec1be402fb014700bec0fcc02fb050100bec0aec02fb03cf00bec0f2c02fb09b900bec1fb402fb053100bec036c02fb020d05614051e0356014785878051e11660147811f8051e1186014782978051e07c6014781188051e024a014784888051e090a014782468051e03d6014780cb8051e02fa014782898051e028e0788806dc0f3401b703cb006dc26ec01b709ad006dc018412b5005f81e38017e079e005f859f8017e07a2005f82878017e0226005f80848017e010a005f821c8017e117e005f81e68017e0796005f802e8017e00be00db84d68036e0f0600db85dd8036e116600db806d814ba02c7036700b1c23cc02c701cb00b1c04d402c705d100b1c2efc02c7034903c9401a60a0200698053801a60a86006981dc801a6077a006981e0801a6082e00698641801a60786006981df801a60776006981fe801a607620069837b801a617ae00698385801a6023a00698390801a6079e0069859f801a607a200698287801a6022600698084801a601c600698044801a6010e00698042801a60102006981e5801a605e60069821c801a6117e006981e6801a60b1200698430801a612ce006981f9801a6057a006984ec801a602c6006983a5801a60e02006981ae801a6067a00698490801a60df20069814a801a613ae006984ef801a6101200698643801a6041a006981ed801a60a3e006980d5801a615860069803480b56036a02d581cc80b56042202d5802e80b5608e202d583e080b560236054c814ac23cc052b022d014ac2774052b095b014ac23c4052b023b014ac091c052b005f014ac25e4052b07c1014ac07c4052b054d014ac239c052b0901014ac2d840921016382808058e0a86016381dc8058e077a016381e08058e082e0163815d8058e0786016381df8058e0776016381fe8058e07620163849b8058e0e42016380848058e011a016380438058e010a016380408058e07a2016381e78058e079a016381e58058e17c60163814a8058e0c4a016383e58058e193e016381f28058e07b6016381f48058e03d6016385858058e0a260163810d8058e02ae0163830b8058e02c602d5837c80b56158a02d5822e80b56103a02d5838080b560ae202d5829880b56158202d584cf823a202c701ab00b1c0f4402c7036700b1c24dc02c7090f00b1c112c02c7013500b1c0d24160500a7808e8029e126e00a783908029e121e00a781e18029e077e00a781dd8029e076e00a781d98029e07a200a781e68029e079600a786418029e17ae00a7859f8029e02c600a7805380b560e1602d5832480b5615a602d581d880b56076a02d581dc80b56077a02d581f780b5601de02d580fd80b56121a02d585e380b560c8a02d5811980b56004a067a8077c320c01df0bd70077c0edc01df03b30077c192401df03cf0077c2cfc01df03d10077c143c01df01130077c042401df008b0077c10e401df03cd0077c0f2c01df00ef016ac0f1c05ab032d016ac0b54062705910189c184c0627065d0189c010c0627005f0189c108c0627081b0189c2dc4062706430189c24840c89) (ReplayFast.packedGroup 3 0x68700dac0f9c036b010300dac18a4036b0bbb00dac05a4036b07fd00dac087c17a9017d81e5805f605e6017d821c805f6117e017d81e7805f6079a017d859f805f6153e017d8001805f60a6e017d8313805f6087e017d829c81ff2005f03cf0017c2cfc005f03d10017c143c005f01090017c021c005f00810017c0f2c005f02f30017c149c005f04390017c2384005f08bf0017c090c005f00170017c26c4005f00cb0017c1a04005f08390017c1004005f05370017c276c005f08b10017c00bc02fb010300bec2f8c02fb08f705f7401a6082e00698641801a60dee006985eb801a60e16006981e7801a6167e006981e8801a60a1e00698042801a600fe006981e5801a60b12006984b3801a607e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d100bec320c02fb06f700bec0d9c02fb0bd700bec1c2c02fb072100bec243c02fb03cf00bec2cfc02fb050f00bec045c02fb011300bec042402fb008f00bec021c02fb008100bec10e402fb044b00bec0f2c02fb092100bec04d402fb070100bec00bc02fb029f00bec1e6c02fb03f300bec23dc02fb045900bec05f4036b0be300dac1974036b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3c300bec0efc02fb03bb00bec029c02fb03fd00bec0ec402fb054300bec0ee402fb03bd00bec0f0402fb001100bec14b402fb006900bec0f1c02fb032d00bec105c02fb) (ReplayFast.packedGroup 0 0x2fb011d00bec24dc02fb))))))
def a5 : List (Nat × Nat) := [(8,0x1ac03880f1072038019e0ae04001e4082030), (11,0xe046af0e202000f20610278104032011), (23,0x1abcc6c1c407c03c410007903a018409e04101800b8032011), (47,0xed668832e97e03880fc07c03c419e0cd04001e40c204101800b403e00e), (52,0xed46af2e807101c008003c813c082030), (83,0x6b00e203c41c80ae040010406002f), (98,0x5540880184092030016808003e011), (109,0xe046af0e205f02f011e04001f40f206101c008003e00e), (119,0x6360e203f01e20e005702000f204f02080c005e010), (134,0x1ac0d0e5d00e203fc1e20ee070033c13e08003e81e4082030), (163,0x1c0cd606870be03fc1f80f1067832416e0ad04e82000fa079033019007803b), (177,0x1ac0d0e17c07f83f01f00f1072033c1920be05d82dc1640ad04f827410007d03c8138078037), (190,0x1ac03880f1072038015c09f04001e4082030), (330,0x5f82aa05e025812807f83c41c80cf05f02ec16e08003c81840aa03b01c00dc05a011), (350,0x7030be05e01d00d006783341920bb054827413208003e81e40d406603200f0076038), (362,0xed67030e203f01f00f106783341920a904e82641000790350190082011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b00dbc0f2c036f02f300dbc149c036f03cd00dbc2f5c036f08f900dbc07dc036f01ad00dbc13ec036f03c900dbc08ec036f010100dbc2084036f067f00dbc131c036f032f03a34069617ae01a582f380696075a01a5859f80696086a01a582c480696187e01a582fc806960a4e01a586418069604b201a582ae80696123201a58486806960dde01a584d18190a02fb03cf00bec2cfc02fb03d100bec143c02fb043500bec047402fb0c0700bec2ce402fb058900bec178c02fb0bc500bec30fc02fb00a700bec17e402fb03cd00bec0f2c02fb017d00d2c2434034b01a500dbc0634036f07d700dbc0f1c036f072100dbc2ebc036f0bc700dbc08b4036f023300dbc205c036f0b1f00dbc0eec036f03b700dbc0ecc036f056100dbc1bbc075901a581e780696167e01a581e8806960a1e01a5808e806960bc601a580be80696121a01a5848c80696086a01a5860380696167201a582c480696178a01a5861f806960dd201a582fd80696022e01a5808480696011601a581e58069605e601a581e68069611f201a580fb80696035a01a581e4806960fae01a5808080696104201a5833f80696037601a58543806960e8e01a5865c80696100601a5819780696157201a5811780696060a01a583f080696181e01a581198069604e601a5841581ad202fb0b3f00bec10d402fb058900bec0f3c02fb03d100bec143c02fb011d00bec178c02fb0bc500bec0f3402fb03cb00bec320c02fb017d00d2c0634034b07d700d2c2ebc034b019500d2c1c84034b0bc700d2c08b4034b023300d2c205c034b0b1f00d2c18ec034b03bb00d2c0edc0765019581e880656079a0195839180656038e0bc680c6c0f3c031b0b3f00c6c0f44031b050f00c6c10d4031b011d00c6c301c031b0b3900c6c1624031b05e300c6c30fc031b00a700c6c1ba4031b011700c6c0424031b008b00c6c149c031b03cd00c6c0f2c031b024300c6c0934031b093700c6c21dc031b0af900c6c2084031b067f00c6c25ac031b074700c6c0edc031b080300c6c0cbc031b03bb00c6c2ae4031b03bf00c6c0c14031b055500c6c2654163d017d81e7805f6167e017d81e8805f60a1e017d821a805f6023a017d8603805f61672017d82c4805f60bc6017d85e2805f6187e017d8053805f60dd2017d808b805f60212017d8045805f60796017d8179805f60a4e017d821c805f6079a017d8641805f617ae017d8280805f611f2017d80fb805f6035a017d81e4805f60fae017d8080805f61042017d833f805f60e8e017d8608805f61006017d8197805f6076e017d8558805f61572017d828e805f60776017d811d805f6045e017d8182805f60aae017d828a805f608f2017d8607805f604ea017d80eb805f6038a017d855f805f611ce017d80c6826a2023b0435008ec1624023b0109008ec0f3c023b0243008ec2cfc023b0bf9008ec3034023b091505664029e010a00a780408029e00fe00a780418029e079600a781798029e0a4e00a7821c8029e079e00a781218029e190600a785eb8029e167e00a783858029e12e200a7837b8029e124a00a785518029e181a05e28008c0f3c00230b3f0008c0f440023050f0008c0214002303cd0008c0f2c00230c830008c2f5c002303c30008c0efc002303bb0008c0474002307210008c029c002303fd0008c0ec40023070b0008c1bdc0023001100bec07ec02fb097700bec07dc02fb091900bec2f1c02fb052d00bec1c0402fb023300bec00740cb500118053800460a86001181dc80046077a001181e080046082e00118641800460786001181df800460776001181fe8004607620011837b8004617ae0011838580046023a0011847980046126e0011848780046049e001181e780046167e001181e8800460a1e00118089800460112001180428004601020011803f8004607960011817980046117e00118008805f607ae017d8150805f6054e017d82c4805f610c2017d84b3805f602fa0195837c80656036a01958562806560a5a019583808065615da019582a7806560cba0195833a80656018a019583448065607ca019581ed8065607c6019581f0806560356019580f88065603b2019580ca806960ee201a5810f80696029601a5828f80696190e01a5811980696034a01b782c28126202fb054300bec0ee402fb03bd00bec0f0402fb03c300bec0efc02fb03bb00bec0ff402fb03b100bec038c02fb092100bec1c0402fb017d00dbc14b4036f00c1034f405f6077a017d81e0805f6082e017d8479805f60e42017d81e1805f60226017d8044805f6010e017d8040805f607a2017d81e7805f6079a017d8280805f60396017d80be806de0cba01b7833a806de0d1201b781f2806de07c601b781f0806de035201b783ca806de119a01b780de806de036e08e880bec072c02fb03b100bec248402fb070100bec0f4402fb013500bec0d9c02fb08f300bec24dc02fb072100bec243c02fb03bf00bec0eec02fb044b00bec0f3402fb03cb00bec2f8c02fb054f00bec180c02fb0a9f00bec0f6c02fb020900bec2efc02fb0349045240046014e001182a1800460772001181de800460782001181e8800461906001181e180046077e001181dd8004607fa001181d8800460dee001181b38004617ae0011838580046023a0011849b80046121e001181e780046167e0011828780046022600118042800460102001181e58004605e6001182938004608720011847080046117e0011822580046079a00118008805f60a5a017d8034805f6078e017d8196805f602fa0313837c80c4e119e0313863b80c4e036a031382ce80c4e045a0313835980c4e0a060313838080c4e06ba0313819e80c4e06ae0313810c80c4e0b060313820080c4e176a0313818280c4e00da0313841a80c4e00c2039e80dac2f5c036b070b00dac1be4036b001d00dac0f3c036b0b3f00dac0f44036b050f00dac0214036b043900dac233c036b007f00dac0f2c036b02f300dac149c036b08bf00dac0304036b00d500dac2fa4036b058f00dac31d410ad) (ReplayFast.packedGroup 3 0x1b785ed82c22031b062500c6c1f2c0c01017d859f805f60022017d821a805f60b12017d81e7805f607a2017d8287805f6023a017d82f1805f6178a017d861f805f6180e017d8053805f60212017d8043805f6010a017d821c805f6079a017d81e5805f61672017d80be80636034a018d83e380636036e018d80c6806f60fae01bd81e3806f60e4201bd85d7806f6178e01bd8116806f6046601bd858f806f6077601bd81db806f60bda01bd84b5806f60c4a01bd83e582bea036f03cf00dbc2cfc036f03d100dbc143c036f008500dbc0044036f011d00dbc178c036f043500dbc301c036f0b3900dbc05f4036f01a500dbc1f1c036f058900dbc2f14036f0c3f00dbc1ba4036f011700dbc0424036f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b78053806de022e01b78084806de011e01b78046806de011201b78043806de00fe01b78293806de087201b7845f806de079a01b78121806de108a01b78448806de0af201b78464806de17a601b783aa806de064601b780c6806de12d601b781fc806de009a01b7821e806de047e01b780f0806de11ca01b782a9806de0f4a01b78215806de001a) (ReplayFast.packedGroup 1 0x6de167e01b7821a806de0b1201b781e7806de07a201b78287806de023a01b782f1806de187e01b781e5806de079201b78080806de0fae01b785e2806de180e))))
def a6 : List (Nat × Nat) := [(8,0x35807101e20e40570200082030), (83,0x1ac4ba01c40a083c4082030), (142,0xd621c40a083c40c2041), (190,0xe203c41c80ae040010406002f), (198,0xd6217809402dc10007903500dc060029), (202,0x7102000ff07883901c209f), (210,0x358871023c0e10560104058010), (218,0x6af2e8071013c080030813c082030), (219,0x1ac4d125fa2bf15503880fe07883b81a008002080c0032011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db0016c00b400bb0043002ec010400bb005d0085c16b4021706090085c042c02af042b00abc1d0c02af05f300abc14e402af031d00abc14cc02af04dd00abc0bc409d1002d80d5800b6049e002d8280800b6079e002d859f800b607a2002d8287800b6011a002d8045800b60796002d8179800b60a4e002d821c800b611c2002d845f800b60486002d8310800b6157a002d8315800b6083e002d8108800b6005a0157821282c0a027703d1009dc0d9c02770527009dc249402770011009dc08dc027703cf009dc2cfc0277050f009dc022402770081009dc0f2c027702f3009dc10e4027708bf009dc112c027703cd009dc24dc027701db009dc0e2c027701bd009dc0f04027703bd009dc0ee4027703b5009dc1484027707ef009dc01240277051f009dc153402770c89009dc0d6c02770347009dc074c027706f9009dc0d5c02770ca9009dc123c02770723009dc248402770135009dc083c0277033f009dc23ac02770701009dc10a402770793009dc202c02770541009dc1ccc0277013b00abc06ac02af015700ecc1d4403b30c8500ecc07a4119501bd820b806f616ee01bd83f5816e202fb024300bec0f3c02fb0b3f00bec0f4402fb050f00bec021c02fb008900bec022c02fb03b300bec01b402fb058900bec004402fb023700bec22fc02fb017d00dec0ec4037b03b500dec0ee4037b03bd00dec0f04037b041700dec165c037b086100dec2ddc037b058d00dec0fcc037b01bd00ecc105403b301d900f8c012403e3051f00f8c25d403e3002700f8c314c03e30921053b40766076601d981d880766076a01d981dc80766077a01d981e0807660b2e01d98378807660b1201d982c680766048601d981e780766167e01d981e8807660a1e01d9804380766011201d980458076600da01d9808480766010201d9845f8076607f601d984b58076617ea01d98609807660f1601d984908076607d601d98065814da037b03cf00dec2cfc037b03d100dec143c037b01c500dec0d9c037b044b00dec0f34037b093700dec0e2c037b01bd00ecc0d7403b3033d01ab40716069601c581a38071607f601c583f780fe2037b03b100dec0ed4037b03b900dec0ef4037b03c100dec105c037b03cf00dec2cfc037b03d100dec143c037b008b00dec0224037b008700dec0204037b01bd00e2c25d4038b0027037e406f6117e01bd81e7806f607f601bd84b5806f617ea01bd837e806f60196053680bec004402fb03cf00bec2cfc02fb03d100bec143c02fb008b00bec022402fb007f00bec0f2c02fb02f300bec149c02fb043900bec22fc02fb03cd00bec2f5c02fb02b900bec0f0402fb03bd00bec0ee402fb03b500bec148402fb022100bec1fbc02fb004900bec1d2402fb051f00bec153402fb0c8900bec0d6c02fb034700bec1be402fb092100bec1c0402fb002700bec2a3c02fb059f00bec10ac02fb04bb00bec19a402fb021b00bec081c1601002781e78009e167e002781e88009e0a1e002780848009e0116002780408009e0796002781798009e0a4e0027821c8009e1362002780658009e0d020027833c8009e11620027801381aba018f03d10063c04d4018f07230063c0ef4018f03b90063c0ed4018f03cf0063c2cfc018f050f0063c1fbc018f054d0063c074c018f03470063c0f34018f035b0063c0d9c018f05270063c2494018f00810063c0f2c018f02f30063c112c018f09370063c0e2c018f0ca90063c123c018f03570063c23ac018f020f0063c0cfc018f0ab30063c1e4c018f080b0063c1504018f07330063c04ec018f01ab0063c055c018f07510063c3214018f01e9052a401b61906006d837b801b60862006d81d8801b6080a006d81da801b607da006d81dc801b60de2006d81de801b60b2e03c08008c0f3c00230b3f0008c0f440023050f0008c045c002301090008c0224002300870008c02140023007f0008c10e4002303cb0008c320c002300110036c10d400db05f70036c17e400db05890036c029c00db03b10036c047400db05e30036c30fc00db0bc50036c05f400db05590036c0ff400db03b30036c0eec00db03bf0036c06dc00db00c70036c155400db01bd0036c0f2400db07d70036c1d6c00db01bb0036c01b4038b0a6f00e2c1e2c038b04f700e2c2434038b06ef01d6406f6079e01bd859f806f607a201bd8287806f6079a01bd8390806f6175e01bd85e3806f6045a01bd811982c7a0377043500ddc162403770c3f00ddc22fc037703d100ddc0f3c037703cd00ddc0f2c0377024300ddc09340377087700ddc1d6c0377024b00ddc01ac0377010f00ddc18c40377018d00ddc154c0377096b00ddc147c154d01b782ac806de076601b7859f806de086a01b782c4806de187e01b782fc806de0a4e01b78641806de17ae01b782f3806de04b601b781d6806de123201b78486806de0dde01b784d18190a018f00110063c10d4018f05890063c2cfc018f03cf0063c0f44018f050f0063c0474018f05e30063c07dc018f07d70063c06b4018f08f90063c029c018f03b10063c05f4018f03fd0063c0eec018f03bf0063c1564018f0bc50063c0224018f05270063c22fc018f0bd70063c031c036f01bb00dbc062c036f03fb00dbc2aac036f023f00dbc075c036f01e100dbc239c036f055300dbc08e4036f05c500dbc2254036f02e303004062e07a2018b81e78062e03c6018b865c82bf2018f00110063c10d4018f05890063c2cfc018f03cf0063c0f44018f050f0063c0474018f05e30063c07dc018f07d70063c0f24018f01ad0063c23e4018f00a70063c0ec4018f017d0063c0ff4018f03bb0063c0efc018f05f90063c1564018f03b30063c1bc4018f0bc50063c30fc018f01170063c0424018f00850063c0f2c018f02f30063c320c018f09650063c0fb4018f01b70063c09c4018f091f0063c09dc018f05350063c208c018f05790063c08b4018f03310063c204c018f00c700c5c240c03170ab100c5c08bc0317027d00c5c2a640317023b00c5c129403170b0d00c5c062c11d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d8287800b6010e002d8044800b60116002d81d9800b600da002d8293800b6124a002d8008800b6046e002d8089800b600fe002d821c800b6117e002d81e6800b60796002d809d800b6005a010b85188042e0fde010b80248042e0e92010b814d8042e0a3e010b81e08042e1912010b81de8042e0df2010b81dc8042e1242010b81da8042e0e02010b82a68042e06b6010b802e8042e187a010b85ec8042e16fe010b85488042e191e010b833a8042e0396010b83118042e092a06ae802ec0f0400bb059f002ec10ac00bb06e1002ec1cc400bb0209002ec154400bb078d02a0400b60486002d81e7800b6167e002d81e8800b60a1e002d8043800b60112002d8045800b6077e002d81dd800b6076e002d81d9800b600da002d8280800b602fa002d809d800b60b12002d8293800b6124a002d8008800b6046e002d8089800b60102002d81e5800b605e6002d821c800b6117e002d820c800b60a42002d81dc800b6077a002d81e0800b6082e002d84b3800b60b72002d8278800b611be002d81ec800b6005a005d837c801761916005d830e817ca005b0b3f0016c0f2c005b02f30016c0f3c005b03d10016c143c005b00810016c090c005b00870016c0224005b008b0016c0efc005b03bb0016c0edc005b03b30016c01b4005b03bd0016c0f04005b09670016c13c4005b02bf0016c28cc005b05890016c044c005b008f0016c01fc005b04390016c22fc005b03cd0016c2484005b07010016c1cc4005b) (ReplayFast.packedGroup 1 0xb6077e002d81dd800b6076e002d8280800b602fa002d8121800b6079e002d859f800b607a2))))
def a7 : List (Nat × Nat) := [(8,0x7101e20e40570200082030), (19,0x38808003c818408203001780b4032011), (22,0xed46882e807101e20e006782b810006102080c005e011), (46,0x35715502200e505c02a413a06101800bc05a02000c804400c004), (54,0x3b5174838812e09604a013807002080c005e011), (99,0x6860e203f41e20ec072838019e09f04e82000f204101780b4032011), (190,0x76a2fd07101e20e005702000f204e02080c005e011), (197,0x1c408003f41e20e406e033c15a09d), (219,0x358871023c0e1057010405c010), (221,0x3589a24bf45d12aa07102fc17809604a02200fd078838410004f01f00c0040011), (222,0x1da8d5e1c407f03e0100078032010406002f), (226,0x2fd1744388141072829405e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15781e38055e049e015783908055e03ce015780a38055e1372015783f68055e01f6015785b98055e0ae6015782c68055e0a62015781068055e0036015782d28055e0f16015785e18055e0ba2015781fa8055e07c6015782ed80faa01d703cf0075c2cfc01d703d10075c143c01d700870075c0f2c01d701090075c149c01d709250075c0f5c01d703c30075c0efc01d703bb0075c0edc01d7096b0075c1f2c01d708bf0075c0fec01d70bf50075c00f401d703b10075c0ed401d703b90075c0ef401d703c10075c0ecc01d700110075c08dc01d701170075c023401d704390075c0f3401d702430075c24dc01d702c50075c0f2401d70b090075c0f8c01d701010075c19fc01d7045b0075c205401d702cf0075c030c01d70c090075c1e2c01d70be90075c1d1c01d703ad0075c1bc401d703270075c258401d708390075c1bbc01d7092101f54009e0762002781da8009e0772002781de8009e07820027820b8009e079e0027859f8009e07a2002782878009e0022002781df8009e0776002781db8009e038a002782938009e124a002780168009e07ae002781d98009e0226002780848009e0116002780448009e010e0027803f8009e08720027845f8009e079a002786418009e17ae00278013803ae04f600eb81f9803ae0de200eb822c803ae0caa00eb859e803ae043a00eb83e3803ae06b600eb84b5803ae009200eb83a4803ae0a3e00eb82cf803ae085600eb8357803ae0cd200eb810d803ae040e0b008013c0ec4004f03b50013c0ee4004f03bd0013c0f04004f05270013c2494004f03d70013c1404004f03bf0013c0eec004f03b70013c0ecc004f00110013c08dc004f03cf0013c2cfc004f03d10013c143c004f01130013c0424004f008d0013c0224004f03cb0013c0bcc004f08bf0013c0f34004f0c830013c03ac004f07d70013c0f1c004f024f0013c1c84004f09b90013c162c004f020d0013c006c004f063b0013c072c004f01570013c28c4004f00490013c147c004f002700bec167c02fb063900bec1e2c02fb05c900bec0fb402fb016700bec1bc402fb097900bec305c02fb024704ad4055e0396015780f38055e0762015781da8055e0772015782808055e077e015781dd8055e076e015781d98055e0022015781e78055e167e015781e88055e0a1e015780438055e0102015786418055e07f6015784b58055e0f8e0157864f8055e07b6015780d58055e0346015782ff8055e02160157831c8055e019605368085c2ba4180500eb81de803ae078200eb81df803ae077600eb81db803ae076600eb81e7803ae167e00eb81e8803ae0a1e00eb808b803ae021200eb8071803ae011600eb81e5803ae05e600eb8293803ae087200eb845f803ae079a00eb8641803ae049a00eb849b803ae06d200eb81e4803ae020200eb8410803ae0cfe00eb822d803ae102a00eb85f2803ae17fe00eb83a3803ae064e00eb8195803ae12c200eb8288803ae13b600eb813c803ae0a3a00eb841c803ae047600eb8117803ae07b600eb831c803ae0e2600eb80d5803ae06ba00eb82e5803ae0f7e00eb837682f7a018f05270063c2494018f03c30063c00b4018f03d70063c1404018f00110063c08dc018f03cf0063c2cfc018f03d10063c143c018f01130063c022c018f00890063c0f2c018f02f30063c10e4018f08bf0063c090c018f0c830063c1bdc018f00c70075c1f5c01d703c70075c093c01d707210075c079c01d704450075c0ef401d703b90075c148401d700490075c323401d7051f0075c0dd401d706130075c03ac02170c890085c1544021706f90085c06a4021701cb0085c1254021707950085c25b4021706af0085c12e4021702310085c010c021704d90085c115c081500c780858031e190600c7837b8031e0a4e00c784928031e07ae00c780088031e046e00c781e78031e167e00c781e88031e0a1e00c7808b8031e011600c780448031e079600c781798031e087200c7845f8031e079a00c7849b8031e03b600c781e48031e104200c7833f8031e0ed600c781e08031e077a00c781dc8031e0a4200c780248031e0a3e00c786448031e0df200c784908031e018e07008085c0f4402170c830085c1bdc021703670085c149c021709250085c0f5c021700110085c08dc021703cf0085c2cfc0217050f0085c045c021701090085c038c021703cb0085c0bcc021704390085c04ec021705210085c0ee4021703bd0085c0f040217046f0085c0f24021707d70085c20540217010b05ff404ee1906013b837b804ee079e013b859f804ee07a2013b8287804ee0112013b821c804ee117e013b8024804ee0a3e013b8013804ee1912013b8380804ee124206f88085c0f34021703cf0085c0f2c0217067f0085c2cfc021703d10085c143c0217008b0085c045c021708210085c320c021706f70085c10e4021707470085c244c021709610085c0a74021706f90085c24840e01002d8293800b6124a002d8280800b6077e002d81dd800b6076e002d81d9800b60022002d811b800b6079e002d859f800b607a2002d8287800b60226002d8046800b60116002d8044800b6010e002d81e5800b605e6002d821c800b6117e002d8121800b60b12002d8036800b602fa002d80168042e0762010b81da8042e0772010b81de8042e0782010b820b8042e0b2e010b82c68042e037a010b82dc8042e07e6010b83908042e126e010b82e08042e11be010b80248042e0a3e010b81ec8042e0cea010b82d68042e0086010b82fa8042e0d5e010b81088042e041a010b86298042e026a04de8016c0efc005b03bb0016c0edc005b05010016c05f4005b05270016c2494005b00110016c0f3c005b0b3f0016c0f44005b050f0016c022c005b00890016c021c005b007f0016c10e4005b08bf0016c0f34005b02430016c2f5c005b002d0085c2a3c02170ae50085c2fac021709a70085c0884021700490085c1d240217051f0085c0a440217059f0085c10ac0217035b0085c0d1c021706af0085c19a40217021b0085c081c1601) (ReplayFast.packedGroup 4 0x2981e8800a6078600298063800a6004e002981b3800a60762002981da800a60772002981de800a6078200298293800a6124a00298016800a607ae00298280800a6077e002981dd800a6076e002981d9800a600220029811b800a6079e0029859f800a60a1e00298089800a601120029845f800a6079a002981e5800a601d600298518800a600920029828f800a601ba002983eb800a6078e00298127800a60e42002980f3800a613720029820a800a6041a002982e8800a618a60029816b800a617d2002980148133a01bb08bf006ec0f3c01bb0049006ec2cfc01bb03d1006ec143c01bb0089006ec147c01bb008b006ec1d2401bb0527006ec249401bb03d7006ec045c01bb0109006ec038c01bb008f006ec01fc01bb03cb006ec0bcc01bb0439006ec0f3401bb0c83006ec24dc01bb03c9006ec040401bb0821006ec19fc01bb045b006ec205401bb0bff006ec18bc01bb0747006ec0cac01bb056b006ec258401bb09db006ec0e9c01bb00dd00abc25cc0b4100eb81e1803ae018e00eb8013803ae076200eb81da803ae077200eb81de803ae078200eb815d803ae0a4e00eb8492803ae005a00eb81eb803ae0a0200eb81df803ae077600eb81db803ae076600eb8008803ae046e00eb81e7803ae167e00eb81e8803ae0a1e00eb8089803ae021200eb8071803ae010e00eb845f803ae079a00eb81e5803ae07f600eb84b5803ae17ea00eb83e5803ae193e00eb81ed803ae035600eb80758055e0fae))
def a8 : List (Nat × Nat) := [(19,0x6882e887101e20e006782b813808002080c005e011), (20,0x35807101e20e006782b810006102080c005e011), (22,0x3b51a203880f1070033c15c08002080c005e011), (99,0x35817403880f1070033c15c08002080c005e011), (133,0xe203fc1ca0ad053027c13208e), (157,0xba01c404001e40c204101800bc05a011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298470800a6117e002981e8800a6079e002981e6800a60796002984ef800a612b600298394800a6048e00298030800a612c6002984bc800a60bc2002980b2800a6096a0029810581192004f03b10013c259c004f03d10013c320c004f06f70013c0d9c004f0bd70013c1c2c004f02370013c0f3c004f0b3f0013c143c004f01090013c0224004f00870013c0204004f03cb0013c0bcc004f08bf0013c112c004f03cd0013c008c004f074b0013c1c04004f035d0013c0cf4004f03570013c0864004f03470013c1854004f054d0013c2bbc004f07cb0013c2394004f051f0013c0c7c0b59002381e88008e1906002381d88008e0dee002381b38008e0896002381e68008e17c6002382a78008e043a002381a58008e0042002381ae8008e067a03568010c0ec400430bd70010c1c04004300cb055d4004e0786001381df8004e0776001385eb8004e00420013809e8004e121e0013849b8004e0026002385698008e0e16002380778008e0762002381f78008e076a002381de80ee2004300110010c2cfc004300270010c00a4004300210011c0f5c00470915056640086002200218013800860052002185eb800860e16002181d880086076a002181dc80086077a00218641800860786002181df800860776002181db80086076600218324800860a020021811b80086079e0021859f8008607a20021828780086022600218084800860116002180438008607960021817980086117e002181e680086048600218016800860fae002181e380086049e002183908008603ce002181968008601f200218106800860ba20021832280086004200238011800de006e00c7854d8031e17fa00c781708098a006f03c3001bc0efc006f03bb001bc0edc006f03b3001bc2f5c006f03cb001bc0f34006f03d1001bc22fc006f03cf001bc2cfc006f050f001bc044c006f0721001bc079c006f070b001bc0ec4006f03b5001bc0ee4006f03bd001bc1404006f0c83001bc1924006f05d1001bc1914006f032d001bc093c006f0237001bc0234006f008b001bc0224006f02f3001bc10e4006f0243001bc00dc018f00490063c184c018f02e10063c1fdc018f02c10063c0b5c018f02d90063c0b0c018f03110063c133c018f056f0063c03dc09a9003781e5800de079e0037859f800de07a200378287800de0212003783f6800de0226003784dc800de03ce003785eb800de0e16003781d8800de076a003781dc800de077a003781e0800de057600378641800de0786003781df800de0776003781db800de076600378324800de046e00378043800de117e003781e6800de07f6003784b5800de0696003783e5800de0a1a003781ed800de0356003780a3800de0a62003785b9800de178600378321800de03020037819f800de0232003780908125a005b0bd70016c1c2c005b03b10016c0ed4005b03b90016c0ef4005b03c10016c0f44005b0c830016c1924005b03670016c0f3c005b0b3f0016c143c005b01170016c0424005b00e30016c022c005b03cb0016c0bcc005b05270016c10e4005b08bf0016c0f34005b09370016c0f24005b01010016c2084005b067f0016c1dac005b08150016c2ffc005b07470016c0c9c005b09610016c0974005b08390016c24840c85002985eb800a60e16002981d8800a6076a002981dc800a6077a002981e0800a60bce002981d6800a618760029811b800a60a4e00298121800a6167e002985bb800a60052002d8569800b6159e002d8487824ba00530bd70014c1c2c005303b10014c0ed4005303b90014c0ef4005303c10014c105c005305890014c0fcc005302370014c2ddc005308610014c26d4005305e70014c0eb400530c3b0014c0f4400530c830014c0f0c005303bf0014c0eec005303b70014c0ecc005306490014c0d9c005305010014c0f3c00530b3f0014c143c005301130014c0424005303cb0014c0bcc0053044b0014c0f34005302490014c27640053023d0014c0834005300290016c192c005b00370016c25ac005b03f90016c0b74005b035b0016c0d1c005b025f0016c181c005b02e10016c190c005b02450016c0cf406ad002981e1800a6077e002981dd800a6076e00298280800a6046e002985eb800a60e16002981d8800a6076a002981dc800a6077a002981e0800a616ee0029811e800a60492002981e8800a61906002981d9800a60c92002981b3800a6079e0029859f800a60a1e00298044800a60a4e0029845f800a6079a0029849b800a603b6002981c5800a60052002d8024800b6195a002d8267800b608a6002d8105800b607c6002d80d4800b60382002d841d800b60dca002d851e800b6091a002d8242800b602ce002d80b0800b60306002d80c3800b609da002d8445800b611d2002d824d800b6039208a48014c2f5c0053070b0014c0ec4005303b50014c0ee4005303bd0014c0f04005308610014c26d4005304170014c0f4400530c830014c0ecc005306490014c0d9c005302370014c0f3c00530b3f0014c143c005301090014c023c0053008b0014c021c005300810014c0f2c005302f30014c10e4005308bf0014c112c005303cd0014c0fec0053096b0014c0d2c005307cb0014c10dc005300530014c2bd4005303210014c0e9c005302cb0014c2a7c005306430014c0d740053033d01ab4009e0786002781df8009e0776002781db8009e0022002781e78009e167e002781e88009e0a1e002780898009e0212002780458009e010e002781e58009e05e6002782938009e0872002781e68009e124a002780168009e07ae002780638009e0762002780e28009e076a002781dc8009e077a002781e08009e082e00278013800a606ce00298014803760fc600dd81f98037611ee00dd822c80376167a00dd810e8037606b600dd84b580376009200dd806e803ae0fae00eb81e3803ae049e00eb8343803ae138600eb802180e5201bb03cf006ec2cfc01bb03d1006ec143c01bb0117006ec022c01bb044b006ec24dc01bb038b006ec0f2401bb0357006ec083c17b9) (ReplayFast.packedGroup 3 0x3db0016c06ac005b002d001bc1c84006f01e7001bc23c4006f0477001bc121c006f0c01001bc046c006f0159001bc2f24006f01f304bc400b6093a002d8155800b61556002d8120820b2005303bd0014c0f04005304170014c0fcc005303d10014c320c005303b10014c1bdc005303670014c149c00530bd70014c1c2c005309250014c0efc005303bb0014c0f3c00530b3f0014c143c005301170014c044c005301090014c021c005300810014c0f2c005302f30014c10e400530be30014c153c0053021d0014c327c00530ca70014c0084005303db0014c079c005308f10014c2484005301ab0014c1be4005300290016c0834005b045d0016c080c178500298390800a6021200298042800a600fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cf0013c2cfc004f03d10013c143c004f01170013c044c004f01090013c0224004f00810013c01fc004f03cd0013c0f2c004f05890013c2184004f09670013c0fcc004f09d90013c009c005303530014c0d54005302450014c0e2c0053038f0014c0dfc005303830014c00a4005b02210016c1d2c005b07010016c2484005b06f90016c0314005b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3bd0013c0f04004f04170013c149c004f0bd70013c0f0c004f03bf0013c0eec004f03fd0013c0ec4004f070b0013c2494004f0c830013c1bdc004f00110013c0df4004f) (ReplayFast.packedGroup 0 0x13c004c004f05430013c0ee4004f))))))
def a9 : List (Nat × Nat) := [(9,0x6b00e203c41c00ae040010406002f), (16,0x5f80e204a02300a804c01e40c2041), (17,0x6362fc071025011807a03c41ca079030810405c02c), (19,0x1da8d601c4078838019e0ae04001e4082030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23837b8008e079e0023859f8008e07a2002382878008e022e002380898008e0212002380478008e011a0023803f8008e0796002381798008e0872002384708008e117e002381e68008e0046002782968009e00d2002780058009e078e002781968009e004e0029814f800a60f36002981f9800a611ee0029822c800a6005200318339800c60d0e003181ed800c60c3200318081800c6051a003185dd800c61172003181ad800c6045e003183b6800c6042200318017800c60e02003183fe800c60062004d85ea801360fe2004d802a81002005f033d0017c046c08e100298009800a60a86002981dc800a6077a002981e0800a6082e002981e1800a6077e002981dd800a607fa002981d8800a6004600298296800a600d200298005800a6078e00298196800a6004e002981f9800a619060029837b800a617ae00298385800a600220029811b800a6079e0029859f800a607a200298287800a6022600298084800a6010e0029845f800a60796002985f1800a60526002983e5800a6193e002980ef800a60ed600298459800a607b60029850a800a6118600298118800a607c600298092800a602f6002980d781232004f05270013c2f5c004f070b0013c2494004f0c830013c1bdc004f01b50013c00bc004f092103804002e126e000a8011c004c004705430011c0ee4004703bd0011c0f04004704170011c149c00470bd70011c0f0c004703bf0011c0eec004703fd0011c0ec40047070b0011c249400470c830011c1bdc004700110011c08dc004703cf0011c2cfc004703d10011c143c004701090011c0234004703cb0011c0bcc004704390011c0f34004700270011c00a4004707d70011c0f1c004701e70011c0cb40047010d0011c1be4004700230026c0a7c009b03f30026c23dc009b004d0027c1a1c009f06190027c040c009f028d0027c2eec009f08b90027c1474009f035b0027c08bc009f076d0027c0f6c009f02110027c2264009f011b0027c0cf408e1004d82a1801360772004d81de801360782004d820b8013607e6004d81e180136077e004d81dd801360226004d808480136010e004d845f80136079e004d81e6801360796004d85f1801360526004d83e580136193e004d80a380f6a004703c70011c150c004703b90011c0ef4004703c10011c149c00470bd70011c0f0c004703bf0011c0eec004703fd0011c0ec40047070b0011c2494004700110011c0f3c00470b3f0011c0f440047050f0011c044c004701090011c0224004700810011c10e4004709b90011c008c009b07f70026c0f8c009b005f0026c0834009b004d0027c1c04009f0b730027c22340e95004d80d480136079e004d859f8013607a2004d8287801360226004d81e3801360c26004d85eb801360e16004d8518801360442004d81e5801360212004d83f6801361372004d83eb8013603ce004d829380136124a004d8641801360dee004d800880136046e004d80718013600fe004d801b801360c5e004d837980136075a004d83c580136018a004d81ed8013605aa004d824382f2a006f03bd001bc0f04006f02bb001bc14c4006f0533001bc26ac006f0bc1001bc15fc006f034d001bc173407b5002381e58008e079e0023859f8008e07a2002382878008e0212002381e38008e0fda002380898008e1372002383eb8008e0e42002381de8008e0782002382938008e17ae002381d88008e0e16002384928008e19060023837b8008e0786002381df8008e07760023811b8008e010e002380408008e117e002381e68008e17c6002382a78008e0046003783e5800de193e003781c7800de07b600378478800de028e003782b9800de0a66003785dd800de0be600378123800de049609788014c009c005300130014c150c005303b90014c0ef4005303c10014c105c005303d10014c320c005303c30014c0efc005303bb0014c0ff4005303b10014c1bdc005303670014c2f5c0053070b0014c0044005302370014c0dec005303cf0014c2cfc0053050f0014c045c005301090014c023c0053008d0014c021c005300810014c0f2c005302f30014c149c005304390014c2384005308bf0014c112c005303cd0014c24dc005301db0014c0e2c005303c90014c040400530029001bc0a2c006f079b001bc0fcc006f00370026c0884009b0cbf0026c0184009b07010026c2114009b08910026c30e4009b059d0026c0c2c009b06570026c2f4c009b07550026c1be4009b021f0026c0134009f004f0035c090400d707230035c04d400d701690035c2a7c00d705d70035c1dac00d70aab0035c07d400d7028d0035c1a3c00d7041f0035c0d6c00d701d30035c08bc00d707af0035c26fc00d702030642401860f36006182a1801860772006181de8018607820061808b8018601120061804380186010a0061847080186117e006181e78018607960061849080186005a0061837c801860432006181a3801860a6a00618411801860c2a00618146801860b3a006185778018606620728801bc0f2c006f0101001bc004c006f0543001bc0ee4006f03bd001bc0f04006f0c83001bc0f0c006f03bf001bc0eec006f03fd001bc0ec4006f06f7001bc0044006f0237001bc0f3c006f0b3f001bc0f44006f050f001bc045c006f0109001bc023c006f0087001bc0204006f0439001bc2f5c006f0be3001bc0a4c006f021d001bc1f2c006f034b001bc1dac006f010f001bc2a24006f0393001bc0c34006f002d001bc1c04006f07fd055d400b607a2002d81b3800b60896002d81e6800b606ba002d819e80d5a005309370014c0f240053038b0014c0f4400530c830014c0ec4005306f70014c0d9c00530bd70014c1c2c005303cf0014c2cfc0053050f0014c045c005301090014c038c005300890014c021c005300850014c0204005303cb0014c0bcc005305270014c10e4005308bf0014c008c005308150014c28c400530bff0014c18bc005306f30014c0eb40053078b0014c1d2c005307010014c2484005306f90014c2c14005308bb0014c01ac0a3d) (ReplayFast.packedGroup 3 0x54f0027c00a4009f07010027c2b14009f06f90027c1c8c009f01350027c00c4009f004d0027c1534009f095d054f401360896004d81e68013606b6004d81a380d5a0063020f0018c0d040063033f0018c1394006308eb0018c1e4c006308a50018c11ec006302090018c0844006306090215400a6022e00298042800a611c20029845f800a6124200298016800a60df20029810c800a60a6a00298411800a601ae002982c0814ca004f038b0013c0f04004f034b0013c0b7c004f002d0013c0f8c004f07010013c030c1179002380098008e0a86002381dc8008e077a002381e08008e082e002382938008e17ae002381e18008e077e002381dd8008e07fa002381d88008e0e16002384928008e1906))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bb0027c0ff4009f03b10027c149c009f0bd70027c1c2c009f09250027c0f5c009f09670027c1624009f03d10027c320c009f06f70027c0d9c009f00110027c0f3c009f0b3f0027c143c009f00e30027c0224009f00870027c0214009f00810027c0f2c009f02f30027c0f34009f09370027c076c009f038b0027c002c009f02a90027c009c009f) (ReplayFast.packedGroup 0 0x9f05430027c0ee4009f03bd0027c0f04009f03c30027c0efc009f))))
def a10 : List (Nat × Nat) := [(5,0x6b00e203f41e20ce0570200082030), (17,0x6b00e203c41c00ae04001e4082030), (19,0x3811ac0d0e5d00e205801fa0ec07282b413a08003f8184040011), (20,0x702357974038814107a027413208003f8184070020), (22,0x1c407a029013a099), (23,0x3601920b80548274132096), (24,0xaa811806782f816e09f04e826812a03801b8080032011), (27,0x702344197438816007f83b81ca0d0067833413a09904702000fa06102d0158040011), (38,0x3880f407282f0152094), (39,0x1ac03880fd07882b8100078030810406002e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81e18002e077e000b81dd8002e0026000b80088002e079e000b859f8002e07a2000b82878002e0212000b80478002e011a000b80428002e0102000b803f8002e0106000b81e58002e05e6000b82938002e0872000b845f8002e1906000b85eb8002e0016006181fe801860a86006181d880186077200618385801860dee006184bb801861546006181de80186196e0061848c80186121a006185ec8018616fe006184e78018617ce006181e080186178a006183808018611320061802780186108a00618359801860f92006181e380186182e00618204801860c3e0061851780186145a0be28005c0f0c001703bf0005c0eec001703b70005c0ecc001700130005c0044001703cf0005c2cfc001703d10005c143c001700870005c0214001700810005c320c00170bd70005c002c00c3070b0030c192400c303b10030c246400c3090d0030c0ed400c306430030c191400c303b90030c200400c303bd0030c008c00c309b50030c2f1400c3004f0030c1f5c00c300610035c0fbc00d701ad0035c015400d701e70035c0e1c00d70381023c40186079e0061859f8018607a200618287801860116006181e58018605e6006182938018608720061845f8018617ae006185c2801860e320061837882152009f01db0027c0e2c09c5002381e58008e05e60023859f8008e0c0e0023854f825aa001703c30005c0efc001703bb0005c0edc001700130005c0044001703cf0005c2cfc001703d10005c143c0017008b0005c01fc001704390005c0f2c00170cb30005c0ec4001701c50005c0ed4001703b90005c0ef40017000b0011c008c009f09190027c2434009f004f0030c2f1400c307d70030c0f1c00c300550030c0fbc00c30b850030c007c00c300610035c088400d700490035c22dc00d70bb10035c22a400d703e30035c074c00d702410035c06c400d701dd023c4018607660061837880186079e0061859f8018607a20061828780186010e00618040801860796006184b5801860ac20061801e80186075a006181f580186106e06ee802ac1c8400ab03d1002ac0d9c00ab044b002ac0f3400ab03cb002ac06b400ab01e7002ac070c00ab046d002ac286400ab07e1002ac05540dd5004f81d88013e076a004f81dc8013e077a004f81e08013e082e004f81d98013e079e004f859f8013e07a2004f82878013e0116004f80448013e010a004f82c48013e10c2004f80278015612ea0055853b80156183e005582b382dca009f03cf0027c2cfc009f03d10027c143c009f01090027c022c009f00870027c22fc009f02430027c0fec009f096b0027c304c17e9002380058008e079e0023859f8008e07a2002382878008e0026002386598008e0762002381da8008e0772002381de8008e0786002381df8008e0776002381db8008e0766002380088008e0116002380448008e010e0023803f8008e0872002381e58008e0486002386418008e00da002385e28008e078e002380118013e07de004f85c28013e003e004f83788013e07da004f82b08013e0442004f80248013e116e004f85d88013e1152004f81f18013e03a6004f81208013e0362004f80ee811e200470b3f0011c090c004703cf0011c0f440047050f0011c021c004700890011c022c004703b30011c01b4004707d70011c1c840047024f0011c2f1400470cb30011c0f34004703cb0011c320c004705010011c079c004701c30011c162c0047046d0011c11ac0047020d0011c006c0047015b0011c059c004704ab031d4002e079e000b859f8002e07a2000b82878002e0026000b86598002e0492000b81e18002e077e000b81dd8002e076e000b81d98002e046a000b80088002e022e000b80848002e0116000b80448002e010e000b82938002e0872000b81e68002e0796000b81218002e17ae000b81268002e126e000b81b48002e03fe000b80ed8002e0716000b80058008e0906002382718008e035a002381258008e00da002385ba8008e02020023833f8008e0eaa002386088008e04820023811082aaa002703cf0009c2cfc002703d10009c143c002700130011c04740bc5001381e78004e167e001381e88004e0a1e001380718004e0a4e001386418004e17ae001381e18004e077e001381dd8004e0026002381fe8008e0a86002381d88008e0772002383858008e0dee002381de8008e124a002381e08008e082e002382dc8008e11be002380118013e07ae004f81508013e0b12004f80278015607b20055802a801860a5a0061806080186036a0061834f8018612420700802ac2cfc00ab0527002ac150c00ab03b9002ac0ef400ab03c1002ac105c00ab05b9002ac2f5c00ab03c3002ac0efc00ab03bb002ac0ff400ab03b1002ac1c2c00ab0925002ac013c00ab0c8f002ac1c8400ab08df002ac0f6400ab03d7002ac259c00ab0589002ac0f4400ab0c83002ac1bdc00ab0367002ac004400ab0237002ac0f3c00ab050f002ac044c00ab008f002ac022400ab0087002ac021400ab0081002ac0f2c00ab02f3002ac10e400ab044b002ac0f3400ab01e7002ac015400c307010030c2b1400c306f90030c04d400c300310030c017c00c30be30030c0a3c00c306890030c0d6c00c303470030c013400c303e30030c220400c302450030c0e3c00c301a90030c197c00c30c850030c14ec00c301230030c081c092d005f82c48017e117e005f81e78017e079a005f81e58017e0d0a005f854f8017e0006005f832f8017e0a72005f83138017e05de005f82d68017e063204ca802ac093c00ab03bd002ac0f0400ab03b1002ac149c00ab0bd7002ac1c2c00ab0925002ac0f5c00ab0967002ac0f4400ab0c83002ac1bdc00ab0367002ac0f0c00ab0011002ac0f3c00ab0b3f002ac143c00ab0113002ac022400ab007f002ac112c00ab03cd002ac0d7400ab033d002ac248400ab0aed002ac220400ab06f9002ac153c00ab00c5002ac1a2400ab03db002ac0f8c00ab01ab002ac074400ab01dd002ac2bcc00ab0487002ac046c00ab078d002ac047c11f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb81218002e17ae000b859f8002e0786000b81df8002e0776000b800580126187e00498024801860bce0061838580186136a006181d68018607620061861d8018607fa0061860282b4a00930b3f0024c004c0093000b0024c30fc009303c30024c0efc009303bb0024c0edc009303b30024c0044009302370024c0f3c009303d10024c143c0093008b0024c0224009300870024c0214009300810024c01fc009300830024c0f2c009302f30024c149c009304390024c22fc009302430024c249400930cb70024c32cc0093006d0024c0ec4009301c50024c0ed4009303b90024c0ef4009303c10024c06f4009301fb0024c0154009303ef0024c007c0093072b0024c18b4009306710024c012412d5) (ReplayFast.packedGroup 2 0x61845f80186079e00618641801860766006181fd8018612d60061853782fd200930b3f0024c08d400930c070024c10d4009305890024c0f5c009302370024c10e4009303d10024c0f2c009302430024c0934009303690024c076c0093038b0024c21dc009308d90024c0404009306b10024c092c0ea9000b80098002e046a))))
def a11 : List (Nat × Nat) := [(5,0x1ac03880f10570200082030), (9,0x7101e20e00570200082030), (17,0x5fa2e8955038812808c03c4082030017807c03200a), (36,0x6b10e205f81fa0f1072838408202f), (39,0x4001fa0f1072838417609d), (42,0xe204001fe0f1070833c14809d), (47,0x1da8d5e5540e205f027412808c02000fa06403080f80700300148080032011), (48,0xd625fa2e887101e209c02080bc058011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8383618020e0d52008381298020e04a20083812a8020e11f2008382198020e00920083832a82cd20093000b0024c0ec4009303b50024c0ee4009306c30024c1cd4009306a90024c094c009304330024c23e4009302510024c09540093001f0024c01c4009305890024c1b34009303bd0024c0bd400930bd70024c2cfc009307b50024c0eec009303b70024c0124010703c90041c07e4010700610041c0fec01070aab0041c1b84010701e101f1401860a4a00618277801860476006180a4801860a22006182f68018611ee0061838d8135a009300710024c2cfc0093010104364004e19060013837b8004e0762001381da8004e0772001381de8004e07820013820b8004e0d6e001385eb8004e167e001383da8004e0776001381db8004e0766001381f98004e0022001385398004e14fe0013831d8004e0baa001383298004e1106001380618004e0ae604d28008c0ef4002303c10008c1adc002305770008c2dac0e2d000b81218002e1906000b85eb8002e167e000b81e78002e07a2000b82938002e0a1e000b80428002e00160011857180046164a00118385800460c92001185fd80046118a001181dd80046077e001181e180046023a00118603800460bc6001181eb80046123200118486800460c86001184d181912001703cf0005c2cfc001703d10005c143c001701170005c044c001701090005c023c0017008b0005c0214001703cb0005c0bcc001704390005c320c00170bd70005c0044001702370005c004c001702350005c002c009304350024c17ec00930c070024c1624009303d70024c2f14009300610024c06dc00930b390024c0124010701a50041c1f5c010703c70041c1f1c0107032d0041c01ac010700830063c0984018f02570063c156c018f071b0063c2464018f090d0063c2504018f08ab0063c190c018f0b6f03224020e0212008380438020e07960083801e8020e0f960afa8030c2cfc00c300130030c002c00c304350030c162400c30bc50030c08d400c30c070030c0f5c00c303cf0030c0f4400c3050f0030c029c00c303b10030c17ec00c300110030c044c00c301090030c023c00c303cb0030c0bcc00c300610041c1564010703fd0041c0eec010700830063c013c018f07d70063c0f1c018f032d0063c01ac018f00c7006ec1a1c01bb0103006ec2eec01bb051d006ec08bc01bb0557006ec06cc01bb07e1006ec08cc01bb0909006ec08b4163d00c7821a8031e0b1200c781e88031e167e00c785e28031e009e00c781e38031e077e00c7811a8031e180e00c781eb8031e079e00c782878031e014e00c7811b8031e022600c780848031e010e00c7845f8031e079a00c781e58031e048600c781fd8031e12d600c780ef8031e0f9600c7864f8031e031a00c784608031e0aae00c7850a8031e118600c780d98031e046200c782a98031e024a00c780bd81232010703cf0041c2cfc010703d10041c143c0107000b0041c029c010703b10041c0044010700130041c0184010703fd0041c0eec010703bf0041c17e4010705590041c0ecc010706f10041c10d4010705890041c2f14010702350041c301c010703d70041c17ec010701130041c04240107008f0041c02140107007f0041c0f2c010702f30041c149c010704390041c090c01070c830041c2594010700830063c1f5c018f03c70063c01ac018f05550063c031c01bb0b37006ec19cc01bb0687006ec0fe401bb027d006ec040c01bb01d3006ec06cc01bb0bbb006ec08bc01bb00dd0075c09dc01d709a30075c007401d702710075c22dc01d7011b0075c154c01d7017b023940376045e00dd859f80376086a00dd82c480376178a00dd811a80376180e00dd81eb80376079e00dd864180376123e00dd80e38037604e200dd842981ad2018f03cf0063c2cfc018f03d10063c143c018f000b0063c029c018f03b10063c0044018f00130063c0184018f03fd0063c0eec018f03bf0063c0f2c018f02f30063c023c018f01090063c044c018f02350063c301c018f04350063c1624018f03d70063c2f14018f00830063c1f5c018f03c70063c01ac018f05550063c1c84018f05590063c08dc018f037d0063c021c018f04390063c22fc018f044b0063c0f34018f02430063c320c018f03fb0063c25ac018f03650063c077c018f07cb0063c327c018f018d0063c2304018f027d0063c2854018f0b790063c230c018f01b30063c08c4018f02150063c154c018f0b230063c05ec018f048d0063c122c018f014d0063c234c018f01f300b44020e1906008380088020e0026008380058020e00c2008382fc8020e0ab2008381d98020e0de2008384b28020e079e0083859f8020e07a2008382878020e014e008381d88020e07fa008381dd8020e077e0083821a8020e0b12008385e28020e046a008386038020e07ae0083808b8020e0212008380448020e010e0083803f8020e0a4e0083821c8020e0796008381218020e17ae008381268020e06d2008380ed8020e0716008380dd8020e10ee0083846c8020e04fe008380808020e0496008380d68020e0eaa008381208020e08f2008385558020e03a2008381108020e17ee0083864f8155a00c30b3f0030c10d400c305890030c2f1400c302350030c301c00c303d70030c0f3c00c303d10030c143c00c300a70030c17e400c305f70030c08dc00c301170030c044c00c301090030c023c00c300870030c0f2c00c302f30030c2ce400c300490030c1f5c00c303c70030c093c00c3006b0030c020c00c305550030c0efc00c303bb0030c0edc00c303b30030c25ac00c300610063c03ec018f003d0063c2434018f061706294020e0bf60083821a8020e079e0083859f8020e07a2008382878020e0116008382938020e0872008381e58020e003e008386138020e0e3600838021818aa00d7032d0035c1c8400d705fb0035c22fc00d703d10035c0f3400d702430035c06b400d701e70035c070c00d70a190035c11ac00d7022d0035c092c00d708c70035c14bc00d7022f0035c08c40949) (ReplayFast.packedGroup 3 0xd386178034e0baa00d384988034e143e00d381fd8034e0ede00d381fc8034e0dc20c808063c0934018f0bd70063c2cfc018f000b0063c1ed4018f03bb0063c0edc018f03b30063c038c018f00130063c18bc018f06f10063c1624018f01170063c01fc018f0c830063c1bdc018f03b10063c0ed4018f03b90063c1cd4018f06a90063c29cc018f00830063c0f54018f0ad70063c306c018f06550063c034c0f6d0083800f8020e00e2008380058020e08a2008385eb8020e167e008383da8020e0776008381db8020e0766008380718020e0026008383178020e0de2008380848020e01160083803f8020e19060083837b8020e0762008381da8020e07720083839a8020e0d6e008383638020e0d9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8380718020e0026008383178020e0de2008381f68020e010a008380388020e018e0083831d8020e12de008383c58020e0036008380468020e0116008380448020e010e0083803f8020e0dee008381d88020e076a008381dc8020e0e6a008383618020e0d520083817a8020e04a60083847c8020e010600d381e98034e14fe00d386328034e0402) (ReplayFast.packedGroup 0 0x8386418020e17ae0083859f8020e0016008383da8020e0776008381db8020e0766))))
def a12 : List (Nat × Nat) := [(5,0x1c407882b8100041), (8,0xe046b032e87142c008003c818409e020), (9,0xe046b00e285801c009c04001e4082011), (36,0x1c0cd605d10bc04b82200fd078833c15c08003c818409e04101b80c005e011), (48,0xe066362e885e025c0ff07e83c41dc0d005702b4100079032013c07c03801b80c005e00e), (53,0xd621c40be05e027410007f83c41c20cf04001f40f2038), (65,0x1ac02820fd078838019e0ae04e02000f204101b80c005e011), (99,0x1ac02820fd078838015c09f04e02000f204101b80c005e011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103803f8040e077a0103835b8040e0baa010381e08040e04520103820b8040e13ae010384c48040e07e6010384288040e0792010380618040e117a07008077c1aa401df00ef0081c0ee4076900fb8042803ee167e00fb8539803ee0df200fb84b7803ee011600fb8468803ee0de600fb81d6803ee0f1600fb803f803ee04a200fb800d803ee139600fb81e9803ee040200fb853f803ee04a600fb82c4803ee01a600fb81dc803ee076a00fb8077803ee01f200fb8625803ee012200f6807cc314401f3003f007cc0be40a9d00f78539803de0df200f7853f803de07a600f78042803de00fe00f782b1803de189600f7820b803de13ae00f781f9803de10a200f78061803de0b8e0700801fc0224007f0087001fc3144007f0931001fc153c007f054d001fc0b6c007f066b001fc10ac007f003f0341403be14e600ef837c803be003600ef853f803be07a600ef8044803be00fe00ef8129803be04a200ef8641803be17ae00ef859f803be071a00ef80df803be030a00ef80bf803be189e00ef84aa803be14a600ef85388153a01a705890069c021401a7007f0069c0ef401a706b70069c27ac01a703c10069c275c01a7085103804020e05ea008385eb8020e167e008380058020e0f6a008381dd8020e076e008381d98020e04a2008386418020e0dee008381d88020e076a008381dc8020e077a008383548020e0d86008383668020e0d6e0083839a8020e0782008380418034e01a600ef8077803de13ce00f7806e803de044a00f7803b803de00e200f78360803de173a00f785ac803de069e00f7807b803e607aa00f985ca803e618aa00f98142803e6079200f98386803e6170600f985d1803e6050600f9831c803e60b1200f9852281a7a01ef034f007bc037401ef0225007bc094c01ef0251007bc320c01ef0bd7007bc2cfc01ef0255007bc24d401ef007b007bc128401ef02fb007bc1f9c01ef035d007bc04a401ef0285007bc224c01ef08190473403be190600ef837b803be076200ef81da803be077200ef817a803be17ae00ef859f803be0f6a00ef81dd803be076e00ef81e9803be14e600ef853f803be173a00ef82ea803be00fa00ef817d803be05f200ef81e3803be050200ef831e803be04d600ef84f6803be0b1200ef8061803be0f1600ef8009803be01be05b68069c020c01a70c830069c1bdc01a703b10069c0bd401a70bd70069c2cfc01a7000b0069c1ed401a703bb0069c034c01df00dd0077c089401df006f0077c01dc01df06c10077c2d6401df0b9d0077c320c01df06f70077c0ec401df03b50077c0ee401df09e70077c093401df03bd0077c0f0401df07350077c1adc01df06cd0077c1b0c01df06a90077c094401df0b3f0077c03bc01ef03d5007bc27e401ef0b95007bc162401ef072b007bc1c3401ef0ba3007bc2914002500ef8129803be04a200ef85eb803be04aa0c46806ec094c01bb0251006ec2cfc01bb03a1006ec01f401bb025505044034e001600d386418034e0dee00d381d88034e076a00d381dc8034e0e6a00d383618034e0d5200d381de8034e17ae00d3859f8034e0f6a00d381dd8034e076e00d381298034e07a600d385398034e07de00d381008034e173a00d386288034e143e007c8041c002c01070c830041c1bdc010703b10041c0ed4010703b90041c1cd4010706b70041c1b34010706c30041c1aa4010702490041c2f5c01070b3f0041c1ed4010703bb0041c0edc0107007f0041c022c010700e30041c0424010701130041c045c010700130041c1624010700830069c0ffc01a700dd0069c0f1c01a702fb0069c03ac01a700c70069c034c01df02250077c01bc01df0b9d0077c2d6401df0b950077c0f5401df08af0077c31fc094100eb81e3803ae05f600eb8641803ae0dee00eb81d8803ae076a00eb81dc803ae049200eb85eb803ae167e00eb83da803ae077600eb81db803ae076600eb8128803ae14e600eb853f803ae0c7600eb85ce803ae0baa00eb800d803ae132e00eb804f803ae013a07f2806ec2f5c01bb0b3f006ec002c01bb07b5006ec0eec01bb0c83006ec1bdc01bb03b1006ec020c01bb03ff006ec0edc01bb03b3006ec038c01bb0013006ec18bc01bb06f1006ec0fb401bb0117006ec022c01bb0085006ec01fc01bb03b5006ec0ee401bb03bd006ec0f0401bb0735006ec1adc01bb06cd006ec1aa401bb00dd0075c18ec01d70b9d0075c006c01d7096f0075c1e2c01d700eb0077c2d2401df07370077c2b7c097d00eb8044803ae00fe00eb8641803ae0dee00eb81d8803ae076a00eb81dc803ae0e6a00eb8361803ae0d5200eb81de803ae17ae00eb859f803ae0f6a00eb81dd803ae076e00eb8129803ae04a200eb81e9803ae14fe00eb81f7803ae040200eb82ea803ae18a200eb8498803ae15ba00eb850f803ae07f600eb81fc803ae0d7604b2806ec29cc01bb00d3006ec23cc01bb08ef006ec07e4185900d382c48034e190600d3837b8034e076200d381da8034e077200d381de8034e078200d381e48034e170600d385d18034e00ee00d382628034e115200d382dd8034e098600d3807e8034e064a07468041c002c010700e30041c004c010705890041c044c010701090041c01fc01070c830041c1bdc010703b10041c0ed4010703b90041c092401070bd70041c2cfc010707b50041c0eec010703b70041c0ecc010702510041c01c4010700830069c0f1c01a702fb0069c031c01a70a730069c29fc01a7063b0069c175401a7001b0069c265c01a7009f0069c02740fe500c781e38031e05f600c7817a8031e049200c781288031e167e00c784f38031e003e00c7825b8031e132e00c782ea8031e013200c7804b81afa010700710041c320c01070bd70041c2cfc0107000b0041c1ed4010703bb0041c0edc010703b30041c038c010700130041c18bc010706f10041c0fb4010700850041c01fc010706f70041c0ec4010703b50041c0ee4010703bd0041c031c0107063b0041c25bc0107078b0041c020c01a703d50069c2b5c07dd) (ReplayFast.packedGroup 3 0x56b0076c280c01db00ed0078c03c40e8d0103803f8040e167e010381288040e14e60103837c8040e0036010384e58040e010a010384b78040e14fe0103808b8040e0116010381de8040e0d9a0103835b8040e0baa010381e08040e0452010384c48040e07920103832b8040e0ad6010382608040e097e010385018040e01da0103807881d1a01ef00fb007bc021401ef0b3f007bc29cc01ef06f9007bc25bc01ef008b007bc234401ef06f3007bc0eb401ef078b007bc03bc01ef007f007bc094401ef001b007bc272c01ef03d3007bc080401ef0a7f007bc094c01ef0103007bc0ee401ef03b5007bc03e401ef0c4b007bc024401ed010385398040e0df20103853f8040e07a6010380718040e010a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa730076c1be401db096f0076c022c01db08d10076c1bcc01db03ad0076c1e2c01db00ef0076c01fc01db02510076c006c01db09cb0076c0f4c01db02010076c045c01db02530076c03ec01db00f70076c040c01db03b90076c0ed401db00f90076c158c01db052b0076c118401db06ab0076c262401db0a230076c0f2401db04c10076c12fc01db) (ReplayFast.packedGroup 0 0x1db00850076c2cfc01db))))
def a13 : List (Nat × Nat) := [(31,0x5f82aa05042000f1072035019e0c5060821007803801800bc022004), (65,0x1ac01e20e0057027010007902080c005e011), (99,0x3b59ac0cba1c50bc04401f80e004001e409e04101f00c005e011), (105,0x1da8d6065d2e807142820e0060827407c030010007c02200e), (110,0xe2850010004f02080f8070030), (117,0x76b35807142f80fc05702700f204e02080c005e011), (118,0xd605d00e285041fa0f1072038019e09d040013808203e01c00c005e011), (124,0x5f82aa05042000f1072035019e0c5060821008203801800bc022004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b3007fc0cf401ff013f007fc1fa401ff011b007fc082c01ff0b2b007fc127c01ff0237007fc151c01ff0133007fc1c6c01ff0af70426403d6167e00f58005803d605ea00f58041803d6008600f58081803d6077200f581da803d600fe00f58128803d6003e00f584e5803d606de00f5807a803fe017a00ff845b803fe0b4e00ff8259803fe0a9e00ff82a6803fe041600ff80f1803fe029e00ff81a18119a01eb0b3f007ac002c01eb02f5007ac020c01eb0043007ac040c01eb03b9007ac0ed401eb001f007ac0dbc01eb007f007ac094c01eb00f5007fc0e9401ff03a3007fc0e1401ff0389007fc0f8c01ff0b15007fc150401ff04b3007fc186c01ff0673007fc082c01ff054d007fc153c01ff014f0233403d6001600f58128803d6010600f581b7803d6008600f5800f803d6167e00f5803f803d605ea00f58081803d6077200f581da803d6023200f58087803d60b1200f58086803d607aa00f58045803d604a600f5808d803d60e0200f58306803d6189600f58219803d6024200f581b8803d601fe00f581e4803d60fb600f5807a8048e01560123825b8048e0966012381648175a01ff03d5007fc0ee401ff007f007fc2cfc01ff0251007fc007c01ff09cb007fc023c01ff008d007fc30ac01ff01f9007fc2d1c01ff0545007fc151c01ff02e5007fc0bdc01ff0a6d007fc308c01ff042b007fc1c9c096500f581ea803d611f200f58475803d6022e00f58084803d6011600f5817a803d604a600f58128803d6167e00f5807a803fe0eae00ff82c3803fe0fb600ff83db803fe098600ff8315803fe048e00ff807f8048e01fa0123810f8048e0a8a012381258048e064a0123810d8048e0e8e012382898048e0efe012380498048e11ce012381178048e0196012380eb8048e0912012382a48048e0342012381f88048e026204a68090c002c024303d50090c007c0243008b0090c01fc024302510090c2cfc024301230090c0f24024301210092c1f6c024b00ab0092c12dc024b04b30092c0b240bad012380f08048e07aa0123847c8048e0772012381da8048e17ae012386158048e03f2012385a38048e0ff6012382a28048e087a012382a38048e0476012382a68048e156e08308090c0ee4024301170090c023c0243008b0090c0bd4024302490090c2cfc024303c90090c03d4024307570090c1f6c024307b70090c130c0243062b0090c091c0243021f0090c15140243024b0090c086c0243083b0090c0d4c024303510090c223c024305af05b24046e167e011b80058046e00fe011b80868046e07aa011b81dc8046e076a011b817a8046e0492011b81298046e027e011b83f48046e0236012181f180486023e01218113804860c36012181b8804860a9a012181b1830d2023f013f008fc312c023f0541008fc1e4c023f0b3304954046e0fd2011b809f8046e067a011b80058046e07aa011b84758046e17ae011b81cd8046e0a56011b80e08046e1662011b83c98046e1256011b85978046e162e0ba8808cc0dbc02330745008cc273402330551008cc1c040233054f008cc07040233012503734043e01c6010f803f8043e167e010f820b8043e07e6010f85a78043e0182010f827e8043e1392010f82598043e0462010f80658043e0416010f837381c02021b036f0086c094c021b02510086c06fc021b03410086c0614021b017f0086c2c54021b04b30086c082c021b07bb0086c04e40951010380458040e170a010383798040e075a0103800f8040e010a0103803f8040e077a010383548040e0d6e010381e08040e01f60103837c8040e16920103839b8040e12de0103825f8040e0f160ade807dc01fc01f7001f007dc279c01f704b3007dc082c01f703bd007dc0f0401f706a9007dc020401f700ed007dc08a401f700f7007dc1c0401f70b8702e1403de027e0a8a8076c0ef401db036f0076c175401db03e30076c183401db01c10076c1b9c0e010043803f8010e17ae0043859f8010e0016004383da8010e0776004381db8010e04a6004381288010e1906004381e98010e14e60043853f8010e040200438021803b6044a00ed803b803b614f200ed803a803b6115a00ed8387803b60df200ed81dc803b6076200ed81de803b60d5200ed8361803b60e6a00ed82ea803b618d600ed81e0803b607de00ed8498803b60f2200ed8508803b6172200ed81fc803b60e0e00ed80618297a0087000b0021c0f4c008702010021c29fc00870a730021c09340087008b0021c020c008702530021c094400870b3f0021c03b40087087d0021c0fbc00870c670021c0ef400870a630021c1504008702290021c10ec008703b90021c05fc008703b50021c0ec4008706f90021c006c008708d10021c03c4008702330021c29ec00870b5f0021c23cc0087097b0021c2094008709f50021c261c008705470021c274c0087016b0021c12ec008705450021c1d9c00870043007bc0c2c01ef0321020e403c6010a00f1859f803c612de00f181dc803c6076a00f181d8803c6011600f18468803c60de600f181d6803c60f1600f1800d803c6011200f1803f803c610a200f18380803c6142600f185a28151a01df04170077c021401df007f0077c275c01df03f30077c214401df00c30077c171c0e0100ed81e9803b6040200ed853f803b6011200ed8043803b600fe00ed817a803b617ae00ed859f803b60f6a00ed81dd803b6076e00ed8129803b604a200ed8076803be076200ef81da803be077200ef8354803be0d8600ef839a803be0baa00ef8219803be18a200ef8498803be11f200ef81fd803be0ede00ef81fc803be05f200ef8006803be0e7a00ef8407803be0d7600ef842f803be096600ef862f803be041a00ef81198248a01db03d30076c080401db0a730076c0dbc01db00850076c01fc01db02530076c2cfc01db06f90076c006c01db00ed0077c0df401df06c90077c0e9401df03a30077c1cd401df07510077c221401df09890077c288c01df03b90077c06e401df05050077c214401df04490077c2d140e01) (ReplayFast.packedGroup 3 0x12183c980486027e012183f4804861666092a808dc038c02370081008dc0bd402370251008dc2f5c02370b3f008dc2a5402370b87008dc2b24023706df008dc1c04023701f9008dc08bc0237013f0594403fe008600ff800f803fe010600ff81b7803fe00fe00ff8005803fe167e00ff807f8046e0ba6011b82a88046e0c1a011b828d8046e0382011b83808046e041606e6807fc010c01ff008b007fc2e1401ff06f3007fc0eb401ff00f5007fc1e2c01ff02d3007fc0b4401ff0b7f007fc23dc01ff000b007fc0f5401ff0b3f007fc0bd401ff0083007fc040c01ff03b9007fc007c01ff036f007fc020401ff007f007fc094c01ff0251007fc043c01ff0a95007fc2e1c01ff00c1007fc1c0401ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b9007ac0ed401eb008b007ac2e1401eb06f3007ac0eb401eb001f007ac01fc01eb0253007ac094401eb0bd7007ac043401eb00f5007fc03fc02370229008dc02f4023708b7008dc12dc023704b3008dc153c023700a3008dc078c0237011b0091c1b24024705630091c2944024708f90091c10cc024701210091c2adc0247014f0091c075408ed) (ReplayFast.packedGroup 0 0x7ac002c01eb03d5007ac2cfc01eb02f5007ac020c01eb0043007ac040c01eb))))
def a14 : List (Nat × Nat) := [(33,0x6b00a083f41e20e005702000f204e02080c005e011), (118,0x1ac0cba5d00e284401fa09f04e823009e04c01800bc040011), (119,0x3811abcba05540a0838018209d02a013407c030010007c02200e), (120,0x32e050418209d02f013408203e01800bc03e011), (122,0x35817402820fd07883801800ae04f82000f204101f00c005e011), (123,0x35819741fa0d4066027c13a099), (125,0x6b032e9740afc1c50a083f41c009f04e81e409e03801800bc040011), (129,0x3581974ba01c50a083f41c009d03c813c07c03801800bc040011), (134,0x35807142200fd06a827c13a04f018008002200e), (135,0xe046af2e805041c00c005e027c13a08003c813c08a04101f00c002200e), (140,0x1ab8bf05d02aa07142200fd04f827409e04c018008002200e), (143,0x1ac0d0c1c506d035019e09f04e8264098048), (144,0x7e835019e0c904f8274132084)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e70024c12cc009302510024c2f5c009307b50024c0eec009303b70024c020c009304b70024c082c009300ff0024c028c009303bd0024c0f04009306b70024c0424009300e30024c022c009302fd0024c0bfc0093058d0024c1674009300490094c2b2402530c2b01ff40346000e00d185eb80346167e00d18005803460f6a00d181dd80346076e00d1803f80346008600d1800f80346010600d181d880346076a00d181dc8034613ce00d1825b80346096600d181058034607aa00d1807f80346116e00d181fd80346045200d183688034604a200d180518034601ea00d181de80346078200d1835480346011600d185c280346021200d1807180346076600d1807b803460c6e00d18377803460fca00d1838180346075a00d183ba80346002200d1827e8034609ce00d18564803460f1600d1802480346015e00d18068804a603f20129860e804a60602012981ff804a611520129851b804a602da0129802980fda01ff03b1007fc0ed401ff03b9007fc1cd401ff08f9007fc1b0c01ff06a9007fc094c01ff0433007fc0ef401ff0109007fc01fc01ff0251007fc175401ff03e3007fc186c01ff0099007fc025c01ff01e1007fc070401ff0599007fc121401ff0a3f007fc0fe401ff047f007fc239c01ff01a1007fc1e2401ff0247007fc051401ff01cf0248403d6076200f581da803d6077200f5839a803d611f200f58361803d60d5200f58129803d60ea600f581fc803d6006600f58114803d6116e00f58368803d607f600f580ea803d603c600f580a781c7a006703b10019c0ed4006703b90019c1d4c006703f90019c0ef4006705d50019c0f8c006706730019c142407f5000780218001e0116000785c28001e003e000780428001e00fe000780418001e05ea000780058001e04a2000786418001e167e000783798001e075a000780818001e0772000781da8001e01ea000780948001e12de000783c58001e00660007825b8001e0966000781038001e0416000780aa8001e14be000782eb8001e000e09e28019c010c0067008b0019c2e14006706f30019c0eb4006700850019c2cfc0067000b0019c020c006700f50019c04a40067096f0019c1e2c006702f50019c040c006703b90019c0ed40067007f0019c09440067001f0019c272c006702490019c08ac006706d70019c02f4006700c10019c3124006704170019c03fc006707e30019c0fcc006708f70019c056400670b150019c0e8c0067003300a1c15d40287014300adc130402b704bf00adc214402b702c700adc1c0402b7002b02154050e0dae0143815d8050e0456014381008050e04a6014380548050e16ce014384548050e11e60143863d8261a006702490019c01fc0067008b0019c2e14006706f30019c0eb4006700850019c2cfc0067096f0019c1e2c006701590019c0aec006702010019c09440067001f0019c272c006701090019c0bd4006702530019c2f5c006702070019c050c006707010019c2adc00670b990019c000c006709330019c00cc02b709e300adc090402b7077f02d14050e0402014381b78050e010a0143803f8050e17ae0143859f8050e0286015b819e8056e10a2015b851d8056e16ce015b863d8183a02b3020100acc2cfc02b3025100acc007c02b309cb00acc0dbc02b3024d00acc094c02b30bd700acc0e6c02b303a500acc078402b301c100acc1ffc02b3088700acc1fd402b3054f00acc0d4402b3035500acc056402b7057500adc19a402b7020b00adc0f7c02b7048500adc0ce40951015981038056602ae0159838080566156e015980008056602a6015984998056610ce03aa80abc050c12fd01298100804a6167e0129817a804a60206012981dc804a6076a01298045804a6170a01298379804a6075a0129800f804a601020129803f804a61906012983cf804a60252015780a68055e096e015782598055e040e015781058055e027a015780aa8055e170e015780018055e0aa20157845b8278a02ab070100aac28ec0e21014d836b8053601820a948094c2cfc025302f50094c040c025303b90094c0ed40253007f0094c09440253001f0094c272c0253012900a6c22dc029b05a704f1404a606de0129800f804a600fe0129859f804a604a2012984e5804a605ea01298081804a60df201298086804a6027201298641804a60f3e01298100804a60772012981da804a6049a01298071804a6011601298129804a602320129820b804a60252014d8259805360416014d809e8053607c6014d80a4805360b12014d860d805360746014d80c4805360a82014d8092805360c1a070080a4c105c02930c8300a4c2cfc029303f300a4c1a840293057700a4c0e5c029309c900a4c08c4029300cb0388404f603c2013d80e0820320253001f0094c0934025300bf0094c030402530c490094c0fcc025305890094c04a4027b0c1b009ec0e8c0559013981dc804e6076a0139808b804e6011601398641804e61832013982a3804e614ba01398119804e60f6e09e48094c0dbc0253024d0094c0e94025301c10094c1ffc025307bd0094c306c0253054f0094c0f7c0253004b03ed404960772012581da80496143a012584a6804961416012581e48049618320546807ac010c01eb008b007ac2e1401eb06f3007ac0eb401eb007f007ac2cfc01eb000b007ac094401eb001f007ac272c01eb0085007ac0f5401eb00f50092c1be4024b096f0092c1e2c024b00ab0092c12dc024b04b30092c048c024b00af0092c22a4024b062b0092c0b240bd5012382608048e097e01238163827420237036f008dc094c023703a5008dc14ac023701a9008dc0784023701c1008dc222c02370a3f008dc1b9402370215008dc1044023704bf008dc1d3416cd00ab8042802ae167e00ab84b7802ae003e00ab8045802ae0156011b80568046e0982011b8501812fa01ff007f007fc094401ff001f007fc272c01ff0085007fc094c01ff022d007fc061401ff017f007fc313c01ff0b49007fc2c5401ff0593007fc16cc01ff04bf007fc0b1c0855) (ReplayFast.packedGroup 3 0xd1859f803460f6a00d181dd80346076e00d181d980346190600d182ea8034607c600d18306803460e12013c8024c01fc009300430024c007c00930b3f0024c002c009300070024c0ec4009303b50024c0ee4009309e70024c12cc0093020b0024c12dc009307350024c1b0c009306a90024c2f5c009307b50024c0eec009303b70024c0ecc0093008b0024c2e14009306f10024c020c009302530024c0f54009300f50024c03fc009302290024c22dc009306d10024c0fec009301e30024c0344009301290024c0fe400930a010024c0fac009306410024c01240f150129847c804a603aa012980a781c7a0093007f0024c010c0093001f0024c2cfc0093000b0024c0ec4009303b50024c0ee40093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb0024c001c009303b10024c0ed4009303b90024c279c009304b30024c082c009307350024c1b0c009306a90024c022c009300830024c2f5c009307b50024c0eec009303b70024c094c0093004900a1c0804028700d100a1c22dc028703fb00a1c30bc0287015100a1c078c0287024100a1c21940287021f045440346040200d181de8034617ae) (ReplayFast.packedGroup 0 0x93007f0024c010c0093001f0024c2cfc0093))))
def a15 : List (Nat × Nat) := [(3,0xd605d00a083f41e20e005702000f204101f00c005e011), (25,0x6b02fd1744aa81c508803c413a04f02600c0040011), (36,0xd6014107e83c41c00ae04001e408203e01800bc03c011), (85,0x2e8050419e051027810407c030017807c022004), (104,0x358197438a11007e83c418209d046013c09804101800bc03c011), (122,0x1ac0bf45d12aa07142200fd078833c13a04f018008002200e), (127,0x1ac0bf45d10e285041fa0f1067827411808003c813c098030010004401c009), (141,0xd861c508f03f41e20e006a033c19a09e04e826411804f01f008003e00e), (145,0xaa811e02f011407c02000f803801a009), (146,0x76b32e1740aa81c509703501820bc050027c13a099042013c08203e01800bc01c004), (148,0x1e20ec072035019e0c906282b4152084), (156,0x32e1740aa81c50a083501820bc04e82000fe079027810407c030017807801c004), (158,0x4001fa0f1066828013a08c), (164,0xe046af2e805801c00c104602000f20500278114082011), (166,0x1740aaa1c5070014409e011), (170,0x2e803f418209d0460220038018), (171,0x1f00e006a03201820b804e8264128088)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f300acc0eb402b3078b00acc03fc02b3015700acc094402b3025300acc024402b3043b00acc01fc02b309cb00acc29fc02b302f500acc030c02b3009f00acc027402b3099900acc0f1c02b302af00acc162402b300d300acc0e8c02b3046100acc0fcc02b303b900acc03c402b3053d00acc0ed402b3069900acc0f1402b30a05007c4055e0452015780448055e00fe015781298055e04a2015786418055e17ae0157859f8055e0d52015780bf8055e0772015785298055e076a015782e38055e14e2015780078055e128609e2807fc29fc01ff03d3007fc319c01ff00ff00abc06ac02af01a900abc0f8c0a8100ff853f803fe0baa00ff81dc803fe076a00ff8625803fe0ba600ff8627803fe07a600ff8633803fe010a00ff859f803fe14e600ff837c803fe00ea00ff84b7803fe011600ff8468803fe0de600ff81d6803fe0f1600ff803f803fe04a200ff800d803fe139600ff81b5803fe011200ff8040803fe05ea00ff8129803fe01fe015781f18055e0a82015781d18055e01f20157847c8055e03fa015780ba8055e02ee015780b88055e02a2015783808055e02ae015984c88056604160159852680566041e0159825880566095e0159806580566060601598183805660056015981598056617420159832b812fa02af0bd700abc081c02af0ab700abc175c02af000300abc075402af09e300abc124c02af02f900abc08640cd5015181b580546140e0151850e8245a01ff0085007fc2cfc01ff0a73007fc1be401ff0075007fc25bc01ff008b007fc234401ff06f3007fc0eb401ff078b007fc01fc01ff0251007fc006c01ff09cb007fc0f4c01ff036b007fc021c01ff0081007fc0bd401ff0249007fc094c01ff0c83007fc0e6c01ff03a5007fc03e401ff08f9007fc05d401ff0177007fc05c401ff0049007fc264401ff020b007fc03fc02a3021300a8c051402a3066900a8c10ac02a3002b00a8c12f402a30215044e405160a9e014584f180516174e0145846a8051608ee0145810c80516047604cc807fc0dac01ff0701007fc1c4401ff0a1d0450401260116004980448012617ae004981038012600860049838080126156e004982eb801260006004984f18012605f2004983358012600960049810c8012609760049810d81f120087033d00ab4001e01c60007803f8001e0106000785eb8001e167e000780058001e0f6a000781dd8001e076e000781288001e06de000780218001e003e0007800380126044a004980378012600ee004980388012600ea00498024803fe076200ff81da803fe0d8200ff85ac803fe077200ff81de803fe0d5200ff839a803fe13ce00ff81e0803fe096600ff8105803fe01f600ff81ea803fe06b200ff8068803fe16c600ff8051803fe172600ff856482e4201f703b1007dc0ed401f703b9007dc1cd401f706c3007dc1aa401f70253007dc03d401f70433007dc23e401f70c69007dc1c1c01f708eb062e40126000e0049803a8012600860049800f8012600fe004980418012605ea004980058012619060049859f801260df20049807f8012607aa00498024803ee017a00fb845b803ee096e00fb8259803ee040e00fb8105803ee02aa00fb82e1803ee000600fb80a2803ee13c600fb81dc80ed2009300070024c01d400930c830024c002c009300ff0024c0f540093079f0024c080400930b3f0024c020c0093007f0024c010c0093001f0024c1be40093010d0024c01c4009300770024c089400930049007dc053401f704b3007dc082c01f700ed007dc04f401f703b9007dc2d5c01f70c73037d40126167e0049803f80126003e0049803a801260df2004980868012600e2004980378012606de0049817a80126136e00498024803ee0de600fb84f2803ee075a00fa807fc2cfc01ff000b007fc020c01ff007f007fc010c01ff001f007fc001c01ff0075007fc1be401ff010d007fc089401ff02f5007fc094c01ff00ff00a8c08a402a300bd00a8c22dc02a304b700a8c050c02a3070100a8c170c02a3000300a8c051402a303b900a8c2d5c02a3075d00a8c0ed402a3069d00a8c28e402a3054f00a8c153402a3087f00a8c2a5c124d0145807180516077a0145807d805160782014581d680516169a0a9480a1c0dbc028700f700a1c04fc028707e900a1c2cac16ad00ff859f803fe001600ff8041803fe00fe00ff8021803fe003e00ff8003803fe00ea00ff837c803fe021a00ff8475803fe00e200ff803b803fe00de00ff8112803fe009200ff80a6803fe096600ff8105803fe01da00ff81dc803fe16ae00ff83ae803fe0d3a00ff851c803fe185600ff843f803fe0df600ff854b803fe0a5600ff80d4803fe11f20c5c8024c2cfc0093007f0024c007c009300750024c1be40093010d0024c01bc009302250024c038c009302f50024c094400930c830024c26dc009306f30024c0eb4009300fb0024c0ee400930b570024c1d74009303b50024c1a7400930a390024c1e04009301190024c21fc009308e90024c105c009305890024c04c4009303f30024c1c74009300c10024c1a84009305770024c032c1391000780218001e003e000780458001e010a0007803f8001e0106000785eb8001e167e000780058001e0f6a000781dd8001e076e000781d98001e04a2000785c28001e0de200078003801260762004981da801260772004984f380126096e0049825980126009200ff85a1803fe12de00ff8091803fe0f1600ff807f8050e07aa014384288050e07d6014385008050e0c1a014384f68050e116e05d4807fc0ec401ff03b5007fc0ee401ff03bd007fc0f0401ff0417007fc007c01ff0b9f007fc116401ff0b43007fc01fc01ff09e7007fc12cc01ff020b007fc12dc01ff0735007fc1b3401ff06c3007fc1aa401ff008b007fc094c01ff0251007fc090c01ff0433007fc23e401ff00ff00a1c2e6c0287022900a1c22dc0287084900a1c2694028706d100a1c0fec028707e300a1c07e40287052500a1c31e4028708f700a1c0734028703f900a1c1dd40d29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x165859f80596014a01658051805961332016581e3805960f56016583d3805960b12098a80b0c2cfc02c3059f00b0c2b7409650159859f8056601860159804f80566013a015981f9805661332015981e38162201ff0a73007fc0f4c01ff008b007fc021401ff007f007fc094401ff0b3f007fc1be401ff0075007fc006c01ff096f007fc234401ff06f3007fc0eb401ff078b007fc03fc02b3015700acc056c02b300c300acc027c02b3009d00acc056402c30999015a4056e0452015b81b58056e1906015b859f8056e0966015b82e38056e0416015b83808056e0f42015b819e8293202b303d300acc29cc02b306f900acc006c02b3008500acc2cfc02b3007500acc25bc02b3008b00acc234402b3) (ReplayFast.packedGroup 2 0xb3c0ec402cf03b500b3c0ee402cf03bd00b3c0f0402cf041700b3c0fbc02cf0a7f00b3c175402cf06c700b3c29cc02cf03d300b3c2f5c02cf0b3f00b3c1ed402cf03bb00b3c0edc02cf025100b3c056402cf016100b3c059402cf04b300b3c083402cf001b00b3c248c02cf07a700b3c1c0c02cf023300b3c033c072d))))
def a16 : List (Nat × Nat) := [(3,0x35805041fa0f107002b810007902080c005e011), (33,0xf807003501900c105c0274132088), (36,0x17e0ba05540a083e01e20e006a03201820b804e810407c030017804401c009), (125,0x6b02fd174438a11007e83c419e0be05d82dc13a07e02780e806c030010007802200e), (127,0x1ac0ba01c50a083f01e20e004e82000f204e02080c005e011), (161,0x35803f41a80cf066031415c09f04e826408203f), (162,0x5f809403c41dc0d4068032018a0c1058023010804101c00c0058008), (168,0xee07203501a00cf06483141820a004e826410804e), (171,0x6b02e8155038a14106a830409a04101800bc02200e), (172,0x37683f01c008003c814409a04502080f8060011), (173,0xba055408803f01c00d406082740a004d02080c002200e), (176,0x2fd1744aa8110060814009a04101800bc022004), (178,0x1abcaaa16007e038013c08003c814009a04502080f806000d), (179,0x6b02e887142c011007e03b81c00d004001e409c04101f00c005e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ad0057c03cc015f06f90057c25bc015f078b0057c17ac015f01230057c02bc10f500f38089803ce04a200f3803f803ce003e00f3859f803ce017a00f38259803ce014a00f38051803ce0fe600f381e3803ce0b1200f38105803ce096e00f38103803ce116e00f381ea803ce01c600f3805f803ce0e0a00f384b3803ce0f5600f383d9803ce06da00f382b1803ce09fa00f3836f803ce0f2600f38057803ce019600f38315803ce0e0200f3810d803ce067a00f3809f803ce0eca092c805fc01fc017f001f005fc2cfc017f00bd005fc12cc017f0009005fc12dc017f0251005fc094c017f0091005fc22dc017f043b005fc0f54017f09cb005fc022c017f05d7005fc10ac017f05eb005fc2a34017f0701005fc0814017f0523005fc135c017f06c9005fc1b54017f0563005fc04fc017f0789005fc0c8c017f00af005fc03cc017f08eb005fc1e4c017f0133005fc16ac017f0ad5020d401060016004181ea8010601fe004180718010600fe004180418010604a20041859f80106008200bf8112802fe00ea00bf837c802fe00a600bf805f805c611d601718063805c60772017185ab805c60eba017181da805c60d3a0171809a805c6147201718097805c60e0201718306805c61896017183c9805c6174a017182e9805c608f6017182a7805c6026201718423805c611d2017184b4805c6152a017180f9821ba025f013f048e4031e0baa00c784e28031e0c1a00c7809f81c02017f0075005fc1be4017f0253005fc2cfc017f06c5005fc0dcc017f0c4f005fc15a4017f060d03804014e00ee005381128014e0dae005383658014e017e005380608014e18920053820b8014e0772005385ab8014e0eba005386278014e07e6005383c98014e0d3a0053809a8014e1472005384758014e08b20053823d8014e134a005380988014e03e608e88020c002c008303d50020c03fc0083001f0020c001c008301090020c023c0083008b0020c0214008300810020c01fc008300830020c0bd4008302490020c2cfc00830b850020c1bcc008303ad0020c010400a7014d0029c1e2c00a707790029c12cc00a702d10029c0b4c00a702fd0029c0bfc00a7096f0029c082c00a706f90029c031c00a703b90029c0ed400a7012f0029c05a400a707010029c0cf400a7013f0029c2cb400a709050029c1cec00a705470029c0bdc00a7093f0029c014c02e305e900b8c309402e3036d00b8c153402e306e700b8c1d9402e30509023e405a60c1a016985c38174a025f02530097c0944025f01850097c313c025f093b0097c0264025f0097035f4031e018e012f82c48225a0083000b0020c0f540083007f0020c2cfc008302510020c03fc0083001f0020c272c0083008b0020c0214008300410097c1be4025f00ab0097c1de4025f05b10097c048c025f00af0097c22a4025f062b0097c0b240bd5004180058010607aa0041807f80106003e00418003801060212004180458010600fe004180418010604920041859f8010602ce00418020804be0ef2012f8103804be025e016981dc805a6076a016980b4805c607c601718000805c60a8201718306805c60c3601718380805c60a9a0171819e805c6027e017181b1825fa0003001f0000c05a4000303e30000c0ee4000303b50000c081c00030b3f0000c01fc000302510000c16c4000303d50000c272c0003008b0000c2f5c000303a30000c1184000301ab0000c23e4000301710000c1c0400030ab70000c175c000308470000c000402eb01d500bac0b2402eb054f00bac0eac02eb06cf00bac145402eb052300bac053c02eb018f00bac239c02eb0985024e405c608c2017183c9805c6044e017181dc805c6041601718475805c6011e0171859f805c6067a0171809f805c6129201718323805c6023e0171839d805c60a8a017183b2805c60a8e01718172805c6131e0171811181c9a02d303b900b4c0ed402d3020700b4c2cfc02d3007f00b4c094402d305b100b4c2f5c02d3039b00b4c14ac02d3016900b8c1c0402e30ab700b8c211c02e3050902a7405a6077201698047805a6167e0169819e805a60c9a0169809f805a6177a016982a3805a60a8a0169817b805a605ca016983938263a025f0b3f0097c0ef4025f00c70097c0f04025f05890097c105c025f0ad901f940106167e0041812880106003e004184e58010604560041836b801060d960041805f8010601820041862480106015a0041843480106082e004181dc8010607e6004183c98010611520041810d80106076a004182c480106043e004181e38010600a20041858a8010607460041847c80106025e00418105801060592004182158010607be0041842d8010600820169858d805a60a9a016982a2805a6033a016980cd805a603aa01698473805a6085a08e88097c23e4025f021b0097c1e4c025f08eb0097c2cfc025f05750097c2f6c025f02070097c0eac025f0b130097c063c025f04e10097c239c025f01a70097c04bc02d30199047440146043e005183c980146167e0051812880146003e005184e5801460736005181d28014600a201698105805a60592016981ef805a6032e0b1a8028c0ee400a303b50028c2f5c00a30b3f0028c15d400a30bdb0028c10ac00a3005100b4c012c02d3054700b4c0a5c02d3064d00b4c23fc156d0167859f8059e04a20167800f8059e1396016781298059e149e016781b98059e030a016780bf8059e189e0167858a8059e0b26016783068059e0ef2016781d58059e0e02016781038059e024e0167809f81e1201ff0007007fc038c01ff007f007fc020c01ff03c3007fc2f5c01ff0b3f007fc002c01ff07b5007fc0eec01ff0253007fc320c01ff03d3007fc29cc01ff0a7f007fc03fc02cf03b100b3c0ed402cf03b900b3c0ef402cf06a900b3c1b0c02cf073500b3c175402cf03db00b3c0f0402cf03ef00b3c10cc02cf08f900b3c08a402cf016700b4c089402d3007700b4c01d402d30a7900b4c22b402d30c6b00b4c31bc02d30a1100b4c2e4402d3028900b4c032c0b49) (ReplayFast.packedGroup 3 0x1410079c0dac01e7001f0079c1b5c01e706cb0079c030401e704170079c049401e7058901f94010604a600418128801061906004185eb80106167e004180c28010602fe00418627801060c1a0a528004c03fc0013001f0004c001c001301130004c038c0013007f0004c020c001302490004c002c001302510004c2cfc001300410004c02f4001304b30004c0294001300a30004c1fcc001300090079c01d401e706f90079c02bc01e707010079c170c01e707ab0079c032c0dbd00af8112802be07aa00af809f802be025e00af8596802be0d8a09288004c01fc0013001f0004c2cfc001300bd0004c12cc001300090057c12dc015f03d50057c022c015f00850057c0944015f0b850057c1bcc015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc10099c1f8c026703f30099c23dc026704590099c23ec026709a50099c246c026709f10099c151c026709590099c310c026703150099c0c5c02670c7b03b04049602820125859f8049604a20125800f804961396012581b080496067a012585968049601e60125825b8049609660125810380496041601258231804960086012584be822d201e7) (ReplayFast.packedGroup 1 0x60c0ee4018304170060c0504018302170060c0944018302530060c095401830a090060c0dac018302430060c08ac0183))))
def a17 : List (Nat × Nat) := [(0,0x6b032e1740aa81c50a083f01f00f107003501920c0057027c13a050027813008203e01800bc022009), (4,0x6b02e805041e20e006002b810007902080c005e011), (32,0x358174038a11006a830409e04c02080c005e011), (40,0x32e155038a110078838019e0cd04f8274108060027812008203001780ac04e011), (41,0xd601c5070033c15c09f04e814409e04c02080fc05e011), (87,0x38a0fc07c030015c09f04e826408203f), (95,0x7022e8155038a141070030013e09d040013c09a04101f00c005e011), (96,0xd5e65c2e8155038a12e09603c41c00d406082b813e09d04201f80a204f026012008203e01800bc022004), (99,0x1ac0cba5d00e2844019e0be04f827409e04c01800bc040011), (121,0x3581740aa81c509703801a80c104f8274132084028813c08203e01800bc022004), (127,0x35805041e20e005702000f204e02080c005e011), (146,0x3581740aa81c509704401f80f8070035018209f04e826409e04101f00c005e011), (151,0x1800be05b827c13a099), (179,0x6b02e8155038a11006a830013e09d040013c09804101f00c005e011), (180,0x2e815f8aaa1c508c04401c007902781300700300178080032011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6781248019e00ce009781e38025e012e0099804c80356001e00d584f58035613c600d581dc80ed201330229004cc0f4c0133036b004cc094c01330c83004cc2cfc01330701004cc1e8401330361004cc0cf401330a4d004cc30d40133020b004cc12cc0133022b004cc030c0133042f004cc0e8c013308f900a84025e0452009781298025e04a2009786418025e17ae0097859f8025e0daa009780bf8025e0f660097820b8025e14a6009780ac8171a00cf02290033c0bd400cf0b3f0033c29cc00cf06f90033c01d400cf007d0033c0be400cf0a090033c006c00cf03d30033c2f5c00cf07b50033c0eec00cf03b70033c094c00cf02010033c011c00cf005b0033c003c00cf09e30033c2c1c00cf03b50033c145c00cf09830033c1b440771000f80018003e1286000f8007812da00b703d3002dc080400b70047002dc0bd400b70249002dc094c00b70c83002dc2cfc00b70701002dc1e8400b70361002dc30d400b70049002dc0ee400b703b5002dc153c00b706bd00044012614fe004981e980126078600498129801260e6a004981ed8012608660049847c80542008f06a90023c0e34008f01bf0023c0ee4008f04430023c0ed40a9d003b8003800ee05ea003b859f800ee0016003b8539800ee0df2003b803a800ee00fa003b817c800ee05ee003b817d800ee1412003b8176800ee05d6003b8173800ee0036003b853f800ee07a6003b8041800ee04a6003b8128800ee0baa003b8627800ee0ba6003b8625800ee0772003b82a3800ee082e003b81da800ee0b72003b84f1800ee0a9e003b835e800ee0012003b80bb800ee0402003b8502800ee078e003b82c4800ee07e6003b806b800ee00760047801c8011e022a0047802c8011e01be004780828011e0ada004782608011e0d460047810a8011e0422004782798011e0ebe004782998011e061e08ba801dc035c00770967001dc0874007703b5001dc006c00770075001dc0bd400770251001dc2f5c00770b3f001dc272c00770047001dc1c0400770ab7001dc250c0077084b001dc032c007704b1001dc0b1c0077003b025f4011e0036004781288011e13960047810e8011e10a2004784a28011e008e0049802d8012600ce00498083801260a8a0049853280126104e004985428299a0013051706284001e01060007817a8001e17ae0007859f8001e0016000783da8001e0776000781db8001e04a20007803f8001e01c6000780848001e0226000780038002601fe0009800f800260012004981d880126076a004981dc80126077a004984f38012607820049825b8012609660049820b801260092009780528025e0146009783f98025e078e009782c48025e002203f28024c0ec4009303b50024c0ee4009302510024c00cc009305d50024c0264009300970024c1afc009303c70024c1eac0093058900084002601fe0009800f80026000e000980898002601c60009803f80026010600098124800260016000981298002604a20009864180026167e000980048012606d6004980248035600ea00d5837c803560f3e00d5806080356017a00d5825980356041600d5805280356014600d583dd803560fe600d580548035602b600d581e3803560e0200d5854780356019606de8060c320c018300750060c1e7c018306f90060c01c40183006f0060c0dac01830b3f0060c0104018300a90060c1c040183060d0060c175401830b570060c279413f900a981b5802a617ae00a9859f802a60f6a00a981dd802a6165a00a9850e802a6129e0b6c8024c03fc0093000b0024c0944009302530024c0024009302550024c2824009300830024c0dac0093001f0024c001c009301130024c038c0093008d0024c022c009300850024c01fc009302f50024c092400930c830024c2cfc00930b850024c1bcc009303ad0024c0124015300bd0054c22dc015309970054c12cc015305890054c082c015300a50054c028c015301490054c1fcc015303c10054c1b54015305630054c0ef40153015b0054c1e2c01530a8f0054c1c14015302cf0054c25bc0153026d0054c0e5c015306df0054c227c015302330054c27cc015300cb0054c298414b10049807f801260116004985c2801260de6004981d68012600120049803f80126167e004980058012604a20049800f8012613960049800380126010a004980418012605ea00498020801260ee600498060801260df2004984b7801260f1600498024802a6042600a9837a802a60c1a00a983a2802a60baa00a985cc802a6077200a98015802a6169600a98215802a6012600a98119802a616ce00a985a0802a603fa00a980b5802a6144e00a984798292a012703b90049c084c012700850049c204401270b5d02a3401260116004985c2801260de6004981d680126010a0049859f8012612de004983c5801260ee6004981288012604a60049812a801261412004981b580126003e004980898012602120049803f80126049200498641801260e02004983d08012606c20049819e8012610a2004985a1801261326004981dc801260b12004981da80126078e0049804980126096e0049825980126009200a98105802a607360a4c8049c0364012700d50049c094c012702510049c1b5c012700a90049c2d04012707e30049c22a40127087b0049c024c024b03030092c13d4024b077d0092c0c940e8d00c180058030600fe00c1807f80306001200c1802080306011600c185c2803060de600c181d680306003e00c1804080306010600c1817a80306049200c1859f80306028200c1806080496029a012580b480496096e01258259804960e0201258103804960416012581b080496067a01258231804960086012584be822d2018302170060c002c0183007f0060c03fc018300090060c0104018300830060c0dac01830b3f0060c09440183001f0060c272c018300070060c022c018300890060c0924018301250060c1c040183060d0060c1d14018305d50060c312c018303b90060c04e4018303b50060c030402670a5f0099c211c13c5) (ReplayFast.packedGroup 3 0x5b817a8016e167e005b803e8016e05f2005b817b8016e1412005b85398016e0df2005b853f8016e07a6005b81298016e0402005b802d8025e012e009981dc802660a8e009981da802660a9e0099835e802660a2e0099847c83162012f02f9004bc0804012f0047004bc2824012f02eb004bc0ba4012f036b004bc0f0c012f0bd7004bc2cfc012f07b5004bc0eec012f03b7004bc094c012f06c3004bc1cd4012f03db004bc24c4012f0c51004bc260c012f054f004bc218c012f053f004bc05cc012f016f004bc27dc012f0003004bc28b4012f08e9004bc132c012f021b04f74019e05ea0067859f8019e14e60067837c8019e00ea0067803e8019e05f20067817d8019e14120067800d8019e07a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d8641800f60e02003d83d0800f606c2003d861a800f60092003d81dc800f60a8e003d81da800f6128a003d84f1800f60a8a003d83ac800f6007a0063803180266040e009981088141a012f03c7004bc1624012f0251004bc094c012f0091004bc08a4012f0249004bc2cfc012f06d5004bc05fc012f0417004bc275c012f02af004bc05641335) (ReplayFast.packedGroup 0 0x3d8539800f60df2003d803a800f607a6003d817a800f60492))))
def a18 : List (Nat × Nat) := [(3,0x1ac02820f107002b810007902080c005e011), (4,0x100078835019e0c506082c015a084), (7,0x11002680c005e029010006402200e), (29,0x6b02e803c41c00ae04001e409c04c02080c005e011), (30,0x358174038a13609403c41c00d406782740f204e02080e806402f0160090030011), (35,0x35807142000fd078835413a02c), (36,0x1ac0cba1c5078835019e0a004e826410804e), (45,0xd605d00e2850025011807e83c41c00cc04e82000f204e02080f8060011), (51,0x358174038a14008803c41c009d04001e409c04d02080c005e011), (73,0x65c0a0830415c05e02780f806002f010007c03200b), (75,0x7142c00fc070035410007c03c813409004101f00c003e011), (84,0x1c507e03e01c00d406082b814009f04e826408203f), (96,0x6b02e807142200fc07c03801820ae04e813c09804101f80c005e011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x225001cc01bc00730077001cc01c400730075001cc1be4007300390032c019400f30091003cc0dac00f30079004ac1e7c012b0097004ac018c012b00a9004ac1cd4012b0701004ac0254016700df0059c0444016700990059c1624016703c70059c0f24016708c30059c246c016701fd0059c23cc0167024b02354025600ea0095837c8025600e20095803b80256044a0095800f8025617ae0095859f802560f6a009581dd80256116e009580078025613d6009584f1802560792009583608025618da0b588048c006c0123000b0048c020c012300070048c00e4012300650048c02f4012302290048c0bd4012300dd0048c01d4012306f90048c08940123001f0048c0924012302530048c2cfc012303d50048c01ec012300af0048c088c012302fb0048c0be4012307010048c0f1c012305890048c0244012b08eb004ac0254016700df0059c0264016703b90059c2d5c0167075d0059c0ed40167069d0059c04d401670a390059c153c01670ba50059c12b401670379023e40266077a009985d580266082e03c0804ac0f1c012b0b3f004ac171c012b000f004ac27ac012b0705004ac2a5c012b07ad004ac0ee4012b0b57004ac249c0d39009181e3802460b12009181288024604a6009180488025608760095811480256003e0095836a8025602fe009583d9802560e560095821780256109e05c28032c0bd400cb00dd0032c01d400cb06f90032c01c400cb00770032c01bc00cb001f0032c092400cb02530032c094400cb0c830032c2cfc00cb0065004ac0dac012b0255004ac0304012b079f004ac00d4012b00b9004ac037c012b0105004ac025c012b0063004ac02a4012b03bd004ac1b34012b06b7004ac279c012b05d5004ac1c04012b03c1004ac0014012b00cd004ac29d4012b0a41004ac105c012b04a3004ac276c012b045f004ac1324012b0bab004ac13cc012b08f7004ac039c012b0095004cc1c6c0133050b004cc02dc013300b3004cc0c24080d009781298025e1906009783548025e100e0b568032c0bd400cb00dd0032c01d400cb06f90032c007c00cb02490032c094400cb0b3f0032c0f5400cb007b0032c02bc00cb02eb0032c0bb400cb02fb0032c0be400cb07010032c0194012f08eb004bc00ec012f0035004bc0414012f0843004bc1754012f0c4b004bc0ee4012f0b57004bc0ed4012f069d004bc04d4012f0ba502a74019604a60065812880196030a006586278019612ae02b0801cc002c007302f5001cc001c0073001b001cc037400730075001cc1be400730071001cc01dc0073006f001cc007c00730083001cc092400730253001cc094400730c83001cc2cfc0073024d001cc0dbc007300390032c10ec00cb00910032c016400cb0065004bc1e7c012f0063004bc016c012f03bd004bc1cd4012f0701004bc0f04012f0c1b004bc105c012f072b004bc1624012f09eb004bc213c07e5006580058019601ba0065803a801960df20065802c8019604a2006581298019601220065805e801960876006581148019600ee0065811280196003e0065859f8019607aa0065803d8019611d60065801e8019605f2006583808019600ca0097806f8025e00ce009781dc8025e16ae009783ae8025e076a0097834e8025e026a0097851c8025e0a9e009786158025e10fe009785d28025e0b12009782b18025e08c2009785c18025e109e0a288033c0ef400cf03c10033c105c00cf0bab0033c162400cf03c90033c07e41839006583808019600ea0065837c8019600ee006581128019617ae0065859f801960b8e0065825b8019600ca006781dc8019e16ae006783ae8019e076a0067834e8019e1472006782a78019e156e0067843f8019e152e09268032c27ac00cb03c90032c07e41839005981288016604a600598048801660876005981148016600ee0059811280166003e0059859f801660daa005983548016602fe005980868016616ae005983ae8016614720059843f8016603de005982c4801660e5600598427828a200730083001cc0dbc0073024d001cc002c007302f5001cc001c0073001b001cc037400730075001cc1be400730071001cc01dc0073006f001cc007c00730249001cc320c00730b3f001cc00e400b300590032c1e7c00cb005b0032c1c0400cb00630032c0ef400cb07350032c175400cb03c10032c306c00cb060d0032c105c00cb05890032c037c1755006386418018e16ae006384f2827f200b70bd7002dc2cfc00b707b5002dc0eec00b70361002dc30d400b70a1d002dc283c16d90059800f8016605ea0059806e8016600ea0059837c8016600720059859f8016607aa0059803d8016611d6005981758016605f20059801d80166006a0059801e801660e0200598559801660baa00598625801660772005985ab80166076a0059834e80166026a005985d28153a007b0225001ec094c007b013f001ec050c007b052b0494400ee07aa003b803a800ee0df2003b8112800ee167e003b8063800ee0772003b85ab800ee076a003b834e800ee026a003b82a7800ee025e003b85d2800ee0e02003b83068312a007302f5001cc037400730253001cc320c00730b3f001cc1aa4007306c5001cc0dcc0073010d001cc313c00730b57001cc15a400730035001cc201c00730701001cc01ec007302eb05594006e000e001b80418006e05ea001b80058006e04a6001b81288006e167e001b81e98006e14e6001b853f8006e0df2001b803a8006e00360039803e800e605ce00398174800e614120039817d800e605ee0039817c800e6007600398114800e6012200398033800e6006a0039801c800f6008a003d802c800f600ca003d806f800f612de003d8468800f60de6003d81d6800f60f16003d802d800f6078e003d82c4800f6012e003d801e8018e00c6009981e0802660d92009982b180266077a009981dc80266076a009982a780266150200998628802660196009980fe8026607e60099815b802660d32093c8031c2cfc00c704170031c275c00c701590031c1a4407e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x381da8000e0772000381de8000e0782000380058000e0e6a000383638000e0d86000383548000e000e000380418000e0786000385eb8000e167e000383da8000e0776000381db8000e0766000381298000e1906000381e98000e14e60003853f8000e07de000382ea8000e07b6000382198000e11f2000381148000e0072000381128000e00de0003803b8000e00e20003803a8000e0d82000385ac8000e18d6000386378000e18c6000381378000e050e000381a78000e1422000385c88000e06b20003848b8000e07f2000386298000e0006006580078019601960065852d80196006a006581088128a007303b1001cc0ed4007303b9001cc29fc007305d5001cc0ef4007303ef001cc29cc007303d3001cc0f0400730417001cc1cd40073085d001cc0f14007306b7001cc1b1c007306cd001cc1b0c007306a9001cc0bd400730bd7001cc2cfc007307b5001cc0eec007303b7001cc0ecc00730253001cc09440073007d001cc0bac007302fb001cc0be4007303fb001cc27b400730c51001cc07f400730177001cc080400730a05001cc288400730049001cc0564007303c7001cc162400730597001cc1634007303f3001cc314c007305d9001cc00e400cb00030032c032c0ef5003981d8800e6076a003981dc800e6077a003981e0800e607660039859f800e614ee0039831f800e614fa0160800dc001c00370083000dc0bd400370249000dc002c00370c83000dc2cfc0037001b001cc03740073) (ReplayFast.packedGroup 0 0x3800d8000e0762))))
def a19 : List (Nat × Nat) := [(1,0x1ac01e20e005702000f204e02080c005e011), (13,0x1ac0ba00f107002b810007902080c005e011), (29,0x358174038a11006f030015c09d027813008203f01800bc058011), (30,0x1ac038a0fd06a033c15c09f04e826408203f), (44,0x35807141fa0e006a82b813e09d040013c09a04101f80c005e011), (45,0x1c507c03801a80c105e02b814009f04e826408203f), (49,0x65c2e807141a80c105e02b813a04101f80e806c01e), (51,0xd6065d0e285801fa0f1070033c17c08003f013c040019), (75,0x6b02e807141aa0c1057027c08203f), (76,0x70232e87142c00e0040013c040019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4582a6801160b4e004583cd801160c6a004584248011601ee06f8801ac001c006b000b001ac000c006b0543001ac0ee4006b0735001ac1b1c006b06c3001ac1aa4006b03bd001ac320c006b0bd7001ac2cfc006b07b5001ac0eec006b03fd001ac0ec4006b06f7001ac0bd4006b0249001ac094c006b0251001ac1754006b03e3001ac0114006b0255001ac2824006b0065001ac01f4006b0225001ac2924006b006f001ac285c006b035f001ac0014006b0153001ac16d4006b001d001ac18cc006b01fd03d840016019a00058002800d613ce00358124800d6048600358024800d6006a0071806f801c6020a00718420801c601320071843c801c613b60071822f801c609920071822c801c60b120071811d801c611f6007181e4801c611e60a1a8037c320c00df06f70037c0dac00df0bd70037c2cfc00df07b50037c0eec00df07010037c1e8400df0a1d0037c016c00df0b6d0037c251c1159006582a1801960772006584f380196077a006581e0801960492006581288019600fe0065807180196009200658106801960b6a006583cd80196171e006580648019614ae086e8024c089c0093059b0024c12dc009307010024c081c009303610021401160006004582a1801160772004581de8011607c600458005801160baa00458003801160e6a004586418011617ae0045859f801160f6a004581dd8011607fa004581d8801160dee0045817a8011607aa004580248011600f6004581748011605ee0045817c8011607ee004582a78011611fe0045850b801160a9a00458380801160fb20045832680116008a0065833b81be2009305430024c0ee4009305d50024c089c009303bd0024c0f8c009309e70024c0f04009306a90024c0ec4009302490024c01fc009300e30024c007c0093059b0024c186c009304b70024c1c040093054d0024c081c0093033d0024c1424009303630024c153c0093097f0024c19cc0093013f05c74007e0a86001f81dc8007e0d8e001f80588007e0b6a001f85c681e6a00370c83000dc0ec4003706f7000dc0dbc00370b3f000dc0e8400370085000dc01fc003703d5000dc1dcc00370779000dc166c0037061b000dc146c00370207000dc1c040037054d000dc082c00370363000dc2ab40037011b037c4001e0006000782a18001e0772000781de8001e0782000780058001e0e6a0007835b8001e0d8e000783618001e0d52000786418001e17ae0007859f8001e0f6a000781dd8001e07fa000781d88001e0dee000781e18001e04a6000781e98001e14e60007853f8001e0a5a000781b58001e0df2000782ea8001e07b6000782198001e11f2000781148001e000e001b81128006e16aa001b844d8006e14f2001b86378006e054a001b83198006e06b2001b85b18006e0792001b80618006e08ba001b848b8006e0b12001b85348006e13ae001b85a98006e0d22001b806f8171a000f000b0003c000c000f05430003c0ee4000f0a7f0003c1754000f0bd70003c2cfc000f07b50003c0eec000f03fd0003c0ec4000f0a730003c1be4000f052d0003c0f4c000f03bd0003c0f04000f04170003c1cd4000f06c70003c1b0c000f06a90003c320c000f06f70003c0bd4000f02530003c0944000f0007000dc01f4003702eb000dc0bec003702f7000dc0be400370c63000dc153c00370c51000dc05dc00370201000dc012400370159000dc0a8c00370635000dc1c0400370ab7000dc1174003700cb03bd4001e0016000780018001e0a86000781dc8001e0e6a000782968001e11f2000783618001e0d52000781298001e08660007853f8001e0baa000785eb8001e167e000783da8001e0776000781fe8001e0762000785398001e0df2000781e98001e077a000781e08001e082e000783638001e04a20007803f8001e01c6000780038006e02b2001b80068006e041a001b822e8006e1246001b83cd8006e0c6a001b81198006e019e03968006c105c001b01590006c320c001b06f70006c2cfc001b04b30006c059402b5000780448001e00fe000781e18001e14fe000781ed8001e0baa000781e98001e0e6a000783618001e0d52000786418001e07620007837b8001e04a6000781288001e0402000786288001e1262000784c08001e0a9e000782a68001e02e60007817c8001e001a0007835d8001e00920007840281c02000702f50001c2f5c00070b3f0001c002c000707b50001c0eec000702530001c0944000700830001c001c0007001b0001c0ec4000703b50001c0ee4000703bd0001c1aa4000706b70001c1cd4000703c10001c000c003f001f0032c037400cb09e70032c089400cb00770032c1b0400cb0b590032c0d9c00cb00650037c01bc00e302550038c0d6400e30b630038c31c400e30b910038c0f2400e309530038c1fe400e305890038c213c00e300110038c12cc00e300e50038c026c0169006f81b3801be069e006f806e801be00ea006f8038801be00ee006f803780246044a009181d880246076a009181dc802460e6a0091842e80246078a00918361802460d52009185eb80246167e009183da802460776009181db8024604a6009181ea8024600f6009182198024605f60091817c8024607f6009184ff802460f120091803c802460c96009185a88024610320091819a802460666009184738024603d60738803cc007c00f303b1003cc0ed400f303b9003cc0ef400f303c1003cc105c00f30735003cc1adc00f306cd003cc094c00f30251003cc03ec00f30c69003cc0f2400f30b83003cc162400f3084f01f94019605ea0065806e8019600ee0065811280196003e006581d880196076a006581dc80196077a006581e0801960e6a0065835b801960d52006581298019604a20065859f801960baa006581f18019600720065812a8019606b2006585b18019618e2006585c88019612a6006583fc81a9a007302f5001cc2f5c00730b3f001cc1ed4007303bb001cc0edc007303d5001cc01ec007302e9001cc0be4007303fb001cc23fc007303f9001cc03a41551) (ReplayFast.packedGroup 4 0x8b01130022c038c008b00810022c01fc008b00030022c150c008b03b90022c002c008b00350022c08a4008b06d10022c001c008b09e70022c0ef4008b03c10022c1b1c008b06a90022c320c008b0bd70022c2cfc008b07b50022c0eec008b03fd0022c0ec4008b06f70022c0bd4008b02510022c22dc008b04b30022c153c008b00a50022c028c008b07f30022c011400e307010038c171c00e30b890038c25a40b7d006580058019607aa0065801a80196045200658003801960006006582a1801960772006581de80196078200658363801960d52006586418019617ae0065859f801960f6a006581dd8019607fa006581d8801960dee0065817a801960742006580718019600ca00718058801c60b6a0071800e801c60f36007184b3801c60df2007184e4801c61486007181e3801c601960071807b81c0200cb0b3f0032c0e8400cb007f0032c002c00cb00030032c150c00cb03b90032c1cd400cb03d50032c23e400cb06c30032c1aa400cb02530032c10cc00cb00350032c08a400cb06d10032c001c00cb09e70032c1b1c00cb0c830032c2f5c00cb07b50032c0eec00cb03fd0032c0ec400cb06f70032c094400cb08b70032c1de400cb04b30032c153c00cb00a50032c028c00cb09990032c011400cb07010032c2adc00cb09eb0032c053c00cb01d50032c1d3c078d0045803f801160452004582a1801160772004581d8801160c6e))
def a20 : List (Nat × Nat) := [(1,0xd600f107002b810007902080c005e011), (2,0x1974c6c5d00e283c41c80e006a033418209d04001f80f204f02480e006002e010006402200e), (3,0xd600f107002b81000790270104060011), (6,0xd5e5d00b004401f80e006a030413c08003c813408a04101f00c002200e), (13,0xbf01c507e83c41c00d40668300108080028013c09204101f00c002200e), (15,0xd601c50b0038019e0ae04001e409e04c017008002200f), (26,0xd600f107002b81000790260104060011), (28,0x2e887142800f107203341800bb04001e409e04902080c002200e), (34,0x35805041e20e006002b810007902080c002200e), (36,0xba011007c03801a80c104e814009e049018008002200e), (50,0x1ac01e20e006002b810007902080f8060011), (55,0x174038a0f807003501820ae042010407e018), (60,0x1ac0bf45d10e283f41e20e006782f81760b704e82000fc04f02680e806c030017808003c011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4581dd80116076e004581d98011607a600458385801160762004581fe8011607420045804580116170a0045837880116010a00458012801160db20045842a80116076a004581dc801161686004585ad801160212004580718011601120045817a8011604a20045822780116166a004585c08011600c2004581ce80116058e004581668011607f600458050811d2006b03d5001ac0f4c006b03b1001ac0ed4006b03b9001ac0ef4006b03c1001ac1b1c006b06cd001ac2f5c006b0b3f001ac1ed4006b03bb001ac0edc006b06b9001ac02b4006b07e3001ac23dc18b5001d86418007617ae001d859f800760f6a001d81dd80076076e001d81d9800760c92001d832180076067a001d8385800760762001d81da800760772001d83688007607aa001d8361800760d52001d81298007611d6001d83c9800760c8e001d809f800761292001d8227800761112001d809b8007615aa001d82348007607f6001d8093800760f12001d80cd80076034e001d80c9800760f72001d83b782c72000f0bd70003c2cfc000f000b0003c1ed4000f03bb0003c0edc000f03b30003c0f4c000f00030003c1c2c000f03b10003c0ff4000f03a10003c022c000f0b850003c1bc4000f01090003c038c000f00810003c0ed4000f03b90003c1b1c000f06cd0003c0ef4000f0c830003c1924000f02f50003c1754000f03e30003c0074000f06450003c001c006b0643001ac0334006b0a75001ac0264006b09db001ac2154006b094b001ac23dc006b071b001ac1cbc006b05a3001ac0fe4006b050901fd4007617ae001d8001800760e16001d81d880076076a001d81dc80076077a001d81f180076167e001d81d08007601c6001d8045800760016001d81ea8007607a6001d81e0800760d8e001d8366800760d86001d83da800760776001d81fe800761906001d81db800760766001d8324800760486001d85a18007618fa001d85c6800761736001d81328007604ce001d8619800760382001d83a680fda000f0c830003c2f5c000f0b3f0003c002c000f07b50003c0eec000f03b70003c0ecc000f00030003c1924000f033d0003c0e84000f008b0003c1c2c000f03b10003c0ed4000f03b90003c1cd4000f03d50003c23e4000f06c30003c1aa4000f02530003c10cc000f03d30003c0ff4000f02490003c23ac000f07930003c1934000f013f0003c207c000f09390003c0fdc000f08e90003c24ac000f02f70003c30c4000f0c450003c2c5c000f01910003c2cbc000f0aaf0003c2e5c000f019f05984000e05ea000381248000e17ae0003859f8000e0016000383da8000e0776000381298000e04a2000380018001e07fa000782a18001e0762000781dc8001e0d52000783618001e0d8e0007839a8001e000e001d801a800760452001d836880076008a001d812a800761412001d800e801be00fa006f8524801be00de0083803f8020e0792008383198020e054a008382c48020e0b860083806f8004200ff0225003fc2f5c00ff0b3f003fc1ed400ff03bb003fc07f400ff08f3003fc01ec00ff0a79003fc0d6400ff0c570525401ee044a007b810b801ee1236007b85ca801ee18e20c408038c2cfc00e308b70038c280413c5001d8114800760a86001d81dc8007613ce001d81de800760782001d85eb80076167e001d83da800760776001d81fe800760762001d817a8007600fe001d80408007601c6001d800e801c60b86007183cd801c6170e007185a680eb2003b008d000ec01fc003b0c83000ec2f5c003b0b3f000ec1ed4003b03bb000ec0ff4003b03b1000ec1bdc003b036b000ec150c003b03b9000ec279c003b03bd000ec0f04003b0253000ec1c04003b0a1d000ec27a4003b0651000ec0844003b0065000ec16d4003b001d0038c259c00e306f90038c291c00e30a5d0038c295c00e3055f0038c0fdc00e303c90038c04040cc500658641801960dee0065838080196067a006583d08019606d60065859f8019609660065825b801960416006581038019602aa0a4c8022c000c008b05430022c0ee4008b000b0022c00d4008b02290022c1b44008b00070022c279c008b03bd0022c0f04008b07350022c1b1c008b06c30022c1aa4008b0c830022c2f5c008b0b3f0022c1ed4008b03bb0022c0ff4008b03b10022c1bdc008b02f50022c0924008b03d50022c0194008b02250022c011400e3007b0038c088c00e302eb0038c0bdc00e302f90038c0fdc00e3054f0038c01c4010707010041c020c012300b10048c16d40123001d0048c1e6c012309690048c1be4012305a90048c084400ed008385eb8020e167e008380058020e0f6a008381dd8020e0006008381fe8020e0762008381248020e0a86008381dc8020e0d52008383618020e0e6a0083801a8020e0452008383688020e00ca0083817a8020e008a0083803d8020e04460083817b8020e07ee0083817c8020e0a9e008380388020e0e02008380038020e07aa008386418020e0dee008383cb8020e05f6008381758020e044a008381298020e0866008384f38020e00e60083803b8020e16aa0083853c8020e124e008382a68020e156e008385008020e0ef60083806f8020e01960083803380a8a00ef08eb003bc1e4c00ef0135023d401ce076200738380801ce0422007382f8801ce0aca007381bb8120200e302250038c094c00e303d50038c10cc00e30c830038c1bdc00e30bd70038c2cfc00e307b50038c0eec00e3033d0038c18dc00e300710039c1be400e70a790039c01cc00ef034f003bc0d7400ef09ff003bc1e2400ef012b003bc26bc00ef015d003bc296c00ef0893003bc27ec00ef0b510207401c607aa00718090802ba008b00650022c0894008b000b0022c0f54008b00070022c000c008b05430022c0ee4008b06c70022c1b0c008b06a90022c320c008b0bd70022c2cfc008b07b50022c0eec008b03fd0022c0ec4008b06f70022c038c008b00450038c02c400e305b50038c007400e3079b0038c1be400e308a30038c272400e3013f0038c032c0e01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b50012c0ee4004b000b0012c001c004b02290012c1b44004b0b3f0012c1ed4004b03bb0012c0edc004b03b30012c0f4c004b03fd0012c0e84004b008b0012c2e14004b06f10012c02ec004b008d0012c021c004b00850012c1cd4004b03d50012c23e4004b06c30012c1aa4004b02530012c10cc004b03bd0012c0f04004b04170012c1adc004b06c70012c1b34004b02490012c090c004b06430012c0074004b06450012c0094008b0b430022c31f4008b0b5b0022c1b64008b07370022c2e7c008b0b9b0022c2154008b02110022c2eb4008b03c90022c0f1c008b08f10022c07e4008b0c1d0022c011400df015f0037c1cfc00df07870037c07b411d1004585eb80116167e00458005801160f6a) (ReplayFast.packedGroup 2 0xdf0b3f0037c0e8400df01090037c038c00df008b0037c0bd400df05cf0037c2cd400df00cb0037c276c00df086b03ee401160b120045859f8011607420045808b801160116004585c18011607920045825c801160b0e004582ef801160eae0045807e8011609860045819281d1a004b0bd70012c000c004b070b0012c0ec4004b))))
def a21 : List (Nat × Nat) := [(1,0x6b0078838015c08003c8104060011), (3,0x1ac01e20e006002b8100079026010407c030), (14,0x6b00e284d825c12807c03b81a00cc06002b813e08002080c0030010), (18,0x1ac01e20e006002b810007902080f8060018), (26,0x1c0cd605d12aa071425c0f1070030016205102080f806002f), (34,0x1c0cd5e0fe0700300100079032015009e04101f00c005e00e), (50,0x2e804401c00d406603040a0041018006002200e), (55,0x1744aa80f107703801a00cf06002d8100079032015009e04101f00dc06002f016806401c004), (56,0x6b032e97e038a110060813c09a041018006402200e), (57,0x5f807c03c41c00d4068032418c09804b8140070030010005002200e), (59,0x6a033c17c0bb04f827412c084), (61,0x1ac0ba01c507f83c41c80d4060827c08203f), (63,0x1ac0ba01c507f83c41c80d406082b808203f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2b8012800ae0baa002b859f800ae0f6a002b81dd800ae076e002b81d9800ae14e6002b8322800ae0782002b835b800ae0d8e002b8366800ae05ea002b8124800ae04a2002b8042800ae010e002b8044800ae0116002b8071800ae0db2002b83b1800ae0de2002b842a800ae0056004b80228012e0b12004b81e38012e00960057817d8015e0792005780fe8015e18a20057849882e5a009701170025c195c0097056b051a40116082e004581f98011613ae00458065801160d360045804e81342005708f90015c2f5c00570b3f0015c1ed4005703bb0015c0edc005702530015c080400570c2f0015c24c4005703fb0015c0fe4005702f90015c1a5c005705290015c015c0057004b0015c17f41505002586418009617ae0025859f800960f6a002581dd80096076e002581d9800960c9200258129800960c86002584f080542000f000b0003c2f5c000f00030003c1c2c000f03b10003c0ed4000f03b90003c1cd4000f06c30003c1aa4000f0b3f0003c1ed4000f03bb0003c0ff4000f0c830003c0edc000f03b30003c1924000f02530003c0f54000f04330003c23e4000f00070012c0894004b00750012c1b04004b0b590012c1914004b034f0012c0d9c004b01350012c2da4004b00770012c23ac004b07930012c04bc004b0a390012c2294004b014b0012c0cec004b03370012c04b4004b01310012c239c004b01a70012c23a4004b08710012c0de40751000780058001e17ae000780018001e0e16000781d88001e076a000781dc8001e0d860007839a8001e0d52000781298001e07aa000782198001e07a6000781de8001e07820007835b8001e0d8e000783668001e167e000783da8001e0776000781fe8001e076e000781d98001e0742000780428001e0116000780718001e170a000783788001e000e00258012800ae0132002b82c4800ae00de002b8022800ae00c2002b8127800ae0c8a002b85a1800ae18fa002b836c800ae0e6e002b832d800ae078e002b842a800ae0056008182278020600ce008182158020602da0081840880fda00df03d50037c0f4c00df06c70037c2f5c00df0b3f0037c02c400df09c70037c032c0e2d0061859f801860016006181e9801860742006180718018617ae00618385801860762006181da8018607720061804c801860b120061808980186021200618045801860f6a006181dd8018607fa0061817a8018600c2006f81e3801be05f6006f8461801be0656006f847b801be0e36006f8315801be0972006f8192801be0842006f818d801be063204468030c2f5c00c30b3f0030c002c00c307b50030c0eec00c3070b0030c0ec400c303fd0030c0ed400c303b90030c0ef400c303c10030c0f4c00c303a10030c038c00c300990030c011400c303b70030c0ecc00c3008b0030c2e1400c306f10030c042400c3008f0030c0f5400c308f90030c0bd400c30c2b0030c07e400c3044f0030c2d1c00c300610037c218c00df03fb0037c2c6400df006f0040c0b4410a9) (ReplayFast.packedGroup 4 0x9707b50025c0eec009703b70025c0ecc009706490025c1b6c009702150025c28240097070b0025c0ec4009703b50025c0ee4009703fd0025c283c009709510025c19340097044f0025c283400970b190025c227c0bd9002b85eb800ae0e16002b81d8800ae076a002b81dc800ae0e6a002b8363800ae0d86002b8354800ae077a002b817a800ae0786002b859f800ae0f6a002b81dd800ae076e002b81d9800ae04a6002b8128800ae14e6002b853f800ae07de002b8322800ae0baa002b81ed800ae0866002b847c800ae004a002b80158012e041a004b82268012e1246004b84da8012e1536004b81198012e0196004b862f8012e078e004b80678012e0ed2004b804f8266200570bd70015c1c2c005703b10015c0ed4005703b90015c1aa4005706c30015c1cd4005703bd0015c0fbc005703c30015c29fc005703db0015c094c005704330015c23e4005700250015c175400570b3f0015c1ed4005703bb0015c0edc005703b30015c29cc005706450015c0f04005706b70015c1b34005702f50015c09440057002b0025c01f4009702fb0025c0bdc009702f90025c0fdc009703fb0025c27b400970c510025c07f4009702010025c2884009703c70025c3184009705890025c03840089002b85eb800ae0e16002b81d8800ae076a002b81dc800ae0d52002b8361800ae0e6a002b81de800ae07de002b81e1800ae14fe002b81ed800ae04a6002b8219800ae11f2))
def a22 : List (Nat × Nat) := [(3,0x6b007883801800ae04001e4082030), (18,0x1c507703901a80d006783241820840270104030010), (21,0x6b00e283c41c00c104001e409c04101f00c005e010), (34,0x3811abc2c00e004001e40a804d022808003e019), (37,0x71427412e07c03801a80ce06683141820ae050027c132090047010407c030010007002000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1635 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1635 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1635 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1635 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1635 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1635 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1635 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1635 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1635 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1635 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1635 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1635 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1635 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1635 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1635 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1635 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1635 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1635 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1635 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1635 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1635 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1635 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1635 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1635 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1635 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1635 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1635 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1635 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1635 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1635 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1635 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1635 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1635 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1635 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1635 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1635 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1635 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1635 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1635 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1635 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1635 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1635 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1635 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1635 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1635 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1635 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1635 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1635 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1635 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1635 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1635 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1635 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1635 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1635 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1635 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1635 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1635 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1635 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1635 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1635 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1635 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1635 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1635 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1635 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1635 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1635 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1635 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1635 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1635 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1635 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1635 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1635 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1635 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1635 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1635 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1635 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1635 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1635 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1635 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1635 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1635 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1635 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1635 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1635 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1635 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1635 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1635 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1635 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1635 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1635 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1635 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1635 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1635 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1635 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1635 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1635 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1635 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1635 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1635 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1635 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1635 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1635 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1635 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1635 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1635 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1635 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1635 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1635 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1635 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1635 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1635 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1635 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1635 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1635 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1635 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1635 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1635 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1635 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1635 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1635 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1635 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1635 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1635 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1635 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1635 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1635 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1635 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1635 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1635 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1635 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1635 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1635 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1635 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1635 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1635 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1635 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1635 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1635 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1635 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1635 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1635 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1635 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1635 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1635 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1635 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1635 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1635 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1635 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1635 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1635 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1635 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1635 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1635 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1635 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1635 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1635 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1635 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1635 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1635 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1635 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1635 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1635 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1635 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1635 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1635 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1635 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1635 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1635 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1635 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1635 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 30, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1635 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10910) : outRef i%2≠0 → outRef i/2<1635 ∧ newAt (outRef i/2)=i := by
  by_cases he0_85 : i<5440
  · by_cases he0_42 : i<2688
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
      · by_cases he21_31 : i<1984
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
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
            · by_cases he28_29 : i<1856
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
        · by_cases he31_36 : i<2304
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
        · by_cases he52_57 : i<3648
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
          · by_cases he57_60 : i<3840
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
      · by_cases he63_74 : i<4736
        · by_cases he63_68 : i<4352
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
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
          · by_cases he68_71 : i<4544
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
        · by_cases he74_79 : i<5056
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
          · by_cases he79_82 : i<5248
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
  · by_cases he85_128 : i<8192
    · by_cases he85_106 : i<6784
      · by_cases he85_95 : i<6080
        · by_cases he85_90 : i<5760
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
        · by_cases he95_100 : i<6400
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
          · by_cases he100_103 : i<6592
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
      · by_cases he106_117 : i<7488
        · by_cases he106_111 : i<7104
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
          · by_cases he111_114 : i<7296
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
        · by_cases he117_122 : i<7808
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
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
          · by_cases he122_125 : i<8000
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
    · by_cases he128_149 : i<9536
      · by_cases he128_138 : i<8832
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
          · by_cases he143_146 : i<9344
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
      · by_cases he149_160 : i<10240
        · by_cases he149_154 : i<9856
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
          · by_cases he154_157 : i<10048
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
        · by_cases he160_165 : i<10560
          · by_cases he160_162 : i<10368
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10910 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10910 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10910 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10910 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10910 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10910 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10910 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10910 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10910 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10910 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10910 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10910 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10910 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10910 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10910 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10910 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10910 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10910 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10910 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10910 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10910 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10910 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10910 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10910 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10910 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 35, newAt (1600+i.val)<10910 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1635) : newAt i<10910 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
